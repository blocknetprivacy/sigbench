use crate::params::*;
use hqc_kem::{hqc128, hqc192};
use rand::rngs::StdRng;
use rand::SeedableRng;
use sha3::{Digest, Sha3_256, Sha3_512};

const FRODO: frodo_kem::Algorithm = frodo_kem::Algorithm::FrodoKem640Aes;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kem {
    Hqc128,
    Hqc192,
    Frodo640,
}

impl Kem {
    pub const ALL: [Kem; 3] = [Kem::Hqc128, Kem::Hqc192, Kem::Frodo640];

    pub fn name(self) -> &'static str {
        match self {
            Kem::Hqc128 => "HQC-128",
            Kem::Hqc192 => "HQC-192",
            Kem::Frodo640 => "FrodoKEM-640-AES",
        }
    }

    pub fn level(self) -> u8 {
        match self {
            Kem::Hqc128 | Kem::Frodo640 => 1,
            Kem::Hqc192 => 3,
        }
    }

    pub fn ciphertext_bytes(self) -> usize {
        match self {
            Kem::Hqc128 => hqc128::CIPHERTEXT_SIZE,
            Kem::Hqc192 => hqc192::CIPHERTEXT_SIZE,
            Kem::Frodo640 => FRODO_640_CIPHERTEXT_BYTES,
        }
    }

    pub fn key_bytes(self) -> usize {
        match self {
            Kem::Hqc128 => hqc128::PUBLIC_KEY_SIZE,
            Kem::Hqc192 => hqc192::PUBLIC_KEY_SIZE,
            Kem::Frodo640 => FRODO_640_KEY_BYTES,
        }
    }

    pub fn output_bytes(self) -> usize {
        OUT_TOTAL_BYTES - OUT_CIPHERTEXT_BYTES + self.ciphertext_bytes()
    }

    pub fn version(self) -> u8 {
        match self {
            Kem::Hqc128 => 3,
            Kem::Hqc192 => 4,
            Kem::Frodo640 => 5,
        }
    }

    pub fn from_version(version: u8) -> Option<Kem> {
        Kem::ALL.into_iter().find(|k| k.version() == version)
    }
}

pub enum KemPublic {
    Hqc128(hqc128::EncapsulationKey),
    Hqc192(hqc192::EncapsulationKey),
    Frodo640(frodo_kem::EncryptionKey),
}

pub enum KemSecret {
    Hqc128(hqc128::DecapsulationKey),
    Hqc192(hqc192::DecapsulationKey),
    Frodo640(frodo_kem::DecryptionKey),
}

pub struct KemKeys {
    pub kem: Kem,
    pub public: KemPublic,
    pub secret: KemSecret,
    pub public_bytes: Vec<u8>,
}

pub fn kem_keygen(kem: Kem, seed: &[u8; 32]) -> KemKeys {
    let keys = match kem {
        Kem::Hqc128 => {
            let (ek, dk) = hqc128::generate_key_deterministic(seed);
            KemKeys { kem, public_bytes: ek.as_ref().to_vec(), public: KemPublic::Hqc128(ek), secret: KemSecret::Hqc128(dk) }
        }
        Kem::Hqc192 => {
            let (ek, dk) = hqc192::generate_key_deterministic(seed);
            KemKeys { kem, public_bytes: ek.as_ref().to_vec(), public: KemPublic::Hqc192(ek), secret: KemSecret::Hqc192(dk) }
        }
        Kem::Frodo640 => {
            let (ek, dk) = FRODO.generate_keypair(&mut StdRng::from_seed(*seed));
            KemKeys { kem, public_bytes: ek.value().to_vec(), public: KemPublic::Frodo640(ek), secret: KemSecret::Frodo640(dk) }
        }
    };
    assert_eq!(keys.public_bytes.len(), kem.key_bytes());
    keys
}

pub struct Output {
    pub commitment: [u8; OUT_COMMITMENT_BYTES],
    pub ciphertext: Vec<u8>,
    pub view_tag: u8,
    pub masked_amount: [u8; OUT_AMOUNT_BYTES],
    pub encrypted_memo: [u8; OUT_MEMO_BYTES],
}

impl Output {
    pub fn seal(note: &Note, commitment: [u8; OUT_COMMITMENT_BYTES], amount: u64, memo: &[u8]) -> Output {
        let amask = note.mask(b"blocknet_amount", 0);
        let masked_amount: [u8; OUT_AMOUNT_BYTES] = core::array::from_fn(|i| amount.to_le_bytes()[i] ^ amask[i]);
        let mut encrypted_memo = [0u8; OUT_MEMO_BYTES];
        for (b, chunk) in encrypted_memo.chunks_mut(64).enumerate() {
            let k = note.mask(b"blocknet_memo", b as u8);
            for (i, c) in chunk.iter_mut().enumerate() {
                *c = memo.get(b * 64 + i).copied().unwrap_or(0) ^ k[i];
            }
        }
        Output { commitment, ciphertext: note.ciphertext.clone(), view_tag: note.view_tag(), masked_amount, encrypted_memo }
    }

    fn read(b: &[u8], ciphertext_bytes: usize) -> Output {
        let (commitment, b) = b.split_at(OUT_COMMITMENT_BYTES);
        let (ciphertext, b) = b.split_at(ciphertext_bytes);
        let (view_tag, b) = b.split_at(1);
        let (masked_amount, encrypted_memo) = b.split_at(OUT_AMOUNT_BYTES);
        Output {
            commitment: commitment.try_into().unwrap(),
            ciphertext: ciphertext.to_vec(),
            view_tag: view_tag[0],
            masked_amount: masked_amount.try_into().unwrap(),
            encrypted_memo: encrypted_memo.try_into().unwrap(),
        }
    }

    fn write(&self, buf: &mut Vec<u8>) {
        buf.extend_from_slice(&self.commitment);
        buf.extend_from_slice(&self.ciphertext);
        buf.push(self.view_tag);
        buf.extend_from_slice(&self.masked_amount);
        buf.extend_from_slice(&self.encrypted_memo);
    }
}

pub struct Tx {
    pub version: u8,
    pub nullifiers: Vec<[u8; NULLIFIER_BYTES]>,
    pub outputs: Vec<Output>,
    pub fee: u64,
    pub set_digest: [u8; SET_DIGEST_BYTES],
    pub valid_from: u32,
    pub valid_until: u32,
    pub proof: Vec<u8>,
}

impl Tx {
    pub fn kem(&self) -> Kem {
        Kem::from_version(self.version).expect("a transaction version names its KEM")
    }

    pub fn metadata(&self) -> Vec<u8> {
        let mut buf = Vec::with_capacity(self.metadata_len());
        buf.push(self.version);
        buf.extend_from_slice(&(self.nullifiers.len() as u32).to_le_bytes());
        for n in &self.nullifiers {
            buf.extend_from_slice(n);
        }
        buf.extend_from_slice(&(self.outputs.len() as u32).to_le_bytes());
        for o in &self.outputs {
            o.write(&mut buf);
        }
        buf.extend_from_slice(&self.fee.to_le_bytes());
        buf.extend_from_slice(&self.set_digest);
        buf.extend_from_slice(&self.valid_from.to_le_bytes());
        buf.extend_from_slice(&self.valid_until.to_le_bytes());
        buf
    }

    pub fn metadata_len(&self) -> usize {
        1 + 4 + self.nullifiers.len() * NULLIFIER_BYTES + 4 + self.outputs.len() * self.kem().output_bytes() + 8
            + SET_DIGEST_BYTES + 4 + 4
    }

    pub fn serialize(&self) -> Vec<u8> {
        let mut buf = self.metadata();
        buf.extend_from_slice(&(self.proof.len() as u32).to_le_bytes());
        buf.extend_from_slice(&self.proof);
        buf
    }

    pub fn parse(b: &[u8]) -> Option<(Tx, usize)> {
        let mut o = 0usize;
        let mut take = |len: usize| -> Option<&[u8]> {
            let s = b.get(o..o + len)?;
            o += len;
            Some(s)
        };
        let u32_at = |s: &[u8]| u32::from_le_bytes(s.try_into().unwrap());
        let version = take(1)?[0];
        let kem = Kem::from_version(version)?;
        let nn = u32_at(take(4)?) as usize;
        if nn > 64 {
            return None;
        }
        let nullifiers = (0..nn).map(|_| take(NULLIFIER_BYTES).map(|s| s.try_into().unwrap())).collect::<Option<Vec<_>>>()?;
        let no = u32_at(take(4)?) as usize;
        if no > 64 {
            return None;
        }
        let outputs = (0..no).map(|_| take(kem.output_bytes()).map(|s| Output::read(s, kem.ciphertext_bytes()))).collect::<Option<Vec<_>>>()?;
        let fee = u64::from_le_bytes(take(8)?.try_into().unwrap());
        let set_digest = take(SET_DIGEST_BYTES)?.try_into().unwrap();
        let valid_from = u32_at(take(4)?);
        let valid_until = u32_at(take(4)?);
        let plen = u32_at(take(4)?) as usize;
        let proof = take(plen)?.to_vec();
        Some((Tx { version, nullifiers, outputs, fee, set_digest, valid_from, valid_until, proof }, o))
    }

    pub fn txid(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(self.serialize());
        h.finalize().into()
    }
}

const _: () = assert!(OUT_CIPHERTEXT_BYTES == hqc128::CIPHERTEXT_SIZE);

pub const HEADER_LEN: usize = 4 + 8 + 32 + 32 + SET_DIGEST_BYTES + 8 + 8 + 8;
pub const MAX_BLOCK: usize = 2 * 1024 * 1024;

#[derive(Clone)]
pub struct Public {
    pub nullifiers: Vec<[u8; NULLIFIER_BYTES]>,
    pub commitments: Vec<[u8; OUT_COMMITMENT_BYTES]>,
    pub amounts: Vec<u64>,
    pub fee: u64,
    pub set_digest: [u8; SET_DIGEST_BYTES],
}

impl Public {
    pub fn bytes(n: usize) -> usize {
        n * (NULLIFIER_BYTES + OUT_COMMITMENT_BYTES + 8) + 8 + SET_DIGEST_BYTES
    }

    pub fn parse(n: usize, b: &[u8]) -> Public {
        assert_eq!(b.len(), Self::bytes(n));
        let mut o = 0;
        let mut take = |len: usize| {
            let s = &b[o..o + len];
            o += len;
            s
        };
        let nullifiers = (0..n).map(|_| take(NULLIFIER_BYTES).try_into().unwrap()).collect();
        let commitments = (0..n).map(|_| take(OUT_COMMITMENT_BYTES).try_into().unwrap()).collect();
        let amounts = (0..n).map(|_| u64::from_le_bytes(take(8).try_into().unwrap())).collect();
        let fee = u64::from_le_bytes(take(8).try_into().unwrap());
        let set_digest = take(SET_DIGEST_BYTES).try_into().unwrap();
        Public { nullifiers, commitments, amounts, fee, set_digest }
    }
}

pub struct Note {
    pub ciphertext: Vec<u8>,
    pub secret: [u8; 32],
}

fn frodo_secret(shared: &[u8]) -> [u8; 32] {
    Sha3_256::new().chain_update(b"blocknet_frodo_secret").chain_update(shared).finalize().into()
}

impl Note {
    pub fn to(public: &KemPublic, m: [u8; 32]) -> Note {
        let h = Sha3_512::digest(m);
        match public {
            KemPublic::Hqc128(ek) => {
                let (ct, ss) = ek.encapsulate_deterministic(&h[..hqc128::MESSAGE_SIZE], h[32..48].try_into().unwrap()).expect("HQC-128 encapsulation");
                Note { ciphertext: ct.as_ref().to_vec(), secret: ss.as_ref().try_into().unwrap() }
            }
            KemPublic::Hqc192(ek) => {
                let (ct, ss) = ek.encapsulate_deterministic(&h[..hqc192::MESSAGE_SIZE], h[32..48].try_into().unwrap()).expect("HQC-192 encapsulation");
                Note { ciphertext: ct.as_ref().to_vec(), secret: ss.as_ref().try_into().unwrap() }
            }
            KemPublic::Frodo640(ek) => {
                let (ct, ss) = FRODO.encapsulate_with_rng(ek, &mut StdRng::from_seed(m)).expect("FrodoKEM encapsulation");
                Note { ciphertext: ct.value().to_vec(), secret: frodo_secret(ss.value()) }
            }
        }
    }

    pub fn open(secret: &KemSecret, ciphertext: &[u8]) -> Note {
        let shared = match secret {
            KemSecret::Hqc128(dk) => dk.decapsulate(&hqc128::Ciphertext::try_from(ciphertext).expect("HQC-128 ciphertext length")).as_ref().try_into().unwrap(),
            KemSecret::Hqc192(dk) => dk.decapsulate(&hqc192::Ciphertext::try_from(ciphertext).expect("HQC-192 ciphertext length")).as_ref().try_into().unwrap(),
            KemSecret::Frodo640(dk) => {
                let ct = FRODO.ciphertext_from_bytes(ciphertext).expect("FrodoKEM ciphertext length");
                frodo_secret(FRODO.decapsulate(dk, &ct).expect("FrodoKEM decapsulation").0.value())
            }
        };
        Note { ciphertext: ciphertext.to_vec(), secret: shared }
    }

    pub fn view_tag(&self) -> u8 {
        Sha3_512::new().chain_update(b"blocknet_vtag").chain_update(self.secret).finalize()[0]
    }

    pub fn coin_seed(&self) -> [u8; 16] {
        Sha3_256::new().chain_update(b"blocknet_coin").chain_update(self.secret).finalize()[..16].try_into().unwrap()
    }

    fn mask(&self, label: &[u8], i: u8) -> [u8; 64] {
        Sha3_512::new().chain_update(label).chain_update(self.secret).chain_update([i]).finalize().into()
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Scan {
    Skip,
    TagOnly,
    Mine(u64),
}

pub fn scan(secret: &KemSecret, owner_key: &[u8; 32], o: &Output) -> Scan {
    let note = Note::open(secret, &o.ciphertext);
    if note.view_tag() != o.view_tag {
        return Scan::Skip;
    }
    let amask = note.mask(b"blocknet_amount", 0);
    let amount = u64::from_le_bytes(core::array::from_fn(|i| o.masked_amount[i] ^ amask[i]));
    if crate::coin_matches(&note.coin_seed(), owner_key, amount, &o.commitment) {
        Scan::Mine(amount)
    } else {
        Scan::TagOnly
    }
}

pub fn build_tx(kem: Kem, public: &Public, proof: Vec<u8>, notes: &[Note]) -> Tx {
    let outputs = public
        .commitments
        .iter()
        .zip(&public.amounts)
        .zip(notes)
        .map(|((c, &amount), note)| Output::seal(note, *c, amount, b""))
        .collect();
    Tx {
        version: kem.version(),
        nullifiers: public.nullifiers.clone(),
        outputs,
        fee: public.fee,
        set_digest: public.set_digest,
        valid_from: 0,
        valid_until: u32::MAX,
        proof,
    }
}

fn fill<const N: usize>(seed: u8) -> [u8; N] {
    core::array::from_fn(|i| seed.wrapping_add(i as u8))
}

pub fn demo_tx(n: usize, proof_len: usize) -> Tx {
    Tx {
        version: Kem::Hqc128.version(),
        nullifiers: (0..n).map(|i| fill(i as u8)).collect(),
        outputs: (0..n)
            .map(|i| {
                let s = 0x40 + i as u8;
                Output {
                    commitment: fill(s),
                    ciphertext: fill::<OUT_CIPHERTEXT_BYTES>(s.wrapping_add(1)).to_vec(),
                    view_tag: s,
                    masked_amount: fill(s.wrapping_add(2)),
                    encrypted_memo: fill(s.wrapping_add(3)),
                }
            })
            .collect(),
        fee: 10_000,
        set_digest: fill(0xAA),
        valid_from: 999_990,
        valid_until: 1_000_020,
        proof: vec![0u8; proof_len],
    }
}

pub struct WireRow {
    pub n: usize,
    pub metadata: usize,
    pub relay: usize,
    pub per_block: usize,
    pub per_block_pruned: usize,
}

pub fn measure(n: usize, proof_len: usize) -> WireRow {
    row(&demo_tx(n, proof_len))
}

pub fn row(tx: &Tx) -> WireRow {
    let n = tx.nullifiers.len();
    let relay = tx.serialize().len();
    let metadata = tx.metadata().len();
    let _ = tx.txid();
    let room = MAX_BLOCK - HEADER_LEN - 4;
    WireRow {
        n,
        metadata,
        relay,
        per_block: room / (4 + relay),
        per_block_pruned: room / (4 + metadata),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn real_send_serializes_parses_and_only_the_recipient_finds_it() {
        let prep = crate::prepare_seeded(&[3u8; 32], 2 * Kem::ALL.len(), None);
        for (i, kem) in Kem::ALL.into_iter().enumerate() {
            let me = kem_keygen(kem, &[5u8; 32]);
            let other = kem_keygen(kem, &[6u8; 32]);
            let (my_pk, other_pk) = (crate::owner_key(b"me"), crate::owner_key(b"other"));
            let notes = [Note::to(&me.public, [1u8; 32]), Note::to(&other.public, [2u8; 32])];
            assert_eq!(notes[0].ciphertext.len(), kem.ciphertext_bytes());
            let seeds = [notes[0].coin_seed(), notes[1].coin_seed()];
            let sent = crate::send(&prep, 2, 42, 2 * i, &[my_pk, other_pk], &seeds, || std::time::Duration::ZERO);
            let tx = build_tx(kem, &sent.public, sent.proof.clone(), &notes);
            let bytes = tx.serialize();
            let (back, used) = Tx::parse(&bytes).unwrap();
            assert_eq!(used, bytes.len());
            assert_eq!(back.kem(), kem);
            assert_eq!(back.serialize(), bytes);
            assert_eq!(back.metadata().len(), back.metadata_len());
            assert!(crate::verify_tx(&prep, &back));
            let mut bad = Tx::parse(&bytes).unwrap().0;
            bad.fee += 1;
            assert!(!crate::verify_tx(&prep, &bad));
            assert_eq!(scan(&me.secret, &my_pk, &back.outputs[0]), Scan::Mine(sent.public.amounts[0]));
            assert_ne!(scan(&me.secret, &my_pk, &back.outputs[1]), Scan::Mine(sent.public.amounts[1]));
            assert_eq!(scan(&other.secret, &other_pk, &back.outputs[1]), Scan::Mine(sent.public.amounts[1]));
            assert_eq!(sent.public.amounts.iter().sum::<u64>() + sent.public.fee, 2 * 5_000_000);
        }
    }
}
