
use std::collections::{HashSet, VecDeque};
use std::sync::atomic::{AtomicU8, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::Instant;

use rand::rngs::{StdRng, SysRng};
use rand::{Rng, SeedableRng};
use sha3::{Digest, Sha3_256};
use vole::wire::{self, Kem, Note, Scan, Tx};

use crate::address;
use crate::mine;
use crate::pow;

pub const SCHEMES: usize = Kem::ALL.len();
pub const SHAPES: [usize; 4] = [2, 4, 8, 16];
pub const SHAPE_RUNS: [usize; 4] = [46, 18, 18, 18];
pub const SENDS_PER_SCHEME: usize = SHAPE_RUNS[0] + SHAPE_RUNS[1] + SHAPE_RUNS[2] + SHAPE_RUNS[3];
pub const SEND_RUNS: usize = SENDS_PER_SCHEME * SCHEMES;
pub const COINS_PER_SCHEME: usize = SHAPES[0] * SHAPE_RUNS[0] + SHAPES[1] * SHAPE_RUNS[1] + SHAPES[2] * SHAPE_RUNS[2] + SHAPES[3] * SHAPE_RUNS[3];
pub const POOL: usize = COINS_PER_SCHEME * SCHEMES;
pub const NSET: usize = 1 << 20;
pub const FIELD_W: usize = 1036;
pub const FIELD_H: usize = 1013;
pub const ETA: usize = 45;

pub const ADDRESS: usize = 0;
pub const SET: usize = 1;
pub const KEMS: usize = 2;
pub const SEND: usize = 3;
pub const SCAN: usize = 4;
pub const BLOCK: usize = 5;
pub const MINING: usize = 6;
pub const MINE_SECS: f64 = 3.0;
pub const REPORT: usize = 7;
pub const STEPS: [&str; 8] = ["Address", "Anonymity set", "Output encryption", "Send transaction", "Wallet scan", "Block", "Mining", "Report"];
pub const LIVE_STEPS: usize = 8;
const KEM_CTS: usize = 32;
const KEM_SECS: f64 = 3.0;
pub const KEM_SLICE_MS: u64 = 20;
const KEM_SHOW_EVERY: usize = 2;

pub struct AddrRes {
    pub wallets: Vec<address::Wallet>,
    pub traces: Vec<Vec<[u64; 25]>>,
    pub groups: Vec<Vec<u8>>,
}

pub struct SetRes {
    pub ms: f64,
    pub field: Vec<u8>,
    pub real: usize,
    pub commit: Vec<u8>,
    pub left: [bool; ETA],
    pub right: [bool; ETA],
}

#[derive(Default, Clone)]
pub struct ShapeStat {
    pub proof_bytes: usize,
    pub runs: u32,
    pub prove_sum: f64,
    pub verify_sum: f64,
    pub prove: Vec<f64>,
    pub verify: Vec<f64>,
}

impl ShapeStat {
    pub fn prove_ms(&self) -> f64 {
        self.prove_sum / self.runs.max(1) as f64
    }
    pub fn verify_ms(&self) -> f64 {
        self.verify_sum / self.runs.max(1) as f64
    }
}

pub struct SchemeStat {
    pub kem: Kem,
    pub sends: usize,
    pub sealed: usize,
    pub seal_us_sum: f64,
    pub tx2_bytes: usize,
    pub last_output: Vec<u8>,
}

impl SchemeStat {
    pub fn seal_us(&self) -> f64 {
        self.seal_us_sum / self.sealed.max(1) as f64
    }
}

pub struct ScanRes {
    #[allow(dead_code)]
    pub kem: Kem,
    pub ms: f64,
    pub marks: Vec<Scan>,
    pub mine: usize,
    pub expected: usize,
    pub tag_only: usize,
    pub ok: bool,
}

impl ScanRes {
    pub fn rate(&self) -> f64 {
        self.marks.len() as f64 / (self.ms / 1000.0).max(1e-9)
    }
}

pub struct KemPrep {
    pub kem: Kem,
    pub name: &'static str,
    pub cts: Vec<Vec<u8>>,
    pub secrets: Vec<Vec<u8>>,
}

pub struct KemRow {
    #[allow(dead_code)]
    pub name: &'static str,
    #[allow(dead_code)]
    pub key_bytes: usize,
    pub ct_bytes: usize,
    pub encaps_us: f64,
    pub decaps_us: f64,
    pub opened: usize,
    pub ok: bool,
    pub done_at: Instant,
}

impl KemRow {
    pub fn rate(&self) -> f64 {
        1e6 / self.decaps_us.max(1e-9)
    }
}

pub const CELL: usize = 1024;

pub struct BlockRes {
    pub kem: Kem,
    pub txs: Vec<(usize, usize)>,
    pub cells: Vec<Vec<u8>>,
    pub bytes: usize,
    pub checked: usize,
    pub check_ms: Option<f64>,
    pub pruned: usize,
    pub pruned_cells: Vec<u8>,
    pub kept: Vec<Vec<(u8, usize)>>,
    pub kept_bytes: [usize; 4],
    pub ok: bool,
    pub started_at: Instant,
    pub done_at: Option<Instant>,
}

pub const KEPT_OTHER: u8 = 0;
pub const KEPT_COMMITMENT: u8 = 1;
pub const KEPT_CIPHERTEXT: u8 = 2;
pub const KEPT_MEMO: u8 = 3;

fn kept_runs(tx: &Tx) -> Vec<(u8, usize)> {
    use vole::params::*;
    let mut runs = vec![(KEPT_OTHER, 1 + 4 + tx.nullifiers.len() * NULLIFIER_BYTES + 4)];
    for o in &tx.outputs {
        runs.push((KEPT_COMMITMENT, OUT_COMMITMENT_BYTES));
        runs.push((KEPT_CIPHERTEXT, o.ciphertext.len()));
        runs.push((KEPT_OTHER, OUT_VIEW_TAG_BYTES + OUT_AMOUNT_BYTES));
        runs.push((KEPT_MEMO, OUT_MEMO_BYTES));
    }
    runs.push((KEPT_OTHER, 8 + SET_DIGEST_BYTES + 4 + 4));
    assert_eq!(runs.iter().map(|r| r.1).sum::<usize>(), tx.metadata_len());
    runs
}

pub const FARADAY_V1_BLOCK_MIN: f64 = 10.0;
pub const FARADAY_V1_ONE_BUILDER_PER_BLOCK: usize = 15;
pub const FARADAY_V1_CAP_PER_BLOCK: usize = 64;

pub struct MineRun {
    pub place: &'static str,
    pub threads: usize,
    pub hashes: u64,
    pub secs: f64,
    pub best: [u8; 64],
    pub ok: bool,
    pub done: bool,
}

impl MineRun {
    pub fn rate(&self) -> f64 {
        self.hashes as f64 / self.secs.max(1e-9)
    }
}

pub struct Live {
    pub go: usize,
    pub addr: Option<Arc<AddrRes>>,
    pub set: Option<Arc<SetRes>>,
    pub stats: Vec<ShapeStat>,
    pub schemes: Vec<SchemeStat>,
    pub scheme_now: usize,
    pub sends: usize,
    pub last: usize,
    pub scans: Vec<Arc<ScanRes>>,
    pub kem_prep: Vec<KemPrep>,
    pub kems: Vec<KemRow>,
    pub blocks: Vec<BlockRes>,
    pub mine_input: Option<[u8; pow::PREFIX_LEN]>,
    pub mine: Vec<MineRun>,
    pub mine_total: usize,
    pub mine_nonce: u64,
    pub rain: VecDeque<[u8; 32]>,
    pub gpu: Option<String>,
    pub report: Option<ReportRes>,
}

pub struct ReportRes {
    pub path: String,
}

impl Live {
    pub fn done(&self, step: usize) -> bool {
        match step {
            ADDRESS => self.addr.is_some(),
            SET => self.set.is_some(),
            KEMS => self.kems.len() == SCHEMES,
            SEND => self.sends >= SEND_RUNS,
            SCAN => self.scans.len() == SCHEMES,
            BLOCK => self.blocks.len() == SCHEMES && self.blocks.iter().all(|b| b.check_ms.is_some()),
            MINING => self.mine_total > 0 && self.mine.len() == self.mine_total && self.mine.iter().all(|r| r.done),
            REPORT => self.report.is_some(),
            _ => false,
        }
    }

    pub fn send_rate(&self) -> f64 {
        let busy: f64 = self.stats.iter().map(|s| s.prove_sum + s.verify_sum).sum();
        self.sends as f64 / (busy / 1000.0).max(1e-9)
    }
}

pub struct Shared {
    pub live: Mutex<Live>,
    pub wake: Condvar,
    pub set_built: AtomicUsize,
    pub scan_marks: Vec<AtomicU8>,
    pub scan_opened: [AtomicUsize; SCHEMES],
    pub kem_progress: AtomicUsize,
    pub kem_show: [AtomicUsize; SCHEMES],
    pub kem_opened: [AtomicUsize; SCHEMES],
    pub block_gate: AtomicUsize,
}

pub const MARK_SKIP: u8 = 1;
pub const MARK_TAG_ONLY: u8 = 2;
pub const MARK_MINE: u8 = 3;

fn new_shared() -> Arc<Shared> {
    let schemes = Kem::ALL.into_iter().map(|kem| SchemeStat { kem, sends: 0, sealed: 0, seal_us_sum: 0.0, tx2_bytes: 0, last_output: Vec::new() }).collect();
    let live = Live {
        go: ADDRESS,
        addr: None,
        set: None,
        stats: vec![ShapeStat::default(); SHAPES.len()],
        schemes,
        scheme_now: 0,
        sends: 0,
        last: 0,
        scans: Vec::new(),
        kem_prep: Vec::new(),
        kems: Vec::new(),
        blocks: Vec::new(),
        mine_input: None,
        mine: Vec::new(),
        mine_total: 0,
        mine_nonce: 0,
        rain: VecDeque::new(),
        gpu: None,
        report: None,
    };
    Arc::new(Shared {
        live: Mutex::new(live),
        wake: Condvar::new(),
        set_built: AtomicUsize::new(0),
        scan_marks: (0..POOL).map(|_| AtomicU8::new(0)).collect(),
        scan_opened: std::array::from_fn(|_| AtomicUsize::new(0)),
        kem_progress: AtomicUsize::new(0),
        kem_show: std::array::from_fn(|_| AtomicUsize::new(0)),
        kem_opened: std::array::from_fn(|_| AtomicUsize::new(0)),
        block_gate: AtomicUsize::new(0),
    })
}

pub fn start() -> Arc<Shared> {
    let sh = new_shared();
    let worker = sh.clone();
    std::thread::spawn(move || run(&worker));
    sh
}

pub fn allow(sh: &Shared, step: usize) {
    let mut g = sh.live.lock().unwrap();
    g.go = g.go.max(step + 1);
    sh.wake.notify_all();
}

fn wait_for(sh: &Shared, step: usize) {
    let mut g = sh.live.lock().unwrap();
    while g.go <= step {
        g = sh.wake.wait(g).unwrap();
    }
}

fn ms_since(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1000.0
}

fn zero_cpu() -> std::time::Duration {
    std::time::Duration::ZERO
}

fn os_rng() -> StdRng {
    StdRng::try_from_rng(&mut SysRng).expect("OS randomness")
}

struct Drbg {
    seed: [u8; 32],
    ctr: u64,
}

impl Drbg {
    fn os() -> Drbg {
        let mut seed = [0u8; 32];
        os_rng().fill_bytes(&mut seed);
        Drbg { seed, ctr: 0 }
    }
    fn bytes(&mut self) -> [u8; 32] {
        self.ctr += 1;
        Sha3_256::new().chain_update(self.seed).chain_update(self.ctr.to_le_bytes()).finalize().into()
    }
    fn u64(&mut self) -> u64 {
        u64::from_le_bytes(self.bytes()[..8].try_into().unwrap())
    }
    fn bit(&mut self) -> bool {
        self.bytes()[0] & 1 == 1
    }
}

struct Sent {
    outputs: Vec<wire::Output>,
    expected: Vec<Option<u64>>,
    two: Vec<Vec<u8>>,
}

fn run(sh: &Shared) {
    let mut rng = Drbg::os();

    wait_for(sh, ADDRESS);
    let addr = Arc::new(address_step(&mut rng));
    sh.live.lock().unwrap().addr = Some(addr.clone());

    wait_for(sh, SET);
    let (prep, set) = set_step(sh, &mut rng);
    sh.live.lock().unwrap().set = Some(Arc::new(set));

    wait_for(sh, KEMS);
    kem_step(sh, &mut rng, &addr.wallets);

    wait_for(sh, SEND);
    let sent = send_step(sh, &mut rng, &prep, &addr.wallets);

    wait_for(sh, SCAN);
    for (si, (me, s)) in addr.wallets.iter().zip(&sent).enumerate() {
        let scan = scan_step(sh, si, me, &s.outputs, &s.expected);
        sh.live.lock().unwrap().scans.push(Arc::new(scan));
    }

    wait_for(sh, BLOCK);
    let mut root = [0u8; 32];
    for (si, (me, s)) in addr.wallets.iter().zip(&sent).enumerate() {
        while sh.block_gate.load(Ordering::Relaxed) < si {
            std::thread::sleep(std::time::Duration::from_millis(30));
        }
        let r = block_step(sh, &prep, si, me.keys.kem, &s.two);
        if si == 0 {
            root = r;
        }
    }

    wait_for(sh, MINING);
    mining_step(sh, root);

    wait_for(sh, REPORT);
    let report = crate::report::write(&sh.live.lock().unwrap());
    sh.live.lock().unwrap().report = Some(report);
}

fn mining_step(sh: &Shared, root: [u8; 32]) {
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_secs() as i64);
    let prefix = pow::Header { version: 1, height: 1, prev_hash: [0u8; 32], merkle_root: root, timestamp: now, difficulty: 1 }.serialize_for_pow();
    let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
    let gpu = mine::gpu_name();
    let mut plan: Vec<(&'static str, usize)> = vec![("one core", 1), ("all cores", cores)];
    if gpu.is_some() {
        plan.push(("GPU", 0));
    }
    {
        let mut g = sh.live.lock().unwrap();
        g.mine_input = Some(prefix);
        g.mine_total = plan.len();
        g.gpu = gpu;
    }
    for (place, threads) in plan {
        let idx = {
            let mut g = sh.live.lock().unwrap();
            g.mine.push(mine::new_run(place, threads));
            g.rain.clear();
            g.mine.len() - 1
        };
        if threads == 0 {
            if let Err(e) = mine::gpu(sh, idx, &prefix, MINE_SECS) {
                eprintln!("{e}");
                sh.live.lock().unwrap().mine[idx].ok = false;
            }
        } else {
            mine::cpu(sh, idx, &prefix, threads, MINE_SECS);
        }
        sh.live.lock().unwrap().mine[idx].done = true;
    }
}

fn address_step(rng: &mut Drbg) -> AddrRes {
    let seed = rng.bytes();
    let wallets: Vec<address::Wallet> = Kem::ALL.into_iter().map(|kem| address::wallet_for(kem, &seed)).collect();
    let traces = wallets
        .iter()
        .map(|wallet| {
            let mut msg = b"blocknet-address-v1".to_vec();
            msg.extend(&wallet.kem_key);
            msg.extend(&wallet.owner_key);
            let (hash, trace) = crate::sha3_trace(&msg);
            assert_eq!(hash, wallet.hash, "traced SHA3 must equal the real address hash");
            trace
        })
        .collect();
    let groups = wallets.iter().map(|w| w.address.bytes().map(|c| address::CHARSET.iter().position(|&x| x == c).unwrap() as u8).collect()).collect();
    AddrRes { wallets, traces, groups }
}

fn set_step(sh: &Shared, rng: &mut Drbg) -> (vole::Prepared, SetRes) {
    let prep = vole::prepare_seeded(&rng.bytes(), POOL, Some(&sh.set_built));
    sh.set_built.store(NSET, Ordering::Relaxed);
    let ms = vole::set_build_ms(&prep);
    let data = vole::set_data(&prep);
    let mut field = vec![0u8; FIELD_W * FIELD_H];
    for (i, px) in field.iter_mut().take(NSET).enumerate() {
        *px = data[i * 80];
    }
    let real = vole::real_index(&prep, 0);
    let commit = data[real * 80..real * 80 + 80].to_vec();
    let (left, right) = (crate::ball(real / FIELD_W), crate::ball(real % FIELD_W));
    (prep, SetRes { ms, field, real, commit, left, right })
}

fn kem_step(sh: &Shared, rng: &mut Drbg, wallets: &[address::Wallet]) {
    let mut encaps_us = Vec::new();
    let mut prep = Vec::new();
    for w in wallets {
        let t = Instant::now();
        let notes: Vec<Note> = (0..KEM_CTS).map(|_| Note::to(&w.keys.public, rng.bytes())).collect();
        encaps_us.push(t.elapsed().as_secs_f64() * 1e6 / KEM_CTS as f64);
        prep.push(KemPrep { kem: w.keys.kem, name: w.keys.kem.name(), secrets: notes.iter().map(|n| n.secret.to_vec()).collect(), cts: notes.into_iter().map(|n| n.ciphertext).collect() });
    }
    let cts: Vec<Vec<Vec<u8>>> = prep.iter().map(|p| p.cts.clone()).collect();
    let secrets: Vec<Vec<Vec<u8>>> = prep.iter().map(|p| p.secrets.clone()).collect();
    sh.live.lock().unwrap().kem_prep = prep;

    let ok: Vec<bool> = wallets.iter().enumerate().map(|(i, w)| (0..KEM_CTS).all(|j| Note::open(&w.keys.secret, &cts[i][j]).secret[..] == secrets[i][j][..])).collect();
    let slice = std::time::Duration::from_millis(KEM_SLICE_MS);
    let mut spent = [0f64; SCHEMES];
    let mut opened = [0usize; SCHEMES];
    let mut turn = 0usize;
    while spent[SCHEMES - 1] < KEM_SECS {
        for (i, w) in wallets.iter().enumerate() {
            if turn % KEM_SHOW_EVERY == 0 {
                sh.kem_show[i].store(opened[i] % KEM_CTS, Ordering::Relaxed);
            }
            let t = Instant::now();
            while t.elapsed() < slice {
                std::hint::black_box(Note::open(&w.keys.secret, std::hint::black_box(&cts[i][opened[i] % KEM_CTS])).secret);
                opened[i] += 1;
                sh.kem_opened[i].store(opened[i], Ordering::Relaxed);
            }
            spent[i] += t.elapsed().as_secs_f64();
        }
        turn += 1;
        sh.kem_progress.store(((spent[SCHEMES - 1] / KEM_SECS).min(1.0) * 1000.0) as usize, Ordering::Relaxed);
    }
    let done_at = Instant::now();
    let mut g = sh.live.lock().unwrap();
    for (i, w) in wallets.iter().enumerate() {
        let kem = w.keys.kem;
        g.kems.push(KemRow { name: kem.name(), key_bytes: kem.key_bytes(), ct_bytes: kem.ciphertext_bytes(), encaps_us: encaps_us[i], decaps_us: spent[i] * 1e6 / opened[i].max(1) as f64, opened: opened[i], ok: ok[i], done_at });
    }
}

fn send_step(sh: &Shared, rng: &mut Drbg, prep: &vole::Prepared, wallets: &[address::Wallet]) -> Vec<Sent> {
    let mut all = Vec::new();
    let mut coin = 0;
    let flips: Vec<bool> = (0..COINS_PER_SCHEME).map(|_| rng.bit()).collect();
    for (si, me) in wallets.iter().enumerate() {
        let mut flip = 0usize;
        let kem = me.keys.kem;
        let other = address::wallet_for(kem, &rng.bytes());
        sh.live.lock().unwrap().scheme_now = si;
        let mut sent = Sent { outputs: Vec::new(), expected: Vec::new(), two: Vec::new() };
        for round in 0..SHAPE_RUNS.iter().copied().max().unwrap_or(0) {
            for (i, &n) in SHAPES.iter().enumerate() {
                if round >= SHAPE_RUNS[i] {
                    continue;
                }
                let (mut to, mut seeds, mut notes, mut mine) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
                let mut seal = std::time::Duration::ZERO;
                for _ in 0..n {
                    let ours = flips[flip];
                    flip += 1;
                    let recipient = if ours { me } else { &other };
                    let m = rng.bytes();
                    let t = Instant::now();
                    let note = Note::to(&recipient.keys.public, m);
                    seal += t.elapsed();
                    to.push(recipient.owner_key);
                    seeds.push(note.coin_seed());
                    notes.push(note);
                    mine.push(ours);
                }
                let proved = vole::send(prep, n, rng.u64(), coin, &to, &seeds, zero_cpu);
                coin += n;
                let bytes = wire::build_tx(kem, &proved.public, proved.proof, &notes).serialize();
                let (tx, _) = Tx::parse(&bytes).expect("a sent transaction parses");
                let last_output = tx.outputs.last().map(|o| {
                    let mut b = Vec::with_capacity(kem.output_bytes());
                    b.extend_from_slice(&o.commitment);
                    b.extend_from_slice(&o.ciphertext);
                    b.push(o.view_tag);
                    b.extend_from_slice(&o.masked_amount);
                    b.extend_from_slice(&o.encrypted_memo);
                    b
                });
                for (k, o) in tx.outputs.into_iter().enumerate() {
                    sent.outputs.push(o);
                    sent.expected.push(mine[k].then_some(proved.public.amounts[k]));
                }
                let tx_bytes = bytes.len();
                if n == 2 {
                    sent.two.push(bytes);
                }
                let m = &proved.measure;
                let mut g = sh.live.lock().unwrap();
                g.last = i;
                g.sends += 1;
                let sc = &mut g.schemes[si];
                sc.sends += 1;
                sc.sealed += n;
                sc.seal_us_sum += seal.as_secs_f64() * 1e6;
                if n == 2 {
                    sc.tx2_bytes = tx_bytes;
                }
                if let Some(b) = last_output {
                    sc.last_output = b;
                }
                let st = &mut g.stats[i];
                st.proof_bytes = m.proof_bytes;
                st.runs += 1;
                st.prove_sum += m.prove_wall.as_secs_f64() * 1e3;
                st.verify_sum += m.verify_wall.as_secs_f64() * 1e3;
                st.prove.push(m.prove_wall.as_secs_f64() * 1e3);
                st.verify.push(m.verify_wall.as_secs_f64() * 1e3);
            }
        }
        all.push(sent);
    }
    all
}

fn scan_step(sh: &Shared, si: usize, me: &address::Wallet, outputs: &[wire::Output], expected: &[Option<u64>]) -> ScanRes {
    let t = Instant::now();
    let mut marks: Vec<Scan> = Vec::with_capacity(outputs.len());
    for (i, o) in outputs.iter().enumerate() {
        let m = wire::scan(&me.keys.secret, &me.owner_key, o);
        if let Some(slot) = sh.scan_marks.get(si * COINS_PER_SCHEME + i) {
            slot.store(
                match m {
                    Scan::Mine(_) => MARK_MINE,
                    Scan::TagOnly => MARK_TAG_ONLY,
                    Scan::Skip => MARK_SKIP,
                },
                Ordering::Relaxed,
            );
        }
        sh.scan_opened[si].store(i + 1, Ordering::Relaxed);
        marks.push(m);
    }
    let ms = ms_since(t);
    let ok = marks.iter().zip(expected).all(|(m, e)| match (m, e) {
        (Scan::Mine(a), Some(b)) => a == b,
        (Scan::Mine(_), None) | (_, Some(_)) => false,
        _ => true,
    });
    let mine = marks.iter().filter(|m| matches!(m, Scan::Mine(_))).count();
    let tag_only = marks.iter().filter(|m| **m == Scan::TagOnly).count();
    ScanRes { kem: me.keys.kem, ms, marks, mine, expected: expected.iter().flatten().count(), tag_only, ok }
}

fn block_step(sh: &Shared, prep: &vole::Prepared, si: usize, kem: Kem, two: &[Vec<u8>]) -> [u8; 32] {
    let proof_part = 4 + vole::proof_bytes(2);
    let room = wire::MAX_BLOCK - wire::HEADER_LEN - 4;
    let mut body = Vec::new();
    let mut txs = Vec::new();
    let mut cells = Vec::new();
    let mut root = Sha3_256::new();
    for b in two {
        if body.len() + b.len() > room {
            break;
        }
        body.extend_from_slice(b);
        txs.push((b.len() - proof_part, proof_part));
        cells.push(b.chunks(CELL).map(|c| c[0]).collect());
        root.update(Sha3_256::digest(b));
    }
    let digest = Tx::parse(&two[0]).unwrap().0.set_digest;
    let mut block = Vec::with_capacity(wire::MAX_BLOCK);
    block.extend_from_slice(&4u32.to_le_bytes());
    block.extend_from_slice(&1u64.to_le_bytes());
    block.extend_from_slice(&[0u8; 32]);
    block.extend_from_slice(&root.finalize());
    block.extend_from_slice(&digest);
    block.extend_from_slice(&[0u8; 24]);
    assert_eq!(block.len(), wire::HEADER_LEN);
    block.extend_from_slice(&(txs.len() as u32).to_le_bytes());
    block.extend_from_slice(&body);
    let count = txs.len();
    sh.live.lock().unwrap().blocks.push(BlockRes { kem, txs, cells, bytes: block.len(), checked: 0, check_ms: None, pruned: 0, pruned_cells: Vec::new(), kept: Vec::new(), kept_bytes: [0; 4], ok: false, started_at: Instant::now(), done_at: None });

    let t = Instant::now();
    let header = &block[..wire::HEADER_LEN];
    let mut at = wire::HEADER_LEN;
    let n = u32::from_le_bytes(block[at..at + 4].try_into().unwrap()) as usize;
    at += 4;
    let mut ok = n == count;
    let mut seen = HashSet::new();
    let mut root = Sha3_256::new();
    let mut pruned = header.to_vec();
    pruned.extend_from_slice(&(n as u32).to_le_bytes());
    let mut kept = Vec::new();
    let mut kept_bytes = [0usize; 4];
    kept_bytes[KEPT_OTHER as usize] = pruned.len();
    for _ in 0..n {
        let Some((tx, used)) = Tx::parse(&block[at..]) else {
            ok = false;
            break;
        };
        root.update(Sha3_256::digest(&block[at..at + used]));
        at += used;
        ok &= tx.kem() == kem;
        ok &= tx.set_digest[..] == header[76..108];
        ok &= tx.nullifiers.iter().all(|nf| seen.insert(*nf));
        ok &= vole::verify_tx(prep, &tx);
        pruned.extend_from_slice(&tx.metadata());
        let runs = kept_runs(&tx);
        for &(kind, len) in &runs {
            kept_bytes[kind as usize] += len;
        }
        kept.push(runs);
        sh.live.lock().unwrap().blocks[si].checked += 1;
    }
    ok &= at == block.len() && root.finalize().as_slice() == &header[44..76];
    let check_ms = ms_since(t);
    let mut g = sh.live.lock().unwrap();
    let b = &mut g.blocks[si];
    b.ok = ok;
    b.pruned = pruned.len();
    b.kept = kept;
    b.kept_bytes = kept_bytes;
    b.pruned_cells = pruned.chunks(CELL).map(|c| c[0]).collect();
    b.check_ms = Some(check_ms);
    b.done_at = Some(Instant::now());
    header[44..76].try_into().unwrap()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "about 20 s: run with --ignored"]
    fn mining_runs_and_the_gpu_matches_the_cpu() {
        let sh = new_shared();
        mining_step(&sh, [7u8; 32]);
        let g = sh.live.lock().unwrap();
        assert!(g.done(MINING));
        for r in &g.mine {
            println!("BLAKE2b-512 {} x{}: {:.2} MH/s, best {} zero bits, ok {}", r.place, r.threads, r.rate() / 1e6, pow::zero_bits(&r.best), r.ok);
            assert!(r.ok && r.hashes > 0);
        }
    }

    #[test]
    #[ignore = "about 100 s: run with --ignored"]
    fn every_step_runs_and_checks_out() {
        let sh = start();
        sh.block_gate.store(SCHEMES, Ordering::Relaxed);
        allow(&sh, MINING);
        loop {
            std::thread::sleep(std::time::Duration::from_millis(200));
            let g = sh.live.lock().unwrap();
            if g.done(MINING) {
                println!("{}", crate::report::text(&g));
                println!("set {:.0} ms; sends {}", g.set.as_ref().unwrap().ms, g.sends);
                assert_eq!(g.set.as_ref().unwrap().field.len(), FIELD_W * FIELD_H, "the field texture is the full grid");
                assert_eq!(g.sends, SEND_RUNS);
                assert_eq!(g.kems.len(), SCHEMES);
                for (si, kem) in Kem::ALL.into_iter().enumerate() {
                    let (k, sc, s, b) = (&g.kems[si], &g.schemes[si], &g.scans[si], &g.blocks[si]);
                    println!("{}: key {} B, ciphertext {} B, encaps {:.0} us, decaps {:.0} us, {:.0}/s, ok {}", k.name, k.key_bytes, k.ct_bytes, k.encaps_us, k.decaps_us, k.rate(), k.ok);
                    println!("  sends {}, seal {:.0} us per output, 2/2 tx {} B, output {} B", sc.sends, sc.seal_us(), sc.tx2_bytes, sc.last_output.len());
                    println!("  scan {} outputs, {} mine of {}, {} tag-only, {:.0}/s", s.marks.len(), s.mine, s.expected, s.tag_only, s.rate());
                    println!("  block {} tx, {} B, checked in {:.0} ms, pruned {} B", b.txs.len(), b.bytes, b.check_ms.unwrap(), b.pruned);
                    assert!(k.ok && s.ok && b.ok);
                    assert_eq!((k.name, sc.kem, s.kem, b.kem), (kem.name(), kem, kem, kem));
                    assert_eq!(sc.sends, SENDS_PER_SCHEME);
                    assert_eq!(sc.last_output.len(), kem.output_bytes());
                    assert_eq!(s.marks.len(), COINS_PER_SCHEME);
                    assert_eq!(s.expected, g.scans[0].expected, "every scheme sends the same outputs to this wallet");
                    assert_eq!(b.checked, b.txs.len());
                    assert!(b.txs.len() < SHAPE_RUNS[0], "the block must be full, not short of real transactions");
                }
                return;
            }
        }
    }
}
