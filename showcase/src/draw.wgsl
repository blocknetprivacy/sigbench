struct U {
    res: vec4<f32>,
    atlas: vec4<f32>,
    img: vec4<f32>,
    uvr: vec4<f32>,
    logo: vec4<f32>,
    tint: vec4<f32>,
    title: vec4<f32>,
    toggle: vec4<f32>,
    button: vec4<f32>,
};

@group(0) @binding(0) var<uniform> u: U;
@group(0) @binding(1) var font: texture_2d<f32>;
@group(0) @binding(2) var lin: sampler;
@group(0) @binding(3) var field: texture_2d<f32>;
@group(0) @binding(4) var near: sampler;

const QUAD = array<vec2<f32>, 6>(vec2<f32>(0.0, 0.0), vec2<f32>(1.0, 0.0), vec2<f32>(1.0, 1.0), vec2<f32>(0.0, 0.0), vec2<f32>(1.0, 1.0), vec2<f32>(0.0, 1.0));

fn to_clip(px: vec2<f32>) -> vec4<f32> {
    return vec4<f32>(px.x / u.res.x * 2.0 - 1.0, 1.0 - px.y / u.res.y * 2.0, 0.0, 1.0);
}

struct RIn {
    @location(0) pos: vec2<f32>,
    @location(1) size: vec2<f32>,
    @location(2) col: vec4<f32>,
};

struct ROut {
    @builtin(position) pos: vec4<f32>,
    @location(0) col: vec4<f32>,
};

@vertex
fn vs_rect(@builtin(vertex_index) vi: u32, r: RIn) -> ROut {
    var o: ROut;
    o.pos = to_clip(r.pos + QUAD[vi] * r.size);
    o.col = vec4<f32>(r.col.rgb * r.col.a, r.col.a);
    return o;
}

@fragment
fn fs_rect(i: ROut) -> @location(0) vec4<f32> {
    return i.col;
}

struct IOut {
    @builtin(position) pos: vec4<f32>,
    @location(0) uv: vec2<f32>,
};

@vertex
fn vs_image(@builtin(vertex_index) vi: u32) -> IOut {
    let c = QUAD[vi];
    var o: IOut;
    o.pos = to_clip(u.img.xy + c * u.img.zw);
    o.uv = mix(u.uvr.xy, u.uvr.zw, c);
    return o;
}

@fragment
fn fs_image(i: IOut) -> @location(0) vec4<f32> {
    let v = textureSample(field, near, i.uv).r;
    let c = u.tint.rgb * (0.10 + 0.9 * v * v);
    return vec4<f32>(c * u.tint.a, u.tint.a);
}

struct GIn {
    @location(0) pos: vec2<f32>,
    @location(1) size: vec2<f32>,
    @location(2) uv: vec4<f32>,
    @location(3) col: vec4<f32>,
};

struct GOut {
    @builtin(position) pos: vec4<f32>,
    @location(0) uv: vec2<f32>,
    @location(1) col: vec4<f32>,
};

@vertex
fn vs_glyph(@builtin(vertex_index) vi: u32, g: GIn) -> GOut {
    let c = QUAD[vi];
    var o: GOut;
    o.pos = to_clip(g.pos + c * g.size);
    o.uv = mix(g.uv.xy, g.uv.zw, c);
    o.col = g.col;
    return o;
}

@fragment
fn fs_glyph(i: GOut) -> @location(0) vec4<f32> {
    let a = textureSample(font, lin, i.uv).r * i.col.a;
    return vec4<f32>(i.col.rgb * a, a);
}

struct LOut {
    @builtin(position) pos: vec4<f32>,
    @location(0) uv: vec2<f32>,
};

@vertex
fn vs_logo(@builtin(vertex_index) vi: u32) -> LOut {
    let c = QUAD[vi];
    var o: LOut;
    o.pos = to_clip(u.logo.xy + c * u.logo.z);
    o.uv = c;
    return o;
}

fn capsule(p: vec2<f32>, a: vec2<f32>, b: vec2<f32>, r: f32) -> f32 {
    let pa = p - a;
    let ba = b - a;
    let h = clamp(dot(pa, ba) / dot(ba, ba), 0.0, 1.0);
    return length(pa - ba * h) - r;
}

fn rbox(p: vec2<f32>, half: vec2<f32>, r: f32) -> f32 {
    let q = abs(p) - half + vec2<f32>(r);
    return length(max(q, vec2<f32>(0.0))) + min(max(q.x, q.y), 0.0) - r;
}

@fragment
fn fs_logo(i: LOut) -> @location(0) vec4<f32> {
    let p = i.uv * 1080.0;
    let px = 1080.0 / u.logo.z;
    let square = rbox(p - vec2<f32>(540.0), vec2<f32>(540.0), 230.0);
    let mark = min(capsule(p, vec2<f32>(248.0, 832.0), vec2<f32>(832.0, 832.0), 122.0), capsule(p, vec2<f32>(540.0, 248.0), vec2<f32>(832.0, 540.0), 122.0));
    let inside = 1.0 - smoothstep(-px, px, square);
    let hole = 1.0 - smoothstep(-px, px, mark);
    let col = mix(vec3<f32>(0.40, 1.0, 0.0), vec3<f32>(0.0), hole);
    return vec4<f32>(col * inside, inside);
}

@group(0) @binding(5) var datatex: texture_2d<f32>;

struct DIn {
    @location(0) rect: vec4<f32>,
    @location(1) uvr: vec4<f32>,
    @location(2) prm: vec4<f32>,
    @location(3) dim: vec4<f32>,
};

struct DOut {
    @builtin(position) pos: vec4<f32>,
    @location(0) uv: vec2<f32>,
    @location(1) prm: vec4<f32>,
    @location(2) dim: vec4<f32>,
    @location(3) base: vec2<f32>,
};

@vertex
fn vs_data(@builtin(vertex_index) vi: u32, d: DIn) -> DOut {
    let c = QUAD[vi];
    var o: DOut;
    o.pos = to_clip(d.rect.xy + c * d.rect.zw);
    o.uv = c;
    o.prm = d.prm;
    o.dim = d.dim;
    o.base = d.uvr.xy;
    return o;
}

fn wit_col(sec: u32) -> vec3<f32> {
    switch sec {
        case 0u, 5u: { return vec3<f32>(0.78, 0.74, 0.66); }
        case 1u: { return vec3<f32>(0.20, 0.20, 0.19); }
        case 2u: { return vec3<f32>(0.42, 0.45, 0.50); }
        case 3u: { return vec3<f32>(0.40, 1.0, 0.0); }
        case 4u: { return vec3<f32>(0.32, 0.32, 0.31); }
        case 6u, 7u: { return vec3<f32>(0.16, 0.16, 0.15); }
        case 8u: { return vec3<f32>(1.0, 1.0, 1.0); }
        default: { return vec3<f32>(0.55, 0.53, 0.50); }
    }
}

fn proof_col(sec: u32) -> vec3<f32> {
    switch sec {
        case 0u: { return vec3<f32>(0.45, 0.43, 0.40); }
        case 2u: { return vec3<f32>(0.80, 0.77, 0.70); }
        case 3u, 1u: { return vec3<f32>(0.40, 1.0, 0.0); }
        default: { return vec3<f32>(0.25, 0.24, 0.22); }
    }
}

@fragment
fn fs_data(i: DOut) -> @location(0) vec4<f32> {
    let w = i.dim.x;
    let rows = i.dim.y;
    let total = i.dim.z;
    let col = floor(i.uv.x * w);
    let row = floor(i.uv.y * rows);
    let idx = row * w + col;
    if (idx >= total) { discard; }
    let tc = vec2<i32>(i32(i.base.x + col), i32(i.base.y + row));
    let tx = textureLoad(datatex, tc, 0);
    let mode = i.prm.x;
    let alpha = i.prm.w;
    var c = vec3<f32>(0.0);
    if (mode < 0.5) {
        if (row / rows > i.prm.z) { discard; }
        let masked = row / rows < i.prm.y;
        let sec = u32(tx.b * 255.0 + 0.5);
        if (masked) {
            if (tx.g < 0.5) { discard; }
            c = vec3<f32>(0.62, 0.60, 0.56);
        } else {
            if (tx.r < 0.5) { discard; }
            c = wit_col(sec);
        }
    } else {
        if (idx / total > i.prm.z) { discard; }
        let sec = u32(tx.b * 255.0 + 0.5);
        c = proof_col(sec) * (0.2 + 0.8 * tx.r);
    }
    return vec4<f32>(c * alpha, alpha);
}

const TITLE_N: f32 = 90000.0;
const TITLE_GLOW: f32 = 6000.0;
const TAU: f32 = 6.2831853;

fn pcg(v: u32) -> u32 {
    let s = v * 747796405u + 2891336453u;
    let w = ((s >> ((s >> 28u) + 4u)) ^ s) * 277803737u;
    return (w >> 22u) ^ w;
}

fn hv(v: u32) -> vec3<f32> {
    let a = pcg(v);
    let b = pcg(a);
    let c = pcg(b);
    return vec3<f32>(f32(a), f32(b), f32(c)) / 4294967295.0;
}

fn hl(i: vec3<f32>) -> f32 {
    let q = vec3<i32>(i);
    return f32(pcg(u32(q.x) * 1973u + u32(q.y) * 9277u + u32(q.z) * 26699u)) / 4294967295.0;
}

fn n3(p: vec3<f32>) -> f32 {
    let i = floor(p);
    var f = fract(p);
    f = f * f * (3.0 - 2.0 * f);
    let a = mix(mix(hl(i), hl(i + vec3<f32>(1.0, 0.0, 0.0)), f.x), mix(hl(i + vec3<f32>(0.0, 1.0, 0.0)), hl(i + vec3<f32>(1.0, 1.0, 0.0)), f.x), f.y);
    let b = mix(mix(hl(i + vec3<f32>(0.0, 0.0, 1.0)), hl(i + vec3<f32>(1.0, 0.0, 1.0)), f.x), mix(hl(i + vec3<f32>(0.0, 1.0, 1.0)), hl(i + vec3<f32>(1.0, 1.0, 1.0)), f.x), f.y);
    return mix(a, b, f.z);
}

fn flow(p: vec3<f32>) -> vec3<f32> {
    return vec3<f32>(n3(p + vec3<f32>(0.0, 31.7, 7.3)), n3(p + vec3<f32>(17.1, 0.0, 43.9)), n3(p + vec3<f32>(71.3, 13.7, 0.0))) - vec3<f32>(0.5);
}

fn rot2(v: vec2<f32>, a: f32) -> vec2<f32> {
    let c = cos(a);
    let s = sin(a);
    return vec2<f32>(c * v.x - s * v.y, s * v.x + c * v.y);
}

fn logo_pos(id: u32) -> vec3<f32> {
    var p = vec2<f32>(0.0);
    for (var k = 0u; k < 6u; k = k + 1u) {
        let r = hv(id * 7u + k * 977u + 13u);
        p = r.xy * 2.0 - vec2<f32>(1.0);
        let strokes = min(capsule(p, vec2<f32>(0.0, 0.541), vec2<f32>(0.541, 0.0), 0.2256), capsule(p, vec2<f32>(-0.541, -0.541), vec2<f32>(0.541, -0.541), 0.2256));
        if (rbox(p, vec2<f32>(1.0), 0.426) < 0.0 && strokes > 0.0) {
            break;
        }
    }
    return vec3<f32>(p * 0.92, (hv(id + 99u).x - 0.5) * 0.1);
}

fn block_pos(id: u32) -> vec3<f32> {
    let r = hv(id * 3u + 5u);
    let r2 = hv(id * 5u + 11u);
    let c = floor(r * 3.0) - vec3<f32>(1.0);
    let h = 0.18;
    var q = (step(vec3<f32>(0.5), r2) * 2.0 - vec3<f32>(1.0)) * h;
    let along = (hv(id + 7u).y * 2.0 - 1.0) * h;
    let axis = floor(hv(id + 17u).z * 3.0);
    if (axis < 0.5) {
        q.x = along;
    } else if (axis < 1.5) {
        q.y = along;
    } else {
        q.z = along;
    }
    return c * 0.56 + q;
}

fn cloud_pos(id: u32, t: f32) -> vec3<f32> {
    let r = hv(id * 11u + 3u);
    let a = r.x * TAU;
    let z = r.y * 2.0 - 1.0;
    let rr = sqrt(max(1.0 - z * z, 0.0));
    var s = vec3<f32>(cos(a) * rr, z, sin(a) * rr) * pow(r.z, 0.4) * 1.25;
    s = s + flow(s * 1.1 + vec3<f32>(0.0, t * 0.06, 0.0)) * 1.1;
    s.y = s.y * 0.75;
    return s;
}

struct TOut {
    @builtin(position) pos: vec4<f32>,
    @location(0) uv: vec2<f32>,
    @location(1) col: vec3<f32>,
    @location(2) k: vec2<f32>,
};

@vertex
fn vs_title(@builtin(vertex_index) vi: u32, @builtin(instance_index) ii: u32) -> TOut {
    let glow = ii == 1u || ii == 3u;
    let white_pass = ii >= 2u;
    var id = vi / 6u;
    if (glow) {
        id = id * 15u + 7u;
    }
    let corner = QUAD[vi % 6u] - vec2<f32>(0.5);
    let t = u.title.w;
    let h = hv(id).x;
    let cycle = t + 5.0 - 27.0 * floor((t + 5.0) / 27.0);
    let loose = step(0.94, hv(id + 71u).x);
    let to_logo = (1.0 - loose) * smoothstep(0.0, 1.0, clamp((cycle - 5.0 - h * 1.6) / 1.8, 0.0, 1.0));
    let to_block = smoothstep(0.0, 1.0, clamp((cycle - 16.0 - h * 1.6) / 1.8, 0.0, 1.0));
    let to_cloud = smoothstep(0.0, 1.0, clamp((cycle - 22.5 - h * 1.6) / 1.8, 0.0, 1.0));
    var pc = cloud_pos(id, t);
    let orbit = rot2(pc.xz, t * 0.15);
    pc = vec3<f32>(orbit.x, pc.y, orbit.y);
    let pl = logo_pos(id);
    var pb = block_pos(id);
    let bxz = rot2(pb.xz, t * 0.22);
    pb = vec3<f32>(bxz.x, pb.y, bxz.y);
    let bxy = rot2(pb.xy, 0.35);
    pb = vec3<f32>(bxy.x, bxy.y, pb.z);
    var p = mix(pc, pl, to_logo);
    p = mix(p, pb, to_block);
    p = mix(p, pc, to_cloud);
    let stir = max(max(sin(3.14159265 * to_logo), sin(3.14159265 * to_block)), sin(3.14159265 * to_cloud));
    p = p + flow(p * 1.7 + vec3<f32>(t * 0.15)) * (0.035 + 0.55 * stir);
    let sxz = rot2(p.xz, sin(t * 0.17) * 0.28);
    p = vec3<f32>(sxz.x, p.y, sxz.y);
    let syz = rot2(p.yz, sin(t * 0.13) * 0.12);
    p = vec3<f32>(p.x, syz.x, syz.y);
    let scale = u.title.z;
    let dist = 3.0 - p.z;
    let center = u.title.xy + vec2<f32>(p.x, -p.y) * scale * 3.0 / dist;
    let focus = 3.0 + 0.35 * sin(t * 0.23);
    let coc = abs(dist - focus) / dist * scale * 0.14;
    let base = max(1.8, scale * 0.0052);
    let power = clamp(3.0 * scale * scale / (TITLE_N * base * base), 0.03, 1.0);
    var size = min(base + coc, 40.0);
    var inten = power * base * base / (size * size);
    if (glow) {
        size = scale * 0.07 + coc;
        inten = 0.2 * TITLE_N * power * base * base * 0.55 / (TITLE_GLOW * 0.193 * size * size);
    }
    let lime = 1.0;
    let logo_w = to_logo * (1.0 - to_block);
    let fade = smoothstep(0.0, 1.2, t);
    var o: TOut;
    o.pos = to_clip(center + corner * size);
    o.uv = corner;
    let green = max(lime, logo_w);
    var tint = vec3<f32>(0.402, 1.0, 0.0) * green;
    if (white_pass) {
        tint = vec3<f32>(0.82, 0.789, 0.723) * (1.0 - green);
    }
    o.col = tint * inten * fade;
    o.k = vec2<f32>(coc, select(0.0, 1.0, glow));
    return o;
}

@fragment
fn fs_title(i: TOut) -> @location(0) vec4<f32> {
    let r = length(i.uv) * 2.0;
    var a = 0.0;
    if (i.k.y > 0.5) {
        a = exp(-4.0 * r * r) * (1.0 - smoothstep(0.85, 1.0, r));
    } else {
        a = 1.0 - smoothstep(0.72, 1.0, r);
        a = a * mix(1.0, 0.7 + 0.6 * smoothstep(0.5, 0.95, r), clamp(i.k.x / 8.0, 0.0, 1.0));
    }
    return vec4<f32>(i.col * a, 0.0);
}

@vertex
fn vs_clamp(@builtin(vertex_index) vi: u32) -> @builtin(position) vec4<f32> {
    let c = QUAD[vi];
    return vec4<f32>(c * 2.0 - vec2<f32>(1.0), 0.0, 1.0);
}

@fragment
fn fs_clamp() -> @location(0) vec4<f32> {
    return vec4<f32>(0.402, 1.0, 0.0, 1.0);
}

fn lin3(r: f32, g: f32, b: f32) -> vec3<f32> {
    return pow(vec3<f32>(r, g, b), vec3<f32>(2.2));
}

fn star5(q: vec2<f32>, r: f32) -> f32 {
    let k1 = vec2<f32>(0.809016994, -0.587785252);
    let k2 = vec2<f32>(-0.809016994, -0.587785252);
    var p = vec2<f32>(abs(q.x), q.y);
    p = p - 2.0 * max(dot(k1, p), 0.0) * k1;
    p = p - 2.0 * max(dot(k2, p), 0.0) * k2;
    p = vec2<f32>(abs(p.x), p.y - r);
    let ba = 0.382 * vec2<f32>(0.587785252, 0.809016994) - vec2<f32>(0.0, 1.0);
    let h = clamp(dot(p, ba) / dot(ba, ba), 0.0, r);
    return length(p - ba * h) * sign(p.y * ba.x - p.x * ba.y);
}

fn flag_us(uv: vec2<f32>) -> vec3<f32> {
    let stripe = floor(uv.y * 13.0);
    var c = mix(lin3(0.698, 0.132, 0.203), vec3<f32>(1.0), stripe % 2.0);
    if (uv.x < 0.4 && uv.y < 7.0 / 13.0) {
        c = lin3(0.235, 0.231, 0.431);
        let cell = uv / vec2<f32>(0.4, 7.0 / 13.0) * vec2<f32>(6.0, 5.0);
        let d = min(length(fract(cell) - vec2<f32>(0.5)), length(fract(cell + vec2<f32>(0.5)) - vec2<f32>(0.5)));
        c = mix(c, vec3<f32>(1.0), 1.0 - smoothstep(0.14, 0.24, d));
    }
    return c;
}

fn flag_cn(uv: vec2<f32>, px: f32) -> vec3<f32> {
    let q = vec2<f32>(uv.x * 30.0, uv.y * 20.0);
    var d = star5(vec2<f32>(q.x - 5.0, 5.0 - q.y), 3.0);
    d = min(d, star5(vec2<f32>(q.x - 10.0, 2.0 - q.y), 1.0));
    d = min(d, star5(vec2<f32>(q.x - 12.0, 4.0 - q.y), 1.0));
    d = min(d, star5(vec2<f32>(q.x - 12.0, 7.0 - q.y), 1.0));
    d = min(d, star5(vec2<f32>(q.x - 10.0, 9.0 - q.y), 1.0));
    return mix(lin3(0.933, 0.110, 0.145), vec3<f32>(1.0, 1.0, 0.0), 1.0 - smoothstep(-px, px, d));
}

struct FOut {
    @builtin(position) pos: vec4<f32>,
    @location(0) uv: vec2<f32>,
};

@vertex
fn vs_toggle(@builtin(vertex_index) vi: u32) -> FOut {
    let c = QUAD[vi];
    var o: FOut;
    o.pos = to_clip(u.toggle.xy + c * u.toggle.zw);
    o.uv = c;
    return o;
}

@fragment
fn fs_toggle(i: FOut) -> @location(0) vec4<f32> {
    let size = u.toggle.zw;
    let p = i.uv * size;
    let half = size.x * 0.5;
    let pill = rbox(p - size * 0.5, size * 0.5, size.y * 0.22);
    let left = p.x < half;
    let chinese = u.logo.w > 0.5;
    var c = vec3<f32>(0.0);
    var edge = 0.0;
    if (left) {
        c = flag_us(vec2<f32>(p.x / half, i.uv.y));
        edge = max(pill, p.x - half);
    } else {
        c = flag_cn(vec2<f32>((p.x - half) / half, i.uv.y), 20.0 / size.y);
        edge = max(pill, half - p.x);
    }
    c = vec3<f32>(0.402, 1.0, 0.0) * pow(dot(c, vec3<f32>(0.2126, 0.7152, 0.0722)), 0.8);
    let on = left != chinese;
    let line = size.y * 0.07;
    if (on) {
        let ring = smoothstep(-line - 1.0, -line + 1.0, edge);
        c = mix(c, vec3<f32>(0.402, 1.0, 0.0), ring);
    } else {
        c = c * 0.5;
    }
    let alpha = (1.0 - smoothstep(-1.0, 1.0, pill)) * smoothstep(1.2, 1.9, u.title.w);
    return vec4<f32>(c * alpha, alpha);
}

@vertex
fn vs_button(@builtin(vertex_index) vi: u32) -> FOut {
    let c = QUAD[vi];
    var o: FOut;
    o.pos = to_clip(u.button.xy + c * u.button.zw);
    o.uv = c;
    return o;
}

@fragment
fn fs_button(i: FOut) -> @location(0) vec4<f32> {
    let size = u.button.zw;
    let d = rbox(i.uv * size - size * 0.5, size * 0.5, u.toggle.w * 0.22);
    let alpha = (1.0 - smoothstep(-1.0, 1.0, d)) * smoothstep(1.2, 1.9, u.title.w);
    return vec4<f32>(vec3<f32>(0.402, 1.0, 0.0) * alpha, alpha);
}
