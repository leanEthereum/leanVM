//! The signer on a Metal GPU: the library compiled from source at run time, one command buffer per signature, one
//! dispatch per dependency level.

use lean_sphincs::internals::*;
use lean_sphincs::{Message, SIG_SIZE, SecretKey};
use metal::foreign_types::ForeignTypeRef;
use metal::*;
use objc::runtime::Object;
use objc::{msg_send, sel, sel_impl};

use crate::{Kdf, Top, key_values};

/// 32-bit words in a digest.
const W: usize = 5;
/// The one-time keys a signature walks: the two lower trees' 32 each and the top signing key.
const KEYS: usize = 65;
const FORS_NODES: usize = 2047;
const LOWER_NODES: usize = 63;
/// Words of `sphincs.metal`'s `outs`: the FORS key, the 17 opened secrets, 3 encoding counters, the randomizer attempt.
const OUTS: usize = (1 + FORS_TREES) * W + 4;
/// Threads of the randomizer search and of each layer's encoding search.
const SEARCH_THREADS: usize = 4096;
/// Threads per FORS tree's threadgroup.
const FORS_TG: usize = 256;
/// Threads per chain threadgroup: small, so the chains spread over every GPU core.
const CHAIN_TG: usize = 32;

/// A signature's parameters, as `sphincs.metal`'s `Sig`: the host writes the key, the message's first randomizer and
/// the digest's block without it; `sign_params` writes the index's keys and the picked FORS leaves.
#[repr(C)]
#[derive(Clone, Copy)]
struct SigParams {
    p: [u32; 5],
    seed: [u32; 8],
    leaf: [u32; 3],
    picked: [u32; 17],
    pad: u32,
    tree: [u64; 3],
    block: [u64; 17],
    r0: [u32; 5],
    pad2: u32,
}
const _: () = assert!(size_of::<SigParams>() == 320);

fn words<const K: usize>(bytes: &[u8]) -> [u32; K] {
    core::array::from_fn(|w| u32::from_le_bytes(*bytes[4 * w..].first_chunk().unwrap()))
}

fn digest_at(words: &[u32], at: usize) -> Digest {
    let mut d = [0u8; N];
    for (w, chunk) in d.as_chunks_mut::<4>().0.iter_mut().enumerate() {
        chunk.copy_from_slice(&words[at * W + w].to_le_bytes());
    }
    d
}

/// Keccak-f\[1600\] on a state in the bit-interleaved form, lane `i` as `(e[i], o[i])`, its even and odd bits: a 64-bit
/// rotation is two 32-bit ones.
fn keccak_source() -> String {
    const RC: [u64; 24] = [
        0x0000000000000001,
        0x0000000000008082,
        0x800000000000808A,
        0x8000000080008000,
        0x000000000000808B,
        0x0000000080000001,
        0x8000000080008081,
        0x8000000000008009,
        0x000000000000008A,
        0x0000000000000088,
        0x0000000080008009,
        0x000000008000000A,
        0x000000008000808B,
        0x800000000000008B,
        0x8000000000008089,
        0x8000000000008003,
        0x8000000000008002,
        0x8000000000000080,
        0x000000000000800A,
        0x800000008000000A,
        0x8000000080008081,
        0x8000000000008080,
        0x0000000080000001,
        0x8000000080008008,
    ];
    let half = |c: u64, bit: u32| (0..32).fold(0u32, |acc, i| acc | ((((c >> (2 * i + bit)) & 1) as u32) << i));
    let table = |bit| RC.map(|c| format!("0x{:08x}u", half(c, bit))).join(",");
    let mut s = format!(
        "constant uint KRC_E[24] = {{{}}};\nconstant uint KRC_O[24] = {{{}}};\n",
        table(0),
        table(1)
    );
    s += "inline uint rotl32(uint x, uint n) { return n == 0 ? x : ((x << n) | (x >> (32u - n))); }\n";
    s += "inline void keccak_f_il(thread uint *e, thread uint *o) {\n  #pragma clang loop unroll(disable)\n";
    s += "  for (uint r = 0; r < 24; r++) {\n";
    for x in 0..5 {
        for h in ["e", "o"] {
            s += &format!(
                "    uint c{h}{x} = {h}[{x}] ^ {h}[{}] ^ {h}[{}] ^ {h}[{}] ^ {h}[{}];\n",
                x + 5,
                x + 10,
                x + 15,
                x + 20
            );
        }
    }
    for x in 0..5 {
        let (p, n) = ((x + 4) % 5, (x + 1) % 5);
        s += &format!("    uint de{x} = ce{p} ^ rotl32(co{n}, 1u);\n    uint do{x} = co{p} ^ ce{n};\n");
    }
    for i in 0..25 {
        let (x, y) = (i % 5, i / 5);
        let j = y + 5 * ((2 * x + 3 * y) % 5);
        let n = keccak256::RHO[i];
        let (se, so) = (format!("(e[{i}] ^ de{x})"), format!("(o[{i}] ^ do{x})"));
        s += &if n.is_multiple_of(2) {
            format!(
                "    uint be{j} = rotl32({se}, {}u); uint bo{j} = rotl32({so}, {}u);\n",
                n / 2,
                n / 2
            )
        } else {
            format!(
                "    uint be{j} = rotl32({so}, {}u); uint bo{j} = rotl32({se}, {}u);\n",
                n.div_ceil(2),
                n / 2
            )
        };
    }
    for i in 0..25 {
        let (a, b) = ((i + 1) % 5 + i / 5 * 5, (i + 2) % 5 + i / 5 * 5);
        s += &format!("    e[{i}] = be{i} ^ (~be{a} & be{b}); o[{i}] = bo{i} ^ (~bo{a} & bo{b});\n");
    }
    s + "    e[0] ^= KRC_E[r]; o[0] ^= KRC_O[r];\n  }\n}\n"
}

fn size(w: usize) -> MTLSize {
    MTLSize::new(w as u64, 1, 1)
}

fn write<T: Copy>(b: &BufferRef, at: usize, data: &[T]) {
    // SAFETY: every buffer is shared memory sized for its largest use, and nothing on the GPU runs while the host writes.
    unsafe { std::ptr::copy_nonoverlapping(data.as_ptr(), (b.contents() as *mut T).add(at), data.len()) }
}

fn read<T: Copy>(b: &BufferRef, at: usize, len: usize) -> &[T] {
    // SAFETY: as `write`, read after the command buffer completed.
    unsafe { std::slice::from_raw_parts((b.contents() as *const T).add(at), len) }
}

/// `GPUEndTime - GPUStartTime` of a completed command buffer, in seconds.
fn gpu_seconds(cb: &CommandBufferRef) -> f64 {
    let obj = cb.as_ptr() as *mut Object;
    // SAFETY: both are `CFTimeInterval` properties of `MTLCommandBuffer`.
    let (start, end): (f64, f64) = unsafe { (msg_send![obj, GPUStartTime], msg_send![obj, GPUEndTime]) };
    end - start
}

/// Every dispatch before it completes, its buffer writes visible, before any after it starts.
fn barrier(enc: &ComputeCommandEncoderRef) {
    let obj = enc.as_ptr() as *mut Object;
    // SAFETY: `memoryBarrierWithScope:` of a concurrent `MTLComputeCommandEncoder`, scope `MTLBarrierScopeBuffers`.
    let _: () = unsafe { msg_send![obj, memoryBarrierWithScope: 1u64] };
}

struct Pipelines {
    randomizer: ComputePipelineState,
    params: ComputePipelineState,
    secrets: ComputePipelineState,
    fors: ComputePipelineState,
    chains: ComputePipelineState,
    lower: ComputePipelineState,
    fors_pk: ComputePipelineState,
    encode: ComputePipelineState,
}

pub struct GpuSigner {
    device: Device,
    queue: CommandQueue,
    p: Pipelines,
    sk_seed: SecretKey,
    sk_prf: [u8; 32],
    pk_seed: PkSeed,
    tops: [Top; 2],
    params: Buffer,
    fstream: Buffer,
    wstream: Buffer,
    fnodes: Buffer,
    ends: Buffer,
    kept: Buffer,
    lower: Buffer,
    outs: Buffer,
}

impl GpuSigner {
    /// The signer of `sk_seed` on the system's GPU, the top layer's path read from `tops`, one per [`Kdf`] in order.
    pub fn new(sk_seed: &SecretKey, tops: [Top; 2]) -> Self {
        let device = Device::system_default().expect("a Metal device");
        let queue = device.new_command_queue();
        let source = format!(
            "#include <metal_stdlib>\nusing namespace metal;\n{}\n{}",
            keccak_source(),
            include_str!("sphincs.metal")
        );
        let library = device
            .new_library_with_source(&source, &CompileOptions::new())
            .expect("the shaders compile");
        let pipeline = |name: &str| {
            let f = library.get_function(name, None).unwrap();
            device.new_compute_pipeline_state_with_function(&f).unwrap()
        };
        let p = Pipelines {
            randomizer: pipeline("sign_randomizer"),
            params: pipeline("sign_params"),
            secrets: pipeline("sign_secrets"),
            fors: pipeline("sign_fors"),
            chains: pipeline("sign_chains"),
            lower: pipeline("sign_lower"),
            fors_pk: pipeline("sign_fors_pk"),
            encode: pipeline("sign_encode"),
        };
        assert!(p.fors.max_total_threads_per_threadgroup() as usize >= FORS_TG);
        let buffer = |words: usize| device.new_buffer(4 * words as u64, MTLResourceOptions::StorageModeShared);
        let (pk_seed, sk_prf) = key_values(sk_seed);
        Self {
            params: buffer(size_of::<SigParams>() / 4),
            fstream: buffer(2 * FORS_TREES * 171 * 17),
            wstream: buffer(2 * KEYS * 7 * 17),
            fnodes: buffer(FORS_TREES * FORS_NODES * W),
            ends: buffer(KEYS * V * W),
            kept: buffer(3 * CHAIN_LEN * V * W),
            lower: buffer(2 * LOWER_NODES * W),
            outs: buffer(OUTS),
            device,
            queue,
            p,
            sk_seed: *sk_seed,
            sk_prf,
            pk_seed,
            tops,
        }
    }

    /// The GPU's name.
    pub fn name(&self) -> String {
        self.device.name().to_string()
    }

    /// Signs `m` with the secrets of `kdf`, in one command buffer. Returns the signature and the GPU time in seconds.
    pub fn sign(&self, kdf: Kdf, m: &Message) -> ([u8; SIG_SIZE], f64) {
        let (pk, root) = (&self.pk_seed, &self.tops[kdf as usize].root);
        let r0: Digest = keccak256::truncate(keccak256::hash_secret(&[&self.sk_prf, pk, &FRAME, m]));
        let block: Vec<u8> = keccak256::pad(&digest_input(&[0; N], pk, root, m)).collect();
        assert_eq!(block.len(), keccak256::RATE);
        let params = SigParams {
            p: words(pk),
            seed: words(&self.sk_seed),
            leaf: [0; 3],
            picked: [0; 17],
            pad: 0,
            tree: [0; 3],
            block: core::array::from_fn(|i| u64::from_le_bytes(*block[8 * i..].first_chunk().unwrap())),
            r0: words(&r0),
            pad2: 0,
        };
        write(&self.params, 0, &[params]);
        write(&self.outs, (1 + FORS_TREES) * W, &[u32::MAX; 4]);
        let kdf6 = u32::from(kdf == Kdf::Kdf6);
        let (fors_jobs, wots_jobs) = match kdf {
            Kdf::Today => (FORS_TREES, KEYS),
            Kdf::Kdf6 => (FORS_TREES * 171, KEYS * 7),
        };

        let cb = self.queue.new_command_buffer();
        let enc = cb.compute_command_encoder_with_dispatch_type(MTLDispatchType::Concurrent);
        let buffers = [
            &self.params,
            &self.params,
            &self.fstream,
            &self.wstream,
            &self.fnodes,
            &self.ends,
            &self.kept,
            &self.outs,
            &self.lower,
        ];
        for (b, buf) in buffers.into_iter().enumerate().filter(|&(b, _)| b != 1) {
            enc.set_buffer(b as u64, Some(buf), 0);
        }
        enc.set_bytes(1, 4, &kdf6 as *const u32 as *const _);
        let run = |p: &ComputePipelineState, threads: usize, group: usize| {
            enc.set_compute_pipeline_state(p);
            enc.dispatch_threads(size(threads), size(group));
        };
        run(&self.p.randomizer, SEARCH_THREADS, 64);
        barrier(enc);
        run(&self.p.params, 1, 1);
        barrier(enc);
        run(&self.p.secrets, fors_jobs.next_multiple_of(32) + wots_jobs, 32);
        barrier(enc);
        enc.set_compute_pipeline_state(&self.p.fors);
        enc.dispatch_thread_groups(size(FORS_TREES), size(FORS_TG));
        run(&self.p.chains, KEYS * V, CHAIN_TG);
        barrier(enc);
        enc.set_compute_pipeline_state(&self.p.lower);
        enc.dispatch_thread_groups(size(2), size(32));
        run(&self.p.fors_pk, 1, 1);
        barrier(enc);
        run(&self.p.encode, 3 * SEARCH_THREADS, 64);
        enc.end_encoding();
        cb.commit();
        cb.wait_until_completed();
        (self.assemble(&self.tops[kdf as usize], m, &r0), gpu_seconds(cb))
    }

    /// The signature of `m` from the GPU's outputs, `top` the key's top tree, `r0` its first randomizer.
    fn assemble(&self, top: &Top, m: &Message, r0: &Digest) -> [u8; SIG_SIZE] {
        let outs = read::<u32>(&self.outs, 0, OUTS);
        let fnodes = read::<u32>(&self.fnodes, 0, FORS_TREES * FORS_NODES * W);
        let lower = read::<u32>(&self.lower, 0, 2 * LOWER_NODES * W);
        let kept = read::<u32>(&self.kept, 0, 3 * CHAIN_LEN * V * W);
        let r = randomizer_plus(r0, outs[OUTS - 1]);
        let (idx, picked) = digest_fields(&message_digest(&r, &self.pk_seed, &top.root, m));
        let keys: [OtsKey; LAYERS] = core::array::from_fn(|l| OtsKey::of_index(l, idx));
        let mut out = [0u8; SIG_SIZE];
        let mut at = 0;
        let mut put = |bytes: &[u8]| {
            out[at..at + bytes.len()].copy_from_slice(bytes);
            at += bytes.len();
        };
        put(&r);
        for (c, &leaf) in picked.iter().enumerate() {
            put(&digest_at(outs, 1 + c));
            for z in 0..FORS_HEIGHT {
                let level = c * FORS_NODES + (2048 - (2048 >> z));
                put(&digest_at(fnodes, level + ((leaf >> z) ^ 1)));
            }
        }
        let signed = [
            digest_at(outs, 0),
            digest_at(lower, 62),
            digest_at(lower, LOWER_NODES + 62),
        ];
        for l in 0..LAYERS {
            let c = outs[(1 + FORS_TREES) * W + l];
            put(&c.to_be_bytes());
            let x = codeword(&encoding(&self.pk_seed, &keys[l], &signed[l], c)).expect("a codeword");
            for (i, &d) in x.iter().enumerate() {
                put(&digest_at(kept, (l * CHAIN_LEN + d as usize) * V + i));
            }
            let leaf = keys[l].leaf as usize;
            if l < 2 {
                for z in 0..LAYER_HEIGHTS[l] {
                    put(&digest_at(
                        lower,
                        l * LOWER_NODES + (64 - (64 >> z)) + ((leaf >> z) ^ 1),
                    ));
                }
            } else {
                put(top.path(keys[l].leaf).as_flattened());
            }
        }
        out
    }
}

/// The randomizer `r0 + attempt`, both big endian, modulo `2^(8 n)`: `lean_sphincs`'s attempt `attempt + 1`.
fn randomizer_plus(r0: &Digest, attempt: u32) -> Digest {
    let mut r = *r0;
    let mut carry = u64::from(attempt);
    for byte in r.iter_mut().rev() {
        let sum = u64::from(*byte) + (carry & 0xff);
        *byte = sum as u8;
        carry = (carry >> 8) + (sum >> 8);
    }
    r
}
