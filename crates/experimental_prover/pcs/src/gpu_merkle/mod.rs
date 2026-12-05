//! Merkle trees of kept codewords, hashed on the Apple GPU with Metal: the same digests as [`MerkleBuilder`].
//!
//! On with the `metal` feature and `LEANVM_GPU=1`, for a codeword kept whole, whose rows it reads in place. Each block
//! the encode finishes is hashed by its own command buffer, up to a few levels of its subtree, while the CPU encodes
//! the next ones. [`GpuTree::finish`] climbs the rest. A Metal error after the GPU is set up panics the proof.
//!
//! [`MerkleBuilder`]: crate::merkle::MerkleBuilder

use std::ffi::c_void;
use std::ptr::NonNull;
use std::sync::{Mutex, OnceLock};

use fiat_shamir::merkle::Hash;
use objc2::rc::{Retained, autoreleasepool};
use objc2::runtime::ProtocolObject;
use objc2_foundation::NSString;
use objc2_metal::{
    MTLBuffer, MTLCommandBuffer, MTLCommandEncoder, MTLCommandQueue, MTLComputeCommandEncoder, MTLComputePipelineState,
    MTLCreateSystemDefaultDevice, MTLDevice, MTLLibrary, MTLResourceOptions, MTLSize,
};
use primitives::field::F64;
use primitives::hash::{OUT_LEN, STATE_LANES};

use crate::merkle::Progress;

const SOURCE: &str = include_str!("keccak.metal");

/// Threads per threadgroup, tuned on an Apple M4 among 64, 128 and 256.
const GROUP: usize = 64;

/// A block climbs its own subtree while a level holds at least this many of its nodes, four threadgroups' worth.
/// [`GpuTree::finish`] climbs the narrower levels once, for the whole tree.
const MIN_LEVEL_WIDTH: usize = 4 * GROUP;

unsafe extern "C" {
    /// The VM page size, from libSystem.
    safe fn getpagesize() -> core::ffi::c_int;
}

type Buffer = Retained<ProtocolObject<dyn MTLBuffer>>;
type CommandBuffer = Retained<ProtocolObject<dyn MTLCommandBuffer>>;
type Encoder = Retained<ProtocolObject<dyn MTLComputeCommandEncoder>>;
type Pipeline = Retained<ProtocolObject<dyn MTLComputePipelineState>>;

struct Gpu {
    device: Retained<ProtocolObject<dyn MTLDevice>>,
    queue: Retained<ProtocolObject<dyn MTLCommandQueue>>,
    leaves: Pipeline,
    nodes: Pipeline,
}

static GPU: OnceLock<Option<Gpu>> = OnceLock::new();

/// The GPU and its kernels, set up on first use: `None` without a Metal device, or if the kernels do not compile.
fn device() -> Option<&'static Gpu> {
    GPU.get_or_init(|| {
        let _span = tracing::info_span!("GPU init").entered();
        autoreleasepool(|_| {
            let device = MTLCreateSystemDefaultDevice()?;
            let queue = device.newCommandQueue()?;
            let library = device
                .newLibraryWithSource_options_error(&NSString::from_str(SOURCE), None)
                .ok()?;
            let pipeline = |name: &str| {
                let f = library.newFunctionWithName(&NSString::from_str(name))?;
                device.newComputePipelineStateWithFunction_error(&f).ok()
            };
            let (leaves, nodes) = (pipeline("hash_leaves")?, pipeline("hash_nodes")?);
            Some(Gpu {
                device,
                queue,
                leaves,
                nodes,
            })
        })
    })
    .as_ref()
}

/// Whether commits hash their trees on the GPU: `LEANVM_GPU=1`, and a Metal device.
pub(crate) fn enabled() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var("LEANVM_GPU").is_ok_and(|v| v == "1") && device().is_some())
}

#[repr(C)]
#[derive(Clone, Copy)]
struct LeafParams {
    state: [u64; STATE_LANES],
    row_words: u32,
    image_words: u32,
    n: u32,
    pad: u32,
}

/// The rows as a GPU buffer, and the rows' offset in it: the same memory, the pages from the one holding the rows'
/// first byte to the one holding their last, when Metal takes it, else a copy.
///
/// Each of those pages holds bytes of the rows, so all are mapped. The GPU reads only the rows, which the CPU wrote
/// before the command buffer that reads them is committed.
fn rows_buffer(g: &Gpu, rows: &[F64]) -> (Buffer, usize) {
    let (bytes, page) = (size_of_val(rows), getpagesize() as usize);
    let addr = rows.as_ptr() as usize;
    let (base, offset) = (addr & !(page - 1), addr & (page - 1));
    if bytes >= page {
        // SAFETY: as above. The command buffer that reads the buffer keeps it until it completes, and the rows, which
        // the caller leaves as they are until `GpuTree::finish`, outlive that. If the encode unwinds before then, it
        // can free the codeword while a committed block still reads it: the GPU only reads, and the tree is not used.
        if let Some(b) = unsafe {
            g.device.newBufferWithBytesNoCopy_length_options_deallocator(
                NonNull::new(base as *mut c_void).unwrap(),
                (offset + bytes).next_multiple_of(page),
                MTLResourceOptions::StorageModeShared,
                None,
            )
        } {
            return (b, offset);
        }
    }
    let b = g
        .device
        .newBufferWithLength_options(bytes.max(16), MTLResourceOptions::StorageModeShared)
        .expect("a buffer");
    // SAFETY: the buffer holds `bytes`, and nothing else uses it yet.
    unsafe { std::ptr::copy_nonoverlapping(rows.as_ptr() as *const u8, b.contents().as_ptr() as *mut u8, bytes) };
    (b, 0)
}

fn dispatch(enc: &Encoder, pso: &Pipeline, threads: usize) {
    enc.setComputePipelineState(pso);
    enc.dispatchThreads_threadsPerThreadgroup(
        MTLSize {
            width: threads,
            height: 1,
            depth: 1,
        },
        MTLSize {
            width: GROUP.min(pso.maxTotalThreadsPerThreadgroup()),
            height: 1,
            depth: 1,
        },
    );
}

/// A tree being hashed on the GPU, one block of leaves at a time from any thread, then climbed by [`Self::finish`].
pub(crate) struct GpuTree {
    g: &'static Gpu,
    /// The whole flat tree: level `j` from node `2n - 2n/2^j`.
    tree: Buffer,
    n: usize,
    cut: usize,
    params: LeafParams,
    /// Which blocks arrived, checked as `MerkleBuilder` checks them.
    progress: Progress,
    /// Each block's command buffer, until `finish` waits for it.
    pending: Mutex<Vec<CommandBuffer>>,
    /// The level every block climbed to, which `finish` climbs from.
    top: OnceLock<usize>,
}

// SAFETY: the Metal objects are thread-safe. A command buffer is encoded and committed on one thread, then only waited
// on, and blocks write disjoint nodes.
unsafe impl Send for GpuTree {}
// SAFETY: as above.
unsafe impl Sync for GpuTree {}

/// Index of level `j`'s first node in the flat tree of `n` leaves.
fn start(n: usize, j: usize) -> usize {
    2 * n - ((2 * n) >> j)
}

impl GpuTree {
    /// A tree of `n` leaves: leaf `i` is the sponge from `state` over `image_words` words, `zeros ‖ row_i`, the rows
    /// being `row_words` words each. [`Self::finish`] returns its nodes from level `cut` up. `None` without a Metal
    /// device.
    pub(crate) fn new(
        n: usize,
        row_words: usize,
        image_words: usize,
        state: &[u64; STATE_LANES],
        cut: usize,
    ) -> Option<Self> {
        let g = device()?;
        assert!(n.is_power_of_two() && row_words <= image_words);
        assert!(u32::try_from(n).is_ok(), "leaf indices fit the kernels' u32");
        let tree = g
            .device
            .newBufferWithLength_options((2 * n - 1) * OUT_LEN, MTLResourceOptions::StorageModeShared)?;
        Some(Self {
            g,
            tree,
            n,
            cut,
            params: LeafParams {
                state: *state,
                row_words: row_words as u32,
                image_words: image_words as u32,
                n: 0,
                pad: 0,
            },
            progress: Progress::new(n),
            pending: Mutex::new(Vec::new()),
            top: OnceLock::new(),
        })
    }

    pub(crate) fn num_leaves(&self) -> usize {
        self.n
    }

    pub(crate) fn cut(&self) -> usize {
        self.cut
    }

    /// Encodes the climb of `width` nodes of level `level` from node `first`, `height` levels up.
    fn climb(&self, enc: &Encoder, level: usize, first: usize, width: usize, height: usize) {
        let (mut first, mut width) = (first, width);
        for j in level..level + height {
            let half = (width / 2) as u32;
            // SAFETY: the offsets stay inside the tree buffer, which outlives the command buffer.
            unsafe {
                enc.setBuffer_offset_atIndex(Some(&self.tree), (start(self.n, j) + first) * OUT_LEN, 0);
                enc.setBuffer_offset_atIndex(Some(&self.tree), (start(self.n, j + 1) + first / 2) * OUT_LEN, 1);
                enc.setBytes_length_atIndex(NonNull::from(&half).cast(), size_of::<u32>(), 2);
            }
            dispatch(enc, &self.g.nodes, width / 2);
            (first, width) = (first / 2, width / 2);
        }
    }

    /// Hashes the leaves `first ..` of `rows`, which the GPU reads in place, so the caller leaves them as they are
    /// until [`Self::finish`]. Blocks are aligned, all of one power-of-two size, and each is handed over once.
    pub(crate) fn absorb(&self, first: usize, rows: &[F64]) {
        let row_words = self.params.row_words as usize;
        let m = rows.len() / row_words;
        assert_eq!(rows.len(), m * row_words, "whole rows");
        self.progress.claim(first, m);
        let height = m.ilog2().saturating_sub(MIN_LEVEL_WIDTH.ilog2()) as usize;
        self.top.get_or_init(|| height);
        autoreleasepool(|_| {
            let (rows_buf, offset) = rows_buffer(self.g, rows);
            let params = LeafParams {
                n: m as u32,
                ..self.params
            };
            let cb = self.g.queue.commandBuffer().expect("a command buffer");
            let enc = cb.computeCommandEncoder().expect("an encoder");
            // SAFETY: the command buffer keeps the buffers it reads until it completes. The bytes are a `LeafParams`.
            unsafe {
                enc.setBuffer_offset_atIndex(Some(&rows_buf), offset, 0);
                enc.setBuffer_offset_atIndex(Some(&self.tree), first * OUT_LEN, 1);
                enc.setBytes_length_atIndex(NonNull::from(&params).cast(), size_of::<LeafParams>(), 2);
            }
            dispatch(&enc, &self.g.leaves, m);
            self.climb(&enc, 0, first, m, height);
            enc.endEncoding();
            cb.commit();
            self.pending.lock().unwrap().push(cb);
        });
    }

    /// Waits for every block, climbs the levels above them, and returns the nodes from level `cut` up.
    pub(crate) fn finish(self) -> Vec<Hash> {
        assert!(self.progress.all_claimed(), "every leaf absorbed");
        let top = *self.top.get().expect("a block was absorbed");
        let span = tracing::info_span!("GPU climb", blocks = tracing::field::Empty);
        let _guard = span.enter();
        autoreleasepool(|_| {
            let pending = std::mem::take(&mut *self.pending.lock().unwrap());
            span.record("blocks", pending.len());
            for block in &pending {
                block.waitUntilCompleted();
                if let Some(e) = block.error() {
                    panic!("GPU Merkle block: {}", e.localizedDescription());
                }
            }
            let cb = self.g.queue.commandBuffer().expect("a command buffer");
            let enc = cb.computeCommandEncoder().expect("an encoder");
            self.climb(&enc, top, 0, self.n >> top, (self.n >> top).ilog2() as usize);
            enc.endEncoding();
            cb.commit();
            cb.waitUntilCompleted();
            if let Some(e) = cb.error() {
                panic!("GPU Merkle tree: {}", e.localizedDescription());
            }
        });
        // SAFETY: every command buffer completed, so every node is written. The buffer holds `2n - 1` digests.
        let nodes: &[Hash] =
            unsafe { std::slice::from_raw_parts(self.tree.contents().as_ptr() as *const Hash, 2 * self.n - 1) };
        nodes[start(self.n, self.cut)..].to_vec()
    }
}
