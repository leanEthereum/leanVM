//! Safe Zig bindings for leanXMSS and leanSPHINCS signatures, leanPCS polynomial commitments, their
//! recursive aggregation, data-availability blobs, and the VRF tree of the consensus `pq` feature.
//!
//! leanXMSS is stateful: a key signs at `2^32` leaf indices, and must never sign two different
//! messages at the same leaf index. leanSPHINCS is stateless: a key signs at most 130,687
//! messages. Building a key hashes the first `2^10` one-time keys of the top tree, about 629
//! thousand Keccak permutations, and the key keeps them for signing.
//! Public keys and messages are 40 bytes; signatures are fixed-size byte arrays. A leanXMSS
//! signature's first four bytes are its leaf index, big-endian. Secret keys, VRF
//! keys, leanPCS commitments, blob matrices and aggregates own native handles, shared by every copy
//! of the struct:
//! `deinit` one copy once, then use none.
const std = @import("std");

const c = @cImport({
    @cInclude("lean_pq_native.h");
});

pub const message_len = 40;
pub const public_key_len = 40;
pub const seed_len = 32;
pub const xmss_secret_key_len = 32;
pub const xmss_signature_len = 2264;
pub const sphincs_secret_key_len = 32;
pub const sphincs_signature_len = 6772;
pub const vrf_root_len = 40;
/// The slot's 40-byte secret, then its leaf's 32 40-byte siblings.
pub const vrf_proof_len = 1320;
/// The most child aggregates one `Aggregate.create` call accepts.
pub const max_children = c.LPQ_MAX_CHILDREN;
/// The bounds of `log_inv_rate`.
pub const min_log_inv_rate: u32 = c.LPQ_MIN_LOG_INV_RATE;
pub const max_log_inv_rate: u32 = c.LPQ_MAX_LOG_INV_RATE;
/// The fewest and the most variables `n` of a leanPCS commitment, which binds `2^n` words.
pub const leanpcs_min_variables = c.LPQ_LEANPCS_MIN_VARIABLES;
pub const leanpcs_max_variables = c.LPQ_LEANPCS_MAX_VARIABLES;
/// The most claims in a leanPCS statement.
pub const leanpcs_max_claims_per_statement = c.LPQ_LEANPCS_MAX_CLAIMS_PER_STATEMENT;
/// An element of the field leanPCS opens in. A point is `n` of them.
pub const leanpcs_element_len = 24;
/// The Merkle root.
pub const leanpcs_commitment_len = 40;
pub const leanpcs_statement_len = 40;
/// A blob's bytes: 8192 symbols of 16 bytes, each little-endian.
pub const blob_len = c.LPQ_BLOB_LEN;
/// The most blobs a `BlobMatrix`, and so an aggregation, takes.
pub const max_blobs = c.LPQ_MAX_BLOBS;
pub const da_commitment_len = c.LPQ_DA_COMMITMENT_LEN;

pub const PublicKey = [public_key_len]u8;
pub const Message = [message_len]u8;
pub const Seed = [seed_len]u8;
pub const XmssSignature = [xmss_signature_len]u8;
pub const SphincsSignature = [sphincs_signature_len]u8;
pub const VrfRoot = [vrf_root_len]u8;
pub const VrfProof = [vrf_proof_len]u8;
pub const LeanpcsCommitment = [leanpcs_commitment_len]u8;
/// The hash of an ordered list of leanPCS claims.
pub const LeanpcsStatement = [leanpcs_statement_len]u8;
/// The commitment to the encoded blobs of a `BlobMatrix`.
pub const DaCommitment = [da_commitment_len]u8;

pub const Error = error{
    /// The native library reported a checked error; `lastError` has its message.
    NativeFailure,
    /// The native library caught a panic; `lastError` has its message.
    NativePanic,
    InvalidNativeStatus,
    InvalidNativeEncoding,
    /// The signature or VRF proof does not verify; `lastError` has the reason.
    InvalidSignature,
    /// The leanPCS claim is malformed or its opening proof does not verify; `lastError` has the reason.
    InvalidOpeningProof,
    TooManyChildren,
    /// A leanPCS byte string has more than `2^32 - 1` bytes.
    InputTooLong,
    /// A blob is not `blob_len` bytes.
    InvalidBlobLength,
};

/// A raw leanXMSS signature input to `Aggregate.create`. Its layout is the native record.
pub const XmssSignedMessage = extern struct {
    public_key: PublicKey,
    message: Message,
    signature: XmssSignature,
};

/// A raw leanSPHINCS signature input to `Aggregate.create`. Its layout is the native record.
pub const SphincsSignedMessage = extern struct {
    public_key: PublicKey,
    message: Message,
    signature: SphincsSignature,
};

/// A `(public key, message)` pair an aggregate attests. Its layout is the native record.
pub const Claim = extern struct {
    public_key: PublicKey,
    message: Message,
};

/// A leanPCS claim and the opening proof that proves it: what `LeanpcsCommitted.open` returns and
/// what `Aggregate.create` takes.
pub const LeanpcsOpenedClaim = struct {
    claim: []const u8,
    opening_proof: []const u8,
};

comptime {
    std.debug.assert(@sizeOf(XmssSignedMessage) == 2344);
    std.debug.assert(@sizeOf(SphincsSignedMessage) == 6852);
    std.debug.assert(@sizeOf(Claim) == 80);
}

/// Starts the prover on `threads` threads (0: one per physical core). Fails if the prover already runs
/// with another count.
pub fn setup(threads: usize) Error!void {
    try checkStatus(c.lpq_setup(threads));
}

/// When `on`, lower peak memory, slower proving. Off by default.
pub fn setLowMemory(on: bool) void {
    c.lpq_set_low_memory(@intFromBool(on));
}

/// Prepares `bytes` of memory so that the next aggregation runs faster. The memory stays until 12
/// seconds after that aggregation ends. Call `setup` first to choose the thread count. Does nothing
/// on Windows.
pub fn warmMemory(bytes: usize) Error!void {
    try checkStatus(c.lpq_warm_memory(bytes));
}

/// Proofs and signatures are compatible only between builds with the same protocol version.
pub fn protocolVersion() u32 {
    return c.lpq_protocol_version();
}

/// Copies the calling thread's last native error message.
pub fn lastError(allocator: std.mem.Allocator) (Error || std.mem.Allocator.Error)![]u8 {
    var output: c.lpq_buffer = .{ .data = null, .len = 0 };
    try checkStatus(c.lpq_last_error(&output));
    return takeBuffer(allocator, output);
}

/// The leaf indices a leanXMSS key signs at, both ends included.
pub const XmssLeafIndices = struct { first: u32, last: u32 };

pub const XmssSecretKey = struct {
    handle: *c.lpq_xmss_secret_key,

    /// A fresh key from the operating system's randomness. Hashes all `2^32` one-time keys, about
    /// `266 * 2^32` Keccak permutations: keep its cache (`cacheToBytes`) to load it with
    /// `fromCacheBytes`.
    pub fn generate() Error!XmssSecretKey {
        var output: ?*c.lpq_xmss_secret_key = null;
        try checkStatus(c.lpq_xmss_secret_key_generate(&output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    /// The seed is the key's entire secret material: never derive another key from it. As slow as
    /// `generate`.
    pub fn fromSeed(seed: Seed) Error!XmssSecretKey {
        return fromBytes(&seed);
    }

    /// A key with the leaf indices `0` to `2^b - 1` only, for testnets. Never use one seed with two
    /// values of `b`. `error.NativeFailure` if `b > 32`.
    pub fn fromSeedPruned(seed: Seed, b: u32) Error!XmssSecretKey {
        var output: ?*c.lpq_xmss_secret_key = null;
        try checkStatus(c.lpq_xmss_secret_key_from_seed_pruned(&seed, seed.len, b, &output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    /// The full key from its 32-byte seed. As slow as `generate`. Restore a pruned key with
    /// `fromSeedPruned` or from its cache.
    pub fn fromBytes(data: []const u8) Error!XmssSecretKey {
        var output: ?*c.lpq_xmss_secret_key = null;
        try checkStatus(c.lpq_xmss_secret_key_from_bytes(bytesPtr(data), data.len, &output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    /// Loads a key, pruned or not, from its seed, its public key and the bytes of `cacheToBytes`,
    /// building no tree. The cache is checked against the public key.
    pub fn fromCacheBytes(seed: Seed, public_key: PublicKey, cache: []const u8) Error!XmssSecretKey {
        var output: ?*c.lpq_xmss_secret_key = null;
        try checkStatus(c.lpq_xmss_secret_key_from_cache_bytes(&seed, seed.len, &public_key, public_key.len, bytesPtr(cache), cache.len, &output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    pub fn deinit(self: *XmssSecretKey) void {
        c.lpq_xmss_secret_key_destroy(self.handle);
        self.* = undefined;
    }

    /// SECRET KEY MATERIAL: the seed.
    pub fn toBytes(self: *const XmssSecretKey) Error![xmss_secret_key_len]u8 {
        var output: c.lpq_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.lpq_xmss_secret_key_to_bytes(self.handle, &output));
        return takeFixed(xmss_secret_key_len, output);
    }

    /// The key's cache, without any secret: its ERC-8519 header and range, then the lowest level of
    /// its tree it stores (10 MiB for the full key). The caller owns the returned slice.
    pub fn cacheToBytes(self: *const XmssSecretKey, allocator: std.mem.Allocator) (Error || std.mem.Allocator.Error)![]u8 {
        var output: c.lpq_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.lpq_xmss_secret_key_cache_to_bytes(self.handle, &output));
        return takeBuffer(allocator, output);
    }

    pub fn publicKey(self: *const XmssSecretKey) Error!PublicKey {
        var output: c.lpq_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.lpq_xmss_secret_key_public_key(self.handle, &output));
        return takeFixed(public_key_len, output);
    }

    /// The leaf indices the key signs at: `0` to `2^b - 1`.
    pub fn leafIndices(self: *const XmssSecretKey) Error!XmssLeafIndices {
        var range: XmssLeafIndices = undefined;
        try checkStatus(c.lpq_xmss_secret_key_leaf_indices(self.handle, &range.first, &range.last));
        return range;
    }

    /// Never sign two different messages at the same `leaf_index`. `error.NativeFailure` outside
    /// the key's range.
    pub fn sign(self: *const XmssSecretKey, message: Message, leaf_index: u32) Error!XmssSignature {
        var output: c.lpq_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.lpq_xmss_secret_key_sign(self.handle, &message, message.len, leaf_index, &output));
        return takeFixed(xmss_signature_len, output);
    }
};

/// Returns `error.InvalidSignature` when `signature` is not `public_key`'s signature of `message`.
/// The native verifier reads all three buffers in place: keep them readable and unchanged, by every
/// thread, until the call returns, or pass copies the call alone owns.
pub fn xmssVerify(public_key: PublicKey, message: Message, signature: *const XmssSignature) Error!void {
    try checkVerification(c.lpq_xmss_verify(&public_key, public_key.len, &message, message.len, signature, signature.len));
}

pub const SphincsSecretKey = struct {
    handle: *c.lpq_sphincs_secret_key,

    /// A fresh key from the operating system's randomness.
    pub fn generate() Error!SphincsSecretKey {
        var output: ?*c.lpq_sphincs_secret_key = null;
        try checkStatus(c.lpq_sphincs_secret_key_generate(&output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    /// The seed is the key's entire secret material: never derive another key from it.
    pub fn fromSeed(seed: Seed) Error!SphincsSecretKey {
        var output: ?*c.lpq_sphincs_secret_key = null;
        try checkStatus(c.lpq_sphincs_secret_key_from_seed(&seed, seed.len, &output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    pub fn fromBytes(data: []const u8) Error!SphincsSecretKey {
        var output: ?*c.lpq_sphincs_secret_key = null;
        try checkStatus(c.lpq_sphincs_secret_key_from_bytes(bytesPtr(data), data.len, &output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    pub fn deinit(self: *SphincsSecretKey) void {
        c.lpq_sphincs_secret_key_destroy(self.handle);
        self.* = undefined;
    }

    /// SECRET KEY MATERIAL: the seed.
    pub fn toBytes(self: *const SphincsSecretKey) Error![sphincs_secret_key_len]u8 {
        var output: c.lpq_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.lpq_sphincs_secret_key_to_bytes(self.handle, &output));
        return takeFixed(sphincs_secret_key_len, output);
    }

    pub fn publicKey(self: *const SphincsSecretKey) Error!PublicKey {
        var output: c.lpq_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.lpq_sphincs_secret_key_public_key(self.handle, &output));
        return takeFixed(public_key_len, output);
    }

    pub fn sign(self: *const SphincsSecretKey, message: Message) Error!SphincsSignature {
        var output: c.lpq_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.lpq_sphincs_secret_key_sign(self.handle, &message, message.len, &output));
        return takeFixed(sphincs_signature_len, output);
    }
};

/// Returns `error.InvalidSignature` when `signature` is not `public_key`'s signature of `message`.
/// The native verifier reads all three buffers in place: keep them readable and unchanged, by every
/// thread, until the call returns, or pass copies the call alone owns.
pub fn sphincsVerify(public_key: PublicKey, message: Message, signature: *const SphincsSignature) Error!void {
    try checkVerification(c.lpq_sphincs_verify(&public_key, public_key.len, &message, message.len, signature, signature.len));
}

/// A VRF key: a seed and its slots, the whole tree unless pruned.
pub const VrfKey = struct {
    handle: *c.lpq_vrf_key,

    /// Builds the key over the full tree. It hashes all `2^32` slots, which
    /// is slow: keep its cache (`cacheToBytes`) to rebuild it with `fromCacheBytes`.
    pub fn init(seed: Seed) Error!VrfKey {
        var output: ?*c.lpq_vrf_key = null;
        try checkStatus(c.lpq_vrf_key_from_seed(&seed, seed.len, &output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    /// Builds a key over the slots `first` to `last` only, both included, for testnets: its root is
    /// not the full tree's, so keep the range with the seed. Hashes every slot of the range.
    /// `error.NativeFailure` if the range is empty.
    pub fn initPruned(seed: Seed, first: u32, last: u32) Error!VrfKey {
        var output: ?*c.lpq_vrf_key = null;
        try checkStatus(c.lpq_vrf_key_from_seed_pruned(&seed, seed.len, first, last, &output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    /// Rebuilds a key from its seed, its root and a cache from `cacheToBytes`, without hashing the
    /// range. `error.NativeFailure` if the cache is malformed or does not lead to `expected_root`.
    pub fn fromCacheBytes(seed: Seed, expected_root: VrfRoot, cache: []const u8) Error!VrfKey {
        var output: ?*c.lpq_vrf_key = null;
        try checkStatus(c.lpq_vrf_key_from_cache_bytes(&seed, seed.len, &expected_root, expected_root.len, bytesPtr(cache), cache.len, &output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    pub fn deinit(self: *VrfKey) void {
        c.lpq_vrf_key_destroy(self.handle);
        self.* = undefined;
    }

    /// Encodes the key's cache: its ERC-8519 header, range and cached layer, no secret. The caller owns the slice.
    pub fn cacheToBytes(self: *const VrfKey, allocator: std.mem.Allocator) (Error || std.mem.Allocator.Error)![]u8 {
        var output: c.lpq_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.lpq_vrf_key_cache_to_bytes(self.handle, &output));
        return takeBuffer(allocator, output);
    }

    pub fn root(self: *const VrfKey) Error!VrfRoot {
        var output: c.lpq_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.lpq_vrf_key_root(self.handle, &output));
        return takeFixed(vrf_root_len, output);
    }

    /// The proof of `slot`. `error.NativeFailure` outside the range.
    pub fn proof(self: *const VrfKey, slot: u32) Error!VrfProof {
        var output: c.lpq_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.lpq_vrf_key_proof(self.handle, slot, &output));
        return takeFixed(vrf_proof_len, output);
    }
};

/// `error.InvalidSignature` if `proof` does not open `slot` under `root`.
pub fn vrfVerify(root: VrfRoot, slot: u64, proof: *const VrfProof) Error!void {
    try checkVerification(c.lpq_vrf_verify(&root, root.len, slot, proof, proof.len));
}

/// A leanPCS commitment to `2^n` words, which opens once. It holds the words and their encoding
/// until it is opened or `deinit`ed.
pub const LeanpcsCommitted = struct {
    handle: *c.lpq_leanpcs_committed,

    /// Commits to a copy of `words`, `2^n` of them for `n` from `leanpcs_min_variables` to
    /// `leanpcs_max_variables`, else `error.NativeFailure`. It runs on the prover's threads, as an
    /// aggregation does.
    pub fn commit(words: []const u64) Error!LeanpcsCommitted {
        var output: ?*c.lpq_leanpcs_committed = null;
        try checkStatus(c.lpq_leanpcs_commit(if (words.len == 0) null else words.ptr, words.len, &output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    pub fn deinit(self: *LeanpcsCommitted) void {
        c.lpq_leanpcs_committed_destroy(self.handle);
        self.* = undefined;
    }

    /// Available before and after `open`.
    pub fn commitment(self: *const LeanpcsCommitted) Error!LeanpcsCommitment {
        var output: c.lpq_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.lpq_leanpcs_committed_commitment(self.handle, &output));
        return takeFixed(leanpcs_commitment_len, output);
    }

    /// Opens the polynomial at `point`, `n` elements (`24 n` bytes), returning the claim and its
    /// opening proof, whose slices the caller owns. A commitment opens once: a later call is
    /// `error.NativeFailure`. A point of another length is `error.NativeFailure` too and leaves it
    /// unopened. If `allocator` fails after the proof, the commitment is opened and the result is lost.
    pub fn open(self: *const LeanpcsCommitted, allocator: std.mem.Allocator, point: []const u8) (Error || std.mem.Allocator.Error)!LeanpcsOpenedClaim {
        var claim_output: c.lpq_buffer = .{ .data = null, .len = 0 };
        var opening_proof_output: c.lpq_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.lpq_leanpcs_committed_open(self.handle, bytesPtr(point), point.len, &claim_output, &opening_proof_output));
        defer freeBuffer(claim_output);
        defer freeBuffer(opening_proof_output);
        const claim = try allocator.dupe(u8, try nativeBytes(claim_output));
        errdefer allocator.free(claim);
        const opening_proof = try allocator.dupe(u8, try nativeBytes(opening_proof_output));
        return .{ .claim = claim, .opening_proof = opening_proof };
    }
};

/// Returns `error.InvalidOpeningProof` when `opening_proof` does not prove `claim`, or `claim` is malformed,
/// and also when the library cannot start the thread that verifies (`lastError` then starts with
/// "cannot start a thread"). Needs no `setup` and works in a forked process.
pub fn leanpcsVerify(claim: []const u8, opening_proof: []const u8) Error!void {
    const status = c.lpq_leanpcs_verify(bytesPtr(claim), claim.len, bytesPtr(opening_proof), opening_proof.len);
    checkAbi();
    return switch (status) {
        0 => {},
        1 => error.InvalidOpeningProof,
        2 => error.NativePanic,
        else => error.InvalidNativeStatus,
    };
}

/// The statement of `claims`, 1 to `leanpcs_max_claims_per_statement` of them, in their order and
/// with their repeats. It checks no opening proof. `error.NativeFailure` for another count or a
/// malformed claim.
pub fn leanpcsStatement(claims: []const []const u8) (Error || std.mem.Allocator.Error)!LeanpcsStatement {
    var encoded: std.ArrayList(u8) = .empty;
    defer encoded.deinit(scratch);
    for (claims) |claim| try appendPrefixed(&encoded, claim);
    var output: c.lpq_buffer = .{ .data = null, .len = 0 };
    try checkStatus(c.lpq_leanpcs_statement(bytesPtr(encoded.items), encoded.items.len, &output));
    return takeFixed(leanpcs_statement_len, output);
}

/// 1 to `max_blobs` data-availability blobs, encoded and committed to. Pass it to
/// `Aggregate.create` to prove them.
pub const BlobMatrix = struct {
    handle: *c.lpq_blob_matrix,

    /// Encodes a copy of the blobs, each of `blob_len` bytes, and commits to them. Another length is
    /// `error.InvalidBlobLength`, and another count of blobs `error.NativeFailure`. The blobs are
    /// concatenated in memory of `std.heap.c_allocator`.
    pub fn init(blobs: []const []const u8) (Error || std.mem.Allocator.Error)!BlobMatrix {
        var records: std.ArrayList(u8) = .empty;
        defer records.deinit(scratch);
        // The library refuses too many blobs by their count, before it reads any.
        if (blobs.len <= max_blobs) {
            for (blobs) |blob| {
                if (blob.len != blob_len) return error.InvalidBlobLength;
                try records.appendSlice(scratch, blob);
            }
        }
        var output: ?*c.lpq_blob_matrix = null;
        try checkStatus(c.lpq_blob_matrix_create(bytesPtr(records.items), blobs.len, &output));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    pub fn deinit(self: *BlobMatrix) void {
        c.lpq_blob_matrix_destroy(self.handle);
        self.* = undefined;
    }

    /// The commitment an aggregation of these blobs carries.
    pub fn commitment(self: *const BlobMatrix) Error!DaCommitment {
        var output: c.lpq_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.lpq_blob_matrix_commitment(self.handle, &output));
        return takeFixed(da_commitment_len, output);
    }
};

/// A verified proof that each listed public key signed its message, of each listed leanPCS
/// statement, and of the blobs behind its DA commitment, if it has one.
pub const Aggregate = struct {
    handle: *c.lpq_aggregate,

    /// Verifies the raw signatures and leanPCS opening proofs, then proves the union of their claims
    /// and statements and the children's. Children are neither consumed nor retained.
    /// `leanpcs_opening_proofs` holds the claims of at most one statement, in order, each with its
    /// opening proof, or `&.{}` for none: the result proves their `leanpcsStatement`. It is encoded in
    /// memory of `std.heap.c_allocator`. With `blobs`, the result proves them encoded and carries
    /// their DA commitment; with `null`, it carries the first child's that has one, if any. `blobs`
    /// is not consumed. `log_inv_rate` (1 to 4) sets the proof's rate to
    /// `2^-log_inv_rate`: higher gives a smaller proof but slower proving and more memory.
    pub fn create(
        children: []const *const Aggregate,
        xmss: []const XmssSignedMessage,
        sphincs: []const SphincsSignedMessage,
        leanpcs_opening_proofs: []const LeanpcsOpenedClaim,
        blobs: ?*const BlobMatrix,
        log_inv_rate: u32,
    ) (Error || std.mem.Allocator.Error)!Aggregate {
        return createWith(children, xmss, sphincs, leanpcs_opening_proofs, null, blobs, log_inv_rate);
    }

    /// `create`, but the result proves exactly `xmss_claims`, `sphincs_claims` and `leanpcs_statements`,
    /// in any order, a repeat counting once; each must be one the inputs cover. It carries exactly
    /// `da_commitment`: `null` for none, the blobs' when there are blobs, and otherwise a child's.
    pub fn createOnly(
        children: []const *const Aggregate,
        xmss: []const XmssSignedMessage,
        sphincs: []const SphincsSignedMessage,
        xmss_claims: []const Claim,
        sphincs_claims: []const Claim,
        leanpcs_opening_proofs: []const LeanpcsOpenedClaim,
        leanpcs_statements: []const LeanpcsStatement,
        blobs: ?*const BlobMatrix,
        da_commitment: ?*const DaCommitment,
        log_inv_rate: u32,
    ) (Error || std.mem.Allocator.Error)!Aggregate {
        return createWith(children, xmss, sphincs, leanpcs_opening_proofs, .{ xmss_claims, sphincs_claims, leanpcs_statements, da_commitment }, blobs, log_inv_rate);
    }

    fn createWith(
        children: []const *const Aggregate,
        xmss: []const XmssSignedMessage,
        sphincs: []const SphincsSignedMessage,
        leanpcs_opening_proofs: []const LeanpcsOpenedClaim,
        only: ?struct { []const Claim, []const Claim, []const LeanpcsStatement, ?*const DaCommitment },
        blobs: ?*const BlobMatrix,
        log_inv_rate: u32,
    ) (Error || std.mem.Allocator.Error)!Aggregate {
        if (children.len > max_children) return error.TooManyChildren;
        var handles: [max_children]?*c.lpq_aggregate = undefined;
        for (children, handles[0..children.len]) |child, *handle| handle.* = child.handle;
        const children_ptr: [*c]const ?*c.lpq_aggregate = if (children.len == 0) null else &handles;
        const xmss_ptr = bytesPtr(std.mem.sliceAsBytes(xmss));
        const sphincs_ptr = bytesPtr(std.mem.sliceAsBytes(sphincs));
        var encoded: std.ArrayList(u8) = .empty;
        defer encoded.deinit(scratch);
        for (leanpcs_opening_proofs) |input| {
            try appendPrefixed(&encoded, input.claim);
            try appendPrefixed(&encoded, input.opening_proof);
        }
        const opening_proofs_ptr = bytesPtr(encoded.items);
        const blobs_handle: ?*c.lpq_blob_matrix = if (blobs) |matrix| matrix.handle else null;

        var output: ?*c.lpq_aggregate = null;
        if (only) |claims| {
            const carried: []const u8 = if (claims[3]) |digest| digest else &.{};
            try checkStatus(c.lpq_aggregate_create_only(
                children_ptr,
                children.len,
                xmss_ptr,
                xmss.len,
                sphincs_ptr,
                sphincs.len,
                bytesPtr(std.mem.sliceAsBytes(claims[0])),
                claims[0].len,
                bytesPtr(std.mem.sliceAsBytes(claims[1])),
                claims[1].len,
                opening_proofs_ptr,
                encoded.items.len,
                bytesPtr(std.mem.sliceAsBytes(claims[2])),
                claims[2].len,
                blobs_handle,
                bytesPtr(carried),
                carried.len,
                log_inv_rate,
                &output,
            ));
        } else {
            try checkStatus(c.lpq_aggregate_create(children_ptr, children.len, xmss_ptr, xmss.len, sphincs_ptr, sphincs.len, opening_proofs_ptr, encoded.items.len, blobs_handle, log_inv_rate, &output));
        }
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    /// Verifies that a proof from `Aggregate.toBytes` proves exactly `xmss_claims`,
    /// `sphincs_claims` and `leanpcs_statements`, with `da_commitment` (`null` for none). The lists
    /// may come in any order; a repeat counts once. Fails with `error.NativeFailure` for malformed
    /// bytes, any other set or another DA commitment, and also when the library cannot start the
    /// thread that verifies (`lastError` then starts with "cannot start a thread") or in a process
    /// forked while its parent was building the aggregation guest.
    pub fn fromBytes(
        data: []const u8,
        xmss_claims: []const Claim,
        sphincs_claims: []const Claim,
        leanpcs_statements: []const LeanpcsStatement,
        da_commitment: ?*const DaCommitment,
    ) Error!Aggregate {
        const expected: []const u8 = if (da_commitment) |digest| digest else &.{};
        var output: ?*c.lpq_aggregate = null;
        try checkStatus(c.lpq_aggregate_from_bytes(
            bytesPtr(data),
            data.len,
            bytesPtr(std.mem.sliceAsBytes(xmss_claims)),
            xmss_claims.len,
            bytesPtr(std.mem.sliceAsBytes(sphincs_claims)),
            sphincs_claims.len,
            bytesPtr(std.mem.sliceAsBytes(leanpcs_statements)),
            leanpcs_statements.len,
            bytesPtr(expected),
            expected.len,
            &output,
        ));
        return .{ .handle = output orelse return error.InvalidNativeEncoding };
    }

    pub fn deinit(self: *Aggregate) void {
        c.lpq_aggregate_destroy(self.handle);
        self.* = undefined;
    }

    /// The proof alone, without its claims, statements and DA commitment. The caller owns the
    /// returned slice.
    pub fn toBytes(self: *const Aggregate, allocator: std.mem.Allocator) (Error || std.mem.Allocator.Error)![]u8 {
        var output: c.lpq_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.lpq_aggregate_to_bytes(self.handle, &output));
        return takeBuffer(allocator, output);
    }

    /// The leanXMSS claims, strictly sorted. The caller owns the returned slice.
    pub fn xmssClaims(self: *const Aggregate, allocator: std.mem.Allocator) (Error || std.mem.Allocator.Error)![]Claim {
        var output: c.lpq_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.lpq_aggregate_xmss_claims(self.handle, &output));
        return takeRecords(Claim, allocator, output);
    }

    /// The leanSPHINCS claims, strictly sorted. The caller owns the returned slice.
    pub fn sphincsClaims(self: *const Aggregate, allocator: std.mem.Allocator) (Error || std.mem.Allocator.Error)![]Claim {
        var output: c.lpq_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.lpq_aggregate_sphincs_claims(self.handle, &output));
        return takeRecords(Claim, allocator, output);
    }

    /// The proven leanPCS statements, strictly sorted by their bytes. The caller owns the returned
    /// slice.
    pub fn leanpcsStatements(self: *const Aggregate, allocator: std.mem.Allocator) (Error || std.mem.Allocator.Error)![]LeanpcsStatement {
        var output: c.lpq_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.lpq_aggregate_leanpcs_statements(self.handle, &output));
        return takeRecords(LeanpcsStatement, allocator, output);
    }

    /// The proven DA commitment, or `null` for none.
    pub fn daCommitment(self: *const Aggregate) Error!?DaCommitment {
        var output: c.lpq_buffer = .{ .data = null, .len = 0 };
        try checkStatus(c.lpq_aggregate_da_commitment(self.handle, &output));
        if (output.len == 0) {
            freeBuffer(output);
            return null;
        }
        return try takeFixed(da_commitment_len, output);
    }
};

/// Called on every status, so linking another ABI revision fails in every optimize mode: a
/// `comptime` reference would emit no symbol outside Debug.
fn checkAbi() void {
    c.lpq_abi_9();
}

fn checkStatus(status: i32) Error!void {
    checkAbi();
    return switch (status) {
        0 => {},
        1 => error.NativeFailure,
        2 => error.NativePanic,
        else => error.InvalidNativeStatus,
    };
}

fn checkVerification(status: i32) Error!void {
    checkAbi();
    return switch (status) {
        0 => {},
        1 => error.InvalidSignature,
        2 => error.NativePanic,
        else => error.InvalidNativeStatus,
    };
}

fn nativeBytes(buffer: c.lpq_buffer) Error![]const u8 {
    const data = buffer.data orelse {
        if (buffer.len == 0) return &.{};
        return error.InvalidNativeEncoding;
    };
    return data[0..buffer.len];
}

fn takeBuffer(allocator: std.mem.Allocator, buffer: c.lpq_buffer) (Error || std.mem.Allocator.Error)![]u8 {
    const data = try nativeBytes(buffer);
    defer freeBuffer(buffer);
    return allocator.dupe(u8, data);
}

fn takeFixed(comptime len: usize, buffer: c.lpq_buffer) Error![len]u8 {
    const data = try nativeBytes(buffer);
    defer freeBuffer(buffer);
    if (data.len != len) return error.InvalidNativeEncoding;
    return data[0..len].*;
}

fn takeRecords(comptime T: type, allocator: std.mem.Allocator, buffer: c.lpq_buffer) (Error || std.mem.Allocator.Error)![]T {
    const data = try nativeBytes(buffer);
    defer freeBuffer(buffer);
    if (data.len % @sizeOf(T) != 0) return error.InvalidNativeEncoding;
    const records = try allocator.alloc(T, data.len / @sizeOf(T));
    @memcpy(std.mem.sliceAsBytes(records), data);
    return records;
}

/// The memory the leanPCS lists and the blobs are copied to for the native calls.
const scratch = std.heap.c_allocator;

/// Appends `bytes` after their length, 4 bytes little-endian.
fn appendPrefixed(list: *std.ArrayList(u8), bytes: []const u8) (Error || std.mem.Allocator.Error)!void {
    const len = std.math.cast(u32, bytes.len) orelse return error.InputTooLong;
    try list.appendSlice(scratch, &std.mem.toBytes(std.mem.nativeToLittle(u32, len)));
    try list.appendSlice(scratch, bytes);
}

fn freeBuffer(buffer: c.lpq_buffer) void {
    if (buffer.data) |data| c.lpq_buffer_free(data, buffer.len);
}

fn bytesPtr(data: []const u8) ?[*]const u8 {
    return if (data.len == 0) null else data.ptr;
}
