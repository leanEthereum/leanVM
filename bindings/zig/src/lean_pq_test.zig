const std = @import("std");
const lpq = @import("lean_pq");

const message: lpq.Message = [_]u8{0x42} ** 40;
const other_message: lpq.Message = [_]u8{0x43} ** 40;
/// The `log_inv_rate` of most proofs here.
const log_inv_rate = 2;
const blob_of_ones = [_]u8{1} ** lpq.blob_len;
const blob_of_twos = [_]u8{2} ** lpq.blob_len;

test "leanXMSS signs and verifies" {
    const seed: lpq.Seed = [_]u8{1} ** 32;
    var key = try lpq.XmssSecretKey.fromSeedPruned(seed, 4);
    defer key.deinit();
    const public_key = try key.publicKey();
    const signature = try key.sign(message, 7);

    try lpq.xmssVerify(public_key, message, &signature);
    try std.testing.expectError(error.InvalidSignature, lpq.xmssVerify(public_key, other_message, &signature));
    // The signature's first four bytes are its leaf index, big-endian: another one does not verify.
    try std.testing.expectEqualSlices(u8, &.{ 0, 0, 0, 7 }, signature[0..4]);
    var moved = signature;
    moved[3] = 8;
    try std.testing.expectError(error.InvalidSignature, lpq.xmssVerify(public_key, message, &moved));

    try std.testing.expectEqual(lpq.XmssLeafIndices{ .first = 0, .last = 15 }, try key.leafIndices());
    try std.testing.expectError(error.NativeFailure, key.sign(message, 16));
    try std.testing.expectError(error.NativeFailure, key.sign(message, std.math.maxInt(u32)));
    const reason = try lpq.lastError(std.testing.allocator);
    defer std.testing.allocator.free(reason);
    try std.testing.expectEqualStrings("leanXMSS leaf index 4294967295 is outside the key's range", reason);
    try std.testing.expectError(error.NativeFailure, lpq.XmssSecretKey.fromSeedPruned(seed, 33));
}

test "leanXMSS rejects a secret key of another length" {
    // Refused before any hashing: 32 bytes would build the whole tree.
    try std.testing.expectError(error.NativeFailure, lpq.XmssSecretKey.fromBytes(&([_]u8{1} ** 31)));
}

test "leanSPHINCS signs and verifies" {
    const seed: lpq.Seed = [_]u8{2} ** 32;
    var key = try lpq.SphincsSecretKey.fromSeed(seed);
    defer key.deinit();
    try std.testing.expectEqual(seed, try key.toBytes());
    const public_key = try key.publicKey();
    const signature = try key.sign(message);

    try lpq.sphincsVerify(public_key, message, &signature);
    try std.testing.expectError(error.InvalidSignature, lpq.sphincsVerify(public_key, other_message, &signature));
}

test "leanXMSS key loads from its tree cache" {
    const allocator = std.testing.allocator;
    const seed: lpq.Seed = [_]u8{6} ** 32;
    var key = try lpq.XmssSecretKey.fromSeedPruned(seed, 4);
    defer key.deinit();
    const cache = try key.cacheToBytes(allocator);
    defer allocator.free(cache);

    const public_key = try key.publicKey();
    var loaded = try lpq.XmssSecretKey.fromCacheBytes(seed, public_key, cache);
    defer loaded.deinit();
    try std.testing.expectEqual(public_key, try loaded.publicKey());
    try std.testing.expectEqual(try key.leafIndices(), try loaded.leafIndices());
    const signature = try loaded.sign(message, 3);
    try std.testing.expectEqual(try key.sign(message, 3), signature);
    try lpq.xmssVerify(public_key, message, &signature);

    try std.testing.expectError(error.NativeFailure, lpq.XmssSecretKey.fromCacheBytes(seed, public_key, cache[1..]));
    const tampered = try allocator.dupe(u8, cache);
    defer allocator.free(tampered);
    tampered[tampered.len - 1] ^= 1;
    try std.testing.expectError(error.NativeFailure, lpq.XmssSecretKey.fromCacheBytes(seed, public_key, tampered));
    var other = try lpq.XmssSecretKey.fromSeedPruned([_]u8{7} ** 32, 4);
    defer other.deinit();
    try std.testing.expectError(error.NativeFailure, lpq.XmssSecretKey.fromCacheBytes(seed, try other.publicKey(), cache));
}

test "secret keys round trip through bytes" {
    var xmss = try lpq.XmssSecretKey.fromSeedPruned([_]u8{11} ** 32, 4);
    defer xmss.deinit();
    var xmss_restored = try lpq.XmssSecretKey.fromSeedPruned(try xmss.toBytes(), 4);
    defer xmss_restored.deinit();
    try std.testing.expectEqual(try xmss.publicKey(), try xmss_restored.publicKey());

    var sphincs = try lpq.SphincsSecretKey.generate();
    defer sphincs.deinit();
    const sphincs_bytes = try sphincs.toBytes();
    var sphincs_restored = try lpq.SphincsSecretKey.fromBytes(&sphincs_bytes);
    defer sphincs_restored.deinit();
    try std.testing.expectEqual(try sphincs.publicKey(), try sphincs_restored.publicKey());
    try std.testing.expectEqual(sphincs_bytes, try sphincs_restored.toBytes());
}

test "VRF key opens its slots" {
    const seed: lpq.Seed = [_]u8{9} ** 32;
    var key = try lpq.VrfKey.initPruned(seed, 100, 199);
    defer key.deinit();
    var expected_root: lpq.VrfRoot = undefined;
    _ = try std.fmt.hexToBytes(&expected_root, "7ceb04e3aeec914e9a1b97242e35cd77040a0585a85e44e87aaf217fe81494d340caab218024afca");

    const root = try key.root();
    try std.testing.expectEqual(expected_root, root);

    const proof = try key.proof(150);
    try lpq.vrfVerify(root, 150, &proof);
    try std.testing.expectError(error.InvalidSignature, lpq.vrfVerify(root, 151, &proof));
    try lpq.vrfVerify(root, 100, &try key.proof(100));
    try lpq.vrfVerify(root, 199, &try key.proof(199));

    try std.testing.expectError(error.NativeFailure, key.proof(99));
    try std.testing.expectError(error.NativeFailure, key.proof(200));
    try std.testing.expectError(error.NativeFailure, lpq.VrfKey.initPruned(seed, 5, 4));
}

test "VRF key loads from its cache" {
    const allocator = std.testing.allocator;
    const seed: lpq.Seed = [_]u8{9} ** 32;
    var key = try lpq.VrfKey.initPruned(seed, 100, 199);
    defer key.deinit();
    const cache = try key.cacheToBytes(allocator);
    defer allocator.free(cache);

    var root: lpq.VrfRoot = undefined;
    _ = try std.fmt.hexToBytes(&root, "7ceb04e3aeec914e9a1b97242e35cd77040a0585a85e44e87aaf217fe81494d340caab218024afca");
    var loaded = try lpq.VrfKey.fromCacheBytes(seed, root, cache);
    defer loaded.deinit();
    const reencoded = try loaded.cacheToBytes(allocator);
    defer allocator.free(reencoded);
    try std.testing.expectEqualSlices(u8, cache, reencoded);
    try lpq.vrfVerify(root, 150, &try loaded.proof(150));

    try std.testing.expectError(error.NativeFailure, lpq.VrfKey.fromCacheBytes(seed, root, cache[0 .. cache.len - 1]));
    try std.testing.expectError(error.NativeFailure, lpq.VrfKey.fromCacheBytes(seed, [_]u8{0} ** 40, cache));
}

test "aggregates at the last leaf index of a pruned key" {
    const leaf: u32 = 7;
    var key = try lpq.XmssSecretKey.fromSeedPruned([_]u8{6} ** 32, 3);
    defer key.deinit();
    const public_key = try key.publicKey();
    const signature = try key.sign(message, leaf);

    var aggregate = try lpq.Aggregate.create(&.{}, &.{.{
        .public_key = public_key,
        .message = message,
        .signature = signature,
    }}, &.{}, &.{}, null, log_inv_rate);
    aggregate.deinit();
    // The leaf index is the signature's first four bytes, big-endian: one more is refused.
    try std.testing.expectEqualSlices(u8, &std.mem.toBytes(std.mem.nativeToBig(u32, leaf)), signature[0..4]);
    var moved = signature;
    moved[3] += 1;
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.create(&.{}, &.{.{
        .public_key = public_key,
        .message = message,
        .signature = moved,
    }}, &.{}, &.{}, null, log_inv_rate));
    const reason = try lpq.lastError(std.testing.allocator);
    defer std.testing.allocator.free(reason);
    try std.testing.expectEqualStrings("leanXMSS input 0 (leaf index 8) does not verify", reason);
}

test "aggregates recursively and round trips through bytes" {
    const allocator = std.testing.allocator;

    var xmss_key = try lpq.XmssSecretKey.fromSeedPruned([_]u8{3} ** 32, 4);
    defer xmss_key.deinit();
    var sphincs_key = try lpq.SphincsSecretKey.fromSeed([_]u8{4} ** 32);
    defer sphincs_key.deinit();
    var extra_key = try lpq.XmssSecretKey.fromSeedPruned([_]u8{5} ** 32, 4);
    defer extra_key.deinit();
    const xmss_public_key = try xmss_key.publicKey();
    const sphincs_public_key = try sphincs_key.publicKey();
    const extra_public_key = try extra_key.publicKey();

    var xmss_leaf = try lpq.Aggregate.create(&.{}, &.{.{
        .public_key = xmss_public_key,
        .message = message,
        .signature = try xmss_key.sign(message, 5),
    }}, &.{}, &.{}, null, log_inv_rate);
    defer xmss_leaf.deinit();
    const too_many = [_]*const lpq.Aggregate{&xmss_leaf} ** (lpq.max_children + 1);
    try std.testing.expectError(error.TooManyChildren, lpq.Aggregate.create(&too_many, &.{}, &.{}, &.{}, null, log_inv_rate));
    const detail = try lpq.lastError(allocator);
    defer allocator.free(detail);
    try std.testing.expectEqual(@as(usize, 0), detail.len);
    var sphincs_leaf = try lpq.Aggregate.create(&.{}, &.{}, &.{.{
        .public_key = sphincs_public_key,
        .message = message,
        .signature = try sphincs_key.sign(message),
    }}, &.{}, null, lpq.min_log_inv_rate);
    defer sphincs_leaf.deinit();
    var root = try lpq.Aggregate.create(&.{ &xmss_leaf, &sphincs_leaf }, &.{.{
        .public_key = extra_public_key,
        .message = other_message,
        .signature = try extra_key.sign(other_message, 9),
    }}, &.{}, &.{}, null, lpq.max_log_inv_rate);
    defer root.deinit();

    const encoded = try root.toBytes(allocator);
    defer allocator.free(encoded);

    const xmss_claim: lpq.Claim = .{ .public_key = xmss_public_key, .message = message };
    const extra_claim: lpq.Claim = .{ .public_key = extra_public_key, .message = other_message };
    const sphincs_claim: lpq.Claim = .{ .public_key = sphincs_public_key, .message = message };

    // The receiver lists the claims in any order; a repeated claim counts once.
    var restored = try lpq.Aggregate.fromBytes(encoded, &.{ extra_claim, xmss_claim, extra_claim }, &.{sphincs_claim}, &.{}, null);
    defer restored.deinit();

    var expected_xmss = [_]lpq.Claim{ xmss_claim, extra_claim };
    std.mem.sortUnstable(lpq.Claim, &expected_xmss, {}, claimLessThan);
    const xmss_claims = try restored.xmssClaims(allocator);
    defer allocator.free(xmss_claims);
    try std.testing.expectEqualSlices(lpq.Claim, &expected_xmss, xmss_claims);

    const sphincs_claims = try restored.sphincsClaims(allocator);
    defer allocator.free(sphincs_claims);
    try std.testing.expectEqualSlices(lpq.Claim, &.{sphincs_claim}, sphincs_claims);

    // The getters' claims are exactly what verifying needs.
    var reread = try lpq.Aggregate.fromBytes(encoded, xmss_claims, sphincs_claims, &.{}, null);
    defer reread.deinit();
    const reencoded = try reread.toBytes(allocator);
    defer allocator.free(reencoded);
    try std.testing.expectEqualSlices(u8, encoded, reencoded);

    // The same proof does not prove any other claim set.
    const other_sphincs_claim: lpq.Claim = .{ .public_key = sphincs_public_key, .message = other_message };
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.fromBytes(encoded, &.{xmss_claim}, &.{sphincs_claim}, &.{}, null));
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.fromBytes(encoded, &.{ xmss_claim, extra_claim }, &.{}, &.{}, null));
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.fromBytes(encoded, &.{ xmss_claim, extra_claim }, &.{other_sphincs_claim}, &.{}, null));
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.fromBytes(encoded, &.{ xmss_claim, extra_claim }, &.{ sphincs_claim, other_sphincs_claim }, &.{}, null));
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.fromBytes(encoded, &.{ xmss_claim, extra_claim, sphincs_claim }, &.{sphincs_claim}, &.{}, null));
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.fromBytes(&.{0}, &.{}, &.{}, &.{}, null));
    const reason = try lpq.lastError(allocator);
    defer allocator.free(reason);
    try std.testing.expectEqualStrings("malformed aggregate: the bytes are not a leanVM aggregate proof", reason);

    // Re-aggregating the root can keep only some of its claims, each one it covers.
    var only = try lpq.Aggregate.createOnly(&.{&root}, &.{}, &.{}, &.{xmss_claim}, &.{}, &.{}, &.{}, null, null, log_inv_rate);
    defer only.deinit();
    const only_xmss = try only.xmssClaims(allocator);
    defer allocator.free(only_xmss);
    try std.testing.expectEqualSlices(lpq.Claim, &.{xmss_claim}, only_xmss);
    const only_sphincs = try only.sphincsClaims(allocator);
    defer allocator.free(only_sphincs);
    try std.testing.expectEqual(0, only_sphincs.len);
    const uncovered: lpq.Claim = .{ .public_key = xmss_public_key, .message = other_message };
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.createOnly(&.{&root}, &.{}, &.{}, &.{uncovered}, &.{}, &.{}, &.{}, null, null, log_inv_rate));
    const uncovered_reason = try lpq.lastError(allocator);
    defer allocator.free(uncovered_reason);
    try std.testing.expect(std.mem.indexOf(u8, uncovered_reason, "not covered by the inputs") != null);

    const tampered = try allocator.dupe(u8, encoded);
    defer allocator.free(tampered);
    tampered[tampered.len / 2] ^= 1;
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.fromBytes(tampered, &.{ xmss_claim, extra_claim }, &.{sphincs_claim}, &.{}, null));
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.fromBytes(encoded[0 .. encoded.len - 1], &.{ xmss_claim, extra_claim }, &.{sphincs_claim}, &.{}, null));
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.fromBytes(&.{}, &.{ xmss_claim, extra_claim }, &.{sphincs_claim}, &.{}, null));
}

test "refuses a rate out of range" {
    inline for (.{ lpq.min_log_inv_rate - 1, lpq.max_log_inv_rate + 1 }) |rate| {
        const expected = std.fmt.comptimePrint("log_inv_rate takes 1 to 4, got {d}", .{rate});
        try expectNative(error.NativeFailure, expected, lpq.Aggregate.create(&.{}, &.{}, &.{}, &.{}, null, rate));
        try expectNative(error.NativeFailure, expected, lpq.Aggregate.createOnly(&.{}, &.{}, &.{}, &.{}, &.{}, &.{}, &.{}, null, null, rate));
    }
}

test "aggregates no input" {
    const allocator = std.testing.allocator;
    var empty = try lpq.Aggregate.create(&.{}, &.{}, &.{}, &.{}, null, log_inv_rate);
    defer empty.deinit();
    const xmss_claims = try empty.xmssClaims(allocator);
    defer allocator.free(xmss_claims);
    const sphincs_claims = try empty.sphincsClaims(allocator);
    defer allocator.free(sphincs_claims);
    try std.testing.expectEqual(0, xmss_claims.len + sphincs_claims.len);
    const encoded = try empty.toBytes(allocator);
    defer allocator.free(encoded);
    var received = try lpq.Aggregate.fromBytes(encoded, &.{}, &.{}, &.{}, null);
    received.deinit();
}

test "aggregates blobs and carries their commitment" {
    const allocator = std.testing.allocator;
    var blobs = try lpq.BlobMatrix.init(&.{&blob_of_ones});
    defer blobs.deinit();
    const commitment = try blobs.commitment();

    var leaf = try lpq.Aggregate.create(&.{}, &.{}, &.{}, &.{}, &blobs, log_inv_rate);
    defer leaf.deinit();
    try std.testing.expectEqual(commitment, (try leaf.daCommitment()).?);
    const encoded = try leaf.toBytes(allocator);
    defer allocator.free(encoded);
    var received = try lpq.Aggregate.fromBytes(encoded, &.{}, &.{}, &.{}, &commitment);
    received.deinit();
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.fromBytes(encoded, &.{}, &.{}, &.{}, null));

    var parent = try lpq.Aggregate.create(&.{&leaf}, &.{}, &.{}, &.{}, null, log_inv_rate);
    defer parent.deinit();
    try std.testing.expectEqual(commitment, (try parent.daCommitment()).?);

    var exact = try lpq.Aggregate.createOnly(&.{}, &.{}, &.{}, &.{}, &.{}, &.{}, &.{}, &blobs, &commitment, log_inv_rate);
    defer exact.deinit();
    try std.testing.expectEqual(commitment, (try exact.daCommitment()).?);

    // `createOnly` may drop the commitment, and refuses one that no input carries.
    var dropped = try lpq.Aggregate.createOnly(&.{&leaf}, &.{}, &.{}, &.{}, &.{}, &.{}, &.{}, null, null, log_inv_rate);
    defer dropped.deinit();
    try std.testing.expectEqual(null, try dropped.daCommitment());
    var other = try lpq.BlobMatrix.init(&.{&blob_of_twos});
    defer other.deinit();
    const other_commitment = try other.commitment();
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.createOnly(&.{&leaf}, &.{}, &.{}, &.{}, &.{}, &.{}, &.{}, null, &other_commitment, log_inv_rate));
    const reason = try lpq.lastError(allocator);
    defer allocator.free(reason);
    try std.testing.expect(std.mem.indexOf(u8, reason, "not a child's") != null);
}

test "commits to blobs as pinned" {
    const allocator = std.testing.allocator;
    const data = try allocator.alloc([lpq.blob_len]u8, 2);
    defer allocator.free(data);
    for (data, 0..) |*blob, k| {
        for (blob, 0..) |*byte, j| byte.* = @truncate(j + 97 * k);
    }
    var blobs = try lpq.BlobMatrix.init(&.{ &data[0], &data[1] });
    defer blobs.deinit();
    const expected = try fromHex(lpq.da_commitment_len, "8683e0c14038bbb3b6f4e852a43fd3d900ce02394c1579db80ece8ab2a905ea49209cda93dedce45");
    try std.testing.expectEqual(expected, try blobs.commitment());
}

test "refuses a blob matrix of no blob, too many or a wrong length" {
    try expectNative(error.NativeFailure, "a blob matrix takes 1 to 32 blobs, got 0", lpq.BlobMatrix.init(&.{}));
    const too_many = [_][]const u8{&blob_of_ones} ** (lpq.max_blobs + 1);
    try expectNative(error.NativeFailure, "a blob matrix takes 1 to 32 blobs, got 33", lpq.BlobMatrix.init(&too_many));
    try std.testing.expectError(error.InvalidBlobLength, lpq.BlobMatrix.init(&.{blob_of_ones[0 .. lpq.blob_len - 1]}));
}

test "exports the protocol version" {
    try std.testing.expect(lpq.protocolVersion() >= 1);
}

test "warms memory" {
    try lpq.warmMemory(1 << 20);
    // Warming does nothing on Windows.
    if (@import("builtin").os.tag != .windows) {
        try std.testing.expectError(error.NativeFailure, lpq.warmMemory(std.math.maxInt(usize)));
    }
}

test "setup keeps its thread count" {
    try lpq.setup(0);
    lpq.setLowMemory(false);
    try lpq.setup(0);
    try std.testing.expectError(error.NativeFailure, lpq.setup(1));
}

fn claimLessThan(_: void, a: lpq.Claim, b: lpq.Claim) bool {
    return std.mem.order(u8, std.mem.asBytes(&a), std.mem.asBytes(&b)) == .lt;
}

const statement_s12 = "dfaa7275922e5c1652ba7ec791b13e6a8491e09177a1189f4767c3b91e762df777e1d9477df048f0";
const statement_s21 = "0113167a288664e2031ddee260645ff5e02a926c592a7e5f04ebb47a1a0056eb0fb6ebd657e347b4";
const statement_s1 = "0a60b6c51e6d179fb09bc5cd74df9ef77c58c65cf12457ea925a98a03c1319766c55a49610facd3d";
const statement_s11 = "02128962c53fcd755d0279186abd4addd9c7e3874abdaa2355aa8580a2bdd5a82e7d41f3461db520";

const LeanpcsVector = struct {
    commitment: []const u8,
    value: []const u8,
    opening_proof_len: usize,
    opening_proof_sha256: []const u8,
};

const leanpcs_vectors = [2]LeanpcsVector{
    .{
        .commitment = "ecdcd3480e10308e55fc236bb1ee062c154da7b7f67ec513844035b7c5c6be2e2d8222a36a22789b",
        .value = "0019894023964876000d628cda7e47f100802d6ed580eaaa",
        .opening_proof_len = 252576,
        .opening_proof_sha256 = "0046edeff473815597d1a2d9d76fd7fc2a92856c11f27a92501bbf4287e1df73",
    },
    .{
        .commitment = "74238ad694a475af5b9872d97779b565501bdf69e2c944518bd894e4a6600056eb276416714ce495",
        .value = "02d532bf6ba0c98e015825711195464303a11f9f6b027d42",
        .opening_proof_len = 257424,
        .opening_proof_sha256 = "7acb38dec1e2b8a45fcf743c6922cf96a06bf6d19827f80be563fcac5ac474fe",
    },
};

const leanpcs_point_len = 16 * lpq.leanpcs_element_len;

/// `2^16` words, word `i` being `i + seed`.
fn leanpcsWords(allocator: std.mem.Allocator, seed: u64) ![]u64 {
    const words = try allocator.alloc(u64, 1 << 16);
    for (words, 0..) |*word, i| word.* = i + seed;
    return words;
}

/// 16 elements, coordinate `j` being `(j + seed, 1, 2)`.
fn leanpcsPoint(seed: u64) [leanpcs_point_len]u8 {
    var point: [leanpcs_point_len]u8 = undefined;
    for (0..16) |j| {
        const element = point[j * lpq.leanpcs_element_len ..][0..lpq.leanpcs_element_len];
        std.mem.writeInt(u64, element[0..8], 2, .big);
        std.mem.writeInt(u64, element[8..16], 1, .big);
        std.mem.writeInt(u64, element[16..24], j + seed, .big);
    }
    return point;
}

fn fromHex(comptime len: usize, hex: []const u8) ![len]u8 {
    var bytes: [len]u8 = undefined;
    try std.testing.expectEqual(len, (try std.fmt.hexToBytes(&bytes, hex)).len);
    return bytes;
}

var leanpcs_fixture: ?[2]lpq.LeanpcsOpenedClaim = null;

/// The two claims and opening proofs of the vectors, built once for every test and never freed.
fn leanpcsOpeningProofs() ![2]lpq.LeanpcsOpenedClaim {
    if (leanpcs_fixture) |opening_proofs| return opening_proofs;
    const allocator = std.heap.page_allocator;
    var opening_proofs: [2]lpq.LeanpcsOpenedClaim = undefined;
    for (&opening_proofs, 1..) |*opening_proof, seed| {
        const words = try leanpcsWords(allocator, seed);
        defer allocator.free(words);
        var committed = try lpq.LeanpcsCommitted.commit(words);
        defer committed.deinit();
        opening_proof.* = try committed.open(allocator, &leanpcsPoint(seed));
    }
    leanpcs_fixture = opening_proofs;
    return opening_proofs;
}

fn claimCount(comptime count: usize) []const u8 {
    return std.fmt.comptimePrint("a leanPCS statement takes 1 to {d} claims, got {d}", .{ lpq.leanpcs_max_claims_per_statement, count });
}

/// `result` fails with `expected`, and the native message is `text`.
fn expectNative(expected: anyerror, text: []const u8, result: anytype) !void {
    try std.testing.expectError(expected, result);
    const reason = try lpq.lastError(std.testing.allocator);
    defer std.testing.allocator.free(reason);
    try std.testing.expectEqualStrings(text, reason);
}

fn expectStatements(aggregate: *const lpq.Aggregate, expected: []const lpq.LeanpcsStatement) !void {
    const statements = try aggregate.leanpcsStatements(std.testing.allocator);
    defer std.testing.allocator.free(statements);
    try std.testing.expectEqualSlices(lpq.LeanpcsStatement, expected, statements);
}

test "leanPCS matches its vectors and round trips" {
    const allocator = std.testing.allocator;
    const opening_proofs = try leanpcsOpeningProofs();
    for (leanpcs_vectors, opening_proofs, 1..) |vector, opening_proof, seed| {
        const words = try leanpcsWords(allocator, seed);
        defer allocator.free(words);
        var committed = try lpq.LeanpcsCommitted.commit(words);
        defer committed.deinit();
        const commitment = try fromHex(lpq.leanpcs_commitment_len, vector.commitment);
        try std.testing.expectEqual(commitment, try committed.commitment());

        const value = try fromHex(lpq.leanpcs_element_len, vector.value);
        const claim = [_]u8{ 1, 16 } ++ commitment ++ leanpcsPoint(seed) ++ value;
        try std.testing.expectEqualSlices(u8, &claim, opening_proof.claim);
        try std.testing.expectEqualSlices(u8, &value, opening_proof.claim[opening_proof.claim.len - lpq.leanpcs_element_len ..]);
        try std.testing.expectEqual(vector.opening_proof_len, opening_proof.opening_proof.len);
        var digest: [32]u8 = undefined;
        std.crypto.hash.sha2.Sha256.hash(opening_proof.opening_proof, &digest, .{});
        try std.testing.expectEqual(try fromHex(32, vector.opening_proof_sha256), digest);
        try lpq.leanpcsVerify(opening_proof.claim, opening_proof.opening_proof);
    }

    const c1 = opening_proofs[0].claim;
    const c2 = opening_proofs[1].claim;
    try std.testing.expectEqual(try fromHex(lpq.leanpcs_statement_len, statement_s12), try lpq.leanpcsStatement(&.{ c1, c2 }));
    try std.testing.expectEqual(try fromHex(lpq.leanpcs_statement_len, statement_s21), try lpq.leanpcsStatement(&.{ c2, c1 }));
    try std.testing.expectEqual(try fromHex(lpq.leanpcs_statement_len, statement_s1), try lpq.leanpcsStatement(&.{c1}));
    try std.testing.expectEqual(try fromHex(lpq.leanpcs_statement_len, statement_s11), try lpq.leanpcsStatement(&.{ c1, c1 }));
}

test "leanPCS rejects wrong inputs" {
    const allocator = std.testing.allocator;
    const opening_proofs = try leanpcsOpeningProofs();
    const c1 = opening_proofs[0].claim;
    const o1 = opening_proofs[0].opening_proof;

    const words = try allocator.alloc(u64, 3 << 15);
    defer allocator.free(words);
    @memset(words, 0);
    for ([_]usize{ (1 << 16) - 1, 1 << 15, 3 << 15, 0 }) |count| {
        var buffer: [128]u8 = undefined;
        const message_text = try std.fmt.bufPrint(&buffer, "leanPCS commits to 2^n words with 16 <= n <= 32, got {d} words", .{count});
        try expectNative(error.NativeFailure, message_text, lpq.LeanpcsCommitted.commit(words[0..count]));
    }

    const words_1 = try leanpcsWords(allocator, 1);
    defer allocator.free(words_1);
    var committed = try lpq.LeanpcsCommitted.commit(words_1);
    defer committed.deinit();
    const point = leanpcsPoint(1);
    try expectNative(error.NativeFailure, "leanPCS point must be 384 bytes, got 383", committed.open(allocator, point[0..383]));
    try expectNative(error.NativeFailure, "leanPCS point must be 384 bytes, got 360", committed.open(allocator, point[0..360]));
    const opened = try committed.open(allocator, &point);
    defer allocator.free(opened.claim);
    defer allocator.free(opened.opening_proof);
    try std.testing.expectEqualSlices(u8, c1, opened.claim);
    try expectNative(error.NativeFailure, "this leanPCS commitment is already opened", committed.open(allocator, &point));
    try std.testing.expectEqual(try fromHex(lpq.leanpcs_commitment_len, leanpcs_vectors[0].commitment), try committed.commitment());

    const does_not_verify = "leanPCS opening proof does not verify";
    const tampered = try allocator.dupe(u8, o1);
    defer allocator.free(tampered);
    tampered[tampered.len - 1] ^= 1;
    try expectNative(error.InvalidOpeningProof, does_not_verify, lpq.leanpcsVerify(c1, tampered));
    try expectNative(error.InvalidOpeningProof, does_not_verify, lpq.leanpcsVerify(c1, opening_proofs[1].opening_proof));
    try expectNative(error.InvalidOpeningProof, does_not_verify, lpq.leanpcsVerify(opening_proofs[1].claim, o1));
    try expectNative(error.InvalidOpeningProof, does_not_verify, lpq.leanpcsVerify(c1, &.{}));

    const malformed = "malformed leanPCS claim: the bytes are not a version 1 claim on 2^16 to 2^32 words";
    const bad_version = try allocator.dupe(u8, c1);
    defer allocator.free(bad_version);
    bad_version[0] = 2;
    const bad_variables = try allocator.dupe(u8, c1);
    defer allocator.free(bad_variables);
    bad_variables[1] = 0x0f;
    for ([_][]const u8{ c1[0 .. c1.len - 1], bad_version, bad_variables, &.{} }) |claim| {
        try expectNative(error.InvalidOpeningProof, malformed, lpq.leanpcsVerify(claim, o1));
        try expectNative(error.NativeFailure, malformed, lpq.leanpcsStatement(&.{claim}));
    }

    const max = lpq.leanpcs_max_claims_per_statement;
    try expectNative(error.NativeFailure, claimCount(0), lpq.leanpcsStatement(&.{}));
    try expectNative(error.NativeFailure, claimCount(max + 1), lpq.leanpcsStatement(&([_][]const u8{c1} ** (max + 1))));
    _ = try lpq.leanpcsStatement(&([_][]const u8{c1} ** max));
}

test "aggregates leanPCS opening proofs" {
    const allocator = std.testing.allocator;
    const opening_proofs = try leanpcsOpeningProofs();
    const first = opening_proofs[0];
    const second = opening_proofs[1];
    const s12 = try fromHex(lpq.leanpcs_statement_len, statement_s12);
    const s21 = try fromHex(lpq.leanpcs_statement_len, statement_s21);
    const s1 = try fromHex(lpq.leanpcs_statement_len, statement_s1);

    var leaf = try lpq.Aggregate.create(&.{}, &.{}, &.{}, &.{ first, second }, null, log_inv_rate);
    defer leaf.deinit();
    try expectStatements(&leaf, &.{s12});
    const leaf_claims = try leaf.xmssClaims(allocator);
    defer allocator.free(leaf_claims);
    try std.testing.expectEqual(0, leaf_claims.len);

    const leaf_bytes = try leaf.toBytes(allocator);
    defer allocator.free(leaf_bytes);
    for ([_][]const lpq.LeanpcsStatement{ &.{s12}, &.{ s12, s12 } }) |statements| {
        var received = try lpq.Aggregate.fromBytes(leaf_bytes, &.{}, &.{}, statements, null);
        defer received.deinit();
        try expectStatements(&received, &.{s12});
    }
    for ([_][]const lpq.LeanpcsStatement{ &.{}, &.{s21}, &.{ s12, s1 } }) |statements| {
        try std.testing.expectError(error.NativeFailure, lpq.Aggregate.fromBytes(leaf_bytes, &.{}, &.{}, statements, null));
        const reason = try lpq.lastError(allocator);
        defer allocator.free(reason);
        try std.testing.expect(std.mem.indexOf(u8, reason, "does not prove the given claims") != null);
    }

    var key = try lpq.XmssSecretKey.fromSeedPruned([_]u8{8} ** 32, 3);
    defer key.deinit();
    const claim: lpq.Claim = .{ .public_key = try key.publicKey(), .message = message };
    var mixed = try lpq.Aggregate.create(&.{&leaf}, &.{.{
        .public_key = claim.public_key,
        .message = message,
        .signature = try key.sign(message, 1),
    }}, &.{}, &.{first}, null, log_inv_rate);
    defer mixed.deinit();
    try expectStatements(&mixed, &.{ s1, s12 });
    const mixed_claims = try mixed.xmssClaims(allocator);
    defer allocator.free(mixed_claims);
    try std.testing.expectEqualSlices(lpq.Claim, &.{claim}, mixed_claims);
    const mixed_bytes = try mixed.toBytes(allocator);
    defer allocator.free(mixed_bytes);
    var mixed_received = try lpq.Aggregate.fromBytes(mixed_bytes, &.{claim}, &.{}, &.{ s12, s1 }, null);
    mixed_received.deinit();

    var kept = try lpq.Aggregate.createOnly(&.{&mixed}, &.{}, &.{}, &.{}, &.{}, &.{}, &.{ s1, s1 }, null, null, log_inv_rate);
    defer kept.deinit();
    try expectStatements(&kept, &.{s1});
    const kept_claims = try kept.xmssClaims(allocator);
    defer allocator.free(kept_claims);
    try std.testing.expectEqual(0, kept_claims.len);
    const kept_bytes = try kept.toBytes(allocator);
    defer allocator.free(kept_bytes);
    var kept_received = try lpq.Aggregate.fromBytes(kept_bytes, &.{}, &.{}, &.{s1}, null);
    kept_received.deinit();
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.createOnly(&.{&leaf}, &.{}, &.{}, &.{}, &.{}, &.{}, &.{s1}, null, null, log_inv_rate));
    const uncovered = try lpq.lastError(allocator);
    defer allocator.free(uncovered);
    try std.testing.expect(std.mem.indexOf(u8, uncovered, "not covered by the inputs") != null);
}

test "refuses leanPCS opening proofs before proving" {
    const allocator = std.testing.allocator;
    const opening_proofs = try leanpcsOpeningProofs();
    const first = opening_proofs[0];
    const second = opening_proofs[1];
    const tampered = try allocator.dupe(u8, first.opening_proof);
    defer allocator.free(tampered);
    tampered[tampered.len - 1] ^= 1;
    const bad: lpq.LeanpcsOpenedClaim = .{ .claim = first.claim, .opening_proof = tampered };

    try expectNative(error.NativeFailure, "leanPCS opening proof 2 does not verify", lpq.Aggregate.create(&.{}, &.{}, &.{}, &.{ first, second, bad }, null, log_inv_rate));
    const too_many_openings = [_]lpq.LeanpcsOpenedClaim{first} ** (lpq.leanpcs_max_claims_per_statement + 1);
    try expectNative(error.NativeFailure, claimCount(too_many_openings.len), lpq.Aggregate.create(&.{}, &.{}, &.{}, &too_many_openings, null, log_inv_rate));
}
