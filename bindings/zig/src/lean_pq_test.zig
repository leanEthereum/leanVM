const std = @import("std");
const lpq = @import("lean_pq");

const message: lpq.Message = [_]u8{0x42} ** 40;
const other_message: lpq.Message = [_]u8{0x43} ** 40;

test "leanXMSS signs and verifies" {
    const seed: lpq.Seed = [_]u8{1} ** 32;
    var key = try lpq.XmssSecretKey.fromSeedPruned(seed, 4, 9);
    defer key.deinit();
    const public_key = try key.publicKey();
    const signature = try key.sign(message, 7);

    try lpq.xmssVerify(public_key, message, &signature);
    try std.testing.expectError(error.InvalidSignature, lpq.xmssVerify(public_key, other_message, &signature));
    // The signature's first four bytes are its leaf index, little-endian: another one does not verify.
    try std.testing.expectEqualSlices(u8, &.{ 7, 0, 0, 0 }, signature[0..4]);
    var moved = signature;
    moved[0] = 8;
    try std.testing.expectError(error.InvalidSignature, lpq.xmssVerify(public_key, message, &moved));

    try std.testing.expectEqual(lpq.XmssLeafIndices{ .first = 4, .last = 9 }, try key.leafIndices());
    try std.testing.expectError(error.NativeFailure, key.sign(message, 3));
    try std.testing.expectError(error.NativeFailure, key.sign(message, 10));
    try std.testing.expectError(error.NativeFailure, lpq.XmssSecretKey.fromSeedPruned(seed, 9, 4));
}

test "leanXMSS signs at the last leaf index" {
    const last = std.math.maxInt(u32);
    var key = try lpq.XmssSecretKey.fromSeedPruned([_]u8{1} ** 32, last - 1, last);
    defer key.deinit();
    try std.testing.expectEqual(lpq.XmssLeafIndices{ .first = last - 1, .last = last }, try key.leafIndices());
    try lpq.xmssVerify(try key.publicKey(), message, &try key.sign(message, last));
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
    var key = try lpq.XmssSecretKey.fromSeedPruned(seed, 0, 15);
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
    var other = try lpq.XmssSecretKey.fromSeedPruned([_]u8{7} ** 32, 0, 15);
    defer other.deinit();
    try std.testing.expectError(error.NativeFailure, lpq.XmssSecretKey.fromCacheBytes(seed, try other.publicKey(), cache));
}

test "secret keys round trip through bytes" {
    var xmss = try lpq.XmssSecretKey.fromSeedPruned([_]u8{11} ** 32, 0, 15);
    defer xmss.deinit();
    var xmss_restored = try lpq.XmssSecretKey.fromSeedPruned(try xmss.toBytes(), 0, 15);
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

test "aggregates a four-byte leaf index" {
    // The known answer's leaf index: it needs four bytes and has bit 31 set.
    const leaf: u32 = 0xA5C37E19;
    var key = try lpq.XmssSecretKey.fromSeedPruned([_]u8{6} ** 32, leaf, leaf);
    defer key.deinit();
    const public_key = try key.publicKey();
    const signature = try key.sign(message, leaf);

    var aggregate = try lpq.Aggregate.create(&.{}, &.{.{
        .public_key = public_key,
        .message = message,
        .signature = signature,
    }}, &.{});
    aggregate.deinit();
    // The leaf index is the signature's first four bytes, little-endian: one more is refused.
    try std.testing.expectEqualSlices(u8, &std.mem.toBytes(std.mem.nativeToLittle(u32, leaf)), signature[0..4]);
    var moved = signature;
    moved[0] += 1;
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.create(&.{}, &.{.{
        .public_key = public_key,
        .message = message,
        .signature = moved,
    }}, &.{}));
    const reason = try lpq.lastError(std.testing.allocator);
    defer std.testing.allocator.free(reason);
    try std.testing.expectEqualStrings("leanXMSS input 0 (leaf index 2781052442) does not verify", reason);
}

test "aggregates recursively and round trips through bytes" {
    const allocator = std.testing.allocator;

    var xmss_key = try lpq.XmssSecretKey.fromSeedPruned([_]u8{3} ** 32, 0, 15);
    defer xmss_key.deinit();
    var sphincs_key = try lpq.SphincsSecretKey.fromSeed([_]u8{4} ** 32);
    defer sphincs_key.deinit();
    var extra_key = try lpq.XmssSecretKey.fromSeedPruned([_]u8{5} ** 32, 0, 15);
    defer extra_key.deinit();
    const xmss_public_key = try xmss_key.publicKey();
    const sphincs_public_key = try sphincs_key.publicKey();
    const extra_public_key = try extra_key.publicKey();

    var xmss_leaf = try lpq.Aggregate.create(&.{}, &.{.{
        .public_key = xmss_public_key,
        .message = message,
        .signature = try xmss_key.sign(message, 5),
    }}, &.{});
    defer xmss_leaf.deinit();
    const too_many = [_]*const lpq.Aggregate{&xmss_leaf} ** (lpq.max_children + 1);
    try std.testing.expectError(error.TooManyChildren, lpq.Aggregate.create(&too_many, &.{}, &.{}));
    const detail = try lpq.lastError(allocator);
    defer allocator.free(detail);
    try std.testing.expectEqual(@as(usize, 0), detail.len);
    var sphincs_leaf = try lpq.Aggregate.create(&.{}, &.{}, &.{.{
        .public_key = sphincs_public_key,
        .message = message,
        .signature = try sphincs_key.sign(message),
    }});
    defer sphincs_leaf.deinit();
    var root = try lpq.Aggregate.create(&.{ &xmss_leaf, &sphincs_leaf }, &.{.{
        .public_key = extra_public_key,
        .message = other_message,
        .signature = try extra_key.sign(other_message, 9),
    }}, &.{});
    defer root.deinit();

    const encoded = try root.toBytes(allocator);
    defer allocator.free(encoded);

    const xmss_claim: lpq.Claim = .{ .public_key = xmss_public_key, .message = message };
    const extra_claim: lpq.Claim = .{ .public_key = extra_public_key, .message = other_message };
    const sphincs_claim: lpq.Claim = .{ .public_key = sphincs_public_key, .message = message };

    // The receiver lists the claims in any order; a repeated claim counts once.
    var restored = try lpq.Aggregate.fromBytes(encoded, &.{ extra_claim, xmss_claim, extra_claim }, &.{sphincs_claim});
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
    var reread = try lpq.Aggregate.fromBytes(encoded, xmss_claims, sphincs_claims);
    defer reread.deinit();
    const reencoded = try reread.toBytes(allocator);
    defer allocator.free(reencoded);
    try std.testing.expectEqualSlices(u8, encoded, reencoded);

    // The same proof does not prove any other claim set.
    const other_sphincs_claim: lpq.Claim = .{ .public_key = sphincs_public_key, .message = other_message };
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.fromBytes(encoded, &.{xmss_claim}, &.{sphincs_claim}));
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.fromBytes(encoded, &.{ xmss_claim, extra_claim }, &.{}));
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.fromBytes(encoded, &.{ xmss_claim, extra_claim }, &.{other_sphincs_claim}));
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.fromBytes(encoded, &.{ xmss_claim, extra_claim }, &.{ sphincs_claim, other_sphincs_claim }));
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.fromBytes(encoded, &.{ xmss_claim, extra_claim, sphincs_claim }, &.{sphincs_claim}));
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.fromBytes(&.{0}, &.{}, &.{}));
    const reason = try lpq.lastError(allocator);
    defer allocator.free(reason);
    try std.testing.expectEqualStrings("malformed aggregate: the bytes are not a leanVM aggregate proof", reason);

    // Re-aggregating the root can keep only some of its claims, each one it covers.
    var only = try lpq.Aggregate.createOnly(&.{&root}, &.{}, &.{}, &.{xmss_claim}, &.{});
    defer only.deinit();
    const only_xmss = try only.xmssClaims(allocator);
    defer allocator.free(only_xmss);
    try std.testing.expectEqualSlices(lpq.Claim, &.{xmss_claim}, only_xmss);
    const only_sphincs = try only.sphincsClaims(allocator);
    defer allocator.free(only_sphincs);
    try std.testing.expectEqual(0, only_sphincs.len);
    const uncovered: lpq.Claim = .{ .public_key = xmss_public_key, .message = other_message };
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.createOnly(&.{&root}, &.{}, &.{}, &.{uncovered}, &.{}));
    const uncovered_reason = try lpq.lastError(allocator);
    defer allocator.free(uncovered_reason);
    try std.testing.expect(std.mem.indexOf(u8, uncovered_reason, "not covered by the inputs") != null);

    const tampered = try allocator.dupe(u8, encoded);
    defer allocator.free(tampered);
    tampered[tampered.len / 2] ^= 1;
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.fromBytes(tampered, &.{ xmss_claim, extra_claim }, &.{sphincs_claim}));
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.fromBytes(encoded[0 .. encoded.len - 1], &.{ xmss_claim, extra_claim }, &.{sphincs_claim}));
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.fromBytes(&.{}, &.{ xmss_claim, extra_claim }, &.{sphincs_claim}));
    try std.testing.expectError(error.NativeFailure, lpq.Aggregate.create(&.{}, &.{}, &.{}));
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
