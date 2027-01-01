using NUnit.Framework;

namespace Ethereum.PostQuantum.Tests;

public class LeanPqTests
{
    /// <summary>The <c>logInvRate</c> of most proofs here.</summary>
    internal const int LogInvRate = 2;

    private static readonly byte[] VrfRoot = Convert.FromHexString("7ceb04e3aeec914e9a1b97242e35cd77040a0585a85e44e87aaf217fe81494d340caab218024afca");

    [Test]
    public void SignsVerifiesAndRejectsAnotherMessage()
    {
        byte[] message = Message(0x42);
        byte[] other = Message(0x43);
        using XmssSecretKey xmss = XmssSecretKey.FromSeedPruned(Bytes(1), 4);
        using SphincsSecretKey sphincs = SphincsSecretKey.FromSeed(Bytes(2));

        byte[] xmssSignature = xmss.Sign(message, 7);
        Assert.That(xmssSignature, Has.Length.EqualTo(LeanPq.XmssSignatureLength));
        Assert.That(xmssSignature, Has.Length.EqualTo(2264));
        Assert.That(LeanPq.XmssVerify(xmss.GetPublicKey(), message, xmssSignature), Is.True);
        Assert.That(LeanPq.XmssVerify(xmss.GetPublicKey(), other, xmssSignature), Is.False);
        // The signature's first four bytes are its leaf index, big-endian: another one does not verify.
        Assert.That(xmssSignature[0..4], Is.EqualTo(new byte[] { 0, 0, 0, 7 }));
        byte[] moved = (byte[])xmssSignature.Clone();
        moved[3] = 8;
        Assert.That(LeanPq.XmssVerify(xmss.GetPublicKey(), message, moved), Is.False);
        Assert.That(xmss.GetLeafIndices(), Is.EqualTo((0u, 15u)));
        // The checked error, by its message: a caught panic is a LeanPqException too.
        foreach (uint outside in new uint[] { 16, uint.MaxValue })
        {
            Assert.That(Assert.Throws<LeanPqException>(() => xmss.Sign(message, outside))!.Message,
                Is.EqualTo($"leanXMSS leaf index {outside} is outside the key's range"));
        }
        Assert.That(Assert.Throws<LeanPqException>(() => XmssSecretKey.FromSeedPruned(Bytes(1), 33))!.Message,
            Is.EqualTo("leanXMSS pruning b = 33 is above 32"));

        byte[] sphincsSignature = sphincs.Sign(message);
        Assert.That(sphincsSignature, Has.Length.EqualTo(LeanPq.SphincsSignatureLength));
        Assert.That(sphincsSignature, Has.Length.EqualTo(6772));
        Assert.That(LeanPq.SphincsVerify(sphincs.GetPublicKey(), message, sphincsSignature), Is.True);
        Assert.That(LeanPq.SphincsVerify(sphincs.GetPublicKey(), other, sphincsSignature), Is.False);
    }

    /// <summary>The first call on a second copy of the assembly, which has its own <c>Native</c> class.</summary>
    private static object? ProtocolVersionOfAFreshCopy()
    {
        var context = new System.Runtime.Loader.AssemblyLoadContext("fresh-copy", isCollectible: true);
        try
        {
            var assembly = context.LoadFromAssemblyPath(typeof(LeanPq).Assembly.Location);
            return assembly.GetType(typeof(LeanPq).FullName!)!.GetProperty("ProtocolVersion")!.GetValue(null);
        }
        finally
        {
            context.Unload();
        }
    }

    [Test]
    public void LoadsTheLibraryNamedByTheEnvironmentOnTheFirstCall()
    {
        if (string.IsNullOrEmpty(Environment.GetEnvironmentVariable("LEAN_PQ_NATIVE_PATH")))
        {
            Assert.Ignore("LEAN_PQ_NATIVE_PATH is not set");
        }
        Assert.That(ProtocolVersionOfAFreshCopy(), Is.EqualTo(LeanPq.ProtocolVersion));
    }

    [Test]
    public void TheNativePathOverrideAppliesToTheAbiMarkerToo()
    {
        // Resolved before the marker, a missing override fails the first call, in Native's initializer:
        // a marker bound to a bundled copy would let that call through and fail a later one instead.
        string? saved = Environment.GetEnvironmentVariable("LEAN_PQ_NATIVE_PATH");
        Environment.SetEnvironmentVariable("LEAN_PQ_NATIVE_PATH", Path.Combine(Path.GetTempPath(), "no-such-lean-pq-native"));
        try
        {
            var error = Assert.Throws<System.Reflection.TargetInvocationException>(() => ProtocolVersionOfAFreshCopy());
            Assert.That(error!.InnerException, Is.TypeOf<TypeInitializationException>());
            Assert.That(error.InnerException!.InnerException, Is.InstanceOf<DllNotFoundException>());
        }
        finally
        {
            Environment.SetEnvironmentVariable("LEAN_PQ_NATIVE_PATH", saved);
        }
    }

    [Test]
    public void XmssRejectsASecretKeyOfAnotherLength()
    {
        // Refused before any hashing: 32 bytes would build the whole tree.
        Assert.That(Assert.Throws<LeanPqException>(() => XmssSecretKey.FromBytes(new byte[31]))!.Message,
            Is.EqualTo("leanXMSS secret key must be 32 bytes, got 31"));
        Assert.Throws<ArgumentException>(() => XmssSecretKey.FromSeed(new byte[33]));
    }

    [Test]
    public void SecretKeysRoundTripThroughBytes()
    {
        byte[] message = Message(7);
        using (XmssSecretKey xmss = XmssSecretKey.FromSeedPruned(Bytes(3), 4))
        using (XmssSecretKey restored = XmssSecretKey.FromSeedPruned(xmss.ToBytes(), 4))
        {
            Assert.That(restored.GetPublicKey(), Is.EqualTo(xmss.GetPublicKey()));
            Assert.That(LeanPq.XmssVerify(xmss.GetPublicKey(), message, restored.Sign(message, 9)), Is.True);
        }
        using (SphincsSecretKey sphincs = SphincsSecretKey.FromSeed(Bytes(4)))
        using (SphincsSecretKey restored = SphincsSecretKey.FromBytes(sphincs.ToBytes()))
        {
            Assert.That(sphincs.ToBytes(), Is.EqualTo(Bytes(4)));
            Assert.That(restored.GetPublicKey(), Is.EqualTo(sphincs.GetPublicKey()));
            Assert.That(LeanPq.SphincsVerify(sphincs.GetPublicKey(), message, restored.Sign(message)), Is.True);
        }
    }

    [Test]
    public void XmssKeyLoadsFromItsTreeCache()
    {
        byte[] message = Message(7);
        using XmssSecretKey xmss = XmssSecretKey.FromSeedPruned(Bytes(7), 4);
        byte[] cache = xmss.CacheToBytes();
        byte[] publicKey = xmss.GetPublicKey();
        using (XmssSecretKey loaded = XmssSecretKey.FromCacheBytes(Bytes(7), publicKey, cache))
        {
            Assert.That(loaded.GetPublicKey(), Is.EqualTo(publicKey));
            Assert.That(loaded.GetLeafIndices(), Is.EqualTo((0u, 15u)));
            Assert.That(loaded.CacheToBytes(), Is.EqualTo(cache));
            byte[] signature = loaded.Sign(message, 3);
            Assert.That(signature, Is.EqualTo(xmss.Sign(message, 3)));
            Assert.That(LeanPq.XmssVerify(publicKey, message, signature), Is.True);
        }

        byte[] tampered = (byte[])cache.Clone();
        tampered[^1] ^= 1;
        byte[] otherKey;
        using (XmssSecretKey other = XmssSecretKey.FromSeedPruned(Bytes(8), 4))
        {
            otherKey = other.GetPublicKey();
        }
        Assert.Throws<LeanPqException>(() => XmssSecretKey.FromCacheBytes(Bytes(7), publicKey, cache.AsSpan(..^1)));
        Assert.Throws<LeanPqException>(() => XmssSecretKey.FromCacheBytes(Bytes(7), publicKey, tampered));
        Assert.Throws<LeanPqException>(() => XmssSecretKey.FromCacheBytes(Bytes(7), otherKey, cache));
        Assert.Throws<ArgumentException>(() => XmssSecretKey.FromCacheBytes(new byte[31], publicKey, cache));
    }

    [Test]
    public void VrfMatchesThePinnedVector()
    {
        using VrfKey key = VrfKey.FromSeedPruned(Bytes(9), 100, 199);
        Assert.That(key.GetRoot(), Is.EqualTo(VrfRoot));
        byte[] proof = key.GetProof(150);
        Assert.That(proof, Has.Length.EqualTo(LeanPq.VrfProofLength));
        Assert.That(LeanPq.VrfVerify(VrfRoot, 150, proof), Is.True);
        Assert.That(LeanPq.VrfVerify(VrfRoot, 151, proof), Is.False);
        Assert.That(LeanPq.VrfVerify(VrfRoot, 150, proof.AsSpan(..^1)), Is.False);
        foreach (uint slot in new uint[] { 100, 199 })
        {
            Assert.That(LeanPq.VrfVerify(VrfRoot, slot, key.GetProof(slot)), Is.True);
        }
    }

    [Test]
    public void VrfKeyLoadsFromItsCache()
    {
        using VrfKey key = VrfKey.FromSeedPruned(Bytes(9), 100, 199);
        byte[] cache = key.CacheToBytes();
        using (VrfKey loaded = VrfKey.FromCacheBytes(Bytes(9), VrfRoot, cache))
        {
            Assert.That(loaded.CacheToBytes(), Is.EqualTo(cache));
            Assert.That(LeanPq.VrfVerify(VrfRoot, 150, loaded.GetProof(150)), Is.True);
        }
        Assert.Throws<LeanPqException>(() => VrfKey.FromCacheBytes(Bytes(9), VrfRoot, cache.AsSpan(..^1)));
        Assert.Throws<LeanPqException>(() => VrfKey.FromCacheBytes(Bytes(9), new byte[40], cache));
        Assert.Throws<ArgumentException>(() => VrfKey.FromCacheBytes(Bytes(9), new byte[32], cache));
        Assert.Throws<ArgumentException>(() => VrfKey.FromCacheBytes(new byte[31], VrfRoot, cache));
    }

    [Test]
    public void VrfRejectsBadInput()
    {
        using (VrfKey key = VrfKey.FromSeedPruned(Bytes(9), 100, 199))
        {
            Assert.Throws<LeanPqException>(() => key.GetProof(99));
            Assert.Throws<LeanPqException>(() => key.GetProof(200));
        }
        Assert.Throws<LeanPqException>(() => VrfKey.FromSeedPruned(Bytes(9), 100, 99));
        Assert.Throws<ArgumentException>(() => VrfKey.FromSeedPruned(new byte[31], 100, 199));
    }

    [Test]
    public void DisposedKeysRefuseCalls()
    {
        XmssSecretKey xmss = XmssSecretKey.FromSeedPruned(Bytes(1), 4);
        xmss.Dispose();
        xmss.Dispose();
        Assert.Throws<ObjectDisposedException>(() => xmss.GetPublicKey());
        Assert.Throws<ObjectDisposedException>(() => xmss.Sign(Message(2), 0));
    }

    [Test]
    public void NativeErrorsStayOnTheirThread()
    {
        string rangeError = Assert.Throws<LeanPqException>(() => VrfKey.FromSeedPruned(Bytes(9), 100, 99).Dispose())!.Message;
        int workers = 4 * Environment.ProcessorCount;
        string?[] failures = new string?[workers];

        Parallel.For(0, workers, new ParallelOptions { MaxDegreeOfParallelism = workers }, worker =>
        {
            for (int iteration = 0; iteration < 1000 && failures[worker] is null; iteration++)
            {
                failures[worker] = ErrorMessage(() => XmssSecretKey.FromBytes([1]).Dispose()) switch
                {
                    "leanXMSS secret key must be 32 bytes, got 1" => ErrorMessage(() => VrfKey.FromSeedPruned(Bytes(9), 100, 99).Dispose()) == rangeError ? null : "range",
                    string other => other,
                    null => "no error",
                };
            }
        });

        Assert.That(failures, Is.All.Null);
    }

    [Test]
    public void AggregatesAtTheLastLeafIndexOfAPrunedKey()
    {
        const uint leaf = 7;
        byte[] signed = Message(0x44);
        using XmssSecretKey xmss = XmssSecretKey.FromSeedPruned(Bytes(5), 3);
        byte[] key = xmss.GetPublicKey();
        byte[] signature = xmss.Sign(signed, leaf);

        using (Aggregate aggregate = LeanPq.Aggregate([], [new SignedMessage(key, signed, signature)], [], LogInvRate))
        {
            Assert.That(aggregate.GetXmssClaims(), Is.EqualTo(new[] { new SignatureClaim(key, signed) }));
        }
        // The leaf index is the signature's first four bytes, big-endian: one more is refused.
        byte[] moved = (byte[])signature.Clone();
        moved[3]++;
        Assert.That(signature[0..4], Is.EqualTo(new byte[] { 0, 0, 0, 7 }));
        Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.Aggregate([], [new SignedMessage(key, signed, moved)], [], LogInvRate))!.Message,
            Is.EqualTo("leanXMSS input 0 (leaf index 8) does not verify"));
    }

    [Test]
    public void AggregationRefusesTooManyChildren()
    {
        byte[] message = Message(0x11);
        using XmssSecretKey key = XmssSecretKey.FromSeedPruned(Bytes(5), 4);
        using Aggregate leaf = LeanPq.Aggregate([], [new SignedMessage(key.GetPublicKey(), message, key.Sign(message, 0))], [], LogInvRate);
        Aggregate[] children = Enumerable.Repeat(leaf, 16).ToArray();
        using (LeanPq.Aggregate(children, [], [], LogInvRate)) { }
        Assert.Throws<LeanPqException>(() => LeanPq.Aggregate(Enumerable.Repeat(leaf, 33).ToArray(), [], [], LogInvRate));
    }

    [Test]
    public void AggregatesBothSchemesRecursively()
    {
        byte[] first = Message(0x11);
        byte[] second = Message(0x22);
        using XmssSecretKey xmss = XmssSecretKey.FromSeedPruned(Bytes(5), 4);
        using SphincsSecretKey sphincs = SphincsSecretKey.FromSeed(Bytes(6));
        byte[] xmssKey = xmss.GetPublicKey();
        byte[] sphincsKey = sphincs.GetPublicKey();

        using Aggregate left = LeanPq.Aggregate([], [new SignedMessage(xmssKey, first, xmss.Sign(first, 0))], [], LogInvRate);
        using Aggregate right = LeanPq.Aggregate([], [], [new SignedMessage(sphincsKey, second, sphincs.Sign(second))], LeanPq.MinLogInvRate);
        using Aggregate root = LeanPq.Aggregate([left, right], [new SignedMessage(xmssKey, second, xmss.Sign(second, 1))], [], LeanPq.MaxLogInvRate);
        using Aggregate received = Aggregate.FromBytes(root.ToBytes(), root.GetXmssClaims(), root.GetSphincsClaims());

        IReadOnlyList<SignatureClaim> xmssClaims = received.GetXmssClaims();
        Assert.That(xmssClaims, Is.EquivalentTo(new[] { new SignatureClaim(xmssKey, first), new SignatureClaim(xmssKey, second) }));
        IReadOnlyList<SignatureClaim> sphincsClaims = root.GetSphincsClaims();
        Assert.That(received.GetSphincsClaims(), Is.EqualTo(new[] { new SignatureClaim(sphincsKey, second) }));
        byte[] proof = root.ToBytes();
        Assert.That(received.ToBytes(), Is.EqualTo(proof));

        // The receiver may list the claims in any order, and a repeated claim counts once.
        using (Aggregate rebuilt = Aggregate.FromBytes(proof, [xmssClaims[1], xmssClaims[0], xmssClaims[1]], sphincsClaims))
        {
            Assert.That(rebuilt.GetXmssClaims(), Is.EqualTo(xmssClaims));
            Assert.That(rebuilt.GetSphincsClaims(), Is.EqualTo(sphincsClaims));
        }

        Assert.Throws<LeanPqException>(() => Aggregate.FromBytes(proof, [xmssClaims[0]], sphincsClaims));
        Assert.Throws<LeanPqException>(() => Aggregate.FromBytes(proof, xmssClaims, []));
        Assert.Throws<LeanPqException>(() => Aggregate.FromBytes(proof, [new SignatureClaim(xmssKey, first), new SignatureClaim(xmssKey, Message(0x33))], sphincsClaims));
        Assert.Throws<LeanPqException>(() => Aggregate.FromBytes(proof, sphincsClaims, xmssClaims));

        // Re-aggregating the root can keep only some of its claims, each one it covers.
        using (Aggregate only = LeanPq.AggregateOnly([root], [], [], [xmssClaims[0]], [], LogInvRate))
        {
            Assert.That(only.GetXmssClaims(), Is.EqualTo(new[] { xmssClaims[0] }));
            Assert.That(only.GetSphincsClaims(), Is.Empty);
        }
        LeanPqException uncovered = Assert.Throws<LeanPqException>(() => LeanPq.AggregateOnly([root], [], [], [new SignatureClaim(xmssKey, Message(0x33))], [], LogInvRate))!;
        Assert.That(uncovered.Message, Does.Contain("not covered by the inputs"));

        byte[] tampered = (byte[])proof.Clone();
        tampered[^1] ^= 1;
        Assert.Throws<LeanPqException>(() => Aggregate.FromBytes(tampered, xmssClaims, sphincsClaims));
        Assert.Throws<LeanPqException>(() => Aggregate.FromBytes(proof.AsSpan(..^1), xmssClaims, sphincsClaims));
        Assert.Throws<LeanPqException>(() => Aggregate.FromBytes([], xmssClaims, sphincsClaims));
    }

    [Test]
    public void ShortSignatureFailsVerificationButIsAnArgumentErrorInAggregation()
    {
        byte[] key = new byte[LeanPq.PublicKeyLength];
        byte[] message = new byte[LeanPq.MessageLength];
        SignedMessage input = new(key, message, []);
        Assert.That(LeanPq.XmssVerify(key, message, []), Is.False);
        Assert.Throws<ArgumentException>(() => LeanPq.Aggregate([], [input], [], LogInvRate));
        Assert.Throws<ArgumentException>(() => LeanPq.AggregateOnly([], [], [input], [], [], LogInvRate));
    }

    [TestCase(LeanPq.MinLogInvRate - 1)]
    [TestCase(LeanPq.MaxLogInvRate + 1)]
    public void RefusesARateOutOfRange(int logInvRate)
    {
        string expected = $"log_inv_rate takes 1 to 4, got {logInvRate}";
        Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.Aggregate([], [], [], logInvRate))!.Message, Is.EqualTo(expected));
        Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.AggregateOnly([], [], [], [], [], logInvRate))!.Message, Is.EqualTo(expected));
    }

    [Test]
    public void RefusesANegativeRate() =>
        Assert.Throws<ArgumentOutOfRangeException>(() => LeanPq.Aggregate([], [], [], -1));

    [Test]
    public void AggregatesNoInput()
    {
        using Aggregate empty = LeanPq.Aggregate([], [], [], LogInvRate);
        Assert.That(empty.GetXmssClaims(), Is.Empty);
        Assert.That(empty.GetSphincsClaims(), Is.Empty);
        using Aggregate received = Aggregate.FromBytes(empty.ToBytes(), [], []);
        Assert.That(received.ToBytes(), Is.EqualTo(empty.ToBytes()));
    }

    [Test]
    public void AggregatesBlobsAndCarriesTheirCommitment()
    {
        using BlobMatrix blobs = BlobMatrix.Build([Filled(LeanPq.BlobLength, 1)]);
        byte[] commitment = blobs.GetCommitment();
        Assert.That(commitment, Has.Length.EqualTo(LeanPq.DaCommitmentLength));
        using Aggregate leaf = LeanPq.Aggregate([], [], [], LogInvRate, blobs: blobs);
        Assert.That(leaf.GetDaCommitment(), Is.EqualTo(commitment));
        byte[] proof = leaf.ToBytes();
        using (Aggregate received = Aggregate.FromBytes(proof, [], [], daCommitment: commitment))
        {
            Assert.That(received.GetDaCommitment(), Is.EqualTo(commitment));
        }
        Assert.That(Assert.Throws<LeanPqException>(() => Aggregate.FromBytes(proof, [], []))!.Message,
            Does.Contain("does not prove the given claims"));
        using (Aggregate parent = LeanPq.Aggregate([leaf], [], [], LogInvRate))
        {
            Assert.That(parent.GetDaCommitment(), Is.EqualTo(commitment));
        }

        // AggregateOnly may drop the commitment, and refuses one that no input carries.
        using (Aggregate only = LeanPq.AggregateOnly([leaf], [], [], [], [], LogInvRate))
        {
            Assert.That(only.GetDaCommitment(), Is.Null);
        }
        byte[] other;
        using (BlobMatrix otherBlobs = BlobMatrix.Build([Filled(LeanPq.BlobLength, 2)]))
        {
            other = otherBlobs.GetCommitment();
        }
        Assert.That(
            Assert.Throws<LeanPqException>(
                () => LeanPq.AggregateOnly([leaf], [], [], [], [], LogInvRate, daCommitment: other))!.Message,
            Does.Contain("not a child's"));

        // With exact claims and no child, the blobs give the commitment.
        using Aggregate exact = LeanPq.AggregateOnly(
            [], [], [], [], [], LogInvRate, blobs: blobs, daCommitment: commitment);
        Assert.That(exact.GetDaCommitment(), Is.EqualTo(commitment));
    }

    [Test]
    public void CommitsToBlobsAsPinned()
    {
        byte[][] blobs = [new byte[LeanPq.BlobLength], new byte[LeanPq.BlobLength]];
        for (int k = 0; k < blobs.Length; k++)
        {
            for (int j = 0; j < LeanPq.BlobLength; j++)
            {
                blobs[k][j] = (byte)(j + 97 * k);
            }
        }
        using BlobMatrix matrix = BlobMatrix.Build(blobs);
        Assert.That(matrix.GetCommitment(), Is.EqualTo(Convert.FromHexString(
            "8683e0c14038bbb3b6f4e852a43fd3d900ce02394c1579db80ece8ab2a905ea49209cda93dedce45")));
    }

    [Test]
    public void DisposedBlobMatrixRefusesCalls()
    {
        BlobMatrix blobs = BlobMatrix.Build([Filled(LeanPq.BlobLength, 1)]);
        blobs.Dispose();
        blobs.Dispose();
        Assert.Throws<ObjectDisposedException>(() => blobs.GetCommitment());
        Assert.Throws<ObjectDisposedException>(() => LeanPq.Aggregate([], [], [], LogInvRate, blobs: blobs).Dispose());
    }

    [Test]
    public void RefusesABlobMatrixOfNoBlobTooManyOrAWrongLength()
    {
        foreach (int count in new[] { 0, LeanPq.MaxBlobs + 1 })
        {
            byte[][] blobs = Enumerable.Repeat(new byte[LeanPq.BlobLength], count).ToArray();
            Assert.That(Assert.Throws<LeanPqException>(() => BlobMatrix.Build(blobs).Dispose())!.Message,
                Is.EqualTo($"a blob matrix takes 1 to 32 blobs, got {count}"));
        }
        Assert.Throws<ArgumentException>(() => BlobMatrix.Build([new byte[LeanPq.BlobLength - 1]]).Dispose());
    }

    [Test]
    public void ExportsTheProtocolVersion()
    {
        Assert.That(LeanPq.ProtocolVersion, Is.GreaterThanOrEqualTo(1u));
    }

    [Test]
    public void WarmsMemory()
    {
        LeanPq.WarmMemory(1 << 20);
        Assert.Throws<ArgumentOutOfRangeException>(() => LeanPq.WarmMemory(-1));
        // Warming does nothing on Windows.
        if (!OperatingSystem.IsWindows())
        {
            Assert.Throws<LeanPqException>(() => LeanPq.WarmMemory(long.MaxValue));
        }
    }

    [Test]
    public void SetupKeepsItsFirstThreadCount()
    {
        // 0 also passes after an earlier test's aggregation started the prover, with 0 threads.
        LeanPq.Setup(0);
        LeanPq.SetLowMemory(false);
        Assert.Throws<LeanPqException>(() => LeanPq.Setup(1));
        Assert.Throws<ArgumentOutOfRangeException>(() => LeanPq.Setup(-1));
    }

    private static string? ErrorMessage(Action action)
    {
        try
        {
            action();
            return null;
        }
        catch (LeanPqException error)
        {
            return error.Message;
        }
    }

    private static byte[] Bytes(byte value) => Filled(LeanPq.SeedLength, value);

    private static byte[] Message(byte value) => Filled(LeanPq.MessageLength, value);

    private static byte[] Filled(int length, byte value)
    {
        byte[] bytes = new byte[length];
        Array.Fill(bytes, value);
        return bytes;
    }
}
