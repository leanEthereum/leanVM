using System.Buffers.Binary;
using System.Security.Cryptography;
using NUnit.Framework;

namespace Ethereum.PostQuantum.Tests;

public class LeanpcsTests
{
    private const string Uncovered = "not covered by the inputs";

    private const int LogInvRate = LeanPqTests.LogInvRate;

    private static readonly byte[][] Commitments =
    [
        Convert.FromHexString("ecdcd3480e10308e55fc236bb1ee062c154da7b7f67ec513844035b7c5c6be2e2d8222a36a22789b"),
        Convert.FromHexString("74238ad694a475af5b9872d97779b565501bdf69e2c944518bd894e4a6600056eb276416714ce495"),
    ];

    private static readonly byte[][] Values =
    [
        Convert.FromHexString("0019894023964876000d628cda7e47f100802d6ed580eaaa"),
        Convert.FromHexString("02d532bf6ba0c98e015825711195464303a11f9f6b027d42"),
    ];

    private static readonly int[] OpeningProofLengths = [252576, 257424];

    private static readonly string[] OpeningProofHashes =
    [
        "0046edeff473815597d1a2d9d76fd7fc2a92856c11f27a92501bbf4287e1df73",
        "7acb38dec1e2b8a45fcf743c6922cf96a06bf6d19827f80be563fcac5ac474fe",
    ];

    private static readonly byte[] S12 = Convert.FromHexString("dfaa7275922e5c1652ba7ec791b13e6a8491e09177a1189f4767c3b91e762df777e1d9477df048f0");
    private static readonly byte[] S21 = Convert.FromHexString("0113167a288664e2031ddee260645ff5e02a926c592a7e5f04ebb47a1a0056eb0fb6ebd657e347b4");
    private static readonly byte[] S1 = Convert.FromHexString("0a60b6c51e6d179fb09bc5cd74df9ef77c58c65cf12457ea925a98a03c1319766c55a49610facd3d");
    private static readonly byte[] S11 = Convert.FromHexString("02128962c53fcd755d0279186abd4addd9c7e3874abdaa2355aa8580a2bdd5a82e7d41f3461db520");

    private byte[][] _commitments = null!;
    private (byte[] Claim, byte[] OpeningProof) _first;
    private (byte[] Claim, byte[] OpeningProof) _second;

    [OneTimeSetUp]
    public void CommitAndOpen()
    {
        _commitments = new byte[2][];
        var openingProofs = new (byte[] Claim, byte[] OpeningProof)[2];
        for (int seed = 1; seed <= 2; seed++)
        {
            using LeanpcsCommitted committed = LeanPq.LeanpcsCommit(Words(seed));
            _commitments[seed - 1] = committed.GetCommitment();
            openingProofs[seed - 1] = committed.Open(Point(seed));
        }
        (_first, _second) = (openingProofs[0], openingProofs[1]);
    }

    [Test]
    public void MatchesThePinnedVectors()
    {
        (byte[] Claim, byte[] OpeningProof)[] openingProofs = [_first, _second];
        for (int index = 0; index < 2; index++)
        {
            (byte[] claim, byte[] openingProof) = openingProofs[index];
            Assert.That(_commitments[index], Is.EqualTo(Commitments[index]));
            Assert.That(claim, Is.EqualTo((byte[])[1, 16, .. Commitments[index], .. Point(index + 1), .. Values[index]]));
            Assert.That(claim[^LeanPq.LeanpcsElementLength..], Is.EqualTo(Values[index]));
            Assert.That(openingProof, Has.Length.EqualTo(OpeningProofLengths[index]));
            Assert.That(Convert.ToHexStringLower(SHA256.HashData(openingProof)), Is.EqualTo(OpeningProofHashes[index]));
            Assert.That(LeanPq.LeanpcsVerify(claim, openingProof), Is.True);
        }

        Assert.That(LeanPq.LeanpcsStatement([_first.Claim, _second.Claim]), Is.EqualTo(S12));
        Assert.That(LeanPq.LeanpcsStatement([_second.Claim, _first.Claim]), Is.EqualTo(S21));
        Assert.That(LeanPq.LeanpcsStatement([_first.Claim]), Is.EqualTo(S1));
        Assert.That(LeanPq.LeanpcsStatement([_first.Claim, _first.Claim]), Is.EqualTo(S11));
    }

    [Test]
    public void CommitRefusesOtherWordCounts()
    {
        foreach (int count in new[] { (1 << 16) - 1, 1 << 15, 3 << 15, 0 })
        {
            Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.LeanpcsCommit(new ulong[count]).Dispose())!.Message,
                Is.EqualTo($"leanPCS commits to 2^n words with 16 <= n <= 32, got {count} words"));
        }
    }

    [Test]
    public void ACommitmentOpensOnce()
    {
        LeanpcsCommitted committed = LeanPq.LeanpcsCommit(Words(1));
        byte[] point = Point(1);
        foreach (int length in new[] { 383, 360, 0 })
        {
            Assert.That(Assert.Throws<LeanPqException>(() => committed.Open(new byte[length]))!.Message,
                Is.EqualTo($"leanPCS point must be 384 bytes, got {length}"));
        }
        Assert.That(committed.Open(point).Claim, Is.EqualTo(_first.Claim));
        Assert.That(Assert.Throws<LeanPqException>(() => committed.Open(point))!.Message,
            Is.EqualTo("this leanPCS commitment is already opened"));
        Assert.That(committed.GetCommitment(), Is.EqualTo(Commitments[0]));

        committed.Dispose();
        committed.Dispose();
        Assert.Throws<ObjectDisposedException>(() => committed.GetCommitment());
        Assert.Throws<ObjectDisposedException>(() => committed.Open(point));
    }

    [Test]
    public void VerifyAndStatementRefuseBadInput()
    {
        Assert.That(LeanPq.LeanpcsVerify(_first.Claim, Flipped(_first.OpeningProof)), Is.False);
        Assert.That(LeanPq.LeanpcsVerify(_first.Claim, _second.OpeningProof), Is.False);
        Assert.That(LeanPq.LeanpcsVerify(_second.Claim, _first.OpeningProof), Is.False);
        Assert.That(LeanPq.LeanpcsVerify(_first.Claim, []), Is.False);

        byte[] version = (byte[])_first.Claim.Clone();
        version[0] = 2;
        byte[] variables = (byte[])_first.Claim.Clone();
        variables[1] = 15;
        foreach (byte[] malformed in new[] { _first.Claim[..^1], version, variables, [] })
        {
            Assert.That(LeanPq.LeanpcsVerify(malformed, _first.OpeningProof), Is.False);
            Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.LeanpcsStatement([malformed]))!.Message,
                Is.EqualTo("malformed leanPCS claim: the bytes are not a version 1 claim on 2^16 to 2^32 words"));
        }

        foreach (int count in new[] { 0, LeanPq.LeanpcsMaxClaimsPerStatement + 1 })
        {
            Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.LeanpcsStatement(Enumerable.Repeat(_first.Claim, count).ToArray()))!.Message,
                Is.EqualTo(ClaimCount(count)));
        }
        Assert.That(LeanPq.LeanpcsStatement(Enumerable.Repeat(_first.Claim, LeanPq.LeanpcsMaxClaimsPerStatement).ToArray()),
            Has.Length.EqualTo(LeanPq.LeanpcsStatementLength));
    }

    [Test]
    public void AggregatesOpeningProofsAloneAndWithSignatures()
    {
        using Aggregate leaf = LeanPq.Aggregate([], [], [], LogInvRate, [_first, _second]);
        Assert.That(leaf.GetLeanpcsStatements(), Is.EqualTo(new[] { S12 }));
        Assert.That(leaf.GetXmssClaims(), Is.Empty);
        Assert.That(leaf.GetSphincsClaims(), Is.Empty);

        byte[] proof = leaf.ToBytes();
        foreach (byte[][] statements in new byte[][][] { [S12], [S12, S12] })
        {
            using Aggregate received = Aggregate.FromBytes(proof, [], [], statements);
            Assert.That(received.GetLeanpcsStatements(), Is.EqualTo(new[] { S12 }));
        }
        foreach (byte[][] statements in new byte[][][] { [], [S21], [S12, S1] })
        {
            Assert.That(Assert.Throws<LeanPqException>(() => Aggregate.FromBytes(proof, [], [], statements))!.Message,
                Does.Contain("does not prove the given claims"));
        }
        Assert.Throws<LeanPqException>(() => Aggregate.FromBytes(proof, [], []));
        Assert.Throws<ArgumentException>(() => Aggregate.FromBytes(proof, [], [], [new byte[39]]));

        byte[] message = new byte[LeanPq.MessageLength];
        using XmssSecretKey xmss = XmssSecretKey.FromSeedPruned(new byte[LeanPq.SeedLength], 4);
        SignedMessage signed = new(xmss.GetPublicKey(), message, xmss.Sign(message, 0));
        SignatureClaim claim = new(xmss.GetPublicKey(), message);
        using Aggregate mixed = LeanPq.Aggregate([leaf], [signed], [], LogInvRate, [_first]);
        Assert.That(mixed.GetLeanpcsStatements(), Is.EqualTo(new[] { S1, S12 }));
        Assert.That(mixed.GetXmssClaims(), Is.EqualTo(new[] { claim }));
        using (Aggregate received = Aggregate.FromBytes(mixed.ToBytes(), [claim], [], [S12, S1]))
        {
            Assert.That(received.GetLeanpcsStatements(), Is.EqualTo(new[] { S1, S12 }));
        }

        using (Aggregate kept = LeanPq.AggregateOnly([mixed], [], [], [], [], LogInvRate, leanpcsStatements: [S1, S1]))
        {
            Assert.That(kept.GetLeanpcsStatements(), Is.EqualTo(new[] { S1 }));
            Assert.That(kept.GetXmssClaims(), Is.Empty);
            using Aggregate received = Aggregate.FromBytes(kept.ToBytes(), [], [], [S1]);
            Assert.That(received.GetLeanpcsStatements(), Is.EqualTo(new[] { S1 }));
        }
        Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.AggregateOnly([leaf], [], [], [], [], LogInvRate, leanpcsStatements: [S1]))!.Message,
            Does.Contain(Uncovered));
    }

    [Test]
    public void AggregationRefusesBadOpeningProofs()
    {
        (byte[], byte[]) tampered = (_first.Claim, Flipped(_first.OpeningProof));
        Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.Aggregate([], [], [], LogInvRate, [_first, _second, tampered]))!.Message,
            Is.EqualTo("leanPCS opening proof 2 does not verify"));
        Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.AggregateOnly([], [], [], [], [], LogInvRate, [tampered]))!.Message,
            Is.EqualTo("leanPCS opening proof 0 does not verify"));

        var tooMany = Enumerable.Repeat(_first, LeanPq.LeanpcsMaxClaimsPerStatement + 1).ToArray();
        Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.Aggregate([], [], [], LogInvRate, tooMany))!.Message,
            Is.EqualTo(ClaimCount(tooMany.Length)));
    }

    private static string ClaimCount(int count) =>
        $"a leanPCS statement takes 1 to {LeanPq.LeanpcsMaxClaimsPerStatement} claims, got {count}";

    private static byte[] Flipped(byte[] bytes)
    {
        byte[] flipped = (byte[])bytes.Clone();
        flipped[^1] ^= 1;
        return flipped;
    }

    /// <summary>The <c>2^16</c> words <c>i + seed</c>.</summary>
    private static ulong[] Words(int seed) => [.. Enumerable.Range(seed, 1 << 16).Select(word => (ulong)word)];

    /// <summary>16 elements, coordinate <c>j</c> being <c>(j + seed, 1, 2)</c>.</summary>
    private static byte[] Point(int seed)
    {
        byte[] point = new byte[16 * LeanPq.LeanpcsElementLength];
        for (int j = 0; j < 16; j++)
        {
            Span<byte> element = point.AsSpan(j * LeanPq.LeanpcsElementLength, LeanPq.LeanpcsElementLength);
            BinaryPrimitives.WriteUInt64BigEndian(element, 2);
            BinaryPrimitives.WriteUInt64BigEndian(element[8..], 1);
            BinaryPrimitives.WriteUInt64BigEndian(element[16..], (ulong)(j + seed));
        }
        return point;
    }
}
