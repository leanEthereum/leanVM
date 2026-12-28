using System.Buffers.Binary;
using System.Security.Cryptography;
using NUnit.Framework;

namespace Ethereum.PostQuantum.Tests;

public class LeanpcsTests
{
    private const string Uncovered = "not covered by the inputs";

    private static readonly byte[][] Commitments =
    [
        Convert.FromHexString("8ef755bb2e6a02a3dc65013b7588359d188752d2a3544619ebf65a0e3b8a3134f2b4bfa4b44751d4073fcdbea74eb845932446d08277f67808023d1fec75c11f"),
        Convert.FromHexString("a7aa20bb59d24b4c116f2cb42c6233d2bf91ac0ce49932b8a7f929c15ab424ac974465764aa57116c16d436431a78fe22d79db0430af129d036fc7d6671eaa1d"),
    ];

    private static readonly byte[][] Values =
    [
        Convert.FromHexString("0019894023964876000d628cda7e47f100802d6ed580eaaa"),
        Convert.FromHexString("02d532bf6ba0c98e015825711195464303a11f9f6b027d42"),
    ];

    private static readonly int[] OpeningProofLengths = [233792, 225248];

    private static readonly string[] OpeningProofHashes =
    [
        "396cc3cd69766df29ca0f1d3649383c458a24d2352c6753c4fee85aaf2d97185",
        "6032e197f0ac0c906615fbfb6174dc6b5dfb40e0b2ff24692f420eff09c54ad3",
    ];

    private static readonly byte[] S12 = Convert.FromHexString("17b3d23d42577e94ab46fbd369b404ffc31fda215775c03e65c45c32746903f376ac311c5bb731ca");
    private static readonly byte[] S21 = Convert.FromHexString("14aa0b7bae2757529b918bb1283ac41be61bd922cdce8180be2e9b98e46e366b969ea2c754e3deab");
    private static readonly byte[] S1 = Convert.FromHexString("d82410967bb75a5b90e89c2269cc0daca649bdccaa5f4c14cb976ddb065902220513383ba6f78ad1");
    private static readonly byte[] S11 = Convert.FromHexString("353ed062e5e24d31a6b3e2817bdd4042c458ce6c23dc0d7a2f6f5cdd9053c58a1035f00b0b3fa877");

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

        foreach (int count in new[] { 0, 256 })
        {
            Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.LeanpcsStatement(Enumerable.Repeat(_first.Claim, count).ToArray()))!.Message,
                Is.EqualTo($"a leanPCS statement takes 1 to 255 claims, got {count}"));
        }
        byte[] hash = LeanPq.LeanpcsClaimHash(_first.Claim);
        Assert.That(LeanPq.LeanpcsStatement(Enumerable.Repeat(_first.Claim, LeanPq.LeanpcsMaxClaimsPerStatement).ToArray()),
            Is.EqualTo(LeanPq.LeanpcsStatementOfHashes(Enumerable.Repeat(hash, LeanPq.LeanpcsMaxClaimsPerStatement).ToArray())));
    }

    [Test]
    public void AggregatesOpeningProofsAloneAndWithSignatures()
    {
        using Aggregate leaf = LeanPq.Aggregate([], [], [], [_first, _second]);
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
        using Aggregate mixed = LeanPq.Aggregate([leaf], [signed], [], [_first]);
        Assert.That(mixed.GetLeanpcsStatements(), Is.EqualTo(new[] { S12, S1 }));
        Assert.That(mixed.GetXmssClaims(), Is.EqualTo(new[] { claim }));
        using (Aggregate received = Aggregate.FromBytes(mixed.ToBytes(), [claim], [], [S1, S12]))
        {
            Assert.That(received.GetLeanpcsStatements(), Is.EqualTo(new[] { S12, S1 }));
        }

        using (Aggregate kept = LeanPq.AggregateOnly([mixed], [], [], [], [], leanpcsStatements: [S1, S1]))
        {
            Assert.That(kept.GetLeanpcsStatements(), Is.EqualTo(new[] { S1 }));
            Assert.That(kept.GetXmssClaims(), Is.Empty);
            using Aggregate received = Aggregate.FromBytes(kept.ToBytes(), [], [], [S1]);
            Assert.That(received.GetLeanpcsStatements(), Is.EqualTo(new[] { S1 }));
        }
        Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.AggregateOnly([leaf], [], [], [], [], leanpcsStatements: [S1]))!.Message,
            Does.Contain(Uncovered));
    }

    [Test]
    public void MergesTwoStatementsOfTheChildren()
    {
        byte[] h1 = LeanPq.LeanpcsClaimHash(_first.Claim);
        byte[] h2 = LeanPq.LeanpcsClaimHash(_second.Claim);
        Assert.That(LeanPq.LeanpcsStatementOfHashes([h1, h2]), Is.EqualTo(S12));
        using Aggregate child = LeanPq.Aggregate([], [], [], [_first]);
        using Aggregate merged = LeanPq.Aggregate([child], [], [], leanpcsMerge: ([h1], [h1]));
        Assert.That(merged.GetLeanpcsStatements(), Is.EqualTo(new[] { S11, S1 }));

        const string count = "at most 255 claims together";
        Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.Aggregate([child], [], [], leanpcsMerge: ([], [])))!.Message,
            Does.Contain(count));
        Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.Aggregate([child], [], [], leanpcsMerge: ([h1], [])))!.Message,
            Does.Contain(count));
        Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.Aggregate([child], [], [], leanpcsMerge: ([h1], [h2])))!.Message,
            Does.Contain("a merged leanPCS statement is not a child's"));
    }

    [Test]
    public void AggregationRefusesBadOpeningProofs()
    {
        (byte[], byte[]) tampered = (_first.Claim, Flipped(_first.OpeningProof));
        Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.Aggregate([], [], [], [_first, _second, tampered]))!.Message,
            Is.EqualTo("leanPCS opening proof 2 does not verify"));
        Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.AggregateOnly([], [], [], [], [], [tampered]))!.Message,
            Is.EqualTo("leanPCS opening proof 0 does not verify"));

        var seventeen = Enumerable.Repeat(_first, LeanPq.LeanpcsMaxRawClaims + 1).ToArray();
        Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.Aggregate([], [], [], seventeen))!.Message,
            Is.EqualTo("a raw leanPCS statement takes at most 16 claims, got 17"));
    }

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
