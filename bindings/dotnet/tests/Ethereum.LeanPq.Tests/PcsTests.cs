using System.Buffers.Binary;
using System.Security.Cryptography;
using NUnit.Framework;

namespace Ethereum.PostQuantum.Tests;

public class PcsTests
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

    private static readonly int[] OpeningLengths = [233792, 225248];

    private static readonly string[] OpeningHashes =
    [
        "396cc3cd69766df29ca0f1d3649383c458a24d2352c6753c4fee85aaf2d97185",
        "6032e197f0ac0c906615fbfb6174dc6b5dfb40e0b2ff24692f420eff09c54ad3",
    ];

    private static readonly byte[] S12 = Convert.FromHexString("d8664d3571042dbca1ecaf3c66198d65eb795d81e7a9c2e19be3c30d43da23c10c191167cd6132c6");
    private static readonly byte[] S21 = Convert.FromHexString("6ccf7367ca02e15d432eda1b841bbf4e1f37e5625d6272476cb7d1773879450fde7b738d01d4d258");
    private static readonly byte[] S1 = Convert.FromHexString("d8ef6caec862cec7c2437a2576b10e6a83d177e1ef19fe8e8640af25c725700444ab046c78b7974c");
    private static readonly byte[] S11 = Convert.FromHexString("08e7f6ed2316631254c9d39834c14b56be9f6dcd2b33fc84b3e80f29d2a6a4fe0d7b2fffe1f9c8ec");

    private byte[][] _commitments = null!;
    private (byte[] Claim, byte[] Opening) _first;
    private (byte[] Claim, byte[] Opening) _second;

    [OneTimeSetUp]
    public void CommitAndOpen()
    {
        _commitments = new byte[2][];
        var openings = new (byte[] Claim, byte[] Opening)[2];
        for (int seed = 1; seed <= 2; seed++)
        {
            using PcsCommitted committed = PcsCommitted.Commit(Words(seed));
            _commitments[seed - 1] = committed.GetCommitment();
            openings[seed - 1] = committed.Open(Point(seed));
        }
        (_first, _second) = (openings[0], openings[1]);
    }

    [Test]
    public void MatchesThePinnedVectors()
    {
        (byte[] Claim, byte[] Opening)[] openings = [_first, _second];
        for (int index = 0; index < 2; index++)
        {
            (byte[] claim, byte[] opening) = openings[index];
            Assert.That(_commitments[index], Is.EqualTo(Commitments[index]));
            Assert.That(claim, Is.EqualTo((byte[])[1, 16, .. Commitments[index], .. Point(index + 1), .. Values[index]]));
            Assert.That(claim[^LeanPq.PcsElementLength..], Is.EqualTo(Values[index]));
            Assert.That(opening, Has.Length.EqualTo(OpeningLengths[index]));
            Assert.That(Convert.ToHexStringLower(SHA256.HashData(opening)), Is.EqualTo(OpeningHashes[index]));
            Assert.That(LeanPq.PcsVerify(claim, opening), Is.True);
        }

        Assert.That(LeanPq.PcsStatement([_first.Claim, _second.Claim]), Is.EqualTo(S12));
        Assert.That(LeanPq.PcsStatement([_second.Claim, _first.Claim]), Is.EqualTo(S21));
        Assert.That(LeanPq.PcsStatement([_first.Claim]), Is.EqualTo(S1));
        Assert.That(LeanPq.PcsStatement([_first.Claim, _first.Claim]), Is.EqualTo(S11));
    }

    [Test]
    public void CommitRefusesOtherWordCounts()
    {
        foreach (int count in new[] { (1 << 16) - 1, 1 << 15, 3 << 15, 0 })
        {
            Assert.That(Assert.Throws<LeanPqException>(() => PcsCommitted.Commit(new ulong[count]).Dispose())!.Message,
                Is.EqualTo($"leanPCS commits to 2^n words with 16 <= n <= 32, got {count} words"));
        }
    }

    [Test]
    public void ACommitmentOpensOnce()
    {
        PcsCommitted committed = PcsCommitted.Commit(Words(1));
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
        Assert.That(LeanPq.PcsVerify(_first.Claim, Flipped(_first.Opening)), Is.False);
        Assert.That(LeanPq.PcsVerify(_first.Claim, _second.Opening), Is.False);
        Assert.That(LeanPq.PcsVerify(_second.Claim, _first.Opening), Is.False);
        Assert.That(LeanPq.PcsVerify(_first.Claim, []), Is.False);

        byte[] version = (byte[])_first.Claim.Clone();
        version[0] = 2;
        byte[] variables = (byte[])_first.Claim.Clone();
        variables[1] = 15;
        foreach (byte[] malformed in new[] { _first.Claim[..^1], version, variables, [] })
        {
            Assert.That(LeanPq.PcsVerify(malformed, _first.Opening), Is.False);
            Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.PcsStatement([malformed]))!.Message,
                Is.EqualTo("malformed leanPCS claim: the bytes are not a version 1 claim on 2^16 to 2^32 words"));
        }

        foreach (int count in new[] { 0, 17 })
        {
            Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.PcsStatement(Enumerable.Repeat(_first.Claim, count).ToArray()))!.Message,
                Is.EqualTo($"a leanPCS statement takes 1 to 16 claims, got {count}"));
        }
        Assert.That(LeanPq.PcsStatement(Enumerable.Repeat(_first.Claim, LeanPq.PcsMaxClaimsPerStatement).ToArray()),
            Has.Length.EqualTo(LeanPq.PcsStatementLength));
    }

    [Test]
    public void AggregatesOpeningsAloneAndWithSignatures()
    {
        using Aggregate leaf = LeanPq.Aggregate([], [], [], [[_first, _second]]);
        Assert.That(leaf.GetPcsStatements(), Is.EqualTo(new[] { S12 }));
        Assert.That(leaf.GetXmssClaims(), Is.Empty);
        Assert.That(leaf.GetSphincsClaims(), Is.Empty);

        byte[] proof = leaf.ToBytes();
        foreach (byte[][] statements in new byte[][][] { [S12], [S12, S12] })
        {
            using Aggregate received = Aggregate.FromBytes(proof, [], [], statements);
            Assert.That(received.GetPcsStatements(), Is.EqualTo(new[] { S12 }));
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
        using Aggregate mixed = LeanPq.Aggregate([leaf], [signed], [], [[_first]]);
        Assert.That(mixed.GetPcsStatements(), Is.EqualTo(new[] { S12, S1 }));
        Assert.That(mixed.GetXmssClaims(), Is.EqualTo(new[] { claim }));
        using (Aggregate received = Aggregate.FromBytes(mixed.ToBytes(), [claim], [], [S1, S12]))
        {
            Assert.That(received.GetPcsStatements(), Is.EqualTo(new[] { S12, S1 }));
        }

        using (Aggregate kept = LeanPq.AggregateOnly([mixed], [], [], [], [], pcsStatements: [S1, S1]))
        {
            Assert.That(kept.GetPcsStatements(), Is.EqualTo(new[] { S1 }));
            Assert.That(kept.GetXmssClaims(), Is.Empty);
            using Aggregate received = Aggregate.FromBytes(kept.ToBytes(), [], [], [S1]);
            Assert.That(received.GetPcsStatements(), Is.EqualTo(new[] { S1 }));
        }
        Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.AggregateOnly([leaf], [], [], [], [], pcsStatements: [S1]))!.Message,
            Does.Contain(Uncovered));
    }

    [Test]
    public void AggregationRefusesBadOpenings()
    {
        (byte[], byte[]) tampered = (_first.Claim, Flipped(_first.Opening));
        Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.Aggregate([], [], [], [[_first], [_second, tampered]]))!.Message,
            Is.EqualTo("leanPCS opening 1 of statement 1 does not verify"));
        Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.AggregateOnly([], [], [], [], [], [[tampered]]))!.Message,
            Is.EqualTo("leanPCS opening 0 of statement 0 does not verify"));

        var sixteen = Enumerable.Repeat(_first, LeanPq.PcsMaxRawOpenings).ToArray();
        Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.Aggregate([], [], [], [sixteen, [_second]]))!.Message,
            Is.EqualTo("aggregation takes at most 16 raw leanPCS openings, got 17"));
        Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.Aggregate([], [], [], [[.. sixteen, _first]]))!.Message,
            Is.EqualTo("a leanPCS statement takes 1 to 16 claims, got 17"));
        Assert.That(Assert.Throws<LeanPqException>(() => LeanPq.Aggregate([], [], [], [[]]))!.Message,
            Is.EqualTo("a leanPCS statement takes 1 to 16 claims, got 0"));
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
        byte[] point = new byte[16 * LeanPq.PcsElementLength];
        for (int j = 0; j < 16; j++)
        {
            Span<byte> element = point.AsSpan(j * LeanPq.PcsElementLength, LeanPq.PcsElementLength);
            BinaryPrimitives.WriteUInt64BigEndian(element, 2);
            BinaryPrimitives.WriteUInt64BigEndian(element[8..], 1);
            BinaryPrimitives.WriteUInt64BigEndian(element[16..], (ulong)(j + seed));
        }
        return point;
    }
}
