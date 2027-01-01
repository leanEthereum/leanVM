namespace Ethereum.PostQuantum;

/// <summary>
/// A verified proof that every listed public key signed its message, across leanXMSS and
/// leanSPHINCS, and of every listed leanPCS statement, and, with a DA commitment, that it commits to blobs
/// proven encoded. Its encoding is the proof alone: send the claims, statements and DA commitment alongside it, or let
/// the receiver rebuild them, and check it with <see cref="FromBytes"/>.
/// </summary>
public sealed unsafe class Aggregate : IDisposable
{
    internal Aggregate(AggregateHandle handle) => Handle = handle;

    internal AggregateHandle Handle { get; }

    /// <summary>
    /// Verifies that <paramref name="proof"/>, from <see cref="ToBytes"/>, proves exactly the given
    /// claims and 40-byte leanPCS statements, in any order, and the 40-byte DA commitment (null for none); a repeated
    /// claim or statement counts once.
    /// </summary>
    /// <exception cref="ArgumentException">A statement or the DA commitment is not 40 bytes.</exception>
    /// <exception cref="LeanPqException">
    /// The bytes are not a proof of exactly these claims, statements and DA commitment.
    /// </exception>
    public static Aggregate FromBytes(
        ReadOnlySpan<byte> proof, IReadOnlyList<SignatureClaim> xmssClaims, IReadOnlyList<SignatureClaim> sphincsClaims,
        IReadOnlyList<byte[]>? leanpcsStatements = null, byte[]? daCommitment = null)
    {
        byte[] xmssRecords = ClaimRecords(xmssClaims);
        byte[] sphincsRecords = ClaimRecords(sphincsClaims);
        byte[] statementRecords = StatementRecords(leanpcsStatements);
        byte[] commitment = DaCommitmentBytes(daCommitment);
        fixed (byte* proofPointer = proof)
        fixed (byte* xmssPointer = xmssRecords)
        fixed (byte* sphincsPointer = sphincsRecords)
        fixed (byte* statementPointer = statementRecords)
        fixed (byte* commitmentPointer = commitment)
        {
            int status = Native.AggregateFromBytes(
                proofPointer, (nuint)proof.Length,
                xmssPointer, (nuint)(xmssRecords.Length / Native.ClaimLength),
                sphincsPointer, (nuint)(sphincsRecords.Length / Native.ClaimLength),
                statementPointer, (nuint)(statementRecords.Length / LeanPq.LeanpcsStatementLength),
                commitmentPointer, (nuint)commitment.Length,
                out AggregateHandle handle);
            return new(Native.Created(status, handle));
        }
    }

    /// <summary>Returns the proof alone, without its claims or DA commitment.</summary>
    public byte[] ToBytes() => Native.Take(Native.AggregateToBytes(Handle, out Native.Buffer buffer), buffer);

    /// <summary>The proven leanXMSS claims, strictly sorted.</summary>
    public IReadOnlyList<SignatureClaim> GetXmssClaims() =>
        Claims(Native.Take(Native.AggregateXmssClaims(Handle, out Native.Buffer buffer), buffer));

    /// <summary>The proven leanSPHINCS claims, strictly sorted.</summary>
    public IReadOnlyList<SignatureClaim> GetSphincsClaims() =>
        Claims(Native.Take(Native.AggregateSphincsClaims(Handle, out Native.Buffer buffer), buffer));

    /// <summary>The proven leanPCS statements, 40 bytes each, strictly sorted by their bytes.</summary>
    public IReadOnlyList<byte[]> GetLeanpcsStatements()
    {
        byte[] records = Native.Take(Native.AggregateLeanpcsStatements(Handle, out Native.Buffer buffer), buffer);
        if (records.Length % LeanPq.LeanpcsStatementLength != 0)
        {
            throw new LeanPqException($"native statement data is not a multiple of {LeanPq.LeanpcsStatementLength} bytes");
        }
        return [.. records.Chunk(LeanPq.LeanpcsStatementLength)];
    }

    /// <summary>The proven 40-byte DA commitment, or null.</summary>
    public byte[]? GetDaCommitment()
    {
        byte[] commitment = Native.Take(Native.AggregateDaCommitment(Handle, out Native.Buffer buffer), buffer);
        if (commitment.Length == 0)
        {
            return null;
        }
        if (commitment.Length != LeanPq.DaCommitmentLength)
        {
            throw new LeanPqException($"native DA commitment is not {LeanPq.DaCommitmentLength} bytes");
        }
        return commitment;
    }

    /// <inheritdoc/>
    public void Dispose() => Handle.Dispose();

    /// <summary>Packs claims as the native side takes them: concatenated 80-byte <c>pk|msg</c> records.</summary>
    internal static byte[] ClaimRecords(IReadOnlyList<SignatureClaim> claims)
    {
        ArgumentNullException.ThrowIfNull(claims);
        byte[] records = new byte[checked(claims.Count * Native.ClaimLength)];
        for (int index = 0; index < claims.Count; index++)
        {
            SignatureClaim claim = claims[index] ?? throw new ArgumentNullException(nameof(claims), "a claim is null");
            claim.WriteRecord(records.AsSpan(index * Native.ClaimLength, Native.ClaimLength));
        }
        return records;
    }

    /// <summary>Packs statements as the native side takes them: concatenated 40-byte records.</summary>
    internal static byte[] StatementRecords(IReadOnlyList<byte[]>? statements)
    {
        byte[][] copy = statements is null ? [] : [.. statements];
        byte[] records = new byte[checked(copy.Length * LeanPq.LeanpcsStatementLength)];
        for (int index = 0; index < copy.Length; index++)
        {
            byte[] statement = copy[index] ?? throw new ArgumentNullException(nameof(statements), "a statement is null");
            Native.RequireLength(statement, LeanPq.LeanpcsStatementLength, nameof(statements));
            statement.CopyTo(records.AsSpan(index * LeanPq.LeanpcsStatementLength));
        }
        return records;
    }

    /// <summary>The DA commitment as the native side takes it: 40 bytes, or none for null.</summary>
    internal static byte[] DaCommitmentBytes(byte[]? daCommitment)
    {
        if (daCommitment is null)
        {
            return [];
        }
        Native.RequireLength(daCommitment, LeanPq.DaCommitmentLength, nameof(daCommitment));
        return [.. daCommitment];
    }

    private static SignatureClaim[] Claims(byte[] records)
    {
        if (records.Length % Native.ClaimLength != 0)
        {
            throw new LeanPqException($"native claim data is not a multiple of {Native.ClaimLength} bytes");
        }
        SignatureClaim[] claims = new SignatureClaim[records.Length / Native.ClaimLength];
        for (int index = 0; index < claims.Length; index++)
        {
            ReadOnlySpan<byte> record = records.AsSpan(index * Native.ClaimLength, Native.ClaimLength);
            claims[index] = new SignatureClaim(record[..LeanPq.PublicKeyLength], record[LeanPq.PublicKeyLength..]);
        }
        return claims;
    }
}
