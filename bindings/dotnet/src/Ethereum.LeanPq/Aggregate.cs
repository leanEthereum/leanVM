namespace Ethereum.PostQuantum;

/// <summary>
/// A verified proof that every listed public key signed its message, across leanXMSS and
/// leanSPHINCS, and of every listed leanPCS statement. Its encoding is the proof alone: send the claims and
/// statements alongside it, or let the receiver rebuild them, and check it with <see cref="FromBytes"/>.
/// </summary>
public sealed unsafe class Aggregate : IDisposable
{
    internal Aggregate(AggregateHandle handle) => Handle = handle;

    internal AggregateHandle Handle { get; }

    /// <summary>
    /// Verifies that <paramref name="proof"/>, from <see cref="ToBytes"/>, proves exactly the given
    /// claims and 40-byte leanPCS statements, in any order; a repeated claim or statement counts once.
    /// </summary>
    /// <exception cref="ArgumentException">A statement is not 40 bytes.</exception>
    /// <exception cref="LeanPqException">The bytes are not a proof of exactly these claims and statements.</exception>
    public static Aggregate FromBytes(
        ReadOnlySpan<byte> proof, IReadOnlyList<SignatureClaim> xmssClaims, IReadOnlyList<SignatureClaim> sphincsClaims,
        IReadOnlyList<byte[]>? leanpcsStatements = null)
    {
        byte[] xmssRecords = ClaimRecords(xmssClaims);
        byte[] sphincsRecords = ClaimRecords(sphincsClaims);
        byte[] statementRecords = StatementRecords(leanpcsStatements);
        fixed (byte* proofPointer = proof)
        fixed (byte* xmssPointer = xmssRecords)
        fixed (byte* sphincsPointer = sphincsRecords)
        fixed (byte* statementPointer = statementRecords)
        {
            int status = Native.AggregateFromBytes(
                proofPointer, (nuint)proof.Length,
                xmssPointer, (nuint)(xmssRecords.Length / Native.ClaimLength),
                sphincsPointer, (nuint)(sphincsRecords.Length / Native.ClaimLength),
                statementPointer, (nuint)(statementRecords.Length / LeanPq.LeanpcsStatementLength),
                out AggregateHandle handle);
            return new(Native.Created(status, handle));
        }
    }

    /// <summary>Returns the proof alone, without its claims.</summary>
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
    internal static byte[] StatementRecords(IReadOnlyList<byte[]>? statements) =>
        Records(statements, nameof(statements), "a statement is null");

    /// <summary>Packs claim hashes as the native side takes them: concatenated 40-byte records.</summary>
    internal static byte[] ClaimHashRecords(IReadOnlyList<byte[]>? hashes, string parameter) =>
        Records(hashes, parameter, "a claim hash is null");

    private static byte[] Records(IReadOnlyList<byte[]>? values, string parameter, string isNull)
    {
        byte[][] copy = values is null ? [] : [.. values];
        byte[] records = new byte[checked(copy.Length * LeanPq.LeanpcsStatementLength)];
        for (int index = 0; index < copy.Length; index++)
        {
            byte[] value = copy[index] ?? throw new ArgumentNullException(parameter, isNull);
            Native.RequireLength(value, LeanPq.LeanpcsStatementLength, parameter);
            value.CopyTo(records.AsSpan(index * LeanPq.LeanpcsStatementLength));
        }
        return records;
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
