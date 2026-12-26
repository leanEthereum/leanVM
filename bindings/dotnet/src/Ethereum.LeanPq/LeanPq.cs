using System.Buffers;
using System.Buffers.Binary;

namespace Ethereum.PostQuantum;

/// <summary>Verifies single signatures, VRF proofs and leanPCS openings, and aggregates signatures and openings.</summary>
public static unsafe class LeanPq
{
    /// <summary>The length of a public key, in bytes.</summary>
    public const int PublicKeyLength = 40;

    /// <summary>The length of a signed message, in bytes.</summary>
    public const int MessageLength = 40;

    /// <summary>The length of a secret key's seed, in bytes.</summary>
    public const int SeedLength = 32;

    /// <summary>The length of a leanXMSS signature, in bytes.</summary>
    public const int XmssSignatureLength = 2264;

    /// <summary>The length of a leanSPHINCS signature, in bytes.</summary>
    public const int SphincsSignatureLength = 6772;

    /// <summary>The length of a VRF root, in bytes.</summary>
    public const int VrfRootLength = 40;

    /// <summary>The length of a VRF proof, in bytes.</summary>
    public const int VrfProofLength = 1320;

    /// <summary>The fewest variables <c>n</c> of a leanPCS commitment, which binds <c>2^n</c> words.</summary>
    public const int PcsMinVariables = 16;

    /// <summary>The most variables <c>n</c> of a leanPCS commitment.</summary>
    public const int PcsMaxVariables = 32;

    /// <summary>The most claims in a leanPCS statement.</summary>
    public const int PcsMaxClaimsPerStatement = 16;

    /// <summary>The most raw leanPCS openings one aggregation takes, over all its statements.</summary>
    public const int PcsMaxRawOpenings = 16;

    /// <summary>The length of a leanPCS field element, in bytes.</summary>
    public const int PcsElementLength = 24;

    /// <summary>The length of a leanPCS commitment, in bytes.</summary>
    public const int PcsCommitmentLength = 64;

    /// <summary>The length of a leanPCS statement, in bytes.</summary>
    public const int PcsStatementLength = 40;

    /// <summary>The most children one aggregation takes. The size budget admits fewer.</summary>
    public const int MaxChildren = 32;

    /// <summary>
    /// Starts the prover with <paramref name="threads"/> threads (0: one per physical core), before the first
    /// aggregation.
    /// </summary>
    /// <exception cref="ArgumentOutOfRangeException"><paramref name="threads"/> is negative.</exception>
    /// <exception cref="LeanPqException">
    /// <paramref name="threads"/> exceeds the machine's parallelism, or the prover already runs with another count.
    /// </exception>
    public static void Setup(int threads)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(threads);
        Native.Check(Native.Setup((nuint)threads));
    }

    /// <summary>When <paramref name="on"/>, lower peak memory, slower proving. Off by default.</summary>
    public static void SetLowMemory(bool on) => Native.SetLowMemory(on ? 1 : 0);

    /// <summary>
    /// Prepares <paramref name="bytes"/> of memory so that the next aggregation runs faster. The memory stays until 12
    /// seconds after that aggregation ends. Call <see cref="Setup"/> first to choose the thread count. Does nothing on
    /// Windows.
    /// </summary>
    /// <exception cref="ArgumentOutOfRangeException"><paramref name="bytes"/> is negative.</exception>
    /// <exception cref="LeanPqException"><paramref name="bytes"/> is too large to reserve.</exception>
    public static void WarmMemory(long bytes)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(bytes);
        Native.Check(Native.WarmMemory((nuint)bytes));
    }

    /// <summary>Proofs and signatures are compatible only between builds with the same protocol version.</summary>
    public static uint ProtocolVersion => Native.ProtocolVersion();

    /// <summary>Returns whether the 2264-byte leanXMSS signature is valid for the public key and message.</summary>
    /// <exception cref="ArgumentException">The public key is not 40 bytes or the message is not 40 bytes.</exception>
    /// <remarks>The native verifier reads the three spans in place: keep them readable and unchanged, by every thread, until the call returns, or pass copies the call alone owns.</remarks>
    public static bool XmssVerify(ReadOnlySpan<byte> publicKey, ReadOnlySpan<byte> message, ReadOnlySpan<byte> signature)
    {
        Native.RequireLength(publicKey, PublicKeyLength, nameof(publicKey));
        Native.RequireLength(message, MessageLength, nameof(message));
        fixed (byte* publicKeyPointer = publicKey)
        fixed (byte* messagePointer = message)
        fixed (byte* signaturePointer = signature)
        {
            return Native.Verified(Native.XmssVerify(
                publicKeyPointer, (nuint)publicKey.Length,
                messagePointer, (nuint)message.Length,
                signaturePointer, (nuint)signature.Length));
        }
    }

    /// <summary>Returns whether the 6772-byte leanSPHINCS signature is valid for the public key and message.</summary>
    /// <exception cref="ArgumentException">The public key is not 40 bytes or the message is not 40 bytes.</exception>
    /// <remarks>The native verifier reads the three spans in place: keep them readable and unchanged, by every thread, until the call returns, or pass copies the call alone owns.</remarks>
    public static bool SphincsVerify(ReadOnlySpan<byte> publicKey, ReadOnlySpan<byte> message, ReadOnlySpan<byte> signature)
    {
        Native.RequireLength(publicKey, PublicKeyLength, nameof(publicKey));
        Native.RequireLength(message, MessageLength, nameof(message));
        fixed (byte* publicKeyPointer = publicKey)
        fixed (byte* messagePointer = message)
        fixed (byte* signaturePointer = signature)
        {
            return Native.Verified(Native.SphincsVerify(
                publicKeyPointer, (nuint)publicKey.Length,
                messagePointer, (nuint)message.Length,
                signaturePointer, (nuint)signature.Length));
        }
    }

    /// <summary>
    /// Returns whether a 1320-byte VRF proof opens the slot under a 40-byte root.
    /// </summary>
    /// <exception cref="ArgumentException">The root is not 40 bytes.</exception>
    public static bool VrfVerify(ReadOnlySpan<byte> root, ulong slot, ReadOnlySpan<byte> proof)
    {
        Native.RequireLength(root, VrfRootLength, nameof(root));
        fixed (byte* rootPointer = root)
        fixed (byte* proofPointer = proof)
        {
            return Native.Verified(Native.VrfVerify(rootPointer, (nuint)root.Length, slot, proofPointer, (nuint)proof.Length));
        }
    }

    /// <summary>
    /// Commits to <c>2^n</c> words, <c>16 &lt;= n &lt;= 30</c>: a span holds fewer than <c>2^31</c>. Bit <c>i</c> of a
    /// word is its coefficient of <c>x^i</c>.
    /// </summary>
    /// <exception cref="LeanPqException">
    /// The number of words is not <c>2^16</c> to <c>2^30</c>, or the prover cannot run, as in a forked process.
    /// </exception>
    /// <remarks>
    /// It runs on the prover's threads, one prover call at a time, as an aggregation does: call <see cref="Setup"/> first
    /// to choose the thread count. The words are read in place: keep them readable and unchanged, by every thread, until
    /// the call returns, or pass a copy the call alone owns.
    /// </remarks>
    public static PcsCommitted PcsCommit(ReadOnlySpan<ulong> words)
    {
        fixed (ulong* data = words)
        {
            return new(Native.Created(Native.PcsCommit(data, (nuint)words.Length, out PcsCommittedHandle handle), handle));
        }
    }

    /// <summary>
    /// Returns whether the opening proves the leanPCS claim. It is also false for bytes that are not a claim, and if the
    /// verifying thread cannot start.
    /// </summary>
    /// <remarks>The native verifier reads the two spans in place: keep them readable and unchanged, by every thread, until the call returns, or pass copies the call alone owns.</remarks>
    public static bool PcsVerify(ReadOnlySpan<byte> claim, ReadOnlySpan<byte> opening)
    {
        fixed (byte* claimPointer = claim)
        fixed (byte* openingPointer = opening)
        {
            return Native.Verified(Native.PcsVerify(claimPointer, (nuint)claim.Length, openingPointer, (nuint)opening.Length));
        }
    }

    /// <summary>
    /// Returns the 40-byte statement of 1 to 16 leanPCS claims, in their order and with their repeats. It checks each
    /// claim's form, not its opening.
    /// </summary>
    /// <exception cref="LeanPqException">There are not 1 to 16 claims, or one is not a claim.</exception>
    public static byte[] PcsStatement(IReadOnlyList<byte[]> claims)
    {
        ArgumentNullException.ThrowIfNull(claims);
        ArrayBufferWriter<byte> packed = new();
        for (int index = 0; index < claims.Count; index++)
        {
            WritePrefixed(packed, claims[index] ?? throw new ArgumentNullException(nameof(claims), "a claim is null"));
        }
        fixed (byte* claimsPointer = packed.WrittenSpan)
        {
            int status = Native.PcsStatement(claimsPointer, (nuint)packed.WrittenCount, out Native.Buffer buffer);
            return Native.Take(status, buffer);
        }
    }

    /// <summary>
    /// Proves the union of the children's claims and statements, the raw signatures' claims and the statement of each
    /// list in <paramref name="pcsOpenings"/>. Raw signatures and openings are verified first; at most 32 children are accepted, within
    /// the size budget, and the input must not be empty.
    /// </summary>
    /// <param name="children">Aggregates to fold in; they stay owned by the caller.</param>
    /// <param name="xmss">leanXMSS signatures, each 2264 bytes.</param>
    /// <param name="sphincs">leanSPHINCS signatures, each 6772 bytes.</param>
    /// <param name="pcsOpenings">
    /// The raw leanPCS openings, one list per statement: 1 to 16 claims with their openings, at most 16 openings in all.
    /// The result proves the <see cref="PcsStatement"/> of each list's claims.
    /// </param>
    /// <exception cref="ArgumentException">A signature has the wrong length.</exception>
    /// <exception cref="LeanPqException">
    /// A signature or an opening does not verify, a claim is malformed, there are too many claims or openings, or proving
    /// failed.
    /// </exception>
    public static Aggregate Aggregate(
        IReadOnlyList<Aggregate> children, IReadOnlyList<SignedMessage> xmss, IReadOnlyList<SignedMessage> sphincs,
        IReadOnlyList<IReadOnlyList<(byte[] Claim, byte[] Opening)>>? pcsOpenings = null) =>
        Prove(children, xmss, sphincs, null, null, PcsRecords(pcsOpenings), []);

    /// <summary>
    /// Like <c>Aggregate</c>,
    /// but the result proves exactly the given claims and 40-byte leanPCS statements, in any order, a repeat counting
    /// once; each must be one the inputs cover.
    /// </summary>
    /// <exception cref="ArgumentException">A signature or a statement has the wrong length.</exception>
    /// <exception cref="LeanPqException">
    /// A signature or an opening does not verify, a claim or a statement is not covered, or proving failed.
    /// </exception>
    public static Aggregate AggregateOnly(
        IReadOnlyList<Aggregate> children, IReadOnlyList<SignedMessage> xmss, IReadOnlyList<SignedMessage> sphincs,
        IReadOnlyList<SignatureClaim> xmssClaims, IReadOnlyList<SignatureClaim> sphincsClaims,
        IReadOnlyList<IReadOnlyList<(byte[] Claim, byte[] Opening)>>? pcsOpenings = null,
        IReadOnlyList<byte[]>? pcsStatements = null) =>
        Prove(
            children, xmss, sphincs,
            Ethereum.PostQuantum.Aggregate.ClaimRecords(xmssClaims), Ethereum.PostQuantum.Aggregate.ClaimRecords(sphincsClaims),
            PcsRecords(pcsOpenings), Ethereum.PostQuantum.Aggregate.StatementRecords(pcsStatements));

    /// <summary><paramref name="xmssClaims"/> and <paramref name="sphincsClaims"/> are both null to prove every covered claim.</summary>
    private static Aggregate Prove(
        IReadOnlyList<Aggregate> children, IReadOnlyList<SignedMessage> xmss, IReadOnlyList<SignedMessage> sphincs,
        byte[]? xmssClaims, byte[]? sphincsClaims, byte[] pcsRecords, byte[] pcsStatements)
    {
        ArgumentNullException.ThrowIfNull(children);
        byte[] xmssRecords = SignedRecords(xmss, XmssSignatureLength, "leanXMSS");
        byte[] sphincsRecords = SignedRecords(sphincs, SphincsSignatureLength, "leanSPHINCS");
        // The native side rejects more than 32 children; checking first bounds the stackalloc.
        int childCount = children.Count;
        if (childCount > MaxChildren)
        {
            throw new LeanPqException($"an aggregate takes at most {MaxChildren} children, got {childCount}");
        }

        AggregateHandle[] handles = new AggregateHandle[childCount];
        Span<nint> pointers = stackalloc nint[handles.Length];
        int borrowed = 0;
        try
        {
            for (; borrowed < handles.Length; borrowed++)
            {
                AggregateHandle child = (children[borrowed] ?? throw new ArgumentNullException(nameof(children), "a child is null")).Handle;
                bool added = false;
                child.DangerousAddRef(ref added);
                handles[borrowed] = child;
                pointers[borrowed] = child.DangerousGetHandle();
            }

            // The counts come from the packed records, not from the lists, whose sizes may have changed.
            nuint xmssCount = (nuint)(xmssRecords.Length / (Native.ClaimLength + XmssSignatureLength));
            nuint sphincsCount = (nuint)(sphincsRecords.Length / (Native.ClaimLength + SphincsSignatureLength));
            fixed (nint* childPointers = pointers)
            fixed (byte* xmssPointer = xmssRecords)
            fixed (byte* sphincsPointer = sphincsRecords)
            fixed (byte* xmssClaimPointer = xmssClaims)
            fixed (byte* sphincsClaimPointer = sphincsClaims)
            fixed (byte* pcsPointer = pcsRecords)
            fixed (byte* pcsStatementPointer = pcsStatements)
            {
                AggregateHandle handle;
                int status = xmssClaims is null || sphincsClaims is null
                    ? Native.AggregateCreate(
                        childPointers, (nuint)handles.Length, xmssPointer, xmssCount, sphincsPointer, sphincsCount,
                        pcsPointer, (nuint)pcsRecords.Length, out handle)
                    : Native.AggregateCreateOnly(
                        childPointers, (nuint)handles.Length, xmssPointer, xmssCount, sphincsPointer, sphincsCount,
                        xmssClaimPointer, (nuint)(xmssClaims.Length / Native.ClaimLength),
                        sphincsClaimPointer, (nuint)(sphincsClaims.Length / Native.ClaimLength),
                        pcsPointer, (nuint)pcsRecords.Length,
                        pcsStatementPointer, (nuint)(pcsStatements.Length / PcsStatementLength),
                        out handle);
                return new(Native.Created(status, handle));
            }
        }
        finally
        {
            for (int index = borrowed - 1; index >= 0; index--)
            {
                handles[index].DangerousRelease();
            }
        }
    }

    /// <summary>
    /// Packs the raw openings as the native side takes them: each statement's number of claims, then each claim and opening after
    /// its length, every number 4 bytes little-endian.
    /// </summary>
    private static byte[] PcsRecords(IReadOnlyList<IReadOnlyList<(byte[] Claim, byte[] Opening)>>? statements)
    {
        ArrayBufferWriter<byte> packed = new();
        for (int index = 0; index < (statements?.Count ?? 0); index++)
        {
            IReadOnlyList<(byte[] Claim, byte[] Opening)> statement =
                statements![index] ?? throw new ArgumentNullException("pcsOpenings", "a statement is null");
            // The count written is the number of entries written, should the list's size change meanwhile.
            (byte[] Claim, byte[] Opening)[] openings = [.. statement];
            WriteLength(packed, openings.Length);
            foreach ((byte[] claim, byte[] opening) in openings)
            {
                WritePrefixed(packed, claim ?? throw new ArgumentNullException("pcsOpenings", "a claim is null"));
                WritePrefixed(packed, opening ?? throw new ArgumentNullException("pcsOpenings", "an opening is null"));
            }
        }
        return packed.WrittenSpan.ToArray();
    }

    private static void WriteLength(ArrayBufferWriter<byte> packed, int length)
    {
        BinaryPrimitives.WriteInt32LittleEndian(packed.GetSpan(sizeof(int)), length);
        packed.Advance(sizeof(int));
    }

    private static void WritePrefixed(ArrayBufferWriter<byte> packed, ReadOnlySpan<byte> bytes)
    {
        WriteLength(packed, bytes.Length);
        packed.Write(bytes);
    }

    private static byte[] SignedRecords(IReadOnlyList<SignedMessage> entries, int signatureLength, string scheme)
    {
        ArgumentNullException.ThrowIfNull(entries);
        int recordLength = Native.ClaimLength + signatureLength;
        byte[] records = new byte[checked(entries.Count * recordLength)];
        for (int index = 0; index < entries.Count; index++)
        {
            SignedMessage entry = entries[index] ?? throw new ArgumentNullException(nameof(entries), "a signed message is null");
            entry.WriteRecord(records.AsSpan(index * recordLength, recordLength), signatureLength, scheme);
        }
        return records;
    }
}
