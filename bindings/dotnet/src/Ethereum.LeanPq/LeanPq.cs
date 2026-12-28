using System.Buffers;
using System.Buffers.Binary;

namespace Ethereum.PostQuantum;

/// <summary>Verifies single signatures, VRF proofs and leanPCS opening proofs, and aggregates signatures and opening proofs.</summary>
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
    public const int LeanpcsMinVariables = 16;

    /// <summary>The most variables <c>n</c> of a leanPCS commitment.</summary>
    public const int LeanpcsMaxVariables = 32;

    /// <summary>The most claims in a leanPCS statement.</summary>
    public const int LeanpcsMaxClaimsPerStatement = 255;

    /// <summary>The most opening proofs one aggregation takes; a larger statement is a merge of two.</summary>
    public const int LeanpcsMaxRawClaims = 16;

    /// <summary>The length of a leanPCS field element, in bytes.</summary>
    public const int LeanpcsElementLength = 24;

    /// <summary>The length of a leanPCS commitment, in bytes.</summary>
    public const int LeanpcsCommitmentLength = 64;

    /// <summary>The length of a leanPCS statement, in bytes.</summary>
    public const int LeanpcsStatementLength = 40;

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
    /// Commits to <c>2^n</c> words, <c>16 &lt;= n &lt;= 30</c>: a span holds fewer than <c>2^31</c>.
    /// </summary>
    /// <exception cref="LeanPqException">
    /// The number of words is not <c>2^16</c> to <c>2^30</c>, or the prover cannot run, as in a forked process.
    /// </exception>
    /// <remarks>
    /// It runs on the prover's threads, one prover call at a time, as an aggregation does: call <see cref="Setup"/> first
    /// to choose the thread count. The words are read in place: keep them readable and unchanged, by every thread, until
    /// the call returns, or pass a copy the call alone owns.
    /// </remarks>
    public static LeanpcsCommitted LeanpcsCommit(ReadOnlySpan<ulong> words)
    {
        fixed (ulong* data = words)
        {
            return new(Native.Created(Native.LeanpcsCommit(data, (nuint)words.Length, out LeanpcsCommittedHandle handle), handle));
        }
    }

    /// <summary>
    /// Returns whether the opening proof proves the leanPCS claim. It is also false for bytes that are not a claim, and if the
    /// verifying thread cannot start.
    /// </summary>
    /// <remarks>The native verifier reads the two spans in place: keep them readable and unchanged, by every thread, until the call returns, or pass copies the call alone owns.</remarks>
    public static bool LeanpcsVerify(ReadOnlySpan<byte> claim, ReadOnlySpan<byte> openingProof)
    {
        fixed (byte* claimPointer = claim)
        fixed (byte* openingProofPointer = openingProof)
        {
            return Native.Verified(Native.LeanpcsVerify(claimPointer, (nuint)claim.Length, openingProofPointer, (nuint)openingProof.Length));
        }
    }

    /// <summary>
    /// Returns the 40-byte statement of 1 to 255 leanPCS claims, in their order and with their repeats. It checks each
    /// claim's form, not its opening proof.
    /// </summary>
    /// <exception cref="LeanPqException">There are not 1 to 255 claims, or one is not a claim.</exception>
    public static byte[] LeanpcsStatement(IReadOnlyList<byte[]> claims)
    {
        ArgumentNullException.ThrowIfNull(claims);
        ArrayBufferWriter<byte> packed = new();
        for (int index = 0; index < claims.Count; index++)
        {
            WritePrefixed(packed, claims[index] ?? throw new ArgumentNullException(nameof(claims), "a claim is null"));
        }
        fixed (byte* claimsPointer = packed.WrittenSpan)
        {
            int status = Native.LeanpcsStatement(claimsPointer, (nuint)packed.WrittenCount, out Native.Buffer buffer);
            return Native.Take(status, buffer);
        }
    }

    /// <summary>Returns a claim's 40-byte hash, what a statement hashes of it.</summary>
    /// <exception cref="LeanPqException">The bytes are not a claim.</exception>
    public static byte[] LeanpcsClaimHash(ReadOnlySpan<byte> claim)
    {
        fixed (byte* claimPointer = claim)
        {
            int status = Native.LeanpcsClaimHash(claimPointer, (nuint)claim.Length, out Native.Buffer buffer);
            return Native.Take(status, buffer);
        }
    }

    /// <summary>Returns the statement of the claims with these 40-byte hashes, 1 to 255 of them.</summary>
    /// <exception cref="ArgumentException">A hash is not 40 bytes.</exception>
    /// <exception cref="LeanPqException">There are not 1 to 255 hashes.</exception>
    public static byte[] LeanpcsStatementOfHashes(IReadOnlyList<byte[]> hashes)
    {
        ArgumentNullException.ThrowIfNull(hashes);
        byte[] records = Ethereum.PostQuantum.Aggregate.ClaimHashRecords(hashes, nameof(hashes));
        fixed (byte* recordsPointer = records)
        {
            int status = Native.LeanpcsStatementOfHashes(
                recordsPointer, (nuint)(records.Length / LeanpcsStatementLength), out Native.Buffer buffer);
            return Native.Take(status, buffer);
        }
    }

    /// <summary>
    /// Proves the union of the children's claims and statements, the raw signatures' claims and the statement of the
    /// claims in <paramref name="leanpcsOpeningProofs"/>. Raw signatures and opening proofs are verified first; at most
    /// 32 children are accepted, within the size budget, and the input must not be empty.
    /// </summary>
    /// <param name="children">Aggregates to fold in; they stay owned by the caller.</param>
    /// <param name="xmss">leanXMSS signatures, each 2264 bytes.</param>
    /// <param name="sphincs">leanSPHINCS signatures, each 6772 bytes.</param>
    /// <param name="leanpcsOpeningProofs">
    /// The claims of at most one leanPCS statement, in order, each with its opening proof. The result proves their
    /// <see cref="LeanpcsStatement"/>.
    /// </param>
    /// <param name="leanpcsMerge">
    /// Two statements the children prove, each by its claims' hashes (<see cref="LeanpcsClaimHash"/>), at most 255
    /// together. The result also proves <see cref="LeanpcsStatementOfHashes"/> of the first's then the second's.
    /// </param>
    /// <exception cref="ArgumentException">A signature has the wrong length.</exception>
    /// <exception cref="LeanPqException">
    /// A signature or an opening proof does not verify, a claim is malformed, there are more than 16 opening proofs, or
    /// proving failed.
    /// </exception>
    public static Aggregate Aggregate(
        IReadOnlyList<Aggregate> children, IReadOnlyList<SignedMessage> xmss, IReadOnlyList<SignedMessage> sphincs,
        IReadOnlyList<(byte[] Claim, byte[] OpeningProof)>? leanpcsOpeningProofs = null,
        (IReadOnlyList<byte[]> First, IReadOnlyList<byte[]> Second)? leanpcsMerge = null) =>
        Prove(children, xmss, sphincs, null, null, LeanpcsRecords(leanpcsOpeningProofs), leanpcsMerge, []);

    /// <summary>
    /// Like <c>Aggregate</c>,
    /// but the result proves exactly the given claims and 40-byte leanPCS statements, in any order, a repeat counting
    /// once; each must be one the inputs cover.
    /// </summary>
    /// <exception cref="ArgumentException">A signature or a statement has the wrong length.</exception>
    /// <exception cref="LeanPqException">
    /// A signature or an opening proof does not verify, a claim or a statement is not covered, or proving failed.
    /// </exception>
    public static Aggregate AggregateOnly(
        IReadOnlyList<Aggregate> children, IReadOnlyList<SignedMessage> xmss, IReadOnlyList<SignedMessage> sphincs,
        IReadOnlyList<SignatureClaim> xmssClaims, IReadOnlyList<SignatureClaim> sphincsClaims,
        IReadOnlyList<(byte[] Claim, byte[] OpeningProof)>? leanpcsOpeningProofs = null,
        IReadOnlyList<byte[]>? leanpcsStatements = null,
        (IReadOnlyList<byte[]> First, IReadOnlyList<byte[]> Second)? leanpcsMerge = null) =>
        Prove(
            children, xmss, sphincs,
            Ethereum.PostQuantum.Aggregate.ClaimRecords(xmssClaims), Ethereum.PostQuantum.Aggregate.ClaimRecords(sphincsClaims),
            LeanpcsRecords(leanpcsOpeningProofs), leanpcsMerge,
            Ethereum.PostQuantum.Aggregate.StatementRecords(leanpcsStatements));

    /// <summary><paramref name="xmssClaims"/> and <paramref name="sphincsClaims"/> are both null to prove every covered claim.</summary>
    private static Aggregate Prove(
        IReadOnlyList<Aggregate> children, IReadOnlyList<SignedMessage> xmss, IReadOnlyList<SignedMessage> sphincs,
        byte[]? xmssClaims, byte[]? sphincsClaims, byte[] leanpcsRecords,
        (IReadOnlyList<byte[]> First, IReadOnlyList<byte[]> Second)? leanpcsMerge, byte[] leanpcsStatements)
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

        byte[] mergeFirst = Ethereum.PostQuantum.Aggregate.ClaimHashRecords(leanpcsMerge?.First, nameof(leanpcsMerge));
        byte[] mergeSecond = Ethereum.PostQuantum.Aggregate.ClaimHashRecords(leanpcsMerge?.Second, nameof(leanpcsMerge));
        nuint mergeFirstCount = (nuint)(mergeFirst.Length / LeanpcsStatementLength);
        nuint mergeSecondCount = (nuint)(mergeSecond.Length / LeanpcsStatementLength);
        // A null first list is no merge to the native call: a merge passes a pointer even when it is empty.
        if (leanpcsMerge is not null && mergeFirst.Length == 0)
        {
            mergeFirst = new byte[1];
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
            fixed (byte* leanpcsPointer = leanpcsRecords)
            fixed (byte* leanpcsStatementPointer = leanpcsStatements)
            fixed (byte* mergeFirstPointer = mergeFirst)
            fixed (byte* mergeSecondPointer = mergeSecond)
            {
                AggregateHandle handle;
                int status = xmssClaims is null || sphincsClaims is null
                    ? Native.AggregateCreate(
                        childPointers, (nuint)handles.Length, xmssPointer, xmssCount, sphincsPointer, sphincsCount,
                        leanpcsPointer, (nuint)leanpcsRecords.Length,
                        mergeFirstPointer, mergeFirstCount, mergeSecondPointer, mergeSecondCount, out handle)
                    : Native.AggregateCreateOnly(
                        childPointers, (nuint)handles.Length, xmssPointer, xmssCount, sphincsPointer, sphincsCount,
                        xmssClaimPointer, (nuint)(xmssClaims.Length / Native.ClaimLength),
                        sphincsClaimPointer, (nuint)(sphincsClaims.Length / Native.ClaimLength),
                        leanpcsPointer, (nuint)leanpcsRecords.Length,
                        mergeFirstPointer, mergeFirstCount, mergeSecondPointer, mergeSecondCount,
                        leanpcsStatementPointer, (nuint)(leanpcsStatements.Length / LeanpcsStatementLength),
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
    /// Packs the raw opening proofs as the native side takes them: each claim and its opening proof, each after its length.
    /// </summary>
    private static byte[] LeanpcsRecords(IReadOnlyList<(byte[] Claim, byte[] OpeningProof)>? openingProofs)
    {
        ArrayBufferWriter<byte> packed = new();
        for (int index = 0; index < (openingProofs?.Count ?? 0); index++)
        {
            (byte[] claim, byte[] openingProof) = openingProofs![index];
            WritePrefixed(packed, claim ?? throw new ArgumentNullException("leanpcsOpeningProofs", "a claim is null"));
            WritePrefixed(packed, openingProof ?? throw new ArgumentNullException("leanpcsOpeningProofs", "an opening proof is null"));
        }
        return packed.WrittenSpan.ToArray();
    }

    /// <summary>Writes the length of <paramref name="bytes"/> as 4 bytes, little-endian, then <paramref name="bytes"/>.</summary>
    private static void WritePrefixed(ArrayBufferWriter<byte> packed, ReadOnlySpan<byte> bytes)
    {
        BinaryPrimitives.WriteInt32LittleEndian(packed.GetSpan(sizeof(int)), bytes.Length);
        packed.Advance(sizeof(int));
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
