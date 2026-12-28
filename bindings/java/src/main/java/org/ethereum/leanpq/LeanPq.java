package org.ethereum.leanpq;

import java.io.ByteArrayOutputStream;
import java.lang.foreign.MemorySegment;
import java.util.ArrayList;
import java.util.List;
import java.util.Objects;

/** Verifies single signatures, VRF proofs and leanPCS opening proofs, and aggregates signatures and opening proofs. */
public final class LeanPq {
    /** A leanPCS commitment is to at least {@code 2^16} words. */
    public static final int LEANPCS_MIN_VARIABLES = 16;
    /** A leanPCS commitment is to at most {@code 2^32} words. */
    public static final int LEANPCS_MAX_VARIABLES = 32;
    /** The most claims of one leanPCS statement. */
    public static final int LEANPCS_MAX_CLAIMS_PER_STATEMENT = 255;
    /** The most opening proofs one aggregation takes; a larger statement is a {@link LeanpcsMerge} of two. */
    public static final int LEANPCS_MAX_RAW_CLAIMS = 16;
    /** The length of an element: a point of a polynomial of {@code 2^n} words is {@code n} of them. */
    public static final int LEANPCS_ELEMENT_LENGTH = 24;
    public static final int LEANPCS_COMMITMENT_LENGTH = 64;
    public static final int LEANPCS_STATEMENT_LENGTH = Native.LEANPCS_STATEMENT_LENGTH;

    private LeanPq() {}

    /**
     * Starts the prover with {@code threads} threads (0: one per physical core). Throws
     * {@link LeanPqException} if it already runs with another count.
     */
    public static void setup(int threads) {
        if (threads < 0) {
            throw new IllegalArgumentException("threads must not be negative");
        }
        Native.setup(threads);
    }

    /** When {@code on}, lower peak memory, slower proving. Off by default. */
    public static void setLowMemory(boolean on) {
        Native.setLowMemory(on);
    }

    /**
     * Prepares {@code bytes} of memory so that the next aggregation runs faster. The memory stays
     * until 12 seconds after that aggregation ends. Call {@link #setup} first to choose the thread
     * count. Does nothing on Windows.
     */
    public static void warmMemory(long bytes) {
        if (bytes < 0) {
            throw new IllegalArgumentException("bytes must not be negative");
        }
        Native.warmMemory(bytes);
    }

    /** Proofs and signatures are compatible only between builds with the same protocol version. */
    public static int protocolVersion() {
        return Native.protocolVersion();
    }

    /** Returns whether the 2264-byte leanXMSS signature is valid for the public key and message. */
    public static boolean xmssVerify(byte[] publicKey, byte[] message, byte[] signature) {
        return Native.xmssVerify(
            Native.requireLength(publicKey, Native.PUBLIC_KEY_LENGTH, "publicKey"),
            Native.requireLength(message, Native.MESSAGE_LENGTH, "message"),
            Objects.requireNonNull(signature, "signature"));
    }

    /** Returns whether the 6772-byte leanSPHINCS signature is valid for the public key and message. */
    public static boolean sphincsVerify(byte[] publicKey, byte[] message, byte[] signature) {
        return Native.sphincsVerify(
            Native.requireLength(publicKey, Native.PUBLIC_KEY_LENGTH, "publicKey"),
            Native.requireLength(message, Native.MESSAGE_LENGTH, "message"),
            Objects.requireNonNull(signature, "signature"));
    }

    /**
     * Returns whether a 1320-byte VRF proof opens the slot under a 40-byte root.
     */
    public static boolean vrfVerify(byte[] root, long slot, byte[] proof) {
        return Native.vrfVerify(
            Native.requireLength(root, Native.VRF_ROOT_LENGTH, "root"),
            slot,
            Objects.requireNonNull(proof, "proof"));
    }

    /**
     * Commits to {@code 2^n} words, {@code 16 <= n <= 32}, read as unsigned 64-bit integers. Throws
     * {@link LeanPqException} for another count. A {@code long[]} holds fewer than {@code 2^31}
     * words: pass {@code 2^31} or {@code 2^32} of them as a {@link MemorySegment}. Runs on the
     * prover, as an aggregation does.
     */
    public static LeanpcsCommitted leanpcsCommit(long[] words) {
        return leanpcsCommit(MemorySegment.ofArray(Objects.requireNonNull(words, "words")));
    }

    /**
     * {@link #leanpcsCommit(long[])} of the words of a segment, 8 bytes each in native byte order.
     * Throws {@link IllegalArgumentException} if its size is not a multiple of 8.
     */
    public static LeanpcsCommitted leanpcsCommit(MemorySegment words) {
        return new LeanpcsCommitted(Native.leanpcsCommit(Objects.requireNonNull(words, "words")));
    }

    /**
     * Returns whether the opening proof proves the leanPCS claim. It is also false for bytes that are not a
     * claim, and if the verifying thread cannot start.
     */
    public static boolean leanpcsVerify(byte[] claim, byte[] openingProof) {
        return Native.leanpcsVerify(Objects.requireNonNull(claim, "claim"), Objects.requireNonNull(openingProof, "openingProof"));
    }

    /**
     * Returns the 40-byte statement of an ordered list of 1 to 255 leanPCS claims, which may repeat,
     * without checking any opening proof. Throws {@link LeanPqException} for another number of claims or
     * bytes that are not a claim.
     */
    public static byte[] leanpcsStatement(List<byte[]> claims) {
        ByteArrayOutputStream packed = new ByteArrayOutputStream();
        for (byte[] claim : Objects.requireNonNull(claims, "claims")) {
            writePrefixed(packed, Objects.requireNonNull(claim, "claim"));
        }
        return Native.leanpcsStatement(packed.toByteArray());
    }

    /**
     * Returns a claim's 40-byte hash, what a statement hashes of it. Throws {@link LeanPqException} for bytes
     * that are not a claim.
     */
    public static byte[] leanpcsClaimHash(byte[] claim) {
        return Native.leanpcsClaimHash(Objects.requireNonNull(claim, "claim"));
    }

    /**
     * Returns the statement of the claims with these 40-byte hashes, 1 to 255 of them. Throws
     * {@link LeanPqException} for another number.
     */
    public static byte[] leanpcsStatementOfHashes(List<byte[]> hashes) {
        return Native.leanpcsStatementOfHashes(Aggregate.records(Objects.requireNonNull(hashes, "hashes"), "claim hash"));
    }

    /** {@link #aggregate(List, List, List, List)} with no leanPCS opening proof. */
    public static Aggregate aggregate(List<Aggregate> children, List<SignedMessage> xmss, List<SignedMessage> sphincs) {
        return aggregate(children, xmss, sphincs, List.of());
    }

    /**
     * Proves the union of the children's claims and statements, the raw signatures' claims and the
     * statement ({@link #leanpcsStatement}) of the claims in {@code leanpcsOpeningProofs}, which are
     * those of at most one statement, in order, at most {@link #LEANPCS_MAX_RAW_CLAIMS}. Raw signatures
     * and opening proofs are verified first; at most 32 children are accepted, within the size budget,
     * and the input must not be empty.
     */
    public static Aggregate aggregate(
            List<Aggregate> children, List<SignedMessage> xmss, List<SignedMessage> sphincs,
            List<LeanpcsOpenedClaim> leanpcsOpeningProofs) {
        return aggregate(children, xmss, sphincs, leanpcsOpeningProofs, null);
    }

    /**
     * {@link #aggregate(List, List, List, List)}, which also proves the merged statement of
     * {@code leanpcsMerge}, unless null: two statements of the children.
     */
    public static Aggregate aggregate(
            List<Aggregate> children, List<SignedMessage> xmss, List<SignedMessage> sphincs,
            List<LeanpcsOpenedClaim> leanpcsOpeningProofs, LeanpcsMerge leanpcsMerge) {
        return prove(children, xmss, sphincs, leanpcsOpeningProofs, leanpcsMerge, null, null, null);
    }

    /** {@link #aggregateOnly(List, List, List, List, List, List, List)} with no leanPCS opening proof or statement. */
    public static Aggregate aggregateOnly(
            List<Aggregate> children, List<SignedMessage> xmss, List<SignedMessage> sphincs,
            List<SignatureClaim> xmssClaims, List<SignatureClaim> sphincsClaims) {
        return aggregateOnly(children, xmss, sphincs, xmssClaims, sphincsClaims, List.of(), List.of());
    }

    /**
     * {@link #aggregate(List, List, List, List)}, but the result proves exactly the given claims and
     * 40-byte leanPCS statements, in any order, a repeat counting once; each must be one the inputs
     * cover.
     */
    public static Aggregate aggregateOnly(
            List<Aggregate> children, List<SignedMessage> xmss, List<SignedMessage> sphincs,
            List<SignatureClaim> xmssClaims, List<SignatureClaim> sphincsClaims,
            List<LeanpcsOpenedClaim> leanpcsOpeningProofs, List<byte[]> leanpcsStatements) {
        return aggregateOnly(
            children, xmss, sphincs, xmssClaims, sphincsClaims, leanpcsOpeningProofs, null, leanpcsStatements);
    }

    /**
     * {@link #aggregateOnly(List, List, List, List, List, List, List)} with the merge of
     * {@link #aggregate(List, List, List, List, LeanpcsMerge)}, or null for none.
     */
    public static Aggregate aggregateOnly(
            List<Aggregate> children, List<SignedMessage> xmss, List<SignedMessage> sphincs,
            List<SignatureClaim> xmssClaims, List<SignatureClaim> sphincsClaims,
            List<LeanpcsOpenedClaim> leanpcsOpeningProofs, LeanpcsMerge leanpcsMerge, List<byte[]> leanpcsStatements) {
        return prove(
            children, xmss, sphincs, leanpcsOpeningProofs, leanpcsMerge,
            Aggregate.claimRecords(Objects.requireNonNull(xmssClaims, "xmssClaims")),
            Aggregate.claimRecords(Objects.requireNonNull(sphincsClaims, "sphincsClaims")),
            Aggregate.statementRecords(Objects.requireNonNull(leanpcsStatements, "leanpcsStatements")));
    }

    /**
     * {@code xmssClaims}, {@code sphincsClaims} and {@code leanpcsStatements} are all null to prove every
     * covered claim and statement.
     */
    private static Aggregate prove(
            List<Aggregate> children, List<SignedMessage> xmss, List<SignedMessage> sphincs,
            List<LeanpcsOpenedClaim> leanpcsOpeningProofs, LeanpcsMerge leanpcsMerge,
            byte[] xmssClaims, byte[] sphincsClaims, byte[] leanpcsStatements) {
        Objects.requireNonNull(children, "children");
        byte[] xmssRecords = records(Objects.requireNonNull(xmss, "xmss"), Native.XMSS_SIGNATURE_LENGTH, "leanXMSS");
        byte[] sphincsRecords = records(Objects.requireNonNull(sphincs, "sphincs"), Native.SPHINCS_SIGNATURE_LENGTH, "leanSPHINCS");
        byte[] leanpcsRecords = openingProofRecords(Objects.requireNonNull(leanpcsOpeningProofs, "leanpcsOpeningProofs"));
        // Null for no merge.
        byte[] mergeFirst = leanpcsMerge == null ? null : Aggregate.records(leanpcsMerge.first(), "claim hash");
        byte[] mergeSecond = leanpcsMerge == null ? null : Aggregate.records(leanpcsMerge.second(), "claim hash");
        List<NativeHandle.Borrow> borrowed = new ArrayList<>(children.size());
        try {
            for (Aggregate child : children) {
                borrowed.add(Objects.requireNonNull(child, "child").borrow());
            }
            List<MemorySegment> pointers = borrowed.stream().map(NativeHandle.Borrow::pointer).toList();
            // The counts come from the packed records, not from the lists, whose sizes may have changed.
            long xmssCount = xmssRecords.length / (Native.CLAIM_LENGTH + Native.XMSS_SIGNATURE_LENGTH);
            long sphincsCount = sphincsRecords.length / (Native.CLAIM_LENGTH + Native.SPHINCS_SIGNATURE_LENGTH);
            if (xmssClaims == null) {
                return new Aggregate(Native.aggregate(pointers, xmssRecords, xmssCount, sphincsRecords, sphincsCount, leanpcsRecords, mergeFirst, mergeSecond));
            }
            return new Aggregate(Native.aggregateOnly(
                pointers, xmssRecords, xmssCount, sphincsRecords, sphincsCount,
                xmssClaims, xmssClaims.length / Native.CLAIM_LENGTH,
                sphincsClaims, sphincsClaims.length / Native.CLAIM_LENGTH,
                leanpcsRecords, mergeFirst, mergeSecond, leanpcsStatements));
        } finally {
            for (int index = borrowed.size() - 1; index >= 0; index--) {
                borrowed.get(index).close();
            }
        }
    }

    /** Each claim and its opening proof, each after its length. */
    private static byte[] openingProofRecords(List<LeanpcsOpenedClaim> openingProofs) {
        ByteArrayOutputStream records = new ByteArrayOutputStream();
        for (LeanpcsOpenedClaim openingProof : openingProofs) {
            writePrefixed(records, openingProof.claim());
            writePrefixed(records, openingProof.openingProof());
        }
        return records.toByteArray();
    }

    /** Writes the length of {@code bytes} as 4 bytes, little-endian, then {@code bytes}. */
    private static void writePrefixed(ByteArrayOutputStream out, byte[] bytes) {
        for (int shift = 0; shift < Integer.SIZE; shift += Byte.SIZE) {
            out.write(bytes.length >>> shift);
        }
        out.writeBytes(bytes);
    }

    private static byte[] records(List<SignedMessage> entries, int signatureLength, String scheme) {
        int recordLength = Native.CLAIM_LENGTH + signatureLength;
        int count = entries.size();
        byte[] records = new byte[Math.multiplyExact(count, recordLength)];
        for (int index = 0; index < count; index++) {
            Objects.requireNonNull(entries.get(index), "signed message")
                .writeRecord(records, index * recordLength, signatureLength, scheme);
        }
        return records;
    }
}
