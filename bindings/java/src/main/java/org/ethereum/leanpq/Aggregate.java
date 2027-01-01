package org.ethereum.leanpq;

import java.lang.foreign.MemorySegment;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Objects;

/**
 * A verified proof that every listed public key signed its message, across leanXMSS and
 * leanSPHINCS, and that the opening proofs of every listed leanPCS statement's claims verified.
 * It may also prove blobs encoded, and then carries their DA commitment. Its encoding is the proof
 * alone: send the claims, statements and DA commitment alongside it, or let the receiver rebuild them,
 * and check it with {@link #fromBytes(byte[], List, List, List, byte[])}.
 */
public final class Aggregate implements AutoCloseable {
    private final NativeHandle handle;

    Aggregate(MemorySegment pointer) {
        handle = new NativeHandle(pointer, Native::destroyAggregate);
    }

    /**
     * {@link #fromBytes(byte[], List, List, List, byte[])} with no leanPCS statement or DA commitment.
     */
    public static Aggregate fromBytes(byte[] bytes, List<SignatureClaim> xmssClaims, List<SignatureClaim> sphincsClaims) {
        return fromBytes(bytes, xmssClaims, sphincsClaims, List.of(), null);
    }

    /**
     * Verifies that {@code bytes}, from {@link #toBytes()}, prove exactly the given claims and
     * 40-byte leanPCS statements, in any order, a repeat counting once, and the 40-byte DA
     * commitment {@code daCommitment}, null for none. Throws {@link LeanPqException} if the bytes are
     * not a proof of exactly these.
     */
    public static Aggregate fromBytes(
            byte[] bytes, List<SignatureClaim> xmssClaims, List<SignatureClaim> sphincsClaims, List<byte[]> leanpcsStatements,
            byte[] daCommitment) {
        Objects.requireNonNull(bytes, "bytes");
        byte[] xmssRecords = claimRecords(Objects.requireNonNull(xmssClaims, "xmssClaims"));
        byte[] sphincsRecords = claimRecords(Objects.requireNonNull(sphincsClaims, "sphincsClaims"));
        byte[] statements = statementRecords(Objects.requireNonNull(leanpcsStatements, "leanpcsStatements"));
        if (daCommitment != null) {
            Native.requireLength(daCommitment, Native.DA_COMMITMENT_LENGTH, "daCommitment");
        }
        return new Aggregate(Native.aggregateFromBytes(
            bytes, xmssRecords, xmssRecords.length / Native.CLAIM_LENGTH,
            sphincsRecords, sphincsRecords.length / Native.CLAIM_LENGTH, statements, daCommitment));
    }

    /** Returns the proof alone, without its claims or DA commitment. */
    public byte[] toBytes() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.aggregateToBytes(borrowed.pointer());
        }
    }

    /** The proven leanXMSS claims, strictly sorted. */
    public List<SignatureClaim> xmssClaims() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return claims(Native.xmssClaims(borrowed.pointer()));
        }
    }

    /** The proven leanSPHINCS claims, strictly sorted. */
    public List<SignatureClaim> sphincsClaims() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return claims(Native.sphincsClaims(borrowed.pointer()));
        }
    }

    /** The proven 40-byte leanPCS statements, strictly sorted by their bytes. */
    public List<byte[]> leanpcsStatements() {
        byte[] records;
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            records = Native.leanpcsStatements(borrowed.pointer());
        }
        if (records.length % Native.LEANPCS_STATEMENT_LENGTH != 0) {
            throw new LeanPqException("native statement data is not a multiple of " + Native.LEANPCS_STATEMENT_LENGTH + " bytes");
        }
        List<byte[]> statements = new ArrayList<>(records.length / Native.LEANPCS_STATEMENT_LENGTH);
        for (int offset = 0; offset < records.length; offset += Native.LEANPCS_STATEMENT_LENGTH) {
            statements.add(Arrays.copyOfRange(records, offset, offset + Native.LEANPCS_STATEMENT_LENGTH));
        }
        return List.copyOf(statements);
    }

    /** The proven 40-byte DA commitment, or null for none. */
    public byte[] daCommitment() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            byte[] commitment = Native.aggregateDaCommitment(borrowed.pointer());
            return commitment.length == 0 ? null : commitment;
        }
    }

    NativeHandle.Borrow borrow() {
        return handle.borrow();
    }

    @Override
    public void close() {
        handle.close();
    }

    static byte[] claimRecords(List<SignatureClaim> claims) {
        int count = claims.size();
        byte[] records = new byte[Math.multiplyExact(count, Native.CLAIM_LENGTH)];
        for (int index = 0; index < count; index++) {
            Objects.requireNonNull(claims.get(index), "claim").writeRecord(records, index * Native.CLAIM_LENGTH);
        }
        return records;
    }

    static byte[] statementRecords(List<byte[]> statements) {
        List<byte[]> copy = List.copyOf(statements);
        byte[] records = new byte[Math.multiplyExact(copy.size(), Native.LEANPCS_STATEMENT_LENGTH)];
        for (int index = 0; index < copy.size(); index++) {
            byte[] statement = Native.requireLength(copy.get(index), Native.LEANPCS_STATEMENT_LENGTH, "statement");
            System.arraycopy(statement, 0, records, index * Native.LEANPCS_STATEMENT_LENGTH, statement.length);
        }
        return records;
    }

    private static List<SignatureClaim> claims(byte[] records) {
        if (records.length % Native.CLAIM_LENGTH != 0) {
            throw new LeanPqException("native claim data is not a multiple of " + Native.CLAIM_LENGTH + " bytes");
        }
        List<SignatureClaim> claims = new ArrayList<>(records.length / Native.CLAIM_LENGTH);
        for (int offset = 0; offset < records.length; offset += Native.CLAIM_LENGTH) {
            claims.add(new SignatureClaim(
                Arrays.copyOfRange(records, offset, offset + Native.PUBLIC_KEY_LENGTH),
                Arrays.copyOfRange(records, offset + Native.PUBLIC_KEY_LENGTH, offset + Native.CLAIM_LENGTH)));
        }
        return List.copyOf(claims);
    }
}
