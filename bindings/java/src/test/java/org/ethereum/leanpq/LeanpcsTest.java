package org.ethereum.leanpq;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.lang.foreign.Arena;
import java.lang.foreign.MemorySegment;
import java.lang.foreign.ValueLayout;
import java.nio.ByteBuffer;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
import java.util.Arrays;
import java.util.Collections;
import java.util.HexFormat;
import java.util.List;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.function.Executable;

class LeanpcsTest {
    private static final int VARIABLES = 16;
    private static final int LOG_INV_RATE = LeanPqTest.LOG_INV_RATE;

    private static final Vector VECTOR1 = new Vector(
        1,
        "ecdcd3480e10308e55fc236bb1ee062c154da7b7f67ec513844035b7c5c6be2e2d8222a36a22789b",
        "0019894023964876000d628cda7e47f100802d6ed580eaaa",
        252576,
        "0046edeff473815597d1a2d9d76fd7fc2a92856c11f27a92501bbf4287e1df73");
    private static final Vector VECTOR2 = new Vector(
        2,
        "74238ad694a475af5b9872d97779b565501bdf69e2c944518bd894e4a6600056eb276416714ce495",
        "02d532bf6ba0c98e015825711195464303a11f9f6b027d42",
        257424,
        "7acb38dec1e2b8a45fcf743c6922cf96a06bf6d19827f80be563fcac5ac474fe");

    private static final byte[] S12 = hex("dfaa7275922e5c1652ba7ec791b13e6a8491e09177a1189f4767c3b91e762df777e1d9477df048f0");
    private static final byte[] S21 = hex("0113167a288664e2031ddee260645ff5e02a926c592a7e5f04ebb47a1a0056eb0fb6ebd657e347b4");
    private static final byte[] S1 = hex("0a60b6c51e6d179fb09bc5cd74df9ef77c58c65cf12457ea925a98a03c1319766c55a49610facd3d");
    private static final byte[] S2 = hex("048fa3caaf0b097070e60fb339669ce850db70d2b16ee68395793770fc626e22abdcfa1167f71c45");
    private static final byte[] S11 = hex("02128962c53fcd755d0279186abd4addd9c7e3874abdaa2355aa8580a2bdd5a82e7d41f3461db520");

    private static final String MALFORMED =
        "malformed leanPCS claim: the bytes are not a version 1 claim on 2^16 to 2^32 words";

    private static LeanpcsOpenedClaim first;
    private static LeanpcsOpenedClaim second;

    private record Vector(int seed, String commitment, String value, int openingProofLength, String openingProofSha256) {}

    @BeforeAll
    static void commitAndOpen() {
        first = opened(VECTOR1);
        second = opened(VECTOR2);
    }

    @Test
    void matchesThePinnedVectors() throws NoSuchAlgorithmException {
        List<Vector> vectors = List.of(VECTOR1, VECTOR2);
        List<LeanpcsOpenedClaim> openingProofs = List.of(first, second);
        for (int index = 0; index < vectors.size(); index++) {
            Vector vector = vectors.get(index);
            LeanpcsOpenedClaim opened = openingProofs.get(index);
            byte[] claim = opened.claim();
            byte[] value = hex(vector.value());
            assertArrayEquals(claim(vector), claim);
            assertArrayEquals(value, Arrays.copyOfRange(claim, claim.length - LeanPq.LEANPCS_ELEMENT_LENGTH, claim.length));
            assertEquals(vector.openingProofLength(), opened.openingProof().length);
            assertArrayEquals(
                hex(vector.openingProofSha256()), MessageDigest.getInstance("SHA-256").digest(opened.openingProof()));
            assertTrue(LeanPq.leanpcsVerify(claim, opened.openingProof()));
        }
        byte[] c1 = first.claim();
        byte[] c2 = second.claim();
        assertArrayEquals(S12, LeanPq.leanpcsStatement(List.of(c1, c2)));
        assertArrayEquals(S21, LeanPq.leanpcsStatement(List.of(c2, c1)));
        assertArrayEquals(S1, LeanPq.leanpcsStatement(List.of(c1)));
        assertArrayEquals(S2, LeanPq.leanpcsStatement(List.of(c2)));
        assertArrayEquals(S11, LeanPq.leanpcsStatement(List.of(c1, c1)));
    }

    @Test
    void commitsToASegment() {
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment words = arena.allocateFrom(ValueLayout.JAVA_LONG, words(1));
            try (LeanpcsCommitted committed = LeanPq.leanpcsCommit(words)) {
                assertArrayEquals(hex(VECTOR1.commitment()), committed.commitment());
            }
            assertThrows(IllegalArgumentException.class, () -> LeanPq.leanpcsCommit(words.asSlice(0, 7)));
        }
    }

    @Test
    void rejectsAnotherNumberOfWords() {
        for (int count : new int[] {(1 << 16) - 1, 1 << 15, 3 << 15, 0}) {
            assertFails(
                "leanPCS commits to 2^n words with 16 <= n <= 32, got " + count + " words",
                () -> LeanPq.leanpcsCommit(new long[count]));
        }
    }

    @Test
    void opensOnceAndOnlyAtAPointOfItsSize() {
        byte[] point = point(1);
        LeanpcsCommitted committed = LeanPq.leanpcsCommit(words(1));
        try (committed) {
            for (int length : new int[] {383, 15 * LeanPq.LEANPCS_ELEMENT_LENGTH}) {
                assertFails("leanPCS point must be 384 bytes, got " + length, () -> committed.open(new byte[length]));
            }
            assertEquals(first, committed.open(point));
            assertFails("this leanPCS commitment is already opened", () -> committed.open(point));
            assertArrayEquals(hex(VECTOR1.commitment()), committed.commitment());
        }
        assertThrows(IllegalStateException.class, committed::commitment);
        assertThrows(IllegalStateException.class, () -> committed.open(point));
    }

    @Test
    void rejectsATamperedOrForeignOpeningProof() {
        assertFalse(LeanPq.leanpcsVerify(first.claim(), tampered(first.openingProof())));
        assertFalse(LeanPq.leanpcsVerify(first.claim(), second.openingProof()));
        assertFalse(LeanPq.leanpcsVerify(second.claim(), first.openingProof()));
        assertFalse(LeanPq.leanpcsVerify(first.claim(), new byte[0]));
    }

    @Test
    void rejectsAMalformedClaim() {
        byte[] claim = first.claim();
        byte[] version = claim.clone();
        version[0] = 2;
        byte[] variables = claim.clone();
        variables[1] = 15;
        for (byte[] malformed : List.of(Arrays.copyOf(claim, claim.length - 1), version, variables, new byte[0])) {
            assertFalse(LeanPq.leanpcsVerify(malformed, first.openingProof()));
            assertFails(MALFORMED, () -> LeanPq.leanpcsStatement(List.of(malformed)));
            assertFails(MALFORMED, () -> LeanPq.aggregate(
                List.of(), List.of(), List.of(), List.of(new LeanpcsOpenedClaim(malformed, first.openingProof())), null, LOG_INV_RATE));
        }
    }

    @Test
    void boundsTheClaimsOfAStatement() {
        byte[] claim = first.claim();
        assertFails(claimCount(0), () -> LeanPq.leanpcsStatement(List.of()));
        assertFails(
            claimCount(LeanPq.LEANPCS_MAX_CLAIMS_PER_STATEMENT + 1),
            () -> LeanPq.leanpcsStatement(Collections.nCopies(LeanPq.LEANPCS_MAX_CLAIMS_PER_STATEMENT + 1, claim)));
        assertEquals(LeanPq.LEANPCS_STATEMENT_LENGTH, LeanPq.leanpcsStatement(Collections.nCopies(LeanPq.LEANPCS_MAX_CLAIMS_PER_STATEMENT, claim)).length);
    }

    @Test
    void aggregatesOpeningProofsAloneAndWithSignatures() {
        byte[] message = new byte[40];
        Arrays.fill(message, (byte) 0x11);
        try (XmssSecretKey xmss = XmssSecretKey.fromSeedPruned(new byte[32], 4);
             Aggregate leaf = LeanPq.aggregate(List.of(), List.of(), List.of(), List.of(first, second), null, LOG_INV_RATE)) {
            assertStatements(List.of(S12), leaf.leanpcsStatements());
            assertEquals(List.of(), leaf.xmssClaims());
            assertEquals(List.of(), leaf.sphincsClaims());

            byte[] proof = leaf.toBytes();
            for (List<byte[]> statements : List.of(List.of(S12), List.of(S12, S12))) {
                try (Aggregate received = Aggregate.fromBytes(proof, List.of(), List.of(), statements, null)) {
                    assertStatements(List.of(S12), received.leanpcsStatements());
                }
            }
            for (List<byte[]> statements : List.of(List.<byte[]>of(), List.of(S21), List.of(S12, S1))) {
                assertDoesNotProve(() -> Aggregate.fromBytes(proof, List.of(), List.of(), statements, null));
            }
            assertDoesNotProve(() -> Aggregate.fromBytes(proof, List.of(), List.of()));
            assertThrows(IllegalArgumentException.class,
                () -> Aggregate.fromBytes(proof, List.of(), List.of(), List.of(new byte[39]), null));

            SignedMessage signed = new SignedMessage(xmss.publicKey(), message, xmss.sign(message, 0));
            SignatureClaim signatureClaim = new SignatureClaim(xmss.publicKey(), message);
            try (Aggregate mixed = LeanPq.aggregate(
                    List.of(leaf), List.of(signed), List.of(), List.of(first), null, LOG_INV_RATE)) {
                assertStatements(List.of(S1, S12), mixed.leanpcsStatements());
                assertEquals(List.of(signatureClaim), mixed.xmssClaims());
                Aggregate.fromBytes(mixed.toBytes(), List.of(signatureClaim), List.of(), List.of(S12, S1), null).close();

                try (Aggregate kept = LeanPq.aggregateOnly(
                        List.of(mixed), List.of(), List.of(), List.of(), List.of(), List.of(), List.of(S1, S1), null, null, LOG_INV_RATE)) {
                    assertStatements(List.of(S1), kept.leanpcsStatements());
                    assertEquals(List.of(), kept.xmssClaims());
                    Aggregate.fromBytes(kept.toBytes(), List.of(), List.of(), List.of(S1), null).close();
                }
            }
            LeanPqException uncovered = assertThrows(LeanPqException.class, () -> LeanPq.aggregateOnly(
                List.of(leaf), List.of(), List.of(), List.of(), List.of(), List.of(), List.of(S1), null, null, LOG_INV_RATE));
            assertTrue(uncovered.getMessage().contains("not covered by the inputs"), uncovered.getMessage());
        }
    }

    @Test
    void namesARawOpeningProofThatDoesNotVerify() {
        LeanpcsOpenedClaim bad = new LeanpcsOpenedClaim(first.claim(), tampered(first.openingProof()));
        assertFails("leanPCS opening proof 2 does not verify", () -> LeanPq.aggregate(
            List.of(), List.of(), List.of(), List.of(first, second, bad), null, LOG_INV_RATE));
    }

    @Test
    void refusesMoreOpeningProofsThanAStatementTakesBeforeProving() {
        int count = LeanPq.LEANPCS_MAX_CLAIMS_PER_STATEMENT + 1;
        assertFails(claimCount(count), () -> LeanPq.aggregate(
            List.of(), List.of(), List.of(), Collections.nCopies(count, first), null, LOG_INV_RATE));
    }

    /** Opens the commitment of the vector's words at its point, checking the commitment. */
    private static LeanpcsOpenedClaim opened(Vector vector) {
        try (LeanpcsCommitted committed = LeanPq.leanpcsCommit(words(vector.seed()))) {
            assertArrayEquals(hex(vector.commitment()), committed.commitment());
            return committed.open(point(vector.seed()));
        }
    }

    private static long[] words(int seed) {
        long[] words = new long[1 << VARIABLES];
        Arrays.setAll(words, index -> index + seed);
        return words;
    }

    /** Coordinate {@code j} is the element {@code (j + seed, 1, 2)}, its limbs written last first. */
    private static byte[] point(int seed) {
        ByteBuffer point = ByteBuffer.allocate(VARIABLES * LeanPq.LEANPCS_ELEMENT_LENGTH);
        for (int coordinate = 0; coordinate < VARIABLES; coordinate++) {
            point.putLong(2).putLong(1).putLong(coordinate + seed);
        }
        return point.array();
    }

    private static byte[] claim(Vector vector) {
        byte[] point = point(vector.seed());
        return ByteBuffer.allocate(2 + LeanPq.LEANPCS_COMMITMENT_LENGTH + point.length + LeanPq.LEANPCS_ELEMENT_LENGTH)
            .put((byte) 1)
            .put((byte) VARIABLES)
            .put(hex(vector.commitment()))
            .put(point)
            .put(hex(vector.value()))
            .array();
    }

    private static byte[] tampered(byte[] bytes) {
        byte[] tampered = bytes.clone();
        tampered[tampered.length - 1] ^= 1;
        return tampered;
    }

    private static byte[] hex(String digits) {
        return HexFormat.of().parseHex(digits);
    }

    private static void assertStatements(List<byte[]> expected, List<byte[]> actual) {
        HexFormat hex = HexFormat.of();
        assertEquals(expected.stream().map(hex::formatHex).toList(), actual.stream().map(hex::formatHex).toList());
    }

    private static String claimCount(int count) {
        return "a leanPCS statement takes 1 to " + LeanPq.LEANPCS_MAX_CLAIMS_PER_STATEMENT + " claims, got " + count;
    }

    private static void assertFails(String message, Executable call) {
        assertEquals(message, assertThrows(LeanPqException.class, call).getMessage());
    }

    private static void assertDoesNotProve(Executable call) {
        String message = assertThrows(LeanPqException.class, call).getMessage();
        assertTrue(message.contains("does not prove the given claims"), message);
    }
}
