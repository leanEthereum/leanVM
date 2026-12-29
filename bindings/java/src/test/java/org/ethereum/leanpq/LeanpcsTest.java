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

    private static final Vector VECTOR1 = new Vector(
        1,
        "8ef755bb2e6a02a3dc65013b7588359d188752d2a3544619ebf65a0e3b8a3134f2b4bfa4b44751d4",
        "0019894023964876000d628cda7e47f100802d6ed580eaaa",
        258008,
        "67b8093c5e2538957421876beae80798eaf2c43aba1bb9556b4d733f197122d2");
    private static final Vector VECTOR2 = new Vector(
        2,
        "a7aa20bb59d24b4c116f2cb42c6233d2bf91ac0ce49932b8a7f929c15ab424ac974465764aa57116",
        "02d532bf6ba0c98e015825711195464303a11f9f6b027d42",
        261656,
        "d5ebaf403641b23e4605ebfcf6a404dd43dcdef1de8de33f6a295f23cba48466");

    private static final byte[] S12 = hex("056fcd4fc44ce0233a5e9a27b842f07e651a8db13ae6ed79af52acc58fc83e9fb9a74abf071f1847");
    private static final byte[] S21 = hex("efec83ddfc651cd0475f473edcbd5c2bd400a15e85fdb6ae0b36b6da4afd4c8364916c9ac6a65885");
    private static final byte[] S1 = hex("51478302ad654ef225cb10be344f1f0d46497ab69afa8f3eade69013dec65fed512dc80f616253e3");
    private static final byte[] S2 = hex("4ccc4ccf860cdd72a91184aa56d92899e33aa8fcaf19d6ca7b2c161d7c6a7575c41b69fefa3e67d3");
    private static final byte[] S11 = hex("2865f40cefe136d8b68a04517817e64bb2d2bf9cac1d1d4e2a1dbf96a349a46d48f65217947f11c4");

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
                List.of(), List.of(), List.of(), List.of(new LeanpcsOpenedClaim(malformed, first.openingProof()))));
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
             Aggregate leaf = LeanPq.aggregate(List.of(), List.of(), List.of(), List.of(first, second))) {
            assertStatements(List.of(S12), leaf.leanpcsStatements());
            assertEquals(List.of(), leaf.xmssClaims());
            assertEquals(List.of(), leaf.sphincsClaims());

            byte[] proof = leaf.toBytes();
            for (List<byte[]> statements : List.of(List.of(S12), List.of(S12, S12))) {
                try (Aggregate received = Aggregate.fromBytes(proof, List.of(), List.of(), statements)) {
                    assertStatements(List.of(S12), received.leanpcsStatements());
                }
            }
            for (List<byte[]> statements : List.of(List.<byte[]>of(), List.of(S21), List.of(S12, S1))) {
                assertDoesNotProve(() -> Aggregate.fromBytes(proof, List.of(), List.of(), statements));
            }
            assertDoesNotProve(() -> Aggregate.fromBytes(proof, List.of(), List.of()));
            assertThrows(IllegalArgumentException.class,
                () -> Aggregate.fromBytes(proof, List.of(), List.of(), List.of(new byte[39])));

            SignedMessage signed = new SignedMessage(xmss.publicKey(), message, xmss.sign(message, 0));
            SignatureClaim signatureClaim = new SignatureClaim(xmss.publicKey(), message);
            try (Aggregate mixed = LeanPq.aggregate(
                    List.of(leaf), List.of(signed), List.of(), List.of(first))) {
                assertStatements(List.of(S12, S1), mixed.leanpcsStatements());
                assertEquals(List.of(signatureClaim), mixed.xmssClaims());
                Aggregate.fromBytes(mixed.toBytes(), List.of(signatureClaim), List.of(), List.of(S1, S12)).close();

                try (Aggregate kept = LeanPq.aggregateOnly(
                        List.of(mixed), List.of(), List.of(), List.of(), List.of(), List.of(), List.of(S1, S1))) {
                    assertStatements(List.of(S1), kept.leanpcsStatements());
                    assertEquals(List.of(), kept.xmssClaims());
                    Aggregate.fromBytes(kept.toBytes(), List.of(), List.of(), List.of(S1)).close();
                }
            }
            LeanPqException uncovered = assertThrows(LeanPqException.class, () -> LeanPq.aggregateOnly(
                List.of(leaf), List.of(), List.of(), List.of(), List.of(), List.of(), List.of(S1)));
            assertTrue(uncovered.getMessage().contains("not covered by the inputs"), uncovered.getMessage());
        }
    }

    @Test
    void namesARawOpeningProofThatDoesNotVerify() {
        LeanpcsOpenedClaim bad = new LeanpcsOpenedClaim(first.claim(), tampered(first.openingProof()));
        assertFails("leanPCS opening proof 2 does not verify", () -> LeanPq.aggregate(
            List.of(), List.of(), List.of(), List.of(first, second, bad)));
    }

    @Test
    void refusesMoreOpeningProofsThanAStatementTakesBeforeProving() {
        int count = LeanPq.LEANPCS_MAX_CLAIMS_PER_STATEMENT + 1;
        assertFails(claimCount(count), () -> LeanPq.aggregate(
            List.of(), List.of(), List.of(), Collections.nCopies(count, first)));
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
