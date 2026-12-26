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

class PcsTest {
    private static final int VARIABLES = 16;

    private static final Vector VECTOR1 = new Vector(
        1,
        "8ef755bb2e6a02a3dc65013b7588359d188752d2a3544619ebf65a0e3b8a3134f2b4bfa4b44751d4073fcdbea74eb845932446d08277f67808023d1fec75c11f",
        "0019894023964876000d628cda7e47f100802d6ed580eaaa",
        233792,
        "396cc3cd69766df29ca0f1d3649383c458a24d2352c6753c4fee85aaf2d97185");
    private static final Vector VECTOR2 = new Vector(
        2,
        "a7aa20bb59d24b4c116f2cb42c6233d2bf91ac0ce49932b8a7f929c15ab424ac974465764aa57116c16d436431a78fe22d79db0430af129d036fc7d6671eaa1d",
        "02d532bf6ba0c98e015825711195464303a11f9f6b027d42",
        225248,
        "6032e197f0ac0c906615fbfb6174dc6b5dfb40e0b2ff24692f420eff09c54ad3");

    private static final byte[] S12 = hex("d8664d3571042dbca1ecaf3c66198d65eb795d81e7a9c2e19be3c30d43da23c10c191167cd6132c6");
    private static final byte[] S21 = hex("6ccf7367ca02e15d432eda1b841bbf4e1f37e5625d6272476cb7d1773879450fde7b738d01d4d258");
    private static final byte[] S1 = hex("d8ef6caec862cec7c2437a2576b10e6a83d177e1ef19fe8e8640af25c725700444ab046c78b7974c");
    private static final byte[] S2 = hex("0a4dfd05703f347025ecc840c9bc695ee9036855baac3cc2eeba875c98cebeba6574a7979028470d");
    private static final byte[] S11 = hex("08e7f6ed2316631254c9d39834c14b56be9f6dcd2b33fc84b3e80f29d2a6a4fe0d7b2fffe1f9c8ec");

    private static final String MALFORMED =
        "malformed leanPCS claim: the bytes are not a version 1 claim on 2^16 to 2^32 words";

    private static PcsOpenedClaim first;
    private static PcsOpenedClaim second;

    private record Vector(int seed, String commitment, String value, int openingLength, String openingSha256) {}

    @BeforeAll
    static void commitAndOpen() {
        first = opened(VECTOR1);
        second = opened(VECTOR2);
    }

    @Test
    void matchesThePinnedVectors() throws NoSuchAlgorithmException {
        List<Vector> vectors = List.of(VECTOR1, VECTOR2);
        List<PcsOpenedClaim> openings = List.of(first, second);
        for (int index = 0; index < vectors.size(); index++) {
            Vector vector = vectors.get(index);
            PcsOpenedClaim opened = openings.get(index);
            byte[] claim = opened.claim();
            byte[] value = hex(vector.value());
            assertArrayEquals(claim(vector), claim);
            assertArrayEquals(value, Arrays.copyOfRange(claim, claim.length - LeanPq.PCS_ELEMENT_LENGTH, claim.length));
            assertEquals(vector.openingLength(), opened.opening().length);
            assertArrayEquals(
                hex(vector.openingSha256()), MessageDigest.getInstance("SHA-256").digest(opened.opening()));
            assertTrue(LeanPq.pcsVerify(claim, opened.opening()));
        }
        byte[] c1 = first.claim();
        byte[] c2 = second.claim();
        assertArrayEquals(S12, LeanPq.pcsStatement(List.of(c1, c2)));
        assertArrayEquals(S21, LeanPq.pcsStatement(List.of(c2, c1)));
        assertArrayEquals(S1, LeanPq.pcsStatement(List.of(c1)));
        assertArrayEquals(S2, LeanPq.pcsStatement(List.of(c2)));
        assertArrayEquals(S11, LeanPq.pcsStatement(List.of(c1, c1)));
    }

    @Test
    void commitsToASegment() {
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment words = arena.allocateFrom(ValueLayout.JAVA_LONG, words(1));
            try (PcsCommitted committed = LeanPq.pcsCommit(words)) {
                assertArrayEquals(hex(VECTOR1.commitment()), committed.commitment());
            }
            assertThrows(IllegalArgumentException.class, () -> LeanPq.pcsCommit(words.asSlice(0, 7)));
        }
    }

    @Test
    void rejectsAnotherNumberOfWords() {
        for (int count : new int[] {(1 << 16) - 1, 1 << 15, 3 << 15, 0}) {
            assertFails(
                "leanPCS commits to 2^n words with 16 <= n <= 32, got " + count + " words",
                () -> LeanPq.pcsCommit(new long[count]));
        }
    }

    @Test
    void opensOnceAndOnlyAtAPointOfItsSize() {
        byte[] point = point(1);
        PcsCommitted committed = LeanPq.pcsCommit(words(1));
        try (committed) {
            for (int length : new int[] {383, 15 * LeanPq.PCS_ELEMENT_LENGTH}) {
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
    void rejectsATamperedOrForeignOpening() {
        assertFalse(LeanPq.pcsVerify(first.claim(), tampered(first.opening())));
        assertFalse(LeanPq.pcsVerify(first.claim(), second.opening()));
        assertFalse(LeanPq.pcsVerify(second.claim(), first.opening()));
        assertFalse(LeanPq.pcsVerify(first.claim(), new byte[0]));
    }

    @Test
    void rejectsAMalformedClaim() {
        byte[] claim = first.claim();
        byte[] version = claim.clone();
        version[0] = 2;
        byte[] variables = claim.clone();
        variables[1] = 15;
        for (byte[] malformed : List.of(Arrays.copyOf(claim, claim.length - 1), version, variables, new byte[0])) {
            assertFalse(LeanPq.pcsVerify(malformed, first.opening()));
            assertFails(MALFORMED, () -> LeanPq.pcsStatement(List.of(malformed)));
            assertFails(MALFORMED, () -> LeanPq.aggregate(
                List.of(), List.of(), List.of(), List.of(List.of(new PcsOpenedClaim(malformed, first.opening())))));
        }
    }

    @Test
    void takesOneToSixteenClaimsAStatement() {
        byte[] claim = first.claim();
        assertFails("a leanPCS statement takes 1 to 16 claims, got 0", () -> LeanPq.pcsStatement(List.of()));
        assertFails(
            "a leanPCS statement takes 1 to 16 claims, got 17",
            () -> LeanPq.pcsStatement(Collections.nCopies(17, claim)));
        assertEquals(LeanPq.PCS_STATEMENT_LENGTH, LeanPq.pcsStatement(Collections.nCopies(16, claim)).length);
    }

    @Test
    void aggregatesOpeningsAloneAndWithSignatures() {
        byte[] message = new byte[40];
        Arrays.fill(message, (byte) 0x11);
        try (XmssSecretKey xmss = XmssSecretKey.fromSeedPruned(new byte[32], 4);
             Aggregate leaf = LeanPq.aggregate(List.of(), List.of(), List.of(), List.of(List.of(first, second)))) {
            assertStatements(List.of(S12), leaf.pcsStatements());
            assertEquals(List.of(), leaf.xmssClaims());
            assertEquals(List.of(), leaf.sphincsClaims());

            byte[] proof = leaf.toBytes();
            for (List<byte[]> statements : List.of(List.of(S12), List.of(S12, S12))) {
                try (Aggregate received = Aggregate.fromBytes(proof, List.of(), List.of(), statements)) {
                    assertStatements(List.of(S12), received.pcsStatements());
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
                    List.of(leaf), List.of(signed), List.of(), List.of(List.of(first)))) {
                assertStatements(List.of(S12, S1), mixed.pcsStatements());
                assertEquals(List.of(signatureClaim), mixed.xmssClaims());
                Aggregate.fromBytes(mixed.toBytes(), List.of(signatureClaim), List.of(), List.of(S1, S12)).close();

                try (Aggregate kept = LeanPq.aggregateOnly(
                        List.of(mixed), List.of(), List.of(), List.of(), List.of(), List.of(), List.of(S1, S1))) {
                    assertStatements(List.of(S1), kept.pcsStatements());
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
    void namesARawOpeningThatDoesNotVerify() {
        PcsOpenedClaim bad = new PcsOpenedClaim(first.claim(), tampered(first.opening()));
        assertFails("leanPCS opening 1 of statement 1 does not verify", () -> LeanPq.aggregate(
            List.of(), List.of(), List.of(), List.of(List.of(first), List.of(second, bad))));
    }

    @Test
    void refusesTooManyOpeningsBeforeProving() {
        assertFails("aggregation takes at most 16 raw leanPCS openings, got 17", () -> LeanPq.aggregate(
            List.of(), List.of(), List.of(), List.of(Collections.nCopies(16, first), List.of(second))));
        assertFails("a leanPCS statement takes 1 to 16 claims, got 17", () -> LeanPq.aggregate(
            List.of(), List.of(), List.of(), List.of(Collections.nCopies(17, first))));
        assertFails("a leanPCS statement takes 1 to 16 claims, got 0", () -> LeanPq.aggregate(
            List.of(), List.of(), List.of(), List.of(List.of())));
    }

    /** Opens the commitment of the vector's words at its point, checking the commitment. */
    private static PcsOpenedClaim opened(Vector vector) {
        try (PcsCommitted committed = LeanPq.pcsCommit(words(vector.seed()))) {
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
        ByteBuffer point = ByteBuffer.allocate(VARIABLES * LeanPq.PCS_ELEMENT_LENGTH);
        for (int coordinate = 0; coordinate < VARIABLES; coordinate++) {
            point.putLong(2).putLong(1).putLong(coordinate + seed);
        }
        return point.array();
    }

    private static byte[] claim(Vector vector) {
        byte[] point = point(vector.seed());
        return ByteBuffer.allocate(2 + LeanPq.PCS_COMMITMENT_LENGTH + point.length + LeanPq.PCS_ELEMENT_LENGTH)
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

    private static void assertFails(String message, Executable call) {
        assertEquals(message, assertThrows(LeanPqException.class, call).getMessage());
    }

    private static void assertDoesNotProve(Executable call) {
        String message = assertThrows(LeanPqException.class, call).getMessage();
        assertTrue(message.contains("does not prove the given claims"), message);
    }
}
