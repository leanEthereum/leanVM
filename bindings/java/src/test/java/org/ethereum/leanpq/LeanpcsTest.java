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

    private static final byte[] S12 = hex("17b3d23d42577e94ab46fbd369b404ffc31fda215775c03e65c45c32746903f376ac311c5bb731ca");
    private static final byte[] S21 = hex("14aa0b7bae2757529b918bb1283ac41be61bd922cdce8180be2e9b98e46e366b969ea2c754e3deab");
    private static final byte[] S1 = hex("d82410967bb75a5b90e89c2269cc0daca649bdccaa5f4c14cb976ddb065902220513383ba6f78ad1");
    private static final byte[] S2 = hex("d8f0af620fd835a86c409867f75245be0d71b14e1cd8602869280733f716b31e03ccd68a5df6ee41");
    private static final byte[] S11 = hex("353ed062e5e24d31a6b3e2817bdd4042c458ce6c23dc0d7a2f6f5cdd9053c58a1035f00b0b3fa877");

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
    void takesOneTo255ClaimsAStatement() {
        byte[] claim = first.claim();
        assertFails("a leanPCS statement takes 1 to 255 claims, got 0", () -> LeanPq.leanpcsStatement(List.of()));
        assertFails(
            "a leanPCS statement takes 1 to 255 claims, got 256",
            () -> LeanPq.leanpcsStatement(Collections.nCopies(256, claim)));
        assertArrayEquals(
            LeanPq.leanpcsStatement(Collections.nCopies(255, claim)),
            LeanPq.leanpcsStatementOfHashes(Collections.nCopies(255, LeanPq.leanpcsClaimHash(claim))));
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
    void mergesTwoStatementsOfTheChildren() {
        byte[] h1 = LeanPq.leanpcsClaimHash(first.claim());
        byte[] h2 = LeanPq.leanpcsClaimHash(second.claim());
        assertArrayEquals(S12, LeanPq.leanpcsStatementOfHashes(List.of(h1, h2)));
        try (Aggregate child = LeanPq.aggregate(List.of(), List.of(), List.of(), List.of(first));
             Aggregate merged = LeanPq.aggregate(
                 List.of(child), List.of(), List.of(), List.of(), new LeanpcsMerge(List.of(h1), List.of(h1)))) {
            assertStatements(List.of(S11, S1), merged.leanpcsStatements());

            String count = "at most 255 claims together";
            assertMergeRefused(count, child, new LeanpcsMerge(List.of(), List.of()));
            assertMergeRefused(count, child, new LeanpcsMerge(List.of(h1), List.of()));
            assertMergeRefused("a merged leanPCS statement is not a child's", child, new LeanpcsMerge(List.of(h1), List.of(h2)));
        }
    }

    private static void assertMergeRefused(String reason, Aggregate child, LeanpcsMerge merge) {
        LeanPqException refused = assertThrows(LeanPqException.class,
            () -> LeanPq.aggregate(List.of(child), List.of(), List.of(), List.of(), merge));
        assertTrue(refused.getMessage().contains(reason), refused.getMessage());
    }

    @Test
    void namesARawOpeningProofThatDoesNotVerify() {
        LeanpcsOpenedClaim bad = new LeanpcsOpenedClaim(first.claim(), tampered(first.openingProof()));
        assertFails("leanPCS opening proof 2 does not verify", () -> LeanPq.aggregate(
            List.of(), List.of(), List.of(), List.of(first, second, bad)));
    }

    @Test
    void refusesMoreOpeningProofsThanAStatementTakesBeforeProving() {
        assertFails("a raw leanPCS statement takes at most 16 claims, got 17", () -> LeanPq.aggregate(
            List.of(), List.of(), List.of(), Collections.nCopies(17, first)));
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

    private static void assertFails(String message, Executable call) {
        assertEquals(message, assertThrows(LeanPqException.class, call).getMessage());
    }

    private static void assertDoesNotProve(Executable call) {
        String message = assertThrows(LeanPqException.class, call).getMessage();
        assertTrue(message.contains("does not prove the given claims"), message);
    }
}
