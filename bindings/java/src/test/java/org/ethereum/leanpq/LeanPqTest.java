package org.ethereum.leanpq;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.Arrays;
import java.util.HexFormat;
import java.util.List;
import java.util.Set;
import org.junit.jupiter.api.Test;

class LeanPqTest {
    @Test
    void signsVerifiesAndRejectsAnotherMessage() {
        byte[] message = message(0x42);
        byte[] other = message(0x43);
        try (XmssSecretKey xmss = XmssSecretKey.fromSeedPruned(bytes(1), 4, 9);
             SphincsSecretKey sphincs = SphincsSecretKey.fromSeed(bytes(2))) {
            byte[] xmssSignature = xmss.sign(message, 7);
            assertEquals(2264, xmssSignature.length);
            assertTrue(LeanPq.xmssVerify(xmss.publicKey(), message, xmssSignature));
            assertFalse(LeanPq.xmssVerify(xmss.publicKey(), other, xmssSignature));
            // The signature's first four bytes are its leaf index, little-endian: another one does not verify.
            assertArrayEquals(new byte[] {7, 0, 0, 0}, Arrays.copyOfRange(xmssSignature, 0, 4));
            byte[] moved = xmssSignature.clone();
            moved[0] = 8;
            assertFalse(LeanPq.xmssVerify(xmss.publicKey(), message, moved));
            assertEquals(4, xmss.firstLeafIndex());
            assertEquals(9, xmss.lastLeafIndex());
            // The checked error, by its message: a caught panic is a LeanPqException too.
            for (long outside : new long[] {3, 10}) {
                assertEquals("leanXMSS leaf index " + outside + " is outside the key's range",
                    assertThrows(LeanPqException.class, () -> xmss.sign(message, outside)).getMessage());
            }
            assertEquals("leanXMSS leaf-index range from 9 to 4 is empty",
                assertThrows(LeanPqException.class, () -> XmssSecretKey.fromSeedPruned(bytes(1), 9, 4)).getMessage());
            assertThrows(IllegalArgumentException.class, () -> XmssSecretKey.fromSeedPruned(bytes(1), 0, 1L << 32));

            byte[] sphincsSignature = sphincs.sign(message);
            assertEquals(6772, sphincsSignature.length);
            assertTrue(LeanPq.sphincsVerify(sphincs.publicKey(), message, sphincsSignature));
            assertFalse(LeanPq.sphincsVerify(sphincs.publicKey(), other, sphincsSignature));
        }
    }

    @Test
    void xmssSignsAtTheLastLeafIndex() {
        byte[] message = message(0x42);
        long last = (1L << 32) - 1;
        try (XmssSecretKey xmss = XmssSecretKey.fromSeedPruned(bytes(1), last - 1, last)) {
            assertEquals(last - 1, xmss.firstLeafIndex());
            assertEquals(last, xmss.lastLeafIndex());
            assertTrue(LeanPq.xmssVerify(xmss.publicKey(), message, xmss.sign(message, last)));
        }
    }

    @Test
    void xmssRejectsASecretKeyOfAnotherLength() {
        // Refused before any hashing: 32 bytes would build the whole tree.
        assertEquals("leanXMSS secret key must be 32 bytes, got 31",
            assertThrows(LeanPqException.class, () -> XmssSecretKey.fromBytes(new byte[31])).getMessage());
        assertThrows(IllegalArgumentException.class, () -> XmssSecretKey.fromSeed(new byte[33]));
    }

    @Test
    void secretKeysRoundTripThroughBytes() {
        byte[] message = message(7);
        try (XmssSecretKey xmss = XmssSecretKey.fromSeedPruned(bytes(3), 0, 15);
             XmssSecretKey restored = XmssSecretKey.fromSeedPruned(xmss.toBytes(), 0, 15)) {
            assertArrayEquals(xmss.publicKey(), restored.publicKey());
            assertTrue(LeanPq.xmssVerify(xmss.publicKey(), message, restored.sign(message, 9)));
        }
        try (SphincsSecretKey sphincs = SphincsSecretKey.fromSeed(bytes(4));
             SphincsSecretKey restored = SphincsSecretKey.fromBytes(sphincs.toBytes())) {
            assertArrayEquals(bytes(4), sphincs.toBytes());
            assertArrayEquals(sphincs.publicKey(), restored.publicKey());
            assertTrue(LeanPq.sphincsVerify(sphincs.publicKey(), message, restored.sign(message)));
        }
    }

    @Test
    void xmssKeyLoadsFromItsTreeCache() {
        byte[] message = message(7);
        try (XmssSecretKey xmss = XmssSecretKey.fromSeedPruned(bytes(7), 0, 15)) {
            byte[] cache = xmss.cacheToBytes();
            byte[] publicKey = xmss.publicKey();
            try (XmssSecretKey loaded = XmssSecretKey.fromCacheBytes(bytes(7), publicKey, cache)) {
                assertArrayEquals(xmss.publicKey(), loaded.publicKey());
                assertEquals(0, loaded.firstLeafIndex());
                assertEquals(15, loaded.lastLeafIndex());
                assertArrayEquals(cache, loaded.cacheToBytes());
                byte[] signature = loaded.sign(message, 3);
                assertArrayEquals(xmss.sign(message, 3), signature);
                assertTrue(LeanPq.xmssVerify(xmss.publicKey(), message, signature));
            }
            byte[] truncated = Arrays.copyOf(cache, cache.length - 1);
            byte[] tampered = cache.clone();
            tampered[tampered.length - 1] ^= 1;
            byte[] otherKey;
            try (XmssSecretKey other = XmssSecretKey.fromSeedPruned(bytes(8), 0, 15)) {
                otherKey = other.publicKey();
            }
            assertThrows(LeanPqException.class, () -> XmssSecretKey.fromCacheBytes(bytes(7), publicKey, truncated));
            assertThrows(LeanPqException.class, () -> XmssSecretKey.fromCacheBytes(bytes(7), publicKey, tampered));
            assertThrows(LeanPqException.class, () -> XmssSecretKey.fromCacheBytes(bytes(7), otherKey, cache));
            assertThrows(IllegalArgumentException.class, () -> XmssSecretKey.fromCacheBytes(new byte[31], publicKey, cache));
        }
    }

    @Test
    void vrfMatchesThePinnedVector() {
        byte[] root = HexFormat.of().parseHex("7ceb04e3aeec914e9a1b97242e35cd77040a0585a85e44e87aaf217fe81494d340caab218024afca");
        try (VrfKey key = VrfKey.fromSeedPruned(bytes(9), 100, 199)) {
            assertArrayEquals(root, key.root());
            byte[] proof = key.proof(150);
            assertEquals(1320, proof.length);
            assertTrue(LeanPq.vrfVerify(root, 150, proof));
            assertFalse(LeanPq.vrfVerify(root, 151, proof));
            assertFalse(LeanPq.vrfVerify(root, 150, Arrays.copyOf(proof, proof.length - 1)));
            for (long slot : new long[] {100, 199}) {
                assertTrue(LeanPq.vrfVerify(root, slot, key.proof(slot)));
            }
        }
    }

    @Test
    void vrfKeyLoadsFromItsCache() {
        byte[] root = HexFormat.of().parseHex("7ceb04e3aeec914e9a1b97242e35cd77040a0585a85e44e87aaf217fe81494d340caab218024afca");
        try (VrfKey key = VrfKey.fromSeedPruned(bytes(9), 100, 199)) {
            byte[] cache = key.cacheToBytes();
            try (VrfKey loaded = VrfKey.fromCacheBytes(bytes(9), root, cache)) {
                assertArrayEquals(cache, loaded.cacheToBytes());
                assertTrue(LeanPq.vrfVerify(root, 150, loaded.proof(150)));
            }
            byte[] truncated = Arrays.copyOf(cache, cache.length - 1);
            assertThrows(LeanPqException.class, () -> VrfKey.fromCacheBytes(bytes(9), root, truncated));
            assertThrows(LeanPqException.class, () -> VrfKey.fromCacheBytes(bytes(9), new byte[40], cache));
            assertThrows(IllegalArgumentException.class, () -> VrfKey.fromCacheBytes(bytes(9), new byte[32], cache));
            assertThrows(IllegalArgumentException.class, () -> VrfKey.fromCacheBytes(new byte[31], root, cache));
        }
    }

    @Test
    void vrfRejectsBadInput() {
        try (VrfKey key = VrfKey.fromSeedPruned(bytes(9), 100, 199)) {
            assertThrows(LeanPqException.class, () -> key.proof(99));
            assertThrows(LeanPqException.class, () -> key.proof(200));
        }
        assertThrows(LeanPqException.class, () -> VrfKey.fromSeedPruned(bytes(9), 100, 99));
        assertThrows(IllegalArgumentException.class, () -> VrfKey.fromSeedPruned(bytes(9), 0, 1L << 32));
        assertThrows(IllegalArgumentException.class, () -> VrfKey.fromSeedPruned(new byte[31], 100, 199));
    }

    @Test
    void aggregatesAFourByteLeafIndex() {
        // The known answer's leaf index: it needs four bytes and has bit 31 set.
        long leaf = 0xA5C37E19L;
        byte[] signed = message(0x44);
        try (XmssSecretKey xmss = XmssSecretKey.fromSeedPruned(bytes(5), leaf, leaf)) {
            byte[] key = xmss.publicKey();
            byte[] signature = xmss.sign(signed, leaf);
            try (Aggregate aggregate = LeanPq.aggregate(
                List.of(), List.of(new SignedMessage(key, signed, signature)), List.of())) {
                assertEquals(List.of(new SignatureClaim(key, signed)), aggregate.xmssClaims());
            }
            // The leaf index is the signature's first four bytes, little-endian: one more is refused.
            byte[] moved = signature.clone();
            moved[0]++;
            assertArrayEquals(new byte[] {0x19, 0x7E, (byte) 0xC3, (byte) 0xA5}, Arrays.copyOfRange(signature, 0, 4));
            assertEquals("leanXMSS input 0 (leaf index 2781052442) does not verify", assertThrows(LeanPqException.class, () -> LeanPq.aggregate(
                List.of(), List.of(new SignedMessage(key, signed, moved)), List.of())).getMessage());
        }
    }

    @Test
    void aggregatesBothSchemesRecursively() {
        byte[] first = message(0x11);
        byte[] second = message(0x22);
        try (XmssSecretKey xmss = XmssSecretKey.fromSeedPruned(bytes(5), 0, 15);
             SphincsSecretKey sphincs = SphincsSecretKey.fromSeed(bytes(6))) {
            byte[] xmssKey = xmss.publicKey();
            byte[] sphincsKey = sphincs.publicKey();
            try (Aggregate left = LeanPq.aggregate(
                     List.of(), List.of(new SignedMessage(xmssKey, first, xmss.sign(first, 0))), List.of());
                 Aggregate right = LeanPq.aggregate(
                     List.of(), List.of(), List.of(new SignedMessage(sphincsKey, second, sphincs.sign(second))));
                 Aggregate root = LeanPq.aggregate(
                     List.of(left, right), List.of(new SignedMessage(xmssKey, second, xmss.sign(second, 1))), List.of());
                 Aggregate received = Aggregate.fromBytes(root.toBytes(), root.xmssClaims(), root.sphincsClaims())) {
                List<SignatureClaim> xmssClaims = received.xmssClaims();
                assertEquals(2, xmssClaims.size());
                assertEquals(
                    Set.of(new SignatureClaim(xmssKey, first), new SignatureClaim(xmssKey, second)),
                    Set.copyOf(xmssClaims));
                assertEquals(List.of(new SignatureClaim(sphincsKey, second)), received.sphincsClaims());
                assertArrayEquals(root.toBytes(), received.toBytes());

                byte[] proof = root.toBytes();
                List<SignatureClaim> sphincsClaims = root.sphincsClaims();
                // The receiver may list the claims in any order, and a repeated claim counts once.
                List<SignatureClaim> reordered = List.of(xmssClaims.get(1), xmssClaims.get(0), xmssClaims.get(1));
                try (Aggregate rebuilt = Aggregate.fromBytes(proof, reordered, sphincsClaims)) {
                    assertEquals(xmssClaims, rebuilt.xmssClaims());
                    assertEquals(sphincsClaims, rebuilt.sphincsClaims());
                }

                assertThrows(LeanPqException.class,
                    () -> Aggregate.fromBytes(proof, List.of(xmssClaims.get(0)), sphincsClaims));
                assertThrows(LeanPqException.class,
                    () -> Aggregate.fromBytes(proof, xmssClaims, List.of()));
                assertThrows(LeanPqException.class, () -> Aggregate.fromBytes(proof,
                    List.of(new SignatureClaim(xmssKey, first), new SignatureClaim(xmssKey, message(0x33))), sphincsClaims));
                assertThrows(LeanPqException.class, () -> Aggregate.fromBytes(proof, sphincsClaims, xmssClaims));

                // Re-aggregating the root can keep only some of its claims, each one it covers.
                try (Aggregate only = LeanPq.aggregateOnly(
                         List.of(root), List.of(), List.of(), List.of(xmssClaims.get(0)), List.of())) {
                    assertEquals(List.of(xmssClaims.get(0)), only.xmssClaims());
                    assertEquals(List.of(), only.sphincsClaims());
                }
                LeanPqException uncovered = assertThrows(LeanPqException.class, () -> LeanPq.aggregateOnly(
                    List.of(root), List.of(), List.of(), List.of(new SignatureClaim(xmssKey, message(0x33))), List.of()));
                assertTrue(uncovered.getMessage().contains("not covered by the inputs"), uncovered.getMessage());

                byte[] tampered = proof.clone();
                tampered[tampered.length - 1] ^= 1;
                assertThrows(LeanPqException.class, () -> Aggregate.fromBytes(tampered, xmssClaims, sphincsClaims));
                byte[] truncated = Arrays.copyOf(proof, proof.length - 1);
                assertThrows(LeanPqException.class, () -> Aggregate.fromBytes(truncated, xmssClaims, sphincsClaims));
                assertThrows(LeanPqException.class, () -> Aggregate.fromBytes(new byte[0], xmssClaims, sphincsClaims));
            }
        }
    }

    @Test
    void rejectsAnEmptyAggregation() {
        assertThrows(LeanPqException.class, () -> LeanPq.aggregate(List.of(), List.of(), List.of()));
    }

    @Test
    void exportsTheProtocolVersion() {
        assertTrue(LeanPq.protocolVersion() >= 1);
    }

    @Test
    void warmsMemory() {
        LeanPq.warmMemory(1 << 20);
        assertThrows(IllegalArgumentException.class, () -> LeanPq.warmMemory(-1));
        // Warming does nothing on Windows.
        if (!System.getProperty("os.name").startsWith("Windows")) {
            assertThrows(LeanPqException.class, () -> LeanPq.warmMemory(Long.MAX_VALUE));
        }
    }

    @Test
    void setupKeepsItsFirstThreadCount() {
        // 0, the count aggregating starts the prover with.
        LeanPq.setup(0);
        LeanPq.setLowMemory(false);
        assertThrows(LeanPqException.class, () -> LeanPq.setup(1));
    }

    private static byte[] bytes(int value) {
        return filled(32, value);
    }

    private static byte[] message(int value) {
        return filled(40, value);
    }

    private static byte[] filled(int length, int value) {
        byte[] bytes = new byte[length];
        Arrays.fill(bytes, (byte) value);
        return bytes;
    }
}
