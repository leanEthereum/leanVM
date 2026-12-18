package leanpq

import (
	"bytes"
	"encoding/hex"
	"math"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"strings"
	"sync"
	"testing"
)

func TestEncodingLengths(t *testing.T) {
	if got := len(SphincsSignature{}); got != 6772 {
		t.Fatalf("leanSPHINCS signature length = %d, want 6772", got)
	}
	if sphincsRecordLen != 6852 {
		t.Fatalf("leanSPHINCS record length = %d, want 6852", sphincsRecordLen)
	}
	if got := len(XmssSignature{}); got != 2264 {
		t.Fatalf("leanXMSS signature length = %d, want 2264", got)
	}
	if xmssRecordLen != 2344 {
		t.Fatalf("leanXMSS record length = %d, want 2344", xmssRecordLen)
	}
	if got := len(VrfProof{}); got != 1320 {
		t.Fatalf("VRF proof length = %d, want 1320", got)
	}
}

func TestSignAndVerify(t *testing.T) {
	message := bytes40(0x42)
	other := bytes40(0x43)

	xmssKey := mustXmssKey(t, bytes32(1))
	xmssPublicKey := mustXmssPublicKey(t, xmssKey)
	xmssSignature, err := xmssKey.Sign(message, 3)
	if err != nil {
		t.Fatal(err)
	}
	if err := XmssVerify(xmssPublicKey, message, xmssSignature); err != nil {
		t.Fatalf("leanXMSS signature must verify: %v", err)
	}
	if XmssVerify(xmssPublicKey, other, xmssSignature) == nil {
		t.Fatal("leanXMSS signature must not verify under another message")
	}
	// The signature's first four bytes are its leaf index, big-endian: another one does not verify.
	if !bytes.Equal(xmssSignature[0:4], []byte{0, 0, 0, 3}) {
		t.Fatalf("leanXMSS signature starts with %x, want the leaf index 3", xmssSignature[0:4])
	}
	moved := xmssSignature
	moved[3] = 4
	if err := XmssVerify(xmssPublicKey, message, moved); err == nil || err.Error() != "leanpq: leanXMSS signature at leaf index 4 does not verify" {
		t.Fatalf("leanXMSS signature must not verify at another leaf index: %v", err)
	}
	first, last, err := xmssKey.LeafIndices()
	if err != nil || first != 0 || last != 15 {
		t.Fatalf("leanXMSS leaf indices = %d to %d (%v), want 0 to 15", first, last, err)
	}
	// The checked error, by its message: a caught panic is an error too.
	if _, err := xmssKey.Sign(message, 16); err == nil || err.Error() != "leanpq: leanXMSS leaf index 16 is outside the key's range" {
		t.Fatalf("a leanXMSS key must not sign outside its range: %v", err)
	}
	if _, err := XmssSecretKeyFromSeedPruned(bytes32(1), 8, 7); err == nil || err.Error() != "leanpq: leanXMSS leaf-index range from 8 to 7 is empty" {
		t.Fatalf("an empty leanXMSS range must be rejected: %v", err)
	}

	sphincsKey := mustSphincsKey(t, bytes32(2))
	sphincsPublicKey := mustSphincsPublicKey(t, sphincsKey)
	sphincsSignature, err := sphincsKey.Sign(message)
	if err != nil {
		t.Fatal(err)
	}
	if err := SphincsVerify(sphincsPublicKey, message, sphincsSignature); err != nil {
		t.Fatalf("leanSPHINCS signature must verify: %v", err)
	}
	if SphincsVerify(sphincsPublicKey, other, sphincsSignature) == nil {
		t.Fatal("leanSPHINCS signature must not verify under another message")
	}
}

func TestXmssSignsAcrossItsRangeOnly(t *testing.T) {
	message := bytes40(0x42)
	const last = 1<<32 - 1

	// The last two leaf indices: the key signs at the last one, and not below its first.
	key, err := XmssSecretKeyFromSeedPruned(bytes32(1), last-1, last)
	if err != nil {
		t.Fatal(err)
	}
	defer key.Close()
	if first, end, err := key.LeafIndices(); err != nil || first != last-1 || end != last {
		t.Fatalf("leanXMSS leaf indices = %d to %d (%v), want %d to %d", first, end, err, uint32(last-1), uint32(last))
	}
	signature, err := key.Sign(message, last)
	if err != nil {
		t.Fatal(err)
	}
	if err := XmssVerify(mustXmssPublicKey(t, key), message, signature); err != nil {
		t.Fatalf("leanXMSS signature at the last leaf index must verify: %v", err)
	}
	if _, err := key.Sign(message, last-2); err == nil || err.Error() != "leanpq: leanXMSS leaf index 4294967293 is outside the key's range" {
		t.Fatalf("a leanXMSS key must not sign below its range: %v", err)
	}

	// A secret key of another length is refused before any hashing: 32 bytes would build the whole tree.
	if _, err := XmssSecretKeyFromBytes(make([]byte, 31)); err == nil || err.Error() != "leanpq: leanXMSS secret key must be 32 bytes, got 31" {
		t.Fatalf("a 31-byte leanXMSS secret key must be rejected: %v", err)
	}
}

func TestXmssKeyLoadsFromItsTreeCache(t *testing.T) {
	message := bytes40(7)
	seed := bytes32(8)

	key := mustXmssKey(t, seed)
	cache, err := key.CacheBytes()
	if err != nil {
		t.Fatal(err)
	}
	publicKey := mustXmssPublicKey(t, key)
	loaded, err := XmssSecretKeyFromCacheBytes(seed, publicKey, cache)
	if err != nil {
		t.Fatal(err)
	}
	defer loaded.Close()
	if mustXmssPublicKey(t, loaded) != publicKey {
		t.Fatal("loaded leanXMSS key must keep its public key")
	}
	if first, last, err := loaded.LeafIndices(); err != nil || first != 0 || last != 15 {
		t.Fatalf("loaded leanXMSS leaf indices = %d to %d (%v), want 0 to 15", first, last, err)
	}
	want, err := key.Sign(message, 3)
	if err != nil {
		t.Fatal(err)
	}
	got, err := loaded.Sign(message, 3)
	if err != nil {
		t.Fatal(err)
	}
	if got != want {
		t.Fatal("loaded leanXMSS key must sign as the original")
	}
	if err := XmssVerify(publicKey, message, got); err != nil {
		t.Fatal(err)
	}
	if _, err := XmssSecretKeyFromCacheBytes(seed, publicKey, cache[1:]); err == nil {
		t.Fatal("a cache of another length must be rejected")
	}
	tampered := append([]byte(nil), cache...)
	tampered[len(tampered)-1] ^= 1
	if _, err := XmssSecretKeyFromCacheBytes(seed, publicKey, tampered); err == nil {
		t.Fatal("a tampered cache must be rejected")
	}
	otherKey := mustXmssPublicKey(t, mustXmssKey(t, bytes32(9)))
	if _, err := XmssSecretKeyFromCacheBytes(seed, otherKey, cache); err == nil {
		t.Fatal("a cache under another key's public key must be rejected")
	}
}

func TestXmssKeyLoadsFromItsTreeCacheFile(t *testing.T) {
	message := bytes40(7)
	seed := bytes32(8)

	key := mustXmssKey(t, seed)
	cache, err := key.CacheBytes()
	if err != nil {
		t.Fatal(err)
	}
	publicKey := mustXmssPublicKey(t, key)
	path := filepath.Join(t.TempDir(), "cache")
	if err := os.WriteFile(path, append([]byte{0, 0, 0}, cache...), 0o600); err != nil {
		t.Fatal(err)
	}
	load := func(nextLeaf *uint32) *XmssSecretKey {
		t.Helper()
		loaded, err := XmssSecretKeyFromCacheFile(seed, publicKey, path, 3, nextLeaf)
		if err != nil {
			t.Fatal(err)
		}
		t.Cleanup(loaded.Close)
		return loaded
	}
	signsAsTheKey := func(loaded *XmssSecretKey, leafIndex uint32) {
		t.Helper()
		want, err := key.Sign(message, leafIndex)
		if err != nil {
			t.Fatal(err)
		}
		got, err := loaded.Sign(message, leafIndex)
		if err != nil {
			t.Fatal(err)
		}
		if got != want {
			t.Fatalf("a leanXMSS key loaded from its cache file must sign as the original at leaf %d", leafIndex)
		}
	}

	loaded := load(nil)
	signsAsTheKey(loaded, 3)
	if err := loaded.Prepare(4); err != nil {
		t.Fatal(err)
	}
	signsAsTheKey(loaded, 4)
	next := uint32(5)
	loadedForNext := load(&next)
	fresh := load(nil)

	if _, err := XmssSecretKeyFromCacheFile(seed, publicKey, path, 2, nil); err == nil {
		t.Fatal("a cache file read at another offset must be rejected")
	}
	if _, err := XmssSecretKeyFromCacheFile(seed, publicKey, filepath.Join(t.TempDir(), "missing"), 0, nil); err == nil {
		t.Fatal("a missing cache file must be rejected")
	}
	_, last, err := key.LeafIndices()
	if err != nil {
		t.Fatal(err)
	}
	if last == ^uint32(0) {
		t.Fatal("the test key must be pruned")
	}
	outside := last + 1
	if _, err := XmssSecretKeyFromCacheFile(seed, publicKey, path, 3, &outside); err == nil {
		t.Fatal("a next leaf outside the key's range must be rejected")
	}
	if err := loaded.Prepare(outside); err == nil {
		t.Fatal("preparing a leaf outside the key's range must fail")
	}

	changed := append([]byte{0, 0, 0}, cache...)
	changed[len(changed)-1] ^= 1
	if err := os.WriteFile(path, changed, 0o600); err != nil {
		t.Fatal(err)
	}
	// A key that read nothing since loading reads the changed file, and gives no signature.
	if err := fresh.Prepare(3); err == nil {
		t.Fatal("a cache file changed after loading must fail a preparation")
	}
	if _, err := fresh.Sign(message, 3); err == nil {
		t.Fatal("a cache file changed after loading must give no signature")
	}
	// A key that read its nodes before, by signing nearby or by loading for its next leaf, still signs.
	signsAsTheKey(loaded, 5)
	signsAsTheKey(loadedForNext, 5)
}

func TestSecretKeysRoundTripThroughBytes(t *testing.T) {
	message := bytes40(7)

	xmssKey := mustXmssKey(t, bytes32(3))
	encoded, err := xmssKey.Bytes()
	if err != nil {
		t.Fatal(err)
	}
	restoredXmss, err := XmssSecretKeyFromSeedPruned([32]byte(encoded), 0, 15)
	if err != nil {
		t.Fatal(err)
	}
	defer restoredXmss.Close()
	xmssPublicKey := mustXmssPublicKey(t, xmssKey)
	if mustXmssPublicKey(t, restoredXmss) != xmssPublicKey {
		t.Fatal("restored leanXMSS key must keep its public key")
	}
	xmssSignature, err := restoredXmss.Sign(message, 9)
	if err != nil {
		t.Fatal(err)
	}
	if err := XmssVerify(xmssPublicKey, message, xmssSignature); err != nil {
		t.Fatal(err)
	}

	sphincsKey := mustSphincsKey(t, bytes32(4))
	encoded, err = sphincsKey.Bytes()
	if err != nil {
		t.Fatal(err)
	}
	if len(encoded) != 32 {
		t.Fatalf("leanSPHINCS secret key encoding has %d bytes, want 32", len(encoded))
	}
	restoredSphincs, err := SphincsSecretKeyFromBytes(encoded)
	if err != nil {
		t.Fatal(err)
	}
	defer restoredSphincs.Close()
	sphincsPublicKey := mustSphincsPublicKey(t, sphincsKey)
	if mustSphincsPublicKey(t, restoredSphincs) != sphincsPublicKey {
		t.Fatal("restored leanSPHINCS key must keep its public key")
	}
	sphincsSignature, err := restoredSphincs.Sign(message)
	if err != nil {
		t.Fatal(err)
	}
	if err := SphincsVerify(sphincsPublicKey, message, sphincsSignature); err != nil {
		t.Fatal(err)
	}
}

func TestVrf(t *testing.T) {
	key, err := VrfKeyFromSeedPruned(bytes32(9), 100, 199)
	if err != nil {
		t.Fatal(err)
	}
	defer key.Close()
	root, err := key.Root()
	if err != nil {
		t.Fatal(err)
	}
	// Pinned across the bindings.
	if got, want := hex.EncodeToString(root[:]), "7ceb04e3aeec914e9a1b97242e35cd77040a0585a85e44e87aaf217fe81494d340caab218024afca"; got != want {
		t.Fatalf("VRF root = %s, want %s", got, want)
	}
	proof, err := key.Proof(150)
	if err != nil {
		t.Fatal(err)
	}
	if err := VrfVerify(root, 150, proof); err != nil {
		t.Fatalf("VRF proof must verify: %v", err)
	}
	if VrfVerify(root, 151, proof) == nil {
		t.Fatal("VRF proof must not verify at another slot")
	}
	for _, slot := range []uint32{100, 199} {
		other, err := key.Proof(slot)
		if err != nil {
			t.Fatal(err)
		}
		if err := VrfVerify(root, uint64(slot), other); err != nil {
			t.Fatalf("VRF proof for slot %d must verify: %v", slot, err)
		}
	}

	for _, slot := range []uint32{99, 200} {
		if _, err := key.Proof(slot); err == nil {
			t.Fatalf("slot %d outside the range must be rejected", slot)
		}
	}
	for _, slots := range [][2]uint32{{100, 99}, {200, 100}} {
		if wrong, err := VrfKeyFromSeedPruned(bytes32(9), slots[0], slots[1]); err == nil {
			wrong.Close()
			t.Fatalf("VRF range %d..=%d must be rejected", slots[0], slots[1])
		}
	}

	key.Close()
	if _, err := key.Proof(150); err == nil {
		t.Fatal("a closed VRF key must be rejected")
	}
	if _, err := key.Root(); err == nil {
		t.Fatal("a closed VRF key must be rejected")
	}
}

func TestKeyCopiesShareTheNativeKey(t *testing.T) {
	message := bytes40(0x42)
	xmssKey := mustXmssKey(t, bytes32(1))
	sphincsKey := mustSphincsKey(t, bytes32(2))
	vrfKey, err := VrfKeyFromSeedPruned(bytes32(9), 100, 199)
	if err != nil {
		t.Fatal(err)
	}
	xmssCopy, sphincsCopy, vrfCopy := *xmssKey, *sphincsKey, *vrfKey
	xmssKey.Close()
	sphincsKey.Close()
	vrfKey.Close()

	_, xmssErr := xmssCopy.Sign(message, 0)
	_, sphincsErr := sphincsCopy.Sign(message)
	_, vrfErr := vrfCopy.Proof(150)
	for _, check := range []struct {
		kind string
		err  error
	}{{"leanXMSS secret key", xmssErr}, {"leanSPHINCS secret key", sphincsErr}, {"VRF key", vrfErr}} {
		if check.err == nil || check.err.Error() != errClosed(check.kind).Error() {
			t.Errorf("a copy of a closed %s must report it closed, got %v", check.kind, check.err)
		}
	}
	xmssCopy.Close()
	sphincsCopy.Close()
	vrfCopy.Close()
}

func TestNilHandlesFail(t *testing.T) {
	var xmssKey *XmssSecretKey
	var sphincsKey *SphincsSecretKey
	var vrfKey *VrfKey
	var aggregate *Aggregate
	message := bytes40(0x42)
	calls := map[string]func() error{
		"XmssSecretKey.Bytes":      func() error { _, err := xmssKey.Bytes(); return err },
		"XmssSecretKey.CacheBytes": func() error { _, err := xmssKey.CacheBytes(); return err },
		"XmssSecretKey.PublicKey":  func() error { _, err := xmssKey.PublicKey(); return err },
		"XmssSecretKey.LeafIndices": func() error {
			_, _, err := xmssKey.LeafIndices()
			return err
		},
		"XmssSecretKey.Sign":         func() error { _, err := xmssKey.Sign(message, 0); return err },
		"SphincsSecretKey.Bytes":     func() error { _, err := sphincsKey.Bytes(); return err },
		"SphincsSecretKey.PublicKey": func() error { _, err := sphincsKey.PublicKey(); return err },
		"SphincsSecretKey.Sign":      func() error { _, err := sphincsKey.Sign(message); return err },
		"VrfKey.CacheBytes":          func() error { _, err := vrfKey.CacheBytes(); return err },
		"VrfKey.Root":                func() error { _, err := vrfKey.Root(); return err },
		"VrfKey.Proof":               func() error { _, err := vrfKey.Proof(0); return err },
		"Aggregate.Bytes":            func() error { _, err := aggregate.Bytes(); return err },
	}
	for name, call := range calls {
		if err := call(); err == nil {
			t.Errorf("%s on a nil receiver must fail", name)
		}
	}
	xmssKey.Close()
	sphincsKey.Close()
	vrfKey.Close()
	aggregate.Close()
}

func TestVrfKeyLoadsFromItsCache(t *testing.T) {
	key, err := VrfKeyFromSeedPruned(bytes32(9), 100, 199)
	if err != nil {
		t.Fatal(err)
	}
	defer key.Close()
	cache, err := key.CacheBytes()
	if err != nil {
		t.Fatal(err)
	}
	var root [40]byte
	if _, err := hex.Decode(root[:], []byte("7ceb04e3aeec914e9a1b97242e35cd77040a0585a85e44e87aaf217fe81494d340caab218024afca")); err != nil {
		t.Fatal(err)
	}
	loaded, err := VrfKeyFromCacheBytes(bytes32(9), root, cache)
	if err != nil {
		t.Fatal(err)
	}
	defer loaded.Close()
	again, err := loaded.CacheBytes()
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(again, cache) {
		t.Fatal("the VRF cache must round-trip")
	}
	proof, err := loaded.Proof(150)
	if err != nil {
		t.Fatal(err)
	}
	if err := VrfVerify(root, 150, proof); err != nil {
		t.Fatalf("a proof of the loaded VRF key must verify: %v", err)
	}
	if wrong, err := VrfKeyFromCacheBytes(bytes32(9), root, cache[:len(cache)-1]); err == nil {
		wrong.Close()
		t.Fatal("a truncated VRF cache must be rejected")
	}
	if wrong, err := VrfKeyFromCacheBytes(bytes32(9), [40]byte{}, cache); err == nil {
		wrong.Close()
		t.Fatal("a VRF cache must be rejected under another root")
	}
}

// The known answer's leaf index needs four bytes and has bit 31 set.
func TestAggregateAFourByteLeafIndex(t *testing.T) {
	const leaf uint32 = 0xA5C37E19
	signed := bytes40(0x44)
	key, err := XmssSecretKeyFromSeedPruned(bytes32(5), leaf, leaf)
	if err != nil {
		t.Fatal(err)
	}
	defer key.Close()
	publicKey := mustXmssPublicKey(t, key)
	signature, err := key.Sign(signed, leaf)
	if err != nil {
		t.Fatal(err)
	}

	aggregate, err := AggregateSignatures(nil, []XmssSignedMessage{{publicKey, signed, signature}}, nil)
	if err != nil {
		t.Fatal(err)
	}
	aggregate.Close()
	// The leaf index is the signature's first four bytes, big-endian: one more is refused.
	if !bytes.Equal(signature[0:4], []byte{0xA5, 0xC3, 0x7E, 0x19}) {
		t.Fatalf("leanXMSS signature starts with %x, want the leaf index 0xA5C37E19 big-endian", signature[0:4])
	}
	moved := signature
	moved[3]++
	refused, err := AggregateSignatures(nil, []XmssSignedMessage{{publicKey, signed, moved}}, nil)
	if err == nil {
		refused.Close()
		t.Fatal("aggregation accepted a signature at the wrong leaf index")
	}
	if err.Error() != "leanpq: leanXMSS input 0 (leaf index 2781052442) does not verify" {
		t.Fatalf("aggregation refused the wrong leaf index with %q", err)
	}
}

func TestAggregateRecursively(t *testing.T) {
	first := bytes40(0x11)
	second := bytes40(0x22)
	xmssKey := mustXmssKey(t, bytes32(5))
	xmssPublicKey := mustXmssPublicKey(t, xmssKey)
	sphincsKey := mustSphincsKey(t, bytes32(6))
	sphincsPublicKey := mustSphincsPublicKey(t, sphincsKey)

	firstXmss, err := xmssKey.Sign(first, 0)
	if err != nil {
		t.Fatal(err)
	}
	left, err := AggregateSignatures(nil, []XmssSignedMessage{{xmssPublicKey, first, firstXmss}}, nil)
	if err != nil {
		t.Fatal(err)
	}
	defer left.Close()

	sphincsSignature, err := sphincsKey.Sign(first)
	if err != nil {
		t.Fatal(err)
	}
	right, err := AggregateSignatures(nil, nil, []SphincsSignedMessage{{sphincsPublicKey, first, sphincsSignature}})
	if err != nil {
		t.Fatal(err)
	}
	defer right.Close()

	secondXmss, err := xmssKey.Sign(second, 1)
	if err != nil {
		t.Fatal(err)
	}
	root, err := AggregateSignatures(
		[]*Aggregate{left, right}, []XmssSignedMessage{{xmssPublicKey, second, secondXmss}}, nil,
	)
	if err != nil {
		t.Fatal(err)
	}
	defer root.Close()

	encoded, err := root.Bytes()
	if err != nil {
		t.Fatal(err)
	}
	expectedXmss := []Claim{{xmssPublicKey, first}, {xmssPublicKey, second}}
	expectedSphincs := []Claim{{sphincsPublicKey, first}}
	rootXmss, err := root.XmssClaims()
	if err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(rootXmss, expectedXmss) {
		t.Fatalf("root leanXMSS claims = %x, want %x", rootXmss, expectedXmss)
	}

	// The receiver rebuilds the claims in any order; a repeated claim counts once.
	received, err := AggregateFromBytes(
		encoded, []Claim{{xmssPublicKey, second}, {xmssPublicKey, first}, {xmssPublicKey, second}}, expectedSphincs,
	)
	if err != nil {
		t.Fatal(err)
	}
	defer received.Close()
	xmssClaims, err := received.XmssClaims()
	if err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(xmssClaims, expectedXmss) {
		t.Fatalf("leanXMSS claims = %x, want %x", xmssClaims, expectedXmss)
	}
	sphincsClaims, err := received.SphincsClaims()
	if err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(sphincsClaims, expectedSphincs) {
		t.Fatalf("leanSPHINCS claims = %x, want %x", sphincsClaims, expectedSphincs)
	}

	reencoded, err := received.Bytes()
	if err != nil {
		t.Fatal(err)
	}
	roundTrip, err := AggregateFromBytes(reencoded, xmssClaims, sphincsClaims)
	if err != nil {
		t.Fatalf("an aggregate must decode against its own claims: %v", err)
	}

	// Copies share one aggregate: a call taking both locks it once, and closing one closes both.
	copied := *roundTrip
	_, release, err := acquireAggregates([]*Aggregate{roundTrip, &copied})
	if err != nil {
		t.Fatal(err)
	}
	release()
	roundTrip.Close()
	if _, err := copied.Bytes(); err == nil || err.Error() != errClosed("aggregate").Error() {
		t.Fatalf("a copy of a closed aggregate must report it closed, got %v", err)
	}
	copied.Close()

	// Re-aggregating the root can keep only some of its claims, each one it covers.
	only, err := AggregateSignaturesOnly([]*Aggregate{root}, nil, nil, expectedXmss[:1], nil)
	if err != nil {
		t.Fatal(err)
	}
	defer only.Close()
	onlyXmss, err := only.XmssClaims()
	if err != nil {
		t.Fatal(err)
	}
	onlySphincs, err := only.SphincsClaims()
	if err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(onlyXmss, expectedXmss[:1]) || len(onlySphincs) != 0 {
		t.Fatalf("claims = %x and %x, want %x and none", onlyXmss, onlySphincs, expectedXmss[:1])
	}
	if wrong, err := AggregateSignaturesOnly([]*Aggregate{root}, nil, nil, []Claim{{xmssPublicKey, bytes40(0x33)}}, nil); err == nil || !strings.Contains(err.Error(), "not covered by the inputs") {
		wrong.Close()
		t.Fatalf("a claim the inputs do not cover must be rejected, got %v", err)
	}

	wrongClaims := []struct {
		name    string
		xmss    []Claim
		sphincs []Claim
	}{
		{"one leanXMSS claim short", expectedXmss[:1], expectedSphincs},
		{"no leanSPHINCS claim", expectedXmss, nil},
		{"another leanXMSS message", []Claim{{xmssPublicKey, first}, {xmssPublicKey, bytes40(0x33)}}, expectedSphincs},
		{"an extra leanSPHINCS claim", expectedXmss, []Claim{{sphincsPublicKey, first}, {sphincsPublicKey, second}}},
		{"claims of the wrong scheme", expectedSphincs, expectedXmss},
	}
	for _, claims := range wrongClaims {
		if wrong, err := AggregateFromBytes(encoded, claims.xmss, claims.sphincs); err == nil {
			wrong.Close()
			t.Fatalf("the proof must be rejected against %s", claims.name)
		}
	}

	truncated := encoded[:len(encoded)-1]
	if wrong, err := AggregateFromBytes(truncated, expectedXmss, expectedSphincs); err == nil {
		wrong.Close()
		t.Fatal("truncated aggregate bytes must be rejected")
	}
	tampered := append([]byte(nil), encoded...)
	tampered[len(tampered)/2] ^= 1
	if wrong, err := AggregateFromBytes(tampered, expectedXmss, expectedSphincs); err == nil {
		wrong.Close()
		t.Fatal("tampered aggregate bytes must be rejected")
	}
	if wrong, err := AggregateFromBytes(nil, expectedXmss, expectedSphincs); err == nil {
		wrong.Close()
		t.Fatal("empty aggregate bytes must be rejected")
	}
}

func TestRejectsEmptyAggregation(t *testing.T) {
	if aggregate, err := AggregateSignatures(nil, nil, nil); err == nil {
		aggregate.Close()
		t.Fatal("an aggregation of nothing must fail")
	}
}

func TestProtocolVersion(t *testing.T) {
	if ProtocolVersion() < 1 {
		t.Fatal("the protocol version starts at 1")
	}
}

func TestWarmsMemory(t *testing.T) {
	if err := WarmMemory(1 << 20); err != nil {
		t.Fatal(err)
	}
	if err := WarmMemory(-1); err == nil {
		t.Fatal("WarmMemory must reject a negative size")
	}
	// Warming does nothing on Windows.
	if runtime.GOOS != "windows" {
		err := WarmMemory(math.MaxInt)
		if err == nil || !strings.Contains(err.Error(), "cannot allocate") {
			t.Fatalf("WarmMemory must fail to allocate math.MaxInt bytes, got %v", err)
		}
	}
}

func TestSetupKeepsItsThreadCount(t *testing.T) {
	if err := Setup(0); err != nil {
		t.Fatal(err)
	}
	SetLowMemory(false)
	if err := Setup(0); err != nil {
		t.Fatalf("Setup must accept the running thread count again: %v", err)
	}
	if err := Setup(1); err == nil {
		t.Fatal("Setup must reject another thread count once the prover runs")
	}
}

func TestConcurrentNativeErrors(t *testing.T) {
	// Ensure at least 2 OS threads for concurrent testing.
	if old := runtime.GOMAXPROCS(0); old < 2 {
		runtime.GOMAXPROCS(2)
		defer runtime.GOMAXPROCS(old)
	}

	var workers sync.WaitGroup
	start := make(chan struct{})
	for range 4 * runtime.NumCPU() {
		workers.Add(1)
		go func() {
			defer workers.Done()
			<-start
			for range 10000 {
				key, err := XmssSecretKeyFromBytes([]byte{1})
				key.Close()
				if want := "leanpq: leanXMSS secret key must be 32 bytes, got 1"; err == nil || err.Error() != want {
					t.Errorf("XmssSecretKeyFromBytes error = %v, want %q", err, want)
					return
				}
				aggregate, err := AggregateFromBytes([]byte{1, 2, 3}, nil, nil)
				aggregate.Close()
				if want := "leanpq: malformed aggregate: the bytes are not a leanVM aggregate proof"; err == nil || err.Error() != want {
					t.Errorf("AggregateFromBytes error = %v, want %q", err, want)
					return
				}
			}
		}()
	}
	close(start)
	workers.Wait()
}

// mustXmssKey returns the key of seed pruned to the leaf indices 0 to 15: the whole tree is too slow.
func mustXmssKey(t *testing.T, seed [32]byte) *XmssSecretKey {
	t.Helper()
	key, err := XmssSecretKeyFromSeedPruned(seed, 0, 15)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(key.Close)
	return key
}

func mustSphincsKey(t *testing.T, seed [32]byte) *SphincsSecretKey {
	t.Helper()
	key, err := SphincsSecretKeyFromSeed(seed)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(key.Close)
	return key
}

func mustXmssPublicKey(t *testing.T, key *XmssSecretKey) [40]byte {
	t.Helper()
	publicKey, err := key.PublicKey()
	if err != nil {
		t.Fatal(err)
	}
	return publicKey
}

func mustSphincsPublicKey(t *testing.T, key *SphincsSecretKey) [40]byte {
	t.Helper()
	publicKey, err := key.PublicKey()
	if err != nil {
		t.Fatal(err)
	}
	return publicKey
}

func bytes32(value byte) [32]byte {
	var result [32]byte
	for index := range result {
		result[index] = value
	}
	return result
}

func bytes40(value byte) [40]byte {
	var result [40]byte
	for index := range result {
		result[index] = value
	}
	return result
}
