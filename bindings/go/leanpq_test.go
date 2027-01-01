package leanpq

import (
	"bytes"
	"encoding/hex"
	"fmt"
	"math"
	"reflect"
	"runtime"
	"strings"
	"sync"
	"testing"
)

// testLogInvRate is the logInvRate of most proofs here.
const testLogInvRate = 2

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
	// Check the exact message: a caught panic is an error too. It also shows that a leaf index with bit 31 set
	// arrives unchanged.
	for _, outside := range []uint32{16, math.MaxUint32} {
		want := fmt.Sprintf("leanpq: leanXMSS leaf index %d is outside the key's range", outside)
		if _, err := xmssKey.Sign(message, outside); err == nil || err.Error() != want {
			t.Fatalf("a leanXMSS key must not sign outside its range: %v", err)
		}
	}
	if _, err := XmssSecretKeyFromSeedPruned(bytes32(1), 33); err == nil || err.Error() != "leanpq: leanXMSS pruning b = 33 is above 32" {
		t.Fatalf("a leanXMSS pruning above 32 must be rejected: %v", err)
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

func TestSecretKeysRoundTripThroughBytes(t *testing.T) {
	message := bytes40(7)

	xmssKey := mustXmssKey(t, bytes32(3))
	encoded, err := xmssKey.Bytes()
	if err != nil {
		t.Fatal(err)
	}
	restoredXmss, err := XmssSecretKeyFromSeedPruned([32]byte(encoded), 4)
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
	// A 31-byte secret key is refused before any hashing (32 bytes would build the full key).
	if _, err := XmssSecretKeyFromBytes(make([]byte, 31)); err == nil || err.Error() != "leanpq: leanXMSS secret key must be 32 bytes, got 31" {
		t.Fatalf("a 31-byte leanXMSS secret key must be rejected: %v", err)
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
	var committed *LeanpcsCommitted
	var blobs *BlobMatrix
	message := bytes40(0x42)
	calls := map[string]func() error{
		"XmssSecretKey.Bytes":      func() error { _, err := xmssKey.Bytes(); return err },
		"XmssSecretKey.CacheBytes": func() error { _, err := xmssKey.CacheBytes(); return err },
		"XmssSecretKey.PublicKey":  func() error { _, err := xmssKey.PublicKey(); return err },
		"XmssSecretKey.LeafIndices": func() error {
			_, _, err := xmssKey.LeafIndices()
			return err
		},
		"XmssSecretKey.Sign":          func() error { _, err := xmssKey.Sign(message, 0); return err },
		"SphincsSecretKey.Bytes":      func() error { _, err := sphincsKey.Bytes(); return err },
		"SphincsSecretKey.PublicKey":  func() error { _, err := sphincsKey.PublicKey(); return err },
		"SphincsSecretKey.Sign":       func() error { _, err := sphincsKey.Sign(message); return err },
		"VrfKey.CacheBytes":           func() error { _, err := vrfKey.CacheBytes(); return err },
		"VrfKey.Root":                 func() error { _, err := vrfKey.Root(); return err },
		"VrfKey.Proof":                func() error { _, err := vrfKey.Proof(0); return err },
		"Aggregate.Bytes":             func() error { _, err := aggregate.Bytes(); return err },
		"Aggregate.LeanpcsStatements": func() error { _, err := aggregate.LeanpcsStatements(); return err },
		"Aggregate.DaCommitment":      func() error { _, err := aggregate.DaCommitment(); return err },
		"LeanpcsCommitted.Commitment": func() error { _, err := committed.Commitment(); return err },
		"LeanpcsCommitted.Open":       func() error { _, _, err := committed.Open(nil); return err },
		"BlobMatrix.Commitment":       func() error { _, err := blobs.Commitment(); return err },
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
	committed.Close()
	blobs.Close()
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

// The last leaf index of a key pruned at 3.
func TestAggregateAtTheLastLeafIndexOfAPrunedKey(t *testing.T) {
	const leaf uint32 = 7
	signed := bytes40(0x44)
	key, err := XmssSecretKeyFromSeedPruned(bytes32(5), 3)
	if err != nil {
		t.Fatal(err)
	}
	defer key.Close()
	publicKey := mustXmssPublicKey(t, key)
	signature, err := key.Sign(signed, leaf)
	if err != nil {
		t.Fatal(err)
	}

	aggregate, err := AggregateSignatures(nil, []XmssSignedMessage{{publicKey, signed, signature}}, nil, nil, nil, testLogInvRate)
	if err != nil {
		t.Fatal(err)
	}
	aggregate.Close()
	// The leaf index is the signature's first four bytes, big-endian: one more is refused.
	if !bytes.Equal(signature[0:4], []byte{0, 0, 0, 7}) {
		t.Fatalf("leanXMSS signature starts with %x, want the leaf index 7 big-endian", signature[0:4])
	}
	moved := signature
	moved[3]++
	refused, err := AggregateSignatures(nil, []XmssSignedMessage{{publicKey, signed, moved}}, nil, nil, nil, testLogInvRate)
	if err == nil {
		refused.Close()
		t.Fatal("aggregation accepted a signature at the wrong leaf index")
	}
	if err.Error() != "leanpq: leanXMSS input 0 (leaf index 8) does not verify" {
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
	left, err := AggregateSignatures(nil, []XmssSignedMessage{{xmssPublicKey, first, firstXmss}}, nil, nil, nil, testLogInvRate)
	if err != nil {
		t.Fatal(err)
	}
	defer left.Close()

	sphincsSignature, err := sphincsKey.Sign(first)
	if err != nil {
		t.Fatal(err)
	}
	right, err := AggregateSignatures(nil, nil, []SphincsSignedMessage{{sphincsPublicKey, first, sphincsSignature}}, nil, nil, MinLogInvRate)
	if err != nil {
		t.Fatal(err)
	}
	defer right.Close()

	secondXmss, err := xmssKey.Sign(second, 1)
	if err != nil {
		t.Fatal(err)
	}
	root, err := AggregateSignatures(
		[]*Aggregate{left, right}, []XmssSignedMessage{{xmssPublicKey, second, secondXmss}}, nil, nil,
		nil, MaxLogInvRate,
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
		encoded, []Claim{{xmssPublicKey, second}, {xmssPublicKey, first}, {xmssPublicKey, second}}, expectedSphincs, nil,
		nil,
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
	roundTrip, err := AggregateFromBytes(reencoded, xmssClaims, sphincsClaims, nil, nil)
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
	only, err := AggregateSignaturesOnly([]*Aggregate{root}, nil, nil, expectedXmss[:1], nil, nil, nil, nil, nil, testLogInvRate)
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
	if wrong, err := AggregateSignaturesOnly([]*Aggregate{root}, nil, nil, []Claim{{xmssPublicKey, bytes40(0x33)}}, nil, nil, nil, nil, nil, testLogInvRate); err == nil || !strings.Contains(err.Error(), "not covered by the inputs") {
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
		if wrong, err := AggregateFromBytes(encoded, claims.xmss, claims.sphincs, nil, nil); err == nil {
			wrong.Close()
			t.Fatalf("the proof must be rejected against %s", claims.name)
		}
	}

	truncated := encoded[:len(encoded)-1]
	if wrong, err := AggregateFromBytes(truncated, expectedXmss, expectedSphincs, nil, nil); err == nil {
		wrong.Close()
		t.Fatal("truncated aggregate bytes must be rejected")
	}
	tampered := append([]byte(nil), encoded...)
	tampered[len(tampered)/2] ^= 1
	if wrong, err := AggregateFromBytes(tampered, expectedXmss, expectedSphincs, nil, nil); err == nil {
		wrong.Close()
		t.Fatal("tampered aggregate bytes must be rejected")
	}
	if wrong, err := AggregateFromBytes(nil, expectedXmss, expectedSphincs, nil, nil); err == nil {
		wrong.Close()
		t.Fatal("empty aggregate bytes must be rejected")
	}
}

func TestAggregateRefusesARateOutOfRange(t *testing.T) {
	for _, logInvRate := range []uint32{MinLogInvRate - 1, MaxLogInvRate + 1} {
		want := fmt.Sprintf("leanpq: log_inv_rate takes 1 to 4, got %d", logInvRate)
		if refused, err := AggregateSignatures(nil, nil, nil, nil, nil, logInvRate); err == nil || err.Error() != want {
			if refused != nil {
				refused.Close()
			}
			t.Fatalf("log_inv_rate %d: err = %v, want %q", logInvRate, err, want)
		}
		if refused, err := AggregateSignaturesOnly(nil, nil, nil, nil, nil, nil, nil, nil, nil, logInvRate); err == nil || err.Error() != want {
			if refused != nil {
				refused.Close()
			}
			t.Fatalf("log_inv_rate %d, only: err = %v, want %q", logInvRate, err, want)
		}
	}
}

func TestAggregatesNoInput(t *testing.T) {
	aggregate, err := AggregateSignatures(nil, nil, nil, nil, nil, testLogInvRate)
	if err != nil {
		t.Fatal(err)
	}
	defer aggregate.Close()
	xmssClaims, err := aggregate.XmssClaims()
	if err != nil {
		t.Fatal(err)
	}
	sphincsClaims, err := aggregate.SphincsClaims()
	if err != nil {
		t.Fatal(err)
	}
	if len(xmssClaims) != 0 || len(sphincsClaims) != 0 {
		t.Fatalf("claims = %x and %x, want none", xmssClaims, sphincsClaims)
	}
	encoded, err := aggregate.Bytes()
	if err != nil {
		t.Fatal(err)
	}
	received, err := AggregateFromBytes(encoded, nil, nil, nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	received.Close()
}

// A leaf over one blob carries its commitment, and a parent without blobs carries the child's.
func TestAggregatesBlobsAndCarriesTheirCommitment(t *testing.T) {
	blobs, err := NewBlobMatrix([][]byte{bytes.Repeat([]byte{1}, BlobLen)})
	if err != nil {
		t.Fatal(err)
	}
	defer blobs.Close()
	commitment, err := blobs.Commitment()
	if err != nil {
		t.Fatal(err)
	}
	leaf, err := AggregateSignatures(nil, nil, nil, nil, blobs, testLogInvRate)
	if err != nil {
		t.Fatal(err)
	}
	defer leaf.Close()
	wantDaCommitment(t, leaf, &commitment)
	encoded, err := leaf.Bytes()
	if err != nil {
		t.Fatal(err)
	}
	received, err := AggregateFromBytes(encoded, nil, nil, nil, &commitment)
	if err != nil {
		t.Fatal(err)
	}
	received.Close()
	if wrong, err := AggregateFromBytes(encoded, nil, nil, nil, nil); err == nil {
		wrong.Close()
		t.Fatal("the proof must be rejected without its DA commitment")
	}
	parent, err := AggregateSignatures([]*Aggregate{leaf}, nil, nil, nil, nil, testLogInvRate)
	if err != nil {
		t.Fatal(err)
	}
	defer parent.Close()
	wantDaCommitment(t, parent, &commitment)

	exact, err := AggregateSignaturesOnly(nil, nil, nil, nil, nil, nil, nil, blobs, &commitment, testLogInvRate)
	if err != nil {
		t.Fatal(err)
	}
	defer exact.Close()
	wantDaCommitment(t, exact, &commitment)

	// AggregateSignaturesOnly may drop the commitment, and refuses one that no input carries.
	only, err := AggregateSignaturesOnly([]*Aggregate{leaf}, nil, nil, nil, nil, nil, nil, nil, nil, testLogInvRate)
	if err != nil {
		t.Fatal(err)
	}
	defer only.Close()
	wantDaCommitment(t, only, nil)
	other := commitment
	other[0] ^= 1
	wrong, err := AggregateSignaturesOnly([]*Aggregate{leaf}, nil, nil, nil, nil, nil, nil, nil, &other, testLogInvRate)
	wrong.Close()
	if err == nil || !strings.Contains(err.Error(), "not a child's") {
		t.Fatalf("a DA commitment no input carries must be rejected, got %v", err)
	}
}

func TestCommitsToBlobsAsPinned(t *testing.T) {
	data := make([][]byte, 2)
	for k := range data {
		data[k] = make([]byte, BlobLen)
		for j := range data[k] {
			data[k][j] = byte(j + 97*k)
		}
	}
	blobs, err := NewBlobMatrix(data)
	if err != nil {
		t.Fatal(err)
	}
	defer blobs.Close()
	commitment, err := blobs.Commitment()
	if err != nil {
		t.Fatal(err)
	}
	const want = "8683e0c14038bbb3b6f4e852a43fd3d900ce02394c1579db80ece8ab2a905ea49209cda93dedce45"
	if got := hex.EncodeToString(commitment[:]); got != want {
		t.Fatalf("DA commitment = %s, want %s", got, want)
	}
}

func TestAClosedBlobMatrixFails(t *testing.T) {
	blobs, err := NewBlobMatrix([][]byte{make([]byte, BlobLen)})
	if err != nil {
		t.Fatal(err)
	}
	copied := *blobs
	blobs.Close()

	_, commitmentErr := copied.Commitment()
	aggregate, aggregateErr := AggregateSignatures(nil, nil, nil, nil, &copied, testLogInvRate)
	aggregate.Close()
	for _, err := range []error{commitmentErr, aggregateErr} {
		if err == nil || err.Error() != errClosed("blob matrix").Error() {
			t.Errorf("a copy of a closed blob matrix must report it closed, got %v", err)
		}
	}
	copied.Close()
}

func TestRefusesABlobMatrixOfNoBlobTooManyOrAWrongLength(t *testing.T) {
	tooMany := make([][]byte, MaxBlobs+1)
	for i := range tooMany {
		tooMany[i] = make([]byte, BlobLen)
	}
	for _, check := range []struct {
		blobs [][]byte
		want  string
	}{
		{nil, "leanpq: a blob matrix takes 1 to 32 blobs, got 0"},
		{tooMany, "leanpq: a blob matrix takes 1 to 32 blobs, got 33"},
		{[][]byte{make([]byte, BlobLen-1)}, "leanpq: blob must be 131072 bytes, got 131071"},
	} {
		refused, err := NewBlobMatrix(check.blobs)
		refused.Close()
		if err == nil || err.Error() != check.want {
			t.Fatalf("error = %v, want %q", err, check.want)
		}
	}
}

func wantDaCommitment(t *testing.T, aggregate *Aggregate, want *[40]byte) {
	t.Helper()
	commitment, err := aggregate.DaCommitment()
	if err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(commitment, want) {
		t.Fatalf("DA commitment = %x, want %x", commitment, want)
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
				aggregate, err := AggregateFromBytes([]byte{1, 2, 3}, nil, nil, nil, nil)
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

// mustXmssKey returns the key of seed pruned at 4 (leaf indices 0 to 15): the full key is too slow.
func mustXmssKey(t *testing.T, seed [32]byte) *XmssSecretKey {
	t.Helper()
	key, err := XmssSecretKeyFromSeedPruned(seed, 4)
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
