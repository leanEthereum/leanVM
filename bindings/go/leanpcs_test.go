//go:build cgo

package leanpq

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"reflect"
	"strings"
	"sync"
	"testing"
)

// The vectors are pinned across the bindings.
var leanpcsVectors = []struct {
	seed               uint64
	commitment         string
	value              string
	openingProofLen    int
	openingProofSHA256 string
}{
	{
		1,
		"8ef755bb2e6a02a3dc65013b7588359d188752d2a3544619ebf65a0e3b8a3134f2b4bfa4b44751d4073fcdbea74eb845932446d08277f67808023d1fec75c11f",
		"0019894023964876000d628cda7e47f100802d6ed580eaaa",
		233792,
		"396cc3cd69766df29ca0f1d3649383c458a24d2352c6753c4fee85aaf2d97185",
	},
	{
		2,
		"a7aa20bb59d24b4c116f2cb42c6233d2bf91ac0ce49932b8a7f929c15ab424ac974465764aa57116c16d436431a78fe22d79db0430af129d036fc7d6671eaa1d",
		"02d532bf6ba0c98e015825711195464303a11f9f6b027d42",
		225248,
		"6032e197f0ac0c906615fbfb6174dc6b5dfb40e0b2ff24692f420eff09c54ad3",
	},
}

const (
	leanpcsS12 = "17b3d23d42577e94ab46fbd369b404ffc31fda215775c03e65c45c32746903f376ac311c5bb731ca"
	leanpcsS21 = "14aa0b7bae2757529b918bb1283ac41be61bd922cdce8180be2e9b98e46e366b969ea2c754e3deab"
	leanpcsS1  = "d82410967bb75a5b90e89c2269cc0daca649bdccaa5f4c14cb976ddb065902220513383ba6f78ad1"
	leanpcsS11 = "353ed062e5e24d31a6b3e2817bdd4042c458ce6c23dc0d7a2f6f5cdd9053c58a1035f00b0b3fa877"
)

const leanpcsMalformed = "leanpq: malformed leanPCS claim: the bytes are not a version 1 claim on 2^16 to 2^32 words"

// leanpcsOpenedClaims opens both vectors' commitments, once for all the tests.
var leanpcsOpenedClaims = sync.OnceValues(func() (opened [2]LeanpcsOpenedClaim, err error) {
	for i, vector := range leanpcsVectors {
		committed, err := LeanpcsCommit(leanpcsWords(vector.seed))
		if err != nil {
			return opened, err
		}
		defer committed.Close()
		if opened[i].Claim, opened[i].OpeningProof, err = committed.Open(leanpcsPoint(vector.seed)); err != nil {
			return opened, err
		}
	}
	return opened, nil
})

func TestLeanpcsVectors(t *testing.T) {
	opened := mustLeanpcsOpenedClaims(t)
	for i, vector := range leanpcsVectors {
		committed := mustLeanpcsCommit(t, leanpcsWords(vector.seed))
		commitment, err := committed.Commitment()
		if err != nil {
			t.Fatal(err)
		}
		if got := hex.EncodeToString(commitment[:]); got != vector.commitment {
			t.Fatalf("commitment %d = %s, want %s", vector.seed, got, vector.commitment)
		}
		claim, openingProof := opened[i].Claim, opened[i].OpeningProof
		want := append([]byte{1, 16}, commitment[:]...)
		want = append(want, leanpcsPoint(vector.seed)...)
		want = append(want, unhex(t, vector.value)...)
		if !bytes.Equal(claim, want) {
			t.Fatalf("claim %d = %x, want %x", vector.seed, claim, want)
		}
		if len(openingProof) != vector.openingProofLen {
			t.Fatalf("opening proof %d has %d bytes, want %d", vector.seed, len(openingProof), vector.openingProofLen)
		}
		if sum := sha256.Sum256(openingProof); hex.EncodeToString(sum[:]) != vector.openingProofSHA256 {
			t.Fatalf("opening proof %d has SHA-256 %x, want %s", vector.seed, sum, vector.openingProofSHA256)
		}
		if err := LeanpcsVerify(claim, openingProof); err != nil {
			t.Fatalf("opening proof %d must verify: %v", vector.seed, err)
		}
	}
	c1, c2 := opened[0].Claim, opened[1].Claim

	s12, s21, s1, s11 := mustLeanpcsStatement(t, c1, c2), mustLeanpcsStatement(t, c2, c1), mustLeanpcsStatement(t, c1), mustLeanpcsStatement(t, c1, c1)
	for _, check := range []struct {
		statement [40]byte
		want      string
	}{{s12, leanpcsS12}, {s21, leanpcsS21}, {s1, leanpcsS1}, {s11, leanpcsS11}} {
		if got := hex.EncodeToString(check.statement[:]); got != check.want {
			t.Fatalf("statement = %s, want %s", got, check.want)
		}
	}
}

func TestLeanpcsRejectsBadInput(t *testing.T) {
	opened := mustLeanpcsOpenedClaims(t)
	c1, c2, o1, o2 := opened[0].Claim, opened[1].Claim, opened[0].OpeningProof, opened[1].OpeningProof

	for _, count := range []int{1<<16 - 1, 1 << 15, 3 << 15, 0} {
		refused, err := LeanpcsCommit(make([]uint64, count))
		refused.Close()
		wantLeanpcsError(t, err, fmt.Sprintf("leanpq: leanPCS commits to 2^n words with 16 <= n <= 32, got %d words", count))
	}
	committed := mustLeanpcsCommit(t, leanpcsWords(1))
	point := leanpcsPoint(1)
	for _, length := range []int{383, 24 * 15} {
		_, _, err := committed.Open(point[:length])
		wantLeanpcsError(t, err, fmt.Sprintf("leanpq: leanPCS point must be 384 bytes, got %d", length))
	}
	if claim, _, err := committed.Open(point); err != nil || !bytes.Equal(claim, c1) {
		t.Fatalf("a refused point must leave the commitment to open: %v", err)
	}
	_, _, err := committed.Open(point)
	wantLeanpcsError(t, err, "leanpq: this leanPCS commitment is already opened")
	if commitment, err := committed.Commitment(); err != nil || hex.EncodeToString(commitment[:]) != leanpcsVectors[0].commitment {
		t.Fatalf("an opened commitment must keep its bytes: %v", err)
	}
	copied := *committed
	committed.Close()
	_, err = copied.Commitment()
	wantLeanpcsError(t, err, errClosed("leanPCS commitment").Error())
	copied.Close()

	tampered := bytes.Clone(o1)
	tampered[len(tampered)-1] ^= 1
	for _, check := range [][2][]byte{{c1, tampered}, {c1, o2}, {c2, o1}, {c1, nil}} {
		wantLeanpcsError(t, LeanpcsVerify(check[0], check[1]), "leanpq: leanPCS opening proof does not verify")
	}
	version, variables := bytes.Clone(c1), bytes.Clone(c1)
	version[0], variables[1] = 2, 15
	for _, malformed := range [][]byte{c1[:len(c1)-1], version, variables, nil} {
		wantLeanpcsError(t, LeanpcsVerify(malformed, o1), leanpcsMalformed)
		_, err := LeanpcsStatement([][]byte{malformed})
		wantLeanpcsError(t, err, leanpcsMalformed)
	}
	for _, count := range []int{0, 256} {
		_, err := LeanpcsStatement(repeat(c1, count))
		wantLeanpcsError(t, err, fmt.Sprintf("leanpq: a leanPCS statement takes 1 to 255 claims, got %d", count))
	}
	hash, err := LeanpcsClaimHash(c1)
	if err != nil {
		t.Fatal(err)
	}
	hashes := make([][40]byte, LeanpcsMaxClaimsPerStatement)
	for i := range hashes {
		hashes[i] = hash
	}
	statement, err := LeanpcsStatementOfHashes(hashes)
	if err != nil {
		t.Fatal(err)
	}
	if want := mustLeanpcsStatement(t, repeat(c1, LeanpcsMaxClaimsPerStatement)...); statement != want {
		t.Fatalf("statement of hashes = %x, want %x", statement, want)
	}
}

func TestLeanpcsAggregates(t *testing.T) {
	opened := mustLeanpcsOpenedClaims(t)
	first, second := opened[0], opened[1]
	c1, c2 := first.Claim, second.Claim
	s12, s21, s1 := mustLeanpcsStatement(t, c1, c2), mustLeanpcsStatement(t, c2, c1), mustLeanpcsStatement(t, c1)
	leaf, err := AggregateSignatures(nil, nil, nil, []LeanpcsOpenedClaim{first, second}, nil)
	if err != nil {
		t.Fatal(err)
	}
	defer leaf.Close()
	wantStatements(t, leaf, s12)
	wantNoClaims(t, leaf)
	encoded, err := leaf.Bytes()
	if err != nil {
		t.Fatal(err)
	}
	for _, statements := range [][][40]byte{{s12}, {s12, s12}} {
		received, err := AggregateFromBytes(encoded, nil, nil, statements)
		if err != nil {
			t.Fatal(err)
		}
		wantStatements(t, received, s12)
		received.Close()
	}
	for _, statements := range [][][40]byte{nil, {s21}, {s12, s1}} {
		wrong, err := AggregateFromBytes(encoded, nil, nil, statements)
		wrong.Close()
		if err == nil || !strings.Contains(err.Error(), "does not prove the given claims") {
			t.Fatalf("statements %x must be rejected, got %v", statements, err)
		}
	}

	// With a signature and a child.
	message := bytes40(0x42)
	key := mustXmssKey(t, bytes32(1))
	publicKey := mustXmssPublicKey(t, key)
	signature, err := key.Sign(message, 3)
	if err != nil {
		t.Fatal(err)
	}
	mixed, err := AggregateSignatures(
		[]*Aggregate{leaf}, []XmssSignedMessage{{publicKey, message, signature}}, nil, []LeanpcsOpenedClaim{first}, nil,
	)
	if err != nil {
		t.Fatal(err)
	}
	defer mixed.Close()
	wantStatements(t, mixed, s12, s1)
	xmssClaims, err := mixed.XmssClaims()
	if err != nil {
		t.Fatal(err)
	}
	if want := []Claim{{publicKey, message}}; !reflect.DeepEqual(xmssClaims, want) {
		t.Fatalf("leanXMSS claims = %x, want %x", xmssClaims, want)
	}
	encoded, err = mixed.Bytes()
	if err != nil {
		t.Fatal(err)
	}
	received, err := AggregateFromBytes(encoded, xmssClaims, nil, [][40]byte{s1, s12})
	if err != nil {
		t.Fatal(err)
	}
	received.Close()

	kept, err := AggregateSignaturesOnly([]*Aggregate{mixed}, nil, nil, nil, nil, nil, nil, [][40]byte{s1, s1})
	if err != nil {
		t.Fatal(err)
	}
	defer kept.Close()
	wantStatements(t, kept, s1)
	wantNoClaims(t, kept)
	encoded, err = kept.Bytes()
	if err != nil {
		t.Fatal(err)
	}
	received, err = AggregateFromBytes(encoded, nil, nil, [][40]byte{s1})
	if err != nil {
		t.Fatal(err)
	}
	received.Close()
	wrong, err := AggregateSignaturesOnly([]*Aggregate{leaf}, nil, nil, nil, nil, nil, nil, [][40]byte{s1})
	wrong.Close()
	if err == nil || !strings.Contains(err.Error(), "not covered by the inputs") {
		t.Fatalf("a statement the inputs do not cover must be rejected, got %v", err)
	}
}

func TestLeanpcsMergesStatements(t *testing.T) {
	opened := mustLeanpcsOpenedClaims(t)
	first, second := opened[0], opened[1]
	var hashes [2][40]byte
	for i, claim := range [][]byte{first.Claim, second.Claim} {
		hash, err := LeanpcsClaimHash(claim)
		if err != nil {
			t.Fatal(err)
		}
		hashes[i] = hash
	}
	h1, h2 := hashes[:1], hashes[1:]
	s1 := mustLeanpcsStatement(t, first.Claim)
	s11 := mustLeanpcsStatement(t, first.Claim, first.Claim)
	child, err := AggregateSignatures(nil, nil, nil, []LeanpcsOpenedClaim{first}, nil)
	if err != nil {
		t.Fatal(err)
	}
	defer child.Close()

	// One statement merged with itself, beside the child's.
	merged, err := AggregateSignatures([]*Aggregate{child}, nil, nil, nil, &LeanpcsMerge{First: h1, Second: h1})
	if err != nil {
		t.Fatal(err)
	}
	defer merged.Close()
	wantStatements(t, merged, s11, s1)

	for _, check := range []struct {
		merge LeanpcsMerge
		want  string
	}{
		{LeanpcsMerge{}, "at most 255 claims together"},
		{LeanpcsMerge{First: h1}, "at most 255 claims together"},
		{LeanpcsMerge{First: h1, Second: h2}, "a merged leanPCS statement is not a child's"},
	} {
		refused, err := AggregateSignatures([]*Aggregate{child}, nil, nil, nil, &check.merge)
		refused.Close()
		if err == nil || !strings.Contains(err.Error(), check.want) {
			t.Fatalf("error = %v, want %q", err, check.want)
		}
	}
}

// Raw opening proofs are verified, and the limit refused, before any proving.
func TestLeanpcsAggregationRefusesBadOpeningProofs(t *testing.T) {
	opened := mustLeanpcsOpenedClaims(t)
	first, second := opened[0], opened[1]
	tampered := bytes.Clone(second.OpeningProof)
	tampered[len(tampered)-1] ^= 1

	seventeen := make([]LeanpcsOpenedClaim, 17)
	for i := range seventeen {
		seventeen[i] = first
	}
	for _, check := range []struct {
		leanpcsOpeningProofs []LeanpcsOpenedClaim
		want                 string
	}{
		{[]LeanpcsOpenedClaim{first, second, {second.Claim, tampered}}, "leanpq: leanPCS opening proof 2 does not verify"},
		{seventeen, "leanpq: a raw leanPCS statement takes at most 16 claims, got 17"},
	} {
		refused, err := AggregateSignatures(nil, nil, nil, check.leanpcsOpeningProofs, nil)
		refused.Close()
		wantLeanpcsError(t, err, check.want)
	}
}

// leanpcsWords returns the 2^16 words seed, seed+1, ...
func leanpcsWords(seed uint64) []uint64 {
	words := make([]uint64, 1<<16)
	for i := range words {
		words[i] = uint64(i) + seed
	}
	return words
}

// leanpcsPoint returns the 16 elements whose coordinate j is (j+seed, 1, 2), 24 bytes each.
func leanpcsPoint(seed uint64) []byte {
	var point []byte
	for j := range uint64(16) {
		point = binary.BigEndian.AppendUint64(point, 2)
		point = binary.BigEndian.AppendUint64(point, 1)
		point = binary.BigEndian.AppendUint64(point, j+seed)
	}
	return point
}

func mustLeanpcsOpenedClaims(t *testing.T) [2]LeanpcsOpenedClaim {
	t.Helper()
	opened, err := leanpcsOpenedClaims()
	if err != nil {
		t.Fatal(err)
	}
	return opened
}

func mustLeanpcsCommit(t *testing.T, words []uint64) *LeanpcsCommitted {
	t.Helper()
	committed, err := LeanpcsCommit(words)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(committed.Close)
	return committed
}

func mustLeanpcsStatement(t *testing.T, claims ...[]byte) [40]byte {
	t.Helper()
	statement, err := LeanpcsStatement(claims)
	if err != nil {
		t.Fatal(err)
	}
	return statement
}

func wantLeanpcsError(t *testing.T, err error, want string) {
	t.Helper()
	if err == nil || err.Error() != want {
		t.Fatalf("error = %v, want %q", err, want)
	}
}

func wantStatements(t *testing.T, aggregate *Aggregate, want ...[40]byte) {
	t.Helper()
	statements, err := aggregate.LeanpcsStatements()
	if err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(statements, want) {
		t.Fatalf("statements = %x, want %x", statements, want)
	}
}

func wantNoClaims(t *testing.T, aggregate *Aggregate) {
	t.Helper()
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
}

func repeat(claim []byte, count int) [][]byte {
	claims := make([][]byte, count)
	for i := range claims {
		claims[i] = claim
	}
	return claims
}

func unhex(t *testing.T, s string) []byte {
	t.Helper()
	decoded, err := hex.DecodeString(s)
	if err != nil {
		t.Fatal(err)
	}
	return decoded
}
