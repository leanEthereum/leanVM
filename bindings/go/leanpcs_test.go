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
		"ecdcd3480e10308e55fc236bb1ee062c154da7b7f67ec513844035b7c5c6be2e2d8222a36a22789b",
		"0019894023964876000d628cda7e47f100802d6ed580eaaa",
		252576,
		"0046edeff473815597d1a2d9d76fd7fc2a92856c11f27a92501bbf4287e1df73",
	},
	{
		2,
		"74238ad694a475af5b9872d97779b565501bdf69e2c944518bd894e4a6600056eb276416714ce495",
		"02d532bf6ba0c98e015825711195464303a11f9f6b027d42",
		257424,
		"7acb38dec1e2b8a45fcf743c6922cf96a06bf6d19827f80be563fcac5ac474fe",
	},
}

const (
	leanpcsS12 = "dfaa7275922e5c1652ba7ec791b13e6a8491e09177a1189f4767c3b91e762df777e1d9477df048f0"
	leanpcsS21 = "0113167a288664e2031ddee260645ff5e02a926c592a7e5f04ebb47a1a0056eb0fb6ebd657e347b4"
	leanpcsS1  = "0a60b6c51e6d179fb09bc5cd74df9ef77c58c65cf12457ea925a98a03c1319766c55a49610facd3d"
	leanpcsS11 = "02128962c53fcd755d0279186abd4addd9c7e3874abdaa2355aa8580a2bdd5a82e7d41f3461db520"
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
	for _, count := range []int{0, LeanpcsMaxClaimsPerStatement + 1} {
		_, err := LeanpcsStatement(repeat(c1, count))
		wantLeanpcsError(t, err, leanpcsClaimCount(count))
	}
	if _, err := LeanpcsStatement(repeat(c1, LeanpcsMaxClaimsPerStatement)); err != nil {
		t.Fatal(err)
	}
}

func TestLeanpcsAggregates(t *testing.T) {
	opened := mustLeanpcsOpenedClaims(t)
	first, second := opened[0], opened[1]
	c1, c2 := first.Claim, second.Claim
	s12, s21, s1 := mustLeanpcsStatement(t, c1, c2), mustLeanpcsStatement(t, c2, c1), mustLeanpcsStatement(t, c1)
	leaf, err := AggregateSignatures(nil, nil, nil, []LeanpcsOpenedClaim{first, second}, nil, testLogInvRate)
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
		received, err := AggregateFromBytes(encoded, nil, nil, statements, nil)
		if err != nil {
			t.Fatal(err)
		}
		wantStatements(t, received, s12)
		received.Close()
	}
	for _, statements := range [][][40]byte{nil, {s21}, {s12, s1}} {
		wrong, err := AggregateFromBytes(encoded, nil, nil, statements, nil)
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
		[]*Aggregate{leaf}, []XmssSignedMessage{{publicKey, message, signature}}, nil, []LeanpcsOpenedClaim{first},
		nil, testLogInvRate,
	)
	if err != nil {
		t.Fatal(err)
	}
	defer mixed.Close()
	wantStatements(t, mixed, s1, s12)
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
	received, err := AggregateFromBytes(encoded, xmssClaims, nil, [][40]byte{s12, s1}, nil)
	if err != nil {
		t.Fatal(err)
	}
	received.Close()

	kept, err := AggregateSignaturesOnly([]*Aggregate{mixed}, nil, nil, nil, nil, nil, [][40]byte{s1, s1}, nil, nil, testLogInvRate)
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
	received, err = AggregateFromBytes(encoded, nil, nil, [][40]byte{s1}, nil)
	if err != nil {
		t.Fatal(err)
	}
	received.Close()
	wrong, err := AggregateSignaturesOnly([]*Aggregate{leaf}, nil, nil, nil, nil, nil, [][40]byte{s1}, nil, nil, testLogInvRate)
	wrong.Close()
	if err == nil || !strings.Contains(err.Error(), "not covered by the inputs") {
		t.Fatalf("a statement the inputs do not cover must be rejected, got %v", err)
	}
}

// Raw opening proofs are verified, and the limit refused, before any proving.
func TestLeanpcsAggregationRefusesBadOpeningProofs(t *testing.T) {
	opened := mustLeanpcsOpenedClaims(t)
	first, second := opened[0], opened[1]
	tampered := bytes.Clone(second.OpeningProof)
	tampered[len(tampered)-1] ^= 1

	tooMany := make([]LeanpcsOpenedClaim, LeanpcsMaxClaimsPerStatement+1)
	for i := range tooMany {
		tooMany[i] = first
	}
	for _, check := range []struct {
		leanpcsOpeningProofs []LeanpcsOpenedClaim
		want                 string
	}{
		{[]LeanpcsOpenedClaim{first, second, {second.Claim, tampered}}, "leanpq: leanPCS opening proof 2 does not verify"},
		{tooMany, leanpcsClaimCount(len(tooMany))},
	} {
		refused, err := AggregateSignatures(nil, nil, nil, check.leanpcsOpeningProofs, nil, testLogInvRate)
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

func leanpcsClaimCount(count int) string {
	return fmt.Sprintf("leanpq: a leanPCS statement takes 1 to %d claims, got %d", LeanpcsMaxClaimsPerStatement, count)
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
