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
var pcsVectors = []struct {
	seed          uint64
	commitment    string
	value         string
	openingLen    int
	openingSHA256 string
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
	pcsS12 = "d8664d3571042dbca1ecaf3c66198d65eb795d81e7a9c2e19be3c30d43da23c10c191167cd6132c6"
	pcsS21 = "6ccf7367ca02e15d432eda1b841bbf4e1f37e5625d6272476cb7d1773879450fde7b738d01d4d258"
	pcsS1  = "d8ef6caec862cec7c2437a2576b10e6a83d177e1ef19fe8e8640af25c725700444ab046c78b7974c"
	pcsS11 = "08e7f6ed2316631254c9d39834c14b56be9f6dcd2b33fc84b3e80f29d2a6a4fe0d7b2fffe1f9c8ec"
)

const pcsMalformed = "leanpq: malformed leanPCS claim: the bytes are not a version 1 claim on 2^16 to 2^32 words"

// pcsOpenedClaims opens both vectors' commitments, once for all the tests.
var pcsOpenedClaims = sync.OnceValues(func() (opened [2]PcsOpenedClaim, err error) {
	for i, vector := range pcsVectors {
		committed, err := PcsCommit(pcsWords(vector.seed))
		if err != nil {
			return opened, err
		}
		defer committed.Close()
		if opened[i].Claim, opened[i].Opening, err = committed.Open(pcsPoint(vector.seed)); err != nil {
			return opened, err
		}
	}
	return opened, nil
})

func TestPcsVectors(t *testing.T) {
	opened := mustPcsOpenedClaims(t)
	for i, vector := range pcsVectors {
		committed := mustPcsCommit(t, pcsWords(vector.seed))
		commitment, err := committed.Commitment()
		if err != nil {
			t.Fatal(err)
		}
		if got := hex.EncodeToString(commitment[:]); got != vector.commitment {
			t.Fatalf("commitment %d = %s, want %s", vector.seed, got, vector.commitment)
		}
		claim, opening := opened[i].Claim, opened[i].Opening
		want := append([]byte{1, 16}, commitment[:]...)
		want = append(want, pcsPoint(vector.seed)...)
		want = append(want, unhex(t, vector.value)...)
		if !bytes.Equal(claim, want) {
			t.Fatalf("claim %d = %x, want %x", vector.seed, claim, want)
		}
		if len(opening) != vector.openingLen {
			t.Fatalf("opening %d has %d bytes, want %d", vector.seed, len(opening), vector.openingLen)
		}
		if sum := sha256.Sum256(opening); hex.EncodeToString(sum[:]) != vector.openingSHA256 {
			t.Fatalf("opening %d has SHA-256 %x, want %s", vector.seed, sum, vector.openingSHA256)
		}
		if err := PcsVerify(claim, opening); err != nil {
			t.Fatalf("opening %d must verify: %v", vector.seed, err)
		}
	}
	c1, c2 := opened[0].Claim, opened[1].Claim

	s12, s21, s1, s11 := mustPcsStatement(t, c1, c2), mustPcsStatement(t, c2, c1), mustPcsStatement(t, c1), mustPcsStatement(t, c1, c1)
	for _, check := range []struct {
		statement [40]byte
		want      string
	}{{s12, pcsS12}, {s21, pcsS21}, {s1, pcsS1}, {s11, pcsS11}} {
		if got := hex.EncodeToString(check.statement[:]); got != check.want {
			t.Fatalf("statement = %s, want %s", got, check.want)
		}
	}
}

func TestPcsRejectsBadInput(t *testing.T) {
	opened := mustPcsOpenedClaims(t)
	c1, c2, o1, o2 := opened[0].Claim, opened[1].Claim, opened[0].Opening, opened[1].Opening

	for _, count := range []int{1<<16 - 1, 1 << 15, 3 << 15, 0} {
		refused, err := PcsCommit(make([]uint64, count))
		refused.Close()
		wantPcsError(t, err, fmt.Sprintf("leanpq: leanPCS commits to 2^n words with 16 <= n <= 32, got %d words", count))
	}
	committed := mustPcsCommit(t, pcsWords(1))
	point := pcsPoint(1)
	for _, length := range []int{383, 24 * 15} {
		_, _, err := committed.Open(point[:length])
		wantPcsError(t, err, fmt.Sprintf("leanpq: leanPCS point must be 384 bytes, got %d", length))
	}
	if claim, _, err := committed.Open(point); err != nil || !bytes.Equal(claim, c1) {
		t.Fatalf("a refused point must leave the commitment to open: %v", err)
	}
	_, _, err := committed.Open(point)
	wantPcsError(t, err, "leanpq: this leanPCS commitment is already opened")
	if commitment, err := committed.Commitment(); err != nil || hex.EncodeToString(commitment[:]) != pcsVectors[0].commitment {
		t.Fatalf("an opened commitment must keep its bytes: %v", err)
	}
	copied := *committed
	committed.Close()
	_, err = copied.Commitment()
	wantPcsError(t, err, errClosed("leanPCS commitment").Error())
	copied.Close()

	tampered := bytes.Clone(o1)
	tampered[len(tampered)-1] ^= 1
	for _, check := range [][2][]byte{{c1, tampered}, {c1, o2}, {c2, o1}, {c1, nil}} {
		wantPcsError(t, PcsVerify(check[0], check[1]), "leanpq: leanPCS opening does not verify")
	}
	version, variables := bytes.Clone(c1), bytes.Clone(c1)
	version[0], variables[1] = 2, 15
	for _, malformed := range [][]byte{c1[:len(c1)-1], version, variables, nil} {
		wantPcsError(t, PcsVerify(malformed, o1), pcsMalformed)
		_, err := PcsStatement([][]byte{malformed})
		wantPcsError(t, err, pcsMalformed)
	}
	for _, count := range []int{0, 17} {
		_, err := PcsStatement(repeat(c1, count))
		wantPcsError(t, err, fmt.Sprintf("leanpq: a leanPCS statement takes 1 to 16 claims, got %d", count))
	}
	if _, err := PcsStatement(repeat(c1, 16)); err != nil {
		t.Fatal(err)
	}
}

func TestPcsAggregates(t *testing.T) {
	opened := mustPcsOpenedClaims(t)
	first, second := opened[0], opened[1]
	c1, c2 := first.Claim, second.Claim
	s12, s21, s1 := mustPcsStatement(t, c1, c2), mustPcsStatement(t, c2, c1), mustPcsStatement(t, c1)
	leaf, err := AggregateSignatures(nil, nil, nil, [][]PcsOpenedClaim{{first, second}})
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
		[]*Aggregate{leaf}, []XmssSignedMessage{{publicKey, message, signature}}, nil, [][]PcsOpenedClaim{{first}},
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

	kept, err := AggregateSignaturesOnly([]*Aggregate{mixed}, nil, nil, nil, nil, nil, [][40]byte{s1, s1})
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
	wrong, err := AggregateSignaturesOnly([]*Aggregate{leaf}, nil, nil, nil, nil, nil, [][40]byte{s1})
	wrong.Close()
	if err == nil || !strings.Contains(err.Error(), "not covered by the inputs") {
		t.Fatalf("a statement the inputs do not cover must be rejected, got %v", err)
	}
}

// Raw openings are verified, and the limits refused, before any proving.
func TestPcsAggregationRefusesBadOpenings(t *testing.T) {
	opened := mustPcsOpenedClaims(t)
	first, second := opened[0], opened[1]
	tampered := bytes.Clone(second.Opening)
	tampered[len(tampered)-1] ^= 1

	sixteen := make([]PcsOpenedClaim, 16)
	for i := range sixteen {
		sixteen[i] = first
	}
	for _, check := range []struct {
		pcsOpenings [][]PcsOpenedClaim
		want        string
	}{
		{[][]PcsOpenedClaim{{first}, {second, {second.Claim, tampered}}}, "leanpq: leanPCS opening 1 of statement 1 does not verify"},
		{[][]PcsOpenedClaim{sixteen, {second}}, "leanpq: aggregation takes at most 16 raw leanPCS openings, got 17"},
		{[][]PcsOpenedClaim{append(sixteen[:16:16], first)}, "leanpq: a leanPCS statement takes 1 to 16 claims, got 17"},
		{[][]PcsOpenedClaim{{}}, "leanpq: a leanPCS statement takes 1 to 16 claims, got 0"},
	} {
		refused, err := AggregateSignatures(nil, nil, nil, check.pcsOpenings)
		refused.Close()
		wantPcsError(t, err, check.want)
	}
}

// pcsWords returns the 2^16 words seed, seed+1, ...
func pcsWords(seed uint64) []uint64 {
	words := make([]uint64, 1<<16)
	for i := range words {
		words[i] = uint64(i) + seed
	}
	return words
}

// pcsPoint returns the 16 elements whose coordinate j is (j+seed, 1, 2), 24 bytes each.
func pcsPoint(seed uint64) []byte {
	var point []byte
	for j := range uint64(16) {
		point = binary.BigEndian.AppendUint64(point, 2)
		point = binary.BigEndian.AppendUint64(point, 1)
		point = binary.BigEndian.AppendUint64(point, j+seed)
	}
	return point
}

func mustPcsOpenedClaims(t *testing.T) [2]PcsOpenedClaim {
	t.Helper()
	opened, err := pcsOpenedClaims()
	if err != nil {
		t.Fatal(err)
	}
	return opened
}

func mustPcsCommit(t *testing.T, words []uint64) *PcsCommitted {
	t.Helper()
	committed, err := PcsCommit(words)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(committed.Close)
	return committed
}

func mustPcsStatement(t *testing.T, claims ...[]byte) [40]byte {
	t.Helper()
	statement, err := PcsStatement(claims)
	if err != nil {
		t.Fatal(err)
	}
	return statement
}

func wantPcsError(t *testing.T, err error, want string) {
	t.Helper()
	if err == nil || err.Error() != want {
		t.Fatalf("error = %v, want %q", err, want)
	}
}

func wantStatements(t *testing.T, aggregate *Aggregate, want ...[40]byte) {
	t.Helper()
	statements, err := aggregate.PcsStatements()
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
