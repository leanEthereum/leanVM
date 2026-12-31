//go:build cgo

package leanpq

import (
	"bytes"
	"runtime"
	"sync"
	"testing"
)

func TestSphincsConcurrentVerifyStress(t *testing.T) {
	if old := runtime.GOMAXPROCS(0); old < 4 {
		runtime.GOMAXPROCS(4)
		defer runtime.GOMAXPROCS(old)
	}

	const keyCount = 4
	pks := make([][40]byte, keyCount)
	msgs := make([][40]byte, keyCount)
	sigs := make([]SphincsSignature, keyCount)
	for i := range keyCount {
		key := mustSphincsKey(t, bytes32(byte(0x20+i)))
		pks[i] = mustSphincsPublicKey(t, key)
		msgs[i] = bytes40(byte(0x80 + i))
		sig, err := key.Sign(msgs[i])
		if err != nil {
			t.Fatal(err)
		}
		sigs[i] = sig
	}

	var wg sync.WaitGroup
	errs := make(chan string, 64)
	for worker := range 16 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for round := range 32 {
				idx := (worker + round) % keyCount
				if err := SphincsVerify(pks[idx], msgs[idx], sigs[idx]); err != nil {
					errs <- "valid leanSPHINCS signature rejected under concurrent cgo load"
					return
				}
				bad := sigs[idx]
				bad[(worker*257+round*13)%len(bad)] ^= 1 << byte((worker+round)%8)
				if SphincsVerify(pks[idx], msgs[idx], bad) == nil {
					errs <- "mutated leanSPHINCS signature accepted under concurrent cgo load"
					return
				}
			}
		}()
	}
	wg.Wait()
	close(errs)
	for msg := range errs {
		t.Error(msg)
	}
}

func TestSphincsBitFlipRegionsRejected(t *testing.T) {
	key := mustSphincsKey(t, bytes32(0x31))
	pk := mustSphincsPublicKey(t, key)
	msg := bytes40(0x62)
	sig, err := key.Sign(msg)
	if err != nil {
		t.Fatal(err)
	}
	if err := SphincsVerify(pk, msg, sig); err != nil {
		t.Fatalf("valid signature failed: %v", err)
	}

	// Probe every structural region of the 6772-byte signature:
	// randomizer (0..20), FORS openings (20..3760), layer 0 (3760..4664), layer 1 (4664..5568), layer 2 (5568..6772).
	offsets := []int{0, 19, 20, 39, 40, 1000, 3759, 3760, 3763, 3764, 4663, 4664, 4667, 5567, 5568, 5571, 6771}
	for _, off := range offsets {
		mutated := sig
		mutated[off] ^= 0x80
		if SphincsVerify(pk, msg, mutated) == nil {
			t.Fatalf("mutated signature at byte %d verified", off)
		}
	}
}

// FuzzSphincsVerify: edits of a valid (public key, message, signature) verify only when unedited.
func FuzzSphincsVerify(f *testing.F) {
	key, err := SphincsSecretKeyFromSeed(bytes32(0x41))
	if err != nil {
		f.Fatal(err)
	}
	f.Cleanup(key.Close)
	pk, err := key.PublicKey()
	if err != nil {
		f.Fatal(err)
	}
	msg := bytes40(0x91)
	sig, err := key.Sign(msg)
	if err != nil {
		f.Fatal(err)
	}
	valid := append(append(append([]byte{}, pk[:]...), msg[:]...), sig[:]...)
	f.Add(valid)
	f.Add(append(bytes.Clone(valid[:80]), make([]byte, len(sig))...))
	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) != len(valid) {
			return
		}
		var candidate SphincsSignature
		copy(candidate[:], data[80:])
		if SphincsVerify([40]byte(data[:40]), [40]byte(data[40:80]), candidate) == nil && !bytes.Equal(data, valid) {
			t.Fatal("an edited leanSPHINCS signature verified")
		}
	})
}
