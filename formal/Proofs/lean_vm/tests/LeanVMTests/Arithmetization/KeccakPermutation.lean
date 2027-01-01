import Fast.Keccak
import Spec.LeanIsa

/-!
# Tests: one permutation, computed outside Lean

The `KECCAK` row that the tests of the step, of the table and of the constraint statement share: the block of a 64-byte
message, whose Keccak-256 is `456db617edafbf8d35b9f83bbe63fd305a2a1a857a7d16775e00d9e0374917d9`, and the words that
the row's columns hold of it and of its permutation, pinned as numbers.
-/

namespace LeanVMTests.Arithmetization

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization

/-- The input lanes: the message `a, b, a, b`, `16` bytes each, the padding's first byte in lane `8` and its last bit
in lane `16`. -/
def kLin : Vector K 25 :=
  #v[K.ofBits 0x123456789abcdef, K.ofBits 0xfedcba9876543210, K.ofBits 0xdeadbeefcafebabe,
    K.ofBits 0xbadf00d0badf00d, K.ofBits 0x123456789abcdef, K.ofBits 0xfedcba9876543210,
    K.ofBits 0xdeadbeefcafebabe, K.ofBits 0xbadf00d0badf00d, K.ofBits 0x1, K.ofBits 0x0,
    K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0,
    K.ofBits 0x8000000000000000, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0,
    K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0]

/-- The output words of the permutation of `kLin` (`outputWords`): the lanes, the 34 chunks (bytes `2 + 4 i` to
`6 + 4 i`), the heads (two bytes at `0`, `8`, `16`, `32`), the tail (bytes `18, 19`). -/
def kOut : Vector K 64 :=
  #v[K.ofBits 0x8dbfafed17b66d45, K.ofBits 0x30fd63be3bf8b935, K.ofBits 0x77167d7a851a2a5a,
    K.ofBits 0xd9174937e0d9005e, K.ofBits 0xa6a08643e0752e62, K.ofBits 0x96fa9d5eb49e3867,
    K.ofBits 0xd3075d1a22781d5, K.ofBits 0x81ae728bf7328686, K.ofBits 0xf51da81b6f1b6499,
    K.ofBits 0xdaf2a8af5b43dbf9, K.ofBits 0xdbf85b3cc1312641, K.ofBits 0x993d35c56291827e,
    K.ofBits 0x47fd59ac60e225e2, K.ofBits 0x36607d1d9e6abed, K.ofBits 0x6cee5561314ca0f3,
    K.ofBits 0x3e20ee955c09012e, K.ofBits 0x8a928dc9e22c3dcf, K.ofBits 0x7f24a1dac6837929,
    K.ofBits 0xd22b33eacce5fcd2, K.ofBits 0x2b1e71fdcd52b881, K.ofBits 0x427618061608ac91,
    K.ofBits 0x44c480aa40bfdbf9, K.ofBits 0x7a29ee993739ddb0, K.ofBits 0xf7f9aa87f90247d1,
    K.ofBits 0xe5177d767bf6bd92, K.ofBits 0xafed17b6, K.ofBits 0xb9358dbf, K.ofBits 0x63be3bf8,
    K.ofBits 0x2a5a30fd, K.ofBits 0x7d7a851a, K.ofBits 0x5e7716, K.ofBits 0x4937e0d9,
    K.ofBits 0x2e62d917, K.ofBits 0x8643e075, K.ofBits 0x3867a6a0, K.ofBits 0x9d5eb49e,
    K.ofBits 0x81d596fa, K.ofBits 0x75d1a227, K.ofBits 0x86860d30, K.ofBits 0x728bf732,
    K.ofBits 0x649981ae, K.ofBits 0xa81b6f1b, K.ofBits 0xdbf9f51d, K.ofBits 0xa8af5b43,
    K.ofBits 0x2641daf2, K.ofBits 0x5b3cc131, K.ofBits 0x827edbf8, K.ofBits 0x35c56291,
    K.ofBits 0x25e2993d, K.ofBits 0x59ac60e2, K.ofBits 0xabed47fd, K.ofBits 0x7d1d9e6,
    K.ofBits 0xa0f30366, K.ofBits 0x5561314c, K.ofBits 0x12e6cee, K.ofBits 0xee955c09,
    K.ofBits 0x3dcf3e20, K.ofBits 0x8dc9e22c, K.ofBits 0x8a92, K.ofBits 0x6d45, K.ofBits 0xb935,
    K.ofBits 0x2a5a, K.ofBits 0x2e62, K.ofBits 0x851a]

/-- The row's flags: layout `0`, writing two words. -/
def kFlags : KeccakFlags := ⟨0, 8⟩

/-- The row's run words (`runWords`) under `kFlags`'s word: the flags' bits (`0`, input layout `0`, and `16`,
output layout `8`), the 34 chunks, the four heads (two bytes at `0`, `8`, `16`, `32`). -/
def kInw : Vector K 61 :=
  #v[K.ofBits 0x1, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0,
    K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0,
    K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x1, K.ofBits 0x0,
    K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x456789ab,
    K.ofBits 0x32100123, K.ofBits 0xba987654, K.ofBits 0xbabefedc, K.ofBits 0xbeefcafe,
    K.ofBits 0xf00ddead, K.ofBits 0xf00d0bad, K.ofBits 0xcdef0bad, K.ofBits 0x456789ab,
    K.ofBits 0x32100123, K.ofBits 0xba987654, K.ofBits 0xbabefedc, K.ofBits 0xbeefcafe,
    K.ofBits 0xf00ddead, K.ofBits 0xf00d0bad, K.ofBits 0x10bad, K.ofBits 0x0, K.ofBits 0x0,
    K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0,
    K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0,
    K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x8000, K.ofBits 0xcdef, K.ofBits 0x3210,
    K.ofBits 0xbabe, K.ofBits 0xcdef]

/-- **`kLin` permutes to the lanes of `kOut`**: one kernel evaluation of Keccak-f[1600], in its scalar form
(`keccakF_eq_keccakFScalar`). -/
theorem keccak_permutes : keccakF1600 (Vector.ofFn fun l : Fin 25 ↦ kLin[l].lane) =
    Vector.ofFn fun l : Fin 25 ↦ kOut[l.val].lane := by
  rw [LeanVM.Fast.Keccak.keccakF_eq_keccakFScalar]
  decide +kernel

end LeanVMTests.Arithmetization
