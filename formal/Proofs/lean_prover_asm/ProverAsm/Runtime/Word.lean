module

public import ProverAsm.Runtime.Bytes
public import Elf.X64.Sym.Cfg.Frame

/-!
# A word of memory as the frame reads it

`word_of_wordAt`: the symbolic executor's `word` (`Elf.X64.Sym.Cfg.Frame`) of 8 bytes that hold
`v` (`WordAt`) is `v`. Apart from `Bytes` so that the modules importing that do not import the
symbolic executor.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **A word of memory holding `v`**, as the frame's `word` reads it. -/
theorem word_of_wordAt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) :
    word d a = BitVec.ofNat 64 v := by
  have hv : wordOf d a 8 = (word d a).toNat := by
    unfold wordOf
    rw [List.map_congr_left (g := fun i ↦ (word d a).toNat / 256 ^ i % 256 * 256 ^ i)
      fun i hi ↦ by
        rw [Sym.get?_of_word h.1 (List.mem_range.mp hi), Option.getD_some, Sym.byteOf_mod,
          UInt8.toNat_ofNat', Nat.pow_mul]
        simp,
      digits_sum, Nat.mod_eq_of_lt (word d a).isLt]
  rw [← h.2, hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

end ProverAsm.Runtime
