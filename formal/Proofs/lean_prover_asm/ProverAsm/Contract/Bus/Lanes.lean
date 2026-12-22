module

public import Bridge.Elf.X64.Basic
public import ProverAsm.FieldLanes.X4
import Elf.X64.Sym.Bytes

/-!
# The field library's four-lane vectors in memory

An `F192x4` is three `__m256i`, and so is an unreduced `Sum4` (`-Zprint-type-sizes`): 96 bytes, register `k` at
byte `32 k`, each register's bytes little-endian, as a 32-byte store writes them (`regBytes`). The bus's callee
contracts read them through lane B's definitions in `FieldLanes/X4.lean`:

- `X4At d a v`: the 96 bytes at `a` are an `F192x4` whose lanes (`F192x4.get`) are `v`;
- `Sum4At d a e`: the 96 bytes at `a` are a `Sum4` that reduces (`Sum4.reduce`) to `e`.

`x4At_load` shows `X4At` holds of the bytes of any `F192x4.load`, and `loadInt_regBytes` reads register `k` back
with a 32-byte load, the form the field library's sites state.
-/

namespace ProverAsm.Contract.Bus.Callees

open NativeRustcX64 LeanVM.Parameters ProverAsm.FieldLanes

public section

/-- The 96 bytes of three 256-bit registers in memory: register `k` at byte `32 k`, little-endian. -/
def regBytes (r : Fin 3 → BitVec 256) : List UInt8 :=
  Int.toBytes 32 (r 0).toNat ++ Int.toBytes 32 (r 1).toNat ++ Int.toBytes 32 (r 2).toNat

/-- The 96 bytes at `a` hold an `F192x4` of the lanes `v`. -/
def X4At (d : DataMem) (a : BitVec 64) (v : Fin 4 → E) : Prop :=
  ∃ x : F192x4, BytesAt d a (regBytes x.regs) ∧ ∀ i, x.get i = v i

/-- The 96 bytes at `a` hold an unreduced `Sum4` that reduces to `e`. -/
def Sum4At (d : DataMem) (a : BitVec 64) (e : E) : Prop :=
  ∃ s : Sum4, BytesAt d a (regBytes s.regs) ∧ s.reduce = e

theorem regBytes_length (r : Fin 3 → BitVec 256) : (regBytes r).length = 96 := by
  simp [regBytes, Int.toBytes_length]

/-- **The lanes `e` at `a`**: the bytes of `F192x4.load e`. -/
theorem x4At_load {d : DataMem} {a : BitVec 64} {e : Fin 4 → E}
    (h : BytesAt d a (regBytes (F192x4.load e).regs)) : X4At d a e :=
  ⟨_, h, F192x4.get_load e⟩

/-- **A load inside known bytes** reads them. -/
theorem loadInt_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    {o n : Nat} (hn : o + n ≤ bs.length) :
    Mem.loadInt d (a + BitVec.ofNat 64 o) n = some (Int.ofBytes ((bs.drop o).take n)) := by
  rw [Sym.loadInt_of_get? d _ n (fun i ↦ bs[o + i]!) fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, h (o + i) (by omega), getElem!_pos bs (o + i) (by omega)]]
  congr 2
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  exact getElem!_pos bs (o + i) (by simp at h1; omega)

/-- **Register `k` of an `F192x4` or a `Sum4` at `a`**, by a 32-byte load at `a + 32 k`. -/
theorem loadInt_regBytes {d : DataMem} {a : BitVec 64} {r : Fin 3 → BitVec 256}
    (h : BytesAt d a (regBytes r)) (k : Fin 3) :
    Mem.loadInt d (a + BitVec.ofNat 64 (32 * k.val)) 32 = some ((r k).toNat : Int) := by
  rw [loadInt_of_bytesAt h (by rw [regBytes_length]; omega)]
  have hk : ((regBytes r).drop (32 * k.val)).take 32 = Int.toBytes 32 (r k).toNat := by
    fin_cases k <;> simp [regBytes, List.drop_append, List.drop_of_length_le, Int.toBytes_length]
  rw [hk, ofBytes_toBytes, Int.take, Int.emod_eq_of_lt (by omega) (by have := (r k).isLt; omega)]

end

end ProverAsm.Contract.Bus.Callees
