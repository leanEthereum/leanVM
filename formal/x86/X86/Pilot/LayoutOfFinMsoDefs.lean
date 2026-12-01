module

public import X86.Pilot.LayoutOfFinCuts

/-!
# `cpu::layout::layout_of`: `stack_offsets` in `placements_of`

`stack_offsets` reads its sizes from memory; on the committed kappas it is the model's `offsets` (`offsets_eq`, by
`stackOffsets_congr`: it reads the sizes below `n` only). Its result at frame 504 (`OB`: the offsets' block, fresh
at `d0`). The cut back from it (`M407`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

theorem maxTo_congr {s s' : Nat → BitVec 64} : ∀ {n}, (∀ j < n, s j = s' j) → Mso.maxTo s n = Mso.maxTo s' n
  | 0, _ => rfl
  | n + 1, h => by
    have ih : Mso.maxTo s n = Mso.maxTo s' n := maxTo_congr fun j hj => h j (by omega)
    simp only [Mso.maxTo, ih, h n (by omega)]

theorem pass_congr {s s' : Nat → BitVec 64} {lv : BitVec 64} {a : Mso.OSt} :
    ∀ {n}, (∀ j < n, s j = s' j) → Mso.pass s lv a n = Mso.pass s' lv a n
  | 0, _ => rfl
  | n + 1, h => by
    have ih : Mso.pass s lv a n = Mso.pass s' lv a n := pass_congr fun j hj => h j (by omega)
    simp only [Mso.pass, ih, Mso.stepJ, h n (by omega)]

theorem levels_congr {s s' : Nat → BitVec 64} {n mx : Nat} (h : ∀ j < n, s j = s' j) :
    ∀ kk, Mso.levels s n mx kk = Mso.levels s' n mx kk
  | 0 => rfl
  | kk + 1 => by simp only [Mso.levels, levels_congr h kk, pass_congr h]

theorem stackOffsets_congr {s s' : Nat → BitVec 64} {n : Nat} (h : ∀ j < n, s j = s' j) :
    Mso.stackOffsets s n = Mso.stackOffsets s' n := by
  unfold Mso.stackOffsets Mso.mxN
  rw [maxTo_congr h, levels_congr h]

section
variable [AllocModel]

/-- The offsets' `Vec` at frame 504 over the committed kappas `cs`: its header, `log2_ceil(total)` at 528, its
block `ob` (dangling for none, else live, fresh at `d0`, apart from the kappas' block and the committed vector's),
its words the model's offsets. -/
structure OB (m : MachineData) (d0 : DataMem) (q cb : BitVec 64) (cc : Nat) (cs : List (BitVec 64)) (ob : BitVec 64)
    (d : DataMem) : Prop where
  w504 : word d (F m + 504#64) = BitVec.ofNat 64 cs.length
  w512 : word d (F m + 512#64) = ob
  w520 : word d (F m + 520#64) = BitVec.ofNat 64 cs.length
  w528 : word d (F m + 528#64) = Mso.log2Ceil (offsets cs).tot
  dang : cs.length = 0 → ob = 8#64
  own : cs.length ≠ 0 → ob ≠ 0 ∧ live d ob = some (8 * cs.length) ∧ Mapped d ob (8 * cs.length) ∧
    NoWrap ob (8 * cs.length) ∧ Apart ob (8 * cs.length) base size ∧
    (∀ i < 8 * cs.length, d0.get? (ob + BitVec.ofNat 64 i) = none) ∧ Apart ob (8 * cs.length) q (16 * nCols) ∧
    (cc ≠ 0 → Apart ob (8 * cs.length) cb (cc * 8))
  val : ∀ j < cs.length, word d (ob + BitVec.ofNat 64 (8 * j)) = (offsets cs).offs j

variable [XHostV]

/-- **Back from `stack_offsets`** (407). -/
structure M407 (k : Nat) (m : MachineData) (d0 : DataMem) (q ob : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 407)
  rsp : rspOf st.data = F m
  fx : KFix m d0 st
  q0 : ∀ i < 16 * nCols, d0.get? (q + BitVec.ofNat 64 i) = none
  w64 : word st.data.dmem (F m + 64#64) = BitVec.ofNat 64 nCols
  w16 : word st.data.dmem (F m + 16#64) = placed (committed (ksOf m))
  kb : Kb m d0 q st.data.dmem
  ks : KsAt st.data.dmem q (ksOf m)
  cv : CV d0 q (capAt st.data.dmem (F m + 144#64)) (ptrAt st.data.dmem (F m + 144#64)) (committed (ksOf m))
    st.data.dmem
  ob : OB m d0 q (ptrAt st.data.dmem (F m + 144#64)) (capAt st.data.dmem (F m + 144#64)) (committed (ksOf m)) ob
    st.data.dmem
  rbp : reg st.data .rbp = q
  r14 : reg st.data .r14 = BitVec.ofNat 64 (16 * nCols)
  r15 : reg st.data .r15 = q + BitVec.ofNat 64 (16 * nCols)
  r12 : reg st.data .r12 = ptrAt st.data.dmem (F m + 144#64)

end

end

end X86.Pilot.LayoutOf
