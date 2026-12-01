module

public import X86.Auto.ETabDefs
public import X86.Auto.ViewSpec

/-!
# `multilinear::eq_table`'s contract as views

`PreV`: the stack (`Z D n` bytes below the return address, with it) and the output's header owned; `r`, the four
reduction tables and `dispatch`'s statics read-only; pure facts (bounds, alignment, the tables' words, DF, the task's
label). `PostV`: `PostB` over the stack and the header with the result's block, the block 16-byte aligned, the output
a vector view of `eqTab r n`; `r` may be empty (`Pre` asks an empty `r` apart from the stack, so `eqTableAutoS` keeps
its own proof, `ETab.spec`). `PreV.pre` gives the function's proof, past the tail jump (`0 < n`), the facts it reads
off `Pre`.
-/

namespace X86.Auto.ETab

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Auto.V
open X86.Pilot.EqTableSerial (rP nOf rV lenOf szOf blk)
open X86.Pilot.EqTab (eqTab Z K Tbl T1 T2 T3)
open X86.Pilot.VecLanes (G0 G1)
open X86.End (numThreadsAddr inTaskAddr)

@[expose] public section

section
variable [XHostV] [AllocModel] {D : Nat} {m : MachineData}

/-- The owned cells: the stack (with the return address), the output's header. -/
def ownT (D : Nat) (d : MachineData) : List Rng := [(K D d, Z D (nOf d) + 8), (EqTableSerial.outOf d, 24)]

/-- `r`, the reduction tables, `mul`'s table. -/
def roT (d : MachineData) : List Rng :=
  [(rP d, 16 * nOf d), (T1, 16), (T2, 16), (T3, 16), (FieldMul.tableAddr, 16)]

/-- The read-only cells: `roT`, the pool's statics. -/
abbrev roS (m : MachineData) : List Rng := roT m ++ statics m

/-- The tables. -/
def tbls : List (BitVec 64) := [T1, T2, T3, FieldMul.tableAddr]

/-- A table's alignment and words. -/
def TW (d : DataMem) (t : BitVec 64) : Prop :=
  t.toNat % 16 = 0 ∧ word d t = BitVec.ofNat 64 G0 ∧ word d (t + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1

/-- **The precondition as views.** -/
structure PreV (D : Nat) (m : MachineData) : Prop where
  sep : Sep m.dmem (ownT D m) (roS m)
  sp : Z D (nOf m) ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  n58 : nOf m ≤ 58
  tw : ∀ t ∈ tbls, TW m.dmem t
  df : m.df = false
  z32 : (Labels.label EqTabWalks.taskL).toBitVec.toNat < 2 ^ 32
  ti : ¬ InRange FieldMul.tableAddr 16 (inTaskAddr m)

/-- **The postcondition as views.** -/
def PostV (D : Nat) (m m' : MachineData) : Prop :=
  PostB m m' [(K D m, Z D (nOf m)), (EqTableSerial.outOf m, 24)] (blk m m') (szOf m) ∧ (blk m m').toNat % 16 = 0 ∧
    VecV decPair m'.dmem (EqTableSerial.outOf m) (blk m m') (lenOf m) (lenOf m) (eqTab (rV m) (nOf m))

omit [AllocModel] in
theorem tbl_mem {t : BitVec 64} (ht : t ∈ tbls) (d : MachineData) : (t, 16) ∈ roS d := by
  simp only [tbls, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> simp [roT]

theorem PreV.kNw (hv : PreV D m) : NoWrap (K D m) (Z D (nOf m) + 8) :=
  hv.sep.nw _ (List.mem_append_left _ (List.mem_cons_self ..))

theorem PreV.oNw (hv : PreV D m) : NoWrap (EqTableSerial.outOf m) 24 :=
  hv.sep.nw _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))

/-- The precondition's facts as `Pre` states them, `r` not empty. -/
theorem PreV.pre (hv : PreV D m) (hn : 0 < nOf m) : Pre D m := by
  have hS := hv.sep
  have mw : (K D m, Z D (nOf m) + 8) ∈ ownT D m := List.mem_cons_self ..
  have mo : (EqTableSerial.outOf m, 24) ∈ ownT D m := List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have mr : (rP m, 16 * nOf m) ∈ roS m := by simp [roT]
  have cw := hS.cell (List.mem_append_left _ mw)
  have co := hS.cell (List.mem_append_left _ mo)
  have cr := hS.cell (List.mem_append_right _ mr)
  have hp : 0 < 16 * nOf m := by omega
  have tb : ∀ t ∈ tbls, Tbl D m t := fun t ht => by
    have c := hS.cell (List.mem_append_right _ (tbl_mem ht m))
    obtain ⟨a0, w0, w1⟩ := hv.tw t ht
    exact ⟨c.1, c.2.1, a0, w0, w1, hS.apart_ro mw (tbl_mem ht m) (by dsimp only; omega) (by dsimp only; omega),
      c.2.2, hS.apart_ro mo (tbl_mem ht m) (by dsimp only; omega) (by dsimp only; omega)⟩
  exact ⟨⟨hv.sp, hv.al, cw.1, cw.2.1, cw.2.2, hv.n58, co.1, co.2.1,
    ((hS.ap_own (i := 1) (j := 0) rfl rfl (by decide)).apart (Nat.succ_pos _) (by dsimp only; omega)), co.2.2, cr.1,
    cr.2.1, hS.apart_ro mw mr (by dsimp only; omega) hp, cr.2.2, hS.apart_ro mo mr (Nat.succ_pos _) hp,
    tb _ (by simp [tbls]), tb _ (by simp [tbls]), tb _ (by simp [tbls]), hv.df, hv.z32⟩, tb _ (by simp [tbls]),
    hS.apart_ro mo (List.mem_append_right _ (statics_nt m)) (Nat.succ_pos _) (Nat.succ_pos _),
    hS.notIn (List.mem_append_right _ (statics_it m)) mo, hv.ti⟩

end

end

end X86.Auto.ETab
