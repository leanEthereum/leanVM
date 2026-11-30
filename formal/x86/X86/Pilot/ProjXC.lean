module

public import X86.Pilot.ProjXCg2
public import X86.Pilot.ProjModel
public import X86.Pilot.EndGateMem

/-!
# `Terms::project`'s task semantics from `New_call_35`: the canonical task entry

`mC m`: `project`'s entry `m` with the closure and its cells written as `project` writes them before `dispatch`
(`cWs`, from `B + 24`, the output word left out) and RDI at the closure. Any machine with RDI at the closure and these
words (`CW`) reads the closure as `mC m` does (`cg_cw`, `cg_cell`) and has `project`'s counts (`c_nrW`, ...).
-/

namespace X86.Pilot.ProjX

open X86 X86.Sym

@[expose] public section

/-! ## Words written as bytes -/

theorem ofBytes_le (v : BitVec 64) : Nat.ofBytes (leBytesOf 8 v) = v.toNat := by
  have hv := v.isLt
  have hu : ∀ x, (UInt8.ofNat x).toNat = x % 256 := fun _ => UInt8.toNat_ofNat
  simp only [leBytesOf, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, Nat.ofBytes, List.foldr_cons, List.foldr_nil, hu]
  omega

theorem word_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) (hl : 8 ≤ bs.length) :
    word d a = BitVec.ofNat 64 (Nat.ofBytes (bs.take 8)) := by
  rw [word_eq fun i hi => by rw [h i (by omega)]; rfl]
  congr 2
  refine List.ext_getElem (by simp; omega) fun i h1 _ => ?_
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_take]
  rw [h i (by omega)]
  rfl

theorem len_le8 (v : BitVec 64) : (leBytesOf 8 v).length = 8 := by simp [leBytesOf]

theorem len_flat : ∀ ws : List (BitVec 64), (ws.flatMap (leBytesOf 8)).length = 8 * ws.length
  | [] => rfl
  | w :: ws => by
    rw [List.flatMap_cons, List.length_append, len_le8, len_flat ws, List.length_cons]
    omega

theorem take_drop_flat : ∀ (ws : List (BitVec 64)) (j : Nat) (hj : j < ws.length),
    ((ws.flatMap (leBytesOf 8)).drop (8 * j)).take 8 = leBytesOf 8 ws[j]
  | w :: ws, 0, _ => by
    rw [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.take_append_of_le_length (by simp [len_le8]),
      List.take_of_length_le (by simp [len_le8])]
    rfl
  | w :: ws, j + 1, hj => by
    rw [List.flatMap_cons, show 8 * (j + 1) = 8 + 8 * j by omega, ← List.drop_drop,
      List.drop_left' (len_le8 w)]
    exact take_drop_flat ws j (by simp at hj; omega)

/-! ## The canonical entry -/

/-- The words `project` writes from `B + 24` before `dispatch`: `n_ranges`, `s`, `n_blocks`, `per`, then the
closure's `&n_ranges`, `&per`, `&n_blocks`, `&Terms`, `&Sequences`, `&s`. -/
def cWs (m : MachineData) : List (BitVec 64) :=
  [BitVec.ofNat 64 (Proj.nR m), reg m .rcx, BitVec.ofNat 64 (Proj.nB m), BitVec.ofNat 64 (Proj.per m),
    Proj.B m + BitVec.ofNat 64 24, Proj.B m + BitVec.ofNat 64 48, Proj.B m + BitVec.ofNat 64 40, Proj.tmP m,
    Proj.sqP m, Proj.B m + BitVec.ofNat 64 32]

/-- **The canonical task entry**: RDI at the closure (`B + 56`), the words `cWs` from `B + 24`, the rest `m`'s. -/
def mC (m : MachineData) : MachineData :=
  { m with regs := m.regs.set64 .rdi (Proj.B m + BitVec.ofNat 64 56),
           dmem := EndGate.writeBytes m.dmem (Proj.B m + BitVec.ofNat 64 24) ((cWs m).flatMap (leBytesOf 8)) }

/-- The words `cWs` from `B + 24` in `d`. -/
def CW (m : MachineData) (d : DataMem) : Prop :=
  ∀ j (hj : j < 10), word d (Proj.B m + BitVec.ofNat 64 (24 + 8 * j)) = (cWs m)[j]'(by simp [cWs]; omega)

theorem mC_rdi (m : MachineData) : NC35Model.clOf (mC m) = Proj.B m + BitVec.ofNat 64 56 := by
  show (m.regs.set64 .rdi _).get64 .rdi = _
  exact Sym.get64_set64_self _ _ _

theorem mC_cw (m : MachineData) : CW m (mC m).dmem := fun j hj => by
  have hl : ((cWs m).flatMap (leBytesOf 8)).length = 80 := by rw [len_flat]; rfl
  have hb := (EndGate.writeBytes_at ((cWs m).flatMap (leBytesOf 8)) m.dmem (Proj.B m + BitVec.ofNat 64 24)
    (by rw [hl]; decide)).drop (8 * j)
  show word (EndGate.writeBytes _ _ _) _ = _
  rw [show Proj.B m + BitVec.ofNat 64 (24 + 8 * j) = Proj.B m + BitVec.ofNat 64 24 + BitVec.ofNat 64 (8 * j) by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add],
    word_bytesAt hb (by rw [List.length_drop, hl]; omega), take_drop_flat _ j (by simp [cWs]; omega), ofBytes_le,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem mC_out (m : MachineData) {a : BitVec 64} (ha : ¬InRange (Proj.B m + BitVec.ofNat 64 24) 80 a) :
    (mC m).dmem.get? a = m.dmem.get? a := by
  have hl : ((cWs m).flatMap (leBytesOf 8)).length = 80 := by rw [len_flat]; rfl
  exact EndGate.writeBytes_out _ _ _ _ (by rw [hl]; decide) (by rw [hl]; exact ha)

/-! ## Reading the closure -/

section
variable {m c : MachineData} (hr : NC35Model.clOf c = Proj.B m + BitVec.ofNat 64 56) (hw : CW m c.dmem)
include hr hw

theorem cw_at {o j : Nat} (hj : j < 10) (e : 56 + o = 24 + 8 * j) :
    NC35Model.cw c o = (cWs m)[j]'(by simp [cWs]; omega) := by
  unfold NC35Model.cw
  rw [hr, ← add_ofNat_add, e]
  exact hw j hj

theorem c_nrW : NC35Body.nrW c = BitVec.ofNat 64 (Proj.nR m) := by
  unfold NC35Body.nrW
  rw [cw_at hr hw (o := 0) (j := 4) (by omega) rfl]
  exact hw 0 (by omega)

theorem c_sW : NC35Body.sW c = reg m .rcx := by
  unfold NC35Body.sW
  rw [cw_at hr hw (o := 40) (j := 9) (by omega) rfl]
  exact hw 1 (by omega)

theorem c_nbW : NC35Body.nbW c = BitVec.ofNat 64 (Proj.nB m) := by
  unfold NC35Body.nbW
  rw [cw_at hr hw (o := 16) (j := 6) (by omega) rfl]
  exact hw 2 (by omega)

theorem c_perW : NC35Body.perW c = BitVec.ofNat 64 (Proj.per m) := by
  unfold NC35Body.perW
  rw [cw_at hr hw (o := 8) (j := 5) (by omega) rfl]
  exact hw 3 (by omega)

theorem c_tmP : NC35Body.tmP c = Proj.tmP m := cw_at hr hw (o := 24) (j := 7) (by omega) rfl
theorem c_sqP : NC35Body.sqP c = Proj.sqP m := cw_at hr hw (o := 32) (j := 8) (by omega) rfl

end

/-- Two machines with the closure at `B + 56` and the words `cWs`: the closure's words and cells alike. -/
theorem cg_cw {m c c0 : MachineData} (hr : NC35Model.clOf c = Proj.B m + BitVec.ofNat 64 56)
    (hr0 : NC35Model.clOf c0 = Proj.B m + BitVec.ofNat 64 56) (hw : CW m c.dmem) (hw0 : CW m c0.dmem) :
    (∀ o ∈ [0, 8, 16, 24, 32, 40], NC35Model.cw c o = NC35Model.cw c0 o) ∧
      ∀ o ∈ [0, 8, 16, 40], word c.dmem (NC35Model.cw c0 o) = word c0.dmem (NC35Model.cw c0 o) := by
  refine ⟨fun o ho => ?_, fun o ho => ?_⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [cw_at hr hw (o := 0) (j := 4) (by omega) rfl, cw_at hr0 hw0 (o := 0) (j := 4) (by omega) rfl]
    · rw [cw_at hr hw (o := 8) (j := 5) (by omega) rfl, cw_at hr0 hw0 (o := 8) (j := 5) (by omega) rfl]
    · rw [cw_at hr hw (o := 16) (j := 6) (by omega) rfl, cw_at hr0 hw0 (o := 16) (j := 6) (by omega) rfl]
    · rw [cw_at hr hw (o := 24) (j := 7) (by omega) rfl, cw_at hr0 hw0 (o := 24) (j := 7) (by omega) rfl]
    · rw [cw_at hr hw (o := 32) (j := 8) (by omega) rfl, cw_at hr0 hw0 (o := 32) (j := 8) (by omega) rfl]
    · rw [cw_at hr hw (o := 40) (j := 9) (by omega) rfl, cw_at hr0 hw0 (o := 40) (j := 9) (by omega) rfl]
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · rw [cw_at hr0 hw0 (o := 0) (j := 4) (by omega) rfl]
      exact (hw 0 (by omega)).trans (hw0 0 (by omega)).symm
    · rw [cw_at hr0 hw0 (o := 8) (j := 5) (by omega) rfl]
      exact (hw 3 (by omega)).trans (hw0 3 (by omega)).symm
    · rw [cw_at hr0 hw0 (o := 16) (j := 6) (by omega) rfl]
      exact (hw 2 (by omega)).trans (hw0 2 (by omega)).symm
    · rw [cw_at hr0 hw0 (o := 40) (j := 9) (by omega) rfl]
      exact (hw 1 (by omega)).trans (hw0 1 (by omega)).symm

end

end X86.Pilot.ProjX
