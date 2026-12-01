module

public import X86.Auto.ViewMem
public import X86.Pilot.BumpSpec

/-!
# `Mem::bump_access_counts`'s contract as views

`PreV`/`PostV`: the `Mem` at `RDI` as `MemV` (its 144-byte header, the callee's window and the counts slice an owned
cell each, the cells slice read-only), then the pure facts. `specV` takes `BumpPre`/`BumpPost`'s `Spec` to it, as
`Link.specV` does for `Mem::link`: the views give the classic precondition, and `MemV.call` crosses the `MemEff` of
`BumpPost`.
-/

namespace X86.Auto.BumpV

open X86 X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec
open X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Pilot.Bump
  X86.Auto.V

@[expose] public section

variable [AllocModel] {m m' : MachineData}

/-- The owned cells: the callee's window with the return slot, the `Mem`'s header, the counts slice. -/
def ownV (m : MachineData) : List Rng := [(W (cStk - 8) m, stack + cStk), (reg m .rdi, 144), (oOf m, 4 * nOf m)]

/-- The read-only cells: the cells slice. -/
def roV (m : MachineData) : List Rng := [(pOf m, 4 * nOf m)]

/-- **The precondition as views.** -/
structure PreV (m : MachineData) : Prop where
  mem : MemV m.dmem (ownV m) (roV m) (reg m .rdi) (memOf m.dmem (reg m .rdi))
  sp : stack + (cStk - 8) ≤ (rspOf m).toNat
  df : m.df = false
  al : (rspOf m).toNat % 16 = 8
  n0 : 0 < nOf m
  n32 : nOf m < 2 ^ 32

/-- **The postcondition as views**: the `Mem` as `MemW.bump` says, the counts, the callee-saved registers. -/
def PostV (m m' : MachineData) : Prop :=
  MemV m'.dmem (ownV m) (roV m) (reg m .rdi) (MemW.bump (cellsOf m) (memOf m.dmem (reg m .rdi))).2 ∧
    u32s m'.dmem (oOf m) (nOf m) = (MemW.bump (cellsOf m) (memOf m.dmem (reg m .rdi))).1 ∧ Regs m m'

/-- **Every owned or read-only cell** is data memory outside the `Mem`'s blocks (meant for X86/Auto: the first step of
`MemV.call`'s proof). -/
theorem _root_.X86.Auto.V.MemV.out {d : DataMem} {own ro : List Rng} {M : BitVec 64} {mw : MemW}
    (hV : MemV d own ro M mw) :
    ∀ c ∈ own ++ ro, ∀ a, In c a → ¬ InMem d M a ∧ (d.get? a).isSome := fun c hc a ha => by
  have hS := hV.sep
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, hj, e⟩ := List.getElem_of_mem hc
    exact notMem hS (j := j) (by rw [List.append_assoc, List.getElem?_append_left hj, List.getElem?_eq_getElem hj,
      e]) (.inl hj) ha
  · obtain ⟨j, hj, e⟩ := List.getElem_of_mem hc
    exact notMem hS (j := own.length + (memCells d M).length + j) (by
      rw [List.getElem?_append_right (by simp), List.length_append, Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem hj, e]) (.inr (by omega)) ha

theorem PreV.pre (h : PreV m) : BumpPre m := by
  have hS := h.mem.sep
  have hp := List.pairwise_append.mp hS.pw
  have hpw := List.pairwise_cons.mp hp.1
  have hmem : ∀ c ∈ ownV m ++ roV m, c ∈ ownV m ++ memCells m.dmem (reg m .rdi) ++ roV m := fun c hc => by
    simp only [List.mem_append] at hc ⊢
    rcases hc with h | h
    · exact .inl (.inl h)
    · exact .inr h
  have hwo : Ap (W (cStk - 8) m, stack + cStk) (oOf m, 4 * nOf m) := hpw.1 _ (by simp)
  have hho : Ap (reg m .rdi, 144) (oOf m, 4 * nOf m) := (List.pairwise_cons.mp hpw.2).1 _ (by simp)
  have hwc : Ap (W (cStk - 8) m, stack + cStk) (pOf m, 4 * nOf m) := hS.ro _ (by simp [ownV]) _ (by simp [roV])
  have hhc : Ap (reg m .rdi, 144) (pOf m, 4 * nOf m) := hS.ro _ (by simp [ownV]) _ (by simp [roV])
  have hoc : Ap (oOf m, 4 * nOf m) (pOf m, 4 * nOf m) := hS.ro _ (by simp [ownV]) _ (by simp [roV])
  have hpos : 0 < 4 * nOf m := by have := h.n0; omega
  have hhn : 0 < 144 := by omega
  have hO : (oOf m, 4 * nOf m) ∈ ownV m ++ roV m := by simp [ownV]
  have hC : (pOf m, 4 * nOf m) ∈ ownV m ++ roV m := by simp [roV]
  have hW : (W (cStk - 8) m, stack + cStk) ∈ ownV m ++ roV m := by simp [ownV]
  have hcall : MemCallAt m (reg m .rdi) :=
    h.mem.callAt (iM := 1) (iW := 0) (c := (W (cStk - 8) m, stack + cStk)) rfl rfl (wi_refl _) (by decide) h.sp h.df
      h.al
  have hq : ∀ c ∈ ownV m ++ roV m, Ap c (W (cStk - 8) m, stack + cStk) → ∀ q, In c q →
      ¬InMem m.dmem (reg m .rdi) q ∧ ¬Win m q ∧ ¬InRange base size q := fun c hc hcw q hq =>
    ⟨(h.mem.out c hc q hq).1, fun hw => not_in_ap hcw (hS.nw c (hmem c hc)) (hS.nw _ (hmem _ hW)) hq hw,
      fun hb => not_in_apart (hS.nw c (hmem c hc)) base_nw (hS.reg c (hmem c hc)) hq hb⟩
  exact ⟨hcall, h.n0, h.n32, hS.map _ (hmem _ hC), hS.nw _ (hmem _ hC), hS.map _ (hmem _ hO), hS.nw _ (hmem _ hO),
    (ap_symm hho).apart hpos hhn, hq _ hO (ap_symm hwo), (ap_symm hhc).apart hpos hhn, hq _ hC (ap_symm hwc),
    (ap_symm hoc).apart hpos hpos⟩

theorem PostV.of (hv : PreV m) (h : BumpPost m m') : PostV m m' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨(hv.mem.call (F := [(W (cStk - 8) m, stack + cStk), (oOf m, 4 * nOf m)]) (I := [1, 0, 2]) h1 ?_
    ?_).1, h2, h3⟩
  · intro q hq
    rcases hq with hq | hq
    · exact ⟨(W (cStk - 8) m, stack + cStk), by simp, hq⟩
    · exact ⟨(oOf m, 4 * nOf m), by simp, hq⟩
  · exact .cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wi_refl _⟩ .nil))

/-- **`Mem::bump_access_counts`' contract as views.** -/
theorem specV [XHostV] {e : Int64} (h : Spec e BumpPre BumpPost) : Spec e PreV PostV := fun _ hv =>
  (h _ hv.pre).mono fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, PostV.of hv h3⟩

end

end X86.Auto.BumpV
