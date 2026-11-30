module

public import X86.Pilot.FvPHdCall
public import X86.Pilot.FvPNodeImg

/-!
# `leanvm_fv_prove`'s guest: `Program::from`'s precondition

At `AtFrom`'s machine: the stack window 8 below the frame, the slot at 11792 and the compiled program at 1920 in the
frame, the instructions' buffer (fresh since the entry), the image's tables (each item found, not wrapping, apart from
the stack and the registry by `Pre`), the count a power of two at most `2 ^ 30` (`isaPre`).
-/

namespace X86.Pilot.FvPHd

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.DropCoord (szOf)

@[expose] public section

/-- The item at `l` found, not wrapping, at least `n` bytes. -/
noncomputable def itemLe (l : Label) (n : Nat) : Bool :=
  match image.find l with
  | some (ds, a) => decide (a + usizes ds < 2 ^ 64) && decide (n ≤ usizes ds)
  | none => false

/-- The items at `l` and `l'` apart over `n` and `n'` bytes. -/
noncomputable def apartI (l l' : Label) (n n' : Nat) : Bool :=
  match image.find l, image.find l' with
  | some (_, a), some (_, b) => decide (a + n ≤ b ∨ b + n' ≤ a)
  | _, _ => false

/-- The item at `l` below `2 ^ 32`. -/
noncomputable def lowI (l : Label) : Bool :=
  match image.find l with
  | some (_, a) => decide (a < 2 ^ 32)
  | none => false

theorem isa_items : itemLe GPow.mL 8 = true ∧
    itemLe IsaFrom.jtL 48 = true ∧ itemLe KeccakF.rcL 192 = true ∧ itemLe KeccakF.rhoL 100 = true ∧
    itemLe KeccakF.piL 200 = true ∧ apartI GPow.loL GPow.hiL 524288 524288 = true ∧
    apartI KeccakF.rhoL KeccakF.piL 100 200 = true ∧ lowI KeccakF.rcL = true := by decide +kernel

section
variable [XHost] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

omit [XHost] [AllocModel] in
theorem item_le {l : Label} {n : Nat} (h : itemLe l n = true) :
    ∃ ds a, image.find l = some (ds, a) ∧ a + usizes ds < 2 ^ 64 ∧ n ≤ usizes ds := by
  unfold itemLe at h
  split at h
  · rename_i ds a hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨ds, a, hf, h.1, h.2⟩
  · cases h

omit [AllocModel] in
theorem lab_nat (hb : image.AtBinary) {l : Label} {ds : List Directive} {a : Nat} (hf : image.find l = some (ds, a))
    (ha : a < 2 ^ 64) : (Labels.label l).toBitVec.toNat = a := by
  rw [hb.find hf, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]; omega

/-- The call's stack window as a number. -/
theorem k_nat (hpre : Pre K Kn M m) {mc : MachineData} (hsp : rspOf mc = G m - 8#64) :
    (IsaFrom.K mc).toNat = (rspOf m).toNat - 19664 - (stack + 1800) := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  have hkn := hpre.kN
  unfold frame at hkl
  unfold IsaFrom.K
  rw [hsp, toNat_below (by rw [FvPNode.g8_nat hpre]; omega), FvPNode.g8_nat hpre]

/-- **A table of the image** is a source of `Program::from` at its entry. -/
theorem src_item (hpre : Pre K Kn M m) {mc : MachineData} (hsp : rspOf mc = G m - 8#64) (himg : ImageLoaded mc)
    {l : Label} {n : Nat} (hl : ∃ ds a, image.find l = some (ds, a) ∧ a + usizes ds < 2 ^ 64 ∧ n ≤ usizes ds) :
    IsaFrom.Src mc (Labels.label l).toBitVec n := by
  obtain ⟨ds, a, hf, hlt, hle⟩ := hl
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  have hkn := hpre.kN
  unfold frame at hkl
  have hlab := lab_nat hpre.atBinary hf (by omega)
  have hk := k_nat hpre hsp
  have hw := hpre.imgW.find hf
  have hr := hpre.imgR.find hf
  have hb := base_nw
  rw [Apart, hlab] at hw hr
  rw [NoWrap] at hb
  refine ⟨fun i hi => SOCImg.DirsAt.mapped (DataTree.All.find himg hf) i (by omega), by rw [NoWrap, hlab]; omega,
    by rw [Apart, hlab, hk]; omega, by rw [Apart, hlab]; omega⟩

/-- **A frame part** is a source at `Program::from`'s entry. -/
theorem src_fr (hpre : Pre K Kn M m) {mc : MachineData} (hsp : rspOf mc = G m - 8#64) (hk : Kept m.dmem mc.dmem)
    {o n : Nat} (h : o + n ≤ 19664) (hn : 0 < n) : IsaFrom.Src mc (fa m o) n := by
  obtain ⟨hm, hnw⟩ := FvPNode.frm hpre hk h hn
  have hf := FvPNode.fa_nat hpre (o := o) (by omega)
  have hkk := k_nat hpre hsp
  obtain ⟨n1, n2, n3, -⟩ := nums hpre
  have hkl := hpre.kLo
  have hkn := hpre.kN
  unfold frame at hkl
  refine ⟨hm, hnw, ?_, FvPNode.frg hpre h hn⟩
  rw [Apart, hf, hkk]
  omega

omit [XHost] [AllocModel] in
theorem opOk_keep {d d' : DataMem} {a : BitVec 64} (h : IsaFrom.OpOk d a)
    (hs : ∀ i < 4, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : IsaFrom.OpOk d' a := by
  have hb : ∀ o < 4, IsaFrom.byteAt d' a o = IsaFrom.byteAt d a o := fun o ho => by
    unfold IsaFrom.byteAt
    congr 1
    exact wordN_congr fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using hs o ho
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [hb 0 (by omega)]; exact h1, fun e => ?_, fun e => ?_⟩
  · rw [hb 0 (by omega)] at e; rw [hb 1 (by omega)]; exact h2 e
  · rw [hb 0 (by omega)] at e; rw [hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]; exact h3 e

end

end

end X86.Pilot.FvPHd
