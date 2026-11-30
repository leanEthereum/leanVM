module

public import X86.Pilot.NodeAggLists

/-!
# `Node::__aggregate_with`: `claim_lists`' precondition at the call

At the call (`AtCall`): the stack `claim_lists` and its `__rust_alloc` use lies in the window; `out` is the frame's
48 bytes at 704; `&claims` is child `i` (its words the entry's, `child_word1`); each nonempty source slice is the
child's vector's block (`VecAt`), a read-only range apart from the window, the registry and (`Pre.roAll`) the child.
-/

namespace X86.Pilot.NodeAggStepLists

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {K Kc D : Nat} {m : MachineData}

/-- The call's machine's numbers. -/
theorem call_nums (hc : Calls F Kc D) (hpre : Pre K Kc F m) {i : Nat} {B : BitVec 64} {st : MachineState}
    {d : MachineData} (h : AtCall K m i B st d) :
    (rspOf d).toNat = (R0 m).toNat + 24 ∧
    (RustAllocKit.WR 176 d).toNat = (R0 m).toNat + 24 - (stack + 208) ∧ stack + 208 ≤ (R0 m).toNat + 24 := by
  obtain ⟨h1, h2, h3, -, -, -, hr, -⟩ := geo hpre
  have hkc := hc.kc
  have hd24 : (rspOf d).toNat = (R0 m).toNat + 24 := by
    rw [h.sp, toNat_add_ofNat _ _ (by omega_only [hr, h3])]
  have hlo : stack + 208 ≤ (R0 m).toNat + 24 := by omega_only [hr, h1, h2, hkc]
  have e := toNat_below (x := rspOf d) (c := stack + 32 + 176) (by omega_only [hd24, hlo])
  refine ⟨hd24, ?_, hlo⟩
  unfold RustAllocKit.WR
  omega_only [e, hd24]

/-- Child `i`'s words at the call are the entry's. -/
theorem call_child (hpre : Pre K Kc F m) {i : Nat} {B : BitVec 64} {st : MachineState} {d : MachineData}
    (h : AtCall K m i B st d) {o : Nat} (ho : o + 8 ≤ 160) :
    word d.dmem (chA m i + BitVec.ofNat 64 o) = word m.dmem (chA m i + BitVec.ofNat 64 o) :=
  child_word1 hpre h.bd h.f1 (by decide) h.lt ho

/-- `claim_lists`' arguments' values at the call: the lengths and sources of child `i`'s vectors. -/
theorem call_args (hpre : Pre K Kc F m) {i : Nat} {B : BitVec 64} {st : MachineState} {d : MachineData}
    (h : AtCall K m i B st d) :
    ClaimLists.l1 d = word m.dmem (chA m i + BitVec.ofNat 64 16) ∧ ClaimLists.n1 d = lenAt m.dmem (chA m i) ∧
    ClaimLists.src1 d = ptrAt m.dmem (chA m i) ∧
    ClaimLists.l2 d = word m.dmem (chA m i + 24#64 + BitVec.ofNat 64 16) ∧
    ClaimLists.n2 d = lenAt m.dmem (chA m i + 24#64) ∧ ClaimLists.src2 d = ptrAt m.dmem (chA m i + 24#64) := by
  have hcl : ClaimLists.cl d = chA m i := h.rsi
  have e1 : ClaimLists.l1 d = word m.dmem (chA m i + BitVec.ofNat 64 16) := by
    unfold ClaimLists.l1; rw [hcl]; exact call_child hpre h (o := 16) (by decide)
  have e2 : ClaimLists.l2 d = word m.dmem (chA m i + 24#64 + BitVec.ofNat 64 16) := by
    unfold ClaimLists.l2; rw [hcl, call_child hpre h (o := 40) (by decide)]
    exact congrArg (fun x => word m.dmem x) (add_ofNat_add _ 24 16)
  refine ⟨e1, by unfold ClaimLists.n1; rw [e1]; rfl, ?_, e2, by unfold ClaimLists.n2; rw [e2]; rfl, ?_⟩
  · unfold ClaimLists.src1; rw [hcl]; exact call_child hpre h (o := 8) (by decide)
  · unfold ClaimLists.src2; rw [hcl, call_child hpre h (o := 32) (by decide)]
    exact congrArg (fun x => word m.dmem x) (add_ofNat_add _ 24 8)

/-- **`claim_lists`' precondition** at the call. -/
theorem clPre (hc : Calls F Kc D) (hpre : Pre K Kc F m) {i : Nat} {B : BitVec 64} {st : MachineState}
    {d : MachineData} (h : AtCall K m i B st d) : ClaimLists.Pre d := by
  have hB := h.bd
  have hi := h.lt
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  obtain ⟨hd24, hWR, hlo⟩ := call_nums hc hpre h
  obtain ⟨-, en1, es1, -, en2, es2⟩ := call_args hpre h
  have hkc := hc.kc
  have hsz := hc.sz
  have hal := hpre.al
  have hk01 : Kept m.dmem d.dmem := hB.ko.trans h.k1
  have hout : ClaimLists.outOf d = fa m 704 := h.rdi
  have hcl : ClaimLists.cl d = chA m i := h.rsi
  have hfa : (fa m 704).toNat = (G m).toNat + 704 := fa_nat hpre (by decide)
  obtain ⟨wM, wN, wG⟩ := win_kept hpre hk01 (b := RustAllocKit.WR 176 d) (n := stack + 40 + 176)
    (by rw [hWR]; omega_only [hr, hw, h1, h2, hkc, hlo]) (by rw [hWR]; omega_only [hr, hlo, h3])
  obtain ⟨-, -, oG⟩ := win_kept hpre hk01 (b := fa m 704) (n := 48) (by rw [hfa]; omega_only [hg, hw, h1, h2])
    (by rw [hfa]; omega_only [hg, h1, h2])
  have hO : Mapped d.dmem (fa m 704) 48 := by
    rw [← r0_fa]; exact ((r0_map hpre hk01).1).shift (by decide)
  -- The children.
  have hCm := ro_kept hpre hB (r := (chP m, 160 * nCh m)) roL_c
  have hCn := (hpre.roMap (chP m, 160 * nCh m) roL_c).2
  obtain ⟨-, ca2, -⟩ := ro_ap hpre (r := (chP m, 160 * nCh m)) roL_c (by dsimp only; omega)
  have caG := hpre.roSep (chP m, 160 * nCh m) roL_c (base, size) (by simp [wrL]) (by dsimp only; omega)
    (by dsimp only; omega)
  dsimp only at hCm hCn ca2 caG
  unfold Apart at ca2 caG
  unfold NoWrap at hCn
  have hci : (chA m i).toNat = (chP m).toNat + 160 * i := by
    unfold chA; exact toNat_add_ofNat _ _ (by omega_only [hCn, hi])
  have hcs : (chA m i + 24#64).toNat = (chP m).toNat + 160 * i + 24 := by
    rw [toNat_add_ofNat _ _ (by omega_only [hCn, hi, hci]), hci]
  obtain ⟨cM, cN⟩ := part_ok hCm (by unfold NoWrap; omega_only [hCn]) h.k1 (b := chA m i) (n := 48)
    (by omega_only [hci]) (by omega_only [hci, hi])
  -- A nonempty source slice.
  have srcOf : ∀ v : BitVec 64, VecAt m.dmem v 64 → blkR m.dmem v 64 ∈ roL m →
      (chP m).toNat ≤ v.toNat → v.toNat + 24 ≤ (chP m).toNat + 160 * nCh m → lenAt m.dmem v ≠ 0 →
      ClaimLists.Src d (ptrAt m.dmem v) (lenAt m.dmem v) := fun v hv hrv a b hn => by
    have hle := hv.le
    have hc0 : capAt m.dmem v ≠ 0 := by omega_only [hle, hn]
    obtain ⟨-, -, pM, pN, pG, pV⟩ := hv.own hc0
    have hr0 : (blkR m.dmem v 64).2 ≠ 0 := by
      show blkAt m.dmem v 64 ≠ 0
      unfold blkAt; rw [ite_eq_right hc0]; omega_only [hc0]
    have hbr : blkR m.dmem v 64 = (ptrAt m.dmem v, capAt m.dmem v * 64) := by
      unfold blkR blkAt; rw [ite_eq_right hc0]
    have pW := hpre.roSep _ hrv (W K m, stack + K + 8) (by simp [wrL]) hr0 (by dsimp only; omega_only [h1])
    have hne : blkR m.dmem v 64 ≠ (chP m, 160 * nCh m) := fun e => by
      rw [hbr] at e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      unfold Apart at pV
      rw [e1, e2] at pV
      omega_only [pV, a, b, hi]
    have pC := sep_mem hpre.roAll hrv roL_c hne hr0 (by dsimp only; omega_only [hi])
    rw [hbr] at pW pC
    dsimp only at pW pC
    unfold Apart at pW pC pG
    have pN' := pN
    unfold NoWrap at pN'
    refine ⟨(pM.of_kept hk01).mono (by omega_only [hle]), pN.mono (by omega_only [hle]), ?_, ?_, ?_, ?_⟩
    · unfold Apart; rw [hWR]; omega_only [pW, hle, hw, hr, h1, h2, hkc, hlo]
    · unfold Apart; omega_only [pG, hle]
    · rw [hout]; unfold Apart; rw [hfa]; omega_only [pW, hle, hw, hg, h1, h2, h3]
    · rw [hcl]; unfold Apart; rw [hci]; omega_only [pC, hle, hi]
  obtain ⟨hvX, hvS, -⟩ := hpre.vecs.2.2 i hi
  have hbX := hvX.le
  have hcX := hvX.capOk
  have hbS := hvS.le
  have hcS := hvS.capOk
  refine ⟨⟨by omega_only [hd24, hlo], wM, wN, wG, h.df.trans (hB.df.trans hpre.df)⟩,
    by rw [hd24, hr]; omega_only [hal, h1, h2], by rw [en1]; omega_only [hbX, hcX], by rw [en2]; omega_only [hbS, hcS],
    by rw [hout]; exact hO, ?_, ?_, by rw [hout]; exact oG, by rw [hcl]; exact cM, by rw [hcl]; exact cN, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hout]; unfold NoWrap; rw [hfa]; omega_only [hg, h1, h2, h3]
  · rw [hout]; unfold Apart; rw [hfa, hWR]; omega_only [hg, hr, hlo, h1, h2]
  · rw [hcl]; unfold Apart; rw [hci, hWR]; omega_only [ca2, hci, hi, hw, hr, h1, h2, hkc, hlo]
  · rw [hcl]; unfold Apart; rw [hci]; omega_only [caG, hi]
  · rw [hout, hcl]; unfold Apart; rw [hfa, hci]; omega_only [ca2, hi, hw, hg, h1, h2, h3]
  · intro hn; rw [en1] at hn; rw [en1, es1]
    exact srcOf _ hvX (roL_x hi) (by omega_only [hci]) (by omega_only [hci, hi]) hn
  · intro hn; rw [en2] at hn; rw [en2, es2]
    exact srcOf _ hvS (roL_s hi) (by omega_only [hcs]) (by omega_only [hcs, hi]) hn

end

end X86.Pilot.NodeAggStepLists
