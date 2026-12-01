module

public import X86.Pilot.ExpandLin
import all X86.Pilot.ExpandWalks

/-!
# `constraints::expand`'s pool task (`New_call_23`): an even item's store

Back from `reduce` (`AtR`, 208): item `v`'s sixteen words from the frame to its slot, then the next item's head or the
exit (`rStep`). Also the slot as a walk's region (`slot_ok`, `matchSlot`) and the item counter's test (`nextCond`).
-/

namespace X86.Pilot.ExpandStore

open X86.Sym X86.Code.F.New_call_50580ca7 X86.Pilot.ExpandWalks X86.Pilot.ExpandModel X86.Pilot.ExpandInv
  X86.Pilot.ExpandGeo X86.Pilot.ExpandHead X86.Pilot.ExpandCase X86.Pilot.ExpandLin

@[expose] public section

theorem wR_ok2 : (wR.S0.reg .rsi == some (.bin .add .W64 (.load 0 96 8) (.lit 1)) &&
    wR.S0.reg .r15 == some (.load 0 136 8) && wR.S0.reg .rsp == some (.ptr 0 96) &&
    (List.range 16).all (fun w => loadSym wR.S0.mem 1 (8 * w) 8 == .load 0 (416 + 8 * w) 8) &&
    writesWithin wR.S0 [(1, 0, 128)] && wR.S0.regions == [896, 128] &&
    keeps wR.S0 [.rbx, .r12, .rbp]) = true := by decide +kernel

theorem shl7 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 7) = BitVec.ofNat 64 (128 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 7) = 7 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

section
variable [XHostV]

/-- Item `v`'s slot: part of the range's, 32-byte aligned, apart from the frame. -/
theorem slot_ok {m : MachineData} (hpre : Pre m) {v : Nat} (hge : sOf m ≤ v) (hlt : v < eOf m) {d : DataMem}
    (hk : Kept m.dmem d) :
    Mapped d (outV m v) 128 ∧ NoWrap (outV m v) 128 ∧ Apart (FB m) 896 (outV m v) 128 ∧ (outV m v).toNat % 32 = 0 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have tO := (sep hpre).tO
  have u0 := hpre.oNw
  unfold Apart at tO
  unfold NoWrap at u0
  have hb := outV_base hpre hge hlt
  have hal := hpre.oAl
  have hs : (outV m (sOf m)).toNat % 32 = 0 := by
    unfold outV
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨mapped_sub hpre.oMap hpre.oNw (by omega) (by omega) |>.of_kept hk, by unfold NoWrap; omega,
    by unfold Apart; omega, by omega⟩

/-- The frame and item `v`'s slot as a walk's two regions. -/
theorem matchSlot {m : MachineData} (hpre : Pre m) {v : Nat} (hge : sOf m ≤ v) (hlt : v < eOf m) {st : MachineState}
    (hk : Kept m.dmem st.data.dmem) (hsp : rspOf st.data = FB m + BitVec.ofNat 64 96) {x : Sym}
    (hx : x.eval (Env.ofMachine st.data [(FB m, 896), (outV m v, 128)] (fun _ => 0) 0) = outV m v) :
    (Env.ofMachine st.data [(FB m, 896), (outV m v, 128)] (fun _ => 0) 0).WF ∧
      Match (Env.ofMachine st.data [(FB m, 896), (outV m v, 128)] (fun _ => 0) 0)
        ((((init [896, 128] [(.rsp, .ptr 0 96)]).withAlign 0 5).withAlias x 1 0).withAlign 1 5) st.data := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  obtain ⟨hmO, hnO, a1, hal⟩ := slot_ok hpre hge hlt hk
  refine ⟨Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hmO, hnO⟩, trivial⟩ (by simp [a1]), ?_⟩
  have h0 : Match (Env.ofMachine st.data [(FB m, 896), (outV m v, 128)] (fun _ => 0) 0)
      (init [896, 128] [(.rsp, .ptr 0 96)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 96).symm, trivial⟩ trivial trivial trivial
  refine ((h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_).withAlign (r := 1) (k := 5) ?_
  · rw [Env.base_eq (b := FB m) (n := 896) rfl]; omega
  · rw [hx, Env.base_eq (b := outV m v) (n := 128) rfl]
    exact (BitVec.add_zero _).symm
  · rw [Env.base_eq (b := outV m v) (n := 128) rfl]; exact hal

omit [XHostV] in
/-- The item counter's test: `v + 1` against the range's end. -/
theorem nextCond [Labels] {E : Env} {m : MachineData} {v : Nat} (hlt : v < eOf m) {x y : Sym}
    (hx : x.eval E = BitVec.ofNat 64 v) (hy : y.eval E = m.regs.get64 .rdx) {b : Bool}
    (h : (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 x (.lit 1)) y)).eval E = b) : b = !decide (v + 1 = eOf m) := by
  rw [← h]
  show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (x.eval E) (BitVec.ofNat 64 1)) (y.eval E)) = _
  have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  rw [hx, hy]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  rw [bv_beq_ofNat (by omega)]
  rfl

/-- **Back from `reduce`**: item `v`'s words to its slot; the next item's head or the exit. -/
theorem rStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {v : Nat} (st : MachineState)
    (hR : AtR k m v st) : Eventually (stepX) (fun st' => OH k m (v + 1) st' ∨ EX k m st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hR.base
  have hk := hB.fix.kept
  have hge := hR.ge
  have hlt := hR.lt
  obtain ⟨hcl, hbl, hvl⟩ := cb_lt hpre hlt
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have hld : ∀ o, o + 8 ≤ 896 → (Sym.load 0 o 8).eval (Env.ofMachine st.data [(FB m, 896), (outV m v, 128)]
      (fun _ => 0) 0) = fwd m st.data.dmem o := fun o ho => load_eq (r := 0) rfl hmF ho
  have h96 := (hld 96 (by decide)).trans hR.w96
  obtain ⟨hwf, hm⟩ := matchSlot hpre hge hlt hk hB.rsp (x := outA) (by
    show BinOp.apply .add .W64 ((Sym.load 0 136 8).eval _) (BinOp.apply .shl .W64 ((Sym.load 0 96 8).eval _)
      (BitVec.ofNat 64 7)) = _
    rw [hld 136 (by decide), hB.cst.c136, h96, shl7, lt64 (n := v) hvl]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl)
  ok_split wR_ok2 with h_si h_15 h_sp h_out h_ww h_rg h_kp
  have hc : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 96 8) (.lit 1)) (.reg .r12))).eval
      (Env.ofMachine st.data [(FB m, 896), (outV m v, 128)] (fun _ => 0) 0) = b → b = !decide (v + 1 = eOf m) :=
    fun b h => nextCond (y := .reg .r12) hlt h96 hR.r12 h
  have common : ∀ st' : MachineState, Match (Env.ofMachine st.data [(FB m, 896), (outV m v, 128)] (fun _ => 0) 0)
      wR.S0 st'.data → Base m (v + 1) st' := fun st' hm' => by
    have hf := frW hm' hwf h_ww (r := 1) (b := outV m v) (sz := 128) rfl (by decide)
    obtain ⟨hmO, hnO, a1, hal⟩ := slot_ok hpre hge hlt hk
    unfold NoWrap at hnO
    refine base_next hpre hge hlt hB hf (fun p hp => .inr ?_) (fun w hw => ?_)
      ((hm'.regs .rsp _ h_sp).trans (eval_ptr rfl 96)) (keeps_reg hm' h_kp (by simp))
      (keeps_reg hm' h_kp (by simp)) hm'.df (hm'.kept hwf)
    · have := inLim (lo := 0) (hi := 128) (by decide) hp
      rw [inRange_iff (by omega)]
      omega
    · rw [hm'.word hwf (r := 1) (sz := 128) (by rw [h_rg]; rfl) rfl (o := 8 * w) (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp h_out w (List.mem_range.mpr hw)), hld _ (by omega)]
      exact hR.res w hw
  refine walk_then hp wR hwf (by walk_ret) hR.pc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hne : v + 1 ≠ eOf m := fun h => by have := hc _ hcd.1; simp [h] at this
    refine ⟨hpc', by omega, by omega, ?_, (keeps_reg hm' h_kp (by simp)).trans hR.r12, ?_, common st' hm'⟩
    · rw [hm'.regs .rsi _ h_si]
      show BinOp.apply .add .W64 ((Sym.load 0 96 8).eval _) (BitVec.ofNat 64 1) = _
      rw [h96]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    · exact (hm'.regs .r15 _ h_15).trans ((hld 136 (by decide)).trans hB.cst.c136)
  · have hB' := common st' hm'
    have he : v + 1 = eOf m := by
      have := hc _ hcd.1
      by_cases h : v + 1 = eOf m
      · exact h
      · simp [h] at this
    exact ⟨hpc', hB'.rsp, hB'.fix, he ▸ hB'.frame, he ▸ hB'.done⟩

end

end

end X86.Pilot.ExpandStore
