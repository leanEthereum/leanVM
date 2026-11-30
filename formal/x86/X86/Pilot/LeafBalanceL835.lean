module

public import X86.Pilot.LeafBalanceLayerFW
public import X86.Pilot.LeafBalanceW5

/-!
# `prove_balance`: the spare buffers and `grind(0)` (835 to 850, `L835`)

Walk `w835` writes the three spare buffers (frame 544 to 616: capacity 0, pointer 8, length 0) and calls
`grind(ps, 0)`, which writes 648 bytes below the call's return slot and nothing else: `LC` kept (`LC.keep`), the
prover state's bytes and the transcript unchanged.
-/

namespace X86.Pilot.LeafBalanceLayer

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceW5 X86.Code.F.Leaf_prove_balance
open X86.Pilot.StackOpenDefs (at' psOf PsBytes)

@[expose] public section

theorem b0_off (m : MachineData) {o : Nat} (h : 32 ≤ o) : b0 m + BitVec.ofNat 64 o = fa m (o - 32) := by
  obtain ⟨j, rfl⟩ : ∃ j, o = 32 + j := ⟨o - 32, by omega⟩
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, b0_add, Nat.add_sub_cancel_left]
  rfl

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat}

/-- What a callee below the frame and a walk in the frame write, through `Body`, `LC` and the transcript: the stack
only, missing the saves, the fixed words and what `LC` reads. -/
theorem stackStep {m : MachineData} (hpre : Pre C I K m) (hK : 32 ≤ K) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {st st' : MachineState} (h : LC I K m al be point ls st)
    {lim : List (Nat × Nat × Nat)} (hlim : limOk lim = true) {Y : BitVec 64 → Prop}
    (hY : ∀ q, Y q → BW K m q) (hf : SameOutside st.data.dmem st'.data.dmem (fun q => FW m lim q ∨ Y q))
    (hk : Kept st.data.dmem st'.data.dmem) (hrsp : rspOf st'.data = B m) (hrbp : reg st'.data .rbp = reg st.data .rbp)
    (hdf : st'.data.df = st.data.df) (hr12 : reg st'.data .r12 = reg st.data .r12)
    (hr14 : reg st'.data .r14 = reg st.data .r14) :
    LC I K m al be point ls st' ∧ psOf st'.data.dmem (psR m) = psOf st.data.dmem (psR m) := by
  have hbd := h.bd
  have hX : ∀ q, (FW m lim q ∨ Y q) → InRange (Stack K m).1 (Stack K m).2 q := fun q hq =>
    hq.elim (fw_stack hpre hK hlim) fun hy => (hY q hy).1
  have hb' : Body K m st' := LeafBalanceStepKit.Body.stackOnly hpre hbd hX hf hk
    (fun p hp i hi hx => hx.elim (fw_sv hpre hK hlim p hp i hi) fun hy =>
      bw_sv hpre (X := Y) (fun q hq => (hY q hq).2) p hp i hi hy)
    (fun p hp i hi hx => hx.elim (fw_fix hpre hK hlim p hp i hi) fun hy =>
      bw_fix hpre (X := Y) (fun q hq => (hY q hq).2) p hp i hi hy)
    hrsp (hrbp.trans hbd.rbp) (hdf.trans hbd.df)
  have hpsA : ∀ q, PsBytes st.data.dmem (psR m) q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf q fun hx => (hbd.psS q hq).2.1 (hX q hx)
  have hl : ∀ q, live st'.data.dmem q = live st.data.dmem q :=
    live_eq hf fun i hi hx => LeafBalanceStepKit.stack_notBase hpre (hX _ hx) (inRange_add base_nw hi)
  have hh : ∀ q, InRange (at' (psR m) 232) 48 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hf q fun hx => LeafBalanceStepKit.stack_notPs hpre (hX q hx) (StackOpenPs.inR_shift hq (by decide))
  refine ⟨(LC.keep hpre h hb' hf (fun q hq => .inl (hX q hq)) (fun q hq => ?_) (LiveK.of_eq hl)
    (fun q hq => ((ConstraintsProvePs.psBytes_congr hpsA q).mp hq))
    (fun q hq => (LeafBalanceStepKit.psCap_congr hh q).mp hq) hr12 hr14).1, StackOpenPs.psOf_congr hpsA⟩
  rcases hq with hq | hq
  · exact fw_lc hpre hK hlim hq
  · exact bw_lc hpre (hY q hq).2

/-- **The spare buffers and `grind(0)`.** -/
theorem l835 (hK : 656 ≤ K) : L835 C I k K Kc Kg D := by
  intro hp hc m hpre al be point ls st a
  have hbd := a.lc.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega) hbd
  have hB32 : (B m).toNat % 32 = 0 := by rw [g1]; omega
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) (Host.addrOf (k + 850)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have hm : Match E S835 st.data := by match_with using [S835] [hrsp] [hal]
  ok_split w835_ok with kp ax bx si di sp r15 l24 l640 l632 l608 l584 l576 l624 l616 l600 l592 ww rg
  walk_open hp w835 hwf a.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 24, 32), (0, 576, 648)]) :=
    frR hm1 hwf ww (r := 0) rfl rfl
  have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24 := by reg_fast [] []
  have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
    rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
  have hsi : st1.data.regs.get64 .rsi = 0#64 := by rw [reg_of hm1 si]; rfl
  have hSt : (GrindZero.St st1.data).toNat = (B m).toNat - 656 := by
    unfold GrindZero.St; rw [toNat_below (by omega), hs1]; omega
  obtain ⟨sM, sN⟩ := part_ok (stack_mapped hpre hbd) (LeafBalanceStepKit.stack_ok hpre).1 hk1
    (b := GrindZero.St st1.data) (n := 656) (by rw [hSt, g4]; omega) (by rw [hSt, g4, g5]; omega)
  have hP : GrindZero.Pre st1.data := ⟨by show (st1.data.regs.get64 .rsi).toNat % _ = 0; rw [hsi]; rfl, sM, sN⟩
  refine call_leaf hpc1 hc.g0 hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hf2, hsv2, hk2, hdf2⟩ := hq
  have hY : ∀ q, InRange (GrindZero.St st1.data) 648 q → BW K m q := fun q hq => by
    rw [inRange_iff (sN.mono (by decide)), hSt] at hq
    refine ⟨?_, by omega⟩
    rw [inStack_iff hpre, g4, g5]
    omega
  have hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hsv2
  have hrsp2 : rspOf st2.data = B m := by
    rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + 8 = 32 from rfl, b0_add]
  have hrbp : reg st2.data .rbp = reg st.data .rbp :=
    (hcs .rbp rfl).trans (reg_all hm1 kp (q := .rbp) (by simp))
  have hr12 : reg st2.data .r12 = reg st.data .r12 :=
    (hcs .r12 rfl).trans (reg_all hm1 kp (q := .r12) (by simp))
  have hr14 : reg st2.data .r14 = reg st.data .r14 :=
    (hcs .r14 rfl).trans (reg_all hm1 kp (q := .r14) (by simp))
  have hdf : st2.data.df = st.data.df := hdf2.trans hm1.df
  obtain ⟨hlc, hps⟩ := stackStep hpre (by omega) a.lc (by decide) hY (hf1.trans hf2) (hk1.trans hk2) hrsp2 hrbp hdf
    hr12 hr14
  have kw : ∀ o, 576 ≤ o → o + 8 ≤ 648 → word st2.data.dmem (b0 m + BitVec.ofNat 64 o) =
      word st1.data.dmem (b0 m + BitVec.ofNat 64 o) := fun o h1 h2 => hf2.word fun j hj hx => by
    have := (hY _ hx).2
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, X86.Sym.toNat_add_ofNat _ _ (by omega), e0] at this
    omega
  have w1 : ∀ o, 576 ≤ o → o + 8 ≤ 648 → word st2.data.dmem (fa m (o - 32)) =
      (loadSym w835.S0.mem 0 o 8).eval E := fun o h1 h2 => by
    rw [← b0_off m (by omega), kw o h1 h2, hm1.word hwf (r := 0) (sz := 2400) (by rw [rg]; rfl) rfl (by omega)]
  refine .done _ ⟨hpc2, hlc, ?_, fun t ht => ?_, ?_⟩
  · rw [hcs .rbx rfl]
    show st1.data.regs.get64 .rbx = _
    rw [reg_of hm1 bx]
    show E.load 0 80 8 = _
    rw [load_eq (r := 0) rfl fM (by decide), b0_off m (by decide)]
    exact hbd.ws (48, psR m) (by simp [fixW])
  · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
    · exact ⟨(w1 576 (by decide) (by decide)).trans (by rw [l576]; rfl),
        (w1 584 (by decide) (by decide)).trans (by rw [l584]; rfl),
        (w1 592 (by decide) (by decide)).trans (by rw [l592]; rfl)⟩
    · exact ⟨(w1 600 (by decide) (by decide)).trans (by rw [l600]; rfl),
        (w1 608 (by decide) (by decide)).trans (by rw [l608]; rfl),
        (w1 616 (by decide) (by decide)).trans (by rw [l616]; rfl)⟩
    · exact ⟨(w1 624 (by decide) (by decide)).trans (by rw [l624]; rfl),
        (w1 632 (by decide) (by decide)).trans (by rw [l632]; rfl),
        (w1 640 (by decide) (by decide)).trans (by rw [l640]; rfl)⟩
  · obtain ⟨n, hn⟩ := a.cont
    refine ⟨n, ?_⟩
    unfold CT0 at hn ⊢
    rw [hps]
    exact hn

end

end

end X86.Pilot.LeafBalanceLayer
