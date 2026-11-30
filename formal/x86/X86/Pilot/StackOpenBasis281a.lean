module

public import X86.Pilot.StackOpenBasis281Defs
public import X86.Pilot.StackOpenHead143
public import X86.Pilot.StackOpenWalksB

/-!
# `stack_open::open`'s basis: `lambda` (`b281a`, cut 281 to 283)

Walk `w281b` (`movq 104(%rsp), %rdi`, `ps` from the frame's values, the call), then `sample` by its contract as in
`h143a` (its window inside the precondition's stack for `K ≥ 368`), the challenge held or drawn (`sample_runs2`): the
program's first move (`restBasis_eq`), `lambda` in RDX:RAX.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksB X86.Code.F.Stack_open_open X86.Pilot.StackOpenHead

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **`lambda`.** -/
theorem b281a {C : Callees} {K k : Nat} (hp : Placed code k) (hK : 368 ≤ K)
    (hs : Spec (Labels.label sampL) Sample.Pre Sample.Post) : B281a C K k := by
  intro m hpre phi st a
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := a.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) (Host.addrOf (k + 283)).toBitVec
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := a.bd.rsp.trans (bG hpre)
  have hm : Match E S281b st.data := by match_with using [S281b] [hrsp] [hG, hal, h0, h8, hGa]
  walk_keep hp w281b hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w281b_ok with kp di sp l24 ww rg
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 8) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 5456) (lo := 24) (hi := 32) rfl (gN.mono (by decide)) (by decide)
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := by reg_fast [] []
  have hs1 : (rspOf st1.data).toNat = (rspOf m).toNat - 5424 := by
    rw [hsp1, toNat_add_ofNat _ _ (by omega), hG]; omega
  have hself : Sample.selfOf st1.data = psP m := by
    refine (reg_of hm1 di).trans ?_
    show E.load 0 136 8 = _
    rw [load_eq rfl (gM.of_kept hk) (by decide)]
    have := a.fw (104, psP m) (by simp [frameWs, headWs])
    rwa [show B m + BitVec.ofNat 64 104 = G m + BitVec.ofNat 64 136 from aG hpre 104] at this
  have hcf1 : CallFrame (mE m) (B m) (svWs m) st1.data := cf_ofG hpre (CallFrame.walk (cf_toG hpre a.bd.cf) hm1 hwf ww
    (r := 0) (sz := 5456) rfl (by simp [wordsAvoid, shiftWs, svWs]) fun q hq hne => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact absurd rfl hne)
  -- `sample`'s window and the round constants
  have hF : (Sample.F st1.data).toNat = (rspOf m).toNat - 5728 := by
    unfold Sample.F; rw [toNat_below (by omega), hs1]; omega
  obtain ⟨fM, fN, -⟩ := stackPartE hpre (b := Sample.F st1.data) (n := 312) (by omega) (by omega)
  have hpS := hpre.psS
  have hpN := hpre.psN
  have hpG := hpre.psG
  unfold Apart at hpS
  rw [hS1, hS2] at hpS
  unfold NoWrap at hpN
  have hro : RO K m (KeccakF.tbl KeccakF.rcL) 192 := hpre.ro .rc trivial
  obtain ⟨-, rN, rS, -, rP⟩ := hro
  have rS' := rS
  unfold Apart at rS'
  rw [hS1, hS2] at rS'
  have hSn : NoWrap (Stack K m).1 (Stack K m).2 := by unfold NoWrap; rw [hS1, hS2]; omega
  have eG : ∀ o, o < 5456 → (G m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 5448 + o := fun o ho => by
    rw [toNat_add_ofNat _ _ (by omega), hG]
  have hG24 : ∀ q, InRange (G m + BitVec.ofNat 64 24) 8 q → InRange (Stack K m).1 (Stack K m).2 q :=
    fun q h => stack_in hpre (by rw [eG 24 (by decide)]; omega) (by rw [eG 24 (by decide)]; omega) h
  have hFS : ∀ q, InRange (Sample.F st1.data) 312 q → InRange (Stack K m).1 (Stack K m).2 q :=
    fun q h => stack_in hpre (by rw [hF]; omega) (by rw [hF]; omega) h
  have hrc := rc_at hpre a.bd
  have hl : KeccakF.rcBytes.length = 192 := by decide +kernel
  have hP : Sample.Pre st1.data := by
    refine ⟨?_, ?_, by omega, fM.of_kept (hk.trans hk1), fN, ?_, fun j hj => ?_, rN, ?_, ?_⟩
    · rw [hself]; exact ((psME hpre).mono (by decide)).of_kept (hk.trans hk1)
    · rw [hself]; exact hpre.psN.mono (by decide)
    · rw [hself]; unfold Apart; rw [hF]; omega
    · rw [← hrc j hj]
      exact hf1 _ fun h => not_inRange_of_apart rS rN hSn (hl ▸ hj) (hG24 _ h)
    · rw [hself]; exact rP.mono (Nat.le_refl _) (by decide)
    · unfold Apart; rw [hF]; omega
  -- `sample`'s frame
  let X : BitVec 64 → Prop := fun q => InRange (psP m) 232 q ∨ InRange (Sample.F st1.data) 312 q
  have sfr : ∀ d', Sample.Post st1.data d' → SameOutside st1.data.dmem d'.dmem X := fun d' hq => by
    obtain ⟨-, hH, hN, -⟩ := hq
    rcases Nat.mod_two_eq_zero_or_one (Sample.tagOf st1.data) with h | h
    · refine (hN h).2.2.2.2.2.mono fun q hq => ?_
      rw [hself] at hq
      rcases hq with hq | hq
      · exact .inl hq
      · exact .inr (Nat.lt_of_lt_of_le hq (by decide))
    · refine (hH h).2.2.mono fun q hq => ?_
      rw [hself] at hq
      exact .inl (Nat.lt_of_lt_of_le hq (by decide))
  have hXS : ∀ q, X q → ¬InRange (Stack K m).1 (Stack K m).2 q → InRange (psP m) 232 q := fun q h hn =>
    h.elim id fun h' => absurd (hFS q h') hn
  refine CallFrame.step hcf1 hpc1 hs hP (X := X) (fun d' hq => ⟨sfr d' hq, hq.2.2.2⟩) ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ⟨pair (reg st2.data .rdx) (reg st2.data .rax), ?_⟩
  · intro p hp j hj
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨o1, o2⟩ : 5368 ≤ p.1 ∧ p.1 ≤ 5416 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, bG hpre, BitVec.add_assoc, ← BitVec.ofNat_add]
    have eo := eG (32 + (p.1 + j)) (by omega)
    rintro (h | h)
    · rw [inRange_iff (by omega), eo] at h; omega
    · rw [inRange_iff fN, hF, eo] at h; omega
  have hf2 := sfr _ hq
  have hk2 : Kept st1.data.dmem st2.data.dmem := hq.2.2.2.2.1
  have hk12 : Kept st.data.dmem st2.data.dmem := hk1.trans hk2
  have hf12 : SameOutside st.data.dmem st2.data.dmem
      (fun q => InRange (G m + BitVec.ofNat 64 24) 8 q ∨ X q) := hf1.trans hf2
  -- what the step writes: the stack and the state's first 232 bytes
  have hWS : ∀ q, (InRange (G m + BitVec.ofNat 64 24) 8 q ∨ X q) →
      InRange (Stack K m).1 (Stack K m).2 q ∨ InRange (psP m) 232 q := fun q h => by
    rcases h with h | h | h
    · exact .inl (hG24 q h)
    · exact .inr h
    · exact .inl (hFS q h)
  have hnG : ∀ q, (InRange (G m + BitVec.ofNat 64 24) 8 q ∨ X q) → ¬InRange base size q := fun q h hb => by
    have hb' := hb
    rw [inRange_iff base_nw] at hb'
    have gS := hpre.stk.wG
    unfold Apart at gS hpG
    rcases hWS q h with h' | h'
    · rw [inRange_iff hSn, hS1, hS2] at h'
      have : (W (FR + 48 + K) m).toNat = (Stack K m).1.toNat := rfl
      rw [this, hS1] at gS
      unfold FR at gS
      omega
    · rw [inRange_iff (by omega)] at h'
      omega
  have hl2 : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q :=
    fun q _ => live_eq hf12 (fun i hi h => hnG _ h (inRange_add base_nw hi)) q
  have kw : ∀ o, 32 ≤ o → o + 8 ≤ 5456 →
      word st2.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf12.word fun j hj h => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      have eo := eG (o + j) (by omega)
      rcases h with h | h | h
      · rw [inRange_iff (by rw [eG 24 (by decide)]; omega), eG 24 (by decide), eo] at h; omega
      · rw [inRange_iff (by omega), eo] at h; omega
      · rw [inRange_iff fN, hF, eo] at h; omega
  have hWb : ∀ q, (InRange (G m + BitVec.ofNat 64 24) 8 q ∨ X q) → Wb m st.data.dmem q := fun q h => by
    rcases hWS q h with h' | h'
    · exact .inr (.inr (stack_some hpre h'))
    · refine .inr (.inr ?_)
      have := hpre.psM (q - psP m).toNat (Nat.lt_of_lt_of_le h' (by decide))
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  have hcfg : CfgF m st2.data.dmem := by
    refine CfgAt.move a.cfg (hf12.mono hWb) hk12 hl2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals rw [aG hpre]
    all_goals exact kw _ (by decide) (by decide)
  have hclv : ClV m st2.data.dmem := by
    refine ClV.keep a.clv (hf12.mono hWb) hk12 hl2 ?_ ?_ ?_
    all_goals rw [aG hpre]
    all_goals exact kw _ (by decide) (by decide)
  obtain ⟨dg, hdg⟩ := a.sep
  have hsep1 := hdg.keep hf1 fun q h => .inr (hG24 q h)
  have hsep2 := hsep1.keep hf2 fun q h => h.elim .inl fun h' => .inr (hFS q h')
  have hps1 : psOf st1.data.dmem (psP m) = psOf st.data.dmem (psP m) := hdg.psOf hpre (hf1.mono hG24)
  have hrun := sample_runs2 hself (((psME hpre).mono (by decide)).of_kept (hk.trans hk1)) (hpre.psN.mono (by decide))
    hq (hsep2.stream.trans hsep1.stream.symm) (hsep2.merkle.trans hsep1.merkle.symm)
  rw [hps1] at hrun
  have hc := a.cont
  rw [restBasis_eq] at hc
  have hc2 := Cont.bind hc hrun
  have hphi : esAt st2.data.dmem (at' (B m) 3320) 128 = phi := by
    rw [← a.phiAt]
    refine esAt_congr fun o ho => ?_
    rw [aG hpre, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact kw _ (by omega) (by omega)
  · refine ⟨hpc2, ⟨⟨by rw [hsp2, hsp1, BitVec.add_assoc, bG hpre]; rfl, hcf2,
      (a.bd.fr.trans hf12).mono fun q h => ?_,
      fun q hq h1 h2 => (hl2 q (a.bd.ko q (fun h => h.elim h1 h2) hq)).trans (a.bd.lv q hq h1 h2),
      psOk_keep2 a.bd.psOk (fun q hq => hf12 q fun h => ?_) hk12 hl2,
      Reg0Alloc.regInv_same a.bd.ri (live_eq hf12 fun i hi h => hnG _ h (inRange_add base_nw hi)) hk12,
      OodK.stepW hpre a.bd.ood hf12 fun q h => by
        rcases hWS q h with h' | h'
        · exact .inl h'
        · exact .inr (.inr (.inr (.inl (Nat.lt_of_lt_of_le h' (by decide)))))⟩, hcfg, hclv,
      ⟨dg, hsep2⟩, fw_keep a.fw fun o ho => by have := fwO_le o ho; rw [aG hpre]; exact kw _ (by omega) (by omega),
      hphi⟩, rfl, hc2⟩
    · rcases h with h | h
      · exact h
      · rcases hWS q h with h' | h'
        · exact .inr (.inl h')
        · exact .inl (Nat.lt_of_lt_of_le h' (by decide))
    · have hq' := hq
      rw [inRange_iff (by simp only [at']; rw [toNat_add_ofNat _ _ (by omega)]; omega)] at hq'
      simp only [at'] at hq'
      rw [toNat_add_ofNat _ _ (by omega)] at hq'
      rcases hWS q h with h' | h'
      · rw [inRange_iff hSn] at h'
        omega
      · rw [inRange_iff (by omega)] at h'
        omega

end

end

end X86.Pilot.StackOpenBasis
