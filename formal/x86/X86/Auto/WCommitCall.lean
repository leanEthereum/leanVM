module

public import X86.Auto.WCommitEntry
public import X86.Auto.EvArith
public import X86.Auto.CallKit
public import X86.Auto.Pool
public import X86.Auto.ViewSpec
public import X86.Auto.WCommitArith
public meta import X86.Auto.WCommitWalks
public meta import X86.Sym

namespace X86.Auto.WCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Whir_commit_5f76cc46

@[expose] public section

section
variable [XHostV] [AllocModel] {k SX : Nat} {m : MachineData}

omit [AllocModel] in
/-- A trap leaf at an entry that walks to the call refutes by its conditions. -/
theorem leafNoFs {env : Env} {k : Nat} {cs : List (SBool × Bool)} {S : SState} {s : Stop}
    {Q : MachineState → Prop} {P : Prop} (h : CondsOk env cs → False) :
    ∀ st', Leaf.Holds env k ⟨cs, S, s⟩ st' → P → Eventually (stepX) Q st' := fun st' hl _ => leafNo h st' hl

/-- `commit_words`' contract, with `Amb`. -/
abbrev CW (SX : Nat) : Prop :=
  Spec (Labels.label X86.Code.F.Whir_commit_words_41efdcb8.sym)
    (fun m => X86.Pilot.WhirCommit.Pre SX m ∧ Amb (1128 + SX) m) (X86.Pilot.SOCS0.CWPost0 SX)

omit [XHostV] [AllocModel] in
theorem winSplit {r : BitVec 64} {K : Nat} (hK : K ≤ r.toNat) (hc : r.toNat + 8 ≤ 2 ^ 64) {a : BitVec 64}
    (h : InRange (r - BitVec.ofNat 64 K) (K + 8) a) :
    InRange (r - BitVec.ofNat 64 K) K a ∨ InRange r 8 a := by
  have hr : (r - BitVec.ofNat 64 K).toNat = r.toNat - K := toNat_below hK
  have hn : r.toNat + 8 ≤ 2 ^ 64 ∨ True := Or.inr trivial
  have ha := a.isLt
  have hrl := r.isLt
  rw [inRange_iff (by omega)] at h
  rcases Nat.lt_or_ge a.toNat r.toNat with h1 | h1
  · left; rw [inRange_iff (by omega)]; omega
  · right; rw [inRange_iff hc]; omega

theorem entryE (hp : Placed code k) (hx : ExtFs) (hcw : CW SX) (hv : PreV SX m) (ha : Amb (1160 + SX) m)
    (hS : stack + 304 ≤ SX) :
    Eventually (stepX) (fun st => ∃ J g, J1 m J ∧ At2H k m 32 (Ow SX m ++ J) cA (IA SX m) g st) ⟨m, Host.addrOf k⟩ := by
  have hE := entry0 (k := k) hv hS
  have h7 := hv.ln7
  have hl1 := hv.lir1
  have hn1 := hv.nl1
  have hn64 := hv.nl64
  have hsh := hv.shr_nl
  have hsl := hv.shl_nl
  unfold lnOf at h7
  unfold lirOf at hl1
  unfold reg at hsh hsl h7 hl1
  refine At2H.walkFs hx hp hE wE (by walk_ret) ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro st' hl hfs
    refine leafNo (fun hc => ?_) st' hl
    auto_vc []
  · intro st' hl hfs
    refine leafNo (fun hc => ?_) st' hl
    auto_vc []
  · intro st' hl hfs
    refine leafNo (fun hc => ?_) st' hl
    auto_vc []
    exact hc.1 (by rw [hsh, hsl])
  · intro st' hl hfs
    refine leafNo (fun hc => ?_) st' hl
    have h1 := hc.1
    ev_arith at h1
    simp only [Fixed.rdx hE.fixed, Fixed.rcx hE.fixed] at h1
    exact h1 (by have := hv.nl_pred; unfold reg at this; exact this)

  · intro st1 hl hfs1
    have hm := hl.1
    reg_of hm .rcx as hcx
    reg_of hm .r8 as hr8
    reg_of hm .r9 as hr9
    simp only [Fixed.rdx hE.fixed, Fixed.rcx hE.fixed, Fixed.r8 hE.fixed] at hcx hr9
    have hrsp : rspOf st1.data = rspOf m - BitVec.ofNat 64 32 := by
      rw [show rspOf st1.data = _ from At2H.argP hm (r := 0) (j := 17) (sz := 40) rfl .rsp 0 (by decide +kernel),
        At2H.frameBase hE, BitVec.add_zero]
    have hdi : st1.data.regs.get64 .rdi = m.regs.get64 .rdi :=
      (At2H.argP hm (r := 1) rfl .rdi 0 (by decide +kernel)).trans (by rw [BitVec.add_zero, Fixed.rdi hE.fixed])
    have hsi := At2H.regKept hE hm (r := .rsi) (by decide +kernel)
    have hdx := At2H.regKept hE hm (r := .rdx) (by decide +kernel)
    fr_word hE hm 8 as hw8 with (Fb m)
    fr_word hE hm 16 as hw16 with (Fb m)
    have hwr := At2H.leafFr hE rfl hm (by decide +kernel)
    have hk : Kept m.dmem st1.data.dmem := hE.kept.trans (hm.kept hE.wf)
    have hsp := hv.sp
    have hrl := (rspOf m).isLt
    have hWc : (Wc SX m).toNat = (rspOf m).toNat - (1160 + SX) := toNat_below hsp
    have hF : (Fb m).toNat = (rspOf m).toNat - 32 := toNat_below (by omega)
    have hwr' : Wr SX m st1.data.dmem := hwr.mono fun a h => by
      obtain ⟨c, hc, h⟩ := h
      rw [List.mem_singleton.mp hc] at h
      have h' : InRange (Fb m) 32 a := h
      rw [inRange_iff (by omega)] at h'
      show InRange (Wc SX m) (1160 + SX) a
      rw [inRange_iff (by omega)]
      omega
    have h8e : reg m .r8 = BitVec.ofNat 64 (lirOf m) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (reg m .r8).isLt).symm
    have hmap : Mapped st1.data.dmem (Fb m + 16#64) 8 :=
      mapped_sub (hv.cell0.1.of_kept hk) hv.cell0.2.1 (by
        rw [toNat_add_ofNat _ _ (by omega)]; omega) (by
        rw [toNat_add_ofNat _ _ (by omega)]; omega)
    have c : CallAt SX m st1.data :=
      { rsp := hrsp, df := (hm.df.trans hE.df).trans hv.df, rdi := hdi, rsi := hsi, rdx := hdx,
        rcx := by show st1.data.regs.get64 .rcx = _; rw [hcx]; exact hsh
        r8 := hr8
        r9 := by show st1.data.regs.get64 .r9 = _; rw [hr9]; exact hv.r9
        lir := by rw [hrsp]; exact hw8.trans ((Fixed.r8 hE.fixed).trans h8e)
        lm := by rw [hrsp]; exact byte_of_word_one hmap hw16
        kept := hk, wr := hwr' }
    have hreg := liveD hv c
    have hnwW := hv.cell0.2.1
    have hsw : (End.stackWin (1160 + SX) m).toNat = (rspOf m).toNat - (1160 + SX) := toNat_below hsp
    have hnwS : NoWrap (End.stackWin (1160 + SX) m) (1160 + SX + 8) := by unfold NoWrap at hnwW ⊢; omega
    have hamb : Amb (1128 + SX) st1.data := by
      refine Amb.sub (K := 1160 + SX) ha hfs1 (fun i hi => hwr' _ fun h => ?_) (hwr' _ fun h => ?_)
        (fun q n hq => .inl (by rw [← hreg]; exact hq)) (by unfold NoWrap at hnwS; exact hnwS)
        ?_ ?_
      · exact not_in_apart ha.numNw hnwS ha.numWin (DispatchKit.inRange_self ha.numNw hi)
          (InRange.mono (show InRange (End.stackWin (1160 + SX) m) (1160 + SX) _ from h) (by omega))
      · exact ha.inTaskWin (InRange.mono (show InRange (End.stackWin (1160 + SX) m) (1160 + SX) _ from h) (by omega))
      · show (Wc SX m).toNat ≤ (rspOf st1.data - BitVec.ofNat 64 (1128 + SX)).toNat
        rw [toNat_below (by rw [c.rsp_nat (by omega)]; omega), c.rsp_nat (by omega)]; omega
      · show (rspOf st1.data - BitVec.ofNat 64 (1128 + SX)).toNat + (1128 + SX + 8) ≤ (Wc SX m).toNat + (1160 + SX + 8)
        rw [toNat_below (by rw [c.rsp_nat (by omega)]; omega), c.rsp_nat (by omega)]; omega
    have hcs : stack + cw SX = 1128 + SX := stack_cw hS
    refine (At2H.callV hE J1.nil (win hv hS) hcw callOk rfl (K := 1128 + SX) (by omega) hl
      (fun _ => ⟨preC hv c, hamb⟩) (G := [(rspOf st1.data, 8), (outP m, 64)])
      (fun d2 hq => ⟨⟨hq.1.1.2.1.mono fun a h => ?_, hq.1.1.2.2.2.1⟩, hq.1.1.2.2⟩) (fun c' hc' a ha' => ?_)
      (fun st2 hq => ⟨resC hv c hq.1.1.1, memC hv c hq⟩)).mono fun _ h => h
    · have hrn := c.rsp_nat (m := m) (d := st1.data) (by omega)
      rcases h with h | h | h | h
      · refine .inl ⟨(outP m, 64), by simp, ?_⟩
        have e : X86.Pilot.WhirCommit.outOf st1.data = outP m := hdi
        rw [e] at h
        exact h
      · have h' : InRange (rspOf st1.data - BitVec.ofNat 64 (1128 + SX)) (1128 + SX + 8) a :=
          InRange.mono h (by omega)
        rcases winSplit (by omega) (by omega) h' with h1 | h1
        · exact .inl ⟨_, List.mem_cons_self .., h1⟩
        · exact .inl ⟨(rspOf st1.data, 8), by simp, h1⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl
      · refine At2H.inLim0 hE rfl (lo := 0) (hi := 8) (by simp) (by decide) ?_
        rw [show V.fb m 32 + BitVec.ofNat 64 0 = rspOf st1.data by rw [hrsp, BitVec.add_zero]]
        simpa using ha'
      · refine At2H.inLimR hE (r := 1) (j := 5) (sz := 64) rfl (lo := 0) (hi := 64) (by simp) (by decide) ?_
        rw [Fixed.rdi hE.fixed, BitVec.add_zero]
        exact ha'

omit [AllocModel] in
/-- The leaf's state: memory as at the cut when the walk writes nothing (meant for X86/Auto). -/
theorem leafEqW {fsz : Nat} {m0 : MachineData} {O : List (BitVec 64 × Nat)} {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}
    {d : MachineData} (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S d) (h0 : limOf S = []) :
    ∀ a, d.dmem.get? a = st.data.dmem.get? a := fun a =>
  hm.sameOutside_within hA.wf (writesWithin_limOf S) a fun ⟨q, hq, _⟩ => by rw [h0] at hq; cases hq

/-- **The return**: `PostV` from the invariant, the leaf writing nothing. -/
theorem retA (hp : Placed code k) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 32 (Ow SX m ++ J) cA (IA SX m) g st) : Eventually (stepX) (RetV SX m) st := by
  obtain ⟨hres, hmem⟩ := id hA.p
  refine hA.walk hp wA (by walk_ret) ⟨leafRetW hA (ws := [1]) retOk fun st' hm _ h1 h2 h3 _ => ?_, trivial⟩
  have heq := leafEqW hA hm (by decide +kernel)
  have hdm : st'.data.dmem = st.data.dmem :=
    Std.ExtHashMap.ext_getElem? fun a => by simpa [Std.ExtHashMap.get?_eq_getElem?] using heq a
  refine ⟨h1, h2, ?_, ?_, h3⟩
  · rw [hdm]; exact hres
  · rw [hdm]; exact hmem

/-- **`commit`'s contract** from `commit_words`'. -/
theorem spec (hp : Placed code k) (hx : ExtFs) (hcw : CW SX) (hS : stack + 304 ≤ SX) :
    Spec (Host.addrOf k) (fun m => PreV SX m ∧ Amb (1160 + SX) m) (PostV SX) := fun _ ⟨hv, ha⟩ =>
  (entryE hp hx hcw hv ha hS).bind fun _ ⟨_, _, _, hA⟩ => retA hp hA

end

end

end X86.Auto.WCommit
