module

public import X86.Auto.FRWrap

/-!
# `map_collect` wrappers with no `n = 0` test: `dispatch`, the return, the contract

`PoolWrap.lean`'s `dispLeaf`, `bStep` and `retStep` with the registry carried (`InvAL`, `InvDL`), so the contract is
`MCPostL` (`MCW.specN`; on one thread `MCW.specNI`).
-/

namespace X86.Auto

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.DispatchKit X86.Pilot.MallocKit
open X86.End (dispatchLabel stackWin)

@[expose] public section

section
variable [XHost] [AllocModel] {W : MCW} {Q : SlotsFam} {k D : Nat} {m : MachineData}

/-- **A leaf calling `dispatch`**, the registry carried: `MCW.dispLeaf`'s steps, the registry at the cut kept by the
leaf (`leafReg`) and by `dispatch` (`post_reg`). -/
theorem MCW.dispLeafN (hcbf : Q.cb + 16 ≤ W.fsz + 8) (hf16 : W.fsz % 16 = 0) (hpre : MCPre W Q D m) (hL : Q.Laws)
    (hQ : Q.Ok W.fsz (D + Q.S) m)
    {X : Family → MachineData → Prop} (hd : DispSpecX D X)
    (hX : ∀ d G, SD Q W.fsz (D + Q.S) m d G → X (Q.F m) d)
    {J : List (BitVec 64 × Nat)} {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2H k m W.fsz (allocO m W.fsz (D + Q.S) ++ J) A P g st) (hJ : J1 m J)
    (hrs : A.rs = (17, W.fsz + 8) :: MCW.rest Q.cb) (hH : A.heap = []) {σ0 : List (Nat × Sym)} {S : SState}
    {cs : List (SBool × Bool)} {Gt capt : Sym} {trap : Bool}
    (hf : MCW.dLeaf W Q.cb Q.task A σ0 Gt capt trap ⟨cs, S, .call dispatchLabel W.cD.i⟩ = true) {G : BitVec 64}
    (hGv : Gt.eval (A.envAt k g st.data) = G) (hcapv : capt.eval (A.envAt k g st.data) = reg m .rsi)
    (h18g : g 18 = reg m .rsi) (hb : ∀ d : MachineData, Kept st.data.dmem d.dmem → BufE Q.es m d G)
    (h0 : nIn m = 0 → G = BitVec.ofNat 64 W.al) (hJout : ∀ a, InRange G (Q.es * nIn m) a → InOuter J a)
    (hreg : RegB m G (Q.es * nIn m) st.data.dmem)
    {st1 : MachineState} (hl : Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call dispatchLabel W.cD.i⟩ st1)
    (hfs : st1.data.regs.fsBase = m.regs.fsBase) :
    Eventually (stepX) (fun st2 => ∃ J', J1 m J' ∧ ∃ g', At2H k m W.fsz (allocO m W.fsz (D + Q.S) ++ J') W.cD
      (InvDL Q W.al m) g' st2) st1 := by
  simp only [MCW.dLeaf, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, true_and, and_assoc] at hf
  obtain ⟨hok, hlim, hsi, hdx, hS0, hS1, hdi, hG, hcap, hptr, hcopy, h18⟩ := hf
  have hm := hl.1
  have hfc : frameCall A.toCut S W.fsz = true := by
    simp only [callOkO, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hr := hA.rsp_call hm hfc
  have hk := hA.kept.trans (hm.kept hA.wf)
  have hr0 : A.rs[0]? = some (17, W.fsz + 8) := by rw [hrs]; rfl
  have hr1 : A.rs[1]? = some (5, 24) := by rw [hrs]; rfl
  have hlimD : A.dirty.all (fun q => decide (q.1 < 2 ∧ q.2.2 ≤ sizeAt A.toCut q.1)) = true := by
    have := hlim
    rw [List.all_append, Bool.and_eq_true] at this
    exact this.1
  have hlimS : (limOf S).all (fun q => decide (q.1 < 2 ∧ q.2.2 ≤ sizeAt A.toCut q.1)) = true := by
    have := hlim
    rw [List.all_append, Bool.and_eq_true] at this
    exact this.2
  have hK : D + Q.S ≤ stack + (D + Q.S) := by omega
  obtain ⟨hsiv, hdxv⟩ := dispArgs hA hr0 hm hr hsi hdx hpre.lab
  have hn : reg st1.data .rdi = reg m .rsi := by
    rw [MCW.linReg_eval hm hdi, ev_var, vars_envAt, h18g]
  have hGw : word st1.data.dmem (rspOf st1.data + BitVec.ofNat 64 (8 + Q.cb)) = G := by
    rw [frameWord hA hr0 hm hr hS0 (by omega), linEq_eval _ hG, hGv]
  have hbd := hb st1.data (hm.kept hA.wf)
  have hcapw : word st1.data.dmem (outOf m) = reg m .rsi := by
    rw [← BitVec.add_zero (outOf m), show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
      hdrWord hA hr1 hm hS1 (by omega), linEq_eval _ hcap, hcapv]
  have hptrw : ptrOf m st1.data.dmem = G := by
    unfold ptrOf
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hdrWord hA hr1 hm hS1 (by omega), linEq_eval _ hptr, hGv]
  have hE := dispEntry_of hA hJ hpre.w.win hr0 hr1 hH hlim hk (At2H.leafFoot hA hm) hr hfs
  have hcl : ∀ i < Q.cb, st1.data.dmem.get? (dataOf st1.data + BitVec.ofNat 64 i) =
      m.dmem.get? (reg m .rdx + BitVec.ofNat 64 i) := by
    intro i hi
    have hcb : Q.cb ≠ 0 := by omega
    have hcp : copyOk S.mem 0 8 2 0 Q.cb = true := hcopy.resolve_left hcb
    have hx := hpre.clo (by omega)
    have hr2 : A.rs[2]? = some (3, Q.cb) := by rw [hrs]; simp [MCW.rest, hcb]
    have hb0 : (A.regions g)[0]? = some (g 17, W.fsz + 8) := by rw [Cut.regions_get, hr0]; rfl
    have hb2 : (A.regions g)[2]? = some (g 3, Q.cb) := by rw [Cut.regions_get, hr2]; rfl
    have hc := Match.copy hm hcp hb0 (by omega) hb2 hi
    have hst := At2H.keptOut hA hJ hpre.w hr0 hr1 hH hlimD (hpre.ro.map _ hx) (hpre.ro.nw _ hx) (hpre.ro.out _ hx)
      (hpre.ro.win _ hx) (hpre.ro.reg _ hx) i hi
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hpre.ro.map _ hx i hi)
    have g3 : g 3 = reg m .rdx := hA.fixed.regs .rdx
    have g17 : g 17 = rspOf st1.data := by rw [hr, Fixed.frame hA.fixed]
    rw [show dataOf st1.data = rspOf st1.data + BitVec.ofNat 64 8 from hdxv, ← g17, BitVec.add_assoc,
      ← BitVec.ofNat_add, hc, Nat.zero_add]
    show some ((st.data.dmem.get? (g 3 + BitVec.ofNat 64 i)).getD 0) = _
    rw [g3, hst, hv]
    rfl
  have hD : SD Q W.fsz (D + Q.S) m st1.data G :=
    ⟨hE, hdxv, by unfold nOf nIn; rw [hn], hsiv, hcl,
      by rw [show dataOf st1.data = rspOf st1.data + BitVec.ofNat 64 8 from hdxv, BitVec.add_assoc,
        ← BitVec.ofNat_add]; exact hGw, hbd⟩
  have h18' : ∀ d2, gCH σ0 [] [] A W.cD (relinE σ0 A.toCut W.cD.toCut S) (A.envAt k g st.data) d2 18 =
      reg m .rsi := fun _ => by
    rw [gCH_lin (t := .var 18) (by decide) (by decide) h18, ev_var, vars_envAt, h18g]
  have hK' : D + (Q.F m).S ≤ stack + (D + Q.S) := by rw [hL.S]; exact hK
  have hof : ∀ p, (Q.F m).out st1.data 0 (nOf st1.data) p → m.dmem.get? p = none := fun p h =>
    (hD.bf.none ((hD.out0 hL).mp h)).1
  have hreg1 : live st1.data.dmem = live st.data.dmem := leafReg hpre.w hA hr0 hr1 hlimS hm
  exact (At2H.callDispatch hd (Q.F m) hA hJ hpre.w.win hok rfl (by rw [hL.S]; exact hK) hpre.w.al hf16 hl
    (fun _ _ _ hwin => ⟨preF_of hL hQ hpre.w hpre.ro hD hcbf hK hwin, hX _ _ hD⟩)
    (fun a ha => .inr (hJout a ((hD.out0 hL).mp ha)))
    (fun st2 _ hq => ⟨afterDispQ hL hQ hpre.w hD h0 hcapw hptrw hK hq (h18' _), by
      have hP : ptrOf m st2.data.dmem = G := by
        rw [← hptrw]
        exact word_congr fun i hi => post_header hpre.w hE hK' hof hq (inRange_off hpre.w.oNw (o := 8) (by omega))
      have hlv : live st2.data.dmem = live st.data.dmem :=
        (post_reg hpre.w hE hK' (fun p h => (hD.bf.none ((hD.out0 hL).mp h)).2) hq).trans hreg1
      rw [hP]
      refine ⟨by rw [hlv]; exact hreg.1, fun q hq => by rw [hlv]; exact hreg.2.1 q hq, fun q h0 h1 h2 => ?_⟩
      rw [hq.2.1 q fun h => h.elim (fun h => h1 ((hD.out0 hL).mp h)) fun h => below_frame hpre.w hE.rsp hK' h0 h,
        leaf_fresh hpre.w hA hr0 hr1 hlimS hm h0]
      exact hreg.2.2 q h0 h1 h2⟩)).mono
    fun _ ⟨J', hJ', h⟩ => ⟨J', hJ', _, h⟩

/-- **Back from the allocator**: `MCW.bStep`, the registry carried. -/
theorem MCW.bStepN (hp : Placed W.code k) (hx : ExtFs) (hF : W.FactsN Q) (hpre : MCPre W Q D m) (hL : Q.Laws)
    (hQ : Q.Ok W.fsz (D + Q.S) m) {X : Family → MachineData → Prop} (hd : DispSpecX D X)
    (hX : ∀ d G, SD Q W.fsz (D + Q.S) m d G → X (Q.F m) d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m W.fsz (allocO m W.fsz (D + Q.S) ++ []) W.cA (MCW.InvAL Q.es m) g st)
    (hfs : st.data.regs.fsBase = m.regs.fsBase) :
    Eventually (stepX) (fun st2 => ∃ J, J1 m J ∧ ∃ g, At2H k m W.fsz (allocO m W.fsz (D + Q.S) ++ J) W.cD
      (InvDL Q W.al m) g st2) st := by
  obtain ⟨⟨h18, hn0, h19, hnw, hmap, hreg, hfr0⟩, hRB⟩ := hA.p
  have hes := hpre.nes
  have hB0 := At2H.heapToOut hA hF.hrA (T := []) (e := MCW.blk Q.es) hF.hpA (x := g 19) (l := Q.es * nIn m) (by
    simp only [MCW.blk, ev_var, ev_bin, ev_lit, vars_envAt, ap_mul, h18, Prod.mk.injEq, true_and]
    unfold nIn at hes ⊢
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hn0) hes),
      Nat.mul_comm]
    exact Nat.mod_eq_of_lt hes) hF.posA
  have hB : At2H k m W.fsz (allocO m W.fsz (D + Q.S) ++ bytesJ (g 19) (Q.es * nIn m)) W.cB (MCW.InvAL Q.es m) g st := by
    rw [List.append_nil] at hB0
    exact hB0
  have h18' : (Sym.var 18).eval (W.cB.envAt k g st.data) = reg m .rsi := by rw [ev_var, vars_envAt, h18]
  have h19' : (Sym.var 19).eval (W.cB.envAt k g st.data) = g 19 := by rw [ev_var, vars_envAt]
  refine At2H.walkAll hx hp hB hF.wB fun ⟨cs, S, s⟩ hf st1 hl hfs1 => ?_
  cases s with
  | call l i =>
    have hf' := hf
    simp only [MCW.dLeaf, Bool.and_eq_true, beq_iff_eq, and_assoc] at hf'
    obtain ⟨rfl, rfl, -⟩ := hf'
    exact MCW.dispLeafN hF.cbf hF.f16 hpre hL hQ hd hX hB (J1.bytes hfr0) hF.rsA rfl hf h19' h18' h18
      (fun _ hk => .inr ⟨hnw, hmap.of_kept hk, hreg, hfr0⟩) (fun h => absurd h (by omega))
      (fun a ha => inOuter_bytesJ hnw ha) hRB hl (hfs1.trans hfs)
  | stuck i =>
    simp only [MCW.dLeaf, Bool.true_and, Bool.or_eq_true] at hf
    refine leafNo (fun hc => ?_) st1 hl
    have h1 : (MCW.zC (.var 19)).eval (W.cB.envAt k g st.data) = true := by
      rcases hf with h | h
      · exact condsOk_mem hc h
      · have h' := condsOk_mem hc h
        simp only [SBool.eval, Bool.not_eq_false'] at h'
        exact h'
    rw [MCW.zC_eval, h19'] at h1
    exact h19 (beq_iff_eq.mp h1)
  | «at» i => simp [MCW.dLeaf] at hf
  | ret a => simp [MCW.dLeaf] at hf
  | out l => simp [MCW.dLeaf] at hf

/-- **Back from `dispatch`**: `MCW.retStep`, the registry carried to `MCPostL`. -/
theorem MCW.retStepN (hp : Placed W.code k) (hx : ExtFs) (hF : W.FactsN Q) (hpre : MCPre W Q D m) (hL : Q.Laws)
    {J : List (BitVec 64 × Nat)} (hJ : J1 m J) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m W.fsz (allocO m W.fsz (D + Q.S) ++ J) W.cD (InvDL Q W.al m) g st) :
    Eventually (stepX) (fun st' => st'.pc = X86.retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      MCPostL Q.es W.al W.fsz (D + Q.S) Q.R m st'.data) st := by
  obtain ⟨⟨h18, hcap, hz, hfr, hit⟩, hRB⟩ := hA.p
  have hr0 : W.cD.rs[0]? = some (17, W.fsz + 8) := by rw [hF.rsD]; rfl
  have hr1 : W.cD.rs[1]? = some (5, 24) := by rw [hF.rsD]; rfl
  refine At2H.walkAll hx hp hA hF.wD fun ⟨cs, S, s⟩ hf st1 hl _ => ?_
  cases s with
  | ret a =>
    simp only [MCW.rLeaf, Bool.and_eq_true, beq_iff_eq, and_assoc] at hf
    obtain ⟨hok, hlim, hS1, hl0, hl8, hl16⟩ := hf
    refine leafRetW hA (ws := [1]) hok (fun st' hm _ h1 h2 h3 h4 => ⟨h1, h2, ?_⟩) st1 hl
    have hP : ptrOf m st'.data.dmem = ptrOf m st.data.dmem := hdrKeep hA hr1 hm hS1 (o := 8) (by omega) hl8
    have hkeep : ∀ a, m.dmem.get? a = none → st'.data.dmem.get? a = st.data.dmem.get? a :=
      fun a ha => leaf_fresh hpre.w hA hr0 hr1 hlim hm ha
    have hH : W.cD.H k g st.data = [] := by simp [Cut2H.H, heapOf, hF.hpD]
    have hlv : live st'.data.dmem = live st.data.dmem := leafReg hpre.w hA hr0 hr1 hlim hm
    refine ⟨⟨?_, ?_, fun hn => hP.trans (hz hn), fun hn => ?_, fun i hi => ?_, h4.mono fun a h =>
      mc_frame hpre.w hJ hr1 hA.fixed (by rwa [hH] at h), h3⟩, ?_⟩
    · rw [← hcap, ← BitVec.add_zero (outOf m), show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
      exact hdrKeep hA hr1 hm hS1 (by omega) hl0
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hdrWord hA hr1 hm hS1 (by omega),
        linEq_eval _ hl16, ev_var, vars_envAt, h18]
    · obtain ⟨hnw, hf, hmap, hg⟩ := hfr hn
      rw [hP]
      exact ⟨hnw, hf, hmap.of_kept (hm.kept hA.wf), hg⟩
    · have hn : 0 < nIn m := by omega
      obtain ⟨-, hf, -, -⟩ := hfr hn
      rw [hP]
      refine hL.R m i _ _ _ (fun j hj => hkeep _ ?_) (hit i hi)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hf _ (by
        have : i + 1 ≤ nIn m := hi
        have := Nat.mul_le_mul_left Q.es this
        rw [Nat.mul_add, Nat.mul_one] at this
        omega)
    · rw [hP]
      refine ⟨by rw [hlv]; exact hRB.1, fun q hq => by rw [hlv]; exact hRB.2.1 q hq, fun q h0 h1 h2 => ?_⟩
      rw [hkeep q h0]
      exact hRB.2.2 q h0 h1 h2
  | «at» i => simp [MCW.rLeaf] at hf
  | call l i => simp [MCW.rLeaf] at hf
  | out l => simp [MCW.rLeaf] at hf
  | stuck i => simp [MCW.rLeaf] at hf

/-- **A wrapper with no `n = 0` test**: from its decided code facts (`okN`), `n > 0`, the family's laws and
obligations, the allocator's contract and `dispatch`'s, `MCPostL`. -/
theorem MCW.specN (hp : Placed W.code k) (hx : ExtFs) (hok : W.okN Q.es Q.cb Q.task = true) (hL : Q.Laws)
    {X : Family → MachineData → Prop} (hd : DispSpecX D X) {Pw : MachineData → Prop}
    (hP : ∀ m, Pw m → MCPre W Q D m ∧ 0 < nIn m) (hQ : ∀ m, Pw m → Q.Ok W.fsz (D + Q.S) m)
    (hX : ∀ m, Pw m → ∀ d G, SD Q W.fsz (D + Q.S) m d G → X (Q.F m) d)
    (hmal : W.rust = false → Spec (Labels.label "malloc") MallocPre (Success MallocPost))
    (hra : W.rust = true → Spec (Labels.label W.alloc) RustAlloc.Pre (NonNull RustAlloc.Post)) :
    Spec (Host.addrOf k) Pw (MCPostL Q.es W.al W.fsz (D + Q.S) Q.R) :=
  fun m hw => have hpre := (hP m hw).1
  have hF := MCW.factsN hok
  bindFs hx (MCW.entryN hp hx hF hpre (hP m hw).2 hmal hra) fun _ ⟨_, hA⟩ hfs =>
    (MCW.bStepN hp hx hF hpre hL (hQ m hw) hd (hX m hw) hA hfs).bind
      fun _ ⟨_, hJ, _, hD⟩ => MCW.retStepN hp hx hF hpre hL hJ hD

/-- **On one thread**: `MCPreI`, `n > 0`. -/
theorem MCW.specNI (hp : Placed W.code k) (hx : ExtFs) (hok : W.okN Q.es Q.cb Q.task = true) (hL : Q.Laws)
    (hd : DispatchKit.DispatchSpecI D) {Pw : MachineData → Prop} (hP : ∀ m, Pw m → MCPreI W Q D m ∧ 0 < nIn m)
    (hQ : ∀ m, Pw m → Q.Ok W.fsz (D + Q.S) m)
    (hmal : W.rust = false → Spec (Labels.label "malloc") MallocPre (Success MallocPost))
    (hra : W.rust = true → Spec (Labels.label W.alloc) RustAlloc.Pre (NonNull RustAlloc.Post)) :
    Spec (Host.addrOf k) Pw (MCPostL Q.es W.al W.fsz (D + Q.S) Q.R) :=
  MCW.specN hp hx hok hL (DispSpecX.ofI hd) (fun m h => ⟨(hP m h).1.toPre, (hP m h).2⟩) hQ
    (fun m h d G hD => inline_ofQ hL (hQ m h) (hP m h).1.toPre.w (hP m h).1.amb (hP m h).1.no (hP m h).1.io
      (hP m h).1.it hD (MCW.factsN hok).cbf (by omega))
    hmal hra

/-- **A wrapper with no `n = 0` test over a standard family, on one thread.** -/
theorem MCW.specNStdI {S es cb : Nat} {task : Label} {ro : MachineData → List (BitVec 64 × Nat)}
    {Rd R : MachineData → Nat → DataMem → BitVec 64 → Prop} (hp : Placed W.code k) (hx : ExtFs)
    (hok : W.okN es cb task = true) (hd : DispatchKit.DispatchSpecI D) (hF : W.StdFam es cb task D S ro Rd R)
    (hmal : W.rust = false → Spec (Labels.label "malloc") MallocPre (Success MallocPost))
    (hra : W.rust = true → Spec (Labels.label W.alloc) RustAlloc.Pre (NonNull RustAlloc.Post)) :
    Spec (Host.addrOf k) (fun m => MCPreI W (SlotsFam.std S es cb task ro Rd R) D m ∧ 0 < nIn m)
      (MCPostL es W.al W.fsz (D + S) R) :=
  MCW.specNI (Q := SlotsFam.std S es cb task ro Rd R) hp hx hok (SlotsFam.std_laws hF.hR) hd (fun _ h => h)
    (fun m h => SlotsFam.std_ok (hF.hT m h.1) hF.hloc (hF.hRd m h.1)) hmal hra

end

end

end X86.Auto
