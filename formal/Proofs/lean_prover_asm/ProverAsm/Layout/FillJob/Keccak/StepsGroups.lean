module

public import ProverAsm.Layout.FillJob.Keccak.StepsCopy
public import ProverAsm.Layout.FillJob.Keccak.BlockWalksK

/-!
# `KECCAK`'s block closure: the copy's test and the groups' `memset`

`cC1`: past the copy, the groups' count `n & 60` (`grSym`) in RBX; no group (`n < 4`) to `cR`, else to the first
group's head `cGr 0`. `cGr q`: `memset` of the 4-way lanes (`1760(%rsp)`, 800 bytes) to `cM1 q`. `cP q`: no step
stops there (its facts are `False`, `preFact`).
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Model.Witness.Tables (runRows)
open ProverAsm.Contract.Layout.FillJobKeccak (code frameSize bufOff FrameAt)

@[expose] public section

/-! ## The facts past the gather, kept -/

/-- `n & 60` (32 bits) for `n ≤ 32`: `4 ⌊n/4⌋`. -/
theorem grSym_eval [Kraken.Labels] {E : Env} {n : Nat} (hn : n ≤ 32) (h : E.vars 1006 = BitVec.ofNat 64 n) :
    grSym.eval E = BitVec.ofNat 64 (4 * (n / 4)) := by
  simp only [grSym, Sym.eval, h]
  interval_cases n <;> decide +kernel

/-- `cC1`'s test: `n & 60` is zero exactly for `n < 4`. -/
theorem grCond_eval [Kraken.Labels] {E : Env} {n : Nat} (hn : n ≤ 32) (h : E.vars 1006 = BitVec.ofNat 64 n) :
    (SBool.cmp .eq .W32 grSym (.lit 0)).eval E = decide (n < 4) := by
  simp only [grSym, SBool.eval, Sym.eval, h]
  interval_cases n <;> decide +kernel

section
variable [Host] {k : Nat} {J : Job}

omit [Host] in
/-- **Past the gather, the facts at another state**: the common facts and the words there, the frame from `3592`
the same. -/
theorem OAt.keep [Kraken.Labels] {p : Nat} {g g' : Nat → BitVec 64} {m m' : MachineData} (h : OAt J p g m)
    (hC : Common J g' m') (hW : PostW J g')
    (hs : ∀ o, o < frameSize → 3592 ≤ o →
      m'.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) = m.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o)) :
    OAt J p g' m' := by
  obtain ⟨⟨-, hlt, -, hbuf⟩, hL, hO, hp⟩ := h
  have hr : runRows = 32 := rfl
  refine ⟨⟨hC, hlt, hW, buf_keep hbuf fun i hi => hs _ (by simp only [bufOff, frameSize, hr] at hi ⊢; omega)
    (by simp only [bufOff]; omega)⟩, lanes_keep hL fun i hi => hs _ (by simp only [frameSize]; omega) (by omega),
    fun j hj i hi => ?_, hp⟩
  have h := hO j hj i hi
  have : j < 32 := hj
  rw [lanesBytes_length] at hi
  rw [add_off] at h ⊢
  rw [hs _ (by simp only [frameSize]; omega) (by omega)]
  exact h

omit [Host] in
/-- `PostW` with its ghosts kept. -/
theorem PostW.keep [Kraken.Labels] {g g' : Nat → BitVec 64} (h : PostW J g)
    (hk : ∀ x ∈ [1006, 1007, 1040, 1043, 1117], g' x = g x) : PostW J g' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨(hk _ (by decide)).trans h1, (hk _ (by decide)).trans h2, (hk _ (by decide)).trans h3,
    (hk _ (by decide)).trans h4, (hk _ (by decide)).trans h5⟩

omit [Host] in
theorem mem_postKeep {x : Nat} (h : x ∈ [1006, 1007, 1040, 1043, 1117]) : x ∈ postKeep :=
  List.mem_append_right _ h

omit [Host] in
theorem keepG_postKeep {x : Nat} (h : x ∈ keepG) : x ∈ postKeep :=
  List.mem_append_left _ (List.mem_cons_of_mem 17 h)

/-! ## The table's entries -/

omit [Host] in
theorem node_cGr : ∀ q < 8, node (67 + 4 * q) = cGr q := by
  intro q hq
  interval_cases q <;> rfl

omit [Host] in
theorem node_cM1 : ∀ q < 8, node (68 + 4 * q) = cM1 q := by
  intro q hq
  interval_cases q <;> rfl

omit [Host] in
theorem node_cP : ∀ q < 8, node (69 + 4 * q) = cP q := by
  intro q hq
  interval_cases q <;> rfl

omit [Host] in
theorem node_cA : ∀ q < 8, node (70 + 4 * q) = cA q := by
  intro q hq
  interval_cases q <;> rfl

omit [Host] in
theorem preFact_cGr [Kraken.Labels] (J : Job) {q : Nat} (hq : q < 8) :
    preFact J (67 + 4 * q) = GrAt J q false := by
  unfold preFact
  simp only [show ¬ 67 + 4 * q = 0 by omega, show ¬ 67 + 4 * q = 1 by omega, show ¬ 67 + 4 * q < 66 by omega,
    show ¬ 67 + 4 * q = 66 by omega, show 67 + 4 * q < 99 by omega, show (67 + 4 * q - 67) % 4 = 0 by omega,
    show (67 + 4 * q - 67) / 4 = q by omega, ↓reduceIte]

omit [Host] in
theorem preFact_cM1 [Kraken.Labels] (J : Job) {q : Nat} (hq : q < 8) :
    preFact J (68 + 4 * q) = GrAt J q true := by
  unfold preFact
  simp only [show ¬ 68 + 4 * q = 0 by omega, show ¬ 68 + 4 * q = 1 by omega, show ¬ 68 + 4 * q < 66 by omega,
    show ¬ 68 + 4 * q = 66 by omega, show 68 + 4 * q < 99 by omega, show (68 + 4 * q - 67) % 4 = 1 by omega,
    show (68 + 4 * q - 67) / 4 = q by omega, ↓reduceIte]

omit [Host] in
theorem preFact_cP [Kraken.Labels] (J : Job) {q : Nat} (hq : q < 8) :
    preFact J (69 + 4 * q) = fun _ _ => False := by
  unfold preFact
  simp only [show ¬ 69 + 4 * q = 0 by omega, show ¬ 69 + 4 * q = 1 by omega, show ¬ 69 + 4 * q < 66 by omega,
    show ¬ 69 + 4 * q = 66 by omega, show 69 + 4 * q < 99 by omega, show (69 + 4 * q - 67) % 4 = 2 by omega,
    ↓reduceIte]

omit [Host] in
theorem preFact_cA [Kraken.Labels] (J : Job) {q : Nat} (hq : q < 8) :
    preFact J (70 + 4 * q) = AAt J q := by
  unfold preFact
  simp only [show ¬ 70 + 4 * q = 0 by omega, show ¬ 70 + 4 * q = 1 by omega, show ¬ 70 + 4 * q < 66 by omega,
    show ¬ 70 + 4 * q = 66 by omega, show 70 + 4 * q < 99 by omega, show (70 + 4 * q - 67) % 4 = 3 by omega,
    show (70 + 4 * q - 67) / 4 = q by omega, ↓reduceIte]

omit [Host] in
theorem preFact_cR [Kraken.Labels] (J : Job) : preFact J 99 = OAt J (4 * (J.n / 4)) := by
  simp [preFact]

/-! ## The steps -/

/-- **`cC1`'s step**: no group (`n < 4`) to `cR`, else to the first group's head. -/
theorem step_cC1 (hJ : Start J) (hp : Placed code k) {fact : Job → Nat → (Nat → BitVec 64) → MachineData → Prop}
    (hf : FactOk fact) : StepOk fact k J 66 := by
  intro g st hA
  rw [show node 66 = cC1 from rfl, hf J 66 (by decide), preFact_cC1] at hA
  obtain ⟨hC, hlt, hW, -⟩ := hA.p.1
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  obtain ⟨-, hn32, -⟩ := Job.n_bounds hJ hlt
  have hn32' : J.n ≤ 32 := hn32
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hpre.2.2.2.2.1.1; have := hJ.s8; omega
  have h32 : (rspOf J.m0).toNat % 32 = 0 := hpre.1.1
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  obtain ⟨hm0, hk0, hm1, hk1, hs1⟩ := leaf_cC1
  set E := cC1.envAt k g st.data with hE
  have u1006 : E.vars 1006 = BitVec.ofNat 64 J.n := hW.1
  have hsame : ∀ {S : SState} {d : MachineData}, S.mem = [] → Match E S d → ∀ a, d.dmem.get? a = st.data.dmem.get? a :=
    fun hS hm a => hm.sameOutside_within hA.wf (writesWithin_nil hS []) a fun ⟨_, hq, _⟩ => List.not_mem_nil hq
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wC1 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no group: to `cR`
    have h := hc.1
    dsimp only at h
    have hg := grCond_eval (E := E) hn32' u1006
    simp only [grSym] at hg
    rw [hg] at h
    have hn4 : J.n < 4 := of_decide_eq_true h
    set σ := kσ cC1 cR wC1.S0
    have ek : ∀ x ∈ postKeep, gOf σ E x = g x := fun x hx => gOf_svKeep hk0 (env := E) hx
    have hbase : (cR.envAt k (gOf σ E) st'.data).base 0 = Fragment.fragBase J.m0 := by
      rw [Env.base_eq (b := gOf σ E 17) (n := frameSize + 8) (by show (cR.regions _)[0]? = _; rw [Cut.regions_get]; rfl),
        ek 17 (by decide), h17]
    refine .done _ (.inr ⟨99, _, hA.next (B := cR) (σ := σ) (p := pOf edgeCap cC1 cR) (lim := dirtyAll)
      hm hpc edge_cC1_cR_0 (fresh2_none (by decide +kernel)) (fun q hq => (List.not_mem_nil hq).elim)
      (align_ok h32 h8 hnw hbase)
      (fun a h => .inl (by
        rcases inLim_append.mp (h.resolve_right id) with h | h <;>
          exact inLim_keep (A := cC1) (B := cR) rfl rfl rfl rfl (ek 17 (by decide)) (ek 21 (by decide)) h)) ?_,
      by simp only [μ, preCuts_length, show (99 : Nat) < 100 by decide, show (66 : Nat) < 100 by decide, ↓reduceIte]; omega⟩)
    rw [hf J 99 (by decide), preFact_cR, show 4 * (J.n / 4) = 0 by omega]
    exact OAt.keep hA.p (common_leaf hJ hA rfl hC hm (writesWithin_nil hm0 _) fun x hx => ek x (keepG_postKeep hx))
      (hW.keep fun x hx => ek x (mem_postKeep hx)) fun o _ _ => hsame hm0 hm _
  · -- the first group's head
    have h := hc.1
    dsimp only at h
    have hg := grCond_eval (E := E) hn32' u1006
    simp only [grSym] at hg
    rw [hg] at h
    have hn4 : ¬ J.n < 4 := of_decide_eq_false h
    set σ := kσ cC1 (cGr 0) wC1.S1
    have ek : ∀ x ∈ postKeep, gOf σ E x = g x := fun x hx => gOf_svKeep hk1 (env := E) hx
    have e101 : gOf σ E 101 = BitVec.ofNat 64 (4 * (J.n / 4)) :=
      (gOf_of_sv (sv_of_svIs hs1 (List.mem_singleton_self _))).trans (grSym_eval hn32' u1006)
    have hbase : ((cGr 0).envAt k (gOf σ E) st'.data).base 0 = Fragment.fragBase J.m0 := by
      rw [Env.base_eq (b := gOf σ E 17) (n := frameSize + 8)
        (by show ((cGr 0).regions _)[0]? = _; rw [Cut.regions_get]; rfl), ek 17 (by decide), h17]
    refine .done _ (.inr ⟨67, _, hA.next (B := cGr 0) (σ := σ) (p := pOf edgeCap cC1 (cGr 0)) (lim := dirtyAll)
      hm hpc edge_cC1_cGr0_1 (fresh2_none (by decide +kernel)) (fun q hq => (List.not_mem_nil hq).elim)
      (align_ok h32 h8 hnw hbase)
      (fun a h => .inl (by
        rcases inLim_append.mp (h.resolve_right id) with h | h <;>
          exact inLim_keep (A := cC1) (B := cGr 0) rfl rfl rfl rfl (ek 17 (by decide)) (ek 21 (by decide)) h)) ?_,
      by simp only [μ, preCuts_length, show (67 : Nat) < 100 by decide, show (66 : Nat) < 100 by decide, ↓reduceIte]; omega⟩)
    rw [hf J 67 (by decide), show (67 : Nat) = 67 + 4 * 0 from rfl, preFact_cGr J (by decide)]
    refine ⟨OAt.keep hA.p (common_leaf hJ hA rfl hC hm (writesWithin_nil hm1 _) fun x hx => ek x (keepG_postKeep hx))
      (hW.keep fun x hx => ek x (mem_postKeep hx)) fun o _ _ => hsame hm1 hm _, by omega, ?_, fun h => nomatch h⟩
    rw [e101, Nat.mul_zero, Nat.sub_zero]

/-- **`cGr q`'s step**: `memset` of the 4-way lanes, to `cM1 q`. -/
theorem step_cGr_of (hJ : Start J) (hp : Placed code k) {Sm : Nat} (hms : MemsetSpec Sm) (hSm : Sm + 8 ≤ J.S)
    {q : Nat} {lv : List Leaf} (hw : run code jt cuts (cGr q).i (cGr q).S = some lv) (hck : GrOk q lv = true)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 (cGr q) (GrAt J q false) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k J.m0 8 J.Out H0 (cM1 q) (GrAt J q true) g' st') st := by
  obtain ⟨hO, hq4, h101, -⟩ := hA.p
  obtain ⟨hC, hlt, hW, -⟩ := hO.1
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hpre.2.2.2.2.1.1; have := hJ.s8; omega
  have h32 : (rspOf J.m0).toNat % 32 = 0 := hpre.1.1
  have hkg := hC.2.2
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  have h21 : g 21 = addrOf gPowTablesLabel := hkg 21 (by decide)
  have hr0 := Fragment.region0 hA (size := frameSize) rfl st.data
  have hck' := List.all_eq_true.mp hck
  refine At2.walk hp hA hw (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf st1 hH => ?_)
  · have h := hck' lf hlf
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1.1.1.1.1.1.1]
    rfl
  obtain ⟨hm, -, hpc⟩ := hH
  have h := hck' lf hlf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs, hok⟩, hpo⟩, hkp⟩, hrdi⟩, hrsi⟩, hrdx⟩, hrsp⟩, hwb⟩ := h
  rw [hs] at hpc
  set E := (cGr q).envAt k g st.data with hE
  set σ := cσ cRes (cGr q) (cM1 q) lf.S
  have hfind : ∀ x ∈ postKeep ++ [101], cRes.find? (fun q => q.2 == x) = none := by decide
  have ek : ∀ (d : MachineData), ∀ x ∈ postKeep ++ [101], gC σ cRes [] E d x = g x :=
    fun d x hx => (gC_of_find (hfind x hx)).trans (gOf_svKeep hkp (env := E) hx)
  have hrsp1 : rspOf st1.data = Fragment.fragBase J.m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hr0]
    exact BitVec.add_zero _
  have hC1 : Common J g st1.data := common_leaf hJ hA rfl hC hm (writesWithin_widen hwb le_rfl (by decide)) fun _ _ => rfl
  have hs1 : ∀ o, o < frameSize → st1.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) =
      st.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) := fun o ho =>
    frame_same hJ hA rfl hm hwb ho (.inr (by omega))
  refine (memset_call hms hSm hJ hA rfl rfl ((hkg 22 (by decide)).trans rfl) rfl
    (fun a h => (show KCut (cGr q) from ⟨rfl, rfl, rfl, rfl, rfl⟩).dirty_cases hJ hA h21 h) hC.2.1 hm hpc
    (o := 1760) (n := 800) (P' := GrAt J q true) (A := cGr q) (B := cM1 q) (σ := σ) (res := cRes)
    (p := pOf edgeCap (cGr q) (cM1 q)) (by rw [hrdi]; rfl) hrsi hrdx hrsp (by decide) (by decide) hok hpo ?_
    (fun d q hq => absurd hq List.not_mem_nil) ?_ ?_).mono fun st2 h => ⟨_, h⟩
  · intro d a h
    rcases inLim_append.mp h with h | h
    · rcases inLim_append.mp h with h | h <;>
        exact inLim_keep (A := cGr q) (B := cM1 q) rfl rfl rfl rfl (ek d 17 (by decide)) (ek d 21 (by decide)) h
    · exact inLim_keep (A := cGr q) (B := cM1 q) rfl rfl rfl rfl (ek d 17 (by decide)) (ek d 21 (by decide))
        (inLim_dirty0 (l := []) (lo := 1768) (hi := 2568) (by decide) (inLim_append.mpr (.inr h))
          fun q hq => absurd hq List.not_mem_nil)
  · intro d
    refine align_ok h32 h8 hnw ?_
    rw [Env.base_eq (b := gC σ cRes [] E d 17) (n := frameSize + 8)
      (by show ((cM1 q).regions _)[0]? = _; rw [Cut.regions_get]; rfl), ek d 17 (by decide), h17]
  · intro st2 hk2 hdf2 hz hso2
    have h9 := frame_off_toNat hJ (o := 1760) (by decide)
    have hb9 : (rspOf J.m0 + BitVec.ofNat 64 1760).toNat + 800 ≤ 2 ^ 64 := by
      rw [h9]
      unfold NoWrap at hnw
      simp only [frameSize] at hnw
      omega
    have hs2 : ∀ o, o < frameSize → 3592 ≤ o →
        st2.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) = st.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) :=
      fun o ho h3 => by
        refine (hso2 _ fun h' => h'.elim (fun h' => ?_) (frame_not_scratch hJ hSm hrsp1 ho)).trans (hs1 o ho)
        rw [ProverX64V3Clmul.Runtime.inRange_iff hb9, h9, frame_off_toNat hJ ho] at h'
        omega
    refine ⟨OAt.keep hO (common_call hJ hSm hrsp1 hC1 hk2
        (W := fun a => InRange (rspOf J.m0 + BitVec.ofNat 64 1760) 800 a) (fun a ha => ?_) hso2
        (hdf2.trans hC1.2.1.symm) fun x hx => ek _ x (List.mem_append_left _ (keepG_postKeep hx)))
      (hW.keep fun x hx => ek _ x (List.mem_append_left _ (mem_postKeep hx))) hs2, hq4,
      (ek _ 101 (by decide)).trans h101, fun _ => hz⟩
    have hfnw := hJ.frame_noWrap
    unfold NoWrap at hfnw hnw
    unfold InFrameB
    rw [ProverX64V3Clmul.Runtime.inRange_iff hb9, h9] at ha
    rw [ProverX64V3Clmul.Runtime.inRange_iff hfnw, Fragment.fragBase_toNat h8]
    simp only [frameSize] at hnw ⊢
    omega

/-- **`cGr q`'s step**, from its walk. -/
theorem step_cGr (hJ : Start J) (hp : Placed code k) {Sm : Nat} (hms : MemsetSpec Sm) (hSm : Sm + 8 ≤ J.S)
    {fact : Job → Nat → (Nat → BitVec 64) → MachineData → Prop} (hf : FactOk fact) {q : Nat} (hq : q < 8)
    {lv : List Leaf} (hw : run code jt cuts (cGr q).i (cGr q).S = some lv) (hck : GrOk q lv = true) :
    StepOk fact k J (67 + 4 * q) := by
  intro g st hA
  rw [node_cGr q hq, hf J _ (by omega), preFact_cGr J hq] at hA
  refine (step_cGr_of hJ hp hms hSm hw hck hA).mono fun st' ⟨g', h⟩ => .inr ⟨68 + 4 * q, g', ?_, ?_⟩
  · rw [node_cM1 q hq, hf J _ (by omega), preFact_cM1 J hq]
    exact h
  · simp only [μ, preCuts_length, show 68 + 4 * q < 100 by omega, show 67 + 4 * q < 100 by omega, ↓reduceIte]
    omega

/-- **The groups' `memset`s' steps**, groups `0` to `7`. -/
theorem steps_cGr (hJ : Start J) (hp : Placed code k) {Sm : Nat} (hms : MemsetSpec Sm) (hSm : Sm + 8 ≤ J.S)
    {fact : Job → Nat → (Nat → BitVec 64) → MachineData → Prop} (hf : FactOk fact) :
    ∀ q < 8, StepOk fact k J (67 + 4 * q) := by
  intro q hq
  interval_cases q
  · exact step_cGr hJ hp hms hSm hf (by decide) wGr0 (chk_cGr0 _ wGr0)
  · exact step_cGr hJ hp hms hSm hf (by decide) wGr1 (chk_cGr1 _ wGr1)
  · exact step_cGr hJ hp hms hSm hf (by decide) wGr2 (chk_cGr2 _ wGr2)
  · exact step_cGr hJ hp hms hSm hf (by decide) wGr3 (chk_cGr3 _ wGr3)
  · exact step_cGr hJ hp hms hSm hf (by decide) wGr4 (chk_cGr4 _ wGr4)
  · exact step_cGr hJ hp hms hSm hf (by decide) wGr5 (chk_cGr5 _ wGr5)
  · exact step_cGr hJ hp hms hSm hf (by decide) wGr6 (chk_cGr6 _ wGr6)
  · exact step_cGr hJ hp hms hSm hf (by decide) wGr7 (chk_cGr7 _ wGr7)

/-- **`cP q`'s step**: none, its facts `False`. -/
theorem step_cP {fact : Job → Nat → (Nat → BitVec 64) → MachineData → Prop} (hf : FactOk fact) {q : Nat}
    (hq : q < 8) : StepOk fact k J (69 + 4 * q) := by
  intro g st hA
  have h := hA.p
  rw [hf J _ (by omega), preFact_cP J hq] at h
  exact False.elim h

end

end

end ProverAsm.Layout.FillJob.Keccak
