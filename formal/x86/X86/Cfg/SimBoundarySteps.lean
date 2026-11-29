module

public import X86.Cfg.SimBoundary

/-!
# `boundary_blocks`: the edges

One lemma per cut: its walk, then each leaf by `At2.next`, `At2.call`, `At2.malloc` or a refuted trap. What each proves
by hand is the target's facts (`fact`) and the callees' preconditions.
-/

namespace X86.Cfg.Boundary

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit
open X86.Code.F.Layout_boundary_blocks (code jumps)

@[expose] public section

section
variable [AllocModel] [Host] {k : Nat} {m : MachineData}

abbrev Next (k : Nat) (m : MachineData) (j : Nat) (st' : MachineState) : Prop :=
  Ret m st' ∨ ∃ j' g', AtB k m j' g' st' ∧ 8 - j' < 8 - j

omit [AllocModel] [Host] in
theorem pull_eval (x : BitVec 64) :
    CmpOp.apply .eq .W32 (BinOp.apply .and .W32 x x) (BitVec.ofNat 64 0) = !decide (x.toNat % 2 ^ 32 ≠ 0) := by
  simp only [CmpOp.apply, BinOp.apply, ext, low, BitVec.and_self, Width.bits]
  cases h : decide (x.toNat % 2 ^ 32 ≠ 0) with
  | false =>
    simp only [decide_eq_false_iff_not, ne_eq, Decidable.not_not] at h
    simp only [Bool.not_false, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  | true =>
    simp only [decide_eq_true_eq] at h
    simp only [Bool.not_true, beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega

omit [Host] in
theorem frame_nat (hw : AllocWin m 128 200) :
    (W m).toNat = (rspOf m).toNat - (stack + 328) ∧ (rspOf m - BitVec.ofNat 64 128).toNat = (rspOf m).toNat - 128 :=
  hw.nat

omit [AllocModel] in
/-- A target ghost an edge's `infer` gives. -/
theorem g'_of {σ0 : List (Nat × Sym)} {A B : Cut2} {S : SState} {env : Env} {j : Nat} {v : Sym}
    (h : (infer σ0 [] A.toCut B.toCut S).lookup j = some v) : At2.g' σ0 A B S env j = v.eval env := by
  show (sv _ j).eval env = _
  unfold sv
  rw [h]
  rfl

omit [AllocModel] [Host] in
/-- A ghost after a call that `infer` keeps. -/
theorem gC_var [Labels] {σ0 : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {A B : Cut2} {S : SState} {env : Env} {d2 : MachineData} {j : Nat} (hr : res.find? (fun q => q.2 == j) = none)
    (hm : resM.find? (fun q => q.2.2 == j) = none)
    (h : (gs.all fun j => sv (infer σ0 (exOf res resM) A.toCut B.toCut S) j == .var j) = true) (hj : j ∈ gs) :
    gC σ0 res resM A B S env d2 j = env.vars j := by
  unfold gC
  rw [hr, hm]
  simp only
  rw [beq_iff_eq.mp (List.all_eq_true.mp h j hj)]
  rfl

/-- Region 0, the frame. -/
theorem frame_reg {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m 128 (O m) A P g st) (h : A.rs[0]? = some (17, 136)) :
    (A.regions g)[0]? = some (rspOf m - BitVec.ofNat 64 128, 136) := by
  rw [base_of h, hA.fixed.base_eq]

omit [Host] in
/-- A range apart from the stack is apart from the frame. -/
theorem apart_frame (hw : AllocWin m 128 200) {x : BitVec 64} {n : Nat} (h : Apart x n (W m) (stack + 336)) :
    Apart (rspOf m - BitVec.ofNat 64 128) 136 x n := by
  obtain ⟨h1, h2⟩ := frame_nat hw
  have := hw.sp
  unfold Apart at h ⊢
  omega

/-- **The entry**: to the merge (not pulling) or through `g_pow` (pulling). -/
theorem cut0 (hp : Placed code k) (hpre : Pre m) (hg : Spec (Labels.label gpL) GPow.Pre GPow.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtB k m 0 g st) : Eventually (step1 Host.exe) (Next k m 0) st := by
  have hst : st.data = m := hA.p
  have hw := hpre.win
  have h4 : g 4 = reg m .rsi := hA.fixed.regs .rsi
  have hfr0 : (c0.regions g)[0]? = some (rspOf m - BitVec.ofNat 64 128, 136) := frame_reg hA rfl
  refine hA.walk hp w0 (by walk_ret) ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨2, _,
    hA.next (B := node 2) (P' := fact m 2) hm hpc ok04 (fresh2_none (by decide)) (fun q hq => by cases hq) ⟨?_, ?_⟩,
    by decide⟩), fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · intro q _
    rw [live_leaf hA hm (lim := fr) ww0.1 (by decide +kernel), hst]
  · have hc1 := hc.1
    change CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (g 4) (g 4)) (BitVec.ofNat 64 0) = true at hc1
    rw [pull_eval, h4] at hc1
    have hnp : ¬pull m := by simpa using hc1
    exact ⟨fun h => absurd h hnp, fun _ => ⟨(g'_of (A := node 0) (B := node 2) inf04.1).trans rfl,
      (g'_of (A := node 0) (B := node 2) inf04.2.1).trans rfl,
      (g'_of (A := node 0) (B := node 2) inf04.2.2.1).trans rfl,
      (g'_of (A := node 0) (B := node 2) inf04.2.2.2).trans rfl⟩⟩
  · have hc1 := hc.1
    change CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (g 4) (g 4)) (BitVec.ofNat 64 0) = false at hc1
    rw [pull_eval, h4] at hc1
    have hpl : pull m := by simpa using hc1
    have hfc : frameCall c0.toCut w0.S1 128 = true := fc0.1
    obtain ⟨hK, hKm, hKn, hKg, -⟩ := hA.win hw hm hfc (K := 104) (by omega)
    have hr := hA.rsp_call hm hfc
    obtain ⟨hWn, hFn⟩ := frame_nat hw
    have hsp := hw.sp
    have hal := hpre.al
    have hk1 := hm.kept hA.wf
    have hso := hm.sameOutside_within hA.wf (lim := fr) ww0.2.1
    have hnot : ∀ {x : BitVec 64} {n : Nat}, NoWrap x n → Apart x n (W m) (stack + 336) → ∀ i < n,
        ¬InLim (c0.envAt k g st.data) fr (x + BitVec.ofNat 64 i) := by
      intro x n hx hap i hi ⟨q, hq, b, sz, hb, h1, h2⟩
      simp only [fr, List.mem_singleton] at hq
      subst hq
      rw [show (c0.envAt k g st.data).regions = c0.regions g from rfl] at hb
      simp only at hb
      rw [hfr0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have := apart_frame hw hap
      unfold NoWrap at hx
      unfold Apart at this
      rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
      simp only at h1 h2
      omega
    have hF1 : (GPow.F st1.data).toNat = (rspOf m).toNat - 128 - 104 := by
      unfold GPow.F
      rw [hr, toNat_below (by rw [hFn]; omega), hFn]
    have hsub : ∀ {x : BitVec 64} {n : Nat}, Apart x n (W m) (stack + 336) → Apart x n (GPow.F st1.data) 112 :=
      fun h => apart_sub h (by rw [hF1, hWn]; omega) (by rw [hF1, hWn]; omega)
    have htab : (∀ i < 65536, GPow.gLo st1.data i = GPow.gLo m i) ∧ (∀ i < 65536, GPow.gHi st1.data i = GPow.gHi m i) :=
      ⟨fun i hi => by
        unfold GPow.gLo
        rw [← hst]
        refine hso.word fun j hj => ?_
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hnot hpre.lNw hpre.lW (8 * i + j) (by omega),
      fun i hi => by
        unfold GPow.gHi
        rw [← hst]
        refine hso.word fun j hj => ?_
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hnot hpre.hNw hpre.hW (8 * i + j) (by omega)⟩
    have hgpre : GPow.Pre st1.data := ⟨hK, by rw [hr, hFn]; omega, hKm, hKn,
      hpre.lMap.of_kept (hst ▸ hA.kept.trans hk1), hpre.lNw, hpre.hMap.of_kept (hst ▸ hA.kept.trans hk1), hpre.hNw,
      fun i hi => by rw [hso _ (hnot hpre.mNw hpre.mW i (by simpa [GPow.mBytes] using hi)), hst]; exact hpre.mAt i hi,
      hpre.mNw, hsub hpre.lW, hsub hpre.hW, hsub hpre.mW, hpre.lh⟩
    refine (hA.call (B := node 1) (P' := fact m 1) hm hpc hg hgpre rfl ok0G fun st2 hq => ⟨effSaved hA hw hm hfc
      (K := 104) (by omega) hq.2.1 hq.2.2, fun c hc => (by cases hc), fresh2_none (by decide),
      fun q hq => (by cases hq), fun q _ => ?_, hpl, ?_⟩).mono fun st2 h => .inr ⟨1, _, h, by decide⟩
    · have h1 := live_leaf hA hm (lim := fr) ww0.2.1 (by decide +kernel) q
      rw [live_congr fun i hi => hq.2.1 _ (hKg.notIn0 hKn base_nw (by omega) hi), h1, hst]
    · show st2.data.regs.get64 .rax = stV m
      have h3 : g 3 = reg m .rdx := hA.fixed.regs .rdx
      have he : GPow.eOf st1.data = eFin m := by
        show (st1.data.regs.get64 .rdi).toNat % 2 ^ 32 = eFin m
        rw [hm.regs .rdi _ rdi0]
        show (UnOp.apply .not .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615) (g 3))).toNat %
          2 ^ 32 = eFin m
        rw [h3]
        rfl
      rw [hq.1, GPowersTask.gpowM_eq, GPowersTask.gpowE_congr htab.1 htab.2 (e := GPow.eOf st1.data)
        (Nat.mod_lt _ (by decide)), he]
      unfold stV
      split
      · rfl
      · contradiction

/-! ## The other cuts -/

omit [AllocModel] in
theorem flagF_congr {g g' : Nat → BitVec 64} (h1 : g' 21 = g 21) (h2 : g' 22 = g 22) (h3 : g' 23 = g 23)
    (h4 : g' 24 = g 24) (hf : flagF m g) : flagF m g' := by
  unfold flagF at *
  rw [h1, h2, h3, h4]
  exact hf

omit [AllocModel] [Host] in
theorem rdi_of_shape {A B : Cut2} {S : SState} {fsz p j n : Nat} (h : mallocShape A B S fsz p j n = true) :
    S.reg .rdi = some (.lit n) := by
  simp only [mallocShape, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.2

omit [AllocModel] in
/-- A region pointer at offset 0, by the region's ghost. -/
theorem ptr_eval {c : Cut} {r j n : Nat} (h : c.rs[r]? = some (j, n)) {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} : (Sym.ptr r 0).eval (c.env g d ret) = g j := by
  show (c.env g d ret).base r + BitVec.ofInt 64 0 = _
  rw [Env.base_eq (env := c.env g d ret) (base_of h g), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- A walk's machine: what was data memory at the cut's state still is. -/
theorem kept_leaf {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} {S : SState} (hA : At2 k m 128 (O m) A P g st)
    (hm : Match (A.envAt k g st.data) S st1.data) {q : BitVec 64} (hq : Mapped m.dmem q 1) :
    (st1.data.dmem.get? q).isSome := by
  have := (hA.kept.trans (hm.kept hA.wf)) _ (hq 0 (by decide))
  rwa [BitVec.add_zero] at this

/-- A region's base is data memory at a leaf. -/
theorem base_leaf {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} {S : SState} (hA : At2 k m 128 (O m) A P g st)
    (hm : Match (A.envAt k g st.data) S st1.data) {r j n : Nat} (h : A.rs[r]? = some (j, n)) (hn : 0 < n) :
    (st1.data.dmem.get? (g j)).isSome := by
  have := (hm.kept hA.wf) _ (hA.wf.mapped r _ _ (base_of h g) 0 hn)
  rwa [BitVec.add_zero] at this

/-- After `malloc(n)` from a leaf: the block nonnull, live with `n` bytes; entries of what the leaf had kept. -/
theorem mallocLive {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} {S : SState} (hA : At2 k m 128 (O m) A P g st)
    (hm : Match (A.envAt k g st.data) S st1.data) {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S lim = true)
    (hfit : fits A.toCut lim = true) {n : Nat} (hdi : S.reg .rdi = some (.lit n)) (hn : 0 < n) (hn64 : n < 2 ^ 64)
    {st2 : MachineState} (hq : NonNull MallocPost st1.data st2.data) :
    st2.data.regs.get64 .rax ≠ 0 ∧ live st2.data.dmem (st2.data.regs.get64 .rax) = some n ∧
      ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := by
  obtain ⟨⟨-, hok, -⟩, h0⟩ := hq
  obtain ⟨hF, -, hadd, -⟩ := hok h0
  have hrdi : (reg st1.data .rdi).toNat = n := by
    show (st1.data.regs.get64 .rdi).toNat = n
    rw [hm.regs .rdi _ hdi]
    show (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  rw [hrdi] at hF hadd
  exact ⟨h0, hadd.1, fun q hq => (adds_keep hn hF hadd hq).trans (live_leaf hA hm hlim hfit q)⟩

theorem cut1 (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState} (hA : AtB k m 1 g st) :
    Eventually (step1 Host.exe) (Next k m 1) st := by
  obtain ⟨hlk, hpl, h20⟩ := hA.p
  refine hA.walk hp wG (by walk_ret) ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (.inr ⟨2, _,
    hA.next (B := node 2) (P' := fact m 2) hm hpc okG4 (fresh2_none (by decide)) (fun q hq => (by cases hq))
      ⟨fun q hq => by rw [live_leaf hA hm (lim := fr) ww0.2.2.1 (by decide +kernel)]; exact hlk q hq,
        fun _ => ⟨(g'_of (A := node 1) (B := node 2) infG4.1).trans rfl,
          (g'_of (A := node 1) (B := node 2) infG4.2.1).trans rfl,
          (g'_of (A := node 1) (B := node 2) infG4.2.2.1).trans rfl,
          (g'_of (A := node 1) (B := node 2) infG4.2.2.2).trans h20⟩, fun h => absurd hpl h⟩, by decide⟩), trivial⟩

theorem cut2 (hp : Placed code k) (hpre : Pre m)
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k m 2 g st) : Eventually (step1 Host.exe) (Next k m 2) st := by
  obtain ⟨hlk, hff⟩ := hA.p
  refine hA.walk hp wC4 (by walk_ret) ⟨fun st1 ⟨hm, _, hpc⟩ => X86.Eventually.mono
    (hA.malloc (B := node 3) (P' := fact m 3) hpre.win (by decide) hm hpc hmal rfl ok4M shM.1 fun st2 hq => ?_)
    fun st2 h => .inr ⟨3, _, h, by decide⟩, trivial⟩
  obtain ⟨h0, hl, hk⟩ := mallocLive hA hm (lim := fr) ww0.2.2.2.1 (by decide +kernel) (rdi_of_shape shM.1)
    (by decide) (by decide) hq
  exact ⟨fun q hq => (hk q (kept_leaf hA hm hq)).trans (hlk q hq),
    flagF_congr (gC_var (by decide) (by decide) inf4M (by decide)) (gC_var (by decide) (by decide) inf4M (by decide))
      (gC_var (by decide) (by decide) inf4M (by decide)) (gC_var (by decide) (by decide) inf4M (by decide)) hff,
    by rw [gC_res]; exact h0, by rw [gC_res]; exact hl⟩

omit [AllocModel] in
/-- The trap after `malloc`: the block null. -/
theorem trapNull {c : Cut2} {r j n : Nat} (h : c.rs[r]? = some (j, n)) {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64}
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.ptr r 0) (.ptr r 0)) (.lit 0)).eval (c.env g d ret) = true)
    (hnz : g j ≠ 0) : False :=
  hnz ((ptr_eval h).symm.trans (nz_cond hc))

theorem cut4 (hp : Placed code k) (hpre : Pre m)
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k m 4 g st) : Eventually (step1 Host.exe) (Next k m 4) st := by
  obtain ⟨hlk, hff, h31, h27, h26⟩ := hA.p
  refine hA.walk hp wGA (by walk_ret) ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => X86.Eventually.mono
    (hA.malloc (B := node 5) (P' := fact m 5) hpre.win (by decide) hm hpc hmal rfl okGM shM.2.1 fun st2 hq => ?_)
    fun st2 h => .inr ⟨5, _, h, by decide⟩, trivial⟩
  · have h := hc.1
    change (!(CmpOp.apply .eq .W64 (g 31) (BitVec.ofNat 64 18446744073709551615))) = true at h
    rw [h31] at h
    exact absurd h (by decide)
  · obtain ⟨h0, hl, hk⟩ := mallocLive hA hm (lim := fr ++ [(4, 0, 512)]) ww0.2.2.2.2.2.1 (by decide +kernel)
      (rdi_of_shape shM.2.1) (by decide) (by decide) hq
    have v : ∀ j, [(Reg64.rax, 28)].find? (fun q => q.2 == j) = none → j ∈ gs →
        gC [] [(.rax, 28)] [] (node 4) (node 5) wGA.S1 ((node 4).envAt k g st.data) st2.data j = g j :=
      fun j h1 hj => gC_var h1 rfl infGM hj
    exact ⟨fun q hq => (hk q (kept_leaf hA hm hq)).trans (hlk q hq),
      flagF_congr (v 21 (by decide) (by decide)) (v 22 (by decide) (by decide)) (v 23 (by decide) (by decide))
        (v 24 (by decide) (by decide)) hff, (v 27 (by decide) (by decide)).trans h27,
      by rw [v 26 (by decide) (by decide)]; exact (hk _ (base_leaf hA hm (r := 4) rfl (by decide))).trans h26,
      by rw [gC_res]; exact h0, by rw [gC_res]; exact hl⟩

theorem cut5 (hp : Placed code k) (hpre : Pre m)
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k m 5 g st) : Eventually (step1 Host.exe) (Next k m 5) st := by
  obtain ⟨hlk, hff, h27, h26, h28⟩ := hA.p
  refine hA.walk hp wM2 (by walk_ret) ⟨fun st' ⟨_, hc, _⟩ => (trapNull (c := node 5) (r := 5) rfl hc.1 h28.1).elim,
    fun st1 ⟨hm, _, hpc⟩ => X86.Eventually.mono
    (hA.malloc (B := node 6) (P' := fact m 6) hpre.win (by decide) hm hpc hmal rfl okM3 shM.2.2.1 fun st2 hq => ?_)
    fun st2 h => .inr ⟨6, _, h, by decide⟩, trivial⟩
  obtain ⟨h0, hl, hk⟩ := mallocLive hA hm (lim := fr) ww0.2.2.2.2.2.2.1 (by decide +kernel)
    (rdi_of_shape shM.2.2.1) (by decide) (by decide) hq
  have v : ∀ j, [(Reg64.rax, 29)].find? (fun q => q.2 == j) = none → j ∈ gs →
      gC [] [(.rax, 29)] [] (node 5) (node 6) wM2.S1 ((node 5).envAt k g st.data) st2.data j = g j :=
    fun j h1 hj => gC_var h1 rfl infM3 hj
  exact ⟨fun q hq => (hk q (kept_leaf hA hm hq)).trans (hlk q hq),
    flagF_congr (v 21 (by decide) (by decide)) (v 22 (by decide) (by decide)) (v 23 (by decide) (by decide))
      (v 24 (by decide) (by decide)) hff, (v 27 (by decide) (by decide)).trans h27,
    by rw [v 26 (by decide) (by decide)]; exact (hk _ (base_leaf hA hm (r := 4) rfl (by decide))).trans h26,
    ⟨by rw [v 28 (by decide) (by decide)]; exact h28.1,
      by rw [v 28 (by decide) (by decide)]; exact (hk _ (base_leaf hA hm (r := 5) rfl (by decide))).trans h28.2⟩,
    by rw [gC_res]; exact h0, by rw [gC_res]; exact hl⟩

theorem cut6 (hp : Placed code k) (hpre : Pre m)
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k m 6 g st) : Eventually (step1 Host.exe) (Next k m 6) st := by
  obtain ⟨hlk, hff, h27, h26, h28, h29⟩ := hA.p
  refine hA.walk hp wM3 (by walk_ret) ⟨fun st' ⟨_, hc, _⟩ => (trapNull (c := node 6) (r := 6) rfl hc.1 h29.1).elim,
    fun st1 ⟨hm, _, hpc⟩ => X86.Eventually.mono
    (hA.malloc (B := node 7) (P' := fact m 7) hpre.win (by decide) hm hpc hmal rfl okM4 shM.2.2.2 fun st2 hq => ?_)
    fun st2 h => .inr ⟨7, _, h, by decide⟩, trivial⟩
  obtain ⟨h0, hl, hk⟩ := mallocLive hA hm (lim := fr ++ [(6, 0, 96)]) ww0.2.2.2.2.2.2.2.1 (by decide +kernel)
    (rdi_of_shape shM.2.2.2) (by decide) (by decide) hq
  have v : ∀ j, [(Reg64.rax, 30)].find? (fun q => q.2 == j) = none → j ∈ gs →
      gC [] [(.rax, 30)] [] (node 6) (node 7) wM3.S1 ((node 6).envAt k g st.data) st2.data j = g j :=
    fun j h1 hj => gC_var h1 rfl infM4 hj
  exact ⟨fun q hq => (hk q (kept_leaf hA hm hq)).trans (hlk q hq),
    flagF_congr (v 21 (by decide) (by decide)) (v 22 (by decide) (by decide)) (v 23 (by decide) (by decide))
      (v 24 (by decide) (by decide)) hff, (v 27 (by decide) (by decide)).trans h27,
    by rw [v 26 (by decide) (by decide)]; exact (hk _ (base_leaf hA hm (r := 4) rfl (by decide))).trans h26,
    ⟨by rw [v 28 (by decide) (by decide)]; exact h28.1,
      by rw [v 28 (by decide) (by decide)]; exact (hk _ (base_leaf hA hm (r := 5) rfl (by decide))).trans h28.2⟩,
    ⟨by rw [v 29 (by decide) (by decide)]; exact h29.1,
      by rw [v 29 (by decide) (by decide)]; exact (hk _ (base_leaf hA hm (r := 6) rfl (by decide))).trans h29.2⟩,
    by rw [gC_res]; exact h0, by rw [gC_res]; exact hl⟩

end

end

end X86.Cfg.Boundary
