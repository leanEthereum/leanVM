module

public import ProverAsm.Layout.X64.GPowInit.FromIter.Blk

/-!
# `spec_from_iter`: the loop's products

From `c2` (`c2_step`): `x · s²` reduced, the loop entered with `i = 2`: `clmul(x · s², s)`, at `h`. From `t`
(`t_step`): the term stored at the slot, the length one more; then the result returned when `n` terms are stored,
else the next term reduced and `clmul` of it by `s`, at `h`.
-/

namespace ProverAsm.Layout.X64.GPowInit.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout.GPowInit ProverX64V3Clmul.Isa.FieldKFromIter
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Bus.X64.Coarsen (Out Hp Mine Base base17 usize_leaf)
open ProverAsm.Bus.X64.LayoutTables (ClmulSpec ClmulPost)
open NativeRustcVm.Field (clmul)
open ProverAsm.Commit.X64 (toNat_sub_ofNat unm_of_kept)

set_option Elab.async false

@[expose] public section

sym_walk wC2 := run code (jumpTable code) cuts c2.i c2.S

sym_walk wT := run code (jumpTable code) cuts t.i t.S

/-- The product `c2`'s walk reduces: the call's RDI and R12. -/
def prodC2 : Sym := (wC2.S0.reg .r12).getD (.lit 0)

theorem prodC2_r12 : wC2.S0.reg .r12 = some prodC2 := by decide +kernel

theorem prodC2_rdi : wC2.S0.reg .rdi = some prodC2 := by decide +kernel

theorem prodC2_check : Lin.check 64 prodC2 (Lin.reduceShortS (.var 26) (.var 27)) = true := by decide +kernel

/-- The product `t`'s walk reduces before its call. -/
def prodT : Sym := (wT.S1.reg .r12).getD (.lit 0)

theorem prodT_r12 : wT.S1.reg .r12 = some prodT := by decide +kernel

theorem prodT_rdi : wT.S1.reg .rdi = some prodT := by decide +kernel

theorem prodT_check : Lin.check 64 prodT (Lin.reduceShortS (.var 31) (.var 32)) = true := by decide +kernel

/-- The edge from `c2` to `h`. -/
def σC2 : List (Nat × Sym) :=
  [(30, prodC2), (33, .lit 2), (34, .un .neg .W64 (.var 21)), (35, .var 28), (36, .var 29)]

/-- The edge from `t` to `h`: the next term, the length one more. -/
def σT : List (Nat × Sym) := [(30, prodT), (33, .bin .add .W64 (.var 33) (.lit 1))]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {x s : K} {ps : BitVec 64} {n : Nat}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState} {σ : RtState}

/-- **From `c2`**: the loop entered, `clmul(x · s², s)`, at `h`. -/
theorem c2_step (hp : Placed code k) (hc : ClmulSpec Sc) (hSc : Sc + 96 ≤ S)
    (hpre : FromIterPre rt S σ0 x s ps n m0)
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) c2 (PC2 rt σ0 x s ps n m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) h (PH rt σ0 x s ps n m0) g' st') st := by
  have hS : 96 ≤ S := by omega
  have hB := hpre.base
  obtain ⟨hh, hdf, ⟨h19, h20, h21⟩, h22, hn2, h29, hv, h26, h27⟩ := hA.p
  have hls := load_s hpre hS hA (by decide +kernel) rfl h19
  have hreg : RegsOk σ0 S m0 c2 g := fun r b nn hb => by
    rcases (show r < 3 ∨ 3 ≤ r by omega) with hr | hr
    · exact fun i hi => (rs3_ok hpre hS hA rfl rfl rfl h19 hr hb i hi).imp_right .inl
    · rw [Cut.regions_get, List.getElem?_eq_none (by simp [c2, rs3]; omega)] at hb
      cases hb
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC2 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hb0 : (c2.envAt k g st.data).regions[0]? = some (g 17, 104) := rfl
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 96 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (c2.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0, base17 hA]; exact BitVec.add_zero _
  have hprod : prodC2.eval (c2.envAt k g st.data) = W (x * s ^ 2) := by
    rw [eval_mul prodC2_check (a := x * s) (b := s) (by rw [ProverAsm.Bus.X64.Coarsen.envAt_vars, h26])
      (by rw [ProverAsm.Bus.X64.Coarsen.envAt_vars, h27]), pow_two, mul_assoc]
  have hrdi : reg st1.data .rdi = W (x * s ^ 2) := (hm.regs .rdi prodC2 prodC2_rdi).trans hprod
  have hrsi : reg st1.data .rsi = W s := (hm.regs .rsi (.load 2 0 8) rfl).trans hls
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hv1 := hv.frame hB (hm.sameOutside_within hA.wf (lim := [(0, 0, 96)]) (by decide +kernel)) hk1
    fun a ha => ProverAsm.Bus.X64.Coarsen.wr_of_fr hB hS hA rfl rfl (by decide) ha
  refine Eventually.mono (clmul_step hc hpre hSc hA (by decide +kernel) hreg hm hpc hrsp rfl (σ := σC2)
    (res := [(.rax, 31), (.rdx, 32)]) (p := 3) (lim := [(0, 0, 96)]) (by decide +kernel) (by decide +kernel)
    (fun _ _ => fresh2_none (by decide)) rfl rfl
    (fun d a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 31), (.rdx, 32)] [])
      (gC_gok _ _ _ _ _) (by decide +kernel) h)) fun h => .inr (.inl h)) fun st2 hq hhq => ?_) fun st2 h => ⟨_, h⟩
  have hv2 := hv1.frame hB hq.2.2.2.1 hq.1.2 fun a ha => scr_wr hB hSc hrsp ha
  have e33 : (gC σC2 [(.rax, 31), (.rdx, 32)] [] (c2.envAt k g st.data) st2.data 33).toNat = 2 := rfl
  refine ⟨(hh.trans (hole_walk hm hA.wf rfl)).trans hhq, hq.2.2.2.2.trans ((hm.df).trans hdf), ⟨h19, h20, h21⟩,
    ⟨by rw [e33], by rw [e33]; exact hn2, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show UnOp.apply .neg .W64 (g 21) = -g 21
    exact neg64 _
  · show prodC2.eval (c2.envAt k g st.data) = _
    rw [hprod, e33]
  · show reg st2.data .rax = _
    rw [hq.2.1, hrdi, hrsi, e33]
  · show reg st2.data .rdx = _
    rw [hq.2.2.1, hrdi, hrsi, e33]
  · rw [e33]
    exact hv2.congr rfl rfl

/-- **A block's first terms are kept** by a leaf that writes the frame, the result, and the slot (region 3) after
them. -/
theorem blk_kept (hpre : FromIterPre rt S σ0 x s ps n m0) (hS : 96 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) A P g st)
    (h0 : A.rs[0]? = some (17, 104)) (h1 : A.rs[1]? = some (5, 24)) {b : BitVec 64} {cap i : Nat}
    (hnb : NewBlk σ0 m0 σ st.data b (8 * cap)) (hi : i < cap)
    (hb : (A.envAt k g st.data).regions[3]? = some (b + BitVec.ofNat 64 (8 * i), 8)) {Sy : SState} {d : MachineData}
    (hm : Match (A.envAt k g st.data) Sy d) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : FrbLim 8 lim = true) :
    ∀ j < 8 * i, d.dmem.get? (b + BitVec.ofNat 64 j) = st.data.dmem.get? (b + BitVec.ofNat 64 j) := by
  have hB := hpre.base
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  have hnw := hnb.2.1
  unfold NoWrap at hnw
  intro j hj
  refine hm.sameOutside_within hA.wf hw _ fun h => ?_
  have hbj := (hnb.2.2 j (by omega)).1
  have hno : ∀ {a : BitVec 64}, (m0.dmem.get? a).isSome → ¬σ0.own a → a = b + BitVec.ofNat 64 j → False :=
    fun {a} hm' ho he => by
      subst he
      rcases hbj with h' | h'
      · exact ho h'
      · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm'; cases hm'
  rcases frb_cases hpre hS hA h0 h1 hb hl h with h | h | ⟨j', hj', he⟩
  · have h' := fr_of_inRange hB hS h
    obtain ⟨hm', ho, -⟩ := ProverAsm.Bus.X64.Coarsen.frame_ok hB hS h'.1 (by omega)
    exact hno hm' ho rfl
  · have := ProverAsm.Bus.X64.Coarsen.res_mine' hB h
    exact hno this.1 this.2.1 rfl
  · have := congrArg BitVec.toNat he
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega)] at this
    omega

/-- **At `t`**: the term stored; the result returned after `n` terms, else `clmul` of the next by `s`, at `h`. -/
theorem t_step (hp : Placed code k) (hc : ClmulSpec Sc) (hSc : Sc + 96 ≤ S)
    (hpre : FromIterPre rt S σ0 x s ps n m0)
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) t (PT rt σ0 x s ps n m0) g st) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 x s n m0 st' ∨
      ∃ g', At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) h (PH rt σ0 x s ps n m0) g' st' ∧
        (g' 33).toNat = (g 33).toNat + 1) st := by
  have hS : 96 ≤ S := by omega
  have hB := hpre.base
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  obtain ⟨hh, hdf, ⟨h19, h20, h21⟩, ⟨hi2, hin, h34, h30, h31, h32⟩, ⟨σ, hrt, hl, hnb, hks, hle, hcap, hpos⟩, hic,
    h39⟩ := hA.p
  have hn64 : n < 2 ^ 64 := by rw [← h21]; exact (g 21).isLt
  have hnw := hnb.2.1
  unfold NoWrap at hnw
  have hslot := hnb.sub (o := 8 * (g 33).toNat) (n' := 8) (by omega) (by decide)
  have hb3 : (t.envAt k g st.data).regions[3]? = some (g 35 + BitVec.ofNat 64 (8 * (g 33).toNat), 8) := by
    show some (g 39, 8) = _; rw [h39]
  rw [← h39] at hslot
  have hown : ∀ i < 8, σ0.own (g 39 + BitVec.ofNat 64 i) ∨ Unm m0 (g 39 + BitVec.ofNat 64 i) :=
    fun i hi => (hslot.2.2 i hi).1
  have hb3' : (t.envAt k g st.data).regions[3]? = some (g 39, 8) := rfl
  have hb1 : (t.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
    show some (g 5, 24) = _; rw [show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
  have hreg : RegsOk σ0 S m0 t g := fun r b nn hb => by
    rcases (show r < 3 ∨ r = 3 ∨ 3 < r by omega) with hr | rfl | hr
    · exact fun i hi => (rs3_ok hpre hS hA rfl rfl rfl h19 hr hb i hi).imp_right .inl
    · have hb' : (some (g 39, 8) : Option (BitVec 64 × Nat)) = some (b, nn) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact fun i hi => .inr (.inr (hown i hi))
    · rw [Cut.regions_get, List.getElem?_eq_none (by simp [t, rs3]; omega)] at hb
      cases hb
  -- the terms after the store
  have hks' : ∀ {Sy : SState} {d : MachineData} {lim : List (Nat × Nat × Nat)},
      Match (t.envAt k g st.data) Sy d → writesWithin Sy lim = true → FrbLim 8 lim = true →
      (∀ u < 8, findWrite 3 (0 + u) Sy.mem = some (.var 30, u)) →
      KsAt d.dmem (g 35) (powersFrom x s ((g 33).toNat + 1)) := fun hm hw hl hst => by
    have hk := blk_kept hpre hS hA rfl rfl hnb hic hb3 hm hw hl
    have w := usize_leaf (off := 0) (v := .var 30) hm hb3' (by decide) hst
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h39,
      show (Sym.var 30).eval (t.envAt k g st.data) = W (x * s ^ (g 33).toNat) from h30] at w
    rw [powersFrom_succ]
    refine KsAt.push (KsAt.move hks hks.1 fun j hj => hk j (by rw [powersFrom_length] at hj; exact hj))
      (by unfold NoWrap; rw [powersFrom_length]; omega) ?_
    rw [powersFrom_length]; exact w
  have h33 : (g 33 + BitVec.ofNat 64 1).toNat = (g 33).toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wT ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- the last term stored: the return
    have hlast : (g 33).toNat + 1 = n := by
      have := hcd.1
      simp only [SBool.eval, Sym.eval, ProverAsm.Bus.X64.Coarsen.eq64, ProverAsm.Bus.X64.Coarsen.envAt_vars,
        ProverAsm.Bus.X64.Coarsen.add64, beq_iff_eq, h34] at this
      have he : g 33 + BitVec.ofNat 64 1 = g 21 := by
        have := congrArg (· + g 21) this
        simpa [BitVec.add_assoc] using this
      rw [← h33, he, h21]
    obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := [(0, 0, 96), (1, 0, 24), (3, 0, 8)]) (by decide +kernel)
    have hw : writesWithin wT.S0 [(0, 0, 96), (1, 0, 24), (3, 0, 8)] = true := by decide +kernel
    have w0 := usize_leaf (off := 0) (v := .var 36) hm hb1 (by decide) (by decide +kernel)
    have w8 := usize_leaf (off := 8) (v := .var 35) hm hb1 (by decide) (by decide +kernel)
    have w16 := usize_leaf (off := 16) (v := .bin .add .W64 (.var 33) (.lit 1)) hm hb1 (by decide) (by decide +kernel)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
    have e16 : ((Sym.bin .add .W64 (.var 33) (.lit 1)).eval (t.envAt k g st.data)).toNat = n := by
      show (BinOp.apply .add .W64 (g 33) (BitVec.ofNat 64 1)).toNat = n
      rw [ProverAsm.Bus.X64.Coarsen.add64, h33, hlast]
    rw [e16] at w16
    refine .done _ (.inl (.inl ⟨e1, e2, post_of hpre hS e3 ((hm.df).trans hdf)
      (exit_so hpre hS hA rfl rfl hb3' hown (by decide +kernel) e4)
      (rtAt_frb hpre hS hA rfl rfl hb3' hslot hrt hm hw (by decide +kernel))
      hl (hnb.kept (hm.kept_ro hA.wf)) hpos (by omega) w0 w8 w16 ?_ (hh.trans (hole_walk hm hA.wf rfl))⟩))
    rw [← hlast]
    exact hks' hm hw (by decide +kernel) (by decide +kernel)
  · -- the next term, and its product by `s`
    have hnext : (g 33).toNat + 1 < n := by
      have := hcd.1
      simp only [SBool.eval, Sym.eval, ProverAsm.Bus.X64.Coarsen.eq64, ProverAsm.Bus.X64.Coarsen.envAt_vars,
        ProverAsm.Bus.X64.Coarsen.add64, h34, beq_eq_false_iff_ne, ne_eq] at this
      have hne : (g 33).toNat + 1 ≠ n := fun he => this (by
        have : g 33 + BitVec.ofNat 64 1 = g 21 := BitVec.eq_of_toNat_eq (by rw [h33, he, h21])
        rw [this]; simp)
      omega
    have hb0 : (t.envAt k g st.data).regions[0]? = some (g 17, 104) := rfl
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 96 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (t.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb0, base17 hA]; exact BitVec.add_zero _
    have hprod : prodT.eval (t.envAt k g st.data) = W (x * s ^ ((g 33).toNat + 1)) := by
      rw [eval_mul prodT_check (a := x * s ^ (g 33).toNat) (b := s)
        (by rw [ProverAsm.Bus.X64.Coarsen.envAt_vars, h31]) (by rw [ProverAsm.Bus.X64.Coarsen.envAt_vars, h32]),
        pow_succ, mul_assoc]
    have hls := load_s hpre hS hA (by decide +kernel) rfl h19
    have hrdi : reg st1.data .rdi = W (x * s ^ ((g 33).toNat + 1)) := (hm.regs .rdi prodT prodT_rdi).trans hprod
    have hrsi : reg st1.data .rsi = W s := (hm.regs .rsi (.load 2 0 8) rfl).trans hls
    have hw : writesWithin wT.S1 [(0, 0, 96), (3, 0, 8)] = true := by decide +kernel
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hrt1 := rtAt_frb hpre hS hA rfl rfl hb3' hslot hrt hm hw (by decide +kernel)
    have hks1 := hks' hm hw (by decide +kernel) (by decide +kernel)
    refine Eventually.mono (clmul_step hc hpre hSc hA (by decide +kernel) hreg hm hpc hrsp rfl (σ := σT)
      (res := [(.rax, 31), (.rdx, 32)]) (p := 3) (lim := [(0, 0, 96), (3, 0, 8)]) (by decide +kernel)
      (by decide +kernel) (fun _ _ => fresh2_none (by decide)) rfl rfl
      (fun d a h => h.elim (fun h => (ProverAsm.Bus.X64.Coarsen.cov_blk (B := ProverAsm.Layout.X64.GPowInit.FromIter.h)
        (r := 3) (gC_gok _ _ _ _ _) (by decide +kernel) (by decide +kernel) hb3' (Hb := Hp σ0 m0 _) hown h).imp_right
        .inl) fun h => .inr (.inl h)) fun st2 hq hhq => ?_) fun st2 h => .inr ⟨_, h, h33⟩
    · have hso := hq.2.2.2.1
      have hk2 : Kept st1.data.dmem st2.data.dmem := hq.1.2
      have e33 : (gC σT [(.rax, 31), (.rdx, 32)] [] (t.envAt k g st.data) st2.data 33).toNat = (g 33).toNat + 1 :=
        h33
      refine ⟨(hh.trans (hole_walk hm hA.wf rfl)).trans hhq, hq.2.2.2.2.trans ((hm.df).trans hdf),
        ⟨h19, h20, h21⟩, ⟨by rw [e33]; omega, by rw [e33]; exact hnext, h34, ?_, ?_, ?_⟩,
        ⟨σ, rtAt_scratch hB hSc hrsp hrt1 hso hk2, hl, (hnb.kept hk1).kept hk2, ?_,
          (show (gC σT [(.rax, 31), (.rdx, 32)] [] (t.envAt k g st.data) st2.data 33).toNat ≤ (g 36).toNat by
            rw [e33]; omega), hcap, hpos⟩⟩
      · show prodT.eval (t.envAt k g st.data) = _
        rw [hprod, e33]
      · show reg st2.data .rax = _
        rw [hq.2.1, hrdi, hrsi, e33]
      · show reg st2.data .rdx = _
        rw [hq.2.2.1, hrdi, hrsi, e33]
      · rw [e33]
        refine KsAt.move hks1 hks1.1 fun j hj => hso _ (not_scratch hB hSc hrsp (.inr (.inr ?_)))
        rw [powersFrom_length] at hj
        exact (hnb.2.2 j (by omega)).1

end

end

end ProverAsm.Layout.X64.GPowInit.FromIter
