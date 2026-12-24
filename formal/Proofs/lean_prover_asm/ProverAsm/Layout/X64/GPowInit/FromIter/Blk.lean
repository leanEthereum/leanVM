module

public import ProverAsm.Layout.X64.GPowInit.FromIter.Start

/-!
# `spec_from_iter`: the first terms stored

At `blk` (`blk_step`) the block holds `x` and, when `n > 1`, `x · s` (`Lin.reduceShortS` of the first product,
`blk_check`); the `Vec` of capacity 4 on the stack. With `n = 1` or `n = 2` it is the result, returned; else
`clmul(x · s, s)`, at `c2`.
-/

namespace ProverAsm.Layout.X64.GPowInit.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout.GPowInit ProverX64V3Clmul.Isa.FieldKFromIter
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Commit.X64 (unm_of_kept)
open ProverAsm.Bus.X64.Coarsen (Out Hp Mine Base base17 usize_leaf)
open ProverAsm.Bus.X64.LayoutTables (ClmulSpec ClmulPost)
open NativeRustcVm.Field (clmul)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

sym_walk wBlk := run code (jumpTable code) cuts blk.i blk.S

/-- The word a leaf's state stores at offset 8 of the block. -/
def store8 (S : SState) : Sym := ((findWrite 3 8 S.mem).map (·.1)).getD (.lit 0)

theorem store8_1 : ∀ t < 8, findWrite 3 (8 + t) wBlk.S1.mem = some (store8 wBlk.S1, t) := by decide +kernel

theorem store8_2 : ∀ t < 8, findWrite 3 (8 + t) wBlk.S2.mem = some (store8 wBlk.S2, t) := by decide +kernel

/-- **The second term**: the stored word is the first product reduced. -/
theorem blk_check1 : Lin.check 64 (store8 wBlk.S1) (Lin.reduceShortS (.var 23) (.var 24)) = true := by
  decide +kernel

theorem blk_check2 : Lin.check 64 (store8 wBlk.S2) (Lin.reduceShortS (.var 23) (.var 24)) = true := by
  decide +kernel

/-- The call's RDI: the second term. -/
def rdiB : Sym := (wBlk.S2.reg .rdi).getD (.lit 0)

theorem rdiB_eq : wBlk.S2.reg .rdi = some rdiB := by decide +kernel

theorem rdiB_check : Lin.check 64 rdiB (Lin.reduceShortS (.var 23) (.var 24)) = true := by decide +kernel

/-- Where a run ends: the return with `FromIterPost`, or a stop entry. -/
def Done [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (x s : K) (n : Nat) (m0 : MachineData) (st : MachineState) :
    Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ FromIterPost rt S σ0 x s n m0 st.data) ∨ AtStop st

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {x s : K} {ps : BitVec 64} {n : Nat}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **At `blk`**: the first terms returned (`n ≤ 2`), or `clmul(x · s, s)`, at `c2`. -/
theorem blk_step (hp : Placed code k) (hc : ClmulSpec Sc) (hSc : Sc + 96 ≤ S)
    (hpre : FromIterPre rt S σ0 x s ps n m0)
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) blk (PBlk rt σ0 x s ps n m0) g st) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 x s n m0 st' ∨
      ∃ g', At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) c2 (PC2 rt σ0 x s ps n m0) g' st') st := by
  have hS : 96 ≤ S := by omega
  have hB := hpre.base
  have hn0 : 0 < n := hpre.2.2.2.1
  obtain ⟨hh, hdf, hinp, hpr, σ1, hrt, hl, hnb⟩ := hA.p
  obtain ⟨h19, h20, h21⟩ := hinp
  have hb1 : (blk.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
    show some (g 5, 24) = _; rw [show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
  have hb3 : (blk.envAt k g st.data).regions[3]? = some (g 25, 32) := rfl
  have hnw3 := hnb.2.1
  unfold NoWrap at hnw3
  have hreg : RegsOk σ0 S m0 blk g := fun r b nn hb => by
    rcases (show r < 3 ∨ r = 3 ∨ 3 < r by omega) with hr | rfl | hr
    · exact fun i hi => (rs3_ok hpre hS hA rfl rfl rfl h19 hr hb i hi).imp_right .inl
    · have hb' : (some (g 25, 32) : Option (BitVec 64 × Nat)) = some (b, nn) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact fun i hi => .inr (.inr (hnb.2.2 i hi).1)
    · rw [Cut.regions_get, List.getElem?_eq_none (by simp [blk, rs3]; omega)] at hb
      cases hb
  have hown : ∀ i < 32, σ0.own (g 25 + BitVec.ofNat 64 i) ∨ Unm m0 (g 25 + BitVec.ofNat 64 i) :=
    fun i hi => (hnb.2.2 i hi).1
  have hx := hpr
  -- the stored second term
  have e8 : ∀ {Sy : SState}, Lin.check 64 (store8 Sy) (Lin.reduceShortS (.var 23) (.var 24)) = true →
      (store8 Sy).eval (blk.envAt k g st.data) = W (x * s) := fun hck =>
    eval_mul hck (by rw [ProverAsm.Bus.X64.Coarsen.envAt_vars, hpr.2.1, ← hpr.1])
      (by rw [ProverAsm.Bus.X64.Coarsen.envAt_vars, hpr.2.2, ← hpr.1])
  -- the result's header and the block's terms after a return
  have hret : ∀ {Sy : SState} {st' : MachineState} (j : Nat), n = j → (j = 1 ∨ j = 2) →
      Match (blk.envAt k g st.data) Sy st'.data → writesWithin Sy [(0, 0, 96), (1, 0, 24), (3, 0, 32)] = true →
      UsizeAt st'.data.dmem (reg m0 .rdi) 4 → UsizeAt st'.data.dmem (off (reg m0 .rdi) 8) (g 25).toNat →
      UsizeAt st'.data.dmem (off (reg m0 .rdi) 16) j → KsAt st'.data.dmem (g 25) (powersFrom x s j) →
      st'.pc = retOf m0 → rspOf st'.data = rspOf m0 + 8#64 → Saved m0 st'.data →
      SameOutside m0.dmem st'.data.dmem (fun q => InLim (blk.envAt k g st.data)
        (blk.dirty ++ [(0, 0, 96), (1, 0, 24), (3, 0, 32)]) q ∨ Hp σ0 m0 g q ∨ Out σ0 S m0 q ∨ Unm m0 q) →
      Done rt S σ0 x s n m0 st' := by
    intro Sy st' j hj hj12 hm hw hc hpw hlen hks e1 e2 e3 e4
    subst hj
    refine .inl ⟨e1, e2, post_of hpre hS e3 ((hm.df).trans hdf)
      (exit_so hpre hS hA rfl rfl hb3 hown (by decide +kernel) e4)
      (rtAt_frb hpre hS hA rfl rfl hb3 hnb hrt hm hw (by decide +kernel)) (cap := 4) hl
      (hnb.kept (hm.kept_ro hA.wf)) (by decide) (by omega) hc hpw hlen hks (hh.trans (hole_walk hm hA.wf rfl))⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wBlk ⟨trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- `n = 1`
    have h1 : n = 1 := by
      have := hcd.1
      simp only [SBool.eval, Sym.eval, ProverAsm.Bus.X64.Coarsen.eq64, ProverAsm.Bus.X64.Coarsen.envAt_vars,
        beq_iff_eq] at this
      rw [← h21, this]; rfl
    obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := [(0, 0, 96), (1, 0, 24), (3, 0, 32)]) (by decide +kernel)
    have w0 := usize_leaf (off := 0) (v := .lit 4) hm hb1 (by decide) (by decide +kernel)
    have w8 := usize_leaf (off := 8) (v := .ptr 3 0) hm hb1 (by decide) (by decide +kernel)
    have w16 := usize_leaf (off := 16) (v := .lit 1) hm hb1 (by decide) (by decide +kernel)
    have wx := usize_leaf (off := 0) (v := .var 20) hm hb3 (by decide) (by decide +kernel)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0 wx
    refine .done _ (.inl (hret 1 h1 (.inl rfl) hm (by
      have h := (by decide +kernel : exitOk 96 blk.toCut wBlk.S0 (.var 16) [(0, 0, 96), (1, 0, 24), (3, 0, 32)] = true)
      simp only [exitOk, Bool.and_eq_true] at h; exact h.2) w0 ?_ w16 ?_ e1 e2 e3 e4))
    · have : (Sym.ptr 3 0).eval (blk.envAt k g st.data) = g 25 :=
        (Env.base_eq hb3).symm ▸ BitVec.add_zero _
      rw [this] at w8; exact w8
    · rw [powersFrom_one]
      refine ⟨by unfold NoWrap; simp; omega, ?_⟩
      have := wx.2
      rw [show (Sym.var 20).eval (blk.envAt k g st.data) = W x from h20] at this
      simpa [toBytes_eq] using this
  · -- `n = 2`
    have h2 : n = 2 := by
      have := hcd.1
      simp only [SBool.eval, Sym.eval, ProverAsm.Bus.X64.Coarsen.eq64, ProverAsm.Bus.X64.Coarsen.envAt_vars,
        beq_iff_eq] at this
      rw [← h21, this]; rfl
    obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := [(0, 0, 96), (1, 0, 24), (3, 0, 32)]) (by decide +kernel)
    have w0 := usize_leaf (off := 0) (v := .lit 4) hm hb1 (by decide) (by decide +kernel)
    have w8 := usize_leaf (off := 8) (v := .ptr 3 0) hm hb1 (by decide) (by decide +kernel)
    have w16 := usize_leaf (off := 16) (v := .lit 2) hm hb1 (by decide) (by decide +kernel)
    have wx := usize_leaf (off := 0) (v := .var 20) hm hb3 (by decide) (by decide +kernel)
    have wy := usize_leaf (off := 8) hm hb3 (by decide) store8_1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0 wx
    rw [e8 blk_check1] at wy
    refine .done _ (.inl (hret 2 h2 (.inr rfl) hm (by
      have h := (by decide +kernel : exitOk 96 blk.toCut wBlk.S1 (.var 16) [(0, 0, 96), (1, 0, 24), (3, 0, 32)] = true)
      simp only [exitOk, Bool.and_eq_true] at h; exact h.2) w0 ?_ w16 ?_ e1 e2 e3 e4))
    · have : (Sym.ptr 3 0).eval (blk.envAt k g st.data) = g 25 :=
        (Env.base_eq hb3).symm ▸ BitVec.add_zero _
      rw [this] at w8; exact w8
    · rw [powersFrom_two]
      exact ksAt_two (by unfold NoWrap; omega) (by rw [← h20]; exact wx) wy
  · -- `clmul(x · s, s)`
    have hb0 : (blk.envAt k g st.data).regions[0]? = some (g 17, 104) := rfl
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 96 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (blk.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb0, base17 hA]; exact BitVec.add_zero _
    have hn2 : 2 < n := by
      have c1 := hcd.1
      have c2 := hcd.2.1
      simp only [SBool.eval, Sym.eval, ProverAsm.Bus.X64.Coarsen.eq64, ProverAsm.Bus.X64.Coarsen.envAt_vars] at c1 c2
      have hne1 : (g 21).toNat ≠ 1 := fun h => by
        simp only [beq_eq_false_iff_ne, ne_eq] at c2; exact c2 (BitVec.eq_of_toNat_eq h)
      have hne2 : (g 21).toNat ≠ 2 := fun h => by
        simp only [beq_eq_false_iff_ne, ne_eq] at c1; exact c1 (BitVec.eq_of_toNat_eq h)
      omega
    have hrdi : reg st1.data .rdi = W (x * s) := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi rdiB rdiB_eq]
      exact eval_mul rdiB_check (by rw [ProverAsm.Bus.X64.Coarsen.envAt_vars, hpr.2.1, ← hpr.1])
        (by rw [ProverAsm.Bus.X64.Coarsen.envAt_vars, hpr.2.2, ← hpr.1])
    have hrsi : reg st1.data .rsi = W s := (hm.regs .rsi (.var 22) rfl).trans hpr.1
    have hw : writesWithin wBlk.S2 [(0, 0, 96), (3, 0, 32)] = true := by decide +kernel
    have hrt1 := rtAt_frb hpre hS hA rfl rfl hb3 hnb hrt hm hw (by decide +kernel)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have wx := usize_leaf (off := 0) (v := .var 20) hm hb3 (by decide) (by decide +kernel)
    have wy := usize_leaf (off := 8) hm hb3 (by decide) store8_2
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at wx
    rw [e8 blk_check2] at wy
    have hks1 : KsAt st1.data.dmem (g 25) [x, x * s] := ksAt_two (by unfold NoWrap; omega) (by rw [← h20]; exact wx) wy
    refine Eventually.mono (clmul_step hc hpre hSc hA (by decide +kernel) hreg hm hpc hrsp rfl
      (σ := [(28, .ptr 3 0), (29, .lit 4)]) (res := [(.rax, 26), (.rdx, 27)]) (p := 3)
      (lim := [(0, 0, 96), (3, 0, 32)]) (by decide +kernel) (by decide +kernel) (fun _ _ => fresh2_none (by decide))
      rfl rfl (fun d a h => h.elim (fun h => (ProverAsm.Bus.X64.Coarsen.cov_blk (B := c2) (r := 3)
        (gC_gok _ _ _ _ _) (by decide +kernel) (by decide +kernel) hb3 (Hb := Hp σ0 m0 _) hown h).imp_right .inl)
        fun h => .inr (.inl h)) fun st2 hq hhq => ?_) fun st2 h => .inr ⟨_, h⟩
    have hso := hq.2.2.2.1
    have hk2 : Kept st1.data.dmem st2.data.dmem := hq.1.2
    have e28 : (Sym.ptr 3 0).eval (blk.envAt k g st.data) = g 25 :=
      (Env.base_eq hb3).symm ▸ BitVec.add_zero _
    refine ⟨(hh.trans (hole_walk hm hA.wf rfl)).trans hhq, hq.2.2.2.2.trans ((hm.df).trans hdf), ⟨h19, h20, h21⟩,
      hpr.1, hn2, rfl,
      ⟨σ1, rtAt_scratch hB hSc hrsp hrt1 hso hk2, ?_, ?_, ?_, show 2 ≤ 4 by decide, show 8 * 4 < 2 ^ 63 by decide,
        show 0 < 4 by decide⟩, ?_, ?_⟩
    · show σ1.live = ((Sym.ptr 3 0).eval (blk.envAt k g st.data), 8 * 4) :: σ0.live
      rw [e28]; exact hl
    · show NewBlk σ0 m0 σ1 st2.data ((Sym.ptr 3 0).eval (blk.envAt k g st.data)) (8 * 4)
      rw [e28]; exact (hnb.kept hk1).kept hk2
    · show KsAt st2.data.dmem ((Sym.ptr 3 0).eval (blk.envAt k g st.data)) (powersFrom x s 2)
      rw [e28, powersFrom_two]
      exact KsAt.move hks1 hks1.1 fun j hj => hso _ (not_scratch hB hSc hrsp (.inr (.inr (hown j (by simp at hj; omega)))))
    · show reg st2.data .rax = _
      rw [hq.2.1, hrdi, hrsi]
    · show reg st2.data .rdx = _
      rw [hq.2.2.1, hrdi, hrsi]

end

end

end ProverAsm.Layout.X64.GPowInit.FromIter
