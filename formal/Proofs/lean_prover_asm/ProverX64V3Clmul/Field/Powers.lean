module

public import ProverX64V3Clmul.Field.Powers.Loop
public import ProverX64V3Clmul.Runtime.Common
public import ProverX64V3Clmul.Shim.Spec
import ProverAsm.Heavy

/-!
# `field::powers` on x86-64

**`powers_spec`**: rustc's `field::powers`, placed anywhere in the program, with `malloc` meeting
the runtime's contract, meets its contract (`PowersPre`, `PowersPost`) or stops on an allocation
failure (`Shim.SpecOrAlloc`): `capacity_overflow` is dead below `PowersPre.nLt` (`edgeE`), and the
only other stop is `handle_error` after a null `malloc` (`edgeM`).
-/

namespace ProverX64V3Clmul.Field.Powers

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.FieldE ProverAsm.Runtime
open LeanVM.Parameters ProverX64V3Clmul.Field.FieldPowers

set_option Elab.async false

@[expose] public section

/-- No heap before the loop. -/
def NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- At the entry: the labels, the direction flag, memory as at the entry outside the frame. -/
def PE [Kraken.Labels] (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Labs g ∧ d.df = false ∧ SameOutside m0.dmem d.dmem (Frame m0)

/-- Past the length check: the labels, the direction flag, `24 n` in range, and memory changed only
in the frame. -/
def PP [Kraken.Labels] (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Labs g ∧ d.df = false ∧ nOf m0 < 384307168202282326 ∧ SameOutside m0.dmem d.dmem (Frame m0)

/-- After `malloc`. -/
def PM [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Labs g ∧ Mal rt S σ m0 (g 21) d

/-- Past `malloc`'s check. -/
def PX [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Labs g ∧ Mal rt S σ m0 (g 21) d ∧ g 21 ≠ 0

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {x : F192} {m0 : MachineData}

omit [Host] in
theorem regions_base {c : Cut} (hrs : c.rs = baseRs) {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} :
    (c.env g d ret).regions = [(g 17, 168), (g Reg64.rdi.idx, 24), (g Reg64.rsi.idx, 24),
      (g 18, 8), (g 19, 4), (g 20, 16)] := by
  simp [Cut.env, Env.ofMachine, Cut.regions, hrs, baseRs]

omit [Host] in
/-- A write in `lim0`'s range: in the frame. -/
theorem lim0_frame {env : Env} {g : Nat → BitVec 64} {n : Nat}
    (h0 : env.regions[0]? = some (g 17, n)) (h17 : g 17 + BitVec.ofNat 64 powersFrame = rspOf m0)
    {a : BitVec 64} (h : InLim env lim0 a) : Frame m0 a := by
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := h
  simp only [lim0, List.mem_singleton] at hp
  subst hp
  rw [h0] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  have hfb : rspOf m0 - BitVec.ofNat 64 powersFrame = g 17 := by
    rw [← h17, BitVec.add_sub_cancel]
  unfold Frame InRange
  rw [hfb, BitVec.toNat_sub]
  have := a.isLt
  have := (g 17).isLt
  unfold powersFrame
  simp only [Nat.add_zero] at h1 h2
  omega

omit [Host] in
/-- A write in `limO`'s ranges: in the frame or at `out`. -/
theorem limO_frame {env : Env} {g : Nat → BitVec 64} {n : Nat}
    (h0 : env.regions[0]? = some (g 17, n)) (h1 : env.regions[1]? = some (reg m0 .rdi, 24))
    (h17 : g 17 + BitVec.ofNat 64 powersFrame = rspOf m0)
    {a : BitVec 64} (h : InLim env limO a) : Frame m0 a ∨ InRange (reg m0 .rdi) 24 a := by
  obtain ⟨p, hp, b, sz, hb, ha1, ha2⟩ := h
  simp only [limO, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact .inl (lim0_frame h0 h17 ⟨_, List.mem_singleton_self _, b, sz, hb, ha1, ha2⟩)
  · rw [h1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    refine .inr ?_
    unfold InRange
    rw [BitVec.toNat_sub]
    have := a.isLt
    simp only [Nat.add_zero] at ha1 ha2
    omega

/-- `24 n`, as the code computes it, for `n` below `isize::MAX / 24`. -/
theorem eval_n24 {env : Env} (h : (env.vars 3).toNat < 384307168202282326) :
    n24S.eval env = BitVec.ofNat 64 (24 * (env.vars 3).toNat) := by
  simp only [n24S, nS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  show _ = 24 * (env.vars 3).toNat % 2 ^ 64
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [h64, show Reg64.rdx.idx = 3 from rfl]
  have := h
  omega

theorem stackBase_toNat (hpre : PowersPre rt S σ x m0) :
    (stackBase S m0).toNat = (rspOf m0).toNat - (S + powersFrame) := by
  have := hpre.rt.1.1
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (rspOf m0).isLt
  omega

/-- An area of the precondition is no outer memory. -/
theorem area_out (hpre : PowersPre rt S σ x m0) {a : BitVec 64} {n : Nat}
    (h : Area S σ m0 a n) {i : Nat} (hi : i < n) : ¬ Out S σ m0 (a + BitVec.ofNat 64 i) := by
  rintro (h' | h')
  · exact h.2.2.2 i hi h'
  · have hst := h.2.2.1
    have hnw := h.2.1
    unfold Apart at hst
    unfold NoWrap at hnw
    unfold InRange at h'
    rw [stackBase_toNat hpre] at hst
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    rw [h64] at hnw
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, h64,
      show (rspOf m0 - BitVec.ofNat 64 (S + powersFrame)).toNat = (rspOf m0).toNat - (S + powersFrame)
        from stackBase_toNat hpre] at h'
    have := (rspOf m0).isLt
    have := hpre.rt.1.1
    rw [h64] at *
    omega

/-- **The regions of the cuts before the loop are no outer memory.** -/
theorem base_out (hpre : PowersPre rt S σ x m0) {c : Cut} (hrs : c.rs = baseRs)
    {g : Nat → BitVec 64} (hlab : Labs g) (h17 : g 17 + BitVec.ofNat 64 powersFrame = rspOf m0)
    (hdi : g Reg64.rdi.idx = reg m0 .rdi) (hsi : g Reg64.rsi.idx = reg m0 .rsi) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) →
      ∀ i < n, ¬ Out S σ m0 (b + BitVec.ofNat 64 i) := by
  intro r b n hb i hi
  rw [Cut.regions_get, hrs] at hb
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  match r, hb with
  | 0, hb =>
    simp only [baseRs, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨h17', -, hr8⟩ := frame_toNat hpre h17
    have hS := hpre.rt.1.1
    have hp : (g 17 + BitVec.ofNat 64 i).toNat = (g 17).toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, h64]; rw [h64] at hr8; unfold powersFrame at *; omega
    have hsc : scratchRet m0 (S + powersFrame) (g 17 + BitVec.ofNat 64 i) := by
      unfold scratchRet InRange
      rw [BitVec.toNat_sub, hp, stackBase_toNat hpre, h64]
      unfold powersFrame at *
      omega
    rintro (h' | h')
    · exact hpre.rt.2.2.2.1 _ hsc h'
    · unfold InRange at h'
      rw [BitVec.toNat_sub, hp, stackBase_toNat hpre, h64] at h'
      unfold powersFrame at *
      omega
  | 1, hb =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hdi]; exact area_out hpre hpre.out hi
  | 2, hb =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hsi]; exact area_out hpre hpre.xp hi
  | 3, hb =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hlab.got]
    have hm : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
    rintro (h' | h')
    · exact (hpre.rt.2.2.2.2.1.1 "malloc" hm).2.2 i hi h'
    · refine hpre.rt.2.2.2.2.2 "malloc" hm i hi ?_
      unfold scratchRet InRange at *
      omega
  | 4, hb =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hlab.one]; exact area_out hpre hpre.one hi
  | 5, hb =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hlab.spill]; exact area_out hpre hpre.spill hi
  | _ + 6, hb => simp [baseRs] at hb

omit [Host] in
/-- `24 n` below `2^64`, for `n` below `isize::MAX / 24`. -/
theorem n24_mod {n : Nat} (h : n < 384307168202282326) : 24 * n % 18446744073709551616 = 24 * n :=
  Nat.mod_eq_of_lt (by omega)

theorem edgeP (hpre : PowersPre rt S σ x m0) (hp : Placed code k) (hmal : MallocSpec rt S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 160 (Out S σ m0) NoH pC (PP m0) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ Done rt S σ x m0 st' ∨
      ∃ g', At2 k m0 160 (Out S σ m0) NoH mC (PM rt S σ m0) g' st' (rtRel σ.own)) st := by
  obtain ⟨hlab, hdf, hnb, hso0⟩ := hA.p
  have hvars : (pC.envAt k g st.data).vars = g := rfl
  have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hreg : (pC.envAt k g st.data).regions = _ := regions_base (c := pC.toCut) rfl
  have hn24 : n24S.eval (pC.envAt k g st.data) = BitVec.ofNat 64 (24 * nOf m0) := by
    rw [eval_n24 (by rw [hvars, h3]; exact hnb), hvars, h3]
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  refine At2.walk hp hA wP ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `n = 0`: the dangling buffer, the return.
    have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 3) (.var 3)) (.lit 0)).eval
        (pC.envAt k g st.data) = true := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hvars, low_W64, ext_W64,
      BitVec.and_self, beq_iff_eq] at hc1
    have hn0 : reg m0 .rdx = 0#64 := by rw [← h3, hc1]
    obtain ⟨h1, h2, h3', -⟩ := hA.exit hm hpc (lim := limO) ok_wP_ret.1
    have hw : writesWithin wP.S0 limO = true := by
      have := ok_wP_ret.1
      simp only [exitOk, Bool.and_eq_true] at this
      exact this.2
    have hso := hm.sameOutside_within hA.wf hw
    have hdi : g Reg64.rdi.idx = reg m0 .rdi := hA.fixed.regs .rdi
    have hb1 : (pC.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
      rw [hreg, hdi]; rfl
    have hmem := ok_wP_ret.2
    have hf0 : ∀ i < 8, findWrite 1 (0 + i) wP.S0.mem = some (.lit 0, i) := by rw [hmem]; decide
    have hf8 : ∀ i < 8, findWrite 1 (8 + i) wP.S0.mem = some (.lit 8, i) := by rw [hmem]; decide
    have hf16 : ∀ i < 8, findWrite 1 (16 + i) wP.S0.mem = some (.lit 0, i) := by rw [hmem]; decide
    have hw0 := hm.bytesAt_write (n := 8) hb1 (o := 0) (by omega) hf0
    have hw8 := hm.bytesAt_write (n := 8) hb1 (o := 8) (by omega) hf8
    have hw16 := hm.bytesAt_write (n := 8) hb1 (o := 16) (by omega) hf16
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hw0
    have e0 : (Sym.lit 0).eval (pC.envAt k g st.data) = reg m0 .rdx := by rw [hn0]; rfl
    rw [e0] at hw0 hw16
    refine .done _ (.inl ⟨h1, h2, Saved.toRel h3', by rw [hm.df]; exact hdf, 8#64, hw0, hw8, hw16, fun j hj ↦ ?_,
      .inl ⟨by rw [hn0]; rfl, rfl, hso0.trans hso |>.mono fun a h ↦ h.elim .inl
        (limO_frame (by rw [hreg]; rfl) hb1 hA.fixed.base)⟩⟩)
    rw [hn0] at hj
    exact absurd hj (by simp)
  · -- `n ≠ 0` and `24 n = 0`: no such `n` below `isize::MAX / 24`.
    exfalso
    have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 3) (.var 3)) (.lit 0)).eval
        (pC.envAt k g st.data) = false := hc.1
    have hc2 : (SBool.cmp .eq .W64 (.bin .and .W64 n24S n24S) (.lit 0)).eval
        (pC.envAt k g st.data) = true := hc.2.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hvars, low_W64, ext_W64,
      BitVec.and_self, beq_eq_false_iff_ne] at hc1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hn24, low_W64, ext_W64,
      BitVec.and_self, beq_iff_eq] at hc2
    have hne : nOf m0 ≠ 0 := fun h ↦ hc1 (by
      rw [h3]; exact BitVec.eq_of_toNat_eq (by unfold nOf at h; rw [h]; rfl))
    have := congrArg BitVec.toNat hc2
    rw [BitVec.toNat_ofNat, h64, n24_mod hnb, BitVec.toNat_zero] at this
    exact hne ((Nat.mul_eq_zero.mp this).resolve_left (by decide))
  · -- `n ≠ 0`: `malloc(24 n)` through its GOT slot.
    have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 n24S n24S) (.lit 0)).eval
        (pC.envAt k g st.data) = false := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hn24, low_W64, ext_W64,
      BitVec.and_self, beq_eq_false_iff_ne] at hc1
    have hn0 : 0 < nOf m0 := Nat.pos_of_ne_zero fun h ↦ hc1 (by rw [h])
    have hdi : g Reg64.rdi.idx = reg m0 .rdi := hA.fixed.regs .rdi
    have hsi : g Reg64.rsi.idx = reg m0 .rsi := hA.fixed.regs .rsi
    have hfb : rspOf m0 - BitVec.ofNat 64 powersFrame = g 17 := by
      rw [← hA.fixed.base]; exact BitVec.add_sub_cancel _ _
    -- The callee's entry: `24 n` in RDI, RSP at the frame's base.
    have hrdi : reg st'.data .rdi = BitVec.ofNat 64 (24 * nOf m0) := by
      show st'.data.regs.get64 .rdi = _
      rw [hm.regs .rdi _ ok_wP_malloc.2.2.2.1, hn24]
    have h24 : (reg st'.data .rdi).toNat = 24 * nOf m0 := by
      rw [hrdi, BitVec.toNat_ofNat, h64, n24_mod hnb]
    have hrsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 powersFrame := by
      rw [show rspOf st'.data = _ from hm.regs .rsp _ ok_wP_malloc.2.2.2.2, hfb]
      show (pC.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [show (pC.envAt k g st.data).base 0 = g 17 by simp [Env.base, hreg]]
      exact BitVec.add_zero _
    have hk1 : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hso1 : SameOutside m0.dmem st'.data.dmem (Frame m0) :=
      hso0.trans (hm.sameOutside_within hA.wf ok_wP_malloc.2.1) |>.mono fun a h ↦ h.elim id
        (lim0_frame (by rw [hreg]; rfl) hA.fixed.base)
    have hPc : RtPre rt S σ st'.data ∧ 0 < (reg st'.data .rdi).toNat ∧ st'.data.df = false :=
      ⟨ProverX64V3Clmul.Runtime.RtPre.of_push_rt (j := powersFrame) hpre.rt hrsp (Kept.toRel hk1) hso1,
        by rw [h24]; omega, by rw [hm.df]; exact hdf⟩
    -- `malloc`'s scratch stack is the outer memory below the frame.
    have hsc : ∀ a, scratch st'.data S a → Out S σ m0 a := fun a h ↦ by
      unfold scratch at h
      rw [hrsp, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm powersFrame S] at h
      exact .inr h
    refine Eventually.mono (At2.call (hA.toRel (rel := rtRel σ.own)) hm hpc (hmal σ) hPc rfl (σ := []) (res := [(.rax, 21)])
      (resM := []) (p := 6) (lim := lim0) (clim := []) (cp := [])
      (Rc := fun a ↦ σ.own a ∨ scratch st'.data S a ∨ False ∨ (st'.data.dmem.get? a).isNone)
      ok_wP_malloc.1 fun st2 ⟨⟨σ', hal⟩, hdf2⟩ ↦ ?_) fun _ h ↦ .inr ⟨_, h⟩
    rw [h24] at hal
    have hg : ∀ j, j ≠ 21 → gC [] [(.rax, 21)] [] (pC.envAt k g st.data) st2.data j = g j :=
      fun j hj ↦ by simp [gC, beq_false_of_ne (Ne.symm hj), sv, Sym.eval, hvars]
    have hg21 : gC [] [(.rax, 21)] [] (pC.envAt k g st.data) st2.data 21 = reg st2.data .rax := by
      simp [gC]
    refine ⟨⟨hal.1.frame.mono fun a h ↦ .inr (.inl h), fun a h ↦ ?_, fun r b n hb i hi h ↦ ?_,
        KeptRel.map_rt hal.1.keep fun a h ↦ ⟨Or.inl h, Or.inl h⟩, hal.1.regs⟩,
      (fun c hc ↦ by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq ↦ by cases hq),
      (fun q hq ↦ by cases hq),
      fun a h ↦ .inl (covered_all (ex := exOf [(.rax, 21)] []) (gC_gok _ _ _ _ _)
        ok_wP_malloc.2.2.1 (h.elim id False.elim)),
      ⟨by rw [hg 18 (by decide)]; exact hlab.got, by rw [hg 19 (by decide)]; exact hlab.one,
        by rw [hg 20 (by decide)]; exact hlab.spill⟩,
      by rw [hg21]; exact ⟨hn0, hnb, st'.data, st2.data, σ', hrdi, hrsp, hso1, hk1, hal,
        Kept.refl _, SameOutside.refl _ _, hdf2⟩⟩
    · -- The footprint: the runtime's, the scratch stack, or no data memory at `st'`.
      rcases h with h | h | h | h
      · exact .inl (.inl h)
      · exact .inl (hsc a h)
      · exact h.elim
      · exact (KeptRel.isNoneRt (R := σ.own) (Kept.toRel hk1) h).elim (fun h' ↦ .inl (.inl h')) .inr
    · -- The cut's regions are no outer memory and are data memory at `st'`.
      have hno := base_out hpre (c := pC.toCut) rfl hlab hA.fixed.base hdi hsi r b n hb i hi
      rcases h with h | h | h | h
      · exact hno (.inl h)
      · exact hno (hsc _ h)
      · exact h
      · have := hm.kept_ro hA.wf _ (hA.wf.mapped r b n hb i hi)
        rw [Option.isNone_iff_eq_none] at h
        rw [h] at this
        exact absurd this (by decide)

theorem edgeM (hpre : PowersPre rt S σ x m0) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 160 (Out S σ m0) NoH mC (PM rt S σ m0) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ ProverAsm.Statement.AtAllocFailure st' ∨
      ∃ g', At2 k m0 160 (Out S σ m0) NoH xC (PX rt S σ m0) g' st' (rtRel σ.own)) st := by
  obtain ⟨hlab, hmal⟩ := hA.p
  have hvars : (mC.envAt k g st.data).vars = g := rfl
  refine At2.walk hp hA wM ⟨rfl, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ ↦
        .done _ (.inl ⟨_, by simp [ProverAsm.Statement.allocFailureEntries], hpc.1⟩),
      fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exfalso
    have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 3) (.var 3)) (.lit 0)).eval
        (mC.envAt k g st.data) = true := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hvars, low_W64, ext_W64,
      BitVec.and_self, beq_iff_eq] at hc1
    have := hmal.1
    unfold nOf at this
    rw [show reg m0 .rdx = g 3 from (hA.fixed.regs .rdx).symm, hc1] at this
    exact absurd this (by decide)
  · have hc2 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 21) (.var 21)) (.lit 0)).eval
        (mC.envAt k g st.data) = false := hc.2.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hvars, low_W64, ext_W64,
      BitVec.and_self, beq_eq_false_iff_ne] at hc2
    have hreg : (mC.envAt k g st.data).regions = _ := regions_base (c := mC.toCut) rfl
    have hso := hm.sameOutside_within hA.wf (edgeOkF_writes ok_wM.1)
    have hk := hm.kept_ro hA.wf
    refine .done _ (.inr ⟨gOf [] (mC.envAt k g st.data), ?_⟩)
    refine hA.nextF (H' := NoH) (P' := PX rt S σ m0) (B := xC) hm hpc ok_wM.1
      (fresh2_none (Nat.le_of_eq rfl)) (fun q hq ↦ by cases hq)
      (bounds_base hpre (c := xC.toCut) rfl hA.fixed.base hlab.spill)
      (fun a h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wM.2 (h.elim id False.elim)))
      ⟨hlab, hmal.step hk hm.df hso fun a h ↦ .inl (lim0_frame (by rw [hreg]; rfl) hA.fixed.base h), hc2⟩

/-- **The length check**: `n < 2^58` passes it, so `capacity_overflow` is not reached. -/
theorem edgeE (hpre : PowersPre rt S σ x m0) (hp : Placed code k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 160 (Out S σ m0) NoH entryC (PE m0) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k m0 160 (Out S σ m0) NoH pC (PP m0) g' st') st := by
  obtain ⟨hlab, hdf, hso0⟩ := hA.p
  have hvars : (entryC.envAt k g st.data).vars = g := rfl
  refine At2.walk hp hA wEntry ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  · have hc1 : (SBool.cmp .ult .W64 (.var 3) (.lit 384307168202282326)).eval
        (entryC.envAt k g st.data) = true := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hvars, BitVec.ult] at hc1
    have hg : gOf [] (entryC.envAt k g st.data) = g := rfl
    have hreg : (entryC.envAt k g st.data).regions = _ := regions_base (c := entryC.toCut) rfl
    have hso := hm.sameOutside_within hA.wf (edgeOkF_writes ok_wEntry.1)
    refine .done _ ⟨gOf [] (entryC.envAt k g st.data), ?_⟩
    refine hA.nextF (H' := NoH) (P' := PP m0) (B := pC) hm hpc ok_wEntry.1
      (fresh2_none (Nat.le_of_eq rfl)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (fun a h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wEntry.2 (h.elim id False.elim)))
      ?_
    rw [hg]
    refine ⟨hlab, ?_, ?_, hso0.trans hso |>.mono fun a h ↦ h.elim id
      (lim0_frame (by rw [hreg]; rfl) hA.fixed.base)⟩
    · rw [hm.df]; exact hdf
    · unfold nOf
      rw [show reg m0 .rdx = g 3 from (hA.fixed.regs .rdx).symm]
      simpa using hc1
  · -- `capacity_overflow`: dead, as `n < 2^58 < 384307168202282326`.
    exfalso
    have hc1 : (SBool.cmp .ult .W64 (.var 3) (.lit 384307168202282326)).eval
        (entryC.envAt k g st.data) = false := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hvars, BitVec.ult] at hc1
    have hge : ¬ (g 3).toNat < 384307168202282326 := by simpa using hc1
    have hn := hpre.nLt
    rw [show reg m0 .rdx = g 3 from (hA.fixed.regs .rdx).symm] at hn
    exact hge (Nat.lt_trans hn (by norm_num))

/-- **To the loop's head**: `x`'s limbs loaded, the accumulator `ONE`, the index `0`. -/
theorem edgeX (hpre : PowersPre rt S σ x m0) (hp : Placed code k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 160 (Out S σ m0) NoH xC (PX rt S σ m0) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k m0 160 (Out S σ m0) (Hh 0) hC (PH rt S σ x m0) g' st' (rtRel σ.own)) st := by
  obtain ⟨hlab, hmal, hne⟩ := hA.p
  have hvars : (xC.envAt k g st.data).vars = g := rfl
  refine At2.walk hp hA wX ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hreg : (xC.envAt k g st.data).regions = _ := regions_base (c := xC.toCut) rfl
  have hso := hm.sameOutside_within hA.wf (edgeOkF_writes ok_wX.1)
  have hk := hm.kept_ro hA.wf
  have hmal' := hmal.step hk hm.df hso fun a h ↦ .inl (lim0_frame (by rw [hreg]; rfl) hA.fixed.base h)
  have hkeep : ∀ j, j < 22 ∨ 30 < j → gOf σX (xC.envAt k g st.data) j = g j := fun j hj ↦ gOf_keep (by
    intro q hq
    simp only [σX, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega)
  have hlab' : Labs (gOf σX (xC.envAt k g st.data)) := ⟨by rw [hkeep 18 (by omega)]; exact hlab.got,
    by rw [hkeep 19 (by omega)]; exact hlab.one, by rw [hkeep 20 (by omega)]; exact hlab.spill⟩
  have h21 : gOf σX (xC.envAt k g st.data) 21 = g 21 := hkeep 21 (by omega)
  have h28 : gOf σX (xC.envAt k g st.data) 28 = 0#64 := (gOf_given (σ := σX) (j := 28) rfl).trans rfl
  have h29 : gOf σX (xC.envAt k g st.data) 29 = 0#64 := (gOf_given (σ := σX) (j := 29) rfl).trans rfl
  have h30 : gOf σX (xC.envAt k g st.data) 30 = g 21 := (gOf_given (σ := σX) (j := 30) rfl).trans rfl
  have hn := hmal.1
  have hb2 : (xC.envAt k g st.data).base 2 = reg m0 .rsi := by
    simp only [Env.base, hreg]; exact hA.fixed.regs .rsi
  have hxm : F192At (xC.envAt k g st.data).mem0 (reg m0 .rsi) x := x_after hpre hmal hne
  obtain ⟨hx0, hx8, hx16⟩ := hxm
  have hl : ∀ (j o : Nat) (w : BitVec 64), σX.lookup j = some (.load 2 o 8) →
      KeccakF.WordAt (xC.envAt k g st.data).mem0 (reg m0 .rsi + BitVec.ofNat 64 o) w → gOf σX (xC.envAt k g st.data) j = w :=
    fun j o w hj hw ↦ by
      rw [← hb2] at hw
      exact (gOf_given hj).trans (KeccakF.load_of_wordAt hw)
  refine .done _ ⟨gOf σX (xC.envAt k g st.data), ?_⟩
  refine hA.nextF (H' := Hh 0) (P' := PH rt S σ x m0) (B := hC) hm hpc ok_wX.1
    (elem_fresh hpre hmal' hne hlab' (by rw [hkeep 17 (by omega)]; exact hA.fixed.base)
      (by rw [hkeep _ (by decide)]; exact hA.fixed.regs .rdi)
      (by rw [hkeep _ (by decide)]; exact hA.fixed.regs .rsi) (j := 0) hn
      (by rw [h30]; simp)) ?_ ?_ ?_ ?_
  · exact alias_loop rfl (by rw [h30, h21, h29]; simp)
  · exact bounds_loop hpre rfl (by rw [hkeep 17 (by omega)]; exact hA.fixed.base) hlab'.spill
  · intro a h
    exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wX.2 (h.elim id False.elim))
  · refine ⟨hlab', by rw [h21]; exact hmal', by rw [h21]; exact hne, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [h28]; exact hn
    · rw [h29, h28]; rfl
    · rw [h30, h29, h21]; simp
    · rw [f192Of_eq, hl 22 0 x.c0 rfl (by simpa using hx0), hl 23 8 x.c1 rfl hx8,
        hl 24 16 x.c2 rfl hx16]
    · rw [h28, f192Of_eq, (gOf_given (σ := σX) (j := 25) rfl).trans rfl,
        (gOf_given (σ := σX) (j := 26) rfl).trans rfl, (gOf_given (σ := σX) (j := 27) rfl).trans rfl]
      simp only [BitVec.toNat_zero, pow_zero]
      exact E.one_def.symm
    · intro j hj
      rw [h28] at hj
      simp at hj

/-! ## The entry -/

omit [Host] in
/-- Byte `i` of a little-endian word `v` of `n` bytes is digit `i` of `v`. -/
theorem get?_of_wordAt {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) {i : Nat}
    (hi : i < n) : d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat (v / 256 ^ i)) := by
  induction n generalizing a v i with
  | zero => omega
  | succ n ih =>
    obtain ⟨hmap, hv⟩ := h
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hmap 0 (by omega))
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hb
    have hw : wordOf d a (n + 1) = b.toNat + 256 * wordOf d (a + 1#64) n := by
      unfold wordOf
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
        ← List.sum_map_mul_left]
      simp only [BitVec.add_zero, hb, Option.getD_some, pow_zero, mul_one]
      congr 2
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j, pow_succ]
      ring
    have hmap' : Mapped d (a + 1#64) n := fun j hj ↦ by
      have := hmap (j + 1) (by omega)
      rwa [Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc] at this
    cases i with
    | zero =>
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hb, ← hv, hw, pow_zero,
        Nat.div_one]
      congr 1
      apply UInt8.toNat.inj
      simp
    | succ i =>
      have := ih ⟨hmap', rfl⟩ (i := i) (by omega)
      rw [show a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm], this, ← hv, hw, pow_succ',
        ← Nat.div_div_eq_div_mul]
      congr 3
      have := b.toNat_lt
      omega

omit [Host] in
/-- Ranges that do not wrap are apart when no byte of the second lies in the first. -/
theorem apart_of_notIn {a b : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n')
    (ha : NoWrap a n) (h : ∀ i < n', ¬ InRange a n (b + BitVec.ofNat 64 i)) :
    Apart a n b n' := by
  have := b.isLt
  unfold NoWrap at ha
  unfold Apart
  by_contra hc
  rcases Nat.lt_or_ge b.toNat a.toNat with hab | hab
  · apply h (a.toNat - b.toNat) (by omega)
    rw [inRange_iff ha, toNat_add_ofNat _ _ (by omega)]
    omega
  · apply h 0 hn'
    rw [inRange_iff ha, toNat_add_ofNat _ _ (by omega)]
    omega

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 160 labs

theorem g0_low {j : Nat} (hj : j < 18) : g0 m0 j = fixedG m0 160 j := entryG_low hj

theorem g0_labs : Labs (g0 m0) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (show entryG _ _ _ _ = _; unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl)

/-- **The entry**: the caller's state at `powers`' address is at the entry cut. -/
theorem at_entry (hpre : PowersPre rt S σ x m0) :
    At2 k m0 160 (Out S σ m0) NoH entryC (PE m0) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  have hlab : Labs (g0 m0) := g0_labs
  obtain ⟨F, hF⟩ : ∃ F, F = rspOf m0 - BitVec.ofNat 64 powersFrame := ⟨_, rfl⟩
  have hfb : g0 m0 17 = F := by rw [g0_low (by decide), hF]; rfl
  have h17 : g0 m0 17 + BitVec.ofNat 64 powersFrame = rspOf m0 := by
    rw [hfb, hF]; exact BitVec.sub_add_cancel _ _
  have hdi : g0 m0 Reg64.rdi.idx = reg m0 .rdi :=
    (g0_low (by decide)).trans (fixedG_reg m0 160 .rdi)
  have hsi : g0 m0 Reg64.rsi.idx = reg m0 .rsi :=
    (g0_low (by decide)).trans (fixedG_reg m0 160 .rsi)
  have hreg : (entryC.envAt k (g0 m0) m0).regions = [(F, 168), (reg m0 .rdi, 24),
      (reg m0 .rsi, 24), (gotAddr "malloc", 8), (addrOf oneLabel, 4), (addrOf spillLabel, 16)] := by
    rw [show (entryC.envAt k (g0 m0) m0).regions = _ from regions_base (c := entryC.toCut) rfl,
      hfb, hdi, hsi, hlab.got, hlab.one, hlab.spill]
  have hpf : powersFrame = 160 := rfl
  have hS := hpre.rt.1.1
  have hr8 := hpre.rt.1.2.1
  have hrl := (rspOf m0).isLt
  have hFN : F.toNat = (rspOf m0).toNat - powersFrame := by
    rw [hF, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hW : (rspOf m0 - BitVec.ofNat 64 (S + powersFrame)).toNat =
      (rspOf m0).toNat - (S + powersFrame) := stackBase_toNat hpre
  have hFnw : NoWrap F 168 := by unfold NoWrap; omega
  have hgs := got_solid hpre
  have hm : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  -- The GOT slot is apart from the frame (off the stack) and from `out`.
  have hfg : Apart F 168 (gotAddr "malloc") 8 :=
    apart_of_notIn (by decide) (by decide) hFnw fun i hi hin ↦
      hpre.rt.2.2.2.2.2 "malloc" hm i hi (by
        unfold scratchRet
        rw [inRange_iff hFnw] at hin
        rw [inRange_iff (by omega), hW]
        omega)
  have hog : Apart (reg m0 .rdi) 24 (gotAddr "malloc") 8 :=
    apart_of_notIn (by decide) (by decide) hpre.out.2.1 (hpre.outGot "malloc" hm)
  have hb3 : (entryC.envAt k (g0 m0) m0).base 3 = gotAddr "malloc" := by simp [Env.base, hreg]
  have hb4 : (entryC.envAt k (g0 m0) m0).base 4 = addrOf oneLabel := by simp [Env.base, hreg]
  have hb5 : (entryC.envAt k (g0 m0) m0).base 5 = addrOf spillLabel := by simp [Env.base, hreg]
  refine At2.entry2 (Env.wf_of_ro ?_ fun r r' b b' n n' hro hne h h' ↦ ?_) (fun w hw i hi ↦ ?_)
    (base_out hpre (c := entryC.toCut) rfl hlab h17 hdi hsi) ⟨hlab, hpre.df, SameOutside.refl _ _⟩
  · show AllOf _ (entryC.envAt k (g0 m0) m0).regions
    rw [hreg]
    exact ⟨⟨by rw [hF]; exact (ProverX64V3Clmul.Runtime.StackOk.mono hpre.rt.1 (by omega)).2.2,
        hFnw⟩, ⟨hpre.out.1, hpre.out.2.1⟩, ⟨hpre.xp.1, hpre.xp.2.1⟩,
      ⟨fun i hi ↦ (hgs.2.2 i hi).1, hgs.2.1⟩, ⟨hpre.one.1, hpre.one.2.1⟩,
      ⟨hpre.spill.1, hpre.spill.2.1⟩, trivial⟩
  · -- The writable regions, the frame and `out`, are apart from every other.
    change (entryC.envAt k (g0 m0) m0).regions[r]? = some (b, n) at h
    change (entryC.envAt k (g0 m0) m0).regions[r']? = some (b', n') at h'
    rw [hreg] at h h'
    have hro' : r ∉ [2, 3, 4, 5] := hro
    have hfo := hpre.out.2.2.1
    have hfx := hpre.xp.2.2.1
    have hfn := hpre.one.2.2.1
    have hfp := hpre.spill.2.2.1
    have hox := hpre.outX
    have hon := hpre.outOne
    have hop := hpre.outSpill
    unfold Apart at hfo hfx hfn hfp hox hon hop hfg hog ⊢
    rw [hW] at hfo hfx hfn hfp
    have hr : r < 2 := by
      have : r < 6 := by
        by_contra hc
        rw [List.getElem?_eq_none (by simp; omega)] at h
        cases h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hro'
      omega
    have hr' : r' < 6 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp; omega)] at h'
      cases h'
    interval_cases r <;> interval_cases r' <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at h h' <;>
      obtain ⟨rfl, rfl⟩ := h <;> obtain ⟨rfl, rfl⟩ := h' <;>
      first | exact absurd rfl hne | omega
  · -- The label regions' words: `malloc`'s address in its slot, the constants.
    simp only [labWords, gotWords, List.mapIdx_cons, List.mapIdx_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> simp only at hi
    · show m0.dmem.get? ((entryC.envAt k (g0 m0) m0).base 3 + BitVec.ofNat 64 (0 + i)) =
        some (byteOf (Kraken.Labels.label! "malloc").toBitVec i)
      rw [hb3, Nat.zero_add, get?_of_wordAt (hpre.rt.2.2.2.2.1.1 "malloc" hm).1 hi, byteOf,
        Nat.pow_mul]
    · show m0.dmem.get? ((entryC.envAt k (g0 m0) m0).base 4 + BitVec.ofNat 64 (0 + i)) =
        some (byteOf (BitVec.ofNat 64 1) i)
      rw [hb4, hpre.oneBytes (0 + i) (by simp; omega)]
      interval_cases i <;> rfl
    · show m0.dmem.get? ((entryC.envAt k (g0 m0) m0).base 5 + BitVec.ofNat 64 (0 + i)) =
        some (byteOf (BitVec.ofNat 64 gSpillLo) i)
      rw [hb5, hpre.spillBytes (0 + i) (by simp [spillBytes]; omega)]
      interval_cases i <;> rfl
    · show m0.dmem.get? ((entryC.envAt k (g0 m0) m0).base 5 + BitVec.ofNat 64 (8 + i)) =
        some (byteOf (BitVec.ofNat 64 gSpillHi) i)
      rw [hb5, hpre.spillBytes (8 + i) (by simp [spillBytes]; omega)]
      interval_cases i <;> rfl

/-! ## The contract -/

/-- **`field::powers` meets its contract** or stops on an allocation failure, `malloc` meeting
the runtime's. -/
theorem powers_spec (hp : Placed code k) (hmal : MallocSpec rt S) (σ : RtState) (x : F192) :
    Shim.SpecOrAlloc (Kraken.Labels.label! FieldPowers.entryLabel) (PowersPre rt S σ x)
      (PowersPost rt S σ x) := by
  intro m0 hpre
  rw [hp.label FieldPowers.entry_at, show FieldPowers.entryOffset = 0 from rfl, Nat.add_zero]
  refine Eventually.bind (edgeE hpre hp (at_entry hpre)) fun _ ⟨_, h⟩ ↦ ?_
  refine Eventually.bind (edgeP hpre hp hmal h) fun _ h ↦
    h.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, h⟩ ↦ ?_
  refine Eventually.bind (edgeM hpre hp h) fun _ h ↦
    h.elim (fun h ↦ .done _ (.inr h)) fun ⟨_, h⟩ ↦ ?_
  exact Eventually.bind (edgeX hpre hp h) fun _ ⟨_, h⟩ ↦ (loop_spec hpre hp h).mono fun _ h ↦ .inl h

end

#guard_axioms powers_spec

end ProverX64V3Clmul.Field.Powers
