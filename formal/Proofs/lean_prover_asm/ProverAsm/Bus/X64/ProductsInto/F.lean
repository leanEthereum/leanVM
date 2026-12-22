module

public import ProverAsm.Bus.X64.ProductsInto.Facts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.ProductsInto.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProductsInto

/-!
# `gkr::products_into`: after the realignment

`f_step`: the assertion `out.len() == current.len() / 4` (else `assert_failed`, `p17`); then the
vertical loop's head (`o`) when there are blocks, else the tail's head (`t`).
-/

namespace ProverAsm.Bus.X64.ProductsInto

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Coarsen
open ProverX64V3Clmul.Bus.GkrProductsInto

set_option Elab.async false

@[expose] public section

sym_walk wF := run code (jumpTable code) cuts f.i f.S

/-- The blocks: `min(len / 64, (len / 4) / 16)`. -/
def blocksS : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .shr .W64 (.var 4) (.lit 6)) (.bin .shr .W64 (.var 2) (.lit 4))))
    (.bin .shr .W64 (.var 2) (.lit 4)) (.bin .shr .W64 (.var 4) (.lit 6))

/-- The rows the vertical part writes, as the tail computes them. -/
def doneS : Sym := .bin .and .W64 (.lit 144115188075855856) (.var 2)

/-- The outputs' end. -/
def endS : Sym :=
  .bin .add .W64 (.var 3) (.bin .mul .W64 (.bin .add .W64 (.var 2) (.bin .mul .W64 (.var 2) (.lit 2))) (.lit 8))

/-- The test of no blocks. -/
def noBlk : SBool := .cmp .eq .W64 (.bin .and .W64 blocksS blocksS) (.lit 0)

/-- The test of rows written by the vertical part. -/
def someDone : SBool := .not (.cmp .eq .W64 (.bin .and .W64 doneS doneS) (.lit 0))

section
variable [Host] {k S : Nat} {cur : List E} {m0 : MachineData}

omit [Host] in
theorem ofNat_shr (n j : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> j = BitVec.ofNat 64 (n / 2 ^ j) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

/-- The entry's lengths as the cuts' ghosts. -/
theorem lens_of (hpre : PIPre S cur m0) {g : Nat → BitVec 64} (hf : Fixed m0 48 g) :
    g 4 = BitVec.ofNat 64 cur.length ∧ g 2 = BitVec.ofNat 64 (cur.length / 4) ∧
      g 3 = reg m0 .rdx ∧ g 5 = reg m0 .rdi ∧ 24 * cur.length ≤ 2 ^ 64 := by
  obtain ⟨-, -, -, hl, ⟨hnw, -⟩, hc, -⟩ := pre_parts hpre
  unfold NoWrap at hnw
  have hlen : cur.length < 2 ^ 64 := by omega
  refine ⟨?_, ?_, hf.regs .rdx, hf.regs .rdi, by omega⟩
  · rw [show (4 : Nat) = Reg64.rsi.idx from rfl, hf.regs .rsi]
    apply BitVec.eq_of_toNat_eq
    rw [show m0.regs.get64 .rsi = reg m0 .rsi from rfl, hl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show cur.length < 2 ^ Width.W64.bits from hlen)]
  · rw [show (2 : Nat) = Reg64.rcx.idx from rfl, hf.regs .rcx]
    apply BitVec.eq_of_toNat_eq
    rw [show m0.regs.get64 .rcx = reg m0 .rcx from rfl, hc, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show cur.length / 4 < 2 ^ Width.W64.bits from by
        show cur.length / 4 < 2 ^ 64; omega)]

theorem blocks_eval {env : Env} {len : Nat} (hl : len < 2 ^ 64)
    (h2 : env.vars 2 = BitVec.ofNat 64 (len / 4)) (h4 : env.vars 4 = BitVec.ofNat 64 len) :
    blocksS.eval env = BitVec.ofNat 64 (len / 64) := by
  have a : BinOp.apply .shr .W64 (env.vars 4) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (len / 64) := by
    rw [bshr _ (by decide), h4, ofNat_shr _ _ hl]; rfl
  have b : BinOp.apply .shr .W64 (env.vars 2) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (len / 64) := by
    rw [bshr _ (by decide), h2, ofNat_shr _ _ (by omega), Nat.div_div_eq_div_mul]
    rfl
  show (if _ then BinOp.apply .shr .W64 (env.vars 2) (BitVec.ofNat 64 4)
    else BinOp.apply .shr .W64 (env.vars 4) (BitVec.ofNat 64 6)) = _
  rw [a, b, ite_self]

theorem noBlk_eval {env : Env} {len : Nat} (hl : len < 2 ^ 64)
    (h2 : env.vars 2 = BitVec.ofNat 64 (len / 4)) (h4 : env.vars 4 = BitVec.ofNat 64 len) :
    noBlk.eval env = decide (len / 64 = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (blocksS.eval env) (blocksS.eval env))
    (BitVec.ofNat 64 0) = _
  rw [beq64, band, BitVec.and_self, blocks_eval hl h2 h4]
  by_cases h : len / 64 = 0
  · simp [h]
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact h (by simpa using this)

theorem done_eval {env : Env} {len : Nat} (h2 : env.vars 2 = BitVec.ofNat 64 (len / 4))
    (hl : len < 2 ^ 64) :
    (doneS.eval env).toNat = len / 4 % 2 ^ 57 - len / 4 % 16 := by
  show (BinOp.apply .and .W64 (BitVec.ofNat 64 144115188075855856) (env.vars 2)).toNat = _
  rw [band, mask_and, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show len / 4 < 2 ^ 64 by omega)]

theorem someDone_eval {env : Env} {len : Nat} (h2 : env.vars 2 = BitVec.ofNat 64 (len / 4))
    (hl : len < 2 ^ 64) :
    someDone.eval env = !decide (len / 4 % 2 ^ 57 - len / 4 % 16 = 0) := by
  show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (doneS.eval env) (doneS.eval env))
    (BitVec.ofNat 64 0)) = _
  rw [beq64, band, BitVec.and_self]
  have hd := done_eval h2 hl
  congr 1
  by_cases h : len / 4 % 2 ^ 57 - len / 4 % 16 = 0
  · simp only [h, decide_true, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq; rw [hd, h]; rfl
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he; rw [he] at hd; exact h hd.symm

theorem endS_eval {env : Env} {len : Nat} (h2 : env.vars 2 = BitVec.ofNat 64 (len / 4))
    (hl : 24 * len ≤ 2 ^ 64) :
    endS.eval env = env.vars 3 + BitVec.ofNat 64 (24 * (len / 4)) := by
  show BinOp.apply .add .W64 (env.vars 3) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (env.vars 2)
    (BinOp.apply .mul .W64 (env.vars 2) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
  rw [badd, bmul, badd, bmul, h2]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := len / 4) (by omega)]
  omega

/-- The edge to `o`: block 0, its inputs the input's first. -/
def σO : List (Nat × Sym) :=
  [(22, .lit 0), (23, .bin .add .W64 (.var 5) (.lit 1360)), (24, .var 5), (25, blocksS)]

/-- The table's words, loaded: ghosts 30 to 33 of a tail's head. -/
def tblLoads : List (Nat × Sym) :=
  [(30, .load 2 0 8), (31, .load 2 8 8), (32, .load 2 16 8), (33, .load 2 24 8)]

/-- The edge to `t`: row 0. -/
def σT : List (Nat × Sym) := [(25, blocksS), (27, .lit 0), (28, .var 3), (29, endS)] ++ tblLoads

/-- Where `f`'s walk goes. -/
def FOut (k S : Nat) (cur : List E) (m0 : MachineData) (st : MachineState) : Prop :=
  (∃ g, At2 k m0 48 (Out S m0) (Hout cur m0) o (Po S cur m0) g st) ∨
    (∃ g, At2 k m0 48 (Out S m0) (Hout cur m0) t (Pt S cur m0) g st) ∨
    (∃ g, At2 k m0 48 (Out S m0) (Hout cur m0) p17 (fun _ _ => True) g st) ∨
    (∃ g, At2 k m0 48 (Out S m0) (Hout cur m0) p18 (fun _ _ => True) g st)

/-- A leaf of a walk from a cut from `f` on keeps `Base`'s memory. -/
theorem mem_dirty (hpre : PIPre S cur m0) (hS : 3704 ≤ S) {c : Cut2} (hc : c.rs.take 5 = baseRs)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 48 (Out S m0) (Hout cur m0) c P g st) (hB : Base S cur m0 g st.data)
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hlim : writesWithin Sy dirtyB = true) :
    Mem S cur m0 st'.data :=
  mem_leaf hB.mem rfl hm hA.wf hlim fun _ h => W_dirty hpre hS hc hA.fixed hB.loc hB.ret h

/-- **After the realignment.** -/
theorem f_step (hp : Placed code k) (hpre : PIPre S cur m0) (hS : 3704 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out S m0) (Hout cur m0) f (Base S cur m0) g st) :
    Eventually (step1 Host.exe) (FOut k S cur m0) st := by
  have hB := hA.p
  obtain ⟨h4, h2, h3, h5, hl24⟩ := lens_of hpre hA.fixed
  have hlen : cur.length < 2 ^ 64 := by omega
  have h19 := g19_of hA rfl rfl
  have htal := (tbl_parts hpre).2.2.2
  let env := f.envAt k g st.data
  have e2 : env.vars 2 = BitVec.ofNat 64 (cur.length / 4) := h2
  have e4 : env.vars 4 = BitVec.ofNat 64 cur.length := h4
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wF
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, _, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `assert_failed`
    exact .done _ (.inr (.inr (.inl ⟨_, hA.next (B := p17) hm hpc (σ := []) (p := 5) (lim := dirtyB)
      (by decide +kernel) (fresh2_none (by decide))
      (fun q hq => by simp only [p17, pnc, List.mem_singleton] at hq; subst hq; exact alias_ret rfl hB.ret _)
      (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      trivial⟩)))
  · -- no blocks and some rows done: impossible
    have c1 : someDone.eval env = true := hc.2.1
    have c2 : noBlk.eval env = true := hc.2.2.1
    rw [someDone_eval e2 hlen] at c1
    rw [noBlk_eval hlen e2 e4] at c2
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at c1 c2
    omega
  · have c1 : someDone.eval env = true := hc.2.2.1
    have c2 : noBlk.eval env = true := hc.2.2.2.1
    rw [someDone_eval e2 hlen] at c1
    rw [noBlk_eval hlen e2 e4] at c2
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at c1 c2
    omega
  · -- `panic_bounds_check`
    exact .done _ (.inr (.inr (.inr ⟨_, hA.next (B := p18) hm hpc (σ := []) (p := 5) (lim := dirtyB)
      (by decide +kernel) (fresh2_none (by decide))
      (fun q hq => by simp only [p18, pnc, List.mem_singleton] at hq; subst hq; exact alias_ret rfl hB.ret _)
      (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      trivial⟩)))
  · -- no blocks: the tail from row 0
    have c2 : noBlk.eval env = true := hc.2.1
    rw [noBlk_eval hlen e2 e4] at c2
    simp only [decide_eq_true_eq] at c2
    refine .done _ (.inr (.inl ⟨_, hA.next (B := t) hm hpc (σ := σT) (p := 5) (lim := dirtyB)
      (by decide +kernel) (fresh2_none (by decide))
      (fun q hq => by
        simp only [t, List.mem_singleton] at hq; subst hq
        exact alias_ret (k := k) (c := t) (g := gOf σT env) rfl hB.ret st'.data)
      (alignB_ok (c := t) (g := gOf σT env) rfl hB.loc h19 htal _)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨mem_dirty hpre hS rfl hA hB hm (by decide +kernel), (hm.df).trans hB.df, hB.loc, hB.ret⟩,
        ?_, ?_, ?_, ?_, ?_⟩⟩))
    · show ((Sym.lit 0).eval env).toNat ≤ _; exact Nat.zero_le _
    · show (Sym.var 3).eval env = _ + BitVec.ofNat 64 (24 * ((Sym.lit 0).eval env).toNat)
      show g 3 = reg m0 .rdx + BitVec.ofNat 64 (24 * 0)
      rw [h3, Nat.mul_zero]; exact (BitVec.add_zero _).symm
    · show endS.eval env = _; rw [endS_eval e2 hl24]; show g 3 + _ = _; rw [h3]
    · have hb2 : env.base 2 = tblAddr := by
        rw [Env.base_eq (regions_base (k := k) (c := f) rfl g st.data).2.2.1, h19]
      intro i hi
      interval_cases i
      · exact load_tbl hpre hB.mem (i := 0) rfl hb2 (by decide)
      · exact load_tbl hpre hB.mem (i := 1) rfl hb2 (by decide)
      · exact load_tbl hpre hB.mem (i := 2) rfl hb2 (by decide)
      · exact load_tbl hpre hB.mem (i := 3) rfl hb2 (by decide)
    · intro j hj hr
      change j < 0 ∨ j < 16 * (cur.length / 64) at hr
      omega
  · -- blocks: the vertical loop from block 0
    have c1 : noBlk.eval env = false := hc.1
    rw [noBlk_eval hlen e2 e4] at c1
    simp only [decide_eq_false_iff_not] at c1
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have g24 : gOf σO env 24 = reg m0 .rdi := h5
    obtain ⟨hmp, hnw, hap, hnot⟩ := input_part hpre (by omega) (o := 0) (n := 1536) (by decide) (by omega)
    rw [BitVec.add_zero] at hmp hnw hap
    simp only [BitVec.add_zero] at hnot
    refine .done _ (.inl ⟨_, hA.next (B := o) hm hpc (σ := σO) (p := 5) (lim := dirtyB)
      (by decide +kernel) ?_ ?_
      (alignB_ok (c := o) (g := gOf σO env) rfl hB.loc h19 htal _)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨mem_dirty hpre hS rfl hA hB hm (by decide +kernel), (hm.df).trans hB.df, hB.loc, hB.ret⟩,
        ?_, ?_, ?_, ?_, ?_⟩⟩)
    · -- the block's inputs
      intro r hr b n hb
      have hr' : (o.regions (gOf σO env))[r]? = some (b, n) := hb
      match r, hr' with
      | 5, hr' =>
        cases hr'
        rw [g24]
        refine ⟨fun i hi => hk _ (hmp i hi), hnw, fun r2 b2 n2 hne hb2 hro => ?_,
          fun _ i hi => (hnot i hi).2, fun h => absurd h (by decide)⟩
        obtain ⟨h0', h1', h2', h3', h4'⟩ := regions_base (k := k) (c := o) rfl (gOf σO env) st'.data
        have hsf := stack_facts hpre
        obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hB.loc
        have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := hA.fixed.base_eq
        have h48 := rsp_sub_toNat hpre (n := 48) (by omega)
        have l8 : (g 20 - BitVec.ofNat 64 8).toNat = (g 20).toNat - 8 := rsp_sub (by omega)
        match r2, hb2 with
        | 0, hb2 =>
          rw [show (o.envAt k (gOf σO env) st'.data).regions = o.regions (gOf σO env) from rfl] at h0'
          rw [hb2] at h0'; cases h0'
          exact apart_of_stack hpre hap (by show _ ≤ (g 17).toNat; rw [h17, h48]; omega)
            (by show (g 17).toNat + 56 ≤ _; rw [h17, h48]; omega)
        | 1, _ => exact absurd hro (by decide)
        | 2, _ => exact absurd hro (by decide)
        | 3, hb2 =>
          rw [show (o.envAt k (gOf σO env) st'.data).regions = o.regions (gOf σO env) from rfl] at h3'
          rw [hb2] at h3'; cases h3'
          exact apart_of_stack hpre hap (by show _ ≤ (g 20).toNat; omega)
            (by show (g 20).toNat + 3584 ≤ _; omega)
        | 4, hb2 =>
          rw [show (o.envAt k (gOf σO env) st'.data).regions = o.regions (gOf σO env) from rfl] at h4'
          rw [hb2] at h4'; cases h4'
          exact apart_of_stack hpre hap (by show _ ≤ (g 21).toNat; rw [hB.ret, l8]; omega)
            (by show (g 21).toNat + 8 ≤ _; rw [hB.ret, l8]; omega)
        | 5, _ => exact absurd rfl hne
    · -- the aliases
      intro q hq
      simp only [o, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact alias_ret (k := k) (c := o) (g := gOf σO env) rfl hB.ret st'.data
      · show gOf σO env 23 = gOf σO env 24 + BitVec.ofInt 64 1360
        show BinOp.apply .add .W64 (g 5) (BitVec.ofNat 64 1360) = g 5 + _
        rw [badd]; rfl
    · show ((Sym.lit 0).eval env).toNat < _
      show 0 < _; omega
    · exact blocks_eval hlen e2 e4
    · show g 5 = reg m0 .rdi + BitVec.ofNat 64 (1536 * ((Sym.lit 0).eval env).toNat)
      show g 5 = reg m0 .rdi + BitVec.ofNat 64 (1536 * 0)
      rw [h5, Nat.mul_zero]; exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (g 5) (BitVec.ofNat 64 1360) = g 5 + _
      rw [badd]
    · intro j _ hr
      change j < 16 * 0 at hr
      omega

end

end

end ProverAsm.Bus.X64.ProductsInto
