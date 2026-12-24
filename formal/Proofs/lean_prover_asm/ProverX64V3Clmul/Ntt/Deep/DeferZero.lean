module

public import ProverX64V3Clmul.Ntt.Deep.DeferSink
public meta import ProverX64V3Clmul.Ntt.Deep.Walks

/-!
# `DeepPass::in_place`'s closure: a deferred task's new lines

With the lines short of the task's words but enough capacity (or after `do_reserve_and_handle`, `c240_c122`), the
closure zeroes the new lines: all but the last by `memset` (`c122_next`'s call, to `c139`), or with one line to
add straight to the last (`c122_next`'s edge, to `c146`). The zeroes' values matter to no later step (`run_layers`
overwrites the line from the task's words), so the claim only states that the writes stay inside worker `0`'s line
(`Ok.runF_line`). `Ok.fresh_line`: the last new line as a cut's new region `17`.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.DeepDeepPassClosure0
open ProverX64V3Clmul.Ntt (ScratchF)
open ProverX64V3Clmul.Ntt.HandOver (Acc inRange_add' inRange_one live_not_rtMem ofNat_toNat')
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)

set_option Elab.async false

@[expose] public section

namespace DCtx

variable (x : DCtx)

/-- **After `do_reserve_and_handle`** (`c240`): the lines needed within the capacity now. -/
def P240 [Kraken.Labels] (t : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  x.PB t fun l len g ↦ len < x.need ∧ x.need ≤ l.2 ∧ g 48 = BitVec.ofNat 64 len ∧ g 53 = BitVec.ofNat 64 x.need

/-- **After `memset`** (`c139`): and the old length (ghost `58`), the lines' buffer (ghost `52`). -/
def P139 [Kraken.Labels] (t : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  x.PB t fun l len g ↦ len < x.need ∧ x.need ≤ l.2 ∧ g 48 = BitVec.ofNat 64 len ∧
    g 53 = BitVec.ofNat 64 x.need ∧ g 58 = BitVec.ofNat 64 len ∧ g 52 = l.1

/-- **The last new line** (`c146`): its index `need - 1` (ghost `55`), its address (ghost `57`). -/
def P146 [Kraken.Labels] (t : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  x.PB t fun l len g ↦ len < x.need ∧ x.need ≤ l.2 ∧ g 55 = BitVec.ofNat 64 (x.need - 1) ∧
    g 57 = l.1 + BitVec.ofNat 64 (64 * (x.need - 1))

/-- **The lines' length** (`c152`): the lines needed (ghost `53`) within the capacity. -/
def P152 [Kraken.Labels] (t : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  x.PB t fun l _ g ↦ x.need ≤ l.2 ∧ g 53 = BitVec.ofNat 64 x.need

end DCtx

end

public section

section
variable [Kraken.Labels]

/-- `v << 6`, `v` a line's index. -/
theorem shl6_eval {env : Env} {v : Sym} {i : Nat} (hv : v.eval env = BitVec.ofNat 64 i) :
    (Sym.bin .shl .W64 v (.lit 6)).eval env = BitVec.ofNat 64 (64 * i) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hv]
  rw [show shiftCount .W64 (BitVec.ofNat 64 6) = 6 by decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod,
    Nat.mul_comm]

/-- `v << 3`. -/
theorem shl3_eval {env : Env} {v : Sym} {i : Nat} (hv : v.eval env = BitVec.ofNat 64 i) :
    (Sym.bin .shl .W64 v (.lit 3)).eval env = BitVec.ofNat 64 (8 * i) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hv]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 by decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod,
    Nat.mul_comm]

end

/-- A 32-aligned address's low five bits. -/
theorem and31 {a : BitVec 64} (h : a.toNat % 32 = 0) : (a &&& BitVec.ofNat 64 31).toNat = 0 := by
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 31).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact h

/-- `~a + b`, `a < b`: `b - a - 1`. -/
theorem not_add_ofNat {a b : Nat} (hab : a < b) (hb : b < 2 ^ 64) :
    ~~~(BitVec.ofNat 64 a) + BitVec.ofNat 64 b = BitVec.ofNat 64 (b - a - 1) := by
  apply BitVec.eq_of_toNat_eq
  have ha : a < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (show b - a - 1 < 2 ^ 64 by omega)]
  omega

/-- `-64 + (a + (b + 64))` is `a + b`. -/
theorem m64_add (a b : BitVec 64) :
    BitVec.ofNat 64 18446744073709551552 + (a + (b + BitVec.ofNat 64 64)) = a + b := by
  rw [BitVec.add_comm b, ← BitVec.add_assoc a, BitVec.add_comm a, BitVec.add_assoc, ← BitVec.add_assoc,
    show BitVec.ofNat 64 18446744073709551552 + BitVec.ofNat 64 64 = 0#64 from rfl, BitVec.zero_add,
    BitVec.add_comm]

/-- `b - a` of two numbers, `a ≤ b`. -/
theorem ofNat_sub_ofNat' {a b : Nat} (hab : a ≤ b) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 b - BitVec.ofNat 64 a = BitVec.ofNat 64 (b - a) := by
  apply BitVec.eq_of_toNat_eq
  have ha : a < 2 ^ 64 := by omega
  have hle : BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    exact hab
  rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (show b - a < 2 ^ 64 by omega)]

/-- `a - 208 + 56 = a - 152`. -/
theorem fb56 (a : BitVec 64) : a - 208#64 + BitVec.ofInt 64 56 = a - BitVec.ofNat 64 152 := by
  rw [eq_sub_iff_add_eq, add_assoc, show BitVec.ofInt 64 56 + BitVec.ofNat 64 152 = 208#64 from rfl,
    sub_add_cancel]

/-- A byte of a range inside a longer one from `a`. -/
theorem inRange_sub {a p : BitVec 64} {o n N : Nat} (h : InRange (a + BitVec.ofNat 64 o) n p) (hN : o + n ≤ N) :
    InRange a N p := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange h
  rw [add_ofNat_add]
  exact inRange_add' (by omega)

namespace DCtx

variable {x : DCtx} [Host] {k : Nat}

/-- **Worker `0`'s cell's length and buffer** at a cut from the head on. -/
theorem cell_loads {c : Cut2} (hc : c.rs.take 17 = rsH) {g : Nat → BitVec 64} (hg : x.Gh g) {d : MachineData}
    {l : BitVec 64 × Nat} {f len : Nat} (hF : ScratchF d.dmem x.cell0 l f len) :
    (Sym.load 7 24 8).eval (c.envAt k g d) = BitVec.ofNat 64 len ∧ (Sym.load 7 16 8).eval (c.envAt k g d) = l.1 := by
  have hb7 : (c.envAt k g d).regions[7]? = some (x.cell0, 40) := by
    rw [show (c.envAt k g d).regions[7]? = _ from regions_rsH (c := c) hc hg (r := 7) (by decide)]; rfl
  refine ⟨?_, ?_⟩
  · show (c.envAt k g d).load 7 24 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq hb7]
    show BitVec.ofNat 64 (wordOf d.dmem (x.cell0 + 24#64) 8) = _
    rw [show wordOf d.dmem (x.cell0 + 24#64) 8 = len from hF.2.2.2.1.1.2]
  · show (c.envAt k g d).load 7 16 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq hb7]
    show BitVec.ofNat 64 (wordOf d.dmem (x.cell0 + 16#64) 8) = _
    rw [show wordOf d.dmem (x.cell0 + 16#64) 8 = l.1.toNat from hF.2.2.1.2, ofNat_toNat']

/-- **The runtime's precondition at a call from the borrowed claim**, RSP `n` bytes below the entry's, with `S'`
bytes of stack inside the claim's; the call's stack and return address the claim's. -/
theorem Ok.rtPre_callF (hx : x.Ok) {Em : DataMem} {G : BitVec 64 → Prop} {σ : RtState} {l : BitVec 64 × Nat}
    {f len : Nat} {d : MachineData} (h : x.RunF Em G σ l f len d) {n S' : Nat}
    (hrsp : rspOf d = rspOf x.m0 - BitVec.ofNat 64 n) (hn : S' + n ≤ x.S) :
    RtPre x.rt S' σ d ∧ ∀ p, scratchRet d S' p → scratchRet x.m0 x.S p := by
  have hS := hx.S_le; have hrl := hx.rsp_lt
  have hA : (rspOf d).toNat = (rspOf x.m0).toNat - n := by
    rw [hrsp, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hb0 : (rspOf d - BitVec.ofNat 64 S').toNat = (rspOf x.m0).toNat - n - S' := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hA]
  have hstkR : ∀ p, scratchRet d S' p → scratchRet x.m0 x.S p := fun p hp ↦ by
    unfold scratchRet at hp
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hb0]; omega), hb0] at hp
    rw [hx.scratchRet_iff]
    omega
  have acc := h.acc
  exact ⟨⟨⟨by rw [hA]; omega, by rw [hA]; omega, fun j hj ↦ acc.kept _ (hx.stack_safe (hstkR _ (inRange_add' hj))).2.2.1⟩,
    acc.rtAt.1, acc.rtAt.2.1, fun p hp ↦ acc.safe_not_own (hx.stack_safe (hstkR p hp)), acc.rtAt.2.2,
    fun l hl i hi hp ↦ (hx.offRt _ (.inr (hstkR _ hp))).2.1 l hl i hi (inRange_one.mpr rfl)⟩, hstkR⟩

omit [Host] in
/-- **The return address's bytes of a call** are its stack's. -/
theorem scratchRet_ret {d : MachineData} {S' j : Nat} (hj : j < 8) :
    scratchRet d S' (rspOf d + BitVec.ofNat 64 j) := by
  unfold scratchRet InRange
  have e : rspOf d + BitVec.ofNat 64 j - (rspOf d - BitVec.ofNat 64 S') = BitVec.ofNat 64 (S' + j) := by
    rw [BitVec.ofNat_add]; bv_omega
  rw [e, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

/-- **The last new line as a cut's new region `17`**, born: data memory, not wrapping, apart from the head's
regions, outer memory. -/
theorem Ok.fresh_line (hx : x.Ok) {B : Cut2} (hc : B.rs.take 17 = rsH) (hlen : B.rs.length = 18)
    (hborn : 17 ∈ B.born) {g : Nat → BitVec 64} (hg : x.Gh g) {Em : DataMem} {G : BitVec 64 → Prop}
    {σ : RtState} {l : BitVec 64 × Nat} {f len : Nat} {d : MachineData} (hF : x.RunF Em G σ l f len d)
    {a : BitVec 64} (hb : (B.regions g)[17]? = some (a, 64))
    (hin : ∀ j < 64, InRange (lineBlock l).1 (lineBlock l).2 (a + BitVec.ofNat 64 j)) (hnw : NoWrap a 64) :
    Fresh2 x.m0 d x.Out B g 17 := by
  refine fresh2_new hlen hborn hb
    (fun j hj ↦ (live_not_rtMem hF.acc.rtAt (hx.line_rtMem hF (hin j hj)).2.2 (hin j hj)).2) hnw
    (fun r2 b2 n2 hne hb2 _ ↦ ?_) fun j hj ↦ .inl fun ho ↦ (hx.own_safe ho).not_rtMem (hx.line_rtMem hF (hin j hj)).1
  have hr2 : r2 < 17 := by have := lt_of_regions hb2; omega
  have hr' : x.rsJ[r2]? = some (b2, n2) := (regions_rsH hc hg hr2).symm.trans hb2
  exact apart_of_ne (by decide) (hx.rsJ_cls hr').1 fun i hi j hj e ↦
    (hx.own_safe (cls_own ((hx.rsJ_cls hr').2.2 j hj))).not_rtMem (e ▸ (hx.line_rtMem hF (hin i hi)).1)

/-- **The last new line at `c146`**: region `17` new (`fresh_line`) and 32-aligned (the cut's bound). -/
theorem Ok.c146_new (hx : x.Ok) {g' : Nat → BitVec 64} (hg : x.Gh g') {Em : DataMem} {G : BitVec 64 → Prop}
    {σ : RtState} {l : BitVec 64 × Nat} {f len : Nat} {d : MachineData} (hF : x.RunF Em G σ l f len d)
    (hnl : x.need ≤ l.2) (hn1 : 1 ≤ x.need) (e57 : g' 57 = l.1 + BitVec.ofNat 64 (64 * (x.need - 1))) :
    Fresh2 x.m0 d x.Out c146 g' 17 ∧
      ∀ q ∈ c146.bounds, (q.1.eval (c146.envAt k g' d)).toNat < q.2 := by
  have hnw : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.scr.2.2.2.2.2.2.1
  have hal : l.1.toNat % 64 = 0 := hF.scr.2.2.2.2.2.1
  have hb17 : (c146.regions g')[17]? = some (l.1 + BitVec.ofNat 64 (64 * (x.need - 1)), 64) := by
    rw [Cut.regions_get, show c146.rs[17]? = some (57, 64) from rfl, Option.map_some, e57]
  have hlb : (l.1 + BitVec.ofNat 64 (64 * (x.need - 1))).toNat = l.1.toNat + 64 * (x.need - 1) :=
    NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  refine ⟨hx.fresh_line (B := c146) (by decide) rfl (by decide) hg hF hb17 (fun j hj ↦ ?_)
    (by unfold NoWrap; rw [hlb]; omega), fun q hq ↦ ?_⟩
  · rw [add_ofNat_add]
    exact inRange_add' (by unfold lineBlock lineBytes; dsimp only; omega)
  · rw [show c146.bounds = [alignFactAt 17 0 32] from rfl, List.mem_singleton] at hq
    subst hq
    simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [Env.base_eq (show (c146.envAt k g' d).regions[17]? = _ from hb17)]
    show ((l.1 + BitVec.ofNat 64 (64 * (x.need - 1)) + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 31).toNat < 1
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, and31 (by rw [hlb]; omega)]
    decide

/-- **After `do_reserve_and_handle`** (`c240` to `c122`): the old length as ghost `58`. -/
theorem c240_c122 (hp : Placed code k) (hx : x.Ok) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 208 x.Out NoH c240 (x.P240 t) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 208 x.Out NoH c122 (x.P122 t) g' st') st := by
  obtain ⟨hpd, G, σ, l, len, hF, hln, hnl, g48, g53⟩ := hA.p
  have hgh := hpd.1
  let env := c240.envAt k g st.data
  obtain ⟨hl, -⟩ := cell_loads (k := k) (c := c240) (by decide) hgh hF.scr
  refine At2.walk hp hA w240 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hk := hm.kept_ro hA.wf
  have hF' := hx.runF_edge hF (hm.sameOutside_within hA.wf (wi_edge w240_0)) hk (hm.df.trans hF.df)
  have hpd' : x.PD t (gOf [(58, .load 7 24 8)] env) :=
    hpd.congrσ (σ' := [(58, .load 7 24 8)]) (by decide) fun i hi ↦ gOf_none (lookup_none' hi)
  exact .done _ ⟨gOf [(58, .load 7 24 8)] env, hA.next (S := w240.S0) (B := c122) (σ := [(58, .load 7 24 8)])
    (p := 17) (lim := []) hm hpc w240_0 (fresh2_none (by decide))
    (aliasesD_ok (c := c122) (by decide) rfl hpd' (hx.runF_E hF')) (fun q hq ↦ by simp [c122, base] at hq)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) w240_0_cov (fun _ h ↦ h))
    ⟨hpd', _, σ, l, len, hF', hln, hnl, (gOf_none (σ := [(58, .load 7 24 8)]) (j := 48) rfl).trans g48,
      (gOf_none (σ := [(58, .load 7 24 8)]) (j := 53) rfl).trans g53, hl⟩⟩

/-- **The new lines** (`c122`): with one line to add, to the last line's zeroing (`c146`); else `memset` on the
others (`c139`). -/
theorem c122_next (hp : Placed code k) (hx : x.Ok) (hset : MemsetSpec x.Sc) {t : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 208 x.Out NoH c122 (x.P122 t) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 208 x.Out NoH c146 (x.P146 t) g' st') ∨
      ∃ g', At2 k x.m0 208 x.Out NoH c139 (x.P139 t) g' st') st := by
  obtain ⟨hpd, G, σ, l, len, hF, hln, hnl, g48, g53, g58⟩ := hA.p
  have hgh := hpd.1
  let env := c122.envAt k g st.data
  obtain ⟨-, hl16⟩ := cell_loads (k := k) (c := c122) (by decide) hgh hF.scr
  have hnw : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.scr.2.2.2.2.2.2.1
  have hnl64 : x.need < 2 ^ 64 := by omega
  have hadd : (Sym.bin .sub .W64 (.var 53) (.var 48)).eval env = BitVec.ofNat 64 (x.need - len) := by
    show g 53 - g 48 = _
    rw [g53, g48, ofNat_sub_ofNat' (by omega) hnl64]
  have hsubN : (BitVec.ofNat 64 (x.need - len)).toNat = x.need - len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h58 : (Sym.var 58).eval env = BitVec.ofNat 64 len := g58
  have hline : ∀ p, InRange l.1 (64 * x.need) p → InRange (lineBlock l).1 (lineBlock l).2 p := fun p hp ↦
    lt_of_lt_of_le hp (by unfold lineBlock lineBytes; dsimp only; omega)
  have hfb := hx.fb_toNat; have := hx.rsp_lt; have := hx.S_le; have := hx.sr; have hsc := hx.sc
  refine At2.walk hp hA w122 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inl ?_), fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- one line to add: the last line's zeroing
    have hc1 : x.need - len < 2 := by
      have h := hc.1
      simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq] at h
      change ((Sym.bin .sub .W64 (.var 53) (.var 48)).eval env).toNat < (BitVec.ofNat 64 2).toNat at h
      rw [hadd, hsubN, show (BitVec.ofNat 64 2).toNat = 2 from rfl] at h
      exact h
    have hlast : len = x.need - 1 := by omega
    have hk := hm.kept_ro hA.wf
    have hF' := hx.runF_edge hF (hm.sameOutside_within hA.wf (wi_edge w122_0)) hk (hm.df.trans hF.df)
    have hpd' : x.PD t (gOf σ146' env) := hpd.congrσ (σ' := σ146') (by decide) fun i hi ↦ gOf_none (lookup_none' hi)
    have e57 : gOf σ146' env 57 = l.1 + BitVec.ofNat 64 (64 * (x.need - 1)) := by
      show (Sym.load 7 16 8).eval env + (Sym.bin .shl .W64 (.var 58) (.lit 6)).eval env = _
      rw [hl16, shl6_eval h58, hlast]
    have e55 : gOf σ146' env 55 = BitVec.ofNat 64 (x.need - 1) := by
      show g 58 = _; rw [g58, hlast]
    have hnew := hx.c146_new (k := k) (d := st'.data) hpd'.1 hF' hnl (by omega) e57
    exact ⟨gOf σ146' env, hA.next (S := w122.S0) (B := c146) (σ := σ146') (p := 17) (lim := []) hm hpc w122_0
      hnew.1 (aliasesD_ok (c := c146) (by decide) rfl hpd' (hx.runF_E hF'))
      hnew.2 (covered_cov (ex := []) (fun _ _ ↦ rfl) w122_0_cov (fun _ h ↦ h))
      ⟨hpd', _, σ, l, len, hF', hln, hnl, e55, e57⟩⟩
  -- two lines or more: `memset` on all but the last
  have hc2 : 2 ≤ x.need - len := by
    have h := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
    change (BitVec.ofNat 64 2).toNat ≤ ((Sym.bin .sub .W64 (.var 53) (.var 48)).eval env).toNat at h
    rw [hadd, hsubN, show (BitVec.ofNat 64 2).toNat = 2 from rfl] at h
    exact h
  obtain ⟨rsp0, rdi0, rsi0, rdx0⟩ := w122_1_regs
  have hk := hm.kept_ro hA.wf
  have hwi : writesWithin w122.S1 [(0, 48, 72)] = true := by
    have := w122_1
    simp only [callOk2, Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  have hW := hm.sameOutside_within hA.wf hwi
  have hF1 := hx.runF_own hF (fun a h ↦ .inl (hx.lim_scratch (c := c122) rfl hgh.1 (by decide) h)) hW hk
    (hm.df.trans hF.df) (hF.scr.of_sameOutside hk hW fun i hi hw ↦
      (hx.offRt _ (.inr (hx.scratch_ret (hx.lim_scratch (c := c122) rfl hgh.1 (by decide) hw)))).2.2 0 hx.T_pos
        (.inl (inRange_add' hi)))
  have hreg0 : env.regions[0]? = some (x.fb, 216) := by
    rw [show env.regions[0]? = _ from regions_rsH (c := c122) (by decide) hgh (r := 0) (by decide)]; rfl
  have hrsp : rspOf st1.data = rspOf x.m0 - BitVec.ofNat 64 160 := (hm.regs .rsp _ rsp0).trans (by
    show env.base 0 + BitVec.ofInt 64 48 = _
    rw [Env.base_eq hreg0]
    exact fb48 _)
  have hrdi : reg st1.data .rdi = l.1 + BitVec.ofNat 64 (64 * len) := (hm.regs .rdi _ rdi0).trans (by
    show (Sym.load 7 16 8).eval env + (Sym.bin .shl .W64 (.var 58) (.lit 6)).eval env = _
    rw [hl16, shl6_eval h58])
  have hrdx : (reg st1.data .rdx).toNat = 64 * (x.need - len - 1) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rdx0]
    have hv : (Sym.bin .add .W64 (.un .not .W64 (.var 48)) (.var 53)).eval env =
        BitVec.ofNat 64 (x.need - len - 1) := by
      show ~~~(g 48) + g 53 = _
      rw [g48, g53]
      exact not_add_ofNat hln hnl64
    rw [shl6_eval hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hpre, hstkR⟩ := hx.rtPre_callF hF1 hrsp (n := 160) (S' := x.Sc) (by omega)
  have hd : ∀ i < 64 * (x.need - len - 1), InRange (lineBlock l).1 (lineBlock l).2
      (l.1 + BitVec.ofNat 64 (64 * len) + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [add_ofNat_add]
    exact inRange_add' (by unfold lineBlock lineBytes; dsimp only; omega)
  have hsub : ∀ a, InRange (l.1 + BitVec.ofNat 64 (64 * len)) (64 * (x.need - len - 1)) a →
      InRange l.1 (64 * x.need) a := fun a h ↦ inRange_sub h (by omega)
  have hPc : MemsetPre st1.data ∧ StackOk st1.data x.Sc ∧ st1.data.df = false := by
    refine ⟨⟨ProverX64V3Clmul.Runtime.StackOk.mono hpre.1 (Nat.zero_le _), ?_, ?_, ?_⟩, hpre.1, hF1.df⟩
    · show Mapped st1.data.dmem (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hrdi, hrdx]
      exact fun i hi ↦ (live_not_rtMem hF1.acc.rtAt (hx.line_rtMem hF1 (hd i hi)).2.2 (hd i hi)).2
    · show NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hrdi, hrdx]
      unfold NoWrap
      rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
      rw [hrdi, hrdx]
      refine apart_of_ne (by omega) (by decide) fun i hi j hj he ↦ ?_
      have hs := hstkR _ (scratchRet_ret (S' := x.Sc) hj)
      exact (hx.stack_safe hs).not_rtMem (he ▸ (hx.line_rtMem hF1 (hd i hi)).1)
  have hstk : ∀ p, scratch st1.data x.Sc p → scratch x.m0 x.S p ∧
      (rspOf x.m0).toNat - 160 - x.Sc ≤ p.toNat ∧ p.toNat < (rspOf x.m0).toNat - 160 :=
    fun p hp ↦ hx.callee_stk hrsp (by omega) hp
  have hlim : ∀ a, x.fb.toNat ≤ a.toNat → a.toNat < x.fb.toNat + 48 → InLim env [(0, 0, 48)] a :=
    fun a h1 h2 ↦ ⟨(0, 0, 48), List.mem_singleton_self _, x.fb, 216, hreg0, by simpa using h1, h2⟩
  have rcOut : ∀ a, (InRange l.1 (64 * x.need) a ∨ (scratch st1.data x.Sc a ∧ ¬ InLim env [(0, 0, 48)] a)) →
      x.Out a := fun a h ↦ by
    rcases h with h | ⟨h, hl⟩
    · exact fun ho ↦ (hx.own_safe ho).not_rtMem (hx.line_rtMem hF1 (hline a h)).1
    · obtain ⟨hs, h1, h2⟩ := hstk a h
      refine hx.stack_out (hx.scratch_ret hs) fun hf ↦ hl (hlim a ?_ (by omega))
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hf
      exact hf.1
  refine (At2.call (H' := NoH) (P' := x.P139 t) hA hm hpc hset hPc rfl (σ := [(52, .load 7 16 8)])
    (res := []) (resM := []) (p := 17) (lim := [(0, 48, 72)]) (clim := [(0, 0, 48)]) (cp := [])
    (Rc := fun a ↦ InRange l.1 (64 * x.need) a ∨ (scratch st1.data x.Sc a ∧ ¬ InLim env [(0, 0, 48)] a)) w122_1
    fun st2 ⟨⟨⟨dm, ⟨_, _, hso, hsaved⟩, hsc⟩, hkept⟩, hdf2⟩ ↦ ?_).mono fun st2 h ↦ .inr ⟨_, h⟩
  rw [hrdi, hrdx] at hso
  have hsame : SameOutside st1.data.dmem st2.data.dmem (fun a ↦ InRange l.1 (64 * x.need) a ∨ scratch st1.data x.Sc a) :=
    fun a ha ↦ (hsc a fun h ↦ ha (.inr h)).trans (hso a fun h ↦ ha (.inl (hsub a h)))
  have hrunW := hx.runF_line hF1 hrsp (by omega) hline hsame hkept hdf2
  have hgC : ∀ j, j ∉ [52] → gC [(52, .load 7 16 8)] [] [] env st2.data j = g j := fun j hj ↦
    gOf_none (lookup_none' (by simpa using hj))
  have hpd2 : x.PD t (gC [(52, .load 7 16 8)] [] [] env st2.data) :=
    hpd.congrσ (σ' := [(52, .load 7 16 8)]) (by decide) fun i hi ↦ hgC i (by simpa using hi)
  refine ⟨⟨hsame.mono fun a h ↦ ?_, fun a h ↦ .inl (rcOut a h), fun r b n hr i hi hrc ↦ ?_, hkept,
      fun r hr ↦ hsaved.1 r hr⟩,
    fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (by decide),
    aliasesD_ok (c := c139) (by decide) rfl hpd2 (hx.runF_E hrunW),
    fun q hq ↦ by simp [c139, base] at hq, fun a h ↦ ?_,
    ⟨hpd2, _, σ, l, len, hrunW, hln, hnl, (hgC 48 (by decide)).trans g48, (hgC 53 (by decide)).trans g53,
      (hgC 58 (by decide)).trans g58, hl16⟩⟩
  · rcases h with h | h
    · exact .inr (.inl (.inl h))
    · by_cases hl : InLim env [(0, 0, 48)] a
      · exact .inl hl
      · exact .inr (.inl (.inr ⟨h, hl⟩))
  · have hlt : r < 17 := lt_of_regions (c := c122) hr
    have hr' : x.rsJ[r]? = some (b, n) := (regions_rsH (c := c122) (by decide) hgh hlt).symm.trans hr
    exact rcOut _ hrc (cls_own ((hx.rsJ_cls hr').2.2 i hi))
  · rcases covered_cov (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) w122_1_cov (fun _ h ↦ h) a h with h | h
    · exact .inl h
    · exact h.elim

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
