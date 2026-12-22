module

public import ProverAsm.Commit.X64.RunLayers.Driver.Entry
public import ProverAsm.Commit.X64.RunLayers.Memcpy
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RunLayers.Driver.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64RunLayers

/-!
# `run_layers`' driver: the prologue

From the entry to `c8` (`entry_step`), where the stack arguments are region `2`; from `c8` to `c27`
(`c8_step`), directly or through `memcpy`'s copy of the source when no layer runs, or to the length
check's panic. Every cut from `c8` on has the regions `R8` (the frame, `memcpy`'s slot, the stack
arguments) and the ghosts `G8`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- The words the call leaves right: the source's, else the buffer's. -/
def input (a : RunLayersArgs) : List K := a.src.elim a.buf (·.2)

/-- The ghosts from `c8` on: `memcpy`'s slot, the stack arguments. -/
def G8 [Kraken.Labels] (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 18 = gotAddr "memcpy" ∧ g 19 = (runLayersArgs m0).1

/-- The regions from `c8` on. -/
def R8 [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m0 - BitVec.ofNat 64 224, 232), (gotAddr "memcpy", 8), ((runLayersArgs m0).1, 48)]

/-- At `c8`: the buffer as at the entry. -/
def P8 [Kraken.Labels] (S : Nat) (a : RunLayersArgs) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Base S a m0 d ∧ G8 m0 g ∧ KsAt d.dmem a.bufPtr a.buf

/-- At `c27`: `first_layer` in ghost `20`, the buffer the source's copy when no layer runs. -/
def P27 [Kraken.Labels] (S : Nat) (a : RunLayersArgs) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Base S a m0 d ∧ G8 m0 g ∧ g 20 = BitVec.ofNat 64 a.first ∧
    KsAt d.dmem a.bufPtr (if a.first < a.N then a.buf else input a)

/-- A cut with `rs2`'s regions. -/
theorem R8_of [Kraken.Labels] {m0 : MachineData} {B : Cut} (hB : B.rs = rs2) {g : Nat → BitVec 64}
    (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 224) (hG : G8 m0 g) : B.regions g = R8 m0 := by
  show B.rs.map (fun p => (g p.1, p.2)) = _
  rw [hB]
  show [(g 17, 232), (g 18, 8), (g 19, 48)] = _
  rw [h17, hG.1, hG.2]
  rfl

theorem shift_eq (x : BitVec 64) {a b c : BitVec 64} (h : -a + b = c) : x - a + b = x + c := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, h]

/-- The stack arguments' aliases. -/
theorem argAl_ok [Kraken.Labels] {m0 : MachineData} {B : Cut} {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} (hR : B.regions g = R8 m0) :
    ∀ q ∈ argAl, q.1.eval (B.env g d ret) = (B.env g d ret).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have h0 : (B.env g d ret).base 0 = rspOf m0 - BitVec.ofNat 64 224 := by rw [base_of hR]; rfl
  have h2 : (B.env g d ret).base 2 = rspOf m0 + BitVec.ofNat 64 8 := by rw [base_of hR]; rfl
  intro q hq
  simp only [argAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · show (B.env g d ret).base 0 + _ = (B.env g d ret).base 2 + _
    rw [h0, h2, BitVec.add_assoc]
    exact shift_eq _ (by decide)

/-- The low byte of a byte merged in. -/
theorem setWidth_replaceLow (v : BitVec 64) (y : BitVec 8) : BitVec.setWidth 8 (v.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := v.drop 8) (y := y) (i := i)
  simp only [hi, ite_true] at h
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem (by omega)] at h
  simp [hi, show i < 64 by omega]
  exact h

/-- Two flags `setcc` set, `or`ed: zero when both are clear. -/
theorem flags_eval [Kraken.Labels] {E : Env} {x y : Sym} {c1 c2 : SBool} :
    (SBool.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 x (.ite c1 (.lit 1) (.lit 0)))
      (.bin .merge .W8 y (.ite c2 (.lit 1) (.lit 0)))) (.lit 0)).eval E = (!c1.eval E && !c2.eval E) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits, setWidth_replaceLow]
  cases c1.eval E <;> cases c2.eval E <;> decide

/-- The flag `setcc`s set and `or`ed, compared to zero. -/
abbrev flagS (x y : Sym) (c1 c2 : SBool) : SBool :=
  .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 x (.ite c1 (.lit 1) (.lit 0)))
    (.bin .merge .W8 y (.ite c2 (.lit 1) (.lit 0)))) (.lit 0)

/-- One of the flags set. -/
theorem flags_ne [Kraken.Labels] {E : Env} {x y : Sym} {c1 c2 : SBool}
    (h : (SBool.not (flagS x y c1 c2)).eval E = true) : c1.eval E = true ∨ c2.eval E = true := by
  have h' : (!(flagS x y c1 c2).eval E) = true := h
  rw [flags_eval] at h'
  revert h'
  cases c1.eval E <;> cases c2.eval E <;> decide

/-- Neither flag set. -/
theorem flags_eq [Kraken.Labels] {E : Env} {x y : Sym} {c1 c2 : SBool}
    (h : (SBool.not (flagS x y c1 c2)).eval E = false) : c1.eval E = false ∧ c2.eval E = false := by
  have h' : (!(flagS x y c1 c2).eval E) = false := h
  rw [flags_eval] at h'
  revert h'
  cases c1.eval E <;> cases c2.eval E <;> decide

/-- `bytesOf` of bytes the memory holds. -/
theorem bytesOf_of {d : DataMem} {p : BitVec 64} {bs : List UInt8} (h : BytesAt d p bs) :
    NativeRustcX64.bytesOf d p bs.length = bs := by
  apply List.ext_getElem (by simp [NativeRustcX64.bytesOf])
  intro i h1 h2
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, h i h2, Option.getD_some]

/-- A register's value as a ghost's, in numbers. -/
theorem ofNat_of_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [Host] {k S : Nat} {a : RunLayersArgs} {m0 : MachineData}

/-- `RunLayersPre`'s registers and numbers. -/
theorem pre_main (h : RunLayersPre S a m0) :
    reg m0 .rsi = a.bufPtr ∧ (reg m0 .rdx).toNat = a.buf.length ∧ KsAt m0.dmem a.bufPtr a.buf ∧
      a.buf.length = 2 ^ (a.N - a.outer) * a.numNtts ∧ 0 < a.numNtts ∧ (reg m0 .r9).toNat = a.N ∧
      stackArg m0 1 = a.numNtts ∧ stackArg m0 2 = a.first ∧ stackArg m0 3 = a.outer ∧ stackArg m0 4 = a.sub ∧
      a.outer ≤ a.first ∧ a.first ≤ a.N ∧ a.N ≤ 63 ∧ a.sub < 2 ^ a.outer := by
  obtain ⟨-, -, -, -, -, -, -, h8, h9, h10, -, h12, h13, -, h15, h16, h17, h18, h19, -, -, -, -, h24, h25,
    h26, h27⟩ := h
  exact ⟨h8, h9, h10, h12, h13, h15, h16, h17, h18, h19, h24, h25, h26, h27⟩

/-- `RunLayersPre`'s source. -/
theorem pre_src (h : RunLayersPre S a m0) :
    match a.src with
    | none => reg m0 .rcx = 0
    | some (p, xs) => reg m0 .rcx = p ∧ p ≠ 0 ∧ (reg m0 .r8).toNat = xs.length ∧ xs.length = a.buf.length ∧
        KsAt m0.dmem p xs ∧ OffStack m0 S p (8 * xs.length) ∧ Apart p (8 * xs.length) a.bufPtr (8 * a.buf.length) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h14, -⟩ := h
  exact h14

/-- A range of the frame's first `224` bytes is on the scratch stack. -/
theorem lim0_scr (h : RunLayersPre S a m0) (hS : 224 ≤ S) {env : Env}
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 224, 232)) {x : BitVec 64}
    (hx : InLim env [(0, 0, 224)] x) : scratch m0 S x := by
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨q, hq, bs, sz, hb, h1, h2⟩ := hx
  simp only [List.mem_singleton] at hq
  subst hq
  rw [h0] at hb
  cases hb
  have h224 := rsp_sub (x := rspOf m0) (n := 224) (by omega)
  rw [scratch_iff hS0]
  dsimp only at h1 h2
  rw [h224] at h1 h2
  omega

/-- The buffer is not in the frame's first `224` bytes. -/
theorem buf_not_lim0 (h : RunLayersPre S a m0) (hS : 224 ≤ S) {env : Env}
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 224, 232)) {i : Nat} (hi : i < bufLen a) :
    ¬InLim env [(0, 0, 224)] (a.bufPtr + BitVec.ofNat 64 i) := fun hx => by
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨hnw, hoff⟩ := buf_off h
  have := (scratch_iff hS0).mp (lim0_scr h hS h0 hx)
  rw [toNat_add_ofNat _ _ (by omega)] at this
  omega

/-- The buffer's words kept by a leaf that writes only the frame's first `224` bytes. -/
theorem ks_keep (h : RunLayersPre S a m0) (hS : 224 ≤ S) {env : Env}
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 224, 232)) {d d' : DataMem} {xs : List K}
    (hl : xs.length = a.buf.length) (hk : KsAt d a.bufPtr xs)
    (hs : SameOutside d d' (InLim env [(0, 0, 224)])) : KsAt d' a.bufPtr xs :=
  ⟨hk.1, hk.2.agree fun i hi => hs _ (buf_not_lim0 h hS h0 (by
    rw [length_flatMap_toBytes, hl] at hi; unfold bufLen; omega))⟩

/-- The stack arguments' word `j`, as at the entry. -/
theorem arg_word (h : RunLayersPre S a m0) {d : MachineData} (hb : Base S a m0 d) {j : Nat} (hj : j < 6) :
    wordOf d.dmem ((runLayersArgs m0).1 + BitVec.ofNat 64 (8 * j)) 8 = stackArg m0 (j + 1) := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨ha, hnw, hap⟩ := args_off h
  obtain ⟨hbnw, -⟩ := buf_off h
  unfold stackArg
  rw [show off (rspOf m0) (8 * (j + 1)) = (runLayersArgs m0).1 + BitVec.ofNat 64 (8 * j) by
    show rspOf m0 + _ = rspOf m0 + BitVec.ofNat 64 8 + _
    rw [addr_add]; congr 2; omega]
  refine wordOf_congr fun i hi => hb.2 _ fun hx => hx.elim (fun hx => ?_) fun hx => ?_
  · rw [inRange_iff hbnw, addr_add, toNat_add_ofNat _ _ (by omega)] at hx
    unfold Apart at hap
    omega
  · rw [scratch_iff hS0, addr_add, toNat_add_ofNat _ _ (by omega)] at hx
    omega

/-- A load of the stack arguments' word `j`. -/
theorem load2 (h : RunLayersPre S a m0) {B : Cut} {g : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64}
    (hR : B.regions g = R8 m0) (hb : Base S a m0 d) {j : Nat} (hj : j < 6) :
    (Sym.load 2 (8 * j) 8).eval (B.env g d ret) = BitVec.ofNat 64 (stackArg m0 (j + 1)) := by
  show (B.env g d ret).load 2 (8 * j) 8 = _
  rw [load_eq, base_of hR]
  exact congrArg _ (arg_word h hb hj)

/-- `c8`'s new region, the stack arguments: read-only, data memory, apart from the frame and the outer
memory. -/
theorem fresh8 (h : RunLayersPre S a m0) (hS : 224 ≤ S) {B : Cut2} (hB : B.rs = rs2) (hro : B.ro = [1, 2])
    (hborn : B.born = []) {g : Nat → BitVec 64} (hR : B.regions g = R8 m0) {d : MachineData}
    (hk : Kept m0.dmem d.dmem) : Fresh2 m0 d (Out S a m0) B g 2 := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, hma, -, -⟩ := pre_mem h
  obtain ⟨ha, hnw, hap⟩ := args_off h
  obtain ⟨hbnw, -⟩ := buf_off h
  have h224 := rsp_sub (x := rspOf m0) (n := 224) (by omega)
  intro r hr bs n hb
  have hlt := regions_lt (B := B.toCut) hb
  have hl3 : B.rs.length = 3 := by rw [hB]; rfl
  obtain rfl : r = 2 := by omega
  rw [hR] at hb
  cases hb
  refine ⟨fun i hi => hk _ (hma i hi), by unfold NoWrap; rw [ha]; omega, fun r2 b2 n2 hne hb2 hor => ?_, fun _ i hi hout => ?_,
    fun hb => by simp [hborn] at hb⟩
  · have hr2 : r2 ∉ B.ro := hor.resolve_left (by rw [hro]; simp)
    rw [hro] at hr2
    have hlt2 := regions_lt (B := B.toCut) hb2
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr2
    obtain rfl : r2 = 0 := by omega
    rw [hR] at hb2
    cases hb2
    unfold Apart
    rw [h224, ha]
    omega
  · rw [out_iff h hS, toNat_add_ofNat _ _ (by omega), ha] at hout
    rcases hout with hout | hout
    · omega
    · rw [inRange_iff hbnw, toNat_add_ofNat _ _ (by omega), ha] at hout
      unfold Apart at hap
      rw [ha] at hap
      omega

/-! ## From the entry to `c8` -/

/-- The edge from the entry to `c8`: the stack arguments' region. -/
def σE : List (Nat × Sym) := [(19, .ptr 0 232)]

omit [Host] in
theorem cE : (entry.dirty ++ [(0, 0, 224)]).all (covered σE [] entry c8) = true := by decide

omit [Host] in
theorem writes_of_edgeOkF {k0 : Nat} {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOkF k0 σ A B p Sy lim = true) : writesWithin Sy lim = true := by
  simp only [edgeOkF, Bool.and_eq_true] at h
  exact h.1.1.2

/-- **From the entry to `c8`.** -/
theorem entry_step (hp : Placed code k) (h : RunLayersPre S a m0) (hS : 224 ≤ S) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 224 (Out S a m0) (fun _ _ ↦ False) c8 (P8 S a m0) g st)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hA := entry_at (k := k) h hS
  have hks : KsAt m0.dmem a.bufPtr a.buf := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hks, -⟩ := h
    exact hks
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wE ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let env := entry.envAt k (g0 m0) m0
  have h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 224, 232) := by
    show (entry.envAt k (g0 m0) m0).regions[0]? = _
    rw [entry_regions]; rfl
  have hw := writes_of_edgeOkF eE
  have hb := base_step (lim := [(0, 0, 224)]) hA.p rfl rfl hA.wf hm hw
    fun x hx => .inr (lim0_scr h hS h0 hx)
  have hG : G8 m0 (gOf σE env) := by
    refine ⟨g0_18 (m0 := m0), ?_⟩
    show env.base 0 + BitVec.ofInt 64 232 = rspOf m0 + BitVec.ofNat 64 8
    rw [Env.base_eq h0]
    exact shift_eq _ (by decide)
  have hR : c8.regions (gOf σE env) = R8 m0 := R8_of rfl g0_17 hG
  refine .done _ ⟨_, hA.nextF (B := c8) hm hpc (k0 := 19) (σ := σE) (p := 2) (lim := [(0, 0, 224)])
    eE (fresh8 h hS rfl rfl rfl hR (hm.kept_ro hA.wf)) (argAl_ok hR) (fun q hq => by cases hq)
    (fun x hx => hx.elim (fun hx => .inl (covered_all (ex := []) (fun _ _ => rfl) cE hx)) fun hx => hx.elim)
    ⟨hb, hG, ks_keep h hS h0 rfl hks (hm.sameOutside_within hA.wf hw)⟩⟩

/-! ## From `c8` to `c27` -/

/-- The edge from `c8` to `c27`: `first_layer`. -/
def σ8 : List (Nat × Sym) := [(20, .load 2 8 8)]

omit [Host] in
theorem c8c : (c8.dirty ++ [(0, 0, 224)]).all (covered σ8 [] c8 c27) = true := by decide

omit [Host] in
theorem c8cc : (c8.dirty ++ [(0, 0, 224)] ++ []).all (covered σ8 (exOf [] []) c8 c27) = true := by decide

/-- The stack of a call from the frame's base: `n` bytes below it, within the entry's `S`. -/
theorem stackOk_224 (h : RunLayersPre S a m0) {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 224)
    (hk : Kept m0.dmem d.dmem) {n : Nat} (hn : n + 224 ≤ S) : StackOk d n := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have h224 := rsp_sub (x := rspOf m0) (n := 224) (by omega)
  refine ⟨by rw [hd, h224]; omega, by rw [hd, h224]; omega, fun i hi => hk _ ?_⟩
  rw [hd]
  exact stack_mapped h (b := rspOf m0 - BitVec.ofNat 64 224 - BitVec.ofNat 64 n) (n := n + 8)
    (by rw [rsp_sub (by rw [h224]; omega), h224]; omega) (by rw [rsp_sub (by rw [h224]; omega), h224]; omega) i hi

/-- **From `c8` to `c27`**: directly, or through `memcpy`'s copy of the source when no layer runs; the
length check's panic can't be reached, the source as long as the buffer. -/
theorem c8_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpec Sm) (hSm : Sm + 224 ≤ S)
    (h : RunLayersPre S a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 224 (Out S a m0) NoH c8 (P8 S a m0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 224 (Out S a m0) NoH c27 (P27 S a m0) g st) st := by
  have hS : 224 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨hb0, hG, hks⟩ := hA.p
  obtain ⟨hrsi, hrdx, hks0, -, -, hr9, -, ha2, -, -, -, hfN, hN, -⟩ := pre_main h
  obtain ⟨hbnw, hboff⟩ := buf_off h
  have h224 := rsp_sub (x := rspOf m0) (n := 224) (by omega)
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 224 := hA.fixed.base_eq
  have hR : c8.regions g = R8 m0 := R8_of rfl h17 hG
  let E := c8.envAt k g st.data
  have h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 224, 232) := by
    show (c8.regions g)[0]? = _; rw [hR]; rfl
  have v20 : (Sym.load 2 8 8).eval E = BitVec.ofNat 64 a.first := by
    rw [← ha2]; exact load2 (j := 1) h hR hb0 (by decide)
  have v9 : (Sym.var 9).eval E = BitVec.ofNat 64 a.N := (hA.fixed.regs .r9).trans (ofNat_of_toNat hr9)
  have v2 : (Sym.var 2).eval E = reg m0 .rcx := hA.fixed.regs .rcx
  have v3 : (Sym.var 3).eval E = BitVec.ofNat 64 a.buf.length := (hA.fixed.regs .rdx).trans (ofNat_of_toNat hrdx)
  have v4 : (Sym.var 4).eval E = a.bufPtr := (hA.fixed.regs .rsi).trans hrsi
  have hlt : CmpOp.apply .ult .W64 (BitVec.ofNat 64 a.first) (BitVec.ofNat 64 a.N) = decide (a.first < a.N) := by
    rw [ult64, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hz : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg m0 .rcx) (reg m0 .rcx)) (BitVec.ofNat 64 0) =
      (reg m0 .rcx == 0#64) := by rw [eq64, and64, BitVec.and_self]
  have hsrc := pre_src h
  have hG' : G8 m0 (gOf σ8 E) := hG
  have hR' : c27.regions (gOf σ8 E) = R8 m0 := R8_of rfl h17 hG
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w8 ⟨trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, _⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- on to `c27`: a layer runs, or no source
    have hw := writes_of_edgeOkF e8
    have hb := base_step hb0 rfl rfl hA.wf hm hw fun x hx => .inr (lim0_scr h hS h0 hx)
    have hin : (if a.first < a.N then a.buf else input a) = a.buf := by
      split_ifs with hf
      · rfl
      rcases flags_ne hc.1 with hc1 | hc2
      · have : CmpOp.apply .ult .W64 ((Sym.load 2 8 8).eval E) ((Sym.var 9).eval E) = true := hc1
        rw [v20, v9, hlt] at this
        exact absurd (of_decide_eq_true this) hf
      · have : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.var 2).eval E) ((Sym.var 2).eval E))
            ((Sym.lit 0).eval E) = true := hc2
        rw [v2, show (Sym.lit 0).eval E = BitVec.ofNat 64 0 from rfl, hz] at this
        unfold input
        revert hsrc
        cases a.src with
        | none => intro; rfl
        | some q => intro hq; exact absurd (beq_iff_eq.mp this) (by rw [hq.1]; exact hq.2.1)
    refine .done _ ⟨_, hA.nextF (B := c27) hm hpc (k0 := 20) (σ := σ8) (p := 3) (lim := [(0, 0, 224)]) e8
      (fresh2_none (by decide)) (argAl_ok hR') (fun q hq => by cases hq)
      (fun x hx => hx.elim (fun hx => .inl (covered_all (ex := []) (fun _ _ => rfl) c8c hx)) fun hx => hx.elim)
      ⟨hb, hG', v20, ?_⟩⟩
    rw [hin]
    exact ks_keep h hS h0 rfl hks (hm.sameOutside_within hA.wf hw)
  · -- the length check's panic: the source as long as the buffer
    obtain ⟨-, hc2⟩ := flags_eq hc.2.1
    have h2 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.var 2).eval E) ((Sym.var 2).eval E))
        ((Sym.lit 0).eval E) = false := hc2
    rw [v2, show (Sym.lit 0).eval E = BitVec.ofNat 64 0 from rfl, hz] at h2
    have h1 : (!CmpOp.apply .eq .W64 ((Sym.var 3).eval E) ((Sym.var 8).eval E)) = true := hc.1
    revert hsrc
    cases a.src with
    | none => intro hq; rw [hq] at h2; exact absurd h2 (by decide)
    | some q =>
      rintro ⟨-, -, hr8, hxl, -⟩
      have v8 : (Sym.var 8).eval E = BitVec.ofNat 64 a.buf.length :=
        (hA.fixed.regs .r8).trans (ofNat_of_toNat (hr8.trans hxl))
      rw [v3, v8, eq64] at h1
      simp at h1
  · -- `memcpy`, no layer to run: the buffer the source's copy
    obtain ⟨hc1, hc2⟩ := flags_eq hc.2.1
    have h1 : CmpOp.apply .ult .W64 ((Sym.load 2 8 8).eval E) ((Sym.var 9).eval E) = false := hc1
    rw [v20, v9, hlt] at h1
    have hNf : a.first = a.N := by have := of_decide_eq_false h1; omega
    have h2 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.var 2).eval E) ((Sym.var 2).eval E))
        ((Sym.lit 0).eval E) = false := hc2
    rw [v2, show (Sym.lit 0).eval E = BitVec.ofNat 64 0 from rfl, hz] at h2
    obtain ⟨p, xs, hsq, hrcx, -, -, hxl, hksx, hxo, hxap⟩ : ∃ p xs, a.src = some (p, xs) ∧ reg m0 .rcx = p ∧ p ≠ 0 ∧
        (reg m0 .r8).toNat = xs.length ∧ xs.length = a.buf.length ∧ KsAt m0.dmem p xs ∧
        OffStack m0 S p (8 * xs.length) ∧ Apart p (8 * xs.length) a.bufPtr (8 * a.buf.length) := by
      revert hsrc
      cases a.src with
      | none => intro hq; rw [hq] at h2; exact absurd h2 (by decide)
      | some q => intro hq; exact ⟨q.1, q.2, rfl, hq⟩
    obtain ⟨rsp8, rdi8, rsi8, rdx8⟩ := r8c
    rw [offStack_iff hS0] at hxo
    have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hw := writes_of_callOk2 e8c
    have hb1 := base_step hb0 rfl rfl hA.wf hm hw fun x hx => .inr (lim0_scr h hS h0 hx)
    have hE0 : E.base 0 = rspOf m0 - BitVec.ofNat 64 224 := Env.base_eq h0
    have hrsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 224 := by
      rw [rspOf, hm.regs .rsp _ rsp8]
      show E.base 0 + BitVec.ofInt 64 0 = _
      rw [hE0]; exact BitVec.add_zero _
    have hrdi1 : reg st1.data .rdi = a.bufPtr := (hm.regs .rdi _ rdi8).trans v4
    have hrsi1 : reg st1.data .rsi = p := (hm.regs .rsi _ rsi8).trans (v2.trans hrcx)
    have hrdx1 : (reg st1.data .rdx).toNat = bufLen a := by
      rw [NativeRustcX64.reg, hm.regs .rdx _ rdx8]
      show (BinOp.apply .mul .W64 ((Sym.var 3).eval E) (BitVec.ofNat 64 8)).toNat = _
      rw [mul64, v3, ← BitVec.ofNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold bufLen at hbnw; omega)]
      unfold bufLen; omega
    have hbm : Mapped m0.dmem a.bufPtr (bufLen a) := fun i hi => by
      rw [hks0.2 i (by rw [length_flatMap_toBytes]; unfold bufLen at hi; omega)]; rfl
    have hxm : Mapped m0.dmem p (bufLen a) := fun i hi => by
      rw [hksx.2 i (by rw [length_flatMap_toBytes, hxl]; unfold bufLen at hi; omega)]; rfl
    have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sm ∧ st1.data.df = false := by
      refine ⟨?_, stackOk_224 h hrsp1 hk1 hSm, hb1.1⟩
      simp only [MemcpyPre, hrdi1, hrsi1, hrdx1, hrsp1]
      refine ⟨stackOk_224 h hrsp1 hk1 (n := 0) (by omega), fun i hi => hk1 _ (hbm i hi),
        fun i hi => hk1 _ (hxm i hi), hbnw, by unfold NoWrap bufLen; omega, ?_, ?_⟩
      · unfold Apart at hxap ⊢; unfold bufLen; omega
      · unfold Apart; rw [h224]; omega
    have hagree : Agree m0.dmem st1.data.dmem p (bufLen a) := by
      have := agree_of hS0 hbnw hb1 (by rw [offStack_iff hS0]; exact hxo) hxap
      unfold bufLen; rwa [← hxl]
    refine Eventually.mono (hA.call (B := c27) hm hpc hmc hPc rfl (σ := σ8) (res := []) (resM := []) (p := 3)
      (lim := [(0, 0, 224)]) (clim := []) (cp := [])
      (Rc := fun x => scratch st1.data Sm x ∨ InRange a.bufPtr (bufLen a) x) e8c fun st2 hq => ?_)
      fun s hs => ⟨_, hs⟩
    obtain ⟨⟨⟨d, ⟨-, hby, hsa, hsv⟩, hsd⟩, hkept⟩, hdf2⟩ := hq
    dsimp only at hby hsa
    rw [hrdi1, hrsi1, hrdx1] at hby
    rw [hrdi1, hrdx1] at hsa
    have hscr : ∀ x, scratch st1.data Sm x → (rspOf m0).toNat - S ≤ x.toNat ∧ x.toNat < (rspOf m0).toNat - 224 :=
      fun x hx => by rw [scratch_iff (by rw [hrsp1, h224]; omega), hrsp1, h224] at hx; omega
    have hb2 : Base S a m0 st2.data := ⟨hdf2, (hb1.2.trans (hsa.trans hsd)).mono fun x hx =>
      hx.elim id fun hx => hx.elim .inl fun hx => .inr (by rw [scratch_iff hS0]; have := hscr x hx; omega)⟩
    have hR2 : c27.regions (gC σ8 [] [] E st2.data) = R8 m0 := R8_of rfl h17 hG
    obtain ⟨hgnw, hgs, hgb⟩ := got_off h
    obtain ⟨ha, hanw, hap⟩ := args_off h
    refine ⟨⟨(hsa.trans hsd).mono fun x hx => .inr (.inl hx.symm), fun x hx => ?_,
        fun r b n hr i hi hx => ?_, hkept, fun r hr => hsv.1 r hr⟩,
      (fun c hc => by cases hc), fresh2_none (by decide), argAl_ok hR2, (fun q hq => by cases hq),
      (fun x hx => hx.elim (fun hx => .inl (covered_all (gC_gok _ _ _ _ _) c8cc hx)) fun hx => hx.elim),
      ⟨hb2, hG, v20, ?_⟩⟩
    · exact .inl ((out_iff h hS).mpr (hx.imp (fun hx => hscr x hx) id))
    · have hr' : (R8 m0)[r]? = some (b, n) := by rw [← hR]; exact hr
      rcases hx with hx | hx
      · have := hscr _ hx
        match r, hr' with
        | 0, hr' => cases hr'; rw [toNat_add_ofNat _ _ (by rw [h224]; omega), h224] at this; omega
        | 1, hr' => cases hr'; rw [toNat_add_ofNat _ _ (by omega)] at this; omega
        | 2, hr' => cases hr'; rw [toNat_add_ofNat _ _ (by omega), ha] at this; omega
      · rw [inRange_iff hbnw] at hx
        match r, hr' with
        | 0, hr' => cases hr'; rw [toNat_add_ofNat _ _ (by rw [h224]; omega), h224] at hx; omega
        | 1, hr' => cases hr'; unfold Apart at hgb; rw [toNat_add_ofNat _ _ (by omega)] at hx; omega
        | 2, hr' => cases hr'; unfold Apart at hap; rw [toNat_add_ofNat _ _ (by omega), ha] at hx; rw [ha] at hap; omega
    · simp only [show ¬a.first < a.N by omega, ite_false, input, hsq, Option.elim]
      refine ⟨by rw [hxl]; exact hks.1, fun i hi => ?_⟩
      rw [length_flatMap_toBytes, hxl] at hi
      have hx : (a.bufPtr + BitVec.ofNat 64 i).toNat = a.bufPtr.toNat + i := toNat_add_ofNat _ _ (by unfold bufLen at hbnw; omega)
      rw [hsd _ fun hs => by have := hscr _ hs; unfold bufLen at hboff; omega]
      have hb' := hby i (by simp [NativeRustcX64.bytesOf]; unfold bufLen; omega)
      rw [hb']
      have hxs : BytesAt st1.data.dmem p (xs.flatMap K.toBytes) :=
        hksx.2.agree (by rw [length_flatMap_toBytes, hxl]; exact hagree)
      have e := bytesOf_of hxs
      rw [length_flatMap_toBytes, hxl] at e
      simp only [show bufLen a = 8 * a.buf.length from rfl, e]

end

end

end ProverAsm.Commit.X64.RunLayers.Driver
