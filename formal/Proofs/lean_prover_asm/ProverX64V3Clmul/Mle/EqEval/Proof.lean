module

public import ProverX64V3Clmul.Mle.EqEval.Facts
public import ProverX64V3Clmul.Block
public import ProverX64V3Clmul.Calib.Run
public import ProverX64V3Clmul.Pool.GPowers.Fill
public import ProverX64V3Clmul.Pool.GPowers.Seed
public import ProverX64V3Clmul.Pool.GPowers.Task

/-!
# `eq_eval` on x86-64

**`eq_eval_spec`**: rustc's `primitives::multilinear::eq_eval`, placed anywhere in the program,
meets its contract (`EqEvalPre`, `EqEvalPost`): the model's `eqEvalM r x` at RDI.

- The entry (`wEntry`) leaves `n = min(|r|, |x|)` in RAX as `24 n`, or, when `n = 0`, goes to the
  store of `ONE` (`wEmpty`).
- `LoopAt r x m0 m i`: at the head, `i < n` coordinates done, the accumulator in XMM1 and R8 the
  model's `eqEvalM (r.take i) (x.take i)`, the table in XMM0, memory and the registers the loop
  keeps as at the entry.
- `iter`: the loads (`wLoad`), the product (`EqEval.Site.mul_spec`, run on Kraken's semantics by
  `block_eventually`), the step (`wStep`): the head at `i + 1`, or the stores and the return
  (`final_of_ret`) when `i + 1 = n`.
-/

namespace ProverX64V3Clmul.Mle.EqEval

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverX64V3Clmul.Field.MultilinearEqEval
  ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll wordAt16)
open ProverX64V3Clmul.Calib (frameEnv frame_rsp frame_noWrap load_ret)
open ProverAsm.Runtime (WordAt addrOf wordOf)
open ProverAsm.FieldE (F192 pair)

@[expose] public section

/-- At the loop's head with `i` coordinates done. -/
structure LoopAt (r x : List E) (m0 m : MachineData) (i : Nat) : Prop where
  kept : ∀ q ∈ loopKept, reg m q = reg m0 q
  rax : reg m .rax = BitVec.ofNat 64 (24 * min r.length x.length)
  rdx : reg m .rdx = BitVec.ofNat 64 (24 * i)
  lt : i < min r.length x.length
  dmem : m.dmem = m0.dmem
  xmm0 : m.zmms.get (AvxReg.xmm .mm0) = ProverAsm.FieldE.gSpill
  acc : ∃ a : F192, m.zmms.get (AvxReg.xmm .mm1) = pair a.c0 a.c1 ∧ reg m .r8 = a.c2 ∧
    a.toE = ProverAsm.Mle.eqEvalM (r.take i) (x.take i)

/-- Back at the caller with the contract's postcondition. -/
def Final (r x : List E) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ EqEvalPost r x m0 st.data

/-- The exit's environment: region 0 the return address, region 1 the result. -/
abbrev exitEnv (m0 d : MachineData) : Env := frameEnv m0 d 0 [(reg m0 .rdi, 24)]

end

public section

/-! ## Values -/

theorem memByte_result [Kraken.Labels] (env : Env) (v0 v1 v2 : Sym) (b : BitVec 64) {j t : Nat}
    (hj : j < 3) (ht : t < 8) :
    memByte env (resultWrites v0 v1 v2) 1 b (8 * j + t) =
      some (byteOf ((if j = 0 then v0 else if j = 1 then v1 else v2).eval env) t) := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · simp [memByte, findWrite, resultWrites, show ¬ 16 ≤ t by omega, show ¬ 8 ≤ t by omega, ht]
  · simp [memByte, findWrite, resultWrites, show ¬ 16 ≤ 8 + t by omega, show 8 + t < 16 by omega]
  · simp [memByte, findWrite, resultWrites, show 16 + t < 24 by omega]

theorem toE_one : F192.toE ⟨1#64, 0#64, 0#64⟩ = 1 := rfl

/-- `n = min(a, b)` as `cmovb` computes it, `a` in RDX and `b` in R8. -/
theorem minS_eval [Kraken.Labels] (env : Env) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h8 : env.regs .r8 = BitVec.ofNat 64 b) (hdx : env.regs .rdx = BitVec.ofNat 64 a) :
    minS.eval env = BitVec.ofNat 64 (min a b) := by
  simp only [minS, Sym.eval, SBool.eval, CmpOp.apply, low_W64, h8, hdx]
  split <;> rename_i h <;> simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h <;> congr 1 <;> omega

/-- The entry's test of `n = 0`. -/
theorem minZero_eval [Kraken.Labels] (env : Env) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h8 : env.regs .r8 = BitVec.ofNat 64 b) (hdx : env.regs .rdx = BitVec.ofNat 64 a) :
    (SBool.cmp .eq .W64 (.bin .and .W64 minS minS) (.lit 0)).eval env = decide (min a b = 0) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
    minS_eval env ha hb h8 hdx, BitVec.and_self]
  have hm : min a b < 2 ^ 64 := by omega
  by_cases h : min a b = 0
  · simp [h]
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.zero_mod] at this
    exact h this

/-- `.LCPI763_1`'s two qwords are `gSpill`'s. -/
theorem pair_spillWord : pair (BitVec.ofNat 64 (spillWord % 2 ^ 64)) (BitVec.ofNat 64 (spillWord / 2 ^ 64)) =
    ProverAsm.FieldE.gSpill := by
  decide

/-- XMM1 after `vmovd` of `ONE`'s low dword: the lanes `1` and `0`. -/
theorem one_lanes [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    (hv : S.vreg .mm1 = some [.load 0 0 4]) (hone : WordAt env.mem0 (env.base 0) 4 1) :
    lane64 (d.zmms.get512 .mm1) 0 = 1#64 ∧ lane64 (d.zmms.get512 .mm1) 1 = 0#64 :=
  ⟨(hm.vregs .mm1 _ hv 0 (by decide)).trans (load_of_wordAt' (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hone)),
    (hm.vregs .mm1 _ hv 1 (by decide)).trans rfl⟩

/-- `24 n` as the entry computes it. -/
theorem raxS_eval [Kraken.Labels] (env : Env) {a b : Nat} (ha : 24 * a < 2 ^ 64) (hb : 24 * b < 2 ^ 64)
    (h8 : env.regs .r8 = BitVec.ofNat 64 b) (hdx : env.regs .rdx = BitVec.ofNat 64 a) :
    raxS.eval env = BitVec.ofNat 64 (24 * min a b) := by
  have hmin := minS_eval env (by omega) (by omega) h8 hdx
  have hs : shiftCount .W64 (BitVec.ofNat 64 3) = 3 := rfl
  simp only [raxS, Sym.eval, BinOp.apply, low_W64, ext_W64, hmin, hs]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Width.bits, Nat.reducePow, Nat.reduceMod]
  have : min a b < 2 ^ 64 := by omega
  omega

/-- The loop's exit test: `24 n = 24 + 24 i` exactly at the last coordinate. -/
theorem step_beq {n i : Nat} (hn : 24 * n < 2 ^ 64) (hi : i < n) :
    (BitVec.ofNat 64 (24 * n) == BitVec.ofNat 64 24 + BitVec.ofNat 64 (24 * i)) =
      decide (i + 1 = n) := by
  have h1 : (BitVec.ofNat 64 (24 * n)).toNat = 24 * n := Nat.mod_eq_of_lt hn
  have h2 : (BitVec.ofNat 64 (24 * i)).toNat = 24 * i := Nat.mod_eq_of_lt (by omega)
  have h3 : (BitVec.ofNat 64 24 + BitVec.ofNat 64 (24 * i)).toNat = 24 + 24 * i := by
    rw [BitVec.toNat_add, h2, show (BitVec.ofNat 64 24).toNat = 24 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  by_cases h : i + 1 = n
  · simp only [h, decide_true, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [h1, h3]
    omega
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    rw [h1, h3] at this
    omega

theorem ofNat_step (i : Nat) (h : 24 * (i + 1) < 2 ^ 64) :
    BitVec.ofNat 64 24 + BitVec.ofNat 64 (24 * i) = BitVec.ofNat 64 (24 * (i + 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show (BitVec.ofNat 64 24).toNat = 24 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 24 * i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 24 + 24 * i < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]
  omega

end

public section

variable [Host] {k : Nat}

/-! ## The return -/

omit [Host] in
theorem exit_wf {m0 d : MachineData} (hst : StackOk m0 0) (happ : Apart (rspOf m0) 8 (reg m0 .rdi) 24)
    (hout : Mapped m0.dmem (reg m0 .rdi) 24) (hnw : NoWrap (reg m0 .rdi) 24)
    (hd : d.dmem = m0.dmem) : (exitEnv m0 d).WF := by
  have hs : stackBelow m0 0 = rspOf m0 := by simp [stackBelow]
  refine Env.wf_of ⟨⟨?_, frame_noWrap hst⟩, ⟨?_, hnw⟩, trivial⟩ (List.pairwise_pair.mpr ?_)
  · show Mapped d.dmem (stackBelow m0 0) 8
    rw [hd]
    exact hst.2.2
  · show Mapped d.dmem _ 24
    rw [hd]
    exact hout
  · show Apart (stackBelow m0 0) 8 _ 24
    rw [hs]
    exact happ

theorem exit_match {m0 d : MachineData} (hrsp : reg d .rsp = reg m0 .rsp)
    (hrdi : reg d .rdi = reg m0 .rdi) : Match (exitEnv m0 d) exitS d := by
  have hm : Match (exitEnv m0 d) (init [8, 24] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)]) d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨by
      show reg d .rsp = stackBelow m0 0 + BitVec.ofInt 64 0
      simp [stackBelow, hrsp, rspOf], by
      show reg d .rdi = reg m0 .rdi + BitVec.ofInt 64 0
      simp [hrdi], trivial⟩ trivial trivial trivial
  exact (hm.withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1)

/-- **The return**: from a state `d` with RSP, RDI, the callee-saved registers and memory as at the
entry, a walk that stores `v0`, `v1`, `v2` to the result and returns ends with the contract's
postcondition, for the value `toE ⟨v0, v1, v2⟩`. -/
theorem final_of_ret {r x : List E} {m0 d : MachineData} (hst : StackOk m0 0)
    (happ : Apart (rspOf m0) 8 (reg m0 .rdi) 24) (hout : Mapped m0.dmem (reg m0 .rdi) 24)
    (hnw : NoWrap (reg m0 .rdi) 24) (hrdi : reg d .rdi = reg m0 .rdi)
    (hsaved : ∀ q ∈ savedRegs, reg d q = reg m0 q) (hd : d.dmem = m0.dmem)
    {S : SState} {v0 v1 v2 : Sym} {st' : MachineState} (hm : Match (exitEnv m0 d) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.load 0 0 8).eval (exitEnv m0 d)))
    (hmem : S.mem = resultWrites v0 v1 v2) (hsp : S.reg .rsp = some (.ptr 0 8))
    (hkeep : keepsAll S savedRegs = true)
    (hval : F192.toE ⟨v0.eval (exitEnv m0 d), v1.eval (exitEnv m0 d), v2.eval (exitEnv m0 d)⟩ =
      ProverAsm.Mle.eqEvalM r x) :
    Final r x m0 st' := by
  have hwf := exit_wf hst happ hout hnw hd
  have hm0 : (exitEnv m0 d).mem0 = m0.dmem := hd
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · rw [hpc]
    exact load_ret hst fun j _ ↦ by rw [hd]
  · refine (hm.regs .rsp _ hsp).trans ?_
    simpa using frame_rsp (m0 := m0) (m := d) (rest := [(reg m0 .rdi, 24)]) 0 8
  · -- The result's words.
    have hbyte : ∀ j < 3, ∀ t < 8, st'.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 (8 * j + t)) =
        some (byteOf ((if j = 0 then v0 else if j = 1 then v1 else v2).eval (exitEnv m0 d)) t) :=
      fun j hj t ht ↦ by
        rw [hm.mem 1 (reg m0 .rdi) 24 rfl _ (by omega), hmem, memByte_result _ _ _ _ _ hj ht]
    have hword : ∀ j < 3, WordAt st'.data.dmem (reg m0 .rdi + BitVec.ofNat 64 (8 * j)) 8
        ((if j = 0 then v0 else if j = 1 then v1 else v2).eval (exitEnv m0 d)).toNat :=
      fun j hj ↦ ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf fun t ht ↦ by
        simp only [List.length_map, List.length_range] at ht
        rw [addr_add, hbyte j hj t ht]
        simp [ProverX64V3Clmul.Pool.GPowers.symByteOf_eq]
    rw [← hval]
    simp only [EAt, ofE_toE]
    exact ⟨by simpa using hword 0 (by decide), by simpa using hword 1 (by decide),
      by simpa using hword 2 (by decide)⟩
  · intro p hp
    rw [← hm0]
    refine hm.get?_mem0 hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hp ?_
    rw [hmem] at hw
    simp only [resultWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hb1 : b = reg m0 .rdi ∧ sz = 24 := by
      rcases hw with rfl | rfl | rfl <;> simpa [exitEnv, frameEnv, Env.ofMachine] using hb.symm
    obtain ⟨rfl, rfl⟩ := hb1
    unfold InRange
    have := hnw
    unfold NoWrap at this
    rcases hw with rfl | rfl | rfl <;> simp at h1 h2 <;> bv_omega
  · refine ⟨fun q hq ↦ ?_, ?_⟩
    · have hq' : q ∈ savedRegs := by cases q <;> simp_all [calleeSaved, savedRegs]
      exact (reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hkeep hq').trans (hsaved q hq')
    · rw [← hm0]
      exact hm.kept hwf

/-! ## The loop -/

/-- **One coordinate**: from the head with `i` done, the head with `i + 1`, or the return when
`i + 1 = n`. -/
theorem iter (hp : Placed code k) {r x : List E} {m0 : MachineData} (hpre : EqEvalPre r x m0)
    {i : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 12))
    (hL : LoopAt r x m0 st.data i) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 12) ∧
      LoopAt r x m0 st'.data (i + 1)) ∨ Final r x m0 st') st := by
  obtain ⟨hrs, -, hrnw, hxs, -, hxnw, -, -, -, -, -, hout, hnw, hst, happ⟩ := hpre
  have hi := hL.lt
  have hir : i < r.length := lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have hix : i < x.length := lt_of_lt_of_le hi (Nat.min_le_right _ _)
  have hn24 : 24 * min r.length x.length < 2 ^ 64 := by
    have := (reg m0 .rsi).isLt
    have := Nat.min_le_left r.length x.length
    omega
  have hrsi : reg st.data .rsi = reg m0 .rsi := hL.kept .rsi (by simp [loopKept, savedRegs])
  have hrcx : reg st.data .rcx = reg m0 .rcx := hL.kept .rcx (by simp [loopKept, savedRegs])
  -- The loads: region 0 `r_i`, region 1 `x_i`.
  let ra := reg m0 .rsi + BitVec.ofNat 64 (24 * i)
  let xa := reg m0 .rcx + BitVec.ofNat 64 (24 * i)
  let env1 : Env := { Env.ofMachine st.data [(ra, 24), (xa, 24)] with roRegions := [0, 1] }
  have hrE : EAt st.data.dmem ra r[i] := hL.dmem ▸ hrs i hir
  have hxE : EAt st.data.dmem xa x[i] := hL.dmem ▸ hxs i hix
  have hraN : NoWrap ra 24 := by
    unfold NoWrap
    simp only [ra, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hxaN : NoWrap xa 24 := by
    unfold NoWrap
    simp only [xa, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hwf1 : env1.WFRo := by
    refine Env.wf_of_ro ⟨⟨hrE.mapped, hraN⟩, ⟨hxE.mapped, hxaN⟩, trivial⟩ ?_
    intro q q' b b' n n' hq _ h1 _
    have : q < 2 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (show q ∈ [0, 1] by simp; omega) hq
  have hm1 : Match env1 loadS st.data := by
    have h0 := match_ofMachine_ro (m := st.data) (regions := [(ra, 24), (xa, 24)]) (vars := fun _ ↦ 0) (ret := 0) (ro := [0, 1])
      (sregions := [24, 24]) (known := []) (labels := []) (bounds := [])
      (aliases := [(rAddrS, 0, 0), (xAddrS, 1, 0)]) ⟨rfl, rfl, trivial⟩ trivial trivial trivial
      ⟨by
        show reg st.data .rsi + reg st.data .rdx = ra + BitVec.ofInt 64 0
        rw [hrsi, hL.rdx]
        simp [ra], by
        show reg st.data .rcx + reg st.data .rdx = xa + BitVec.ofInt 64 0
        rw [hrcx, hL.rdx]
        simp [xa], trivial⟩
    unfold loadS seeded
    exact (h0.withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1)
  refine walk_then hp wLoad hwf1 (by simp [AllOf, Stop.RetOk]) hpc hm1 ⟨fun st1 h1 ↦ ?_, trivial⟩
  obtain ⟨hm1', -, hpc1⟩ := h1
  simp only [Stop.Ok] at hpc1
  obtain ⟨h9, h10, h11, hkeep1, hv0, hv1, hmem1⟩ := load20
  have hk1 : ∀ q ∈ loadKept, reg st1.data q = reg st.data q :=
    fun q hq ↦ reg_of_keepsAll (fun r v h ↦ hm1'.regs r v h) hkeep1 hq
  have hd1 : st1.data.dmem = st.data.dmem := hm1'.dmem_eq_ro hwf1 hmem1
  have hzl : ∀ j < 2, lane64 (st1.data.zmms.get512 .mm0) j = lane64 (st.data.zmms.get512 .mm0) j ∧
      lane64 (st1.data.zmms.get512 .mm1) j = lane64 (st.data.zmms.get512 .mm1) j := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      exact ⟨hm1'.vregs .mm0 _ hv0 _ (by decide), hm1'.vregs .mm1 _ hv1 _ (by decide)⟩
  have hz0 : st1.data.zmms.get (AvxReg.xmm .mm0) = st.data.zmms.get (AvxReg.xmm .mm0) := by
    rw [get_xmm, get_xmm, (hzl 0 (by decide)).1, (hzl 1 (by decide)).1]
  have hz1 : st1.data.zmms.get (AvxReg.xmm .mm1) = st.data.zmms.get (AvxReg.xmm .mm1) := by
    rw [get_xmm, get_xmm, (hzl 0 (by decide)).2, (hzl 1 (by decide)).2]
  obtain ⟨hr0, hr1, hr2⟩ := EAt.loads (env := env1) (q := 0) hrE
  obtain ⟨hx0, hx1, hx2⟩ := EAt.loads (env := env1) (q := 1) hxE
  have h9' : reg st1.data .r9 =
      (ProverAsm.Mle.F192.ofE r[i]).c0 ^^^ (ProverAsm.Mle.F192.ofE x[i]).c0 ^^^ 1#64 := by
    refine (hm1'.regs _ _ h9).trans ?_
    simp only [f0S, Sym.eval, BinOp.apply, low_W64, ext_W64, hr0, hx0]
  have h10' : reg st1.data .r10 =
      (ProverAsm.Mle.F192.ofE x[i]).c1 ^^^ (ProverAsm.Mle.F192.ofE r[i]).c1 := by
    refine (hm1'.regs _ _ h10).trans ?_
    simp only [f1S, Sym.eval, BinOp.apply, low_W64, ext_W64, hr1, hx1]
  have h11' : reg st1.data .r11 =
      (ProverAsm.Mle.F192.ofE x[i]).c2 ^^^ (ProverAsm.Mle.F192.ofE r[i]).c2 := by
    refine (hm1'.regs _ _ h11).trans ?_
    simp only [f2S, Sym.eval, BinOp.apply, low_W64, ext_W64, hr2, hx2]
  -- The product, on Kraken's semantics.
  obtain ⟨a, ha1, ha8, hae⟩ := hL.acc
  let b : F192 := ⟨reg st1.data .r9, reg st1.data .r10, reg st1.data .r11⟩
  have hbe : b.toE = 1 + r[i] + x[i] := by
    show F192.toE ⟨reg st1.data .r9, reg st1.data .r10, reg st1.data .r11⟩ = _
    rw [h9', h10', h11']
    exact toE_factor _ _
  obtain ⟨d1, pc1⟩ := st1
  simp only at hpc1 hk1 hd1 hz0 hz1 hbe h9' h10' h11'
  subst hpc1
  have hk20 : mulProg.IsInfixAt Host.prog (k + 20) := mulProg_eq ▸ hp.1.slice' 20 49 (by rw [code_len]; decide)
  refine eventually_trans _ _ _ _ (eventually_of_directives hk20
    (Q := Eventually (step1 Host.exe) fun st' ↦ (st'.pc = Host.addrOf (k + 12) ∧
      LoopAt r x m0 st'.data (i + 1)) ∨ Final r x m0 st') ?_) fun _ h ↦ h
  rw [mulProg_length, sizesFrom_eq_ofFn]
  refine EqEval.mul_spec _ d1 _ _ _ a b (hz1.trans ha1) ?_ (regs_get_low _ _)
    (regs_get_low _ _) (regs_get_low _ _) (hz0.trans hL.xmm0) fun regs z sf hregs hz hval ↦ ?_
  · rw [regs_get_low]
    exact (hk1 .r8 (by simp [loadKept, loopKept, savedRegs])).trans ha8
  have hfold := foldl_sizesFrom hk20
  rw [mulProg_length, show k + 20 + 49 = k + 69 by omega, sizesFrom_eq_ofFn] at hfold
  simp only [Kraken.Effects.All]
  rw [hfold]
  -- After the product, `d2`: the accumulator `a · b`.
  generalize hd2 : ({ regs := regs, zmms := z, status := sf, df := d1.df, dmem := d1.dmem } :
    MachineData) = d2
  have hreg2 : ∀ q, q ≠ .r8 → q ≠ .r9 → q ≠ .r10 → q ≠ .r11 → reg d2 q = reg d1 q := fun q h1 h2 h3 h4 ↦ by
    rw [← hd2]
    exact hregs q h1 h2 h3 h4
  have hz2 : d2.zmms.get512 .mm0 = d1.zmms.get512 .mm0 := by rw [← hd2]; exact hz .mm0 nofun nofun nofun nofun nofun nofun nofun nofun nofun
  have hdm2 : d2.dmem = m0.dmem := by rw [← hd2]; exact hd1.trans hL.dmem
  have hval2 : F192.toE ⟨lane64 (d2.zmms.get512 .mm1) 0, lane64 (d2.zmms.get512 .mm1) 1, reg d2 .r8⟩ =
      ProverAsm.Mle.eqEvalM (r.take (i + 1)) (x.take (i + 1)) := by
    rw [eqEvalM_take_succ r x hir hix, ← hae, ← hbe, ← hval, ← hd2]
    simp only [lane_get_xmm _ _ 0 (by decide), lane_get_xmm _ _ 1 (by decide), regs_get_low]
  have hk2 : ∀ q ∈ loopKept, reg d2 q = reg m0 q := fun q hq ↦ by
    have hq8 : q ≠ .r8 ∧ q ≠ .r9 ∧ q ≠ .r10 ∧ q ≠ .r11 := by
      revert hq; cases q <;> simp [loopKept, savedRegs]
    rw [hreg2 q hq8.1 hq8.2.1 hq8.2.2.1 hq8.2.2.2,
      hk1 q (by simp only [loadKept, List.mem_append]; exact .inl hq), hL.kept q hq]
  have hrax2 : reg d2 .rax = BitVec.ofNat 64 (24 * min r.length x.length) := by
    rw [hreg2 .rax nofun nofun nofun nofun, hk1 .rax (by simp [loadKept]), hL.rax]
  have hrdx2 : reg d2 .rdx = BitVec.ofNat 64 (24 * i) := by
    rw [hreg2 .rdx nofun nofun nofun nofun, hk1 .rdx (by simp [loadKept]), hL.rdx]
  have hwf2 := exit_wf hst happ.symm hout hnw hdm2
  have hm2 := exit_match (d := d2) (hk2 .rsp (by simp [loopKept])) (hk2 .rdi (by simp [loopKept]))
  refine walk_then hp wStep hwf2.toWFRo (by simp [AllOf, Stop.RetOk]) rfl hm2 ⟨fun st' h ↦ ?_,
    fun st' h ↦ ?_, trivial⟩
  · -- Back to the head.
    obtain ⟨hm', hc, hpc'⟩ := h
    obtain ⟨hdx, hkeep, hsp, hdi, hv0', hv1', hmem'⟩ := step12
    have hc' : ¬ i + 1 = min r.length x.length := by
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64,
        ext_W64, and_true] at hc
      change (!(reg d2 .rax == BitVec.ofNat 64 24 + reg d2 .rdx)) = true at hc
      rw [hrax2, hrdx2, step_beq hn24 hi] at hc
      simpa using hc
    have hkk : ∀ q ∈ savedRegs ++ [.rsi, .rcx, .rax, .r8], reg st'.data q = reg d2 q :=
      fun q hq ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hq
    have hlanes : ∀ q ∈ [RegMm.mm0, .mm1], st'.data.zmms.get (AvxReg.xmm q) = d2.zmms.get (AvxReg.xmm q) := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [get_xmm, get_xmm, hm'.vregs .mm0 _ hv0' 0 (by decide), hm'.vregs .mm0 _ hv0' 1 (by decide)]
        rfl
      · rw [get_xmm, get_xmm, hm'.vregs .mm1 _ hv1' 0 (by decide), hm'.vregs .mm1 _ hv1' 1 (by decide)]
        rfl
    refine .done _ (.inl ⟨hpc', ⟨fun q hq ↦ ?_, ?_, ?_, by omega, ?_, ?_, ?_⟩⟩)
    · simp only [loopKept, savedRegs, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
      rotate_left 6
      · refine (hm'.regs _ _ hsp).trans ?_
        change stackBelow m0 0 + BitVec.ofInt 64 0 = reg m0 .rsp
        simp [stackBelow, rspOf]
      · exact (hkk .rsi (by simp)).trans (hk2 .rsi (by simp [loopKept]))
      · exact (hkk .rcx (by simp)).trans (hk2 .rcx (by simp [loopKept]))
      · refine (hm'.regs _ _ hdi).trans ?_
        change reg m0 .rdi + BitVec.ofInt 64 0 = reg m0 .rdi
        simp
      all_goals exact (hkk _ (by simp [savedRegs])).trans (hk2 _ (by simp [loopKept, savedRegs]))
    · exact (hkk .rax (by simp)).trans hrax2
    · refine (hm'.regs _ _ hdx).trans ?_
      change BitVec.ofNat 64 24 + reg d2 .rdx = _
      rw [hrdx2, ofNat_step i (by omega)]
    · rw [hm'.dmem_eq hwf2 hmem']
      exact hdm2
    · rw [hlanes .mm0 (by simp), get_xmm, hz2, ← get_xmm, hz0]
      exact hL.xmm0
    · refine ⟨⟨lane64 (d2.zmms.get512 .mm1) 0, lane64 (d2.zmms.get512 .mm1) 1, reg d2 .r8⟩,
        by rw [hlanes .mm1 (by simp), get_xmm], hkk .r8 (by simp), hval2⟩
  · -- The return.
    obtain ⟨hm', hc, hpc'⟩ := h
    obtain ⟨hmem', hsp, hkeep⟩ := stepRet
    have hc' : i + 1 = min r.length x.length := by
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64,
        ext_W64, and_true] at hc
      change (!(reg d2 .rax == BitVec.ofNat 64 24 + reg d2 .rdx)) = false at hc
      rw [hrax2, hrdx2, step_beq hn24 hi] at hc
      simpa using hc
    refine .done _ (.inr (final_of_ret hst happ.symm hout hnw (hk2 .rdi (by simp [loopKept]))
      (fun q hq ↦ hk2 q (by simp only [loopKept, List.mem_append]; exact .inl hq)) hdm2 hm' hpc'
      hmem' hsp hkeep ?_))
    rw [← eqEvalM_take_min, ← hc', ← hval2]
    rfl

theorem loop (hp : Placed code k) {r x : List E} {m0 : MachineData} (hpre : EqEvalPre r x m0) :
    ∀ (e i : Nat) (st : MachineState), e = min r.length x.length - i →
      st.pc = Host.addrOf (k + 12) → LoopAt r x m0 st.data i →
      Eventually (step1 Host.exe) (Final r x m0) st := by
  intro e
  induction e with
  | zero => intro i st he _ hL; have := hL.lt; omega
  | succ e ih =>
    intro i st he hpc hL
    refine Eventually.bind (iter hp hpre hpc hL) fun st' h ↦ ?_
    rcases h with ⟨hpc', hL'⟩ | hf
    · exact ih (i + 1) st' (by omega) hpc' hL'
    · exact .done _ hf

/-! ## The function -/

/-- **`eq_eval` meets its contract.** -/
theorem eq_eval_spec (hp : Placed code k) (r x : List E) :
    Spec (Kraken.label! entryLabel) (EqEvalPre r x) (EqEvalPost r x) := by
  intro m hpre
  obtain ⟨-, hrdx, hrnw, -, hr8, hxnw, hone, honeN, hspill, hspillA, hspillN, hout, hnw, hst, happ⟩ :=
    id hpre
  rw [hp.label entry_at, show entryOffset = 0 from rfl]
  have hr24 : 24 * r.length < 2 ^ 64 := by have := (reg m .rsi).isLt; omega
  have hx24 : 24 * x.length < 2 ^ 64 := by have := (reg m .rcx).isLt; omega
  -- The entry: region 0 `ONE`'s dword, region 1 the table.
  let env : Env :=
    { Env.ofMachine m [(addrOf oneConst, 4), (addrOf spillConst, 16)] with roRegions := [0, 1] }
  have hb1 : env.base 1 = addrOf spillConst := rfl
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hone.1, honeN⟩, ⟨hspill.1, hspillN⟩, trivial⟩ ?_
    intro q q' b b' n n' hq _ h1 _
    have : q < 2 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (show q ∈ [0, 1] by simp; omega) hq
  have hm : Match env entryS m := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ trivial ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial
    show ((BinOp.apply .and .W64 (env.base 1 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15))).toNat < 1
    simp only [BinOp.apply, low_W64, ext_W64, hb1, BitVec.toNat_and, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    rw [show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp
    omega
  have hzero : (SBool.cmp .eq .W64 (.bin .and .W64 minS minS) (.lit 0)).eval env =
      decide (min r.length x.length = 0) :=
    minZero_eval env (by omega) (by omega) hr8 hrdx
  refine walk_then hp wEntry hwf (by simp [AllOf, Stop.RetOk]) rfl hm ⟨fun st1 h ↦ ?_,
    fun st1 h ↦ ?_, trivial⟩
  · -- `n = 0`: `ONE` stored.
    obtain ⟨hm1, hc, hpc1⟩ := h
    obtain ⟨hv1, hkeep, hmem⟩ := entry77
    have hn : min r.length x.length = 0 := by
      have hc0 : (SBool.cmp .eq .W64 (.bin .and .W64 minS minS) (.lit 0)).eval env = true := by
        simp only [CondsOk, AllOf, and_true] at hc
        exact hc
      exact of_decide_eq_true (hzero ▸ hc0)
    have hkk : ∀ q ∈ savedRegs ++ [.rsp, .rdi], reg st1.data q = reg m q :=
      fun q hq ↦ reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkeep hq
    have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq_ro hwf hmem
    obtain ⟨hl0, hl1⟩ := one_lanes hm1 hv1 hone
    refine walk_then hp wEmpty (exit_wf hst happ.symm hout hnw hd1).toWFRo
      (by simp [AllOf, Stop.RetOk]) hpc1 (exit_match (hkk .rsp (by simp)) (hkk .rdi (by simp)))
      ⟨fun st' h ↦ ?_, trivial⟩
    obtain ⟨hm', -, hpc'⟩ := h
    obtain ⟨hmem', hsp', hkeep'⟩ := emptyRet
    refine .done _ (final_of_ret hst happ.symm hout hnw (hkk .rdi (by simp))
      (fun q hq ↦ hkk q (List.mem_append_left _ hq)) hd1 hm' hpc' hmem' hsp' hkeep' ?_)
    rw [← eqEvalM_take_min, hn, eqEvalM_zero]
    show F192.toE ⟨lane64 (st1.data.zmms.get512 .mm1) 0, lane64 (st1.data.zmms.get512 .mm1) 1,
      BitVec.ofNat 64 0⟩ = 1
    rw [hl0, hl1]
    exact toE_one
  · -- `n > 0`: the loop's head with no coordinate done, the accumulator `ONE`.
    obtain ⟨hm1, hc, hpc1⟩ := h
    obtain ⟨hv0, hv1, hrax, hrdx1, hr81, hkeep, hmem⟩ := entry12
    have hn : 0 < min r.length x.length := by
      have hc0 : (SBool.cmp .eq .W64 (.bin .and .W64 minS minS) (.lit 0)).eval env = false := by
        simp only [CondsOk, AllOf, and_true] at hc
        exact hc
      have := of_decide_eq_false (hzero ▸ hc0)
      omega
    obtain ⟨hl0, hl1⟩ := one_lanes hm1 hv1 hone
    have hlo : env.load 1 0 8 = BitVec.ofNat 64 (spillWord % 2 ^ 64) := by
      rw [load_eq_wordOf']
      congr 1
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact (wordAt16 hspill).1
    have hhi : env.load 1 8 8 = BitVec.ofNat 64 (spillWord / 2 ^ 64) := by
      rw [load_eq_wordOf']
      congr 1
      exact (wordAt16 hspill).2
    refine loop hp hpre _ 0 st1 rfl hpc1
      ⟨fun q hq ↦ reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkeep hq,
        (hm1.regs _ _ hrax).trans (raxS_eval env hr24 hx24 hr8 hrdx), (hm1.regs _ _ hrdx1).trans rfl,
        hn, hm1.dmem_eq_ro hwf hmem, ?_, ⟨⟨1#64, 0#64, 0#64⟩, ?_, (hm1.regs _ _ hr81).trans rfl,
        toE_one.trans (eqEvalM_zero r x).symm⟩⟩
    · rw [get_xmm, hm1.vregs .mm0 _ hv0 0 (by decide), hm1.vregs .mm0 _ hv0 1 (by decide)]
      show pair (env.load 1 0 8) (env.load 1 8 8) = _
      rw [hlo, hhi, pair_spillWord]
    · rw [get_xmm, hl0, hl1]

end

end ProverX64V3Clmul.Mle.EqEval
