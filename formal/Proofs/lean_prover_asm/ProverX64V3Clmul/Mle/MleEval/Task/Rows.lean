module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.MleEval.Task.Call

/-!
# `mle_eval` with three or more coordinates, on any thread: the rows (x86-64)

`rows_task`: from 35 (`At35`), `malloc(24 R)` and the row loop (`rows_run`), to `L24` (247, `At247`)
with every row's `dot_base` against `packed_eq`'s weights at `buf`, or to `handle_error`. As `rows_c`,
without a dispatch's shared memory in the run.
-/

namespace ProverX64V3Clmul.Mle.MleEval.Task

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime
  ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
  ProverX64V3Clmul.Field.MultilinearMleEval
open ProverX64V3Clmul.Mle.SerialRun
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalTaskPre mleEvalTables)
open ProverX64V3Clmul.KeccakGkr (Frame)
open ProverX64V3Clmul.Mle.FillTab (Born)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

@[expose] public section

/-- **At `L24` (247), every row written**: RSP the frame's base plus `8`; `|point|` in RBX, `L` in R13, `R` in
RCX, the rows' block `buf` in RAX, the result in RDI; the pushes, the entry's return address, the point at `16`,
`R` at `56`, `packed_eq`'s `Vec` at `72` in the frame; the run's state, `buf`'s and `p`'s blocks the only ones
newly live; the rows' values at `buf`. -/
structure At247 [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (table : List K) (point : List E)
    (m0 : MachineData) (σc : RtState) (p buf : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 247)
  rsp : reg st.data .rsp = fb m0 + 8#64
  rbx : reg st.data .rbx = reg m0 .r8
  r13 : reg st.data .r13 = BitVec.ofNat 64 (lowOf (reg m0 .r8).toNat)
  rcx : reg st.data .rcx = BitVec.ofNat 64 (rOf (reg m0 .r8).toNat)
  rax : reg st.data .rax = buf
  rdi : reg st.data .rdi = reg m0 .rdi
  df : st.data.df = false
  push : ∀ j < 6, WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 (112 + 8 * j)) 8
    (reg m0 (FoldLadder.pushedAt j)).toNat
  ret : ∀ j < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)
  w16 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 16) 8 (reg m0 .rcx).toNat
  w56 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 56) 8 (rOf (reg m0 .r8).toNat)
  w72 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 72) 8 (wOf (reg m0 .r8).toNat)
  w80 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 80) 8 p.toNat
  run : Run rt S σ m0 σc st.data
  live : σc.live = (buf, 24 * rOf (reg m0 .r8).toNat) :: (p, 192 * wOf (reg m0 .r8).toNat) :: σ.live
  pBorn : ∀ i < 192 * wOf (reg m0 .r8).toNat, Born σ m0 (p + BitVec.ofNat 64 i)
  bufBorn : ∀ i < 24 * rOf (reg m0 .r8).toNat, Born σ m0 (buf + BitVec.ofNat 64 i)
  rows : ∀ x < rOf (reg m0 .r8).toNat, EAt st.data.dmem (buf + BitVec.ofNat 64 (24 * x)) (rowsFn table point x)

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ σc : RtState} {table : List K} {point : List E}
  {m0 : MachineData} {p : BitVec 64}

/-- **The rows**: from 35, `malloc(24 R)` and the row loop, to `L24` (`At247`) or an allocation failure. -/
theorem rows_task (hp : Placed code k) (hmal : MallocSpec rt Sc) (hS : taskStack Sc ≤ S)
    (hpre : MleEvalTaskPre rt S σ table point m0) {st : MachineState} (H : At35 k rt S σ point m0 σc p st)
    (hn3 : 3 ≤ (reg m0 .r8).toNat) {R : MachineState → Prop} (hR : ∀ st, AtAllocFailure st → R st)
    (cont : ∀ σc' buf st', At247 k rt S σ table point m0 σc' p buf st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  unfold taskStack at hS
  have hpre0 := hpre
  obtain ⟨-, hal, hrt, htab, hlen, hlen2, -, hpl, hle, -, htabs, -⟩ := hpre0
  have g : Geo S m0 := geo hrt.1 (by omega)
  have hS0 := g.hS
  have hR8 := g.hR
  have hR160 := g.hF
  have hfbN := g.fbN
  have hfnw := g.fnw
  have hfbo := g.fbo
  set Rs := (rspOf m0).toNat with hRs
  have hsr : ∀ {q : BitVec 64}, scratchRet m0 S q ↔ Rs - S ≤ q.toNat ∧ q.toNat < Rs + 8 := g.sr
  set n := (reg m0 .r8).toNat with hndef
  set L := lowOf n with hL
  have hL3 : 3 ≤ L := by simp [hL, lowOf]; omega
  have hL10 : L ≤ 10 := Nat.min_le_right _ _
  have hLn : L ≤ n := Nat.min_le_left _ _
  have hn63 : n ≤ 63 := by omega
  obtain ⟨hb1, hb2, hb3⟩ := rows_bits n (by omega) L (by omega) hLn
  have hRP : rOf n * 2 ^ L = 2 ^ n := by rw [rOf, ← pow_add]; congr 1; omega
  have hR1 : 1 ≤ rOf n := Nat.one_le_two_pow
  have h2L : 8 ≤ 2 ^ L := by have := Nat.pow_le_pow_right (n := 2) (by decide) hL3; simpa using this
  have hR8' : rOf n * 8 ≤ 2 ^ n := by rw [← hRP]; exact Nat.mul_le_mul_left _ h2L
  have hRle : rOf n ≤ 2 ^ n := by rw [← hRP]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have h2n : 2 ^ n ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) hn63
  have hR64 : 24 * rOf n < 2 ^ 64 := by
    by_cases h10 : n < 10
    · have h0 : n - L = 0 := by simp [hL, lowOf]; omega
      unfold rOf
      rw [← hL, h0]
      norm_num
    · have hL' : L = 10 := by simp [hL, lowOf]; omega
      have := hRP
      rw [hL', show (2 : Nat) ^ 10 = 1024 by norm_num] at this
      omega
  have hW8 : 2 ^ L = 8 * wOf n := by
    have h8 : 8 ∣ 2 ^ L := by have := pow_dvd_pow 2 hL3; simpa using this
    unfold wOf
    rw [← hL]
    omega
  have hWpos := wOf_pos hn3
  have hlenT : table.length = 2 ^ n := by
    rw [hlen2, ← hpl]
  -- The walk from 35: `R`, `malloc(24 R)`.
  set d := st.data with hd
  have hmIn : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hFm : Mapped d.dmem (fb m0) 168 := fun i hi ↦
    Run.stack_kept H.run hrt _ (g.fsr (FillTab.inRange_add_of_lt hi))
  let env1 : Env := gotEnv m0 d "malloc" (Host.addrOf (k + 48)).toBitVec
  obtain ⟨hwf1, hm1⟩ : env1.WFRo ∧ Match env1 (gotS "malloc") d := env_got g hal hrt H.run H.rsp _ hmIn
  have hr15 : reg d .r15 = BitVec.ofNat 64 (2 ^ n) := by
    rw [H.r15, ← hlenT, ← hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hr13 : reg d .r13 = BitVec.ofNat 64 L := H.r13
  have hrows : rowsS.eval env1 = BitVec.ofNat 64 (rOf n) := by
    show BinOp.apply .shr .W64 (BinOp.apply .and .W64 (reg d .r15) (UnOp.apply .neg .W64
      (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (reg d .r13)))) (reg d .r13) = _
    rw [hr15, hr13, hb1, hb2, hb3]
  obtain ⟨hmC2, hspC2, hdiC2, hbpC2, h14C2, h15C2, hkC2⟩ := c2_out
  refine walk_then hp wC2 hwf1 (by simp [AllOf, Stop.RetOk, env1, gotEnv]) H.pc hm1
    ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  · -- No row: never.
    obtain ⟨-, hc, -⟩ := h
    have hc' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (rowsS.eval env1) (rowsS.eval env1))
      (BitVec.ofNat 64 0) = true := hc.1
    rw [hrows] at hc'
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at hc'
    have := congrArg BitVec.toNat hc'
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega
  obtain ⟨hm2, -, hpc2⟩ := h
  set mc := st1.data with hmcdef
  have hreg2 : ∀ r v, wC2.S1.reg r = some v → reg mc r = v.eval env1 := fun r v hv ↦ hm2.regs r v hv
  have hrspc : rspOf mc = fb m0 := (hreg2 _ _ hspC2).trans fb_zero
  have hcin : ∀ w ∈ wC2.S1.mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ 56 ≤ w.off ∧ w.off + w.n ≤ 64) := by
    rw [hmC2]; decide
  have hs2 : SameOutside d.dmem mc.dmem (fun q ↦ Rs - 160 ≤ q.toNat ∧ q.toNat < Rs - 152 ∨
      Rs - 104 ≤ q.toNat ∧ q.toNat < Rs - 96) := fun q hq ↦
    hm2.get?_mem0_ro hwf1 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
      obtain ⟨hr, hwn⟩ := hcin w hw
      rw [hr] at hb
      simp only [env1, gotEnv, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [hfbN] at h1 h2
      omega)
  have hkc : Kept d.dmem mc.dmem := hm2.kept_ro hwf1
  have C1 : Run rt S σ m0 σc mc := Run.walk H.run hrt hkc hs2 fun q hq ↦ by
    rw [KeccakGkr.scratch_iff hS0]
    omega
  have hrtc : RtPre rt Sc σc mc := Run.rtPre C1 hrt (d := 160) hrspc (by omega)
  have hrdic : (reg mc .rdi).toNat = 24 * rOf n := by
    rw [hreg2 _ _ hdiC2]
    simp only [x24, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hrows]
    have : 24 * rOf n < 2 ^ 64 := by omega
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    omega
  refine call_leaf hpc2 (hmal σc) ⟨hrtc, by rw [hrdic]; omega, hm2.df.trans H.df⟩ fun st3 hpc3 hrsp3 hpost3 ↦ ?_
  obtain ⟨⟨σm, hal3⟩, hdf3⟩ := hpost3
  rw [hrdic] at hal3
  set m3 := st3.data with hm3def
  have Fm : Frame rt σc σm (scratch mc Sc) (fun _ ↦ False) mc m3 := Frame.of_post hal3.1
  have hscc : ∀ {q : BitVec 64}, scratch mc Sc q → scratch m0 S q := fun {q} hq ↦ by
    rw [KeccakGkr.scratch_iff (by rw [hrspc, hfbN]; omega), hrspc, hfbN] at hq
    rw [KeccakGkr.scratch_iff hS0]
    omega
  have hcs : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], calleeSaved q = true := by decide
  have hreg3 : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg m3 q = reg mc q :=
    fun q hq ↦ hal3.1.1.1 q (hcs q hq)
  have hrsp3 : rspOf m3 = fb m0 + 8#64 := by rw [hrsp3, hrspc]
  have hFm3 : Mapped m3.dmem (fb m0) 168 := fun i hi ↦ KeccakGkr.Frame.kept_at Fm (hkc _ (hFm i hi))
    (Run.stack_own C1 hrt (g.fsr (FillTab.inRange_add_of_lt hi))) id
  obtain ⟨hmC3, hspC3, hdiC3, hkC3, hspC3'⟩ := c3_out
  -- The run's state after `malloc`.
  have C2 : Run rt S σ m0 σm m3 := Run.step C1 Fm (fun q hq ↦ .inl (hscc hq)) fun _ h ↦ h.elim
  let env3 : Env := Env.ofMachine m3 [(fb m0, 168)] (fun _ ↦ 0) 0
  obtain ⟨hwf3, hm3⟩ : env3.WFRo ∧ Match env3 callS m3 := env_call g hal (Run.stack_kept C2 hrt) hrsp3 _
  have hr14 : reg m3 .r14 = BitVec.ofNat 64 (2 ^ L) := by
    rw [hreg3 .r14 (by simp), hreg2 _ _ h14C2]
    show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (reg d .r13) = _
    rw [hr13, hb1]
  have hr15' : reg m3 .r15 = BitVec.ofNat 64 (2 ^ n) := by
    rw [hreg3 .r15 (by simp), hreg2 _ _ h15C2]
    show BinOp.apply .and .W64 (reg d .r15) (UnOp.apply .neg .W64
      (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (reg d .r13))) = _
    rw [hr15, hr13, hb1, hb2]
  have h2Ln : 2 ^ L ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hLn
  refine walk_then hp wC3 hwf3 (by simp [AllOf, Stop.RetOk]) hpc3 hm3
    ⟨fun st4 h ↦ ?_, fun st4 h ↦ ?_, fun st4 h ↦ ?_, trivial⟩
  · -- A null result: `handle_error`.
    obtain ⟨hm4, -, hpc4⟩ := h
    exact alloc_at_frame hp g.st wP309 (by simp [allocFailureEntries]) hpc4
      ((hm4.regs _ _ hspC3').trans rfl) (fun i hi ↦ hm4.kept_ro hwf3 _ (hFm3 i hi)) hR
  rotate_left
  · -- `2^L > |table|`: never.
    obtain ⟨-, hc4, -⟩ := h
    simp only [CondsOk, AllOf, and_true] at hc4
    obtain ⟨c2, -⟩ := hc4
    change (decide (reg m3 .r14 < reg m3 .r15) || (reg m3 .r14 == reg m3 .r15)) = false at c2
    rw [hr14, hr15'] at c2
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, BitVec.lt_def,
      BitVec.toNat_ofNat] at c2
    have h1 : 2 ^ L % 2 ^ 64 = 2 ^ L := Nat.mod_eq_of_lt (by omega)
    have h2 : 2 ^ n % 2 ^ 64 = 2 ^ n := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2] at c2
    rcases Nat.lt_or_eq_of_le h2Ln with h | h
    · exact (c2.1 h).elim
    · exact (c2.2 (by rw [h])).elim
  obtain ⟨hm4, hc4, hpc4⟩ := h
  set m4 := st4.data with hm4def
  have hd34 : m4.dmem = m3.dmem := hm4.dmem_eq_ro hwf3 hmC3
  have hreg4 : ∀ r v, wC3.S1.reg r = some v → reg m4 r = v.eval env3 := fun r v hv ↦ hm4.regs r v hv
  have hk4 : ∀ q ∈ [Reg64.rax, .rbx, .rbp, .r12, .r13, .r14, .r15], reg m4 q = reg m3 q := fun q hq ↦
    reg_of_keepsAll hreg4 hkC3 hq
  have C4 : Run rt S σ m0 σm m4 := KeccakGkr.Frame.congr C2 hd34
  -- The reduction's table.
  have hcT := tableWord htabs (l := ".LCPI751_0") (bs := reduceShuffleBytes) (by simp [mleEvalTables])
  rw [bytesVal_reduceShuffle] at hcT
  obtain ⟨hcA, hcO⟩ : FoldLadder.Area S σ m0 (addrOf reduceConst) 16 ∧
      Apart (addrOf reduceConst) 16 (reg m0 .rdi) 24 :=
    areaConst hpre (l := ".LCPI751_0") (bs := reduceShuffleBytes) (by simp [mleEvalTables]) (by decide)
  have hcF : Apart (fb m0) 168 (addrOf reduceConst) 16 := by
    have hap := hcA.2.2.1
    unfold Apart at hap ⊢
    rw [EqTabSer.toNat_sub_of hS0] at hap
    rw [hfbN]
    omega
  have hcM : Mapped m4.dmem (addrOf reduceConst) 16 := fun i hi ↦ by
    rw [hd34]; exact Run.area_kept C2 hcA i hi
  have hFm4 : Mapped m4.dmem (fb m0) 168 := fun i hi ↦ by rw [hd34]; exact hFm3 i hi
  let env4 : Env := { Env.ofMachine m4 [(fb m0, 168), (addrOf reduceConst, 16)] (fun _ ↦ 0) 0 with
    roRegions := [1] }
  have hwf4 : env4.WFRo := by
    refine Env.wf_of_ro ⟨⟨hFm4, hfnw⟩, ⟨hcM, hcA.2.1⟩, trivial⟩
      fun q q' b b' n' n'' hq hne h1 h2 ↦ ?_
    have hq2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env4, Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
    have hq0 : q = 0 := by simp only [env4, List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    subst hq0
    obtain rfl : q' = 1 := by omega
    simp only [env4, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact hcF
  have hm4' : Match env4 c4S m4 := by
    have h0 := match_ofMachine_ro (m := m4) (regions := [(fb m0, 168), (addrOf reduceConst, 16)])
      (vars := fun _ ↦ 0) (ret := 0) (ro := [1]) (sregions := [168, 16]) (known := [(.rsp, .ptr 0 8)])
      (labels := [(reduceConst, 1)]) (bounds := [alignFactAt 0 56 16, alignFact 1 16]) (aliases := [])
      ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial
    · exact h0
    · show reg m4 .rsp = fb m0 + BitVec.ofInt 64 8
      exact (hm4.regs _ _ hspC3).trans rfl
    · simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64]
      exact align_fact g hal
    · simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show ((addrOf reduceConst + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 15).toNat < 1
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and,
        show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      have := hcT.2.1
      simp only [show tableAlign ".LCPI751_0" = 16 by decide] at this
      exact Nat.lt_one_iff.mpr this
  -- `malloc`'s block.
  have hbuf0 : reg m3 .rax ≠ 0 := by
    simp only [CondsOk, AllOf, and_true] at hc4
    have hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval env3 = false :=
      hc4.2
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
      beq_eq_false_iff_ne] at hc
    exact hc
  set buf := reg m3 .rax with hbufdef
  obtain ⟨-, hh, -, hl3⟩ := hal3.2.1.resolve_left fun h ↦ hbuf0 h.1
  have hN : 0 < 24 * rOf n := by omega
  -- The frame's words, from the call of `malloc` on.
  have hstk : ∀ {q : BitVec 64}, Rs - 152 ≤ q.toNat → q.toNat < Rs + 8 → m4.dmem.get? q = mc.dmem.get? q :=
    fun {q} h1 h2 ↦ by
      have hq : scratchRet m0 S q := hsr.mpr ⟨by omega, h2⟩
      rw [hd34]
      refine KeccakGkr.Frame.get_eq Fm (Run.stack_own C1 hrt hq) (fun hs ↦ ?_) id
        (Run.stack_kept C1 hrt _ hq)
      rw [KeccakGkr.scratch_iff (by rw [hrspc, hfbN]; omega), hrspc, hfbN] at hs
      omega
  have fw : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 168 → WordAt mc.dmem (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt m4.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun {o v} h8 h168 hw ↦ hw.of_agree fun i hi ↦ by
    rw [FillDbl.addr_ofNat_add]
    have := hfbo (o + i) (by omega)
    exact hstk (by omega) (by omega)
  have dw : ∀ {o v : Nat}, 8 ≤ o → (o + 8 ≤ 56 ∨ 64 ≤ o) → o + 8 ≤ 168 → WordAt d.dmem (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt m4.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun {o v} h64 hno h168 hw ↦
    fw (by omega) h168 (hw.of_agree fun i hi ↦ by
      rw [FillDbl.addr_ofNat_add]
      refine hs2 _ fun hin ↦ ?_
      have := hfbo (o + i) (by omega)
      omega)
  have hload : ∀ {o v : Nat}, WordAt m4.dmem (fb m0 + BitVec.ofNat 64 o) 8 v →
      env4.load 0 o 8 = BitVec.ofNat 64 v := fun h ↦ EqEval.load_of_wordAt' h
  have w88 := dw (by omega) (by omega) (by omega) H.w88
  have w80 := dw (by omega) (by omega) (by omega) H.w80
  have w72 := dw (by omega) (by omega) (by omega) H.w72
  have w24 := dw (by omega) (by omega) (by omega) H.w24
  have w16 := dw (by omega) (by omega) (by omega) H.w16
  have wpush := fun j (hj : j < 6) ↦ dw (by omega) (by omega) (by omega) (H.push j hj)
  have hfind56 : ∀ t < 8, findWrite 0 (56 + t) wC2.S1.mem = some (rowsS, t) := by rw [hmC2]; decide
  have w56 : WordAt m4.dmem (fb m0 + BitVec.ofNat 64 56) 8 (rOf n) := by
    have := fw (by omega) (by omega)
      (FillDbl.wordAt_of_find (q := 0) (o := 56) hm2 rfl (by omega) hfind56)
    rwa [hrows, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  have wret : ∀ j < 8, m4.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) :=
    fun j hj ↦ by
      have ht : (rspOf m0 + BitVec.ofNat 64 j).toNat = Rs + j := EqTabSer.toNat_add (by omega)
      rw [hstk (by omega) (by omega), ← H.ret j hj]
      exact hs2 _ fun h ↦ by omega
  have hW88 : env4.load 0 88 8 = BitVec.ofNat 64 (wOf n) := hload w88
  have hr14' : reg m4 .r14 = BitVec.ofNat 64 (2 ^ L) := (hk4 .r14 (by simp)).trans hr14
  have hWn : wOf n * 8 = 2 ^ L := by omega
  have hW64 : 64 * wOf n < 2 ^ 64 := by
    have : 2 ^ L ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hL10
    omega
  have hchunks : chunksS.eval env4 = BitVec.ofNat 64 (wOf n) := by
    show (if (!(CmpOp.apply .ult .W64 (BinOp.apply .shr .W64 (reg m4 .r14) (BitVec.ofNat 64 3))
      (env4.load 0 88 8))) = true then env4.load 0 88 8 else
      BinOp.apply .shr .W64 (reg m4 .r14) (BitVec.ofNat 64 3)) = _
    have hsh : BinOp.apply .shr .W64 (BitVec.ofNat 64 (2 ^ L)) (BitVec.ofNat 64 3) =
        BitVec.ofNat 64 (wOf n) := shr3_bits L (by omega)
    rw [hr14', hW88, hsh]
    split <;> rfl
  obtain ⟨hmC4, hcxC4, hdxC4, hsiC4, h8C4, hspC4, hkC4, hv0C4, hspC4'⟩ := c4_out
  refine walk_then hp wC4 hwf4 (by simp [AllOf, Stop.RetOk]) hpc4 hm4'
    ⟨fun st5 h ↦ ?_, fun st5 h ↦ ?_, fun st5 h ↦ ?_, trivial⟩
  · -- `8 |low| ≠ 2^L`: never.
    obtain ⟨-, hc5, -⟩ := h
    simp only [CondsOk, AllOf, and_true] at hc5
    change (!(CmpOp.apply .eq .W64 (reg m4 .r14) (BinOp.apply .mul .W64 (env4.load 0 88 8)
      (BitVec.ofNat 64 8)))) = true at hc5
    rw [hr14', hW88] at hc5
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, Bool.not_eq_true', beq_eq_false_iff_ne] at hc5
    exact (hc5 (by rw [← BitVec.ofNat_mul, hWn])).elim
  · -- No chunk: never.
    obtain ⟨-, hc5, -⟩ := h
    simp only [CondsOk, AllOf, and_true] at hc5
    have c1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (chunksS.eval env4) (chunksS.eval env4))
      (BitVec.ofNat 64 0) = true := hc5.1
    rw [hchunks] at c1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at c1
    have := congrArg BitVec.toNat c1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega
  obtain ⟨hm5, -, hpc5⟩ := h
  set m5 := st5.data with hm5def
  have hd45 : m5.dmem = m4.dmem := hm5.dmem_eq_ro hwf4 hmC4
  have hreg5 : ∀ r v, wC4.S2.reg r = some v → reg m5 r = v.eval env4 := fun r v hv ↦ hm5.regs r v hv
  have hk5 : ∀ q ∈ [Reg64.rax, .rbx, .rdi, .rbp, .r12, .r13, .r14, .r15], reg m5 q = reg m4 q :=
    fun q hq ↦ reg_of_keepsAll hreg5 hkC4 hq
  -- The regions of the entry the loop reads.
  have hnO : NoWrap (reg m0 .rdi) 24 := (areaOut hpre).2.1
  obtain ⟨hTA, hTO⟩ := areaTable hpre
  have hcW4 : WordAt m4.dmem (addrOf reduceConst) 16 mleConstWord :=
    hcT.1.of_agree (Run.agree C4 hrt hnO hcA hcO)
  have hxc := ProverX64V3Clmul.Pool.GPowers.wordAt16 hcW4
  have hpLive : (p, 192 * wOf n) ∈ σc.live := by rw [H.live]; exact List.mem_cons_self
  have hlaC : LiveApart σc mc.dmem := C1.2.2.1
  have hpM := hlaC.2.2 _ hpLive
  have hlaM : LiveApart σm m3.dmem := C2.2.2.1
  have hpMm := hlaM.2.2 _ (show (p, 192 * wOf n) ∈ σm.live by rw [hl3]; exact List.mem_cons_of_mem _ hpLive)
  have hnT : table.length = rOf n * 2 ^ L := by rw [hlenT, hRP]
  set Xr : RowCtx := ⟨buf, reg m0 .rsi, p, rOf n, 2 ^ L, wOf n⟩ with hXr
  have hrpre : RowPre Xr m5 := {
    rax := by rw [hk5 .rax (by simp), hk4 .rax (by simp)]
    rdx := by
      rw [hreg5 _ _ hdxC4]
      show BinOp.apply .shl .W64 (chunksS.eval env4) (BitVec.ofNat 64 6) = _
      rw [hchunks]
      exact shl6_bits _ (by
        have : 2 ^ L ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hL10
        omega)
    rsi := by
      rw [hreg5 _ _ hsiC4]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 160) (env4.load 0 80 8) = _
      rw [hload w80]
      simp only [BinOp.apply, low_W64, ext_W64, EqEval.ofNat_toNat_eq]
      exact BitVec.add_comm _ _
    r8 := by
      rw [hreg5 _ _ h8C4]
      show BinOp.apply .mul .W64 (reg m4 .r14) (BitVec.ofNat 64 8) = _
      rw [hr14']
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, Nat.mul_comm]
    r14 := (hk5 .r14 (by simp)).trans hr14'
    hP := hWn.symm.trans (Nat.mul_comm _ _)
    hW := hWpos
    bufM := fun i hi ↦ by rw [hd45, hd34]; exact hh.1 i hi
    bufNW := hh.2.1
    wpM := fun i hi ↦ by rw [hd45, hd34]; exact hpMm.1 i hi
    wpNW := hpMm.2.1
    tpM := fun i hi ↦ by
      rw [hd45, hd34]
      exact Run.area_kept C2 hTA i (by rw [hnT]; simp only [Xr] at hi; omega)
    tpNW := by have := hTA.2.1; unfold NoWrap at *; simp only [Xr]; rw [hnT] at this; omega
    bufWp := apart_handed (n := 192 * wOf n) hh hN (by omega) hpM.1 (hlaC.1 _ hpLive)
    bufTp := by
      have := apart_handed hh hN (show 0 < 8 * table.length by omega)
        (Run.area_kept C1 hTA)
        fun j hj ↦ FillTab.Frame.not_own C1 (hTA.1 j hj) (hTA.2.2.2.2 j hj) id
      simp only [Xr]
      rwa [hnT] at this }
  have hdf5 : m5.df = false := hm5.df.trans (hm4.df.trans hdf3)
  have hx0 : m5.zmms.get (AvxReg.xmm .mm0) = ProverAsm.FieldE.gSpill := by
    rw [FoldLadder.xmm_of_vreg hm5 hv0C4]
    show ProverAsm.FieldE.pair (env4.load 1 0 8) (env4.load 1 8 8) = _
    rw [EqEval.load_eq_wordOf', EqEval.load_eq_wordOf']
    show ProverAsm.FieldE.pair (BitVec.ofNat 64 (wordOf m4.dmem (addrOf reduceConst + BitVec.ofNat 64 0) 8))
      (BitVec.ofNat 64 (wordOf m4.dmem (addrOf reduceConst + BitVec.ofNat 64 8) 8)) = _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hxc.1,
      show BitVec.ofNat 64 8 = 8#64 from rfl, hxc.2, FoldLadder.pair_constWord]
  have hkd : ∀ q ∈ [Reg64.rbx, .r12, .r13], reg mc q = reg d q := fun q hq ↦ reg_of_keepsAll hreg2 hkC2 hq
  have hr12m : reg m5 .r12 = reg m0 .rsi := by
    rw [hk5 .r12 (by simp), hk4 .r12 (by simp), hreg3 .r12 (by simp), hkd .r12 (by simp), H.r12]
  refine Eventually.bind (rows_run hp hrpre (rOf n) 0 st5 (by simp [Xr])
    ⟨hpc5, ⟨fun _ _ ↦ rfl, hx0, hdf5, fun _ h ↦ h, fun _ _ ↦ rfl⟩, hreg5 _ _ hcxC4,
      by rw [hr12m]; simp [Xr], by rw [hk5 .r15 (by simp), hk4 .r15 (by simp), hr15']; simp [Xr, hRP],
      show 0 < rOf n by omega, fun x hx ↦ absurd hx (Nat.not_lt_zero _)⟩) fun st6 A ↦ ?_
  set m6 := st6.data with hm6def
  have hbufB : ∀ i < 24 * rOf n, Born σ m0 (buf + BitVec.ofNat 64 i) := fun i hi ↦
    Run.born C1 (by
      rcases (hh.2.2 i hi).1 with h | h | h
      · exact .inl h
      · exact .inr h
      · exact h.elim)
  have hFbuf : Apart (fb m0) 168 buf (24 * rOf n) :=
    apart_born (by omega) hN hfnw (fun i hi ↦ stack_not_born hrt (g.fsr (FillTab.inRange_add_of_lt hi))) hbufB
  have f6 : ∀ {o v : Nat}, o + 8 ≤ 168 → WordAt m4.dmem (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt m6.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun {o v} ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [A.base.same _ fun hin ↦ ?_, hd45]
    have hb := hh.2.1
    unfold Apart at hFbuf
    unfold NoWrap at hb
    rw [Runtime.inRange_iff hb, FillDbl.addr_ofNat_add, hfbo (o + i) (by omega)] at hin
    omega
  -- The run's state after the rows.
  have C5 : Run rt S σ m0 σm m5 := KeccakGkr.Frame.congr C4 hd45
  have F6 : Frame rt σm σm (InRange buf (24 * rOf n)) (fun _ ↦ False) m5 m6 :=
    EqTab.frame_of_rtAt (EqTab.rtAt_of_frame C5) A.base.kept A.base.same
      (fun q hq ↦ by obtain ⟨j, hj, rfl⟩ := EqTabSer.eq_add_of_inRange hq; exact (hh.2.2 j hj).2.1)
      fun l hl i hi hq ↦ (EqTab.rtAt_of_frame C5).2.2.2.1 (buf, 24 * rOf n)
        (by rw [hl3]; exact List.mem_cons_self) l hl i hi hq
  have C6 : Run rt S σ m0 σm m6 := Run.step C5 F6
    (fun q hq ↦ by
      obtain ⟨j, hj, rfl⟩ := EqTabSer.eq_add_of_inRange hq
      exact .inr (.inr (hbufB j hj))) fun _ h ↦ h.elim
  -- The weights and the table at the loop's entry.
  have hpw : ∀ i < 192 * wOf n, m5.dmem.get? (p + BitVec.ofNat 64 i) = d.dmem.get? (p + BitVec.ofNat 64 i) :=
    fun i hi ↦ by
      have hoff : ¬ scratchRet m0 S (p + BitVec.ofNat 64 i) := fun hs ↦ stack_not_born hrt hs (H.pBorn i hi)
      rw [hd45, hd34, KeccakGkr.Frame.get_eq Fm (hlaC.1 _ hpLive i hi)
        (fun hs ↦ hoff (FillTab.scratchRet_of_scratch (hscc hs))) id (hpM.1 i hi)]
      exact hs2 _ fun h ↦ by
        simp only at h
        rcases h with h | h <;> exact hoff (hsr.mpr ⟨by omega, by omega⟩)
  have hwts : weightsAt m5.dmem p (wOf n) = ProverAsm.Mle.packedEq 0 (point.take L) :=
    (weightsAt_congr hpw).trans H.wts
  have htw : ∀ i < 2 ^ n, word64 m5.dmem (reg m0 .rsi + BitVec.ofNat 64 (8 * i)) =
      ((padA table point.length).getD i 0).lane.toBitVec := fun i hi ↦ by
    rw [← hpl, padA_getD _ _ _ hi]
    have hw := (ksAt_word htab (i := i) (by omega)).of_agree (d' := m5.dmem) fun t ht ↦ by
      rw [hd45, FillDbl.addr_ofNat_add]
      exact Run.agree C4 hrt hnO hTA hTO _ (by omega)
    show BitVec.ofNat 64 (wordOf _ _ 8) = _
    rw [hw.2]
    exact EqEval.ofNat_toNat_eq _
  have hreg6 : ∀ r ∈ [Reg64.rax, .rbx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r13, .r14], reg m6 r = reg m5 r :=
    A.base.regs
  have hld24 : env3.load 0 24 8 = reg m0 .rdi := by
    rw [EqEval.load_of_wordAt' (env := env3) (r := 0) (show WordAt m3.dmem (fb m0 + BitVec.ofNat 64 24) 8 _
      from hd34 ▸ w24), EqEval.ofNat_toNat_eq]
  refine cont σm buf st6 {
    pc := A.pc
    rsp := by
      rw [hreg6 .rsp (by simp), hreg5 _ _ hspC4]
      show fb m0 + BitVec.ofInt 64 8 = _
      rfl
    rbx := by rw [hreg6 .rbx (by simp), hk5 .rbx (by simp), hk4 .rbx (by simp), hreg3 .rbx (by simp),
      hkd .rbx (by simp), H.rbx]
    r13 := by rw [hreg6 .r13 (by simp), hk5 .r13 (by simp), hk4 .r13 (by simp), hreg3 .r13 (by simp),
      hkd .r13 (by simp), H.r13]
    rcx := A.rcx
    rax := (hreg6 .rax (by simp)).trans hrpre.rax
    rdi := by rw [hreg6 .rdi (by simp), hk5 .rdi (by simp), hreg4 _ _ hdiC3]; exact hld24
    df := A.base.df
    push := fun j hj ↦ f6 (by omega) (wpush j hj)
    ret := fun j hj ↦ by
      rw [← ProverX64V3Clmul.Calib.frame_add 160 j, A.base.same _ fun hin ↦ ?_, hd45,
        ProverX64V3Clmul.Calib.frame_add 160 j]
      · exact wret j hj
      have hb := hh.2.1
      unfold Apart at hFbuf
      unfold NoWrap at hb
      rw [Runtime.inRange_iff hb, hfbo (160 + j) (by omega)] at hin
      omega
    w16 := f6 (by omega) w16
    w56 := f6 (by omega) w56
    w72 := f6 (by omega) w72
    w80 := f6 (by omega) w80
    run := C6
    live := by rw [hl3, H.live]
    pBorn := H.pBorn
    bufBorn := hbufB
    rows := fun x hx ↦ by
      have hr := A.rows x hx
      rw [rowVal_eq (tab := fun i ↦ (padA table point.length).getD i 0) hwts fun c hc q hq ↦ ?_] at hr
      · have e : lowOf point.length = L := by rw [← hpl]
        unfold rowsFn
        rw [e]
        exact hr
      · simp only [Xr]
        apply htw
        have : x + 1 ≤ rOf n := hx
        have : (x + 1) * 2 ^ L ≤ rOf n * 2 ^ L := Nat.mul_le_mul_right _ this
        rw [Nat.succ_mul] at this
        omega }

end

end ProverX64V3Clmul.Mle.MleEval.Task
