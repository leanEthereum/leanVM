module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueHeadWalks
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueZero
import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Away

/-!
# `AtInstance::value`'s dispatch: the head (x86-64)

- `valueHead`: `fold_reduce`'s site's head walk (`HeadCode`): fewer than two tasks (`cN`, the task
  count at code `128`) or threads (`cT`, `TOPOLOGY`'s two counts) to the inline path;
- `head_at`: from the tags zeroed (`c1394`, `P1394`) to the head (`1406`), `AtHead` with
  `tasksM c` tasks, away from `c1394` with the run's blocks and the buffer;
- `value_head`: on to the inline path (`AtInl`) or `POOL`'s test (`AtPool`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverX64V3Clmul.KeccakGkr.WitnessProve
open ProverX64V3Clmul.Runtime (wordAt_untouched untouched)

/-! ## The head's walk -/

public section

variable [Kraken.Labels]

/-- Fewer than two tasks (`1413`). -/
@[expose] def cNv : SBool := .cmp .ult .W64 (.load 0 144 8) (.lit 2)

/-- Fewer than two threads (`1416`–`1418`). -/
@[expose] def cTv : SBool := .cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 2)

theorem cNv_eval (env : Env) (n : Nat) (hn : n < 2 ^ 64)
    (h : valueSite.nS.eval env = BitVec.ofNat 64 n) : cNv.eval env = decide (n < 2) := by
  have h' : env.load 0 144 8 = BitVec.ofNat 64 n := h
  simp only [cNv, SBool.eval, Sym.eval, CmpOp.apply, low_W64, h', BitVec.ult,
    toNat_ofNat_lt hn, toNat_ofNat_lt (show 2 < 2 ^ 64 by decide)]

theorem cTv_eval (env : Env) (perf eff : Nat) (hp : env.load 2 0 8 = BitVec.ofNat 64 perf)
    (he : env.load 2 8 8 = BitVec.ofNat 64 eff) :
    cTv.eval env = decide ((eff + perf) % 2 ^ 64 < 2) := by
  simp only [cTv, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hp, he,
    BitVec.ult, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
  rfl

/-- **`fold_reduce`'s head walk.** -/
@[expose] def valueHead : HeadCode WitnessProve.code valueSite [] where
  jt := jt
  cuts := headCuts
  sIT := 2385
  sTopo := 2415
  pool := 1420
  cN := cNv
  cT := cTv
  s0 := wHead.S0
  s1 := wHead.S1
  s2 := wHead.S2
  s3 := wHead.S3
  s4 := wHead.S3
  wH := wHead
  cN_eval := cNv_eval
  cT_eval := cTv_eval
  ok := ⟨wHead_ok.1, wHead_ok.2, wHead_ok.2⟩

end

/-! ## To the head -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **What the head holds** of `c1394` at `st`, at the head's data `d`: `P1394`, RBX `TOPOLOGY`'s
second count, the head words of the dispatch's end (`headWord`). -/
structure HeadV (k : Nat) (c : Call) (g : Nat → BitVec 64) (st : MachineState) (d : MachineData) :
    Prop where
  p : P1394 c g d
  rbx : reg d .rbx = g 128
  words : ∀ w ∈ c1529.words, headWord w = true →
    WordAt d.dmem (c.base + BitVec.ofNat 64 w.off) 8 (w.v.eval (c1394.envAt k g st.data)).toNat

/-- **From the tags zeroed to the head** (`1406`): `AtHead` with `tasksM c` tasks, away from
`c1394` since `st`, the walk's writes in the frame, the run's blocks and the buffer; `HeadV`. -/
theorem head_at (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1394 (P1394 c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ lines σc,
      AtHead valueSite k c c1394 (P1394 c) g st (InLim (c1394.envAt k g st.data) lim0) lines
        ((g 131, 128 * c.X.T) :: blk1239 c g) σc (tasksM c) st' ∧
      WordAt st'.data.dmem (c.base + BitVec.ofNat 64 48) 8 c.X.it.toNat ∧ HeadV k c g st st'.data) st := by
  obtain ⟨rsp, r14, wl, wmu, u144, u48⟩ := w1394_ok
  obtain ⟨k144, k48⟩ := c1394_words
  obtain ⟨hB, hT0⟩ := hA.p
  have hb0 := region0 hA rfl
  refine At2.walk hp hA w1394 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf wl
  have hB1 := hB.keepStack he hk hs (fun p hp ↦ lim0_stack he hb0 hp) (mu_walk he hA rfl hm wmu)
    (hm.df.trans hB.k.df)
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hB1.run
  -- A word of the frame the walk does not write.
  have hword : ∀ {o : Nat} {v : Sym}, (⟨0, o, 8, v⟩ : Write) ∈ c1394.words → o + 8 ≤ 2016 →
      untouched 0 o 8 w1394.S0.mem = true →
      WordAt st1.data.dmem (c.base + BitVec.ofNat 64 o) 8 (v.eval (c1394.envAt k g st.data)).toNat :=
    fun {o v} hw ho hu ↦ wordAt_untouched hm hb0 ho hu (by
      refine wordAt_of_bytesAt' (fun i hi ↦ ?_) (v.eval _).isLt
      simp only [List.length_map, List.length_range] at hi
      have := hA.m.known _ hw i hi
      rw [Env.base_eq hb0] at this
      simp only at this
      rw [add_add_ofNat, this, List.getElem_map, List.getElem_range])
  have hnc : WordAt st1.data.dmem (c.base + BitVec.ofNat 64 144) 8 (tasksM c) := by
    have := hword k144 (by decide) u144
    rwa [show (Sym.var 123).eval (c1394.envAt k g st.data) = g 123 from rfl, hB.tasks,
      toNat_ofNat_lt (tasksM_lt he)] at this
  have hit : WordAt st1.data.dmem (c.base + BitVec.ofNat 64 48) 8 c.X.it.toNat := by
    have := hword k48 (by decide) u48
    rwa [show (Sym.var 112).eval (c1394.envAt k g st.data) = g 112 from rfl, hB.tls.1] at this
  -- The head's facts: the tags kept (the walk writes only the frame), the words.
  have hT1 : Tags0 st1.data.dmem (g 131) c.X.T := hT0.keep hs fun t ht i hi hx ↦ by
    have hin : InRange (g 131) (128 * c.X.T) (g 131 + BitVec.ofNat 64 (128 * t) + BitVec.ofNat 64 i) := by
      rw [add_add_ofNat]; exact inRange_of_lt _ (by have := hB.T57; omega)
    exact he.block_not_stack hr List.mem_cons_self hin (lim0_stack he hb0 hx)
  have hwd : ∀ w ∈ c1529.words, headWord w = true →
      WordAt st1.data.dmem (c.base + BitVec.ofNat 64 w.off) 8
        (w.v.eval (c1394.envAt k g st.data)).toNat := by
    intro w hw hh
    obtain ⟨r, o, n, v⟩ := w
    simp only [headWord, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, h16⟩, ho⟩, -⟩, -⟩, -⟩, (⟨hmem, hu⟩ | hwr)⟩ := hh
    · exact hword hmem ho hu
    · have hb := hm.bytesAt_write hb0 ho (ProverX64V3Clmul.Runtime.wroteAt_get hwr)
      refine wordAt_of_bytesAt' (fun i hi ↦ ?_) (v.eval _).isLt
      simp only [List.length_map, List.length_range] at hi
      exact hb i (by simp [hi])
  have hV : HeadV k c g st st1.data :=
    ⟨⟨hB1, hT1⟩, hm.regs .rbx _ w1394_rbx, hwd⟩
  refine ⟨lines, σc, ⟨hpc, ?_, ?_, ?_, tasksM_lt he, ⟨hA, hk, fun p hp ↦ hs p fun h ↦ hp (.inl h),
    fun p hp ↦ .inl ?_, hr, hm.df.trans hB.k.df⟩, fun r hr ↦ (by cases hr), .inr hit⟩, hit, hV⟩
  · rw [show rspOf st1.data = _ from hm.regs .rsp _ rsp]
    show (c1394.envAt k g st.data).base 0 + BitVec.ofInt 64 16 = _
    rw [Env.base_eq hb0]
    rfl
  · exact (hm.regs .r14 _ r14).trans hB.tls.1
  · show (DispSite.headEnv c st1.data).load 0 144 8 = _
    exact ProverX64V3Clmul.Trace.eval_load hnc
  · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hp
    simp only [lim0, List.mem_singleton] at hq
    subst hq
    rw [hb0] at hb
    cases hb
    obtain ⟨h1', h2', h3', h4', hn', hS'⟩ := he.rsp_toNat
    simp only at h1 h2
    rw [inRange_iff (by omega)]
    omega

/-- **The head**: from the tags zeroed (`c1394`), the inline path (`AtInl`) or `POOL`'s test
(`AtPool`), the head's data at `1406` the dispatch's `d0`. -/
theorem value_head (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1394 (P1394 c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ lines σc d0,
      AtHead valueSite k c c1394 (P1394 c) g st (InLim (c1394.envAt k g st.data) lim0) lines
        ((g 131, 128 * c.X.T) :: blk1239 c g) σc (tasksM c) ⟨d0, Host.addrOf (k + 1406)⟩ ∧
      (AtInl valueSite k c [] d0 st' ∨ AtPool valueHead k c (tasksM c) d0 st')) st :=
  (head_at hp he hA).bind fun st1 ⟨lines, σc, h, _, _⟩ ↦ by
    obtain ⟨d0, pc⟩ := st1
    have hpc : pc = Host.addrOf (k + 1406) := h.pc
    subst hpc
    exact (head_step valueHead hp he h).mono fun _ h' ↦ ⟨lines, σc, d0, h, h'⟩

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.value_head

end ProverX64V3Clmul.KeccakGkr.Prove
