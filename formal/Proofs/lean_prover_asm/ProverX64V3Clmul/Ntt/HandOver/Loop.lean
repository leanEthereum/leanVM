module

public import ProverX64V3Clmul.Ntt.HandOver.Call
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import Elf.X64.Sym.Cfg.Div

/-!
# `hand_over`'s task loop: the tasks

`task_step`: from the head of task `t`, the chunk's test (`0`: the panic), the division (`step_div`,
32-bit when the window's words and the chunk are below `2^32`, else 64-bit), then the sink's call
(`call_step`). `loop`: the tasks from `t` to the claim's last, by the tasks left, to the loop's exit.
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters

public section

theorem nS_eval [Kraken.Labels] {env : Env} {q : Nat} (h0 : env.vars 0 = BitVec.ofNat 64 q)
    (h1 : env.vars 1 = BitVec.ofNat 64 0) : nS.eval env = BitVec.ofNat 64 q := by
  show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (env.vars 0) (BitVec.ofNat 64 18446744073709551615))
    (if (SBool.cmp .ult .W64 (.var 1) (.lit 1)).eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  have hc : (SBool.cmp .ult .W64 (.var 1) (.lit 1)).eval env = true := by
    show CmpOp.apply .ult .W64 (env.vars 1) (BitVec.ofNat 64 1) = true
    rw [h1]; decide
  rw [hc, h0]
  simp only [↓reduceIte, BinOp.apply, low_W64, ext_W64]
  have e : ∀ y : BitVec 64, y - BitVec.ofNat 64 18446744073709551615 - BitVec.ofNat 64 1 = y := by
    intro y; bv_omega
  exact e _

section
variable [Host] {x : Ctx} {code : List Directive} {k : Nat}

namespace Ctx.Ok
variable (h : x.Ok)
include h

/-- The chunk's test. -/
theorem zeroC_eval {d : MachineData} (hkp : ∀ p, x.Keep p → d.dmem.get? p = x.m0.dmem.get? p) :
    zeroC.eval (x.headEnv k d) = decide (x.chunk = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((x.headEnv k d).load 2 8 8) ((x.headEnv k d).load 2 8 8))
    (BitVec.ofNat 64 0) = _
  rw [(h.head_loads (k := k) hkp).2.2.2.1]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  exact ProverX64V3Clmul.Calib.eq_ofNat h.chunk_lt (by decide)

/-- The 32-bit division's test: the window's words and the chunk below `2^32`. -/
theorem smallC_eval {d : MachineData} (hkp : ∀ p, x.Keep p → d.dmem.get? p = x.m0.dmem.get? p)
    (hs : smallC.eval (x.headEnv k d) = true) : x.len < 2 ^ 32 ∧ x.chunk < 2 ^ 32 := by
  obtain ⟨-, -, -, lc, ll, -⟩ := h.head_loads (k := k) hkp
  change CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64
    ((x.headEnv k d).load 2 16 8) ((x.headEnv k d).load 2 8 8)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true at hs
  rw [lc, ll] at hs
  have hsh : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, hsh, beq_iff_eq] at hs
  have := congrArg BitVec.toNat hs
  have hl := h.len_lt
  have hc := h.chunk_lt
  change ((BitVec.ofNat 64 x.len ||| BitVec.ofNat 64 x.chunk) >>> 32).toNat = (0#64).toNat at this
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hl, Nat.shiftRight_eq_div_pow] at this
  have h1 : x.len ≤ x.len ||| x.chunk := Nat.left_le_or
  have h2 : x.chunk ≤ x.len ||| x.chunk := by rw [Nat.or_comm]; exact Nat.left_le_or
  simp at this
  omega

/-- The task is one of the chunks: the division's count of them is past it. -/
theorem inC_eval {G : BitVec 64 → Prop} {σ : RtState} {t : Nat} {d : MachineData} (hd : Head x G σ t d)
    (hc0 : x.chunk ≠ 0) : x.L.inC.eval (x.headEnv k d) = true := by
  have hq : (x.headEnv k d).vars 0 = BitVec.ofNat 64 (x.held / 2 ^ x.lr) := by
    show x.divVars 0 = _; simp only [Ctx.divVars, ↓reduceIte, h.div_eq hc0]
  have hr : (x.headEnv k d).vars 1 = BitVec.ofNat 64 0 := by
    show x.divVars 1 = _; simp only [Ctx.divVars, Nat.one_ne_zero, ↓reduceIte, h.mod_eq]
  have h1 := hd.hi; have h2 := h.stop_le; have h3 := Nat.div_le_self x.held (2 ^ x.lr); have h4 := h.fh
  show CmpOp.apply .ult .W64 ((x.headEnv k d).regs x.L.cR) (nS.eval (x.headEnv k d)) = true
  rw [nS_eval hq hr, show (x.headEnv k d).regs x.L.cR = BitVec.ofNat 64 t from hd.rc,
    ProverX64V3Clmul.Calib.ult_ofNat (by omega) (by omega)]
  simp only [decide_eq_true_eq]
  omega

end Ctx.Ok

/-- **From the division on**: the walk to the sink's call (`divOk`), then the call. -/
theorem after_div (h : x.Ok) (C : HoCode code x.L) (hp : Placed code k) {G : BitVec 64 → Prop}
    {σ : RtState} {t : Nat} {d : MachineData} (hd : Head x G σ t d) (hR : x.ReadyE t) (hc0 : x.chunk ≠ 0)
    {i : Nat} {lv : List Leaf} {S0 : SState} (hw : run code C.jt C.cuts i S0 = some lv)
    (hok : x.L.divOk lv = true)
    {st : MachineState} (hm : Match (x.headEnv k d) S0 st.data) (hpc : st.pc = Host.addrOf (k + i)) :
    Eventually (step1 Host.exe) (Out x k t) st := by
  have hwf := h.headEnv_wf (k := k) hd.acc.kept
  have hlv : ∀ lf ∈ lv, lf.stop = .callAt (.load 7 0 8) x.L.ret ∧
      ((x.L.inLeaf lf.conds = true ∧ x.L.callOk lf.S = true) ∨ x.L.outLeaf lf.conds = true) := fun lf hlf ↦ by
    have := List.all_eq_true.mp hok lf hlf
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
    exact this
  refine walk_cases hp hw hwf (fun lf hlf ↦ by rw [(hlv lf hlf).1]; rfl) hpc hm fun lf hlf st' ⟨hm', hc', hpc'⟩ ↦ ?_
  obtain ⟨hs, hk | hk⟩ := hlv lf hlf
  · rw [hs] at hpc'
    exact call_step h C hp hd hR hc0 hk.2 hm' hpc'
  · have h1 : x.L.inC.eval (x.headEnv k d) = false := by
      unfold HoSite.outLeaf at hk
      simp only [Bool.or_eq_true] at hk
      exact cond_false hc' hk
    rw [h.inC_eval hd hc0] at h1
    cases h1

/-- **A task**, from its head. -/
theorem task_step (h : x.Ok) (C : HoCode code x.L) (hp : Placed code k) {G : BitVec 64 → Prop}
    {σ : RtState} {t : Nat} {st : MachineState} (hd : Head x G σ t st.data)
    (hpc : st.pc = Host.addrOf (k + x.L.head)) (hR : x.ReadyE t) :
    Eventually (step1 Host.exe) (Out x k t) st := by
  have hwf := h.headEnv_wf (k := k) hd.acc.kept
  have hm := h.match_head (k := k) hd
  obtain ⟨-, -, -, lc, ll, -⟩ := h.head_loads (k := k) hd.keep
  have hz := h.zeroC_eval (k := k) hd.keep
  have hokH := C.okH
  simp only [headOk, Bool.and_eq_true, beq_iff_eq] at hokH
  obtain ⟨⟨⟨⟨⟨⟨hrspP, hax32⟩, hr832⟩, hdx32⟩, hax64⟩, hr864⟩, hdx64⟩ := hokH
  have hFn := h.frNw; have h8 := h.fsz8
  refine walk_then hp C.wH hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm ⟨?_, ?_, ?_, trivial⟩
  · -- The chunk `0`: the panic.
    intro st1 ⟨hm1, hc1, hpc1⟩
    have hk1 : KeptOff (RtMem x.σ0 x.T x.lines x.m0.dmem) x.m0.dmem st1.data.dmem := fun p hn hp' ↦
      hm1.kept_ro hwf p (hd.acc.kept p hn hp')
    have hwf4 : (x.stEnv k st1.data).WF :=
      Env.wf_of ⟨⟨fun i hi ↦ hk1 _ (h.frSafe i hi).not_rtMem (h.frSafe i hi).2.2.1, by unfold NoWrap; omega⟩, trivial⟩
        (List.pairwise_singleton _ _)
    have hm4 : Match (x.stEnv k st1.data) x.L.retS st1.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hm1.regs _ _ hrspP).trans rfl, trivial⟩ trivial trivial trivial
    refine walk_cases hp C.wP hwf4.toWFRo (fun lf hlf ↦ ?_) hpc1 hm4 fun lf hlf st' ⟨_, _, hpc'⟩ ↦ ?_
    · have := List.all_eq_true.mp C.okP lf hlf
      revert this
      cases lf.stop with
      | call l i =>
        intro this
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
        show (x.stEnv k st1.data).ret = _
        rw [this.2]
        rfl
      | _ => intro this; cases this
    · have := List.all_eq_true.mp C.okP lf hlf
      revert this hpc'
      cases lf.stop with
      | call l i =>
        intro hpc' this
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
        exact .done _ (.inl ⟨l, this.1, hpc'.1⟩)
      | _ => intro _ this; cases this
  · -- The 32-bit division.
    intro ⟨m1, pc1⟩ ⟨hm1, hc1, hpc1⟩
    change pc1 = _ at hpc1
    subst hpc1
    have hs := h.smallC_eval (k := k) hd.keep hc1.1
    have hc0 : x.chunk ≠ 0 := by
      have h1 : zeroC.eval (x.headEnv k st.data) = false := hc1.2.1
      rw [hz] at h1; simpa using h1
    have hl32 := hs.1
    have hc32 := hs.2
    have hr8 : m1.regs.get64 .r8 = BitVec.ofNat 64 x.chunk := (hm1.regs _ _ hr832).trans lc
    have hax : m1.regs.get64 .rax = UnOp.apply .trunc .W32 (BitVec.ofNat 64 x.len) :=
      (hm1.regs _ _ hax32).trans (by show UnOp.apply .trunc .W32 ((x.headEnv k st.data).load 2 16 8) = _; rw [ll])
    have hlow : ∀ v, v < 2 ^ 32 → (low .W32 (BitVec.ofNat 64 v)).toNat = v := fun v hv ↦ by
      rw [toNat_low, BitVec.toNat_ofNat]; simp only [Width.bits]; omega
    have hlowt : (low .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 x.len))).toNat = x.len := by
      simp only [UnOp.apply]; rw [toNat_low, toNat_ext, toNat_low, BitVec.toNat_ofNat]; simp only [Width.bits]; omega
    refine Eventually.bind (step_div (i := 0) (j := 1) (Or.inl rfl)
      (NativeRustcX64.Sym.Cfg.placed_infix hp C.c32) hm1
      (by rw [hm1.regs _ _ hdx32]; rfl) (by
        rw [hr8]; intro h0; have := congrArg BitVec.toNat h0; rw [hlow _ hc32] at this; exact hc0 this)
      (by
        show x.divVars 0 = _
        simp only [Ctx.divVars, ↓reduceIte]
        rw [udivW, hax, hr8, hlowt, hlow _ hc32])
      (by
        show x.divVars 1 = _
        simp only [Ctx.divVars, Nat.one_ne_zero, ↓reduceIte]
        rw [umodW, hax, hr8, hlowt, hlow _ hc32])) fun st2 ⟨hpc2, hm2⟩ ↦ ?_
    exact after_div h C hp hd hR hc0 C.w32 C.ok32 hm2 hpc2
  · -- The 64-bit division.
    intro ⟨m1, pc1⟩ ⟨hm1, hc1, hpc1⟩
    change pc1 = _ at hpc1
    subst hpc1
    have hc0 : x.chunk ≠ 0 := by
      have h1 : zeroC.eval (x.headEnv k st.data) = false := hc1.2.1
      rw [hz] at h1; simpa using h1
    have hr8 : m1.regs.get64 .r8 = BitVec.ofNat 64 x.chunk := (hm1.regs _ _ hr864).trans lc
    have hax : m1.regs.get64 .rax = BitVec.ofNat 64 x.len := (hm1.regs _ _ hax64).trans ll
    have hl := h.len_lt
    have hc := h.chunk_lt
    refine Eventually.bind (step_div (i := 0) (j := 1) (Or.inr rfl)
      (NativeRustcX64.Sym.Cfg.placed_infix hp C.c64) hm1
      (by rw [hm1.regs _ _ hdx64]; rfl) (by
        rw [hr8, low_W64]; intro h0; have := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at this; exact hc0 this)
      (by
        show x.divVars 0 = _
        simp only [Ctx.divVars, ↓reduceIte]
        rw [udivW, hax, hr8, low_W64, low_W64, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hc])
      (by
        show x.divVars 1 = _
        simp only [Ctx.divVars, Nat.one_ne_zero, ↓reduceIte]
        rw [umodW, hax, hr8, low_W64, low_W64, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hc])) fun st2 ⟨hpc2, hm2⟩ ↦ ?_
    exact after_div h C hp hd hR hc0 C.w64 C.ok64 hm2 hpc2

/-- **The task loop**, by the tasks left: from the head of task `t` to the loop's exit or a stop
entry. -/
theorem loop (h : x.Ok) (C : HoCode code x.L) (hp : Placed code k) :
    ∀ n t (G : BitVec 64 → Prop) (σ : RtState) (st : MachineState), x.c.stop - t ≤ n → Head x G σ t st.data →
      st.pc = Host.addrOf (k + x.L.head) → x.ReadyE t →
      Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
        (st'.pc = Host.addrOf (k + x.L.exit) ∧ Exit x st'.data)) st
  | 0, _, _, _, _, hn, hd, _, _ => absurd hd.hi (by omega)
  | n + 1, t, _, _, st, hn, hd, hpc, hR =>
    (task_step h C hp hd hpc hR).bind fun st' h' ↦ by
      rcases h' with hs | ⟨hpc', G', σ', hd'⟩ | hf
      · exact .done _ (.inl hs)
      · exact loop h C hp n (t + 1) G' σ' st' (by omega) hd' hpc' (h.readyE_succ hd.lo hd.hi hR)
      · exact .done _ (.inr hf)


/-- A byte of a live block holds no byte of the runtime's GOT slots. -/
theorem gotApart_live {rt : Runtime} {σ : RtState} {d : DataMem} (hrt : RtAt rt σ d) {b : BitVec 64 × Nat}
    (hb : b ∈ σ.live) {p : BitVec 64} (hp : InRange b.1 b.2 p) : GotApart p 1 :=
  ProverX64V3Clmul.Runtime.GotApart.mono (hrt.2.2.2.1 b hb) fun q hq ↦ by rw [inRange_one.mp hq]; exact hp

/-- **What the loop did**, from what its exit keeps (`Exit.acc`, `Exit.keep`): memory the calls'
effects up to `Same` but for `Stk` and the memory the runtime could change outside the blocks it
handed out and still live; the runtime stepped (`RtStep`, the workers' scratches kept); the job's
heap in place (`JobHeap`); its blocks the start's or new (`HeapOld`'s shape); each block live and new since the
start in the heap or a line (`NewLiveIn` with the heap as `extra`), and the start's heap kept. -/
theorem Ctx.Ok.exit_post (h : x.Ok) {G : BitVec 64 → Prop} {σ : RtState} {mm : MachineData}
    (acc : Acc x.rt x.Stk x.σ0 x.T x.lines x.lines x.m0 x.j x.J x.H G σ mm.dmem (x.E x.c.stop))
    (hkeep : ∀ p, x.Keep p → mm.dmem.get? p = x.m0.dmem.get? p) :
    (∃ d, x.j.Same d (x.E x.c.stop) ∧ SameOutside d mm.dmem (fun p ↦ x.Stk p ∨
      (RtMem x.σ0 x.T x.lines x.m0.dmem p ∧ ¬ NewLive x.σ0 σ x.T x.lines x.lines p))) ∧
    RtStep x.rt x.T x.tbs x.off x.σ0 x.lines σ x.lines x.m0 mm ∧
    JobHeap σ x.T x.tbs x.off x.lines x.H mm.dmem ∧
    (∀ b ∈ x.H mm.dmem, b ∈ x.H x.m0.dmem ∨ b ∉ x.σ0.live) ∧
    NewLiveIn x.σ0 σ x.T x.lines x.lines (x.H mm.dmem) ∧ ∀ b ∈ x.H x.m0.dmem, b ∈ x.H mm.dmem := by
  obtain ⟨d, hd, ho⟩ := acc.rel
  have hk : KeptOff (RtMem x.σ0 x.T x.lines x.m0.dmem) x.m0.dmem mm.dmem := acc.kept
  have hso : SameOutside x.m0.dmem mm.dmem (fun p ↦ ¬ x.Keep p) := fun p hp' ↦ hkeep p (not_not.mp hp')
  refine ⟨⟨d, hd, fun p hp' ↦ ho p fun hg ↦ hp' (acc.sub p hg)⟩,
    ⟨acc.rtAt, fun i hi ↦ ⟨?_, fun hpos ↦ acc.linesLive i hi hpos, (h.tls i hi).2.2.1,
      fun p hp' ↦ ⟨acc.safe_not_own (h.cell_safe hi hp'), ((h.tls i hi).2.2.2.1 p hp').2⟩, acc.tls_rest h.tls hi⟩,
      fun i hi _ hp' ↦ .inr (.inr ⟨i, hi, hp'⟩), acc.keeps, acc.own, acc.newMem, acc.threads⟩,
    fun b hb ↦ ⟨acc.heapLive b hb, fun p hin ↦ ⟨(live_not_rtMem acc.rtAt (acc.heapLive b hb) hin).1,
      gotApart_live acc.rtAt (acc.heapLive b hb) hin, fun i hi hsc ↦ ?_⟩⟩,
    fun b hb ↦ (acc.heapOld b hb).elim .inl fun h' ↦ h'.elim .inr fun ⟨i, hi, he, hne⟩ ↦ absurd he (hne i hi),
    fun b hb hn ↦ hn.elim (acc.newInH b hb) .inr, acc.heapMono⟩
  · exact (h.tls i hi).1.of_inScratch (fun p hp' hm ↦ by
      -- The cell is none of the runtime's memory; the line is live, so mapped.
      rcases hp' with hc | hl
      · exact hk p (h.cell_safe hi hc).not_rtMem hm
      · have hpos : 0 < (x.lines i).2 := by
          rcases Nat.eq_zero_or_pos (x.lines i).2 with h0 | h0
          · exfalso; unfold InRange lineBlock at hl; simp [h0] at hl
          · exact h0
        exact (live_not_rtMem acc.rtAt (acc.linesLive i hi hpos) hl).2) hso fun j hj _ hn ↦
      hn (.inr ⟨i, hi, inRange_add' hj⟩)
  · rcases acc.heapOld b hb with hbm | hbs | ⟨j, hj, he, hne⟩
    · exact ((h.heap b hbm).2 p hin).2.2 i hi hsc
    · rcases hsc with hc | hl'
      · exact acc.safe_not_heap (h.cell_safe hi hc) b hb hin
      · have hpos : 0 < (x.lines i).2 := by
          rcases Nat.eq_zero_or_pos (x.lines i).2 with h0 | h0
          · exfalso; unfold InRange lineBlock at hl'; simp [h0] at hl'
          · exact h0
        have hli := acc.linesLive i hi hpos
        have hl0 := (h.tls i hi).2.1 hpos
        have hla := acc.rtAt.2.1
        have hbl := acc.heapLive b hb
        have hne : b ≠ lineBlock (x.lines i) := fun he ↦ hbs (he ▸ hl0)
        exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (hla.2.2 _ hbl).2.1 (hla.2.2 _ hli).2.1
          (ProverX64V3Clmul.KeccakGkr.apart_of_pairwise hla.2.1 hbl hli hne) hin hl'
    · exact absurd he (hne j hj)

end

end

end ProverX64V3Clmul.Ntt.HandOver
