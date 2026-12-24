module

public import ProverX64V3Clmul.Ntt.Deep.DeferLines
public meta import ProverX64V3Clmul.Ntt.Deep.Walks

/-!
# `DeepPass::in_place`'s closure: a deferred task's `run_layers`

- `Ok.line_rtMem`: a byte of worker `0`'s line is memory the runtime could change at the claim's start and no block
  handed out since covers; `Ok.line_heap`: no block of the claim's heap holds it.
- `Ok.runF_line`: a call that writes only worker `0`'s line and its stack keeps the borrowed claim.
- `Ok.layersPreD`: `run_layers`' precondition at the deferred call: the line's words the buffer, the task's words the
  source (not null, `hwin`).
- `c157_c180`: the deferred call, to `c180`, the line then holding the task's rows.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.DeepDeepPassClosure0
open ProverX64V3Clmul.Ntt (ScratchF)
open ProverX64V3Clmul.Ntt.HandOver (Acc acc_stack inRange_add' inRange_one inRange_base load_usize add_ofNat_zero
  ofNat_toNat' live_not_rtMem getElem?_flatMap_toBytes byte_of_wordOf GotApart.ne Safe)
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)
open LeanVM.Parameters (K)

set_option Elab.async false

@[expose] public section

/-- The `n` words from `a` in `d`, as `K`s. -/
def wordsKs (d : DataMem) (a : BitVec 64) (n : Nat) : List K :=
  (List.range n).map fun i ↦ K.ofLane (UInt64.ofNat (wordOf d (a + BitVec.ofNat 64 (8 * i)) 8))

namespace DCtx

variable (x : DCtx)

/-- `run_layers`' arguments at the deferred call: the line's words (at `a`, in `d`) the buffer, task `t`'s words in
the effects the source. -/
def rlArgsD (d : DataMem) (a : BitVec 64) (t : Nat) : RunLayersArgs :=
  ⟨x.p.logD, x.p.logD, a, wordsKs d a x.chunk, some (x.taddr t, x.taskKs (x.E t) t), x.p.numNtts, x.p.deepStart,
    x.p.logD - x.lt, x.k0 + t, none⟩

/-- **After the deferred `run_layers`** (`c180`): the line (ghost `52`) holds the task's rows. -/
def P180 [Kraken.Labels] (t : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d ↦ x.PD t g ∧ ∃ G σ l len, x.RunF (x.E t) G σ l (2 ^ 64 - 1) len d ∧
    KsAt d.dmem l.1 (x.rows (x.E t) t) ∧ x.chunk ≤ 8 * len ∧ g 52 = l.1

end DCtx

end

public section

theorem length_wordsKs (d : DataMem) (a : BitVec 64) (n : Nat) : (wordsKs d a n).length = n := by
  simp [wordsKs]

/-- **Mapped words are `K`s.** -/
theorem ksAt_wordsKs {d : DataMem} {a : BitVec 64} {n : Nat} (hnw : NoWrap a (8 * n)) (hm : Mapped d a (8 * n)) :
    KsAt d a (wordsKs d a n) := by
  refine ⟨by rw [length_wordsKs]; exact hnw, fun b hb ↦ ?_⟩
  have hb2 : b < 8 * n := by
    rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, length_wordsKs] at hb; exact hb
  obtain ⟨y, u, hu, rfl⟩ : ∃ y u, u < 8 ∧ b = 8 * y + u :=
    ⟨b / 8, b % 8, Nat.mod_lt _ (by decide), (Nat.div_add_mod b 8).symm⟩
  have hy : y < n := by omega
  rw [← List.getElem?_eq_getElem, getElem?_flatMap_toBytes _ y u (by rw [length_wordsKs]; exact hy) hu]
  simp only [wordsKs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hy, Option.map_some,
    Option.getD_some]
  have e : a + BitVec.ofNat 64 (8 * y + u) = a + BitVec.ofNat 64 (8 * y) + BitVec.ofNat 64 u := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  rw [e]
  exact byte_of_wordOf (fun v hv ↦ by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact hm _ (by omega)) hu

/-- **Rows written as words at `a`**: rows `r < R`, lanes `l < N` as words `r · N + l`. -/
theorem ksAt_of_rowsAt {d : DataMem} {a : BitVec 64} {R N : Nat} (hN : 0 < N) {xs : List K}
    (hxs : xs.length = R * N) (hnw : NoWrap a (8 * (R * N)))
    (h : ∀ r < R, ∀ l < N, BytesAt d (Commit.off a (8 * (r * N + l))) (xs.getD (r * N + l) 0).toBytes) :
    KsAt d a xs := by
  refine ⟨by rw [hxs]; exact hnw, fun b hb ↦ ?_⟩
  have hb2 : b < 8 * (R * N) := by
    rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, hxs] at hb; exact hb
  obtain ⟨y, u, hu, rfl⟩ : ∃ y u, u < 8 ∧ b = 8 * y + u :=
    ⟨b / 8, b % 8, Nat.mod_lt _ (by decide), (Nat.div_add_mod b 8).symm⟩
  have hy : y < R * N := by omega
  have hr : y / N < R := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hy)
  have hl : y % N < N := Nat.mod_lt _ hN
  have ey : y / N * N + y % N = y := Nat.div_add_mod' y _
  have hbl := h _ hr _ hl
  rw [ey] at hbl
  have hu' : u < (xs.getD y 0).toBytes.length := by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]; omega
  rw [← List.getElem?_eq_getElem, getElem?_flatMap_toBytes _ y u (by rw [hxs]; exact hy) hu,
    List.getElem?_eq_getElem hu', ← hbl u hu']
  unfold Commit.off
  rw [NativeRustcX64.Sym.addr_add]

namespace DCtx

variable {x : DCtx} [Host] {k : Nat}

section
variable (hx : x.Ok) {Em : DataMem} {G : BitVec 64 → Prop} {σ : RtState} {l : BitVec 64 × Nat} {f len : Nat}
  {d : MachineData}
include hx

/-- **A byte of worker `0`'s line**: memory the runtime could change at the claim's start that no block handed out
since covers; the line live. -/
theorem Ok.line_rtMem (h : x.RunF Em G σ l f len d) {p : BitVec 64} (hp : InRange (lineBlock l).1 (lineBlock l).2 p) :
    RtMem x.σ0 x.T x.lines x.m0.dmem p ∧ ¬ NewLive x.σ0 σ x.T x.lines (Function.update x.lines 0 l) p ∧
      lineBlock l ∈ σ.live := by
  have acc := h.acc
  have hT := hx.T_pos
  have hL0 : Function.update x.lines 0 l 0 = l := by simp
  have hlive : lineBlock l ∈ σ.live := by
    have := acc.linesLive 0 hT (by rw [hL0]; exact line_pos hp)
    rwa [hL0] at this
  refine ⟨?_, ?_, hlive⟩
  · by_cases he : lineBlock l = lineBlock (x.lines 0)
    · exact .inr (.inr ⟨0, hT, by rw [← he]; exact hp⟩)
    · have hn0 : lineBlock l ∉ x.σ0.live := fun h0 ↦ he (by
        have := acc.linesNew 0 hT (by rw [hL0]; exact h0)
        rwa [hL0] at this)
      exact acc.newMem _ hlive hn0 p hp
  · rintro ⟨b, hb, -, hne, hin⟩
    by_cases hbe : b = lineBlock l
    · exact hne 0 hT (by rw [hL0]; exact hbe)
    · exact live_apart acc.rtAt hb hlive hbe hin hp

/-- **No block of the claim's heap holds a byte of worker `0`'s line.** -/
theorem Ok.line_heap (h : x.RunF Em G σ l f len d) {p : BitVec 64} (hp : InRange (lineBlock l).1 (lineBlock l).2 p) :
    ∀ b ∈ x.H d.dmem, ¬ InRange b.1 b.2 p := by
  intro b hb hin
  have acc := h.acc
  obtain ⟨hrm, -, hlive⟩ := hx.line_rtMem h hp
  rcases acc.heapOld b hb with h1 | h1 | ⟨j, hj, -, hne⟩
  · obtain ⟨hb0, hoff⟩ := hx.heap.1 b h1
    obtain ⟨hno, hmap⟩ := live_not_rtMem hx.rtAt hb0 hin
    rcases hrm with h2 | h2 | ⟨i, hi, h2⟩
    · exact hno h2
    · exact ProverX64V3Clmul.Ntt.HandOver.some_none hmap h2
    · exact (hoff p hin).2.2 i hi (.inr h2)
  · exact h.lineHeap b hb h1 p hin hp
  · exact live_apart acc.rtAt (acc.heapLive b hb) hlive (fun e ↦ hne 0 hx.T_pos (by simpa using e)) hin hp

end

/-- **A call that writes only worker `0`'s line and its stack** (`n'` bytes below the entry's RSP) keeps the borrowed
claim, those bytes now unstated. -/
theorem Ok.runF_line (hx : x.Ok) {Em : DataMem} {G : BitVec 64 → Prop} {σ : RtState} {l : BitVec 64 × Nat}
    {f len : Nat} {d1 d2 : MachineData} (h : x.RunF Em G σ l f len d1) {n' Sc' nb : Nat}
    (hrsp : rspOf d1 = rspOf x.m0 - BitVec.ofNat 64 n') (hn : Sc' + n' ≤ x.S)
    (hline : ∀ p, InRange l.1 nb p → InRange (lineBlock l).1 (lineBlock l).2 p)
    (hs : SameOutside d1.dmem d2.dmem fun p ↦ InRange l.1 nb p ∨ scratch d1 Sc' p) (hk : Kept d1.dmem d2.dmem)
    (hdf : d2.df = false) :
    x.RunF Em (fun p ↦ G p ∨ (InRange l.1 nb p ∨ scratch d1 Sc' p)) σ l f len d2 := by
  have acc := h.acc
  have hT := hx.T_pos
  have hstk : ∀ p, scratch d1 Sc' p → scratch x.m0 x.S p := fun p hp ↦ (hx.callee_stk hrsp hn hp).1
  have hWJ : ∀ p, (InRange l.1 nb p ∨ scratch d1 Sc' p) → ¬ x.Jx p := fun p hw hj ↦ hw.elim
    (fun hl ↦ hx.jx_rtMem hj (hx.line_rtMem h (hline p hl)).1)
    fun hsc ↦ hx.stackJ p (hx.scratch_ret (hstk p hsc)) (jx_jb hj)
  have hWH : ∀ p, (InRange l.1 nb p ∨ scratch d1 Sc' p) → ∀ b ∈ x.H d1.dmem, ¬ InRange b.1 b.2 p :=
    fun p hw b hb hin ↦ hw.elim (fun hl ↦ hx.line_heap h (hline p hl) b hb hin)
      fun hsc ↦ acc.safe_not_heap (hx.stack_safe (hx.scratch_ret (hstk p hsc))) b hb hin
  have hH : x.H d2.dmem = x.H d1.dmem := (hx.heapReads d1.dmem d2.dmem fun p hp ↦ (hs p fun hw ↦
    hp.elim (hWJ p hw) fun ⟨b, hb, hin⟩ ↦ hWH p hw b hb hin).symm).symm
  have hmap : ∀ p, (InRange l.1 nb p ∨ scratch d1 Sc' p) → (d1.dmem.get? p).isSome := fun p hw ↦ hw.elim
    (fun hl ↦ (live_not_rtMem acc.rtAt (hx.line_rtMem h (hline p hl)).2.2 (hline p hl)).2)
    fun hsc ↦ acc.kept _ (hx.stack_safe (hx.scratch_ret (hstk p hsc))).2.2.1
  have hrt : RtAt x.rt σ d2.dmem := ProverX64V3Clmul.Ntt.HandOver.RtAt.frame acc.rtAt hk hs
    (fun p hw ↦ hw.elim (fun hl ↦ (live_not_rtMem acc.rtAt (hx.line_rtMem h (hline p hl)).2.2 (hline p hl)).1)
      fun hsc ↦ acc.safe_not_own (hx.stack_safe (hx.scratch_ret (hstk p hsc))))
    (fun p hw ↦ hw.elim (fun hl ↦ gotApart_live acc.rtAt (hx.line_rtMem h (hline p hl)).2.2 (hline p hl))
      fun hsc ↦ hx.stk_got (.inl (hstk p hsc)))
  refine ⟨acc_rt0 acc hrt rfl (fun p ho ↦ .inl ho) hk hs hH (fun p hw ↦ hw.elim
      (fun hl ↦ .inr ⟨(hx.line_rtMem h (hline p hl)).1, (hx.line_rtMem h (hline p hl)).2.1⟩)
      fun hsc ↦ .inl (.inl (hstk p hsc))) hWJ hWH
      (fun p _ hn ↦ by
        by_cases hw : InRange l.1 nb p ∨ scratch d1 Sc' p
        · exact absurd (hmap p hw) (by rw [Option.isNone_iff_eq_none.mp hn]; decide)
        · rw [hs p hw]; exact hn),
    h.scr.of_sameOutside hk hs fun i hi hw ↦ ?_, fun i hi ↦ ?_,
    (h.wr.trans hs).mono fun p hp ↦ hp.elim id fun hw ↦ ?_, hdf,
    fun b hb ↦ h.lineHeap b (hH ▸ hb), fun hl ↦ (h.lineOld hl).imp_right fun hb ↦ hH ▸ hb⟩
  · have hc : InRange x.cell0 scratchCellBytes (x.cell0 + BitVec.ofNat 64 i) := inRange_add' hi
    rcases hw with hl | hsc
    · exact (hx.cell_safe hT hc).not_rtMem (hx.line_rtMem h (hline _ hl)).1
    · exact (hx.offRt _ (.inr (hx.scratch_ret (hstk _ hsc)))).2.2 0 hT (.inl hc)
  · have hwin := win_mem (x := x) (inRange_add' hi)
    rw [hs _ fun hw ↦ hw.elim (fun hl ↦ (hx.jb_safe hwin).not_rtMem (hx.line_rtMem h (hline _ hl)).1)
      fun hsc ↦ hx.stackJ _ (hx.scratch_ret (hstk _ hsc)) (.inl hwin)]
    exact h.win i hi
  · rcases hw with hl | hsc
    · exact .inr (.inr (.inr (.inr (hx.line_rtMem h (hline p hl)).1)))
    · exact .inl (.inl (hstk p hsc))

/-- **`run_layers`' precondition at the deferred call** (`c157`'s leaf): RSP the frame's base, the line's words the
buffer, task `t`'s words the source (not null: the window is not, `hw0`), the stack words the walk set. -/
theorem Ok.layersPreD (hx : x.Ok)
    (htal : ∀ t ∈ runLayersTables, (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0)
    (hlogD : 1 ≤ x.p.logD) (hw0 : x.w ≠ 0) {t : Nat} (htk : t < x.held / 2 ^ x.lt) (hR : x.ReadyE t)
    {G : BitVec 64 → Prop} {σ : RtState} {l : BitVec 64 × Nat} {len : Nat} {d : MachineData}
    (h : x.RunF (x.E t) G σ l (2 ^ 64 - 1) len d) (hcl : x.chunk ≤ 8 * len) (hrsp : rspOf d = x.fb)
    (hrdi : reg d .rdi = x.ntt) (hrsi : reg d .rsi = l.1) (hrdx : reg d .rdx = BitVec.ofNat 64 x.chunk)
    (hrcx : reg d .rcx = x.taddr t) (hr8 : reg d .r8 = BitVec.ofNat 64 x.chunk)
    (hr9 : reg d .r9 = BitVec.ofNat 64 x.p.logD)
    (hw1 : wordOf d.dmem (x.fb + BitVec.ofNat 64 8) 8 = x.p.numNtts)
    (hw2 : wordOf d.dmem (x.fb + BitVec.ofNat 64 16) 8 = x.p.deepStart)
    (hw3 : wordOf d.dmem (x.fb + BitVec.ofNat 64 24) 8 = x.p.logD - x.lt)
    (hw4 : wordOf d.dmem (x.fb + BitVec.ofNat 64 32) 8 = x.k0 + t)
    (hw5 : wordOf d.dmem (x.fb + BitVec.ofNat 64 40) 8 = 0) :
    RunLayersPre x.Sr (x.rlArgsD d.dmem l.1 t) d := by
  have hS := hx.S_le; have hrl := hx.rsp_lt; have hsr := hx.sr; have hfb := hx.fb_toNat; have h16 := hx.rsp16
  have hlg := hx.logD; have hge := hx.ltGe; have hle' := hx.ltLe; have hds := hx.dsLe
  have acc := h.acc
  have hE := hx.runF_E h
  obtain ⟨hta, hle⟩ := hx.taddr_toNat htk
  have hch : 2 ^ x.lt * x.p.numNtts = x.chunk := by unfold chunk; rw [Nat.mul_comm]
  have hlen : (wordsKs d.dmem l.1 x.chunk).length = x.chunk := length_wordsKs _ _ _
  have hlenT : (x.taskKs (x.E t) t).length = x.chunk := by rw [length_taskKs, hch]
  have hD : x.p.logD - (x.p.logD - x.lt) = x.lt := by omega
  have hcpos : 0 < x.chunk := Nat.mul_pos hx.nPos (Nat.two_pow_pos _)
  -- the line: its first `8 · chunk` bytes, worker `0`'s, memory the runtime could change at the start
  have hlenl : len ≤ l.2 := h.scr.2.2.2.1.2
  have hnwl : NoWrap l.1 (lineBytes * l.2) := h.scr.2.2.2.2.2.2.1
  have hmapl : Mapped d.dmem l.1 (lineBytes * l.2) := h.scr.2.2.2.2.2.2.2.1
  have h64 : 8 * x.chunk ≤ lineBytes * l.2 := by unfold lineBytes; omega
  have hlb : ∀ i < 8 * x.chunk, InRange (lineBlock l).1 (lineBlock l).2 (l.1 + BitVec.ofNat 64 i) := fun i hi ↦
    inRange_add' (show i < lineBytes * l.2 by omega)
  have hrmL : ∀ i < 8 * x.chunk, RtMem x.σ0 x.T x.lines x.m0.dmem (l.1 + BitVec.ofNat 64 i) := fun i hi ↦
    (hx.line_rtMem h (hlb i hi)).1
  have hnwL : NoWrap l.1 (8 * x.chunk) := by unfold NoWrap at hnwl ⊢; omega
  -- the call's stack and return address are the claim's
  have hb0 : (x.fb - BitVec.ofNat 64 x.Sr).toNat = (rspOf x.m0).toNat - 208 - x.Sr := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hfb]
  have hstk : ∀ p, scratchRet d x.Sr p → scratchRet x.m0 x.S p := fun p hp ↦ by
    unfold scratchRet at hp
    rw [hrsp, ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb0] at hp
    rw [hx.scratchRet_iff]
    omega
  have off : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → 0 < n → (∀ i < n, ¬ scratchRet x.m0 x.S (a + BitVec.ofNat 64 i)) →
      OffStack d x.Sr a n := fun hnw hn hns ↦
    ⟨hnw, apart_of_ne hn (by omega) fun i hi j hj e ↦ hns i hi (e ▸ hstk _ (inRange_add' hj))⟩
  have hline_stk : ∀ i < 8 * x.chunk, ¬ scratchRet x.m0 x.S (l.1 + BitVec.ofNat 64 i) := fun i hi hs ↦
    (hx.stack_safe hs).not_rtMem (hrmL i hi)
  -- task `t`'s words: the window's
  have htw : ∀ i < 8 * x.chunk, InRange x.w (8 * x.len) (x.taddr t + BitVec.ofNat 64 i) := fun i hi ↦
    (hx.task_win htk (inRange_add' hi)).1
  have hwin_stk : ∀ i < 8 * x.chunk, ¬ scratchRet x.m0 x.S (x.taddr t + BitVec.ofNat 64 i) := fun i hi hs ↦
    hx.stackJ _ hs (.inl (win_mem (htw i hi)))
  -- a byte of the job's regions (`Safe`) is none of the line's
  have hsafeL : ∀ {q : BitVec 64}, Safe x.σ0 x.T x.lines x.m0 x.Jx x.H q → ∀ i < 8 * x.chunk,
      q ≠ l.1 + BitVec.ofNat 64 i := fun hq i hi e ↦ hq.not_rtMem (e ▸ hrmL i hi)
  have hstackOk : StackOk d x.Sr :=
    ⟨by rw [hrsp]; omega, by rw [hrsp]; omega, fun j hj ↦ acc.kept _ (hx.stack_safe (hstk _ (inRange_add' hj))).2.2.1⟩
  have hrtpre : RtPre x.rt x.Sr σ d :=
    ⟨hstackOk, acc.rtAt.1, acc.rtAt.2.1, fun p hp ↦ acc.safe_not_own (hx.stack_safe (hstk p hp)), acc.rtAt.2.2,
      fun l hl i hi hp ↦ (hx.offRt _ (.inr (hstk _ hp))).2.1 l hl i hi (inRange_one.mpr rfl)⟩
  have hframe : ∀ i < 216, (x.m0.dmem.get? (x.fb + BitVec.ofNat 64 i)).isSome := fun i hi ↦
    (hx.stack_safe (hx.frameByte hi).2).2.2.1
  unfold RunLayersPre
  dsimp only [rlArgsD]
  rw [hlen, hlenT]
  refine ⟨h.df, by rw [hrsp, hfb]; omega, hstackOk, fun tb htb ↦ ?_, fun tb htb ↦ ?_, ?_, ?_, hrsi,
    by rw [hrdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
    ksAt_wordsKs hnwL (fun i hi ↦ hmapl i (by omega)),
    off hnwL (by omega) hline_stk, by rw [hD, hch], hx.nPos,
    ⟨hrcx, hx.taddr_ne hw0 htk, by rw [hr8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], rfl,
      hx.ksAt_task h.win hR.2.2.2.1 htk, off (by unfold NoWrap; omega) (by omega) hwin_stk,
      apart_of_ne (by omega) (by omega) fun i hi j hj e ↦ hsafeL (hx.jb_safe (win_mem (htw i hi))) j hj e⟩,
    by rw [hr9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], ?_, ?_, ?_, ?_, ?_, ?_,
    by show (rspOf d).toNat + (8 + 48) ≤ 2 ^ 64; rw [hrsp]; omega, ?_, by omega, hds, le_rfl, hlg, hx.sub_lt htk⟩
  · -- the tables
    have hrs : ((Kraken.label! tb.1).toBitVec, tb.2.length) ∈ x.rs := by
      unfold DArgs.rs
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
      unfold tableRegions
      exact List.mem_map.mpr ⟨tb, runLayersTables_sub htb, rfl⟩
    have hby : BytesAt d.dmem (Kraken.label! tb.1).toBitVec tb.2 := hE.2.2.2.1 tb (runLayersTables_sub htb)
    have hpos : 0 < tb.2.length := (show ∀ tb ∈ runLayersTables, 0 < tb.2.length by decide) tb htb
    exact ⟨⟨hby, htal tb htb⟩, fun i hi ↦ by rw [hby i hi]; rfl, hx.nw _ (List.mem_append_left _ hrs),
      (off (hx.nw _ (List.mem_append_left _ hrs)) hpos fun i hi ↦ hx.rs_stack ⟨_, hrs, inRange_add' hi⟩).2⟩
  · -- the tables apart from the line
    have hrs : ((Kraken.label! tb.1).toBitVec, tb.2.length) ∈ x.rs := by
      unfold DArgs.rs
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
      unfold tableRegions
      exact List.mem_map.mpr ⟨tb, runLayersTables_sub htb, rfl⟩
    have hpos : 0 < tb.2.length := (show ∀ tb ∈ runLayersTables, 0 < tb.2.length by decide) tb htb
    exact apart_of_ne (by omega) hpos fun i hi j hj e ↦
      hsafeL (hx.jb_safe ⟨_, List.mem_append_left _ hrs, inRange_add' hj⟩) i hi e.symm
  · -- `memcpy`'s GOT slot
    show GotAt d x.Sr [(l.1, 8 * x.chunk), (x.taddr t, 8 * (x.taskKs (x.E t) t).length)] ["memcpy"]
    rw [hlenT]
    refine (hrtpre.gotAt (syms := ["memcpy"]) (List.singleton_sublist.mpr (by decide))
      (areas := [(l.1, 8 * x.chunk), (x.taddr t, 8 * x.chunk)]) ?_).1
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · refine ⟨hnwL, by omega, fun l' hl i hi hin ↦ ?_⟩
      obtain ⟨e, hj⟩ := inRange_base hin
      exact GotApart.ne (gotApart_live acc.rtAt (hx.line_rtMem h (hlb _ hj)).2.2 (hlb _ hj)) l' hl i hi (by rw [e])
    · refine ⟨by unfold NoWrap; rw [hta]; omega, by omega, fun l' hl i hi hin ↦ ?_⟩
      obtain ⟨e, hj⟩ := inRange_base hin
      exact GotApart.ne (hx.offRt _ (.inl (.inl (win_mem (htw _ hj))))).2.1 l' hl i hi (by rw [e])
  · -- the table
    refine ⟨x.ev, x.tb, ?_⟩
    rw [hrdi]
    have hmem : ∀ r ∈ nttRegions x.ntt x.ev x.tb x.p.logD, r ∈ x.rs := fun r hr ↦ by
      unfold DArgs.rs
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ hr))))
    have hpos : ∀ r ∈ nttRegions x.ntt x.ev x.tb x.p.logD, 0 < r.2 := by
      intro r hr
      simp only [nttRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
      obtain ⟨n, hn⟩ : ∃ n, x.p.logD = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hlogD).symm⟩
      rcases hr with rfl | rfl | rfl
      · exact Nat.succ_pos 47
      · show 0 < 8 * (nttEvals x.p.logD).length
        rw [hn]
        simp only [nttEvals, List.range_succ_eq_map, List.flatMap_cons, List.length_append, evalRow, List.length_map,
          List.length_range]
        omega
      · show 0 < tableBytes * x.p.logD
        unfold tableBytes; omega
    refine ⟨hE.2.2.1, fun r hr ↦ off (hx.nw _ (List.mem_append_left _ (hmem r hr))) (hpos r hr) fun i hi ↦
      hx.rs_stack ⟨r, hmem r hr, inRange_add' hi⟩, fun r hr ↦ apart_of_ne (hpos r hr) (by omega)
      fun i hi j hj e ↦ hsafeL (hx.jb_safe ⟨r, List.mem_append_left _ (hmem r hr), inRange_add' hi⟩) j hj e⟩
  · show wordOf d.dmem (rspOf d + BitVec.ofNat 64 (8 * 1)) 8 = _; rw [hrsp]; exact hw1
  · show wordOf d.dmem (rspOf d + BitVec.ofNat 64 (8 * 2)) 8 = _; rw [hrsp]; exact hw2
  · show wordOf d.dmem (rspOf d + BitVec.ofNat 64 (8 * 3)) 8 = _; rw [hrsp]; exact hw3
  · show wordOf d.dmem (rspOf d + BitVec.ofNat 64 (8 * 4)) 8 = _; rw [hrsp]; exact hw4
  · show wordOf d.dmem (rspOf d + BitVec.ofNat 64 (8 * 5)) 8 = _; rw [hrsp]; exact hw5
  · -- the stack arguments: the frame's words `8` to `56`
    intro i hi
    have hi' : i < 48 := hi
    show (d.dmem.get? (rspOf d + BitVec.ofNat 64 8 + BitVec.ofNat 64 i)).isSome
    rw [hrsp, NativeRustcX64.Sym.addr_add]
    exact acc.kept _ (hframe _ (by omega))
  · -- apart from the line
    refine apart_of_ne (Nat.succ_pos 47) (by omega) fun i hi j hj e ↦ hline_stk j hj ?_
    have hi' : i < 48 := hi
    rw [← e]
    show scratchRet x.m0 x.S (rspOf d + BitVec.ofNat 64 8 + BitVec.ofNat 64 i)
    rw [hrsp, NativeRustcX64.Sym.addr_add]
    exact (hx.frameByte (by omega)).2

/-- **The deferred `run_layers` call** (`c157`), to `c180` or a stop: its precondition (`layersPreD`), the line then
holding task `t`'s rows (`runLayersAt_task`), the claim borrowed with the line's bytes unstated (`runF_line`). -/
theorem c157_c180 (hp : Placed code k) (hx : x.Ok) (hrl : RunLayersSpecD x.Sr)
    (htal : ∀ t ∈ runLayersTables, (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0)
    (hlogD : 1 ≤ x.p.logD) (hw0 : x.w ≠ 0) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 208 x.Out NoH c157 (x.P157 t) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', At2 k x.m0 208 x.Out NoH c180 (x.P180 t) g' st') ∨ AtStop st') st := by
  obtain ⟨hpd, G, σ, l, len, hF, hcl, g56⟩ := hA.p
  obtain ⟨hgh, g35, hlo, hhi, g37, g38, g39, g47, g62, g63, g64, g65, g66, g67, g68⟩ := hpd
  have htk : t < x.held / 2 ^ x.lt := Nat.lt_of_lt_of_le hhi hx.stop_le
  have hR := hx.readyE' hlo (Nat.le_of_lt hhi)
  have hE := hx.runF_E hF
  let env := c157.envAt k g st.data
  have hb : ∀ r (hr : r < 17), env.base r = (x.rsJ[r]'(by simp [rsJ]; omega)).1 := fun r hr ↦
    Env.base_eq (n := (x.rsJ[r]'(by simp [rsJ]; omega)).2)
      (by rw [show env.regions[r]? = _ from regions_rsH (c := c157) (by decide) hgh hr, List.getElem?_eq_getElem])
  obtain ⟨-, ⟨-, -, -, -, ha4, ha5, ha6, ha7, -, -, -⟩, -⟩ := hE
  have hfb := hx.fb_toNat; have := hx.rsp_lt; have := hx.S_le; have := hx.sr
  have hlenl : len ≤ l.2 := hF.scr.2.2.2.1.2
  have hcap : l.2 * 64 ≤ 2 ^ 64 := by have := hF.scr.2.2.2.2.2.2.1; unfold NoWrap lineBytes at this; omega
  have hb7 : env.regions[7]? = some (x.cell0, 40) := by
    rw [show env.regions[7]? = _ from regions_rsH (c := c157) (by decide) hgh (r := 7) (by decide)]; rfl
  have hl16 : (Sym.load 7 16 8).eval env = l.1 := by
    show env.load 7 16 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq hb7]
    show BitVec.ofNat 64 (wordOf st.data.dmem (x.cell0 + 16#64) 8) = _
    rw [show wordOf st.data.dmem (x.cell0 + 16#64) 8 = l.1.toNat from hF.scr.2.2.1.2, ofNat_toNat']
  refine At2.walk hp hA w157 ⟨trivial, rfl, trivial⟩ ⟨fun _ ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · -- `slice_index_fail`'s site: the lines' words fewer than the task's, no run
    have hcl' : x.chunk < 2 ^ 64 := by omega
    have h8' : 8 * len < 2 ^ 64 := by omega
    have h1 : (!CmpOp.apply .ult .W64 (g 47) (g 56) && !CmpOp.apply .eq .W64 (g 47) (g 56)) = true := hc.1
    rw [g47, g56, ult_apply, ProverAsm.Commit.X64.Absorb.eq_apply, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hcl', Nat.mod_eq_of_lt h8'] at h1
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    omega
  obtain ⟨rsp0, rdi0, rsi0, rdx0, rcx0, r80, r90, mem0, -⟩ := w157_1_regs
  have hk := hm.kept_ro hA.wf
  have hwi : writesWithin w157.S1 [(0, 0, 48)] = true := by
    have := w157_1
    simp only [callOk2, Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  have hW := hm.sameOutside_within hA.wf hwi
  have hrun1 := hx.runF_own hF (fun a h ↦ .inl (hx.lim_scratch (c := c157) rfl hgh.1 (by decide) h)) hW hk
    (hm.df.trans hF.df) (hF.scr.of_sameOutside hk hW fun i hi hw ↦
      (hx.offRt _ (.inr (hx.scratch_ret (hx.lim_scratch (c := c157) rfl hgh.1 (by decide) hw)))).2.2 0 hx.T_pos
        (.inl (inRange_add' hi)))
  -- the call's registers and stack words
  have e0 : env.base 0 = x.fb := hb 0 (by decide)
  have hrsp : rspOf st1.data = x.fb := (hm.regs .rsp _ rsp0).trans (by
    show env.base 0 + BitVec.ofInt 64 0 = _; rw [e0]; exact BitVec.add_zero _)
  have hrdi : reg st1.data .rdi = x.ntt := (hm.regs .rdi _ rdi0).trans g65
  have hrsi : reg st1.data .rsi = l.1 := (hm.regs .rsi _ rsi0).trans hl16
  have hrdx : reg st1.data .rdx = BitVec.ofNat 64 x.chunk := (hm.regs .rdx _ rdx0).trans g47
  have hrcx : reg st1.data .rcx = x.taddr t := (hm.regs .rcx _ rcx0).trans g37
  have hr8 : reg st1.data .r8 = BitVec.ofNat 64 x.chunk := (hm.regs .r8 _ r80).trans g38
  have hr9 : reg st1.data .r9 = BitVec.ofNat 64 x.p.logD := (hm.regs .r9 _ r90).trans
    (load_usize (env := env) (by rw [hb 11 (by decide), add_ofNat_zero]; exact ha4))
  have hreg0 : env.regions[0]? = some (x.fb, 216) := by
    rw [show env.regions[0]? = _ from regions_rsH (c := c157) (by decide) hgh (r := 0) (by decide)]; rfl
  have word : ∀ (o : Nat) (v : Sym), o + 8 ≤ 216 → (∀ u < 8, findWrite 0 (o + u) w157.S1.mem = some (v, u)) →
      wordOf st1.data.dmem (x.fb + BitVec.ofNat 64 o) 8 = (v.eval env).toNat := fun o v ho hw ↦
    ProverAsm.Commit.X64.RunLayers.word_write hm hreg0 ho hw
  have fw : ∀ (o : Nat) (v : Sym), ⟨0, o, 8, v⟩ ∈ w157.S1.mem → o ∈ [8, 16, 24, 32, 40] →
      ∀ u < 8, findWrite 0 (o + u) w157.S1.mem = some (v, u) := by
    intro o v hmem ho u hu
    rw [mem0] at hmem ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    simp only [List.mem_cons, List.not_mem_nil, or_false, Write.mk.injEq] at hmem
    rcases ho with rfl | rfl | rfl | rfl | rfl <;>
      rcases hmem with ⟨-, h, -, rfl⟩ | ⟨-, h, -, rfl⟩ | ⟨-, h, -, rfl⟩ | ⟨-, h, -, rfl⟩ | ⟨-, h, -, rfl⟩ |
        ⟨-, h, -, rfl⟩ <;> (try omega) <;> interval_cases u <;> rfl
  have usz : ∀ {a : BitVec 64} {n : Nat}, UsizeAt st.data.dmem a n → (BitVec.ofNat 64 n).toNat = n := fun hu ↦ by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu.1]
  have hw1 := word 8 (.load 12 0 8) (by decide) (fw 8 _ (by rw [mem0]; simp) (by simp))
  have hw2 := word 16 (.load 13 0 8) (by decide) (fw 16 _ (by rw [mem0]; simp) (by simp))
  have hw3 := word 24 (.load 14 0 8) (by decide) (fw 24 _ (by rw [mem0]; simp) (by simp))
  have hw4 := word 32 (.var 39) (by decide) (fw 32 _ (by rw [mem0]; simp) (by simp))
  have hw5 := word 40 (.lit 0) (by decide) (fw 40 _ (by rw [mem0]; simp) (by simp))
  have l12 : (Sym.load 12 0 8).eval env = BitVec.ofNat 64 x.p.numNtts :=
    load_usize (env := env) (by rw [hb 12 (by decide), add_ofNat_zero]; exact ha5)
  have l13 : (Sym.load 13 0 8).eval env = BitVec.ofNat 64 x.p.deepStart :=
    load_usize (env := env) (by rw [hb 13 (by decide), add_ofNat_zero]; exact ha6)
  have l14 : (Sym.load 14 0 8).eval env = BitVec.ofNat 64 (x.p.logD - x.lt) :=
    load_usize (env := env) (by rw [hb 14 (by decide), add_ofNat_zero]; exact ha7)
  have hk0 : x.k0 + t < 2 ^ 64 := by
    have := hx.sub_lt htk; have := hx.logD
    have : 2 ^ (x.p.logD - x.lt) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [l12, usz ha5] at hw1
  rw [l13, usz ha6] at hw2
  rw [l14, usz ha7] at hw3
  rw [show (Sym.var 39).eval env = g 39 from rfl, g39, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk0] at hw4
  have hpre := hx.layersPreD htal hlogD hw0 htk hR hrun1 hcl hrsp hrdi hrsi hrdx hrcx hr8 hr9 hw1 hw2 hw3 hw4 hw5
  have hrsp' : rspOf st1.data = rspOf x.m0 - BitVec.ofNat 64 208 := hrsp
  have hline : ∀ p, InRange l.1 (8 * x.chunk) p → InRange (lineBlock l).1 (lineBlock l).2 p := fun p hp ↦
    lt_of_lt_of_le hp (by unfold lineBlock lineBytes; omega)
  have rcOut : ∀ a, (InRange l.1 (8 * x.chunk) a ∨ scratch st1.data x.Sr a) → x.Out a := fun a h ↦
    h.elim (fun h ↦ fun ho ↦ (hx.own_safe ho).not_rtMem (hx.line_rtMem hrun1 (hline a h)).1)
      fun h ↦ hx.callee_out hrsp' (by omega) le_rfl h
  have hspec := hrl (x.rlArgsD st1.data.dmem l.1 t)
  unfold runLayersLabel SpecOrStop at hspec
  beta_reduce at hspec
  refine (At2.callS (Stp := AtStop)
    (Qc := fun m m' ↦ RunLayersPost x.Sr (x.rlArgsD st1.data.dmem l.1 t) m m' ∧ m'.df = false)
    hA hm hpc hspec hpre rfl w157_1
    (Rc := fun a ↦ InRange l.1 (8 * x.chunk) a ∨ scratch st1.data x.Sr a) fun st2 hq ↦ ?_).mono
    fun st' h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  obtain ⟨⟨hrows, hso, hsv⟩, hdf2⟩ := hq
  have hso' : SameOutside st1.data.dmem st2.data.dmem
      (fun p ↦ InRange l.1 (8 * x.chunk) p ∨ scratch st1.data x.Sr p) :=
    hso.mono fun p hp ↦ hp.imp_left fun h ↦ by
      have h' : InRange l.1 (8 * (wordsKs st1.data.dmem l.1 x.chunk).length) p := h
      rwa [length_wordsKs] at h'
  have hch : 2 ^ x.lt * x.p.numNtts = x.chunk := by unfold chunk; rw [Nat.mul_comm]
  have hks : KsAt st2.data.dmem l.1 (x.rows (x.E t) t) :=
    ksAt_of_rowsAt hx.nPos (length_rows _ _) (by
        rw [hch]; have := hF.scr.2.2.2.2.2.2.1; unfold NoWrap lineBytes at this
        show l.1.toNat + 8 * x.chunk ≤ 2 ^ 64; omega) fun r hr l' hl ↦ by
      have := hrows r (by
        show r ∈ List.range (2 ^ (x.p.logD - (x.p.logD - x.lt)))
        rw [List.mem_range, show x.p.logD - (x.p.logD - x.lt) = x.lt by have := hx.ltLe; omega]; exact hr) l' hl
      change BytesAt st2.data.dmem (Commit.off l.1 (8 * (r * x.p.numNtts + l')))
        (runLayersAt x.p.logD x.p.logD x.p.numNtts x.p.deepStart (x.p.logD - x.lt) (x.k0 + t) (x.taskKs (x.E t) t)
          r l').toBytes at this
      rw [hx.runLayersAt_task htk hr hl] at this
      exact this
  have hrunW := hx.runF_line hrun1 hrsp' (by omega) hline hso' hsv.2 hdf2
  have hgC : ∀ j, j ∉ [52] → gC [(52, .load 7 16 8)] [] [] env st2.data j = g j := fun j hj ↦
    gOf_none (lookup_none' (by simpa using hj))
  have hpd2 : x.PD t (gC [(52, .load 7 16 8)] [] [] env st2.data) :=
    PD.congrσ ⟨hgh, g35, hlo, hhi, g37, g38, g39, g47, g62, g63, g64, g65, g66, g67, g68⟩ (σ' := [(52, .load 7 16 8)])
      (by decide) fun i hi ↦ hgC i (by simpa using hi)
  refine ⟨⟨hso'.mono fun a h ↦ .inr (.inl h), fun a h ↦ .inl (rcOut a h), fun r b n hr i hi hrc ↦ ?_, hsv.2, hsv.1⟩,
    fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (by decide),
    aliasesD_ok (c := c180) (by decide) rfl hpd2 (hx.runF_E hrunW),
    fun q hq ↦ by simp [c180, base] at hq, fun a h ↦ ?_, ⟨hpd2, _, σ, l, len, hrunW, hks, hcl, hl16⟩⟩
  · have hlt : r < 17 := lt_of_regions (c := c157) hr
    have hr' : x.rsJ[r]? = some (b, n) := (regions_rsH (c := c157) (by decide) hgh hlt).symm.trans hr
    exact rcOut _ hrc (cls_own ((hx.rsJ_cls hr').2.2 i hi))
  · rcases covered_cov (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) w157_1_cov (fun _ h ↦ h) a h with h | h
    · exact .inl h
    · exact h.elim

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
