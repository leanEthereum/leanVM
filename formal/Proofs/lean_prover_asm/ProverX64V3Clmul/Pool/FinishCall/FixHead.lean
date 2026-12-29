module

public import ProverX64V3Clmul.Pool.FinishCall.FixWalks
public import ProverX64V3Clmul.Pool.FinishCall.Frame
public import ProverX64V3Clmul.Pool.FillEq.Head
public import ProverX64V3Clmul.Runtime.Publish

/-!
# The first pass of `finish`: the head (x86-64)

`segments::finish` splits the `L` outputs into chunks of `w = min (max L 1) (max q 64)` outputs, `q = ⌈L / 32·T⌉` for `T` threads, and
dispatches `⌈L / w⌉` tasks (`chunkW`, `nTasksOf`; `eval_wS` and `eval_mS`: the values of the walks' terms).

`head_spec`: from `L567` (directive `3625`), with `run`'s frame at `R` holding the outputs' count `L` (at `16`), their base (at `24`) and the
address `it` of the thread's `IN_TASK` byte (at `64`), the machine reaches the job's publication (`L583`, `3728`) with the fixups' environment's
chain in the frame (`FinishFixupsEnvAt`, data at `R + 704`), the task count in RBX, and `IN_TASK` set. The first `shl` needs `32·T` below
`2 ^ 64` (`HeadPre.T59`); each `div` is the 32-bit one only where the code's own test found both operands below `2 ^ 32`.

The walks run in `renv`: region 0 the frame (2456 bytes from `R - 8`), region 1 `TOPOLOGY`'s 20 bytes (read-only), region 2 `IN_TASK`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.Fix

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Pool.Fixups (load_eval wordAt_of_write keepsAll)
open ProverX64V3Clmul.Pool.FillEq (cnt_apply div32_apply div64_apply shr_or_eq_zero)
open ProverX64V3Clmul.Pool.GPowers (ult_ofNat)
open ProverAsm.Runtime (topoBytes WordAt AtStop FixupsLayout FinishFixupsEnvAt TopologyAt topologyLabel addrOf)

@[expose] public section

/-- The chunks' count per thread's share: `⌈L / 32·T⌉`. -/
def chunkQ (L T : Nat) : Nat := (L + 32 * T - 1) / (32 * T)

/-- **The chunk width**: `min (max L 1) (max q 64)`. -/
def chunkW (L T : Nat) : Nat := min (max L 1) (max (chunkQ L T) 64)

end

public section

theorem chunkW_pos (L T : Nat) : 0 < chunkW L T := by
  unfold chunkW; omega

theorem chunkW_le (L T : Nat) : chunkW L T ≤ max L 1 := Nat.min_le_left _ _

variable [Kraken.Labels] {env : Env}

theorem eval_qS {L T : Nat} (hL : L < 2 ^ 63) (hT : 0 < T) (hT59 : T < 2 ^ 59)
    (hrax : env.regs .rax = BitVec.ofNat 64 (L / (32 * T)))
    (hrdx : env.regs .rdx = BitVec.ofNat 64 (L % (32 * T))) :
    qS.eval env = BitVec.ofNat 64 (chunkQ L T) := by
  simp only [qS, Sym.eval, SBool.eval, hrax, hrdx]
  exact cnt_apply (by omega) (by omega)

omit [Kraken.Labels] in
theorem chunkQ_le (L T : Nat) (hT : 0 < T) : chunkQ L T ≤ L := by
  unfold chunkQ
  rcases Nat.eq_zero_or_pos L with h | h
  · subst h
    exact Nat.le_of_eq (Nat.div_eq_of_lt (by omega))
  · apply Nat.div_le_of_le_mul
    obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
    have h6 : l * 1 ≤ l * (32 * T) := Nat.mul_le_mul_left l (by omega)
    have h7 : 32 * T * (l + 1) = l * (32 * T) + 32 * T := by ring
    rw [h7]
    omega

theorem eval_wS {L T : Nat} (hL : L < 2 ^ 63) (hT : 0 < T) (hT59 : T < 2 ^ 59)
    (hrax : env.regs .rax = BitVec.ofNat 64 (L / (32 * T)))
    (hrdx : env.regs .rdx = BitVec.ofNat 64 (L % (32 * T)))
    (hLv : env.load 0 24 8 = BitVec.ofNat 64 L) :
    wS.eval env = BitVec.ofNat 64 (chunkW L T) := by
  have hq := eval_qS hL hT hT59 hrax hrdx
  have hqL := chunkQ_le L T hT
  have hw0 : w0S.eval env = BitVec.ofNat 64 (max (chunkQ L T) 64) := by
    simp only [w0S, Sym.eval, SBool.eval, hq]
    rw [ult_ofNat (by omega) (by decide)]
    by_cases h : chunkQ L T < 65
    · simp only [decide_eq_true h, ↓reduceIte]
      congr 1; omega
    · rw [decide_eq_false h]
      simp only [Bool.false_eq_true, ite_false]
      congr 1; omega
  have hmax : maxS.eval env = BitVec.ofNat 64 (max L 1) := by
    show (Sym.bin .add .W64 (.load 0 24 8) (.ite (.cmp .ult .W64 (.load 0 24 8) (.lit 1))
      (.lit 1) (.lit 0))).eval env = _
    simp only [Sym.eval, SBool.eval]
    change BinOp.apply .add .W64 (env.load 0 24 8) (if CmpOp.apply .ult .W64 (env.load 0 24 8)
      (BitVec.ofNat 64 1) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
    rw [hLv, ult_ofNat (by omega) (by decide)]
    simp only [BinOp.apply, low_W64, ext_W64]
    by_cases h : L < 1
    · simp only [decide_eq_true h, ↓reduceIte]
      rw [← BitVec.ofNat_add]
      congr 1; omega
    · rw [decide_eq_false h]
      simp only [Bool.false_eq_true, ite_false, ← BitVec.ofNat_add]
      congr 1; omega
  simp only [wS, Sym.eval, SBool.eval, hmax, hw0]
  rw [ult_ofNat (by omega) (by omega)]
  unfold chunkW
  by_cases h : max L 1 < max (chunkQ L T) 64
  · rw [decide_eq_true h]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    congr 1; omega
  · rw [decide_eq_false h]
    simp only [Bool.not_false, ite_true]
    congr 1; omega

theorem eval_mS {L T : Nat} (hL : L < 2 ^ 63) (hT : 0 < T) (hT59 : T < 2 ^ 59)
    (hrax : env.regs .rax = BitVec.ofNat 64 (L / (32 * T)))
    (hrdx : env.regs .rdx = BitVec.ofNat 64 (L % (32 * T)))
    (hLv : env.load 0 24 8 = BitVec.ofNat 64 L) :
    mS.eval env = BitVec.ofNat 64 (L + chunkW L T - 1) := by
  have hw := eval_wS hL hT hT59 hrax hrdx hLv
  have hwp := chunkW_pos L T
  have hwl := chunkW_le L T
  simp only [mS, Sym.eval, hw]
  change BinOp.apply .sub .W64 (BinOp.apply .add .W64 (env.load 0 24 8) _) _ = _
  rw [hLv]
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
  omega

end

@[expose] public section

/-- The head's regions: `TOPOLOGY`'s bytes and `IN_TASK`. -/
abbrev headRs [Kraken.Labels] (it : BitVec 64) : List (BitVec 64 × Nat) :=
  [(addrOf topologyLabel, topoBytes), (it, 1)]

/-- The cut's facts for the head: the frame mapped, not wrapping, apart from `TOPOLOGY` and
`IN_TASK`; `TOPOLOGY` initialized with `T` threads; `IN_TASK` clear, apart from `TOPOLOGY`; the
frame's words `L` (at `16`), `base` (at `24`) and `it` (at `64`). `T59` is no assumption: for two threads or more the workers' array is a live
block of `24 T` bytes, below `2 ^ 63` (`FinG.FinPre.T59`, in `FixPre`). -/
structure HeadPre [Kraken.Labels] (R it base : BitVec 64) (L T : Nat) (d : DataMem) : Prop where
  frame : Mapped d (R - 8#64) 2456
  frameNw : NoWrap (R - 8#64) 2456
  frameTopo : Apart (R - 8#64) 2456 (addrOf topologyLabel) topoBytes
  frameIt : Apart (R - 8#64) 2456 it 1
  topo : TopologyAt T d
  topoNw : NoWrap (addrOf topologyLabel) topoBytes
  T59 : T < 2 ^ 59
  itW : WordAt d it 1 0
  itNw : NoWrap it 1
  itTopo : Apart it 1 (addrOf topologyLabel) topoBytes
  wL : WordAt d (R + 16#64) 8 L
  wBase : WordAt d (R + 24#64) 8 base.toNat
  wIt : WordAt d (R + 64#64) 8 it.toNat
  L63 : L < 2 ^ 63

/-- The fixups' layout a run at `R` publishes. -/
def fixLayout (R base : BitVec 64) (L T : Nat) (segBytes : BitVec 64 → Prop) : FixupsLayout :=
  ⟨R + 704#64, R + 800#64, R + 1024#64, base, chunkW L T, L, segBytes⟩

/-- The task count. -/
def nTasksOf (L T : Nat) : Nat := (L + chunkW L T - 1) / chunkW L T

/-- What the head leaves at the publication: RSP, the frame mapped, the registers of `headKeep`,
the direction flag; RBX the task count; memory as before but the frame's `[448, 1048)` and
`IN_TASK`, now set; the environment's chain. -/
structure HeadOut [Kraken.Labels] (R it base : BitVec 64) (L T : Nat) (st st' : MachineData) :
    Prop where
  rsp : rspOf st' = R
  frame : Mapped st'.dmem (R - 8#64) 2456
  regs : ∀ r ∈ headKeep, reg st' r = reg st r
  df : st'.df = st.df
  rbx : reg st' .rbx = BitVec.ofNat 64 (nTasksOf L T)
  r14 : reg st' .r14 = BitVec.ofNat 64 (L + chunkW L T - 1)
  r15 : reg st' .r15 = BitVec.ofNat 64 (chunkW L T)
  out : ∀ q, ¬ InRange (R + 448#64) 600 q → ¬ InRange it 1 q → st'.dmem.get? q = st.dmem.get? q
  it1 : WordAt st'.dmem it 1 1
  kept : Kept st.dmem st'.dmem
  env : ∀ sb, FinishFixupsEnvAt (fixLayout R base L T sb) st'.dmem
  rm : ∀ q, chainKept R q → st'.dmem.get? q = st.dmem.get? q

end

public section

/-- **The frame bytes a walk does not write**, between frame offsets `lo` and `hi` of region `0`
at `F`: as at the walk's start, where the other regions written do not hold them. -/
theorem frame_hole [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hwf : env.WFRo) {F : BitVec 64} (hb0 : env.regions[0]? = some (F, 2456)) {lo hi : Nat}
    {q : BitVec 64} (hq1 : F.toNat + lo ≤ q.toNat) (hq2 : q.toNat < F.toNat + hi)
    (hws : ∀ w ∈ S.mem, w.r = 0 → w.off + w.n ≤ lo ∨ hi ≤ w.off)
    (hr : ∀ w ∈ S.mem, w.r ≠ 0 → ∀ b sz, env.regions[w.r]? = some (b, sz) →
      b.toNat + w.off ≤ q.toNat → q.toNat < b.toNat + w.off + w.n → False) :
    m.dmem.get? q = env.mem0.get? q :=
  hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ by
    by_cases h0 : w.r = 0
    · rw [h0, hb0] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rcases hws w hw h0 with h | h <;> omega
    · exact hr w hw h0 b sz hb h1 h2

/-- A byte of the frame's kept windows (`chainKept`) as a number, the window `[lo, hi)` by offsets in region 0. -/
theorem rm_toNat {R q : BitVec 64} (hnw : NoWrap (R - 8#64) 2456) (hq : chainKept R q) :
    ∃ lo hi, ((lo = 720 ∧ hi = 808) ∨ (lo = 824 ∧ hi = 1032) ∨ (lo = 664 ∧ hi = 672)) ∧ (R - 8#64).toNat + lo ≤ q.toNat ∧
      q.toNat < (R - 8#64).toNat + hi := by
  unfold NoWrap at hnw
  have key : ∀ {o n : Nat}, 0 < n ∧ o + 8 + n ≤ 2456 → InRange (R + BitVec.ofNat 64 o) n q →
      (R - 8#64).toNat + (o + 8) ≤ q.toNat ∧ q.toNat < (R - 8#64).toNat + (o + 8 + n) := fun {o n} ho hin ↦ by
    have e : (R + BitVec.ofNat 64 o).toNat = (R - 8#64).toNat + (o + 8) := by
      rw [← fr_add R o, toNat_add_ofNat _ _ (by omega)]
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e] at hin
    omega
  rcases hq with hq | hq | hq
  · exact ⟨720, 808, .inl ⟨rfl, rfl⟩, key (o := 712) (n := 88) (by decide) hq⟩
  · exact ⟨824, 1032, .inr (.inl ⟨rfl, rfl⟩), key (o := 816) (n := 208) (by decide) hq⟩
  · exact ⟨664, 672, .inr (.inr ⟨rfl, rfl⟩), key (o := 656) (n := 8) (by decide) hq⟩

/-- A write off the three windows is off the one at hand. -/
theorem off_window {lo hi a b : Nat} (hl : (lo = 720 ∧ hi = 808) ∨ (lo = 824 ∧ hi = 1032) ∨ (lo = 664 ∧ hi = 672))
    (h : (a ≤ 720 ∨ 808 ≤ b) ∧ (a ≤ 824 ∨ 1032 ≤ b) ∧ (a ≤ 664 ∨ 672 ≤ b)) : a ≤ lo ∨ hi ≤ b := by
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h.1, h.2.1, h.2.2]

variable [Kraken.Labels]

theorem renv_ptr {R : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {vars : Nat → BitVec 64} {ret : BitVec 64} (o : Nat) :
    (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (renv R st rs ro vars ret) = R + BitVec.ofNat 64 o := by
  show R - 8#64 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
  rw [BitVec.ofInt_natCast, fr_add]

/-- The head's environment is well formed. -/
theorem head_wf {R it base : BitVec 64} {L T : Nat} {st : MachineData}
    (h : HeadPre R it base L T st.dmem) (vars : Nat → BitVec 64) :
    (renv R st (headRs it) [1] vars).WFRo := by
  have hsym : ∀ {a x c y}, Apart a x c y → Apart c y a x := fun h ↦ by unfold Apart at h ⊢; omega
  refine Env.wf_of_ro ⟨⟨h.frame, h.frameNw⟩, ⟨ProverX64V3Clmul.Runtime.TopologyAt.mapped h.topo, h.topoNw⟩, ⟨h.itW.1, h.itNw⟩, trivial⟩
    fun r r' b b' n n' hro hne hr hr' ↦ ?_
  have hro' : r ≠ 1 := fun h ↦ hro (by subst h; simp)
  rcases r with _ | _ | _ | r
  · rcases r' with _ | _ | _ | r'
    · exact absurd rfl hne
    · simp only [Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hr hr'
      obtain ⟨rfl, rfl⟩ := hr; obtain ⟨rfl, rfl⟩ := hr'; exact h.frameTopo
    · simp only [Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hr hr'
      obtain ⟨rfl, rfl⟩ := hr; obtain ⟨rfl, rfl⟩ := hr'; exact h.frameIt
    · simp [Env.ofMachine] at hr'
  · exact absurd rfl hro'
  · rcases r' with _ | _ | _ | r'
    · simp only [Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hr hr'
      obtain ⟨rfl, rfl⟩ := hr; obtain ⟨rfl, rfl⟩ := hr'; exact hsym h.frameIt
    · simp only [Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hr hr'
      obtain ⟨rfl, rfl⟩ := hr; obtain ⟨rfl, rfl⟩ := hr'; exact h.itTopo
    · exact absurd rfl hne
    · simp [Env.ofMachine] at hr'
  · simp [Env.ofMachine] at hr

/-- **The bytes no write of the head covers**: writes in the frame within `[lo, hi)` (frame offsets)
or to `IN_TASK` leave a byte outside both as it was. -/
theorem head_out {R it : BitVec 64} {st st' : MachineData} {vars : Nat → BitVec 64} {S : SState}
    (hwf : (renv R st (headRs it) [1] vars).WFRo) (hm : Match (renv R st (headRs it) [1] vars) S st')
    {lo hi : Nat}
    (hws : ∀ w ∈ S.mem, (w.r = 0 ∧ lo + 8 ≤ w.off ∧ w.off + w.n ≤ hi + 8) ∨
      (w.r = 2 ∧ w.off = 0 ∧ w.n = 1))
    {q : BitVec 64} (hq : ¬ InRange (R + BitVec.ofNat 64 lo) (hi - lo) q)
    (hq2 : (∃ w ∈ S.mem, w.r = 2) → ¬ InRange it 1 q) :
    st'.dmem.get? q = st.dmem.get? q := by
  have hnw := hwf.noWrap 0 (R - 8#64) 2456 rfl
  have hnw2 := hwf.noWrap 2 it 1 rfl
  refine hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ ?_
  rcases hws w hw with ⟨hr, hl, hh⟩ | ⟨hr, ho, hn⟩
  · rw [hr] at hb
    simp only [Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    apply hq
    have hR : (R + BitVec.ofNat 64 lo).toNat = (R - 8#64).toNat + 8 + lo := by
      rw [← fr_add R lo, toNat_add_ofNat _ _ (by omega)]; omega
    show (q - (R + BitVec.ofNat 64 lo)).toNat < hi - lo
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  · rw [hr] at hb
    simp only [Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    apply hq2 ⟨w, hw, hr⟩
    show (q - it).toNat < 1
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega

omit [Kraken.Labels] in
theorem udiv32_ofNat {n w : Nat} (hn : n < 2 ^ 32) (hw : w < 2 ^ 32) :
    udivW .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 w) = BitVec.ofNat 64 (n / w) ∧
      umodW .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 w) = BitVec.ofNat 64 (n % w) := by
  simp [udivW, umodW, low, Width.bits, Nat.mod_eq_of_lt (show n < 4294967296 by omega),
    Nat.mod_eq_of_lt (show w < 4294967296 by omega)]

omit [Kraken.Labels] in
theorem low_ne_zero {w : Width} (hw : w = .W32 ∨ w = .W64) {x : Nat} (h0 : 0 < x)
    (hx : x < 2 ^ 32) : low w (BitVec.ofNat 64 x) ≠ 0 := by
  intro h
  have := congrArg BitVec.toNat h
  rcases hw with rfl | rfl <;>
    simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits] at this <;>
    rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega)] at this <;>
    simp at this <;> omega

end

public section

theorem low64_ne_zero {x : Nat} (h0 : 0 < x) (hx : x < 2 ^ 64) : low .W64 (BitVec.ofNat 64 x) ≠ 0 := by
  rw [low_W64]
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
  simp at this
  omega

variable [Host] {k : Nat}

/-- A directive of the placed code is an infix of the program at its index. -/
theorem run_infix (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) {j : Nat} {d : Directive}
    (hj : Execute.SegmentsRun.code[j]? = some d) :
    [d].IsInfixAt Host.prog (k + j) := by
  rw [List.isInfixAt_iff_getElem?]
  intro i hi
  have hi0 : i = 0 := by simp only [List.length_singleton] at hi; omega
  subst hi0
  obtain ⟨hjl, hd⟩ := List.getElem?_eq_some_iff.mp hj
  have := (List.isInfixAt_iff_getElem?.mp hp.1) j hjl
  rw [hd] at this
  exact this

/-- At the second `div`'s head (`L578`): memory, RSP, the direction flag and `headKeep` as at the
cut; RAX and RDX the quotient and the remainder of `L` by `32·T`. -/
structure Div1Out (R : BitVec 64) (L T : Nat) (st st' : MachineData) : Prop where
  mem : st'.dmem = st.dmem
  rsp : rspOf st' = R
  regs : ∀ r ∈ headKeep, reg st' r = reg st r
  df : st'.df = st.df
  rax : reg st' .rax = BitVec.ofNat 64 (L / (32 * T))
  rdx : reg st' .rdx = BitVec.ofNat 64 (L % (32 * T))

/-- **The chunks' count's `div`**: from the cut to `L578`, or a panic. -/
theorem head_div1 (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) {R it base : BitVec 64} {L T : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 3625)) (hrsp : rspOf st.data = R)
    (h : HeadPre R it base L T st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (st'.pc = Host.addrOf (k + 3674) ∧ Div1Out R L T st.data st'.data)) st := by
  obtain ⟨perf, eff, hperf, heff, hTe, hT1⟩ := ProverX64V3Clmul.Runtime.TopologyAt.counts h.topo
  have honce := ProverX64V3Clmul.Runtime.TopologyAt.once h.topo
  let vars : Nat → BitVec 64 := fun j ↦
    if j = 0 then BitVec.ofNat 64 (L / (32 * T)) else BitVec.ofNat 64 (L % (32 * T))
  let env := renv R st.data (headRs it) [1] vars
  have hwf : env.WFRo := head_wf h vars
  have hb1 : env.base 1 = addrOf topologyLabel := rfl
  have hm : Match env headS st.data :=
    match_ofMachine_ro (ro := [1]) ⟨rfl, rfl, rfl, trivial⟩ ⟨renv_rsp hrsp, trivial⟩
      ⟨rfl, trivial⟩ trivial ⟨by
        show env.load 0 72 8 = env.base 2 + BitVec.ofInt 64 0
        rw [show env.load 0 72 8 = (Sym.load 0 (64 + 8) 8).eval env from rfl, renv_word h.wIt,
          BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact (BitVec.add_zero _).symm, trivial⟩
  have hLv : env.load 0 24 8 = BitVec.ofNat 64 L :=
    show (Sym.load 0 (16 + 8) 8).eval env = _ from renv_word h.wL
  have hpv : env.load 1 0 8 = BitVec.ofNat 64 perf := by
    show (Sym.load 1 0 8).eval env = _
    exact ProverX64V3Clmul.Pool.Fixups.load0_eval (by rw [hb1]; exact hperf)
  have hev : env.load 1 8 8 = BitVec.ofNat 64 eff := load_eval (by rw [hb1]; exact heff)
  have hov : env.load 1 16 4 = BitVec.ofNat 64 0 := load_eval (by rw [hb1]; exact honce)
  have hperf64 := ProverX64V3Clmul.Pool.Fixups.wordAt_lt hperf
  have heff64 := ProverX64V3Clmul.Pool.Fixups.wordAt_lt heff
  have hT59 := h.T59
  have hL63 := h.L63
  have htS : tS.eval env = BitVec.ofNat 64 (32 * T) := by
    simp only [tS, Sym.eval]
    rw [hpv, hev]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Width.bits]
    rw [Nat.mod_eq_of_lt (show perf < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show eff < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show eff + perf < 2 ^ 64 by omega)]
    omega
  have hcTopo : cTopo.eval env = false := by
    simp only [cTopo, SBool.eval, Sym.eval, hov, CmpOp.apply, BinOp.apply]
    decide
  have hcT0 : cT0.eval env = false := by
    simp only [cT0, SBool.eval, htS, Sym.eval, CmpOp.apply, low_W64]
    rw [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 32 * T < 2 ^ 64 by omega)]
    omega
  have hcSmall : cSmall.eval env = decide (L < 2 ^ 32 ∧ 32 * T < 2 ^ 32) := by
    simp only [cSmall, SBool.eval, Sym.eval, htS]
    change CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (env.load 0 24 8)
      (BitVec.ofNat 64 (32 * T))) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = _
    rw [hLv]
    exact shr_or_eq_zero (by omega) (by omega)
  obtain ⟨hrax2, hrcx2, hrdx2, hrsp2, hmem2⟩ := hA_S2
  -- The common end: from a match of `afterDiv`-like state at `L578`.
  have fin : ∀ (S : SState) (s : MachineState), Match env S s.data → s.pc = Host.addrOf (k + 3674) →
      S.reg .rsp = some (.ptr 0 8) → S.mem = [] → keepsAll S headKeep = true →
      S.reg .rax = some (.var 0) → S.reg .rdx = some (.var 1) →
      Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
        (st'.pc = Host.addrOf (k + 3674) ∧ Div1Out R L T st.data st'.data)) s :=
    fun S s hms hpcs hrs hmems hks hra hrd ↦ .done _ (.inr ⟨hpcs, hms.dmem_eq_ro hwf hmems,
      by rw [rspOf, hms.regs .rsp _ hrs]; exact (renv_ptr 0).trans (BitVec.add_zero _),
      fun r hr ↦ ProverX64V3Clmul.Pool.Fixups.reg_of_keepsAll (fun r v h ↦ hms.regs r v h) hks hr,
      hms.df, hms.regs .rax _ hra, hms.regs .rdx _ hrd⟩)
  refine walk_then hp hA_eq hwf (by simp [AllOf, Stop.RetOk]) hpc hm
    ⟨fun _ ⟨_, hc, _⟩ ↦ absurd (hc.1.symm.trans hcTopo) (by decide),
      fun _ ⟨_, hc, _⟩ ↦ absurd (hc.1.symm.trans hcT0) (by decide),
      fun s1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, fun s1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, trivial⟩
  · -- The 32-bit `div`.
    simp only [CondsOk, AllOf, hcSmall, hcT0, hcTopo, and_true, decide_eq_true_eq] at hc1
    obtain ⟨hL32, hT32'⟩ := hc1
    obtain ⟨d1, pc1⟩ := s1
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hra : reg d1 .rax = BitVec.ofNat 64 L := (hm1.regs .rax _ hrax2).trans hLv
    have hrc : reg d1 .rcx = BitVec.ofNat 64 (32 * T) := (hm1.regs .rcx _ hrcx2).trans htS
    have hq := udiv32_ofNat hL32 hT32'
    refine Eventually.bind (step_div (Or.inl rfl) (r := .rcx) (i := 0) (j := 1)
      (run_infix hp div1_32) hm1 (by rw [hm1.regs .rdx _ hrdx2]; rfl)
      (by rw [show d1.regs.get64 .rcx = reg d1 .rcx from rfl, hrc]
          exact low_ne_zero (.inl rfl) (by omega) hT32')
      (by show vars 0 = _; rw [show d1.regs.get64 .rax = reg d1 .rax from rfl,
            show d1.regs.get64 .rcx = reg d1 .rcx from rfl, hra, hrc, hq.1]; rfl)
      (by show vars 1 = _; rw [show d1.regs.get64 .rax = reg d1 .rax from rfl,
            show d1.regs.get64 .rcx = reg d1 .rcx from rfl, hra, hrc, hq.2]; rfl))
      fun s ⟨hps, hms⟩ ↦ fin (afterDiv hA.S2) s hms hps aD1.1 aD1.2.1 aD1.2.2.1 aD1.2.2.2.1
        aD1.2.2.2.2
  · -- The 64-bit `div`, then `L578`.
    simp only [CondsOk, AllOf, hcSmall, hcT0, hcTopo, and_true] at hc1
    obtain ⟨d1, pc1⟩ := s1
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hra : reg d1 .rax = BitVec.ofNat 64 L := (hm1.regs .rax _ hrax2).trans hLv
    have hrc : reg d1 .rcx = BitVec.ofNat 64 (32 * T) := (hm1.regs .rcx _ hrcx2).trans htS
    have hq := div64_apply L (32 * T) (by omega) (by omega)
    refine Eventually.bind (step_div (Or.inr rfl) (r := .rcx) (i := 0) (j := 1)
      (run_infix hp div1_64) hm1 (by rw [hm1.regs .rdx _ hrdx2]; rfl)
      (by rw [show d1.regs.get64 .rcx = reg d1 .rcx from rfl, hrc]
          exact low64_ne_zero (by omega) (by omega))
      (by show vars 0 = _; rw [show d1.regs.get64 .rax = reg d1 .rax from rfl,
            show d1.regs.get64 .rcx = reg d1 .rcx from rfl, hra, hrc, hq.1]; rfl)
      (by show vars 1 = _; rw [show d1.regs.get64 .rax = reg d1 .rax from rfl,
            show d1.regs.get64 .rcx = reg d1 .rcx from rfl, hra, hrc, hq.2]; rfl))
      fun s ⟨hps, hms⟩ ↦ ?_
    obtain ⟨hr64, hmem64, hra64, hrd64, hk64⟩ := hA64_S0
    exact walk_then hp hA64_eq hwf (by simp [AllOf, Stop.RetOk]) hps hms
      ⟨fun s' ⟨hm', _, hpc'⟩ ↦ fin _ s' hm' hpc' hr64 hmem64 hk64 hra64 hrd64, trivial⟩

/-- At the publication's last block (`L581`): memory as at the cut but the frame's `[448, 1048)`, the
view's three words there (base, width, length); RBX the task count; RSP, the direction flag and
`headKeep` as at the cut. -/
structure Div2Out (R base : BitVec 64) (L T : Nat) (st st' : MachineData) : Prop where
  kept : Kept st.dmem st'.dmem
  out : ∀ q, ¬ InRange (R + 448#64) 600 q → st'.dmem.get? q = st.dmem.get? q
  frame : Mapped st'.dmem (R - 8#64) 2456
  vBase : WordAt st'.dmem (R + 1024#64) 8 base.toNat
  vW : WordAt st'.dmem (R + 1032#64) 8 (chunkW L T)
  vL : WordAt st'.dmem (R + 1040#64) 8 L
  rsp : rspOf st' = R
  regs : ∀ r ∈ headKeep, reg st' r = reg st r
  df : st'.df = st.df
  rbx : reg st' .rbx = BitVec.ofNat 64 (nTasksOf L T)
  r14 : reg st' .r14 = BitVec.ofNat 64 (L + chunkW L T - 1)
  r15 : reg st' .r15 = BitVec.ofNat 64 (chunkW L T)
  rm : ∀ q, chainKept R q → st'.dmem.get? q = st.dmem.get? q

omit [Host] in
theorem chainA_r : ∀ w ∈ chainA, w.r ≠ 2 := by decide

omit [Host] in
theorem chainA_r0 : ∀ w ∈ chainA, w.r = 0 := by decide

omit [Host] in
/-- The chain's first words miss the frame's kept windows. -/
theorem chainA_rm : ∀ w ∈ chainA, w.r = 0 → (w.off + w.n ≤ 720 ∨ 808 ≤ w.off) ∧ (w.off + w.n ≤ 824 ∨ 1032 ≤ w.off) ∧
    (w.off + w.n ≤ 664 ∨ 672 ≤ w.off) := by decide

omit [Host] in
/-- The chain's last words miss the frame's kept windows. -/
theorem chainB_rm : ∀ w ∈ chainB, w.r = 0 → (w.off + w.n ≤ 720 ∨ 808 ≤ w.off) ∧ (w.off + w.n ≤ 824 ∨ 1032 ≤ w.off) ∧
    (w.off + w.n ≤ 664 ∨ 672 ≤ w.off) := by decide

omit [Host] in
theorem chainA_ws : ∀ w ∈ chainA, (w.r = 0 ∧ 448 + 8 ≤ w.off ∧ w.off + w.n ≤ 1048 + 8) ∨
    (w.r = 2 ∧ w.off = 0 ∧ w.n = 1) := by
  decide

/-- **The task count's `div`**: from `L578` to `L581`, the view's words written. -/
theorem head_div2 (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) {R it base : BitVec 64} {L T : Nat}
    {st0 : MachineData} (h : HeadPre R it base L T st0.dmem) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 3674)) (h1 : Div1Out R L T st0 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 3713) ∧
      Div2Out R base L T st0 st'.data) st := by
  have hT1 : 1 ≤ T := (ProverX64V3Clmul.Runtime.TopologyAt.counts h.topo).choose_spec.choose_spec.2.2.2
  have hT59 := h.T59
  have hL63 := h.L63
  have hd : st.data.dmem = st0.dmem := h1.mem
  have h' : HeadPre R it base L T st.data.dmem := hd ▸ h
  set w := chunkW L T
  have hwp : 0 < w := chunkW_pos L T
  have hwl : w ≤ max L 1 := chunkW_le L T
  let vars : Nat → BitVec 64 := fun j ↦
    if j = 0 then BitVec.ofNat 64 ((L + w - 1) / w) else BitVec.ofNat 64 ((L + w - 1) % w)
  let env := renv R st.data (headRs it) [1] vars
  have hwf : env.WFRo := head_wf h' vars
  have hm : Match env headS st.data :=
    match_ofMachine_ro (ro := [1]) ⟨rfl, rfl, rfl, trivial⟩ ⟨renv_rsp h1.rsp, trivial⟩
      ⟨rfl, trivial⟩ trivial ⟨by
        show env.load 0 72 8 = env.base 2 + BitVec.ofInt 64 0
        rw [show env.load 0 72 8 = (Sym.load 0 (64 + 8) 8).eval env from rfl, renv_word h'.wIt,
          BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact (BitVec.add_zero _).symm, trivial⟩
  have hLv : env.load 0 24 8 = BitVec.ofNat 64 L :=
    show (Sym.load 0 (16 + 8) 8).eval env = _ from renv_word h'.wL
  have hbv : env.load 0 32 8 = base :=
    (show (Sym.load 0 (24 + 8) 8).eval env = _ from renv_word h'.wBase).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hwS : wS.eval env = BitVec.ofNat 64 w := eval_wS hL63 (by omega) hT59 h1.rax h1.rdx hLv
  have hmS : mS.eval env = BitVec.ofNat 64 (L + w - 1) :=
    eval_mS hL63 (by omega) hT59 h1.rax h1.rdx hLv
  have hcSmall2 : cSmall2.eval env = decide (L + w - 1 < 2 ^ 32 ∧ w < 2 ^ 32) := by
    simp only [cSmall2, SBool.eval, Sym.eval, hmS, hwS]
    exact shr_or_eq_zero (by omega) (by omega)
  have h0 : env.regions[0]? = some (R - 8#64, 2456) := rfl
  -- The end, from either `div`.
  have fin : ∀ (S : SState) (s : MachineState), Match env S s.data →
      s.pc = Host.addrOf (k + 3713) → S.reg .rsp = some (.ptr 0 8) → S.mem = chainA →
      keepsAll S headKeep = true → (∀ v, S.reg .rbx = some v → v.eval env =
        BitVec.ofNat 64 (nTasksOf L T)) → (∃ v, S.reg .rbx = some v) →
      S.reg .r14 = some mS → S.reg .r15 = some wS →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 3713) ∧
        Div2Out R base L T st0 st'.data) s := by
    intro S s hms hpcs hrs hmems hks hrbx ⟨v, hv⟩ hr14 hr15
    have hw8 : ∀ {off : Nat} {u : Sym} {x : Nat}, off + 8 ≤ 2456 →
        (∀ i < 8, findWrite 0 (off + i) S.mem = some (u, i)) → u.eval env = BitVec.ofNat 64 x →
        x < 2 ^ 64 → WordAt s.data.dmem (R - 8#64 + BitVec.ofNat 64 off) 8 x :=
      fun hoff hw hu hx ↦ wordAt_of_write hms h0 hoff hw hu (by simpa using hx) (by decide)
    refine .done _ ⟨hpcs, fun q hq ↦ hms.kept_ro hwf q (show (st.data.dmem.get? q).isSome by rw [hd]; exact hq), fun q hq ↦ ?_, fun i hi ↦ ?_, ?_, ?_, ?_, ?_, fun r hr ↦ ?_, ?_, ?_,
      (hms.regs .r14 _ hr14).trans hmS, (hms.regs .r15 _ hr15).trans hwS, fun q hq ↦ ?_⟩
    · rw [head_out hwf hms (lo := 448) (hi := 1048) (by rw [hmems]; exact chainA_ws)
        (by simpa using hq) (fun ⟨w, hw, hr⟩ ↦ absurd hr (chainA_r w (hmems ▸ hw))), hd]
    · exact hms.kept_ro hwf _ (h'.frame i hi)
    · have := hw8 (off := 1024 + 8) (by decide) (fun i hi ↦ by rw [hmems]; interval_cases i <;> rfl)
        (u := .load 0 32 8) (show env.load 0 32 8 = BitVec.ofNat 64 base.toNat by
          rw [hbv, BitVec.ofNat_toNat, BitVec.setWidth_eq]) (BitVec.isLt _)
      rwa [fr_add] at this
    · have := hw8 (off := 1032 + 8) (by decide) (fun i hi ↦ by rw [hmems]; interval_cases i <;> rfl)
        hwS (by omega)
      rwa [fr_add] at this
    · have := hw8 (off := 1040 + 8) (by decide) (fun i hi ↦ by rw [hmems]; interval_cases i <;> rfl)
        (u := .load 0 24 8) hLv (by omega)
      rwa [fr_add] at this
    · rw [rspOf, hms.regs .rsp _ hrs]
      exact (renv_ptr 0).trans (BitVec.add_zero _)
    · exact (ProverX64V3Clmul.Pool.Fixups.reg_of_keepsAll (fun r v h ↦ hms.regs r v h) hks hr).trans
        (h1.regs r hr)
    · exact hms.df.trans h1.df
    · exact (hms.regs .rbx _ hv).trans (hrbx v hv)
    · obtain ⟨lo, hi, hl, hq1, hq2⟩ := rm_toNat h.frameNw hq
      refine (frame_hole hms hwf h0 hq1 hq2 (by rw [hmems]; exact fun w hw h0' ↦ off_window hl (chainA_rm w hw h0'))
        (fun w hw h0' ↦ absurd (chainA_r0 w (hmems ▸ hw)) h0')).trans ?_
      show st.data.dmem.get? q = _
      rw [hd]
  have hn32 : ∀ x : Nat, x < 2 ^ 32 → UnOp.apply .trunc .W32 (BitVec.ofNat 64 x) = BitVec.ofNat 64 x :=
    fun x hx ↦ by
      apply BitVec.eq_of_toNat_eq
      simp only [UnOp.apply, toNat_ext, toNat_low, BitVec.toNat_ofNat, Width.bits]
      omega
  have hnT : nTasksOf L T = (L + w - 1) / w := rfl
  refine walk_then hp hB_eq hwf (by simp [AllOf, Stop.RetOk]) hpc hm
    ⟨fun s1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, fun s1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, trivial⟩
  · -- The 32-bit `div`.
    simp only [CondsOk, AllOf, hcSmall2, and_true, decide_eq_true_eq] at hc1
    obtain ⟨hm32, hw32⟩ := hc1
    obtain ⟨hrax, hrdx, hr15, -, -⟩ := hB_S0
    obtain ⟨d1, pc1⟩ := s1
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hra : reg d1 .rax = UnOp.apply .trunc .W32 (BitVec.ofNat 64 (L + w - 1)) := by
      refine (hm1.regs .rax _ hrax).trans ?_
      simp only [Sym.eval, hmS]
    have hr15' : reg d1 .r15 = BitVec.ofNat 64 w := (hm1.regs .r15 _ hr15).trans hwS
    have hq := div32_apply (L + w - 1) w hm32 hw32
    refine Eventually.bind (step_div (Or.inl rfl) (r := .r15) (i := 0) (j := 1)
      (run_infix hp div2_32) hm1 (by rw [hm1.regs .rdx _ hrdx]; rfl)
      (by rw [show d1.regs.get64 .r15 = reg d1 .r15 from rfl, hr15']
          exact low_ne_zero (.inl rfl) hwp hw32)
      (by show vars 0 = _; rw [show d1.regs.get64 .rax = reg d1 .rax from rfl,
            show d1.regs.get64 .r15 = reg d1 .r15 from rfl, hra, hr15', hq.1]; rfl)
      (by show vars 1 = _; rw [show d1.regs.get64 .rax = reg d1 .rax from rfl,
            show d1.regs.get64 .r15 = reg d1 .r15 from rfl, hra, hr15', hq.2]; rfl))
      fun s ⟨hps, hms⟩ ↦ ?_
    obtain ⟨hrbx, h15, h14, hrs, hmems, hks⟩ := hB32_S0
    exact walk_then hp hB32_eq hwf (by simp [AllOf, Stop.RetOk]) hps hms
      ⟨fun s' ⟨hm', _, hpc'⟩ ↦ fin _ s' hm' hpc' hrs hmems hks
        (fun v hv ↦ by
          rw [hrbx] at hv; cases hv
          show UnOp.apply .trunc .W32 (vars 0) = _
          rw [hnT]; exact hn32 _ (by
            have := Nat.div_le_self (L + w - 1) w; omega))
        ⟨_, hrbx⟩ h14 h15, trivial⟩
  · -- The 64-bit `div`.
    obtain ⟨hrax, hrdx, hr15, -, -⟩ := hB_S1
    obtain ⟨d1, pc1⟩ := s1
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hra : reg d1 .rax = BitVec.ofNat 64 (L + w - 1) := (hm1.regs .rax _ hrax).trans hmS
    have hr15' : reg d1 .r15 = BitVec.ofNat 64 w := (hm1.regs .r15 _ hr15).trans hwS
    have hq := div64_apply (L + w - 1) w (by omega) (by omega)
    refine Eventually.bind (step_div (Or.inr rfl) (r := .r15) (i := 0) (j := 1)
      (run_infix hp div2_64) hm1 (by rw [hm1.regs .rdx _ hrdx]; rfl)
      (by rw [show d1.regs.get64 .r15 = reg d1 .r15 from rfl, hr15']
          exact low64_ne_zero hwp (by omega))
      (by show vars 0 = _; rw [show d1.regs.get64 .rax = reg d1 .rax from rfl,
            show d1.regs.get64 .r15 = reg d1 .r15 from rfl, hra, hr15', hq.1]; rfl)
      (by show vars 1 = _; rw [show d1.regs.get64 .rax = reg d1 .rax from rfl,
            show d1.regs.get64 .r15 = reg d1 .r15 from rfl, hra, hr15', hq.2]; rfl))
      fun s ⟨hps, hms⟩ ↦ ?_
    obtain ⟨hrbx, h15, h14, hrs, hmems, hks⟩ := hB64_S0
    exact walk_then hp hB64_eq hwf (by simp [AllOf, Stop.RetOk]) hps hms
      ⟨fun s' ⟨hm', _, hpc'⟩ ↦ fin _ s' hm' hpc' hrs hmems hks
        (fun v hv ↦ by rw [hrbx] at hv; cases hv; rfl) ⟨_, hrbx⟩ h14 h15, trivial⟩

omit [Host] in
/-- A byte of a range apart from `[A, A + N)` is outside each of its windows. -/
theorem notIn_of_apart {A b q : BitVec 64} {N n m len : Nat} (hA : NoWrap A N) (hb : NoWrap b n)
    (hap : Apart A N b n) (hml : m + len ≤ N) (hmN : m < N) (hq : InRange b n q) :
    ¬ InRange (A + BitVec.ofNat 64 m) len q := by
  unfold NoWrap at hA hb
  unfold Apart at hap
  unfold InRange at hq ⊢
  have hm : (A + BitVec.ofNat 64 m).toNat = A.toNat + m := toNat_add_ofNat _ _ (by omega)
  have e1 := BitVec.toNat_sub q b
  have e2 := BitVec.toNat_sub q (A + BitVec.ofNat 64 m)
  have hq64 := q.isLt
  rw [hm] at e2
  simp only [Nat.reducePow] at e1 e2 hA hb hq64 ⊢
  omega

omit [Host] in
/-- A frame byte at offset `o` (`R + o`) is outside the frame's `[lo, hi)` when `o` is, and apart
from `IN_TASK`. -/
theorem frame_notIn {R it : BitVec 64} (hnw : NoWrap (R - 8#64) 2456) (hap : Apart (R - 8#64) 2456 it 1)
    {o lo hi : Nat} (ho : o + 8 < 2456) (hlo : lo ≤ hi) (hhi : hi + 8 < 2456) (hd : o < lo ∨ hi ≤ o) :
    ¬ InRange (R + BitVec.ofNat 64 lo) (hi - lo) (R + BitVec.ofNat 64 o) ∧
      ¬ InRange it 1 (R + BitVec.ofNat 64 o) := by
  unfold NoWrap at hnw
  unfold Apart at hap
  have ho' : (R + BitVec.ofNat 64 o).toNat = (R - 8#64).toNat + 8 + o := by
    rw [← fr_add R o, toNat_add_ofNat _ _ (by omega)]; omega
  have hlo' : (R + BitVec.ofNat 64 lo).toNat = (R - 8#64).toNat + 8 + lo := by
    rw [← fr_add R lo, toNat_add_ofNat _ _ (by omega)]; omega
  unfold InRange
  have e1 := BitVec.toNat_sub (R + BitVec.ofNat 64 o) (R + BitVec.ofNat 64 lo)
  have e2 := BitVec.toNat_sub (R + BitVec.ofNat 64 o) it
  have hit := it.isLt
  rw [ho', hlo'] at e1
  rw [ho'] at e2
  simp only [Nat.reducePow] at e1 e2 hnw hit ⊢
  constructor <;> omega

omit [Host] in
/-- A frame word outside a window the memory agrees off (and off `IN_TASK`) keeps its value. -/
theorem frame_word_keep {d d' : DataMem} {R it : BitVec 64} (hnw : NoWrap (R - 8#64) 2456)
    (hap : Apart (R - 8#64) 2456 it 1) {lo hi o n v : Nat} (hlo : lo ≤ hi) (hhi : hi + 8 < 2456)
    (ho : o + n ≤ lo ∨ hi ≤ o) (hon : o + n + 8 ≤ 2456) (h : WordAt d (R + BitVec.ofNat 64 o) n v)
    (hag : ∀ q, ¬ InRange (R + BitVec.ofNat 64 lo) (hi - lo) q → ¬ InRange it 1 q →
      d'.get? q = d.get? q) : WordAt d' (R + BitVec.ofNat 64 o) n v :=
  h.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have := frame_notIn (o := o + i) hnw hap (by omega) hlo hhi (by omega)
    exact hag _ this.1 this.2

omit [Host] in
theorem chainB_ws : ∀ w ∈ chainB, (w.r = 0 ∧ 704 + 8 ≤ w.off ∧ w.off + w.n ≤ 816 + 8) ∨
    (w.r = 2 ∧ w.off = 0 ∧ w.n = 1) := by
  decide

/-- **The `IN_TASK` check**: from `L581` to the publication (`L583`), the chain's last words written
and `IN_TASK` set. -/
theorem head_tail (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) {R it base : BitVec 64} {L T : Nat}
    {st0 : MachineData} (h : HeadPre R it base L T st0.dmem) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 3713)) (h2 : Div2Out R base L T st0 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (st'.pc = Host.addrOf (k + 3728) ∧ HeadOut R it base L T st0 st'.data)) st := by
  have hnw := h.frameNw
  have hap := h.frameIt
  have hag2 : ∀ q, ¬ InRange (R + BitVec.ofNat 64 448) (1048 - 448) q → ¬ InRange it 1 q →
      st.data.dmem.get? q = st0.dmem.get? q := fun q hq _ ↦ h2.out q hq
  have hR448 : R + 448#64 = R - 8#64 + BitVec.ofNat 64 456 := (fr_add R 448).symm
  have h' : HeadPre R it base L T st.data.dmem := {
    h with
    frame := h2.frame
    topo := ProverX64V3Clmul.Runtime.TopologyAt.of_agree h.topo fun i hi ↦ h2.out _ (by
      rw [hR448]
      exact notIn_of_apart hnw h.topoNw h.frameTopo (by decide) (by decide) (by
        unfold InRange; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        unfold topoBytes at hi ⊢; omega))
    itW := h.itW.of_agree fun i hi ↦ h2.out _ (by
      rw [hR448]
      exact notIn_of_apart hnw h.itNw hap (by decide) (by decide) (by
        unfold InRange; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega))
    wL := frame_word_keep hnw hap (by decide) (by decide) (by decide) (by decide) h.wL hag2
    wBase := frame_word_keep hnw hap (by decide) (by decide) (by decide) (by decide) h.wBase hag2
    wIt := frame_word_keep hnw hap (by decide) (by decide) (by decide) (by decide) h.wIt hag2 }
  let env := renv R st.data (headRs it) [1]
  have hwf : env.WFRo := head_wf h' _
  have hm : Match env headS st.data :=
    match_ofMachine_ro (ro := [1]) ⟨rfl, rfl, rfl, trivial⟩ ⟨renv_rsp h2.rsp, trivial⟩
      ⟨rfl, trivial⟩ trivial ⟨by
        show env.load 0 72 8 = env.base 2 + BitVec.ofInt 64 0
        rw [show env.load 0 72 8 = (Sym.load 0 (64 + 8) 8).eval env from rfl, renv_word h'.wIt,
          BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact (BitVec.add_zero _).symm, trivial⟩
  have honce := ProverX64V3Clmul.Runtime.TopologyAt.once h'.topo
  have hb1 : env.base 1 = addrOf topologyLabel := rfl
  have hov : env.load 1 16 4 = BitVec.ofNat 64 0 := load_eval (by rw [hb1]; exact honce)
  have hcTopo : cTopo.eval env = false := by
    simp only [cTopo, SBool.eval, Sym.eval, hov, CmpOp.apply, BinOp.apply]
    decide
  have hiv : env.load 2 0 1 = BitVec.ofNat 64 0 :=
    ProverX64V3Clmul.Pool.Fixups.load0_eval (show WordAt _ (env.base 2) 1 0 from h'.itW)
  have hcIn : cIn.eval env = false := by
    simp only [cIn, SBool.eval, Sym.eval, hiv, CmpOp.apply]
    decide
  obtain ⟨hrs, hmems, hks⟩ := hC_S2
  have h0 : env.regions[0]? = some (R - 8#64, 2456) := rfl
  refine walk_then hp hC_eq hwf (by simp [AllOf, Stop.RetOk]) hpc hm
    ⟨fun _ ⟨_, hc, _⟩ ↦ absurd (hc.1.symm.trans hcIn) (by decide),
      fun _ ⟨_, hc, _⟩ ↦ absurd (hc.1.symm.trans hcTopo) (by decide),
      fun s ⟨hms, _, hps⟩ ↦ ?_, trivial⟩
  have hkeep : ∀ r ∈ Reg64.rbx :: .r14 :: .r15 :: headKeep, reg s.data r = reg st.data r :=
    fun r hr ↦ ProverX64V3Clmul.Pool.Fixups.reg_of_keepsAll (fun r v h ↦ hms.regs r v h) hks hr
  have hout : ∀ q, ¬ InRange (R + BitVec.ofNat 64 704) (816 - 704) q → ¬ InRange it 1 q →
      s.data.dmem.get? q = st.data.dmem.get? q := fun q hq hq2 ↦
    head_out hwf hms (by rw [hmems]; exact chainB_ws) hq (fun _ ↦ hq2)
  have hw8 : ∀ {off : Nat} {u : Sym} {x : Nat}, off + 8 ≤ 2456 →
      (∀ i < 8, findWrite 0 (off + i) hC.S1.mem = some (u, i)) → u.eval env = BitVec.ofNat 64 x →
      x < 2 ^ 64 → WordAt s.data.dmem (R - 8#64 + BitVec.ofNat 64 off) 8 x :=
    fun hoff hw hu hx ↦ wordAt_of_write hms h0 hoff hw hu (by simpa using hx) (by decide)
  have hptr : ∀ o : Nat, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval env =
      BitVec.ofNat 64 (R + BitVec.ofNat 64 o).toNat := fun o ↦ by
    rw [renv_ptr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine .done _ (.inr ⟨hps, ?_, ?_, fun r hr ↦ hkeep r (by simp [hr]) |>.trans (h2.regs r hr),
    hms.df.trans h2.df, (hkeep .rbx (by simp)).trans h2.rbx, (hkeep .r14 (by simp)).trans h2.r14,
    (hkeep .r15 (by simp)).trans h2.r15, fun q hq hq2 ↦ ?_, ?_,
    fun q hq ↦ hms.kept_ro hwf q (h2.kept q hq), fun sb ↦ ?_, fun q hq ↦ ?_⟩)
  · rw [rspOf, hms.regs .rsp _ hrs]
    exact (renv_ptr 0).trans (BitVec.add_zero _)
  · exact fun i hi ↦ hms.kept_ro hwf _ (h'.frame i hi)
  · refine (hout q (fun hin ↦ hq ?_) hq2).trans (h2.out q hq)
    exact inRange_sub (m := 256) (n := 112) (by rwa [BitVec.add_assoc]) (by decide) (by decide)
  · have := wordAt_of_write (n := 1) (off := 0) hms (r := 2) rfl (by decide)
      (fun i hi ↦ by rw [hmems]; interval_cases i; rfl) (v := .lit 1) (x := 1) rfl (by decide)
      (by decide)
    rwa [BitVec.add_zero] at this
  · have hv : ∀ i < 8, s.data.dmem.get? (R + 1024#64 + BitVec.ofNat 64 i) =
        st.data.dmem.get? (R + 1024#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have := frame_notIn (o := 1024 + i) (lo := 704) (hi := 816) hnw hap (by omega) (by decide)
        (by decide) (by omega)
      exact hout _ this.1 this.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := hw8 (off := 704 + 8) (u := .ptr 0 ((800 + 8 : Nat) : Int)) (by decide)
        (fun i hi ↦ by rw [hmems]; interval_cases i <;> decide) (hptr 800) (BitVec.isLt _)
      rwa [fr_add] at this
    · have := hw8 (off := 808 + 8) (u := .ptr 0 ((1024 + 8 : Nat) : Int)) (by decide)
        (fun i hi ↦ by rw [hmems]; interval_cases i <;> decide) (hptr 1024) (BitVec.isLt _)
      rwa [fr_add, show (808 : Nat) = 800 + 8 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc]
        at this
    · exact h2.vBase.of_agree hv
    · show WordAt _ (R + 1024#64 + 8#64) 8 (chunkW L T)
      rw [BitVec.add_assoc, show (1024#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 1032 from rfl]
      exact frame_word_keep (o := 1032) (n := 8) (lo := 704) (hi := 816) hnw hap (by omega)
        (by omega) (by omega) (by omega) h2.vW hout
    · show WordAt _ (R + 1024#64 + 16#64) 8 (L)
      rw [BitVec.add_assoc, show (1024#64 : BitVec 64) + 16#64 = BitVec.ofNat 64 1040 from rfl]
      exact frame_word_keep (o := 1040) (n := 8) (lo := 704) (hi := 816) hnw hap (by omega)
        (by omega) (by omega) (by omega) h2.vL hout
  · obtain ⟨lo, hi, hl, hq1, hq2⟩ := rm_toNat hnw hq
    refine (frame_hole hms hwf h0 hq1 hq2 (by rw [hmems]; exact fun w hw h0' ↦ off_window hl (chainB_rm w hw h0')) ?_).trans (h2.rm q hq)
    intro w hw h0' b sz hb h1 h2'
    rcases chainB_ws w (hmems ▸ hw) with ⟨hr, -⟩ | ⟨hr, ho, hn⟩
    · exact h0' hr
    rw [hr] at hb
    simp only [env, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    unfold Apart at hap
    unfold NoWrap at hnw
    omega

/-- **`finish`'s head** (`L567` to `L583`): under the cut's facts, the machine reaches the job's
publication with the fixups' environment's chain in the frame, the task count in RBX and
`IN_TASK` set (`HeadOut`), or a panic. -/
theorem head_spec (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) {R it base : BitVec 64} {L T : Nat}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3625)) (hrsp : rspOf st.data = R)
    (h : HeadPre R it base L T st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (st'.pc = Host.addrOf (k + 3728) ∧ HeadOut R it base L T st.data st'.data)) st :=
  (head_div1 hp hpc hrsp h).bind fun _ h1 ↦ match h1 with
  | .inl hs => .done _ (.inl hs)
  | .inr ⟨hpc1, h1⟩ => (head_div2 hp h hpc1 h1).bind fun _ ⟨hpc2, h2⟩ ↦ head_tail hp h hpc2 h2

end

end ProverX64V3Clmul.Pool.FinishCall.Fix
