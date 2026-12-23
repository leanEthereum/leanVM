module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsSite
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Site

/-!
# `step_sums`' sums dispatch: the calls' contracts for the kit (x86-64)

The job's layout from the head (`y2`: the environment's words in the frame, the buffer `g 82`, the
groups' and the folds' `Vec`s, `committed`), the output's bytes (`Bf2`, the buffer's `48 n`), the
site's facts of the result (`Val2`: the buffer holds the model's sums, `(atM c).sums`), and the two
calls' contracts in `DispSpec`'s form from `SumsDrainSpec` and `SumsInlineSpec` (`drain_conv2`,
`tramp_conv2`). The layout's frame words (code offset `o` is region `0`'s `o + 16`): `data` at
`168`, `pr` at `328`, `&fr` at `552`, `step_sums`' closure at `576`, the chunks' slice at `344`, `n`
at `320`, `groups` at `88`, the folds' `Vec` at `240`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

variable [Kraken.Labels]

/-- **The sums job's layout**, from the head's ghosts `g`, the folds' blocks `tns` and memory `d0`
(the groups' slots' pointers). -/
def y2 (c : Call) (g : Nat → BitVec 64) (tns : List (BitVec 64 × BitVec 64)) (d0 : DataMem) :
    SumsLayout where
  e := c.base + BitVec.ofNat 64 184
  pr := c.base + BitVec.ofNat 64 344
  fr := c.base + BitVec.ofNat 64 568
  f := c.base + BitVec.ofNat 64 592
  view := c.base + BitVec.ofNat 64 360
  np := c.base + BitVec.ofNat 64 336
  buf := g 82
  sh := shM c
  gv := c.base + BitVec.ofNat 64 104
  gp := g 101
  gs := groupsM c
  sps := (List.range (groupsM c).length).map (spOf g d0)
  fv := c.base + BitVec.ofNat 64 256
  fp := g 108
  tns := tns
  wts := wtsM c
  cp := g 2
  committed := c.committed

/-- The output's bytes: the buffer's `48 n`. -/
def Bf2 (c : Call) (g : Nat → BitVec 64) : BitVec 64 → Prop := InRange (g 82) (48 * nM c)

/-- **What the dispatch leaves**: the buffer holds the model's sums. -/
def Val2 (c : Call) (g : Nat → BitVec 64) (_σ : RtState) (_lines : Nat → BitVec 64 × Nat)
    (_σ' : RtState) (_lines' : Nat → BitVec 64 × Nat) (_m m' : MachineData) : Prop :=
  PairsAt (fun _ ↦ True) m'.dmem (g 82).toNat (atM c).sums

/-- **The calls' precondition** with `S` bytes of stack: `SumsMemPre`. -/
def Pre2 (S : Nat) (c : Call) (y : SumsLayout) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (m : MachineData) : Prop :=
  SumsMemPre S c.rt σ c.X.T c.X.tbs c.X.off lines y m

/-- **`drain`'s precondition** with `S` bytes of stack: `Pre2`, and the buffer apart from
`WORKER_ID`'s word and the pool's counter. -/
def Pre2D (S : Nat) (c : Call) (y : SumsLayout) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (m : MachineData) : Prop :=
  Pre2 S c y σ lines m ∧ ∀ q, InRange y.buf (48 * y.n) q →
    ¬ InRange c.X.cell 8 q ∧ ¬ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q

end

public section

variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {tns : List (BitVec 64 × BitVec 64)}
  {d0 : DataMem}

omit [Kraken.Labels] in
theorem y2_n : (y2 c g tns d0).n = nM c := rfl

omit [Kraken.Labels] in
theorem y2_sums : (y2 c g tns d0).sums = (atM c).sums := rfl

/-- The task count, `⌈n / 512⌉`, is `n / 512`. -/
theorem y2_tasks (he : Entry c) : (y2 c g tns d0).tasks = n2 c := by
  have hge := nM_ge he
  have hmod := nM_mod he
  show (nM c + min 512 (nM c) - 1) / min 512 (nM c) = nM c / 512
  rw [Nat.min_eq_left hge]
  omega

/-- The job is the site's. -/
theorem sumsJob_y2 (he : Entry c) : sumsJob (y2 c g tns d0) = K2.job c (n2 c) := by
  show (⟨_, _, (y2 c g tns d0).tasks, _⟩ : Job) = _
  rw [y2_tasks he]
  rfl

end

public section

variable [Host] {c : Call}

/-- **`drain`'s contract for the kit** from `SumsDrainSpec`. -/
theorem drain_conv2 (he : Entry c) {Sd : Nat}
    (hdr : SumsDrainSpec c.rt Sd c.X.T c.X.tbs c.X.off c.X.cell) (g : Nat → BitVec 64)
    (tns : List (BitVec 64 × BitVec 64)) (d0 : DataMem) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd c.X.T (K2.job c (n2 c)) c.X.cell 0 c.X.w0 m ∧
        Pre2D (Sd + drainFrame) c (y2 c g tns d0) σ lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame)
        (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8) (Bf2 c g) c.rt σ c.X.T c.X.tbs
        c.X.off lines (Val2 c g) m m') := fun m ⟨hdp, hpre, hap⟩ ↦
  (hdr σ lines (y2 c g tns d0) c.X.w0 m ⟨by rw [sumsJob_y2 he]; exact hdp, hpre, hap⟩).mono
    fun _ h ↦ h.imp_left fun ⟨h1, h2, hsv, hdf, σ', lines', hst, hpa, hso⟩ ↦
      ⟨h1, h2, hsv, hdf, σ', lines', hst, hso, hpa⟩

/-- **The trampoline's contract for the kit** from `SumsInlineSpec`. -/
theorem tramp_conv2 (he : Entry c) {Si : Nat}
    (hin : SumsInlineSpec c.rt Si c.X.T c.X.tbs c.X.off c.X.cell) (g : Nat → BitVec 64)
    (tns : List (BitVec 64 × BitVec 64)) (d0 : DataMem) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) :
    SpecOrStop (Kraken.label! K2.tramp)
      (fun m ↦ reg m .rdi = K2.e c ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 (n2 c) ∧
        0 < n2 c ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
        WordAt m.dmem c.X.cell 8 c.X.w0 ∧ c.X.w0 < c.X.T ∧ Pre2 Si c (y2 c g tns d0) σ lines m)
      (DispPost Si (fun _ ↦ False) (Bf2 c g) c.rt σ c.X.T c.X.tbs c.X.off lines (Val2 c g)) :=
  fun m ⟨h1, h2, h3, _, h5, h6, h7, h8, h9, hpre⟩ ↦
  (hin σ lines (y2 c g tns d0) c.X.w0 m
    ⟨h1, h2, by rw [y2_tasks he]; exact h3, h5, h6, h7, h8, h9, hpre⟩).mono
    fun _ h ↦ h.imp_left fun ⟨e1, e2, hsv, hdf, σ', lines', hst, hpa, hso⟩ ↦
      ⟨e1, e2, hsv, hdf, σ', lines', hst, hso, hpa⟩

omit [Host] in
/-- At least one task: `n ≥ 512`. -/
theorem n2_pos [Kraken.Labels] (he : Entry c) : 0 < n2 c := by
  have := nM_ge he
  show 0 < nM c / 512
  omega

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.drain_conv2
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.tramp_conv2

end ProverX64V3Clmul.KeccakGkr.Prove
