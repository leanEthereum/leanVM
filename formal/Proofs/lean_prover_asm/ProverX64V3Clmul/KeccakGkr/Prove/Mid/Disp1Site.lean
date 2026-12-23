module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FoldsSpec
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispEnter
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1State

/-!
# `map_collect`'s `BitFold`s dispatch as a site of the kit (x86-64)

The dispatch from the head (`c746`, `IN_TASK`'s test) to the clear's end (`c883`) as the kit's site
(`DispKitPub`, `DispKitJoin`):

- `K1`: the site's numbers (directive indices of `WitnessProve.code`; code offset `o` of RSP is
  region `0`'s `o + 16`): `IN_TASK`'s address at code `32` (`itO`, a head slot), the lock's at `48`, the poison flag at
  `56`; `drain`'s call at `801`, the trampoline's at `880`, the clear at `881`;
- `yOf c g d`: the job's layout from the head (`FoldsLayout`): the environment's words in the
  frame, the groups (`g 101`, their slots' pointers read from `d`), the weight slices;
- `Bf1`, `Val1`, `Pre1`: the output's bytes (the buffer), what the dispatch leaves (a `BitFold` per
  slot whose blocks are new blocks of the run, `NewBlocks`, pairwise apart) and the calls'
  precondition (`FoldsMemPre`, memory kept from the head);
- `drain_conv`, `tramp_conv`: `FoldsDrainSpec` and `FoldsInlineSpec` as the contracts `DispSpec`
  takes.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

variable [Kraken.Labels]

/-- **The `BitFold`s' dispatch site.** -/
def K1 : DispSite where
  head := 746
  inl := 874
  back := 802
  tback := 881
  clear := 881
  done := 883
  itS := .bin .add .W64 (.reg .rax) (.label ProverX64V3Clmul.Mle.FillTab.inTaskDtpoff)
  nS := .reg .r14
  data := 344
  vt := foldsVt
  tramp := foldsTramp
  slots := [(48, 8, .it), (64, 8, .lock), (72, 4, .zero)]
  hslots := [(48, 8, .it)]
  headRegs := [(.rbp, .word 16)]
  callRegs := [(.r14, .kept .r14)]
  outRegs := [(.r13, .it), (.r14, .kept .r14), (.r15, .lea 104), (.rbp, .word 16)]
  itO := 48

/-- Group `i`'s slots' pointer, read from the groups' buffer `g 101` in `d`. -/
def spOf (g : Nat → BitVec 64) (d : DataMem) (i : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (wordOf d (g 101 + BitVec.ofNat 64 (24 * i + 8)) 8)

/-- **The job's layout** from the head's data `d`: the environment's words in the frame (`data` at
code `328`, the `for_each` closure at `240`, `base` at `168`, `step_sums`' closure at `176`), the
buffer (`g 108`), the groups' `Vec` (code `88`) and buffer (`g 101`), the weight slices (code
`1032`: `committed_weights`' `g 61`, `block_weights`' `g 54`). -/
def yOf (c : Call) (g : Nat → BitVec 64) (d : DataMem) : FoldsLayout where
  e := c.base + BitVec.ofNat 64 344
  clo := c.base + BitVec.ofNat 64 256
  bp := c.base + BitVec.ofNat 64 184
  f := c.base + BitVec.ofNat 64 192
  buf := g 108
  gv := c.base + BitVec.ofNat 64 104
  gp := g 101
  gs := groupsM c
  sps := (List.range (groupsM c).length).map (spOf g d)
  wa := c.base + BitVec.ofNat 64 1048
  wps := [g 61, g 54]
  wts := wtsM c

/-- The output's bytes: the buffer's `56 n`. -/
def Bf1 (c : Call) (g : Nat → BitVec 64) : BitVec 64 → Prop := InRange (g 108) (56 * nG c)

/-- **What the dispatch leaves**, from the runtime `σ` with the lines `lines` (at the head's `d0`) to
`σ'`, `lines'`: for some blocks `tns`, slot `i` of the buffer holds group `i`'s `BitFold` in `m'`,
its rows not empty; the blocks new blocks of the run, pairwise apart. -/
def Val1 (c : Call) (y : FoldsLayout) (d0 : MachineData) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat)
    (_m m' : MachineData) : Prop :=
  ∃ tns : List (BitVec 64 × BitVec 64), tns.length = y.n ∧
    (∀ i < y.n,
      FoldAt m'.dmem (y.buf + BitVec.ofNat 64 (56 * i)) (y.row (y.gs.getD i (0, [])))
        (tns.getD i (0, 0)).1 (tns.getD i (0, 0)).2 ∧
      0 < (y.row (y.gs.getD i (0, []))).size / 8) ∧
    NewBlocks c σ lines d0 σ' lines' (foldsBl y tns) ∧
    (foldsBl y tns).Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2)

/-- **The calls' precondition** with `S` bytes of stack: the job's memory and runtime
(`FoldsMemPre`), memory kept from the head's `d0`. -/
def Pre1 (S : Nat) (c : Call) (y : FoldsLayout) (d0 : MachineData) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  FoldsMemPre S c.rt σ c.X.T c.X.tbs c.X.off lines y m ∧ Kept d0.dmem m.dmem

end

public section

variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
/-- `Apart` is symmetric. -/
theorem apart_symm' {a b : BitVec 64 × Nat} (h : Apart a.1 a.2 b.1 b.2) : Apart b.1 b.2 a.1 a.2 :=
  ProverX64V3Clmul.Trace.apart_symm h

omit [Kraken.Labels] in
/-- Two distinct members of a list of pairwise apart blocks are apart. -/
theorem apart_of_mem {l : List Region} (h : l.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2)
    {a b : Region} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : Apart a.1 a.2 b.1 b.2 := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with ha1 | ha1 <;> rcases List.mem_cons.mp hb with hb1 | hb1
    · exact absurd (ha1.trans hb1.symm) hne
    · exact ha1 ▸ hx b hb1
    · exact hb1 ▸ apart_symm' (hx a ha1)
    · exact ih hxs ha1 hb1

/-- **The blocks a dispatch hands out** (`FoldsPost`'s) are new blocks of the run, from the head's
`d0` whose memory the call's entry `m` kept. -/
theorem newBlocks_of_post {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat}
    {d0 m m' : MachineData} {bl : List Region} (hk : Kept d0.dmem m.dmem)
    (hst : RtStep c.rt c.X.T c.X.tbs c.X.off σ lines σ' lines' m m')
    (hbl : ∀ b ∈ bl, b ∈ σ'.live ∧ (b ∉ σ.live ∨ ∃ i < c.X.T, b = lineBlock (lines i)) ∧
      ∀ i < c.X.T, b ≠ lineBlock (lines' i)) :
    NewBlocks c σ lines d0 σ' lines' bl := by
  intro b hb
  obtain ⟨hl', hold, hnl⟩ := hbl b hb
  obtain ⟨hrt, htls, -, -, -, hnew⟩ := hst
  obtain ⟨-, hla, -⟩ := hrt
  refine ⟨hl', fun p hp ↦ ⟨?_, fun i hi hin ↦ ?_⟩⟩
  · rcases hold with hn | ⟨i, hi, rfl⟩
    · rcases hnew b hl' hn p hp with h | h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        cases h0 : d0.dmem.get? p with
        | none => rfl
        | some _ =>
          have := hk p (by rw [h0]; rfl)
          rw [Option.isNone_iff_eq_none.mp h] at this
          cases this
      · exact .inr (.inr h)
    · exact .inr (.inr ⟨i, hi, hp⟩)
  · -- `p` in a new line: that line is live, apart from `b`.
    have hpos : 0 < (lines' i).2 := by
      rcases Nat.eq_zero_or_pos (lines' i).2 with h0 | h0
      · exfalso
        simp only [lineBlock, h0, Nat.mul_zero] at hin
        exact Nat.not_lt_zero _ hin
      · exact h0
    have hlive := (htls i hi).2.1 hpos
    have hap : Apart b.1 b.2 (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 :=
      apart_of_mem hla.2.1 hl' hlive (hnl i hi)
    exact ProverX64V3Clmul.Runtime.not_inRange_of_apart hap (hla.2.2 b hl').2.1
      (hla.2.2 _ hlive).2.1 hin hp

/-- **`FoldsPost` as the kit's `DispPost`**, from an entry `m` whose memory kept the head's. -/
theorem dispPost_of {S : Nat} {X : BitVec 64 → Prop} {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} {y : FoldsLayout} {d0 m m' : MachineData}
    (hk : Kept d0.dmem m.dmem)
    (h : FoldsPost S X c.rt σ c.X.T c.X.tbs c.X.off lines y m m') :
    DispPost S X (InRange y.buf (56 * y.n)) c.rt σ c.X.T c.X.tbs c.X.off lines
      (Val1 c y d0) m m' := by
  obtain ⟨hsv, hdf, σ', lines', tns, hlen, hst, hf, hbl, hpw, hso⟩ := h
  exact ⟨hsv, hdf, σ', lines', hst, hso, tns, hlen, hf, newBlocks_of_post hk hst hbl, hpw⟩

end

public section

variable [Host] {c : Call}

/-- **`drain`'s contract for the kit** from `FoldsDrainSpec`, the job the site's. -/
theorem drain_conv {Sd : Nat} (hdr : FoldsDrainSpec c.rt Sd c.X.T c.X.tbs c.X.off c.X.cell)
    (g : Nat → BitVec 64) (d0 : MachineData) (σ : RtState) (lines : Nat → BitVec 64 × Nat) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd c.X.T (K1.job c (nG c)) c.X.cell 0 c.X.w0 m ∧
        Pre1 (Sd + drainFrame) c (yOf c g d0.dmem) d0 σ lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame)
        (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8) (Bf1 c g) c.rt σ c.X.T c.X.tbs
        c.X.off lines (Val1 c (yOf c g d0.dmem) d0) m m') := fun m ⟨hdp, hpre, hk⟩ ↦
  (hdr σ lines (yOf c g d0.dmem) c.X.w0 m ⟨hdp, hpre⟩).mono fun _ h ↦
    h.imp_left fun ⟨h1, h2, hq⟩ ↦ ⟨h1, h2, dispPost_of hk hq⟩

/-- **The trampoline's contract for the kit** from `FoldsInlineSpec`. -/
theorem tramp_conv {Si : Nat} (hin : FoldsInlineSpec c.rt Si c.X.T c.X.tbs c.X.off c.X.cell)
    (g : Nat → BitVec 64) (d0 : MachineData) (σ : RtState) (lines : Nat → BitVec 64 × Nat) :
    SpecOrStop (Kraken.label! K1.tramp)
      (fun m ↦ reg m .rdi = K1.e c ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 (nG c) ∧
        0 < nG c ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
        WordAt m.dmem c.X.cell 8 c.X.w0 ∧ c.X.w0 < c.X.T ∧
        Pre1 Si c (yOf c g d0.dmem) d0 σ lines m)
      (DispPost Si (fun _ ↦ False) (Bf1 c g) c.rt σ c.X.T c.X.tbs c.X.off lines
        (Val1 c (yOf c g d0.dmem) d0)) :=
  fun m ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hpre, hk⟩ ↦
  (hin σ lines (yOf c g d0.dmem) c.X.w0 m ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hpre⟩).mono
    fun _ h ↦ h.imp_left fun ⟨e1, e2, hq⟩ ↦ ⟨e1, e2, dispPost_of hk hq⟩

end

public section

variable [Kraken.Labels] {c : Call}

/-- With no group, the dispatch leaves nothing: `Val1` of the head's memory. -/
theorem val1_empty (h0 : nG c = 0) (g : Nat → BitVec 64) (d0 : MachineData) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) : Val1 c (yOf c g d0.dmem) d0 σ lines σ lines d0 d0 :=
  ⟨[], by simp [yOf, FoldsLayout.n, h0], fun i hi ↦ absurd hi (by simp [yOf, FoldsLayout.n, h0]),
    fun b hb ↦ by simp [foldsBl] at hb, by simp [foldsBl]⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove
