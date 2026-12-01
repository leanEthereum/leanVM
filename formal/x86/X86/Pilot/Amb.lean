module

public import X86.Cfg.EndStatement
public import X86.Cfg.Tac2
public import X86.Sym.FsBase
public import X86.Sym
public import X86.Code.Image

/-!
# The single-thread ambient state: `Amb`

`dispatch` runs its tasks inline only from an entry where the thread count is at most 1 and `IN_TASK` is clear
(`PoolInline.InlineEntry`). A contract of a function that reaches `dispatch` therefore asks, besides its own
precondition, `Amb K m` at its entry `m`, with `K + 8` bytes of stack window `stackWin K m` (its frames and its
callees', the return address included): a thread count of at most 1; the thread's `IN_TASK` byte (at its `%fs` base)
zero; `NUM_THREADS` data memory, not wrapping; both statics apart from each other, from the window, from the
allocator's registry and from every live block, and `IN_TASK` apart from every image item. The end statement's entry
gives it (`EndAssume.amb_of_args`), and a
caller passes it on to a callee (`Amb.sub`, `Amb.frame`): the FS base is kept by every run (`Sym.eventually_fs`,
`bindFs`, `walkThenFs`, `walk_open_fs`), the statics' bytes outside what the caller wrote, the callee's window inside
the caller's, and a block live at the call either live at the entry or new (its bytes not data memory at the entry,
so not the statics').
-/

namespace X86.Pilot

open X86 X86.Sym X86.AllocModel X86.End

@[expose] public section

section
variable [Labels] [AllocModel]

/-- **The single-thread ambient state** at an entry `m` whose stack window is `stackWin K m` (`K + 8` bytes). -/
structure Amb (K : Nat) (m : MachineData) : Prop where
  single : numThreads m ≤ 1
  inTask : m.dmem.get? (inTaskAddr m) = some 0
  num : Mapped m.dmem numThreadsAddr 8
  numNw : NoWrap numThreadsAddr 8
  numInTask : ¬ InRange numThreadsAddr 8 (inTaskAddr m)
  numWin : Apart numThreadsAddr 8 (stackWin K m) (K + 8)
  inTaskWin : ¬ InRange (stackWin K m) (K + 8) (inTaskAddr m)
  numReg : Apart numThreadsAddr 8 base size
  inTaskReg : ¬ InRange base size (inTaskAddr m)
  numLive : ∀ q n, live m.dmem q = some n → ∀ i < 8, ¬ InRange q n (numThreadsAddr + BitVec.ofNat 64 i)
  inTaskLive : ∀ q n, live m.dmem q = some n → ¬ InRange q n (inTaskAddr m)
  inTaskImg : X86.Code.image.All fun l ds _ => Apart (Labels.label l).toBitVec (usizes ds) (inTaskAddr m) 1

omit [Labels] [AllocModel] in
/-- A byte of a range is a byte of a longer one from the same start. -/
theorem inRange_mono {a p : BitVec 64} {n n' : Nat} (h : InRange a n p) (hn : n ≤ n') : InRange a n' p :=
  Nat.lt_of_lt_of_le h hn

/-- **`Amb` at a later state with a window inside**: the FS base and the statics' bytes kept, every block live at
`m'` live at `m` or new (none of its bytes data memory at `m`), and `stackWin K' m'` inside `stackWin K m`. -/
theorem Amb.sub {K K' : Nat} {m m' : MachineData} (h : Amb K m) (hfs : m'.regs.fsBase = m.regs.fsBase)
    (hnum : ∀ i < 8, m'.dmem.get? (numThreadsAddr + BitVec.ofNat 64 i) =
      m.dmem.get? (numThreadsAddr + BitVec.ofNat 64 i))
    (hin : m'.dmem.get? (inTaskAddr m) = m.dmem.get? (inTaskAddr m))
    (hlv : ∀ q n, live m'.dmem q = some n → live m.dmem q = some n ∨ ∀ p, InRange q n p → m.dmem.get? p = none)
    (hnw : (stackWin K m).toNat + (K + 8) ≤ 2 ^ 64) (hlo : (stackWin K m).toNat ≤ (stackWin K' m').toNat)
    (hhi : (stackWin K' m').toNat + (K' + 8) ≤ (stackWin K m).toNat + (K + 8)) : Amb K' m' := by
  have hia : inTaskAddr m' = inTaskAddr m := by simp only [inTaskAddr, hfs]
  have hw := h.numWin
  have hnn := h.numNw
  unfold Apart at hw
  unfold NoWrap at hnn
  refine ⟨by rw [numThreads, word_congr hnum]; exact h.single, by rw [hia, hin]; exact h.inTask,
    fun i hi => by rw [hnum i hi]; exact h.num i hi, h.numNw, by rw [hia]; exact h.numInTask,
    by unfold Apart; omega, ?_, h.numReg, by rw [hia]; exact h.inTaskReg, fun q n hq i hi hr => ?_,
    fun q n hq hr => ?_, by rw [hia]; exact h.inTaskImg⟩
  · rw [hia]
    intro hr
    apply h.inTaskWin
    rw [inRange_iff hnw]
    rw [inRange_iff (by omega)] at hr
    omega
  · rcases hlv q n hq with h1 | h1
    · exact h.numLive q n h1 i hi hr
    · have := h.num i hi
      rw [h1 _ hr] at this
      exact absurd this (by decide)
  · rw [hia] at hr
    rcases hlv q n hq with h1 | h1
    · exact h.inTaskLive q n h1 hr
    · have := h.inTask
      rw [h1 _ hr] at this
      exact absurd this (by decide)

/-- **`Amb` after writes to `X`**, a region inside the window and the registry: `Amb.sub` with the statics' bytes
from the frame. -/
theorem Amb.frame {K K' : Nat} {m m' : MachineData} (h : Amb K m) (hfs : m'.regs.fsBase = m.regs.fsBase)
    {X : BitVec 64 → Prop} (hso : SameOutside m.dmem m'.dmem X)
    (hX : ∀ p, X p → InRange (stackWin K m) (K + 8) p ∨ InRange base size p)
    (hlv : ∀ q n, live m'.dmem q = some n → live m.dmem q = some n ∨ ∀ p, InRange q n p → m.dmem.get? p = none)
    (hnw : (stackWin K m).toNat + (K + 8) ≤ 2 ^ 64) (hlo : (stackWin K m).toNat ≤ (stackWin K' m').toNat)
    (hhi : (stackWin K' m').toNat + (K' + 8) ≤ (stackWin K m).toNat + (K + 8)) : Amb K' m' := by
  have hw := h.numWin
  have hg := h.numReg
  have hnn := h.numNw
  have hb := base_nw (self := ‹AllocModel›)
  unfold Apart at hw hg
  unfold NoWrap at hnn hb
  refine h.sub hfs (fun i hi => hso _ fun hx => ?_) (hso _ fun hx => ?_) hlv hnw hlo hhi
  · have ht : (numThreadsAddr + BitVec.ofNat 64 i).toNat = numThreadsAddr.toNat + i :=
      toNat_add_ofNat _ _ (by omega)
    rcases hX _ hx with hr | hr
    · rw [inRange_iff hnw, ht] at hr
      omega
    · rw [inRange_iff hb, ht] at hr
      omega
  · rcases hX _ hx with hr | hr
    · exact h.inTaskWin hr
    · exact h.inTaskReg hr

end

/-! ## The FS base through runs -/

section
variable [XHostV]

/-- **`Eventually.bind` with the FS base**: the continuation also gets the start's FS base. -/
theorem bindFs (hx : ExtFs) {st : MachineState} {R1 R : MachineState → Prop} (h : Eventually stepX R1 st)
    (k : ∀ s, R1 s → s.data.regs.fsBase = st.data.regs.fsBase → Eventually stepX R s) : Eventually stepX R st :=
  Eventually.bind (eventually_fs hx h) fun s ⟨h1, h2⟩ => k s h1 h2

/-- **A walk run from a machine state, the FS base kept**: `walk_then`, each leaf with the FS base of the start. -/
theorem walkThenFs (hx : ExtFs) {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}
    {env : Env} (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv)
    (hwf : env.WF) (hret : AllOf (fun lf => lf.stop.RetOk env k) lv) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds env k st' → st'.data.regs.fsBase = st.data.regs.fsBase →
      Eventually stepX R st') lv) :
    Eventually stepX R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.bind (eventually_fs hx (run_reaches hp hw hwf (fun _ h => mem_of_allOf hret h) hm))
    fun st ⟨⟨lf, hlf, h⟩, hf⟩ => mem_of_allOf cont hlf st h hf

end

end

/-- `walk_open_fs hx hp w hwf hpc hm (stops [s₁, …])? [rws] [facts] as st hm hc hpc hfs`: `walk_open` by
`walkThenFs`, each leaf also with `hfs`, its FS base the start's. -/
syntax "walk_open_fs " term:max term:max term:max term:max term:max term:max
  (&" stops " "[" Lean.Parser.Tactic.simpLemma,* "]")? " [" Lean.Parser.Tactic.simpLemma,* "]" " [" term,* "]"
  " as " ident ident ident ident ident : tactic

macro_rules
  | `(tactic| walk_open_fs $hx $hp $w $hwf $hpc $hm $[stops [$ss,*]]? [$ts,*] [$fs,*] as $st $hm' $hc $hpc' $hf) => do
    let ss : Array (Lean.TSyntax `Lean.Parser.Tactic.simpLemma) := match ss with
      | some ss => ss.getElems
      | none => #[]
    `(tactic| (
      refine walkThenFs $hx $hp $w $hwf ?_ $hpc $hm ?_
      · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true, true_and, $ss,*]
        all_goals first | exact trivial | with_reducible rfl | rfl
      simp only [AllOf, and_true]
      repeat' apply And.intro
      all_goals
        intro $st:ident hl $hf:ident
        have $hm':ident := hl.1
        have $hc:ident := hl.2.1
        have $hpc':ident := hl.2.2
        clear hl
        dsimp -failIfUnchanged only at $hm':ident $hc:ident $hpc':ident
        simp -failIfUnchanged only [$ss,*] at $hpc':ident
      all_goals try (exfalso; leaf_only $hc [$ts,*] [$fs,*])))

end X86.Pilot
