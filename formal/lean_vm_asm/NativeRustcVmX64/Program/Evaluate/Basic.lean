module

public import NativeRustcVmX64.Program.Evaluate.Exec
public import NativeRustcVm.Program.Evaluate
public import NativeRustcVmX64.Spec.Program
public import NativeRustcVmX64.Transcript.Frame
public import NativeRustcVm.Arrays.ReadLemmas

/-!
# `evaluate`: its layout, its values, its reads (x86-64)

From the entry state `m0` (`out` RDI, the words RSI, RDX, the point RCX, R8, `low` R9, the `Scaled`
the stack word): the precondition's parts (`P`), the windows (`rsE`: `out`, the words' word `4`,
the stack word, `low`, the `Scaled`) and their layout (`lay`), the template variables' values
(`vv` of a record `Ev`), the aliases (`al_ok`), the reads of the read-only windows (`load2`,
`load3`), and the frame's slots (`slot`).
-/

namespace NativeRustcVmX64.Program.Evaluate

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Ring NativeVm.Model
open NativeRustcVm.Program.Evaluate
open NativeRustcVm (wordOf wordsOf ewOf ewsOf WordAt EWAt EWsAt)

@[expose] public section

/-- The stack `evaluate` uses. -/
abbrev NE : Nat := programEvaluateStack

/-- The arguments. -/
abbrev oA (m0 : MachineData) : BitVec 64 := reg m0 .rdi
abbrev wA (m0 : MachineData) : BitVec 64 := reg m0 .rsi
abbrev wN (m0 : MachineData) : Nat := (reg m0 .rdx).toNat
abbrev pA (m0 : MachineData) : BitVec 64 := reg m0 .rcx
abbrev pN (m0 : MachineData) : Nat := (reg m0 .r8).toNat
abbrev lA (m0 : MachineData) : BitVec 64 := reg m0 .r9
abbrev sA (m0 : MachineData) : BitVec 64 := stackArg m0 0
abbrev argA (m0 : MachineData) : BitVec 64 := rspOf m0 + 8#64

/-- `low`'s bytes, the `Scaled`'s. -/
abbrev nL : Nat := 16 * lowCount
abbrev nS : Nat := NativeRustcVm.Field.scaledBytes

/-- The windows: `out`, the words' word `4`, the stack word, `low`, the `Scaled`. -/
abbrev rsE (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(oA m0, 24), (wA m0 + BitVec.ofNat 64 32, 8), (argA m0, 8), (lA m0, nL), (sA m0, nS)]

/-- The precondition's parts. -/
structure P (m0 : MachineData) : Prop where
  st : StackOk m0 NE
  args : ArgsOk m0 1
  hdr : programHeader ≤ wN m0
  w : AreaOk m0 (wA m0) (8 * wN m0) NE
  p : SliceOk m0 (pA m0) (reg m0 .r8) NE
  l : AreaOk m0 (lA m0) nL NE
  s : AreaOk m0 (sA m0) nS NE
  o : AreaOk m0 (oA m0) 24 NE
  wArg : Apart (wA m0) (8 * wN m0) (argA m0) 8
  lArg : Apart (lA m0) nL (argA m0) 8
  sArg : Apart (sA m0) nS (argA m0) 8
  oArg : Apart (oA m0) 24 (argA m0) 8
  ow : Apart (oA m0) 24 (wA m0) (8 * wN m0)
  op : Apart (oA m0) 24 (pA m0) (16 * pN m0)
  ol : Apart (oA m0) 24 (lA m0) nL
  os : Apart (oA m0) 24 (sA m0) nS
  lw : Apart (lA m0) nL (wA m0) (8 * wN m0)
  lp : Apart (lA m0) nL (pA m0) (16 * pN m0)
  ls : Apart (lA m0) nL (sA m0) nS
  sw : Apart (sA m0) nS (wA m0) (8 * wN m0)
  sp : Apart (sA m0) nS (pA m0) (16 * pN m0)

theorem P.intro {m0 : MachineData} (h : ProgramEvaluatePre m0) : P m0 :=
  let ⟨st, args, hdr, w, p, l, s, o, wArg, lArg, sArg, oArg, ow, op, ol, os, lw, lp, ls, sw, sp⟩ :=
    h
  ⟨st, args, hdr, w, p, l, s, o, wArg, lArg, sArg, oArg, ow, op, ol, os, lw, lp, ls, sw, sp⟩

/-- The values of the loop's variables (`Exec`'s variables `6`, `7`, `14` to `23`). -/
structure Ev where
  r6 : BitVec 64 := 0
  r7 : BitVec 64 := 0
  lowN : BitVec 64 := 0
  size : BitVec 64 := 0
  hp : BitVec 64 := 0
  hn : BitVec 64 := 0
  blk : BitVec 64 := 0
  t0 : BitVec 64 := 0
  t1 : BitVec 64 := 0
  w0 : BitVec 64 := 0
  w1 : BitVec 64 := 0
  nb : BitVec 64 := 0

/-- The variables' values: the pushed registers, the arguments, then `s`'s. -/
def vv (m0 : MachineData) (s : Ev) : Nat → BitVec 64
  | 0 => reg m0 .rbp
  | 1 => reg m0 .r15
  | 2 => reg m0 .r14
  | 3 => reg m0 .r13
  | 4 => reg m0 .r12
  | 5 => reg m0 .rbx
  | 6 => s.r6
  | 7 => s.r7
  | 8 => reg m0 .rsi
  | 9 => reg m0 .rdx
  | 10 => reg m0 .rcx
  | 11 => reg m0 .r8
  | 12 => reg m0 .r9
  | 13 => reg m0 .rdi
  | 14 => s.lowN
  | 15 => s.size
  | 16 => s.hp
  | 17 => s.hn
  | 18 => s.blk
  | 19 => s.t0
  | 20 => s.t1
  | 21 => s.w0
  | 22 => s.w1
  | 23 => s.nb
  | _ => 0

end

public section

variable {m0 : MachineData}

theorem envS_vars [Labels] {F : Nat} {rs : List (BitVec 64 × Nat)} {vals : Nat → BitVec 64}
    {m : MachineData} {ret : BitVec 64} : (envS m0 m F rs vals ret).vars = vals := rfl

/-! ## The layout -/

theorem wN_le (h : P m0) : wN m0 ≤ 2 ^ 61 := by
  have := h.w.1.2
  unfold NoWrap at this
  omega

theorem arg_toNat (h : P m0) : (argA m0).toNat = (rspOf m0).toNat + 8 := by
  have := h.args.2
  exact NativeRustcVm.toNat_add_ofNat (by omega)

theorem lay (h : P m0) : Lay m0 144 NE (rsE m0) := by
  have hst := h.st
  have hN : NE ≤ (rspOf m0).toNat := hst.1
  have hb := stackBelow_toNat (m := m0) hN
  have ha := arg_toNat h
  have harg := h.args
  have hw4 : (wA m0 + BitVec.ofNat 64 32).toNat = (wA m0).toNat + 32 := by
    have := h.w.1.2; have := h.hdr
    unfold NoWrap at *; simp only [programHeader] at *
    exact NativeRustcVm.toNat_add_ofNat (by omega)
  have hwin : Mapped m0.dmem (wA m0 + BitVec.ofNat 64 32) 8 := fun i hi ↦ by
    rw [NativeRustcVm.addr_add_add]
    exact h.w.1.1 _ (by have := h.hdr; simp only [programHeader] at this; omega)
  refine ⟨hst, by decide, by decide, ⟨⟨h.o.1.1, h.o.1.2, h.o.2⟩,
    ⟨hwin, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨h.l.1.1, h.l.1.2, h.l.2⟩, ⟨h.s.1.1, h.s.1.2, h.s.2⟩, trivial⟩, ?_⟩
  · have := h.w.1.2; have := h.hdr
    unfold NoWrap at *; simp only [programHeader] at *; omega
  · have := h.w.2
    unfold OffStack Apart at this; unfold Apart
    have := h.hdr; simp only [programHeader] at *; omega
  · intro i hi
    rw [show argA m0 + BitVec.ofNat 64 i = rspOf m0 + 8#64 + BitVec.ofNat 64 (8 * 0 + i) by simp]
    exact harg.1 _ (by omega)
  · show (argA m0).toNat + 8 ≤ 2 ^ 64
    rw [ha]; have := harg.2; omega
  · right; rw [ha, hb]; omega
  · have hw := h.w.1.2; have := h.hdr
    unfold NoWrap at hw; simp only [programHeader] at *
    have aw : Apart (oA m0) 24 (wA m0 + BitVec.ofNat 64 32) 8 := by
      have := h.ow; unfold Apart at *; omega
    have argw : Apart (wA m0 + BitVec.ofNat 64 32) 8 (argA m0) 8 := by
      have := h.wArg; unfold Apart at *; omega
    have lw : Apart (wA m0 + BitVec.ofNat 64 32) 8 (lA m0) nL := by
      have := h.lw; unfold Apart at *; omega
    have sw : Apart (wA m0 + BitVec.ofNat 64 32) 8 (sA m0) nS := by
      have := h.sw; unfold Apart at *; omega
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨aw, h.oArg, h.ol, h.os⟩, ⟨argw, lw, sw⟩,
      ⟨NativeRustcVm.Apart.symm h.lArg, NativeRustcVm.Apart.symm h.sArg⟩, h.ls⟩


/-! ## Aliases -/

theorem frame152 : stackBelow m0 144 + BitVec.ofInt 64 152 = argA m0 := by
  rw [show (152 : Int) = ((144 + 8 : Nat) : Int) from rfl, Field.frame_rsp]

/-- The aliases `al` hold in every state's environment. -/
theorem al_ok [Labels] {m : MachineData} {s : Ev} {ret : BitVec 64} :
    ∀ x r o, al.lookup x = some (r, o) →
      x.eval (envS m0 m 144 (rsE m0) (vv m0 s) ret) =
        (envS m0 m 144 (rsE m0) (vv m0 s) ret).base r + BitVec.ofInt 64 o := by
  refine alOk_cons (by simp [Sym.eval, Env.base]; rfl) (alOk_cons ?_
    (alOk_cons ?_ (alOk_cons (by simp [Sym.eval, Env.base]; rfl) alOk_nil)))
  · show reg m0 .rsi = wA m0 + BitVec.ofNat 64 32 + BitVec.ofInt 64 (-32)
    rw [BitVec.add_assoc]
    simp
  · show stackBelow m0 144 + BitVec.ofInt 64 152 = argA m0 + BitVec.ofInt 64 0
    rw [frame152]
    simp

/-! ## Reads of the read-only windows -/

section
variable [Labels] {T : SState} {vals : Nat → BitVec 64} {m : MachineData}

/-- **The words' word `4`** (region `2`). -/
theorem load2 (h : P m0) (hB : Bnd m0 144 NE (rsE m0) wr T vals m) {vals' : Nat → BitVec 64}
    (ret : BitVec 64) :
    (envS m0 m 144 (rsE m0) vals' ret).load 2 0 8 =
      (wordOf m0.dmem (wA m0 + BitVec.ofNat 64 32)).toBitVec := by
  rw [load_eq_wordOf]
  show (wordOf m.dmem (wA m0 + BitVec.ofNat 64 32 + BitVec.ofNat 64 0)).toBitVec = _
  rw [NativeRustcVm.addr_add_zero]
  exact congrArg UInt64.toBitVec (NativeRustcVm.wordOf_congr fun i hi ↦
    (lay h).ro_same hB (r := 1) rfl rfl (j := i) (by omega))

/-- **The stack word** (region `3`): the `Scaled`'s address. -/
theorem load3 (h : P m0) (hB : Bnd m0 144 NE (rsE m0) wr T vals m) {vals' : Nat → BitVec 64}
    (ret : BitVec 64) : (envS m0 m 144 (rsE m0) vals' ret).load 3 0 8 = sA m0 := by
  rw [load_eq_wordOf]
  show (wordOf m.dmem (argA m0 + BitVec.ofNat 64 0)).toBitVec =
    (wordOf m0.dmem (rspOf m0 + BitVec.ofNat 64 (8 + 8 * 0))).toBitVec
  rw [NativeRustcVm.addr_add_zero]
  exact congrArg UInt64.toBitVec (NativeRustcVm.wordOf_congr fun i hi ↦
    (lay h).ro_same hB (r := 2) rfl rfl (j := i) (by omega))

end

/-- The writable windows' bytes are `out`'s, `low`'s, the `Scaled`'s. -/
theorem outs_rsE {q : BitVec 64} (h : outsOf (rsE m0) wr q) :
    InRange (oA m0) 24 q ∨ InRange (lA m0) nL q ∨ InRange (sA m0) nS q := by
  obtain ⟨i, e, hw, he, hin⟩ := h
  rcases i with _ | _ | _ | _ | _ | i <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.some.injEq, reduceCtorEq] at he
  · subst he; exact .inl hin
  · simp [wr] at hw
  · simp [wr] at hw
  · subst he; exact .inr (.inl hin)
  · subst he; exact .inr (.inr hin)

/-- An address apart from the stack and from the writable windows. -/
def Free (m0 : MachineData) (q : BitVec 64) : Prop :=
  ¬InRange (stackBelow m0 NE) NE q ∧ ¬outsOf (rsE m0) wr q

/-- Memory at the free addresses is the entry's. -/
def Same (m0 m : MachineData) : Prop := ∀ q, Free m0 q → m.dmem.get? q = m0.dmem.get? q

theorem same_of_bnd [Labels] {T : SState} {vals : Nat → BitVec 64} {m : MachineData}
    (hB : Bnd m0 144 NE (rsE m0) wr T vals m) : Same m0 m :=
  fun q hq ↦ hB.same q fun h ↦ h.elim hq.1 hq.2

/-- **A block keeps them.** -/
theorem same_block [Labels] (h : P m0) {T S : SState} {vals : Nat → BitVec 64} {ret : BitVec 64}
    {m mc : MachineData} (hB : Bnd m0 144 NE (rsE m0) wr T vals m)
    (hm : Match (envS m0 m 144 (rsE m0) vals ret) S mc)
    (hwr : S.mem.all (writeOk 144 ((144 + 8) :: (rsE m0).map Prod.snd) wr) = true) :
    Same m0 mc := fun q hq ↦ by
  rw [hm.get?_mem0 ((lay h).wf hB.kept) fun hW ↦ ?_]
  · exact same_of_bnd hB q hq
  · rcases (lay h).written hwr hW with h1 | h1
    · exact hq.1 h1
    · exact hq.2 h1

/-- **A callee keeps them**, writing only its stack and `W`. -/
theorem same_callee (h : P m0) {mc m' : MachineData} (hs : Same m0 mc)
    (hsp : rspOf mc = stackBelow m0 144) {S : Nat} (hS : 144 + S ≤ NE) {W : BitVec 64 → Prop}
    (hq : SameOutside mc.dmem m'.dmem (fun q ↦ InRange (stackBelow mc S) S q ∨ W q))
    (hW : ∀ q, W q → ¬Free m0 q) : Same m0 m' := fun q hfq ↦ by
  rw [← hs q hfq]
  refine hq q fun hin ↦ hin.elim (fun h1 ↦ hfq.1 ?_) fun h2 ↦ hW q h2 hfq
  exact (NativeRustcVmX64.Transcript.inRange_callee hsp h.st.2.1 h.st.1 hS h1).1

/-- The words' bytes are free. -/
theorem free_w (h : P m0) {i : Nat} (hi : i < 8 * wN m0) : Free m0 (wA m0 + BitVec.ofNat 64 i) := by
  have hnw := h.w.1.2
  refine ⟨NativeRustcVm.Apart.not_inRange_add h.w.2 hnw ?_ hi ∘
    (fun h1 ↦ Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)), fun ho ↦ ?_⟩
  · exact noWrap_stackBelow h.st
  rcases outs_rsE ho with ho | ho | ho
  · exact NativeRustcVm.Apart.not_inRange_add (NativeRustcVm.Apart.symm h.ow) hnw h.o.1.2 hi ho
  · exact NativeRustcVm.Apart.not_inRange_add (NativeRustcVm.Apart.symm h.lw) hnw h.l.1.2 hi ho
  · exact NativeRustcVm.Apart.not_inRange_add (NativeRustcVm.Apart.symm h.sw) hnw h.s.1.2 hi ho

/-- The point's bytes are free. -/
theorem free_p (h : P m0) {i : Nat} (hi : i < 16 * pN m0) : Free m0 (pA m0 + BitVec.ofNat 64 i) := by
  have hnw := h.p.1.2
  refine ⟨NativeRustcVm.Apart.not_inRange_add h.p.2 hnw ?_ hi ∘
    (fun h1 ↦ Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)), fun ho ↦ ?_⟩
  · exact noWrap_stackBelow h.st
  rcases outs_rsE ho with ho | ho | ho
  · exact NativeRustcVm.Apart.not_inRange_add (NativeRustcVm.Apart.symm h.op) hnw h.o.1.2 hi ho
  · exact NativeRustcVm.Apart.not_inRange_add (NativeRustcVm.Apart.symm h.lp) hnw h.l.1.2 hi ho
  · exact NativeRustcVm.Apart.not_inRange_add (NativeRustcVm.Apart.symm h.sp) hnw h.s.1.2 hi ho

/-- **The program** read in a state that keeps the free addresses. -/
theorem prog_same (h : P m0) {m : MachineData} (hs : Same m0 m) :
    progOf m (reg m0 .rsi) (reg m0 .rdx) = progOf m0 (reg m0 .rsi) (reg m0 .rdx) := by
  unfold progOf
  rw [NativeRustcVm.wordsOf_congr (d := m0.dmem) (d' := m.dmem) fun j hj ↦
    hs _ (free_w h (i := j) hj)]

/-- **The point's elements** `j` to `j + c` read in such a state. -/
theorem point_same (h : P m0) {m : MachineData} (hs : Same m0 m) {j c : Nat}
    (hjc : j + c ≤ pN m0) :
    ewsOf m.dmem (pA m0 + BitVec.ofNat 64 (16 * j)) c =
      ewsOf m0.dmem (pA m0 + BitVec.ofNat 64 (16 * j)) c := by
  refine NativeRustcVm.ewsOf_congr fun i hi ↦ ?_
  rw [NativeRustcVm.addr_add_add]
  exact hs _ (free_p h (by omega))

end

end NativeRustcVmX64.Program.Evaluate

/-- The links' values, each by `rfl`; what `rfl` does not close is left. -/
macro "wl" : tactic => `(tactic|
  (simp only [List.cons_append, List.nil_append, List.forall_mem_cons]
   try and_intros
   all_goals (first
     | exact fun _ h ↦ nomatch h
     | rfl
     | skip)))
