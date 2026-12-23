module

public import ProverAsm.Bus.X64.Products.Chunks.FoldScalar.Call

/-!
# `fold_scalar`'s trampoline: a task's run (x86-64)

`task_step`: from the task loop's head (`LoopAt`) at task `t`, the next task's head or the
epilogue (`Next`), or a stop entry (the window's).

- The head's environment (`headEnv`): its regions, read-only list, base and memory as lemmas
  (`headEnv_regions` …), never unfolded; it is well formed (`head_wf`) and matches the head's
  symbolic state (`head_match`), its loads the view's and the chain's words (`HeadOk`, `head_ok`).
- `head_call`: `b6` checks the width, `b7` picks the 64- or the 32-bit `div`, which counts the
  tasks; `b3`, `b4` (`from_l9`) compute the chunk and call the window (`CallAt`).
- `after_call`: the window (`FoldWindowSpec`, from `call_pre`) writes task `t`'s values
  (`ChunksView.Done.step`); `b5` takes the next task or the epilogue.
-/

namespace ProverAsm.Bus.X64.Products.FoldScalarTramp

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Bus.GkrQuaternaryLayerStateClosure0
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Model.Gkr ProverAsm.Bus.X64.Products.ChunksArith
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Calib (stackBelow_toNat)

@[expose] public section

/-- After task `t`: the next task's head, or the epilogue after the last. -/
def Next [Host] (k S : Nat) (y : ChunksView) (vs : Nat → List E) (cl : Claim) (m : MachineData)
    (t : Nat) (st : MachineState) : Prop :=
  (t + 1 < cl.stop ∧ LoopAt k S y vs cl m (t + 1) st) ∨ (t + 1 = cl.stop ∧ EpiAt k S y vs cl m st)

/-- At the window's call of task `t`, from the head's memory `d0`: its entry, the return to `b5`,
its stack 32 bytes below the trampoline's entry RSP, its arguments (the environment `e`, the first
row `t R`, the chunk and its length), the next task in R15, the claim's end in RBX, memory `d0`'s
but for the return address. -/
structure CallAt [Host] (k : Nat) (m : MachineData) (y : ChunksView) (e : BitVec 64) (R : Nat)
    (cl : Claim) (t : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! foldWindowLabel
  ret : retOf st.data = Host.addrOf (k + b5Offset)
  sp : rspOf st.data = stackBelow m 32
  di : reg st.data .rdi = e
  si : reg st.data .rsi = BitVec.ofNat 64 (t * R)
  dx : reg st.data .rdx = off y.dst (24 * (y.chunk t).1)
  cx : reg st.data .rcx = BitVec.ofNat 64 (min (y.len - y.width * t) y.width)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (t + 1)
  bx : reg st.data .rbx = BitVec.ofNat 64 cl.stop
  r14 : reg st.data .r14 = y.w0
  kp : ∀ r ∈ [Reg64.rbp, .r12, .r13], reg st.data r = reg m r
  so : SameOutside d0 st.data.dmem (InRange (stackBelow m 32) 8)
  kept : Kept d0 st.data.dmem
  df : st.data.df = false

end

public section

theorem allOf_forall {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ x ∈ l, P x) → AllOf P l
  | [], _ => trivial
  | x :: _, h => ⟨h x (List.mem_cons_self ..), allOf_forall fun z hz ↦ h z (List.mem_cons_of_mem _ hz)⟩

/-! ## The head's environment -/

section
variable [Host] {k : Nat} {m st : MachineData} {y : ChunksView} {a b c p : BitVec 64}

theorem headEnv_regions :
    (headEnv k m y a b c p st).regions = (stackBelow m 32, 40) :: headRo y a b c p := rfl

theorem headEnv_ro : (headEnv k m y a b c p st).roRegions = [1, 2, 3, 4, 5, 6] := rfl

theorem headEnv_mem0 : (headEnv k m y a b c p st).mem0 = st.dmem := rfl

theorem headEnv_regs (r : Reg64) : (headEnv k m y a b c p st).regs r = reg st r := rfl

theorem headEnv_df : (headEnv k m y a b c p st).df = st.df := rfl

theorem headEnv_ret :
    (headEnv k m y a b c p st).ret = (Host.addrOf (k + b4Offset + b4.length)).toBitVec := rfl

theorem headEnv_vars0 : (headEnv k m y a b c p st).vars 0 = BitVec.ofNat 64 (y.len / y.width) := rfl

theorem headEnv_vars1 : (headEnv k m y a b c p st).vars 1 = BitVec.ofNat 64 (y.len % y.width) := rfl

theorem headEnv_base0 : (headEnv k m y a b c p st).base 0 = stackBelow m 32 := rfl
theorem headEnv_base1 : (headEnv k m y a b c p st).base 1 = y.w0 := rfl
theorem headEnv_base2 : (headEnv k m y a b c p st).base 2 = y.v := rfl
theorem headEnv_base3 : (headEnv k m y a b c p st).base 3 = a := rfl
theorem headEnv_base4 : (headEnv k m y a b c p st).base 4 = b := rfl
theorem headEnv_base5 : (headEnv k m y a b c p st).base 5 = c := rfl
theorem headEnv_base6 : (headEnv k m y a b c p st).base 6 = p := rfl

/-- **The head's environment is well formed**: its regions mapped and not wrapping around, the
frame (its only writable region) apart from the words. -/
theorem headEnv_wfRo (hfr : Mapped st.dmem (stackBelow m 32) 40) (hfnw : NoWrap (stackBelow m 32) 40)
    (hro : ∀ e ∈ headRo y a b c p, Mapped st.dmem e.1 e.2 ∧ NoWrap e.1 e.2)
    (hap : ∀ e ∈ headRo y a b c p, Apart (stackBelow m 32) 40 e.1 e.2) :
    (headEnv k m y a b c p st).WFRo := by
  refine Env.wf_of_ro ?_ ?_
  · rw [headEnv_regions]
    exact ⟨⟨hfr, hfnw⟩, allOf_forall hro⟩
  · intro r1 r2 b1 b2 n1 n2 hr hne hb1 hb2
    rw [headEnv_ro] at hr
    rw [headEnv_regions] at hb1 hb2
    have hr0 : r1 = 0 := by
      have := (List.getElem?_eq_some_iff.mp hb1).1
      simp only [headRo, List.length_cons, List.length_nil] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      omega
    subst hr0
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Ne.symm hne)
    rw [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb1
    obtain ⟨rfl, rfl⟩ := hb1
    rw [List.getElem?_cons_succ] at hb2
    exact hap _ (List.mem_of_getElem? hb2)

/-- The bytes the head's block writes: the return address, the frame's first 8 bytes. -/
theorem headEnv_written {S : SState} (hS : S.mem = [⟨0, 0, 8, .retAddr⟩]) {q : BitVec 64}
    (hnw : (stackBelow m 32).toNat + 8 ≤ 2 ^ 64)
    (h : Written (headEnv k m y a b c p st) S q) : InRange (stackBelow m 32) 8 q := by
  obtain ⟨w, hw, b', sz, hb, h1, h2⟩ := h
  rw [hS, List.mem_singleton] at hw
  subst hw
  rw [headEnv_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
  simp only at h1 h2
  omega

end

/-- The 8-byte word `x` read by a load at `base r + o`. -/
theorem load_word [Kraken.Labels] {env : Env} {rr o : Nat} {x : BitVec 64} {v : Nat}
    (hb : env.base rr + BitVec.ofNat 64 o = x) (hw : WordAt env.mem0 x 8 v) :
    (Sym.load rr o 8).eval env = BitVec.ofNat 64 v := by
  simp only [Sym.eval]
  rw [load_eq_wordOf, hb, hw.2]

theorem load_ptr [Kraken.Labels] {env : Env} {rr o : Nat} {x v : BitVec 64}
    (hb : env.base rr + BitVec.ofNat 64 o = x) (hw : WordAt env.mem0 x 8 v.toNat) :
    (Sym.load rr o 8).eval env = v := by
  rw [load_word hb hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem add_ofNat_zero (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := BitVec.add_zero x

theorem add_ofInt_zero (x : BitVec 64) : x = x + BitVec.ofInt 64 0 := (BitVec.add_zero x).symm

/-- `test w, w` of a nonzero width. -/
theorem test_ne_zero {w : Nat} (h0 : 0 < w) (hw : w < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 w))
      (BitVec.ofNat 64 0) = false := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_eq_false_iff_ne, ne_eq]
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.zero_mod] at this
  omega

/-- `rbx == r15` of two words. -/
theorem cmp_eq_ofNat {u v : Nat} (hu : u < 2 ^ 64) (hv : v < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 v) = decide (u = v) := by
  by_cases h : u = v
  · subst h
    simp [CmpOp.apply]
  · have hne : BitVec.ofNat 64 u ≠ BitVec.ofNat 64 v := fun he ↦ h (by
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at this)
    simp [CmpOp.apply, hne, h]

section
variable [Kraken.Labels] {env : Env}

theorem ev_bin (op : BinOp) (w : Width) (x y : Sym) :
    (Sym.bin op w x y).eval env = op.apply w (x.eval env) (y.eval env) := rfl
theorem ev_un (op : UnOp) (w : Width) (x : Sym) : (Sym.un op w x).eval env = op.apply w (x.eval env) := rfl
theorem ev_reg (r : Reg64) : (Sym.reg r).eval env = env.regs r := rfl
theorem ev_lit (n : Nat) : (Sym.lit n).eval env = BitVec.ofNat 64 n := rfl
theorem ev_var (i : Nat) : (Sym.var i).eval env = env.vars i := rfl
theorem ev_ite (c : SBool) (x y : Sym) :
    (Sym.ite c x y).eval env = if c.eval env then x.eval env else y.eval env := rfl
theorem ev_cmp (op : CmpOp) (w : Width) (x y : Sym) :
    (SBool.cmp op w x y).eval env = op.apply w (x.eval env) (y.eval env) := rfl
theorem ev_not (c : SBool) : (SBool.not c).eval env = !c.eval env := rfl

end

section
variable [Host] {k : Nat} {rt : Runtime} {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {dtp : Nat}
  {lines : Nat → BitVec 64 × Nat} {S S' : Nat} {y : ChunksView} {a b p c e : BitVec 64}
  {R fullRows : Nat} {identity : List (Nat × Nat)} {values : Array E} {r : E}
  {inputs : BitVec 64 → Prop} {cl : Claim} {m : MachineData}

/-- The words the trampoline reads, at the task loop's head. -/
theorem Hyp.wordAt (hx : Hyp rt σ T tbs dtp lines S S' y a b p c e R fullRows identity values r inputs cl m)
    {t : Nat} {st : MachineState} (h : LoopAt k S y (vals values r identity R fullRows) cl m t st)
    {w : BitVec 64 × Nat} (hw : w ∈ y.words) : WordAt st.data.dmem w.1 8 w.2 :=
  h.done.wordAt hx.valsFit hx.inv hw fun _ hi ↦ hx.toCtx.word_off hw hi

theorem frame32_toNat (hx : Ctx S S' y inputs cl m) :
    (stackBelow m 32).toNat = (rspOf m).toNat - 32 := by
  have := hx.st.1
  have := hx.hS
  exact stackBelow_toNat (by omega)

/-- **The head's environment is well formed** at the task loop's head. -/
theorem head_wf (hx : Hyp rt σ T tbs dtp lines S S' y a b p c e R fullRows identity values r inputs cl m)
    {t : Nat} {st : MachineState} (h : LoopAt k S y (vals values r identity R fullRows) cl m t st) :
    (headEnv k m y a b c p st.data).WFRo := by
  have hinv := hx.inv
  have hS0 := hx.st.1
  have hS1 := hx.st.2.1
  have hSS := hx.hS
  have h32 := frame32_toNat hx.toCtx
  have hW : ∀ w ∈ y.words, WordAt st.data.dmem w.1 8 w.2 := fun _ hw ↦ hx.wordAt h hw
  have hJ : ∀ {x : BitVec 64} {v : Nat}, (x, v) ∈ y.words → ∀ i < 8, JF y inputs (x + BitVec.ofNat 64 i) :=
    fun hw _ hi ↦ word_J hw hi
  have hNW : ∀ {x : BitVec 64} {v : Nat}, (x, v) ∈ y.words → NoWrap x 8 := fun hw ↦ (hinv.1 _ hw).2.1
  have m0 : (y.w0, a.toNat) ∈ y.words := hx.mem (by simp)
  have m1 : (off y.w0 8, y.v.toNat) ∈ y.words := hx.mem (by simp)
  have m2 : (y.v, y.dst.toNat) ∈ y.words := hx.mem (by simp)
  have m3 : (off y.v 8, y.width) ∈ y.words := hx.mem (by simp)
  have m4 : (off y.v 16, y.len) ∈ y.words := hx.mem (by simp)
  have m5 : (a, b.toNat) ∈ y.words := hx.mem (by simp)
  have m6 : (b, p.toNat) ∈ y.words := hx.mem (by simp)
  have m7 : (off b 8, c.toNat) ∈ y.words := hx.mem (by simp)
  have m8 : (c, R) ∈ y.words := hx.mem (by simp)
  have m9 : (p, e.toNat) ∈ y.words := hx.mem (by simp)
  -- The job's bytes are apart from the frame.
  have hJfr : ∀ q, JF y inputs q → ¬ InRange (stackBelow m 32) 40 q := fun q hq hin ↦ by
    have := hx.toCtx.off hq
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h32]; omega), h32] at hin
    omega
  have hfrNW : NoWrap (stackBelow m 32) 40 := by unfold NoWrap; rw [h32]; omega
  have apfr : ∀ {x : BitVec 64} {n : Nat}, NoWrap x n → 0 < n →
      (∀ i < n, JF y inputs (x + BitVec.ofNat 64 i)) → Apart (stackBelow m 32) 40 x n :=
    fun hnw hn hj ↦ Or.symm (apart_of_bytes hnw hfrNW hn (by decide) fun i hi ↦ hJfr _ (hj i hi))
  have hmfr : Mapped st.data.dmem (stackBelow m 32) 40 := fun i hi ↦ h.done.2 _ (by
    have := hx.st.2.2 (S - 32 + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 32 + i) =
      stackBelow m 32 + BitVec.ofNat 64 i by unfold stackBelow; bv_omega] at this)
  refine headEnv_wfRo hmfr hfrNW (fun e he ↦ ?_) (fun e he ↦ ?_)
  · simp only [headRo, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨FinishCounts.mapped16 (hW _ m0).1 (hW _ m1).1, hinv.2.2.2.2.1⟩
    · exact ⟨GPowers.mapped24 (hW _ m2).1 (hW _ m3).1 (hW _ m4).1, hinv.2.2.2.2.2⟩
    · exact ⟨(hW _ m5).1, hNW m5⟩
    · exact ⟨FinishCounts.mapped16 (hW _ m6).1 (hW _ m7).1, hx.nwb⟩
    · exact ⟨(hW _ m8).1, hNW m8⟩
    · exact ⟨(hW _ m9).1, hNW m9⟩
  · simp only [headRo, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact apfr hinv.2.2.2.2.1 (by simp) (bytes16 (hJ m0) (hJ m1))
    · exact apfr hinv.2.2.2.2.2 (by simp) (bytes24 (hJ m2) (hJ m3) (hJ m4))
    · exact apfr (hNW m5) (by simp) (hJ m5)
    · exact apfr hx.nwb (by simp) (bytes16 (hJ m6) (hJ m7))
    · exact apfr (hNW m8) (by simp) (hJ m8)
    · exact apfr (hNW m9) (by simp) (hJ m9)

/-- What the head needs of the task loop's state, in the head's environment. -/
structure HeadOk (k : Nat) (m : MachineData) (y : ChunksView) (a b c p e : BitVec 64) (R : Nat)
    (t : Nat) (st : MachineData) : Prop where
  wf : (headEnv k m y a b c p st).WFRo
  hm : Match (headEnv k m y a b c p st) headS st
  w : wS.eval (headEnv k m y a b c p st) = BitVec.ofNat 64 y.width
  n : nS.eval (headEnv k m y a b c p st) = BitVec.ofNat 64 y.len
  dst : dstS.eval (headEnv k m y a b c p st) = y.dst
  rr : (Sym.load 5 0 8).eval (headEnv k m y a b c p st) = BitVec.ofNat 64 R
  ee : (Sym.load 6 0 8).eval (headEnv k m y a b c p st) = e
  si : (headEnv k m y a b c p st).regs .rsi = BitVec.ofNat 64 t
  w64 : y.width < 2 ^ 64
  n64 : y.len < 2 ^ 64

/-- **The head's environment matches** the head's symbolic state: RSP the frame's offset 8, R14
`w0`, each word region reached through its loaded pointer. -/
theorem head_match {st : MachineData} (hsp : rspOf st = stackBelow m 24) (hr14 : reg st .r14 = y.w0)
    (ev : (Sym.load 1 8 8).eval (headEnv k m y a b c p st) = y.v)
    (ea : (Sym.load 1 0 8).eval (headEnv k m y a b c p st) = a)
    (eb : (Sym.load 3 0 8).eval (headEnv k m y a b c p st) = b)
    (ec : (Sym.load 4 8 8).eval (headEnv k m y a b c p st) = c)
    (ep : (Sym.load 4 0 8).eval (headEnv k m y a b c p st) = p) :
    Match (headEnv k m y a b c p st) headS st := by
  unfold headEnv headS initRo chainAl
  refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial
    trivial ⟨ev.trans (add_ofInt_zero _), ea.trans (add_ofInt_zero _), eb.trans (add_ofInt_zero _),
      ec.trans (add_ofInt_zero _), ep.trans (add_ofInt_zero _), trivial⟩
  · show rspOf st = stackBelow m 32 + BitVec.ofInt 64 8
    rw [hsp, show BitVec.ofInt 64 8 = 8#64 from rfl]
    unfold stackBelow
    bv_omega
  · exact hr14.trans (add_ofInt_zero _)

/-- **The head's environment** at the task loop's head: well formed, matching, its loads the
view's and the chain's words. -/
theorem head_ok (hx : Hyp rt σ T tbs dtp lines S S' y a b p c e R fullRows identity values r inputs cl m)
    {t : Nat} {st : MachineState} (h : LoopAt k S y (vals values r identity R fullRows) cl m t st) :
    HeadOk k m y a b c p e R t st.data := by
  have hW : ∀ w ∈ y.words, WordAt (headEnv k m y a b c p st.data).mem0 w.1 8 w.2 :=
    fun _ hw ↦ hx.wordAt h hw
  have w1 := hW (off y.w0 8, y.v.toNat) (hx.mem (by simp))
  have w2 := hW (y.v, y.dst.toNat) (hx.mem (by simp))
  have w3 := hW (off y.v 8, y.width) (hx.mem (by simp))
  have w4 := hW (off y.v 16, y.len) (hx.mem (by simp))
  have w5 := hW (y.w0, a.toNat) (hx.mem (by simp))
  have w6 := hW (a, b.toNat) (hx.mem (by simp))
  have w7 := hW (b, p.toNat) (hx.mem (by simp))
  have w8 := hW (off b 8, c.toNat) (hx.mem (by simp))
  have w9 := hW (c, R) (hx.mem (by simp))
  have w10 := hW (p, e.toNat) (hx.mem (by simp))
  have ev : (Sym.load 1 8 8).eval (headEnv k m y a b c p st.data) = y.v :=
    load_ptr (by rw [headEnv_base1]) w1
  have ea : (Sym.load 1 0 8).eval (headEnv k m y a b c p st.data) = a :=
    load_ptr (by rw [headEnv_base1, add_ofNat_zero]) w5
  have eb : (Sym.load 3 0 8).eval (headEnv k m y a b c p st.data) = b :=
    load_ptr (by rw [headEnv_base3, add_ofNat_zero]) w6
  have ec : (Sym.load 4 8 8).eval (headEnv k m y a b c p st.data) = c :=
    load_ptr (by rw [headEnv_base4]) w8
  have ep : (Sym.load 4 0 8).eval (headEnv k m y a b c p st.data) = p :=
    load_ptr (by rw [headEnv_base4, add_ofNat_zero]) w7
  exact ⟨head_wf hx h, head_match h.sp h.r14 ev ea eb ec ep,
    load_word (by rw [headEnv_base2]) w3, load_word (by rw [headEnv_base2]) w4,
    load_ptr (by rw [headEnv_base2, add_ofNat_zero]) w2,
    load_word (by rw [headEnv_base5, add_ofNat_zero]) w9,
    load_ptr (by rw [headEnv_base6, add_ofNat_zero]) w10,
    h.si, wordAt_lt w3, wordAt_lt w4⟩

/-! ## The stack -/

/-- The return address's slot of the window's call is the trampoline's stack. -/
theorem frame8_scratch (hx : Ctx S S' y inputs cl m) {q : BitVec 64}
    (h : InRange (stackBelow m 32) 8 q) : scratch m S q := by
  have h32 := frame32_toNat hx
  have := hx.st.1
  have := hx.st.2.1
  have := hx.hS
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h32]; omega), h32] at h
  rw [scratch_iff hx.st]
  omega

/-- The window's stack is the trampoline's, below the saved registers. -/
theorem callee_scratch (hx : Ctx S S' y inputs cl m) {m4 : MachineData}
    (hrsp : rspOf m4 = stackBelow m 32) {q : BitVec 64} (h : scratch m4 S' q) :
    (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 24 :=
  callee_stack hx hrsp (by unfold scratch at h; unfold scratchRet InRange at *; omega)

omit [Host] in
/-- The saved registers' words survive a change that misses the 24 bytes below RSP. -/
theorem Saves.of_agree (hst : StackOk m S) (h24 : 24 ≤ S) {d d' : DataMem} (hsv : Saves m d)
    (hag : ∀ q, (rspOf m).toNat - 24 ≤ q.toNat → q.toNat < (rspOf m).toNat → d'.get? q = d.get? q) :
    Saves m d' := by
  have := hst.1
  have := hst.2.1
  refine ⟨hsv.1.of_agree fun i hi ↦ hag _ ?_ ?_, hsv.2.1.of_agree fun i hi ↦ hag _ ?_ ?_,
    hsv.2.2.of_agree fun i hi ↦ hag _ ?_ ?_⟩ <;> unfold stackBelow <;> bv_omega

end

/-! ## The head's run to the window's call -/

section
variable [Host] {k : Nat} {rt : Runtime} {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {dtp : Nat}
  {lines : Nat → BitVec 64 × Nat} {S S' : Nat} {y : ChunksView} {a b p c e : BitVec 64}
  {R fullRows : Nat} {identity : List (Nat × Nat)} {values : Array E} {r : E}
  {inputs : BitVec 64 → Prop} {cl : Claim} {m : MachineData}

/-- **From `L9` to the call** (`b3`, `b4`), whichever `div` the count came from: the window's
arguments, the next task in R15, memory the head's but for the return address. -/
theorem from_l9 (hp : Placed code k)
    (hx : Hyp rt σ T tbs dtp lines S S' y a b p c e R fullRows identity values r inputs cl m)
    {t : Nat} {st : MachineState} (h : LoopAt k S y (vals values r identity R fullRows) cl m t st)
    (hk : HeadOk k m y a b c p e R t st.data) (htk : t < y.tasks)
    {S3 S3' S4 : SState} {x3 x4 : Exit} (h3 : exec b3 S3 = some (S3', x3)) (hx3 : x3 = .fall)
    (h4 : exec b4 S3' = some (S4, x4)) (hco : CallOut S4 x4)
    {st3 : MachineState} (hpc : st3.pc = Host.addrOf (k + b3Offset))
    (hm : Match (headEnv k m y a b c p st.data) S3 st3.data) :
    Eventually (step1 Host.exe) (fun st4 ↦ CallAt k m y e R cl t st.data.dmem st4) st3 := by
  unfold CallOut at hco
  obtain ⟨hx4, hrdi, hrsi, hrdx, hrcx, hrsp, hr15, hr14, hkeep, hmem⟩ := hco
  subst hx4
  have hn := hk.n64
  have hw := hk.w64
  have hpos : 0 < y.width := hx.inv.2.2.2.1
  have hwt : y.width * t < y.len := ChunksView.chunk_fst_lt hpos htk
  have h32 := frame32_toNat hx.toCtx
  have := hx.st.1
  have := hx.st.2.1
  have := hx.hS
  have hoff : offS.eval (headEnv k m y a b c p st.data) =
      BinOp.apply .mul .W64 (BitVec.ofNat 64 y.width) (BitVec.ofNat 64 t) := by
    simp only [offS, ev_bin, ev_reg, hk.w, hk.si]
  have hoff2 : offS.eval (headEnv k m y a b c p st.data) = BitVec.ofNat 64 (y.width * t) :=
    hoff.trans (mul_apply _ _)
  refine exec_at_ro (at_code hp b3_in_code (by decide)) h3 hk.wf (fun _ h ↦ by rw [hx3] at h; cases h)
    hpc hm fun st3' hm3 hp3 ↦ ?_
  rw [hx3] at hp3
  simp only [PcOk] at hp3
  rw [Nat.add_assoc, b3_next] at hp3
  refine exec_at_ro (at_code hp b4_in_code (by decide)) h4 hk.wf (fun _ _ ↦ headEnv_ret) hp3 hm3
    fun st4 hm4 hp4 ↦ .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hm4.kept_ro hk.wf, ?_⟩
  · exact hp4.1
  · rw [hp4.2, Nat.add_assoc, b4_next]
  · show reg st4.data .rsp = _
    rw [show reg st4.data .rsp = _ from hm4.regs .rsp _ hrsp]
    simp only [Sym.eval, headEnv_base0]
    exact (add_ofInt_zero _).symm
  · exact (hm4.regs .rdi _ hrdi).trans hk.ee
  · rw [show reg st4.data .rsi = _ from hm4.regs .rsi _ hrsi]
    simp only [ev_bin, ev_reg, hk.si, hk.rr]
    exact mul_apply t R
  · rw [show reg st4.data .rdx = _ from hm4.regs .rdx _ hrdx]
    simp only [ptrS, ev_bin, ev_lit, hoff2, hk.dst]
    exact ptr_apply y.dst (y.width * t)
  · rw [show reg st4.data .rcx = _ from hm4.regs .rcx _ hrcx]
    simp only [lenS, ev_ite, ev_not, ev_cmp, ev_bin, hoff, hk.n, hk.w]
    exact len_apply hn hw hwt
  · rw [show reg st4.data .r15 = _ from hm4.regs .r15 _ hr15]
    simp only [ev_bin, ev_reg, ev_lit, hk.si]
    exact add1_apply
  · exact (reg_of_keepsAll (fun r v h ↦ hm4.regs r v h) hkeep (by simp)).trans h.bx
  · rw [show reg st4.data .r14 = _ from hm4.regs .r14 _ hr14]
    simp only [Sym.eval, headEnv_base1]
    exact (add_ofInt_zero _).symm
  · intro r hr
    refine (reg_of_keepsAll (fun r v h ↦ hm4.regs r v h) hkeep ?_).trans (h.kp r hr)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    tauto
  · exact fun q hq ↦ hm4.get?_mem0_ro hk.wf fun hw' ↦ hq (headEnv_written hmem (by rw [h32]; omega) hw')
  · exact hm4.df.trans h.df

/-- **The head's run**: from the task loop's head at task `t`, `b6` (the width is not zero), `b7`
(`n | w` below `2 ^ 32` or not), the 32-bit (`L4`) or the 64-bit `div` and its count test, then
`from_l9`. -/
theorem head_call (hp : Placed code k)
    (hx : Hyp rt σ T tbs dtp lines S S' y a b p c e R fullRows identity values r inputs cl m)
    {t : Nat} {st : MachineState} (h : LoopAt k S y (vals values r identity R fullRows) cl m t st) :
    Eventually (step1 Host.exe) (fun st4 ↦ CallAt k m y e R cl t st.data.dmem st4) st := by
  have hk := head_ok (a := a) (b := b) (c := c) (p := p) hx h
  have htk : t < y.tasks := Nat.lt_of_lt_of_le h.ht.2 hx.le
  have hpos : 0 < y.width := hx.inv.2.2.2.1
  have hn := hk.n64
  have hw := hk.w64
  have htk' : t < (y.len + y.width - 1) / y.width := htk
  have htasks : (y.len + y.width - 1) / y.width < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos y.len with h0 | h0
    · rw [h0, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
      decide
    · have h1 : y.len - 1 ≤ y.width * (y.len - 1) := Nat.le_mul_of_pos_left _ hpos
      have h2 : y.width * y.len = y.width * (y.len - 1) + y.width := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      exact Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul (by omega)) hn
  -- `b6`: the width is not zero.
  refine exec_at_ro (at_code hp b6_in_code (by decide)) h6.run hk.wf
    (fun _ h ↦ by rw [h6_exit] at h; cases h) h.pc hk.hm fun s6 hm6 hp6 ↦ ?_
  rw [h6_exit] at hp6
  have hp6' := pc_cond_false hp6 (by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (wS.eval (headEnv k m y a b c p st.data))
      (wS.eval (headEnv k m y a b c p st.data))) (BitVec.ofNat 64 0) = false
    rw [hk.w]
    exact test_ne_zero hpos hw)
  rw [Nat.add_assoc, b6_next] at hp6'
  -- `b7`: `n | w` below `2 ^ 32` or not.
  refine exec_at_ro (at_code hp b7_in_code (by decide)) h7.run hk.wf
    (fun _ h ↦ by rw [h7_exit] at h; cases h) hp6' hm6 fun s7 hm7 hp7 ↦ ?_
  rw [h7_exit] at hp7
  have hc7 : (SBool.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 nS wS) (.lit 32)) (.lit 0)).eval
      (headEnv k m y a b c p st.data) = decide (y.len ||| y.width < 2 ^ 32) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64
      (nS.eval (headEnv k m y a b c p st.data)) (wS.eval (headEnv k m y a b c p st.data)))
      (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = _
    rw [hk.n, hk.w]
    exact shr_or_eq_zero hn hw
  have hcnt : cntS.eval (headEnv k m y a b c p st.data) =
      BitVec.ofNat 64 ((y.len + y.width - 1) / y.width) := by
    simp only [cntS, ev_cmp, ev_bin, ev_lit, ev_var, ev_ite, headEnv_vars0, headEnv_vars1]
    exact cnt_apply hpos hn
  have hlt : (SBool.cmp .ult .W64 (.reg .rsi) cntS).eval (headEnv k m y a b c p st.data) = true := by
    show CmpOp.apply .ult .W64 ((headEnv k m y a b c p st.data).regs .rsi)
      (cntS.eval (headEnv k m y a b c p st.data)) = true
    rw [hk.si, hcnt, ult_ofNat (by omega) (by omega)]
    exact decide_eq_true htk'
  by_cases h32 : y.len ||| y.width < 2 ^ 32
  · -- The 32-bit `div` (`L4`, `b11`).
    obtain ⟨hn32, hw32⟩ := lt_of_or_lt h32
    have hp7' := (pc_cond_true hp7 (by rw [hc7]; exact decide_eq_true h32)).trans
      (hp.label label_4_at)
    have hb11 := at_code hp b11_in_code (by decide)
    refine exec_at_ro (hb11.slice' 0 3 (by decide)) h11a.run hk.wf
      (fun _ h ↦ by rw [h11a_regs.1] at h; cases h) (by rw [Nat.add_zero]; exact hp7') hm7
      fun s11 hm11 hp11 ↦ ?_
    rw [h11a_regs.1] at hp11
    simp only [PcOk, show (slice b11 0 3).length = 3 by decide, Nat.add_zero] at hp11
    obtain ⟨d11, pc11⟩ := s11
    simp only at hp11 hm11
    subst hp11
    obtain ⟨-, hrax, hrdx, hr9⟩ := h11a_regs
    have hrax' := hm11.regs .rax _ hrax
    have hr9' := hm11.regs .r9 _ hr9
    simp only [ev_un, hk.n, hk.w] at hrax' hr9'
    obtain ⟨hq, hrm⟩ := div32_apply hn32 hw32
    refine Eventually.bind (step_div (Or.inl rfl) (r := .r9) (i := 0) (j := 1)
      (by have h := hb11.slice' 3 1 (by decide)
          rwa [show slice b11 3 1 = [divDir .W32 .r9] by decide +kernel] at h)
      hm11 (by rw [hm11.regs .rdx _ hrdx]; rfl) (by rw [hr9']; exact low_ne_zero32 hpos hw32)
      (by rw [headEnv_vars0, hrax', hr9', hq]) (by rw [headEnv_vars1, hrax', hr9', hrm]))
      fun s hs ↦ ?_
    obtain ⟨hps, hms⟩ := hs
    rw [← divS_eq] at hms
    refine exec_at_ro (hb11.slice' 4 4 (by decide)) h11b.run hk.wf
      (fun _ h ↦ by rw [h11b_exit] at h; cases h) (by rw [hps]) hms fun s' hm' hp' ↦ ?_
    rw [h11b_exit] at hp'
    have hp9 := (pc_cond_true hp' hlt).trans (hp.label label_9_at)
    exact from_l9 hp hx h hk htk h3b.run h3b_exit h4b.run h4b_out hp9 hm'
  · -- The 64-bit `div` (`b8`).
    have hp7' := pc_cond_false hp7 (by rw [hc7]; exact decide_eq_false h32)
    rw [Nat.add_assoc, b7_next] at hp7'
    have hb8 := at_code hp b8_in_code (by decide)
    refine exec_at_ro (hb8.slice' 0 2 (by decide)) h8a.run hk.wf
      (fun _ h ↦ by rw [h8a_regs.1] at h; cases h) (by rw [Nat.add_zero]; exact hp7') hm7
      fun s8 hm8 hp8 ↦ ?_
    rw [h8a_regs.1] at hp8
    simp only [PcOk, show (slice b8 0 2).length = 2 by decide, Nat.add_zero] at hp8
    obtain ⟨d8, pc8⟩ := s8
    simp only at hp8 hm8
    subst hp8
    obtain ⟨-, hrax, hrdx, hr9⟩ := h8a_regs
    have hrax' := hm8.regs .rax _ hrax
    have hr9' := hm8.regs .r9 _ hr9
    simp only [hk.n, hk.w] at hrax' hr9'
    obtain ⟨hq, hrm⟩ := div64_apply hn hw
    refine Eventually.bind (step_div (Or.inr rfl) (r := .r9) (i := 0) (j := 1)
      (by have h := hb8.slice' 2 1 (by decide)
          rwa [show slice b8 2 1 = [divDir .W64 .r9] by decide +kernel] at h)
      hm8 (by rw [hm8.regs .rdx _ hrdx]; rfl) (by rw [hr9']; exact low_ne_zero64 hpos hw)
      (by rw [headEnv_vars0, hrax', hr9', hq]) (by rw [headEnv_vars1, hrax', hr9', hrm]))
      fun s hs ↦ ?_
    obtain ⟨hps, hms⟩ := hs
    rw [← divS_eq] at hms
    refine exec_at_ro (hb8.slice' 3 4 (by decide)) h8b.run hk.wf
      (fun _ h ↦ by rw [h8b_exit] at h; cases h) (by rw [hps]) hms fun s' hm' hp' ↦ ?_
    rw [h8b_exit] at hp'
    have hp9 := (pc_cond_true hp' hlt).trans (hp.label label_9_at)
    exact from_l9 hp hx h hk htk h3a.run h3a_exit h4a.run h4a_out hp9 hm'

/-! ## The window and the next task -/

/-- A call of a contract that may stop. -/
theorem stop_or_ret {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : SpecOrStop entry P Q) {s : MachineState} (hpc : s.pc = entry) (hP : P s.data) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf s.data ∧
      rspOf st.data = rspOf s.data + 8#64 ∧ Q s.data st.data) ∨ AtStop st) s := by
  obtain ⟨m, pc⟩ := s
  simp only at hpc
  subst hpc
  exact h m hP

/-- **After the head**: the window writes task `t`'s values at its chunk (`call_pre`, `Done.step`),
or stops; `b5` takes the next task, or the epilogue after the last. -/
theorem after_call (hp : Placed code k) (hfw : FoldWindowSpec S')
    (hx : Hyp rt σ T tbs dtp lines S S' y a b p c e R fullRows identity values r inputs cl m)
    {t : Nat} {st : MachineState} (h : LoopAt k S y (vals values r identity R fullRows) cl m t st)
    {st4 : MachineState} (hc : CallAt k m y e R cl t st.data.dmem st4) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtStop st' ∨ Next k S y (vals values r identity R fullRows) cl m t st') st4 := by
  have htk : t < y.tasks := Nat.lt_of_lt_of_le h.ht.2 hx.le
  have hS0 := hx.st.1
  have hS1 := hx.st.2.1
  have hSS := hx.hS
  have h32 := frame32_toNat hx.toCtx
  have hD4 : y.Done (vals values r identity R fullRows) m.dmem cl (scratch m S) t st4.data.dmem :=
    ⟨fun q hq ↦ (hc.so q fun h' ↦ hq (frame8_scratch hx.toCtx h')).trans (h.done.1 q hq),
      fun q hq ↦ hc.kept q (h.done.2 q hq)⟩
  have hpre := call_pre hx htk hc.sp hc.df hD4 hc.di hc.si hc.dx hc.cx
  refine (stop_or_ret (hfw identity values r (t * R) (min R (fullRows - t * R)) inputs) hc.pc
    hpre).bind fun st5 h5 ↦ ?_
  rcases h5 with ⟨hpc5, hrsp5, hdf5, hsv5, hso5, hes5⟩ | hstop
  swap
  · exact .done _ (.inl hstop)
  -- What the window changed: its chunk and its stack.
  have hwin : ∀ q, InRegions [(reg st4.data .rdx, 24 * (4 * min R (fullRows - t * R)))] q ∨
      scratch st4.data S' q →
      InRange (off y.dst (24 * (y.chunk t).1)) (24 * (y.chunk t).2) q ∨
        (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 24 := by
    rintro q (⟨x, hx', hqx⟩ | h')
    · rw [List.mem_singleton] at hx'
      subst hx'
      left
      rw [chunk_snd hx t, ← hc.dx]
      exact hqx
    · exact .inr (callee_scratch hx.toCtx hc.sp h')
  have hs : SameOutside st.data.dmem st5.data.dmem (fun q ↦
      InRange (off y.dst (24 * (y.chunk t).1)) (24 * (y.chunk t).2) q ∨ scratch m S q) := by
    intro q hq
    rw [hso5 q fun h' ↦ ?_, hc.so q fun h' ↦ hq (.inr (frame8_scratch hx.toCtx h'))]
    rcases hwin q h' with h'' | h''
    · exact hq (.inl h'')
    · exact hq (.inr (by rw [scratch_iff hx.st]; omega))
  have hb : BytesAt st5.data.dmem (off y.dst (24 * (y.chunk t).1))
      ((vals values r identity R fullRows t).flatMap E.toBytes) := by
    have := hes5.2
    rwa [hc.dx] at this
  have hk5 : Kept st.data.dmem st5.data.dmem := fun q hq ↦ hsv5.2 q (hc.kept q hq)
  have hD5 := ChunksView.Done.step hx.valsFit hx.inv.2.2.1 h.ht.1 h.done hs hb hk5
  -- The saved registers' words: off the window's chunk and stack, and the return address's slot.
  have hsv : Saves m st5.data.dmem := Saves.of_agree hx.st (by omega) h.sv fun q h1 h2 ↦ by
    have hfr : ¬ InRange (stackBelow m 32) 8 q := fun h' ↦ by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h32]; omega), h32] at h'
      omega
    rw [hso5 q fun h' ↦ ?_, hc.so q hfr]
    rcases hwin q h' with h'' | h''
    · have hJ : JF y inputs q := .inl (.inl (ChunksView.chunkAt_dst
        ((ChunksView.inRange_chunk_iff hx.inv.2.2.1).mp h'')))
      exact hx.J q (by rw [scratchRet_iff hx.st]; omega) hJ
    · omega
  -- `b5`: the next task, or the epilogue.
  have hpc5' : st5.pc = Host.addrOf (k + b5Offset) := hpc5.trans hc.ret
  refine exec_at (at_code hp b5_in_code (by decide)) n5.run (Env.wf_nil st5.data)
    (fun _ h ↦ by rw [n5_out.1] at h; cases h) hpc5' (match_nil st5.data) fun st6 hm6 hp6 ↦ ?_
  obtain ⟨hx5, hrsi6, hkeep6, hmem6⟩ := n5_out
  rw [hx5] at hp6
  have regs6 : ∀ r ∈ [Reg64.rbx, .rsp, .rbp, .r12, .r13, .r14, .r15],
      reg st6.data r = reg st5.data r := fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm6.regs r v h) hkeep6 hr
  have hd6 : st6.data.dmem = st5.data.dmem := hm6.dmem_eq (Env.wf_nil _) hmem6
  have hdf6 : st6.data.df = false := hm6.df.trans hdf5
  have hrbx5 : reg st5.data .rbx = BitVec.ofNat 64 cl.stop := (hsv5.1 .rbx rfl).trans hc.bx
  have hr155 : reg st5.data .r15 = BitVec.ofNat 64 (t + 1) := (hsv5.1 .r15 rfl).trans hc.r15
  have hstop64 : cl.stop < 2 ^ 64 := by rw [← hx.rdx]; exact (reg m .rdx).isLt
  have hle : t + 1 ≤ cl.stop := h.ht.2
  have hcond : (SBool.cmp .eq .W64 (.reg .rbx) (.reg .r15)).eval (Env.ofMachine st5.data []) =
      decide (cl.stop = t + 1) := by
    show CmpOp.apply .eq .W64 (reg st5.data .rbx) (reg st5.data .r15) = _
    rw [hrbx5, hr155]
    exact cmp_eq_ofNat hstop64 (by omega)
  have hsp6 : rspOf st6.data = stackBelow m 24 := by
    show reg st6.data .rsp = _
    rw [regs6 .rsp (by simp)]
    show rspOf st5.data = _
    rw [hrsp5, hc.sp]
    unfold stackBelow
    bv_omega
  have hkp6 : ∀ r ∈ [Reg64.rbp, .r12, .r13], reg st6.data r = reg m r := fun r hr ↦ by
    have hcs : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl
    exact (regs6 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)).trans
      ((hsv5.1 r hcs).trans (hc.kp r hr))
  have hst := h.ht.1
  rw [hd6.symm] at hsv
  have hD6 : y.Done (vals values r identity R fullRows) m.dmem cl (scratch m S) (t + 1) st6.data.dmem := by
    rw [hd6]; exact hD5
  by_cases hend : cl.stop = t + 1
  · refine .done _ (.inr (.inr ⟨hend.symm, ?_, hsp6, hkp6, hsv, ?_, hdf6⟩))
    · exact (pc_cond_true hp6 (by rw [hcond]; exact decide_eq_true hend)).trans (hp.label label_11_at)
    · rw [hend]; exact hD6
  · refine .done _ (.inr (.inl ⟨by omega, ?_, hsp6, ?_, ?_, ?_, hkp6, hsv, hD6, hdf6, by omega, by omega⟩))
    · rw [pc_cond_false hp6 (by rw [hcond]; exact decide_eq_false hend), Nat.add_assoc, b5_next]
    · exact (hm6.regs .rsi _ hrsi6).trans hr155
    · exact (regs6 .rbx (by simp)).trans hrbx5
    · exact (regs6 .r14 (by simp)).trans ((hsv5.1 .r14 rfl).trans hc.r14)

/-- **A task**: from the task loop's head at task `t`, the next task's head or the epilogue, or a
stop entry. -/
theorem task_step (hp : Placed code k) (hfw : FoldWindowSpec S')
    (hx : Hyp rt σ T tbs dtp lines S S' y a b p c e R fullRows identity values r inputs cl m)
    {t : Nat} {st : MachineState} (h : LoopAt k S y (vals values r identity R fullRows) cl m t st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtStop st' ∨ Next k S y (vals values r identity R fullRows) cl m t st') st :=
  (head_call hp hx h).bind fun _ hc ↦ after_call hp hfw hx h hc

end

end

end ProverAsm.Bus.X64.Products.FoldScalarTramp
