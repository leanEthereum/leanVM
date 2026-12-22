module

public import NativeRustcVmArm.Whir.NovelEval.Inv
public import Bridge.NativeRustcVmArm.Code.Vm.Kmul.Names

/-! A small dataflow checker for the unrolled scalar basis blocks. Its expressions track
only arguments, constants, input scalars and field products. Unknown values stay unknown.
The frame and all field calls are checked independently by the machine semantics. -/

namespace NativeRustcVmArm.Whir.NovelEval

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.NovelEval NativeVm.Model
open NativeRustcVm (WordAt wordOf)

@[expose] public section

inductive BasisExpr where
  | arg (r : XReg)
  | lit (v : UInt64)
  | what (j : Nat)
  | mul (left right : BasisExpr)
  deriving DecidableEq

def BasisExpr.eval (m0 : MachineData) : BasisExpr → UInt64
  | .arg r => m0.regs.getXReg r
  | .lit v => v
  | .what j => (whatOf m0).getD j 0
  | .mul l r => kmul (l.eval m0) (r.eval m0)

structure BasisView where
  reg : XReg → Option BasisExpr
  word : Nat → Option BasisExpr

def BasisView.entry : BasisView where
  reg
    | .X19 => some (.arg .X0)
    | .X20 => some (.arg .X1)
    | .X21 => some (.arg .X2)
    | .X22 => some (.arg .X3)
    | .X23 => some (.arg .X4)
    | _ => none
  word _ := none

def BasisView.decode (V : BasisView) (j : Option Nat) : Sym → Option BasisExpr
  | .reg r => V.reg r
  | .lit n => some (.lit (UInt64.ofBitVec (BitVec.ofInt 64 n)))
  | .load 0 o 8 => V.word o
  | .load 1 0 8 => j.map .what
  | .ptr 1 off => j.bind fun i ↦ if off = -(8 * i : Int) then some (.arg .X3) else none
  | _ => none

/-- Either a full word store or all eight original bytes. Partial words are unknown. -/
def wordEffect (S : SState) (o : Nat) : Option Sym :=
  match findWrite 0 o S.mem with
  | some (v, _) => if ∀ i : Fin 8, findWrite 0 (o + i.val) S.mem = some (v, i.val) then some v else none
  | none => if ∀ i : Fin 8, findWrite 0 (o + i.val) S.mem = none then some (.load 0 o 8) else none

def BasisView.advance (V : BasisView) (j : Option Nat) (S : SState) : BasisView where
  reg r := (S.reg r).bind (V.decode j)
  word o := if o + 8 ≤ 336 then (wordEffect S o).bind (V.decode j) else none

def BasisView.call (V : BasisView) : BasisView where
  reg r := if r = .X0 then do
      let x ← V.reg .X0
      let y ← V.reg .X1
      some (.mul x y)
    else if calleeSaved r then V.reg r else none
  word := V.word

structure BasisFit (m0 st : MachineData) (V : BasisView) : Prop where
  reg : ∀ r e, V.reg r = some e → st.regs.getXReg r = e.eval m0
  word : ∀ o e, V.word o = some e → o + 8 ≤ 336 ∧
    WordAt st.dmem (fbOf m0 + BitVec.ofNat 64 o) (e.eval m0)

def basisRegions (m0 : MachineData) (j : Option Nat) : List (BitVec 64 × Nat) :=
  (fbOf m0, 432) :: j.toList.map (fun k ↦ (m0.regs.X3.toBitVec + BitVec.ofNat 64 (8 * k), 8))

end

public section

theorem BasisFit.start {m0 st : MachineData} (h19 : st.regs.X19 = m0.regs.X0)
    (h20 : st.regs.X20 = m0.regs.X1) (h21 : st.regs.X21 = m0.regs.X2)
    (h22 : st.regs.X22 = m0.regs.X3) (h23 : st.regs.X23 = m0.regs.X4) :
    BasisFit m0 st BasisView.entry := by
  constructor
  · intro r e h
    cases r <;> simp only [BasisView.entry, Option.some.injEq, reduceCtorEq] at h <;>
      subst e <;> first | exact h19 | exact h20 | exact h21 | exact h22 | exact h23
  · intro _ _ h; contradiction

/-- Inputs are read-only and disjoint from the body frame. -/
theorem basis_env [Labels] {m0 st : MachineData} (hpre : NovelEvalPre m0)
    (hfr : NFrame m0 st) {V : BasisView} (hfit : BasisFit m0 st V) (j : Option Nat)
    (hj : ∀ i ∈ j, i < wn m0) (h22 : j.isSome → V.reg .X22 = some (.arg .X3)) :
    (Env.ofMachine st (basisRegions m0 j)).WF ∧
      Match (Env.ofMachine st (basisRegions m0 j)) (basisS j) st := by
  have hS := hpre.1
  have hF : 432 ≤ novelEvalStack := by native_decide
  obtain ⟨hfmap, hfnw, _⟩ := frame_ok hS hF
  have hrd := hfr.readable ⟨hfmap, hfnw⟩
  have hfb : (fbOf m0).toNat + 432 ≤ 2 ^ 64 := hfnw
  cases j with
  | none =>
    refine ⟨wf_one hrd.1 hrd.2, ?_⟩
    exact match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS hF rfl, trivial⟩
      (by rw [hfr.sp]; simp [Sym.eval, basisRegions, fbOf]) trivial trivial trivial trivial
  | some i =>
    have hi := hj i (by simp)
    let a := m0.regs.X3.toBitVec + BitVec.ofNat 64 (8 * i)
    have hwin := hpre.2.2.1
    have hai : Readable st a 8 := hfr.readable (Readable.sub hwin.1 (by unfold wn at hi; omega))
    have hanw : m0.regs.X3.toBitVec.toNat + 8 * m0.regs.X4.toNat ≤ 2 ^ 64 := hwin.1.2
    have hap := apart_frame hwin.2 hF hS.2.1
    have hdis : Apart (fbOf m0) 432 a 8 := by
      change m0.regs.X3.toBitVec.toNat + 8 * m0.regs.X4.toNat ≤ (fbOf m0).toNat ∨
        (fbOf m0).toNat + 432 ≤ m0.regs.X3.toBitVec.toNat at hap
      unfold Apart a
      unfold wn at hi
      rw [toNat_add_ofNat' (by omega)]
      omega
    refine ⟨Env.wf_of ⟨hrd, hai, trivial⟩ (List.pairwise_pair.mpr hdis), ?_⟩
    refine match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS hF rfl, rfl,
      fun h ↦ absurd h (by native_decide), trivial⟩ (by rw [hfr.sp]; simp [Sym.eval, basisRegions, fbOf]) ⟨?_, trivial⟩
        trivial trivial trivial
    have hx : st.regs.X22 = m0.regs.X3 := hfit.reg .X22 _ (h22 rfl)
    change st.regs.X22.toBitVec = a + BitVec.ofInt 64 (-(8 * i : Int))
    rw [hx]
    have hc : BitVec.ofInt 64 (-(8 * i : Int)) = -BitVec.ofNat 64 (8 * i) := by
      rw [BitVec.ofInt_neg]; rfl
    rw [hc]
    unfold a
    rw [← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]

private theorem what_word {m0 st : MachineData} (hpre : NovelEvalPre m0) (hfr : NFrame m0 st)
    {i : Nat} (hi : i < wn m0) :
    WordAt st.dmem (m0.regs.X3.toBitVec + BitVec.ofNat 64 (8 * i)) ((whatOf m0).getD i 0) := by
  let a := m0.regs.X3.toBitVec + BitVec.ofNat 64 (8 * i)
  have hw : Mapped st.dmem a 8 := (hfr.readable (Readable.sub hpre.2.2.1.1
    (by unfold wn at hi; omega))).1
  rw [whatOf_getD m0 hi]
  have he : wordOf st.dmem a = wordOf m0.dmem a := by
    refine NativeRustcVm.wordOf_congr fun t ht ↦ ?_
    unfold a
    rw [addr_add]
    exact hfr.get?_arg hpre.1 hpre.2.2.1 (fun _ hr ↦ absurd hr List.not_mem_nil) _
      (by unfold wn at hi; omega)
  rw [← he]
  exact NativeRustcVm.wordAt_of_mapped hw

private theorem decoded [Labels] {m0 st : MachineData} {V : BasisView} {j : Option Nat}
    (hpre : NovelEvalPre m0) (hfr : NFrame m0 st) (hf : BasisFit m0 st V)
    (hj : ∀ i ∈ j, i < wn m0) {v : Sym} {e : BasisExpr} (he : V.decode j v = some e) :
    v.eval (Env.ofMachine st (basisRegions m0 j)) = (e.eval m0).toBitVec := by
  cases v with
  | reg r => exact congrArg UInt64.toBitVec (hf.reg r e he)
  | lit n =>
    have h : BasisExpr.lit (UInt64.ofBitVec (BitVec.ofInt 64 n)) = e := Option.some.inj he
    subst e; rfl
  | load r o n =>
    cases n with
    | succ n =>
      by_cases hn : n = 7
      · subst n
        cases r with
        | zero =>
          have h := (hf.word o e he).2
          exact load_word (show WordAt (Env.ofMachine st (basisRegions m0 j)).mem0
            ((Env.ofMachine st (basisRegions m0 j)).base 0 + BitVec.ofNat 64 o) _ from h)
        | succ r =>
          cases r <;> cases o <;> try contradiction
          cases j with
          | none => contradiction
          | some i =>
            have h : BasisExpr.what i = e := Option.some.inj he
            subst e
            change (Env.ofMachine st (basisRegions m0 (some i))).load 1 0 8 = _
            apply load_word
            change WordAt st.dmem ((m0.regs.X3.toBitVec + BitVec.ofNat 64 (8 * i)) + BitVec.ofNat 64 0) _
            rw [NativeRustcVm.addr_add_zero]
            exact what_word hpre hfr (hj i (by simp))
      · cases r <;> simp [BasisView.decode, hn] at he
    | zero => cases r <;> simp [BasisView.decode] at he
  | ptr r off =>
    cases r with
    | zero => contradiction
    | succ r =>
      cases r with
      | succ _ => contradiction
      | zero =>
        cases j with
        | none => contradiction
        | some i =>
          simp only [BasisView.decode, Option.bind_some] at he
          split at he
          next h =>
            subst off
            cases he
            change (m0.regs.X3.toBitVec + BitVec.ofNat 64 (8 * i)) +
              BitVec.ofInt 64 (-(8 * i : Int)) = m0.regs.X3.toBitVec
            rw [BitVec.ofInt_neg]
            change _ + -(BitVec.ofNat 64 (8 * i)) = _
            rw [← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
          next => contradiction
  | _ => contradiction

private theorem advance_fit [Labels] {m0 st st' : MachineData} {V : BasisView} {j : Option Nat}
    {S : SState} (hpre : NovelEvalPre m0) (hfr : NFrame m0 st) (hf : BasisFit m0 st V)
    (hj : ∀ i ∈ j, i < wn m0)
    (hm : Match (Env.ofMachine st (basisRegions m0 j)) S st') :
    BasisFit m0 st' (V.advance j S) := by
  constructor
  · intro r e he
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp he
    exact UInt64.toBitVec_inj.mp ((hm.regs r v hv).trans (decoded hpre hfr hf hj h))
  · intro o e he
    simp only [BasisView.advance] at he
    split at he
    next ho =>
      obtain ⟨v, hv, hd⟩ := Option.bind_eq_some_iff.mp he
      refine ⟨ho, ?_⟩
      unfold wordEffect at hv
      split at hv
      next va _ _ =>
        split at hv
        next hw =>
          cases hv
          have h := Match.wordAt_write hm (r := 0) (o := o) (b := fbOf m0)
            (sz := 432) rfl (by omega) (fun i hi ↦ hw ⟨i, hi⟩)
          rw [decoded hpre hfr hf hj hd] at h
          exact h
        next => contradiction
      next =>
        split at hv
        next hw =>
          cases hv
          have h := (hf.word o e hd).2
          intro i hi
          have hi8 : i < 8 := by rwa [NativeRustcVm.length_wordBytes] at hi
          rw [addr_add, hm.mem 0 (fbOf m0) 432 rfl (o + i) (by omega), memByte, hw ⟨i, hi8⟩, ← addr_add]
          exact h i hi
        next => contradiction
    next => contradiction

private theorem call_fit {m0 st st' : MachineData} {V : BasisView}
    (hS : StackOk m0 novelEvalStack) (hfr : NFrame m0 st) (hf : BasisFit m0 st V)
    (hq : KmulPost st st') : BasisFit m0 st' V.call := by
  obtain ⟨hx, hsame, hsv⟩ := hq
  constructor
  · intro r e he
    by_cases hr : r = .X0
    · subst r
      simp only [BasisView.call, ↓reduceIte] at he
      obtain ⟨x, hX, h⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨y, hY, he⟩ := Option.bind_eq_some_iff.mp h
      cases he
      exact hx.trans (congrArg₂ kmul (hf.reg .X0 x hX) (hf.reg .X1 y hY))
    · simp only [BasisView.call, hr, ↓reduceIte] at he
      split at he
      next hs => exact (hsv.1 r hs).trans (hf.reg r e he)
      next => contradiction
  · intro o e he
    obtain ⟨ho, h⟩ := hf.word o e he
    exact ⟨ho, hfr.bytes_call hS (by native_decide) hsame (o := o)
      (by rw [NativeRustcVm.length_wordBytes]; omega) h⟩

variable [Host]

/-- Execute one checked basis block, preserving the frame and interpreting its dataflow. -/
theorem basis_block {m0 : MachineData} {st : MachineState} {V : BasisView} {ds : List Directive}
    {j : Option Nat} {S : SState} {x : Exit} {k : Nat} {Q : MachineState → Prop}
    (hpre : NovelEvalPre m0) (hfr : NFrame m0 st.data) (hf : BasisFit m0 st.data V)
    (hp : ds.IsInfixAt Host.prog k) (hc : exec ds (basisS j) = some (S, x))
    (hw : basisWrites j ds) (hpc : st.pc = Host.addrOf k)
    (hj : ∀ i ∈ j, i < wn m0) (h22 : j.isSome → V.reg .X22 = some (.arg .X3))
    (cont : ∀ u, NFrame m0 u.data → BasisFit m0 u.data (V.advance j S) →
      PcOk (Env.ofMachine st.data (basisRegions m0 j)) x (Host.addrOf (k + ds.length)) u →
      Eventually (step1 Host.exe) Q u) : Eventually (step1 Host.exe) Q st := by
  obtain ⟨hwf, hm⟩ := basis_env hpre hfr hf j hj h22
  have hF : 432 ≤ novelEvalStack := by native_decide
  have hw' : keepsRegs (basisS j) S (freeRegs slots) = true ∧
      ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 336 := after_eq hc ▸ hw
  refine exec_at hp hc hwf hpc hm fun u hu hpu ↦ cont u ?_
    (advance_fit hpre hfr hf hj hu) hpu
  exact hfr.of_block hm hu hwf rfl hw'.1 (r := 0) (a := fbOf m0) (n := 432) rfl (by native_decide) hw'.2
    (fun p h ↦ .inr (inRange_frame_sub hpre.1 hF (o := 0) (n := 336) (by native_decide)
      (by rwa [NativeRustcVm.addr_add_zero])))
    (fun q hq i hi ↦ by
      have hn := not_inRange_slot hpre.1 hF (o := 0) (n := 336) (by native_decide) (slots_le q hq) hi
        (.inl (slots_ge q hq))
      rwa [NativeRustcVm.addr_add_zero] at hn)

/-- Resume after a scalar multiply, retaining only the ABI-preserved dataflow. -/
theorem basis_call {env : Env} {next : Int64} {m0 : MachineData} {st : MachineState}
    {V : BasisView} {Q : MachineState → Prop} (hpre : NovelEvalPre m0)
    (hfr : NFrame m0 st.data) (hf : BasisFit m0 st.data V)
    (hmul : Spec (label NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost)
    (hpc : PcOk env (.call NativeRustcVmArm.Vm.Kmul.entryLabel) next st)
    (cont : ∀ u, NFrame m0 u.data → BasisFit m0 u.data V.call → u.pc = next →
      Eventually (step1 Host.exe) Q u) : Eventually (step1 Host.exe) Q st := by
  have hkle : 432 + kmulStack ≤ novelEvalStack := by native_decide
  refine call_then hpc hmul (hfr.stackOk hpre.1 rfl hkle) fun u hpu h ↦ ?_
  exact cont u (hfr.call hpre.1 hkle slots_le h.2.1 h.2.2) (call_fit hpre.1 hfr hf h) hpu

end

end NativeRustcVmArm.Whir.NovelEval
