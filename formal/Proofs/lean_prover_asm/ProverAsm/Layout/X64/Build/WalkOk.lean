module

public import ProverAsm.Layout.X64.Build.S2BCuts
public import Elf.X64.Sym.Cfg.At2

/-!
# A walk whose every leaf passes a compiled check

`walkOkS`, `walkOkB` and `walkOkD` check every leaf of a cut's walk at once (`leafOkS`, `leafOkB`, `leafOkD`), so the
walk's leaves are not named. `At2.walkOk` takes the step on from such a check: each leaf that passes it continues.
A leaf that passes `leafOkS` or `leafOkB` and is a call returns to the cut's `ret` (`leafOkS_ret`, `leafOkB_ret`),
the return address the cut's environment pushes.

An edge whose leaf does not hold some of the target's words (the dispatch's statics and `Pool`, which `cDb` leaves out
of `cD`) reaches the target without them; `At2.withWords` adds them from facts about memory there.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A walk whose leaves pass `chk`**: each leaf that passes it continues to `R`, a call leaf returning where the
cut's environment says. -/
theorem At2.walkOk {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k)
    (hA : At2 k m0 fsz Out H A P g st) {chk : Leaf → Bool}
    (hw : (match run code jt cuts A.i A.S with
      | some lv => lv.all chk
      | none => false) = true)
    (hret : ∀ lf, chk lf = true → lf.stop.RetOk (A.envAt k g st.data) k) {R : MachineState → Prop}
    (cont : ∀ lf, chk lf = true → ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  split at hw
  · rename_i lv hr
    have hall := List.all_eq_true.mp hw
    exact At2.walk hp hA hr (allOf_of_forall fun lf hl => hret lf (hall lf hl))
      (allOf_of_forall fun lf hl => cont lf (hall lf hl))
  · cases hw

/-- **More words at a cut**: at `A`, words `ws` that memory holds there, at `A` with them. -/
theorem At2.withWords (hA : At2 k m0 fsz Out H A P g st) {ws : List Write}
    (hw : ∀ w ∈ ws, ∀ i < w.n, st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (A.envAt k g st.data)) i)) :
    At2 k m0 fsz Out H { A with words := A.words ++ ws } P g st :=
  { hA with
    m := { hA.m with
      known := fun w hw' i hi => (List.mem_append.mp hw').elim (fun h => hA.m.known w h i hi) fun h => hw w h i hi } }

end

section
variable [Host] {k : Nat} {g : Nat → BitVec 64} {d : MachineData}

/-- A call `callOkB` accepts returns to the cut's `ret`. -/
theorem callOkB_ret {A : Cut2} {tgt : Nat → Option EdgeB} {lim : List (Nat × Nat × Nat)} {l : Label} {r : Nat}
    {S : SState} (h : callOkB A tgt lim l r S = true) : (A.envAt k g d).ret = (Host.addrOf (k + r)).toBitVec := by
  simp only [callOkB, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1]
  rfl

/-- **A call leaf `leafOkB` accepts** returns to the cut's `ret`. -/
theorem leafOkB_ret {A : Cut2} {tgt : Nat → Option EdgeB} {lim : List (Nat × Nat × Nat)} {lf : Leaf}
    (h : leafOkB A tgt lim lf = true) : lf.stop.RetOk (A.envAt k g d) k := by
  unfold leafOkB at h
  rcases lf with ⟨cs, S, stop⟩
  cases stop with
  | call l r => exact callOkB_ret h
  | callAt t r =>
    cases t <;> simp only [Bool.false_eq_true] at h
    exact callOkB_ret h
  | _ => trivial

/-- **A call leaf `leafOkS` accepts** returns to the cut's `ret`. -/
theorem leafOkS_ret {A : Cut2} {tgt : Nat → Option Cut2} {res : Nat} {lim : List (Nat × Nat × Nat)} {lf : Leaf}
    (h : leafOkS A tgt res lim lf = true) : lf.stop.RetOk (A.envAt k g d) k := by
  unfold leafOkS at h
  rcases lf with ⟨cs, S, stop⟩
  cases stop with
  | call l r =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    show (Host.addrOf (k + A.ret)).toBitVec = _
    rw [h.1.2]
  | callAt t r => cases h
  | _ => trivial

end

end

end ProverAsm.Layout.X64.Build
