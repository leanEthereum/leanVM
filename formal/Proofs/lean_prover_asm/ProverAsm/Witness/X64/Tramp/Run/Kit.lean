module

public import Elf.X64.Sym.Cfg.At2
public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# `run`'s trampoline: steps of a cut proof that walk nothing

`At2.reshape`: the machine at a cut `A` is at `B`, `A` with other known words and aliases, when
those hold. The head of `run`'s task loop is first reached knowing less of the closure than the
loop's cuts know (its pointers are loads of the closure's words there, ghosts in the loop); this
step turns the one into the other.
-/

namespace NativeRustcX64.Sym.Cfg

@[expose] public section

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {x : α} {v : β} :
    ∀ {l : List (α × β)}, l.lookup x = some v → (x, v) ∈ l
  | [], h => by cases h
  | (a, b) :: l, h => by
    by_cases hx : x = a
    · subst hx
      simp only [List.lookup, beq_self_eq_true] at h
      cases h
      exact List.mem_cons_self
    · simp only [List.lookup, beq_eq_false_iff_ne.mpr hx] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **Other words and aliases at a cut**: at `A`, the machine is at `A` with the known words `ws`
and the aliases `al`, when they hold. -/
theorem At2.reshape (hA : At2 k m0 fsz Out H A P g st) {ws : List Write}
    {al : List (Sym × Nat × Int)}
    (hk : ∀ w ∈ ws, ∀ i < w.n,
      st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (A.envAt k g st.data)) i))
    (ha : ∀ q ∈ al, q.1.eval (A.envAt k g st.data) =
      (A.envAt k g st.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' g st.data) :
    At2 k m0 fsz Out H { A with words := ws, aliases := al } P' g st :=
  ⟨hA.pc, hA.fixed, hA.wf,
    { hA.m with
      known := fun w hw i hi ↦ hk w hw i hi
      aliases := fun x r o h ↦ ha (x, r, o) (lookup_mem h) },
    hA.kept, hA.frame, hA.outer, hA.born, hP⟩

end

end NativeRustcX64.Sym.Cfg
