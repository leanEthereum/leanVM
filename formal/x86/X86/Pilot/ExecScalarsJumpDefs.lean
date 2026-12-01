module

public import X86.Pilot.ExecScalarsXorDefs
public import X86.Pilot.ExecScalarsGSpec

/-!
# `cpu::execute::execute_scalars`: the `JUMP` arm's contracts and model

`GPow::log_below(&mut g = RDI, x = RSI, bound = RDX)` in the model's terms (`LogSpec`, a hypothesis like `GrowSpec`,
to be discharged from `LogBelowDefs`' contract once the `GPow`'s representation is instantiated): RAX 1 and RDX the
model's log when it is below the bound, RAX 0 otherwise, the `GPow` the model's after (`GEff`). `LogLaw`: the model's
log is below the bound (a law on `Sem`'s instantiation, as `log_below` returns). `opOf_jump`, `jump_ok`: what the
model's `JUMP` that succeeds gives.
-/

namespace X86.Pilot.ExecScalarsJumpDefs

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsGSpec

@[expose] public section

/-- `GPow::log_below`. -/
def logL : Label := "_RNvMs_NtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu5hintsNtB4_4GPow9log_below"

/-- The model's log is below the bound. -/
def LogLaw (S : Sem) : Prop := ∀ g x n K g', S.logBelow g x n = (some K, g') → K < n

variable [AllocModel] {S : Sem}

/-- `log_below(&mut g = RDI, x = RSI, bound = RDX)`. -/
def LogPre (GR : GRep S) (m : MachineData) : Prop := GCallAt GR m (reg m .rdi)

/-- The model's `logBelow`: RAX its being some, RDX its value, the `GPow` after. -/
def LogPost (GR : GRep S) (m m' : MachineData) : Prop :=
  reg m' .rax = (if (S.logBelow (GR.dec m.dmem (reg m .rdi)) (reg m .rsi) (reg m .rdx).toNat).1.isSome then 1 else 0) ∧
    (∀ K, (S.logBelow (GR.dec m.dmem (reg m .rdi)) (reg m .rsi) (reg m .rdx).toNat).1 = some K →
      reg m' .rdx = BitVec.ofNat 64 K) ∧
    GEff GR m.dmem m'.dmem (reg m .rdi) (Win m)
      (S.logBelow (GR.dec m.dmem (reg m .rdi)) (reg m .rsi) (reg m .rdx).toNat).2 ∧ Regs m m'

/-- **`GPow::log_below`'s contract**, a hypothesis of the `JUMP` arm. -/
def LogSpec [XHostV] (GR : GRep S) : Prop := Spec (Labels.label logL) (LogPre GR) (LogPost GR)

omit [AllocModel] in
/-- A `JUMP`'s record: the tag 4, `c` at 4, `d` at 8, `f` at 12. -/
theorem opOf_jump {d : DataMem} {a : BitVec 64} {x y z : Nat} (h : opOf d a = .jump x y z) :
    (wordN d a 1).toNat = 4 ∧ x = u32 d (at' a 4) ∧ y = u32 d (at' a 8) ∧ z = u32 d (at' a 12) := by
  unfold opOf at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · injection h with h1 h2 h3
            exact ⟨by assumption, h1.symm, h2.symm, h3.symm⟩
          · cases h

omit [AllocModel] in
theorem inK_some {v : W2} {c : BitVec 64} (h : inK v = some c) : v.2 = 0 ∧ c = v.1 := by
  unfold inK at h
  by_cases h0 : v.2 = 0
  · simp only [h0, ↓reduceIte, Option.some.injEq] at h
    exact ⟨h0, h.symm⟩
  · simp at h
    exact ⟨h.1, h.2.symm⟩

omit [AllocModel] in
/-- **The model's `JUMP` that succeeds**: the cells in range, the three reads within the model's bound and in `K`,
the bumps; `c = 0` the next instruction, else both logs defined and the jump. -/
theorem jump_ok {C : Ctx} {pc fp : Nat} {mem : MemW} {g : S.G} {a b c : Nat} {r : ArmR S}
    (h : opStep S C pc fp mem g (.jump a b c) = .ok r) :
    fp + a < maxCells ∧ fp + b < maxCells ∧ fp + c < maxCells ∧ mem.unread.length < 2 ^ 32 ∧
      (mem.read (fp + a)).2.unread.length < 2 ^ 32 ∧
      ((mem.read (fp + a)).2.read (fp + b)).2.unread.length < 2 ^ 32 ∧
      (mem.read (fp + a)).1.2 = 0 ∧ ((mem.read (fp + a)).2.read (fp + b)).1.2 = 0 ∧
      (((mem.read (fp + a)).2.read (fp + b)).2.read (fp + c)).1.2 = 0 ∧
      ((mem.read (fp + a)).1.1 = 0 → r = (4, (MemW.bump [fp + a, fp + b, fp + c]
        (((mem.read (fp + a)).2.read (fp + b)).2.read (fp + c)).2).1, (MemW.bump [fp + a, fp + b, fp + c]
        (((mem.read (fp + a)).2.read (fp + b)).2.read (fp + c)).2).2, g, pc + 1, fp)) ∧
      ((mem.read (fp + a)).1.1 ≠ 0 → ∃ npc g1 nfp g2,
        S.logBelow g ((mem.read (fp + a)).2.read (fp + b)).1.1 C.nops = (some npc, g1) ∧
        S.logBelow g1 (((mem.read (fp + a)).2.read (fp + b)).2.read (fp + c)).1.1 maxCells = (some nfp, g2) ∧
        r = (4, (MemW.bump [fp + a, fp + b, fp + c] (((mem.read (fp + a)).2.read (fp + b)).2.read (fp + c)).2).1,
          (MemW.bump [fp + a, fp + b, fp + c] (((mem.read (fp + a)).2.read (fp + b)).2.read (fp + c)).2).2, g2, npc,
          nfp)) := by
  simp only [opStep, cellAt] at h
  by_cases ha : fp + a < maxCells
  · by_cases hb : fp + b < maxCells
    · by_cases hc : fp + c < maxCells
      · simp only [ha, hb, hc, ↓reduceIte, bind, Except.bind] at h
        refine ⟨ha, hb, hc, ?_⟩
        unfold MemW.readS at h
        by_cases hu1 : mem.unread.length < 2 ^ 32
        · simp only [hu1, ↓reduceIte] at h
          refine ⟨hu1, ?_⟩
          generalize mem.read (fp + a) = p1 at h ⊢
          obtain ⟨va, m1⟩ := p1
          dsimp only at h ⊢
          by_cases hu2 : m1.unread.length < 2 ^ 32
          · simp only [hu2, ↓reduceIte] at h
            refine ⟨hu2, ?_⟩
            cases hk1 : inK va with
            | none => simp [hk1, throw, throwThe, MonadExceptOf.throw] at h
            | some c1 =>
            obtain ⟨hka, rfl⟩ := inK_some hk1
            simp only [hk1] at h
            generalize m1.read (fp + b) = p2 at h ⊢
            obtain ⟨vb, m2⟩ := p2
            dsimp only at h ⊢
            by_cases hu3 : m2.unread.length < 2 ^ 32
            · simp only [hu3, ↓reduceIte] at h
              refine ⟨hu3, hka, ?_⟩
              cases hk2 : inK vb with
              | none => simp [hk2, throw, throwThe, MonadExceptOf.throw] at h
              | some c2 =>
              obtain ⟨hkb, rfl⟩ := inK_some hk2
              simp only [hk2] at h
              generalize m2.read (fp + c) = p3 at h ⊢
              obtain ⟨vf, m3⟩ := p3
              dsimp only at h ⊢
              cases hk3 : inK vf with
              | none => simp [hk3, throw, throwThe, MonadExceptOf.throw] at h
              | some c3 =>
              obtain ⟨hkf, rfl⟩ := inK_some hk3
              simp only [hk3] at h
              refine ⟨hkb, hkf, fun h0 => ?_, fun h0 => ?_⟩
              · simp only [h0, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
                exact h.symm
              · simp only [h0, ↓reduceIte] at h
                split at h
                · rename_i npc hnpc
                  split at h
                  · rename_i nfp hnfp
                    simp only [pure, Except.pure, Except.ok.injEq] at h
                    exact ⟨npc, _, nfp, _, Prod.ext hnpc rfl, Prod.ext hnfp rfl, h.symm⟩
                  · simp [throw, throwThe, MonadExceptOf.throw] at h
                · simp [throw, throwThe, MonadExceptOf.throw] at h
            · simp only [hu3, ↓reduceIte] at h
              split at h <;> simp [throw, throwThe, MonadExceptOf.throw] at h
          · simp only [hu2, ↓reduceIte] at h
            split at h <;> simp [throw, throwThe, MonadExceptOf.throw] at h
        · simp [hu1] at h
      · simp only [ha, hb, hc, ↓reduceIte] at h
        exact absurd h (by simp [bind, Except.bind])
    · simp only [ha, hb, ↓reduceIte] at h
      exact absurd h (by simp [bind, Except.bind])
  · simp only [ha, ↓reduceIte] at h
    exact absurd h (by simp [bind, Except.bind])

end

end X86.Pilot.ExecScalarsJumpDefs
