module

public import X86.Pilot.ExecScalarsXorDefs
public import X86.Pilot.FieldMul

/-!
# `cpu::execute::execute_scalars`: the `MUL` arm's cuts

`MUL` (`a`, `b`, `c`) shares `XOR`'s arm (337) up to the tag's test: then the back-solve (355 to 420, `MAt`), the two
reads (`XA`, `XB` with the table 1), `field::mul` of the two words (`MQ`, at 439 after it), `put(cc, product)` (`XC`),
`bump_access_counts` (`XD`), the row. `mul_ok`: what the model's success gives. `mulW`: `field::mul`'s product of two
words with `G_SPILL`; `MulLaw`: the model's `mulE` is it (a law on `Sem`'s instantiation). `MulBackOk`: the
back-solve's step.
-/

namespace X86.Pilot.ExecScalarsMulDefs

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemAt
open X86.Pilot.ExecScalarsXorDefs

@[expose] public section

/-- A `MUL`'s record: the tag 1, `a` at 4, `b` at 8, `c` at 12. -/
theorem opOf_mul {d : DataMem} {a : BitVec 64} {x y z : Nat} (h : opOf d a = .mul x y z) :
    (wordN d a 1).toNat = 1 ∧ x = u32 d (at' a 4) ∧ y = u32 d (at' a 8) ∧ z = u32 d (at' a 12) := by
  unfold opOf at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · injection h with h1 h2 h3
      exact ⟨by assumption, h1.symm, h2.symm, h3.symm⟩
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h <;> cases h

/-- `field::mul`'s product of two words (low, high) with `G_SPILL`, as `FieldMul.prod`. -/
def mulW (u v : W2) : W2 :=
  ((mulF128 gSpillW (pair u.2 u.1) (pair v.2 v.1)).extractLsb' 0 64,
    (mulF128 gSpillW (pair u.2 u.1) (pair v.2 v.1)).extractLsb' 64 64)

/-- The model's product is `field::mul`'s: a law on `Sem`'s instantiation. -/
def MulLaw (S : Sem) : Prop := ∀ u v, S.mulE u v = mulW u v

/-- **The model's `MUL` that succeeds**: the cells in range, the back-solve's success, the reads within the model's
bound, the two reads, `put`'s success, the arm's result. -/
theorem mul_ok {S : Sem} {C : Ctx} {pc fp : Nat} {mem : MemW} {g : S.G} {a b c : Nat} {r : ArmR S}
    (h : opStep S C pc fp mem g (.mul a b c) = .ok r) :
    fp + a < maxCells ∧ fp + b < maxCells ∧ fp + c < maxCells ∧ ∃ mb,
      backSolve S (fp + a) (fp + b) (fp + c) mem = .ok mb ∧ mb.unread.length < 2 ^ 32 ∧
      (mb.read (fp + a)).2.unread.length < 2 ^ 32 ∧ ∃ mw,
      ((mb.read (fp + a)).2.read (fp + b)).2.putS (fp + c)
        (S.mulE (mb.read (fp + a)).1 ((mb.read (fp + a)).2.read (fp + b)).1) = .ok mw ∧
      r = (1, (MemW.bump [fp + a, fp + b, fp + c] mw).1, (MemW.bump [fp + a, fp + b, fp + c] mw).2, g, pc + 1,
        fp) := by
  simp only [opStep, cellAt] at h
  by_cases ha : fp + a < maxCells
  · by_cases hb : fp + b < maxCells
    · by_cases hc : fp + c < maxCells
      · simp only [ha, hb, hc, ↓reduceIte, bind, Except.bind] at h
        cases hbs : backSolve S (fp + a) (fp + b) (fp + c) mem with
        | error e =>
          rw [hbs] at h
          exact absurd h (by simp)
        | ok mb =>
          rw [hbs] at h
          dsimp only at h
          refine ⟨ha, hb, hc, mb, rfl, ?_⟩
          unfold MemW.readS at h
          by_cases hu1 : mb.unread.length < 2 ^ 32
          · simp only [hu1, ↓reduceIte] at h
            generalize mb.read (fp + a) = p1 at h ⊢
            obtain ⟨va, m1⟩ := p1
            dsimp only at h ⊢
            by_cases hu2 : m1.unread.length < 2 ^ 32
            · simp only [hu2, ↓reduceIte] at h
              generalize m1.read (fp + b) = p2 at h ⊢
              obtain ⟨vb, m2⟩ := p2
              dsimp only at h ⊢
              cases hp : m2.putS (fp + c) (S.mulE va vb) with
              | error e =>
                rw [hp] at h
                exact absurd h (by simp)
              | ok mw =>
                rw [hp] at h
                simp only [pure, Except.pure, Except.ok.injEq] at h
                exact ⟨hu1, hu2, mw, rfl, h.symm⟩
            · simp [hu2] at h
          · simp [hu1] at h
      · simp only [ha, hb, hc, ↓reduceIte] at h
        exact absurd h (by simp [bind, Except.bind])
    · simp only [ha, hb, ↓reduceIte] at h
      exact absurd h (by simp [bind, Except.bind])
  · simp only [ha, ↓reduceIte] at h
    exact absurd h (by simp [bind, Except.bind])

/-- `field::mul`. -/
def mulL : Label := "_RNvNtCsfbRHrTo4UN0_17stable_primitives5field3mul"

/-- `field::mul`'s contract at its label. -/
def FMulSpec [XHostV] : Prop := Spec (Labels.label mulL) FieldMul.Pre FieldMul.Post

variable [AllocModel] [XHostV] {S : Sem} (GR : GRep S)

/-- **The back-solve's ends** (at `o`: 355 its start, 420 its end): the `Mem` at `mw`, the cells saved (frame words 16
and 8, R12), the tag 1 in R15's low byte. -/
structure MAt (k : Nat) (m : MachineData) (s : StW S.G) (ca cb cc o : Nat) (mw : MemW) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + o)
  bd : Body GR m st
  dec : DecAt GR m st.data.dmem (mw, s.g, s.adv) (trCounted s)
  kp : XK m s ca cb cc st
  r12 : reg st.data .r12 = BitVec.ofNat 64 cb
  r15 : low .W8 (reg st.data .r15) = low .W8 (BitVec.ofNat 64 1)
  w16 : word st.data.dmem (at' (Fr m) 16) = BitVec.ofNat 64 ca
  w8 : word st.data.dmem (at' (Fr m) 8) = BitVec.ofNat 64 cc

/-- **After `field::mul`** (439): the product `p` in RAX:RDX, the `Mem` at `m2`, the second cell at frame word 416. -/
structure MQ (k : Nat) (m : MachineData) (s : StW S.G) (ca cb cc : Nat) (m2 : MemW) (p : W2) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 439)
  bd : Body GR m st
  dec : DecAt GR m st.data.dmem (m2, s.g, s.adv) (trCounted s)
  kp : XK m s ca cb cc st
  rax : reg st.data .rax = p.1
  rdx : reg st.data .rdx = p.2
  r15 : low .W8 (reg st.data .r15) = low .W8 (BitVec.ofNat 64 1)
  w16 : word st.data.dmem (at' (Fr m) 16) = BitVec.ofNat 64 ca
  w8 : word st.data.dmem (at' (Fr m) 8) = BitVec.ofNat 64 cc
  w416 : word st.data.dmem (at' (Fr m) 416) = BitVec.ofNat 64 cb

/-- **The back-solve** (`Mem::cell`, `F128::inv`, `field::mul`, `put`): from 355 to 420, under the model's. -/
def MulBackOk (k : Nat) : Prop :=
  ∀ m s ca cb cc mb st, JtOk m → MAt GR k m s ca cb cc 355 s.mem st → backSolve S ca cb cc s.mem = .ok mb →
    Eventually stepX (MAt GR k m s ca cb cc 420 mb) st

end

end X86.Pilot.ExecScalarsMulDefs
