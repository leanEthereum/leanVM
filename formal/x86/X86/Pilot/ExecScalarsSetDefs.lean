module

public import X86.Pilot.ExecScalarsMemAt
public import X86.Pilot.ExecScalarsPutLink

/-!
# `cpu::execute::execute_scalars`: the `SET` arm's cuts

`SET` (`o`, `k`): `put(fp + o, k)` (`SetP`, at 528 after it), `bump_access_counts([fp + o])` into the row's count
slot at frame offset 520 (`SetQ`, at 536 after it), then the row (869). `set_ok`: what the model's success gives.
-/

namespace X86.Pilot.ExecScalarsSetDefs

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemAt

@[expose] public section

/-- A `SET`'s record: `o` at 4, `k` at 8. -/
theorem opOf_set {d : DataMem} {a : BitVec 64} {o : Nat} {kv : W2} (h : opOf d a = .set o kv) :
    o = u32 d (at' a 4) ∧ kv = (word d (at' a 8), word d (at' a 16)) := by
  unfold opOf at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · injection h with h1 h2
        exact ⟨h1.symm, h2.symm⟩
      · split at h
        · cases h
        · split at h <;> cases h

/-- **The model's `SET` that succeeds**: the cell in range, `put`'s success, the arm's result. -/
theorem set_ok {S : Sem} {C : Ctx} {pc fp : Nat} {mem : MemW} {g : S.G} {o : Nat} {kv : W2} {r : ArmR S}
    (h : opStep S C pc fp mem g (.set o kv) = .ok r) :
    fp + o < maxCells ∧ ∃ mw, mem.putS (fp + o) kv = .ok mw ∧
      r = (2, (MemW.bump [fp + o] mw).1, (MemW.bump [fp + o] mw).2, g, pc + 1, fp) := by
  simp only [opStep, cellAt] at h
  by_cases hc : fp + o < maxCells
  · simp only [hc, ↓reduceIte, bind, Except.bind] at h
    cases hp : mem.putS (fp + o) kv with
    | error e =>
      rw [hp] at h
      exact absurd h (by simp)
    | ok mw =>
      rw [hp] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨hc, mw, rfl, h.symm⟩
  · simp only [hc, ↓reduceIte] at h
    exact absurd h (by simp [bind, Except.bind])

variable [AllocModel] [XHostV] {S : Sem} (GR : GRep S)

/-- **After `put`** (528): the cell `c` written, the `Mem` at `mw`. -/
structure SetP (k : Nat) (m : MachineData) (s : StW S.G) (c : Nat) (mw : MemW) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 528)
  bd : Body GR m st
  dec : DecAt GR m st.data.dmem (mw, s.g, s.adv) (trCounted s)
  rax : reg st.data .rax = 0
  rbx : reg st.data .rbx = at' (Fr m) 272
  rbp : reg st.data .rbp = BitVec.ofNat 64 c
  r14 : reg st.data .r14 = BitVec.ofNat 64 s.fp
  w48 : word st.data.dmem (at' (Fr m) 48) = BitVec.ofNat 64 (s.tr.bc s.pc)
  w60 : u32 st.data.dmem (at' (Fr m) 60) = s.pc + 1
  sv : Saved2 m s st.data.dmem
  ok : OkW s
  c28 : c < maxCells
  pc1 : s.pc + 1 < 2 ^ 32

/-- **After `bump_access_counts`** (536): the cell's count before its bump at 520. -/
structure SetQ (k : Nat) (m : MachineData) (s : StW S.G) (c : Nat) (mw : MemW) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 536)
  bd : Body GR m st
  dec : DecAt GR m st.data.dmem ((MemW.bump [c] mw).2, s.g, s.adv) (trCounted s)
  r14 : reg st.data .r14 = BitVec.ofNat 64 s.fp
  w48 : word st.data.dmem (at' (Fr m) 48) = BitVec.ofNat 64 (s.tr.bc s.pc)
  w60 : u32 st.data.dmem (at' (Fr m) 60) = s.pc + 1
  row : u32 st.data.dmem (at' (Fr m) 520) = (MemW.bump [c] mw).1.getD 0 0
  sv : Saved2 m s st.data.dmem
  ok : OkW s
  pc1 : s.pc + 1 < 2 ^ 32

end

end X86.Pilot.ExecScalarsSetDefs
