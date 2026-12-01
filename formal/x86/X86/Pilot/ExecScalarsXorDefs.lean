module

public import X86.Pilot.ExecScalarsMemAt
public import X86.Pilot.ExecScalarsPutLink
public import X86.Pilot.ExecScalarsReadPre

/-!
# `cpu::execute::execute_scalars`: the `XOR` arm's cuts

`XOR` (`a`, `b`, `c`): the cells `fp + a`, `fp + b`, `fp + c`; `read(ca)` (`XA`, at 426 after it), `read(cb)` (`XB`,
at 431), `put(cc, va ^ vb)` (`XC`, at 756), `bump_access_counts([ca, cb, cc])` into the row's counts at frame offset
520 (`XD`, at 864), then the row (869). `xor_ok`: what the model's success gives. `UFit`: `Mem::read`'s growth bound
on the reads vector, which `ReadPre` asks at each call; `ufit_of`: it holds while the reads are within the model's
bound.
-/

namespace X86.Pilot.ExecScalarsXorDefs

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemAt

@[expose] public section

/-- An `XOR`'s record: the tag 0, `a` at 4, `b` at 8, `c` at 12. -/
theorem opOf_xor {d : DataMem} {a : BitVec 64} {x y z : Nat} (h : opOf d a = .xor x y z) :
    (wordN d a 1).toNat = 0 ∧ x = u32 d (at' a 4) ∧ y = u32 d (at' a 8) ∧ z = u32 d (at' a 12) := by
  unfold opOf at h
  dsimp only at h
  split at h
  · injection h with h1 h2 h3
    exact ⟨by assumption, h1.symm, h2.symm, h3.symm⟩
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h <;> cases h

/-- The XOR of two words. -/
def xorW (u v : W2) : W2 := (u.1 ^^^ v.1, u.2 ^^^ v.2)

/-- **The model's `XOR` that succeeds**: the cells in range, the reads within the model's bound, the two reads,
`put`'s success, the arm's result. -/
theorem xor_ok {S : Sem} {C : Ctx} {pc fp : Nat} {mem : MemW} {g : S.G} {a b c : Nat} {r : ArmR S}
    (h : opStep S C pc fp mem g (.xor a b c) = .ok r) :
    fp + a < maxCells ∧ fp + b < maxCells ∧ fp + c < maxCells ∧ mem.unread.length < 2 ^ 32 ∧
      (mem.read (fp + a)).2.unread.length < 2 ^ 32 ∧ ∃ mw,
      ((mem.read (fp + a)).2.read (fp + b)).2.putS (fp + c)
        (xorW (mem.read (fp + a)).1 ((mem.read (fp + a)).2.read (fp + b)).1) = .ok mw ∧
      r = (0, (MemW.bump [fp + a, fp + b, fp + c] mw).1, (MemW.bump [fp + a, fp + b, fp + c] mw).2, g, pc + 1,
        fp) := by
  simp only [opStep, cellAt] at h
  by_cases ha : fp + a < maxCells
  · by_cases hb : fp + b < maxCells
    · by_cases hc : fp + c < maxCells
      · simp only [ha, hb, hc, ↓reduceIte, bind, Except.bind] at h
        unfold MemW.readS at h
        by_cases hu1 : mem.unread.length < 2 ^ 32
        · simp only [hu1, ↓reduceIte] at h
          generalize mem.read (fp + a) = p1 at h ⊢
          obtain ⟨va, m1⟩ := p1
          dsimp only at h ⊢
          by_cases hu2 : m1.unread.length < 2 ^ 32
          · simp only [hu2, ↓reduceIte] at h
            generalize m1.read (fp + b) = p2 at h ⊢
            obtain ⟨vb, m2⟩ := p2
            dsimp only at h ⊢
            cases hp : m2.putS (fp + c) (va.1 ^^^ vb.1, va.2 ^^^ vb.2) with
            | error e =>
              rw [hp] at h
              exact absurd h (by simp)
            | ok mw =>
              rw [hp] at h
              simp only [pure, Except.pure, Except.ok.injEq] at h
              exact ⟨ha, hb, hc, hu1, hu2, mw, hp, h.symm⟩
          · simp [hu2] at h
        · simp [hu1] at h
      · simp only [ha, hb, hc, ↓reduceIte] at h
        exact absurd h (by simp [bind, Except.bind])
    · simp only [ha, hb, ↓reduceIte] at h
      exact absurd h (by simp [bind, Except.bind])
  · simp only [ha, ↓reduceIte] at h
    exact absurd h (by simp [bind, Except.bind])

/-- `Mem::read`'s growth bound on the reads vector of the `Mem` at frame offset 272 (`ReadPre`'s third part). -/
def UFit (d : DataMem) (F : BitVec 64) : Prop :=
  lenAt d (at' (at' F 272) 104) = capAt d (at' (at' F 272) 104) →
    ncap 4 (capAt d (at' (at' F 272) 104)) * 4 ≤ 2 ^ 63 - 4

/-- `UFit` from the decoded `Mem`'s reads within the model's bound: full, the capacity is the length. -/
theorem ufit_of {d : DataMem} {F : BitVec 64} {mw : MemW} (hd : memOf d (at' F 272) = mw)
    (hl : mw.unread.length < 2 ^ 32) : UFit d F := by
  intro he
  have e : mw.unread.length = lenAt d (at' (at' F 272) 104) := by
    rw [← hd]
    show (u32s _ _ _).length = _
    simp [u32s]
  rw [← he]
  unfold ncap
  rw [show GrowAmortized.minNZ 4 = 4 from rfl]
  simp only [Nat.max_def]
  repeat' split
  all_goals omega

variable [AllocModel] [XHostV] {S : Sem} (GR : GRep S)

/-- What every `XOR` cut keeps: the turn's frame words, the bounds. -/
structure XK (m : MachineData) (s : StW S.G) (ca cb cc : Nat) (st : MachineState) : Prop where
  r14 : reg st.data .r14 = BitVec.ofNat 64 s.fp
  w48 : word st.data.dmem (at' (Fr m) 48) = BitVec.ofNat 64 (s.tr.bc s.pc)
  w60 : u32 st.data.dmem (at' (Fr m) 60) = s.pc + 1
  sv : Saved2 m s st.data.dmem
  ok : OkW s
  a28 : ca < maxCells
  b28 : cb < maxCells
  c28 : cc < maxCells
  pc1 : s.pc + 1 < 2 ^ 32

/-- **After the first read** (426): its word in RAX:RDX, the `Mem` at `m1`; the table `t` (0 `XOR`, 1 `MUL`) in R15's
low byte, as in the cuts after. -/
structure XA (k : Nat) (m : MachineData) (s : StW S.G) (ca cb cc t : Nat) (m1 : MemW) (va : W2)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 426)
  bd : Body GR m st
  dec : DecAt GR m st.data.dmem (m1, s.g, s.adv) (trCounted s)
  kp : XK m s ca cb cc st
  rax : reg st.data .rax = va.1
  rdx : reg st.data .rdx = va.2
  rbx : reg st.data .rbx = at' (Fr m) 272
  r12 : reg st.data .r12 = BitVec.ofNat 64 cb
  r15 : low .W8 (reg st.data .r15) = low .W8 (BitVec.ofNat 64 t)
  w16 : word st.data.dmem (at' (Fr m) 16) = BitVec.ofNat 64 ca
  w8 : word st.data.dmem (at' (Fr m) 8) = BitVec.ofNat 64 cc

/-- **After the second read** (431): the first word in RBP:R13, the second in RAX:RDX, the `Mem` at `m2`. -/
structure XB (k : Nat) (m : MachineData) (s : StW S.G) (ca cb cc t : Nat) (m2 : MemW) (va vb : W2)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 431)
  bd : Body GR m st
  dec : DecAt GR m st.data.dmem (m2, s.g, s.adv) (trCounted s)
  kp : XK m s ca cb cc st
  rbp : reg st.data .rbp = va.1
  r13 : reg st.data .r13 = va.2
  rax : reg st.data .rax = vb.1
  rdx : reg st.data .rdx = vb.2
  r12 : reg st.data .r12 = BitVec.ofNat 64 cb
  r15 : low .W8 (reg st.data .r15) = low .W8 (BitVec.ofNat 64 t)
  w16 : word st.data.dmem (at' (Fr m) 16) = BitVec.ofNat 64 ca
  w8 : word st.data.dmem (at' (Fr m) 8) = BitVec.ofNat 64 cc

/-- **After `put`** (756): RAX zero, the `Mem` at `mw`. -/
structure XC (k : Nat) (m : MachineData) (s : StW S.G) (ca cb cc t : Nat) (mw : MemW) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 756)
  bd : Body GR m st
  dec : DecAt GR m st.data.dmem (mw, s.g, s.adv) (trCounted s)
  kp : XK m s ca cb cc st
  rax : reg st.data .rax = 0
  rbp : reg st.data .rbp = at' (Fr m) 272
  r12 : reg st.data .r12 = BitVec.ofNat 64 cc
  r15 : low .W8 (reg st.data .r15) = low .W8 (BitVec.ofNat 64 t)
  w16 : word st.data.dmem (at' (Fr m) 16) = BitVec.ofNat 64 ca
  w416 : word st.data.dmem (at' (Fr m) 416) = BitVec.ofNat 64 cb

/-- **After `bump_access_counts`** (864): the counts before the bumps at 520, the table `t` in RBX. -/
structure XD (k : Nat) (m : MachineData) (s : StW S.G) (ca cb cc t : Nat) (mw : MemW) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 864)
  bd : Body GR m st
  dec : DecAt GR m st.data.dmem ((MemW.bump [ca, cb, cc] mw).2, s.g, s.adv) (trCounted s)
  kp : XK m s ca cb cc st
  rbx : reg st.data .rbx = BitVec.ofNat 64 t
  row : u32s st.data.dmem (at' (Fr m) 520) 3 = (MemW.bump [ca, cb, cc] mw).1

end

end X86.Pilot.ExecScalarsXorDefs
