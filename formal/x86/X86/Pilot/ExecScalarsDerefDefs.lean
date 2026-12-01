module

public import X86.Pilot.ExecScalarsJumpDefs

/-!
# `cpu::execute::execute_scalars`: the `DEREF` arm's model and cuts

`DEREF` (`o1`, `o2`, `o3`, mode): `read(a1)` with `a1 = fp + o1`, the pointer in `K`, `a2` by `derefAddr` (a
`log_below`, maybe `g_pow` and a second `log_below`), `a3 = fp + o3`, the mode's write (`derefMode`), the bumps.
`deref_ok`: what the model's success gives. The cuts: the mode's dispatch (`DM`, 495, `_66`: `a2` in R12, `a1` at frame
word 416, `o3` at 8, the mode at 16) and after the mode's write (`DQ`, 851, `_127`). The steps between them are
`DerefPreOk` (arm to `DM`) and `DerefModeOk` (`DM` to `DQ`); `xk_g`, `rowAt_g`: a cut's facts for the state with the
`GPow` replaced, as the shared steps after `DQ` state them on `s.g`.
-/

namespace X86.Pilot.ExecScalarsDerefDefs

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsXorDefs
open X86.Pilot.ExecScalarsJumpDefs

@[expose] public section

/-- A `DEREF`'s record: the tag 3, `o1` at 4, `o2` at 8, `o3` at 12, the mode the byte at 1. -/
theorem opOf_deref {d : DataMem} {a : BitVec 64} {x y z md : Nat} (h : opOf d a = .deref x y z md) :
    (wordN d a 1).toNat = 3 ∧ x = u32 d (at' a 4) ∧ y = u32 d (at' a 8) ∧ z = u32 d (at' a 12) ∧
      md = (wordN d (at' a 1) 1).toNat := by
  unfold opOf at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · injection h with h1 h2 h3 h4
          exact ⟨by assumption, h1.symm, h2.symm, h3.symm, h4.symm⟩
        · split at h <;> cases h

variable {S : Sem}

/-- **The model's `DEREF` that succeeds**. -/
theorem deref_ok {C : Ctx} {pc fp : Nat} {mem : MemW} {g : S.G} {a b c md : Nat} {r : ArmR S}
    (h : opStep S C pc fp mem g (.deref a b c md) = .ok r) :
    fp + a < maxCells ∧ mem.unread.length < 2 ^ 32 ∧ (mem.read (fp + a)).1.2 = 0 ∧ fp + c < maxCells ∧
      ∃ a2 g1 mq gq, derefAddr S g (mem.read (fp + a)).1.1 b (mem.read (fp + a)).1 = .ok (a2, g1) ∧
        derefMode S pc fp a2 (fp + c) md (mem.read (fp + a)).2 g1 = .ok (mq, gq) ∧
        r = (3, (MemW.bump [fp + a, a2, fp + c] mq).1, (MemW.bump [fp + a, a2, fp + c] mq).2, gq, pc + 1, fp) := by
  simp only [opStep, cellAt] at h
  by_cases ha : fp + a < maxCells
  · simp only [ha, ↓reduceIte, bind, Except.bind] at h
    unfold MemW.readS at h
    by_cases hu1 : mem.unread.length < 2 ^ 32
    · simp only [hu1, ↓reduceIte] at h
      generalize mem.read (fp + a) = p1 at h ⊢
      obtain ⟨p, m1⟩ := p1
      dsimp only at h ⊢
      cases hk : inK p with
      | none => simp [hk, throw, throwThe, MonadExceptOf.throw] at h
      | some pa =>
      obtain ⟨hp2, rfl⟩ := inK_some hk
      simp only [hk] at h
      cases hd : derefAddr S g p.1 b p with
      | error e => simp [hd] at h
      | ok x =>
      obtain ⟨a2, g1⟩ := x
      simp only [hd] at h
      by_cases hc : fp + c < maxCells
      · simp only [hc, ↓reduceIte] at h
        cases hm : derefMode S pc fp a2 (fp + c) md m1 g1 with
        | error e => simp [hm] at h
        | ok y =>
        obtain ⟨mq, gq⟩ := y
        simp only [hm, pure, Except.pure, Except.ok.injEq] at h
        exact ⟨ha, hu1, hp2, hc, a2, g1, mq, gq, rfl, hm, h.symm⟩
      · simp [hc] at h
    · simp [hu1] at h
  · simp only [ha, ↓reduceIte] at h
    exact absurd h (by simp [bind, Except.bind])

/-- `derefAddr`'s cell is below `MAX_CELLS`, under the law that a log is below its bound. -/
theorem derefAddr_lt (hlaw : LogLaw S) {g g' : S.G} {pa : BitVec 64} {o2 a2 : Nat} {p : W2}
    (h : derefAddr S g pa o2 p = .ok (a2, g')) : a2 < maxCells := by
  have hslow : ∀ g0, derefSlow S g0 pa o2 p = .ok (a2, g') → a2 < maxCells := fun g0 h' => by
    unfold derefSlow at h'
    split at h'
    · rename_i c g1 hc
      simp only [Except.ok.injEq, Prod.mk.injEq] at h'
      rw [← h'.1]
      exact hlaw _ _ _ _ _ hc
    · cases h'
  unfold derefAddr at h
  split at h
  · split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      omega
    · exact hslow _ h
  · exact hslow _ h

variable [AllocModel] [XHostV] (GR : GRep S)

/-- **The mode's dispatch** (495): the pointer's cell `a2` in R12, the `GPow` at `g1`, `a1` at frame word 416, `o3` at
8, the mode at 16, `fp` in RBP, `pc` in RBX. -/
structure DM (k : Nat) (m : MachineData) (s : StW S.G) (a1 a2 o3 md : Nat) (m1 : MemW) (g1 : S.G)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 495)
  bd : Body GR m st
  dec : DecAt GR m st.data.dmem (m1, g1, s.adv) (trCounted s)
  r14 : reg st.data .r14 = BitVec.ofNat 64 s.fp
  w48 : word st.data.dmem (at' (Fr m) 48) = BitVec.ofNat 64 (s.tr.bc s.pc)
  w60 : u32 st.data.dmem (at' (Fr m) 60) = s.pc + 1
  sv : Saved2 m s st.data.dmem
  ok : OkW s
  pc1 : s.pc + 1 < 2 ^ 32
  rbp : reg st.data .rbp = BitVec.ofNat 64 s.fp
  rbx : reg st.data .rbx = BitVec.ofNat 64 s.pc
  r12 : reg st.data .r12 = BitVec.ofNat 64 a2
  a28 : a1 < maxCells
  b28 : a2 < maxCells
  o32 : o3 < 2 ^ 32
  md8 : md < 256
  w416 : word st.data.dmem (at' (Fr m) 416) = BitVec.ofNat 64 a1
  w8 : word st.data.dmem (at' (Fr m) 8) = BitVec.ofNat 64 o3
  w16 : word st.data.dmem (at' (Fr m) 16) = BitVec.ofNat 64 md
  jt : JtOk m
  lt : s.pc < (ctx m).nops

/-- **After the mode's write** (851): the `Mem` at `mq`, the `GPow` at `gq`; `a1` at frame word 416, `a2` in R12,
`a3` at frame word 8, the `Mem`'s address in RBP, the cells' slots in R15. -/
structure DQ (k : Nat) (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mq : MemW) (gq : S.G)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 851)
  bd : Body GR m st
  dec : DecAt GR m st.data.dmem (mq, gq, s.adv) (trCounted s)
  kp : XK m s a1 a2 a3 st
  rbp : reg st.data .rbp = at' (Fr m) 272
  r15 : reg st.data .r15 = at' (Fr m) 64
  r12 : reg st.data .r12 = BitVec.ofNat 64 a2
  w416 : word st.data.dmem (at' (Fr m) 416) = BitVec.ofNat 64 a1
  w8 : word st.data.dmem (at' (Fr m) 8) = BitVec.ofNat 64 a3

/-- **From the arm to the mode's dispatch**: the read, the pointer in `K`, `derefAddr`'s calls. -/
def DerefPreOk (k : Nat) : Prop :=
  ∀ m s st a b c md a2 g1, (ctx m).op s.pc = .deref a b c md → ArmAt GR k m s st → s.fp + a < maxCells →
    s.mem.unread.length < 2 ^ 32 → (s.mem.read (s.fp + a)).1.2 = 0 →
    derefAddr S s.g (s.mem.read (s.fp + a)).1.1 b (s.mem.read (s.fp + a)).1 = .ok (a2, g1) →
    Eventually stepX (DM GR k m s (s.fp + a) a2 c md (s.mem.read (s.fp + a)).2 g1) st

/-- **The mode's write**: `a3`'s check, then `put`, `link` or `note` and `put`. -/
def DerefModeOk (k : Nat) : Prop :=
  ∀ m s st a1 a2 o3 md m1 g1 mq gq, DM GR k m s a1 a2 o3 md m1 g1 st → s.fp + o3 < maxCells →
    derefMode S s.pc s.fp a2 (s.fp + o3) md m1 g1 = .ok (mq, gq) →
    Eventually stepX (DQ GR k m s a1 a2 (s.fp + o3) mq gq) st

omit [AllocModel] [XHostV] in
/-- `XK` for the state with the `GPow` replaced. -/
theorem xk_g {m : MachineData} {s : StW S.G} {ca cb cc : Nat} {st : MachineState} (g' : S.G)
    (h : XK m s ca cb cc st) : XK m { s with g := g' } ca cb cc st :=
  ⟨h.r14, h.w48, h.w60, h.sv, ⟨h.ok.pc, h.ok.fp, h.ok.steps, h.ok.bc, h.ok.fpc, h.ok.rl⟩, h.a28, h.b28, h.c28, h.pc1⟩

/-- `RowAt` back from the state with the `GPow` replaced. -/
theorem rowAt_g {k : Nat} {m : MachineData} {s : StW S.G} {r : ArmR S} {st : MachineState} {g' : S.G}
    (h : RowAt GR k m { s with g := g' } r st) : RowAt GR k m s r st :=
  ⟨h.pc, h.bd, h.rbx, h.rax, h.r15, h.rbp, h.r14, h.w60, h.w48, h.row, h.sv, h.dec,
    ⟨h.ok.pc, h.ok.fp, h.ok.steps, h.ok.bc, h.ok.fpc, h.ok.rl⟩, h.nxt, h.fpc, h.wid⟩

end

end X86.Pilot.ExecScalarsDerefDefs
