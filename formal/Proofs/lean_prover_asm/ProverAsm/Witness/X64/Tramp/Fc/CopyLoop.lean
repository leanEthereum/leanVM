module

public import ProverAsm.Witness.X64.Lanes.Tpl
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessWitnessClosure0
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessWitnessClosure0
public import ProverAsm.Witness.X64.Tramp.Stream
public import ProverAsm.Witness.X64.Tramp.Fc.GatherInner

/-!
# A round's stream copy: the loop of non-temporal stores

`Stream::copy_uninit`'s middle in a round of `from_committed`'s trampoline (`.LBB206_59`,
directives `754` to `765`): RBX the destination's 64-byte aligned address `A`, R12 the source's
`Sv`, RAX the offset `c`, R15 the bound `B`; each iteration copies the 64 bytes at `Sv + c` to
`A + c` by two `vmovups`/`vmovntdq` pairs, adds 64 to RAX and repeats while RAX is below R15.

- `RLoopOk m A Sv B c`: the machine state at the loop's head;
- `rloop_iter`: one iteration, as `ntLoop` (`ProverAsm.Witness.X64.Tramp.Stream`) asks.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0
open ProverAsm.Witness.X64.Lanes (Tpl align_bound)

@[expose] public section

/-- The loop's head, `.LBB206_59`, and its exit. -/
def rlAt : Nat := 754
def rlOut : Nat := 765

/-- The destination's 64 bytes at `A + c` (ghosts 70 and 71) and the source's at `Sv + c` (72). -/
def rlDst : Sym := .bin .add .W64 (.var 70) (.var 71)

def rLT : Tpl where
  sizes := [64, 64]
  ro := [1]
  regs := [(.rbx, .var 70), (.rax, .var 71), (.r12, .var 72), (.r15, .var 61)]
  bounds := [alignFact 0 32]
  aliases := [(rlDst, 0, 0), (.bin .add .W64 (.lit 32) rlDst, 0, 32),
    (.bin .add .W64 (.var 72) (.var 71), 1, 0)]

end

set_option Elab.async false

public section

sym_walk wRL := run code (jumpTable code) [rlAt, rlOut] rlAt rLT.S

end

theorem wRL_leaves : ∃ c, run code (jumpTable code) [rlAt, rlOut] rlAt rLT.S =
    some [⟨[(c, true)], wRL.S0, .at rlAt⟩, ⟨[(c, false)], wRL.S0, .at rlOut⟩] ∧
    c = .cmp .ult .W64 (.bin .add .W64 (.lit 64) (.var 71)) (.var 61) := by
  exact ⟨_, wRL, rfl⟩

theorem wRL_bytes : ∀ i < 64, findWrite 0 i wRL.S0.mem = some (.load 1 (8 * (i / 8)) 8, i % 8) := by
  decide +kernel

theorem wRL_regs : wRL.S0.reg .rax = some (.bin .add .W64 (.lit 64) (.var 71)) ∧
    ∀ r ∈ allRegs, r ≠ .rax → r ≠ .rcx → wRL.S0.reg r = rLT.S.reg r := by
  decide +kernel

theorem wRL_within : writesWithin wRL.S0 [(0, 0, 64)] = true := by decide +kernel

theorem rLT_some : ∀ r ∈ allRegs, (rLT.S.reg r).isSome = true := by decide +kernel

section
variable [Kraken.Labels]

/-- The loop's regions at offset `c`: the destination's and the source's 64 bytes. -/
@[expose] public def rlRegions (A Sv : BitVec 64) (c : Nat) : List (BitVec 64 × Nat) :=
  [(A + BitVec.ofNat 64 c, 64), (Sv + BitVec.ofNat 64 c, 64)]

/-- The loop's ghosts. -/
@[expose] public def rlVars (A Sv : BitVec 64) (B c : Nat) (j : Nat) : BitVec 64 :=
  if j = 70 then A else if j = 71 then BitVec.ofNat 64 c else if j = 72 then Sv
  else if j = 61 then BitVec.ofNat 64 B else 0

/-- The loop's environment. -/
@[expose] public def rlEnv (m : MachineData) (A Sv : BitVec 64) (B c : Nat) : Env :=
  rLT.env m (rlRegions A Sv c) (rlVars A Sv B c)

/-- **The loop's head**: RBX, R12, R15 and RAX; the bound a multiple of 64 past `c`; the chunks
from `c` to `B` mapped, not wrapping, apart. -/
public structure RLoopOk (m : MachineData) (A Sv : BitVec 64) (B c : Nat) : Prop where
  rbx : m.regs.get64 .rbx = A
  r12 : m.regs.get64 .r12 = Sv
  r15 : m.regs.get64 .r15 = BitVec.ofNat 64 B
  rax : m.regs.get64 .rax = BitVec.ofNat 64 c
  cB : c + 64 ≤ B
  Bmod : B % 64 = 0
  cmod : c % 64 = 0
  Blt : B < 2 ^ 32
  Aal : A.toNat % 64 = 0
  dst : Mapped m.dmem (A + BitVec.ofNat 64 c) (B - c)
  dstNoWrap : (A + BitVec.ofNat 64 c).toNat + (B - c) ≤ 2 ^ 64
  src : Mapped m.dmem (Sv + BitVec.ofNat 64 c) (B - c)
  srcNoWrap : (Sv + BitVec.ofNat 64 c).toNat + (B - c) ≤ 2 ^ 64
  apart : Apart (A + BitVec.ofNat 64 c) (B - c) (Sv + BitVec.ofNat 64 c) (B - c)

end

public section

variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem rl_wf {m : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : RLoopOk m A Sv B c) :
    (rlEnv m A Sv B c).WFRo := by
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro hne hb hb' ↦ ?_)
  · simp only [rlRegions, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨fun i hi ↦ h.dst i (by have := h.cB; omega),
        show (A + BitVec.ofNat 64 c).toNat + 64 ≤ 2 ^ 64 by have := h.dstNoWrap; have := h.cB; omega⟩
    · exact ⟨fun i hi ↦ h.src i (by have := h.cB; omega),
        show (Sv + BitVec.ofNat 64 c).toNat + 64 ≤ 2 ^ 64 by have := h.srcNoWrap; have := h.cB; omega⟩
  · have hr : r = 0 := by
      rcases r with _ | _ | r
      · rfl
      · exact absurd (by simp [rLT]) hro
      · simp [rlRegions] at hb
    subst hr
    rcases r' with _ | _ | r'
    · exact absurd rfl hne
    · simp only [rlRegions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb hb'
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨rfl, rfl⟩ := hb'
      have := h.apart
      have := h.cB
      unfold Apart at *
      omega
    · simp [rlRegions] at hb'

theorem rl_match {m : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : RLoopOk m A Sv B c) :
    Match (rlEnv m A Sv B c) rLT.S m := by
  have hal : (A + BitVec.ofNat 64 c).toNat % 32 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 64),
      Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 64)]
    have := h.Aal; have := h.cmod; omega
  refine Tpl.match_of (by simp [RegionsOk, rlRegions, rLT]) (fun p hp ↦ ?_) (fun p hp ↦ by
    simp [rLT] at hp) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun w hw ↦ by simp [rLT] at hw)
    (fun p hp ↦ by simp [rLT] at hp)
  · simp only [rLT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h.rbx
    · exact h.rax
    · exact h.r12
    · exact h.r15
  · simp only [rLT, List.mem_singleton] at hp
    subst hp
    exact align_bound (r := 0) (k := 5) (by decide) hal
  · simp only [rLT, rlDst, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show A + BitVec.ofNat 64 c = (A + BitVec.ofNat 64 c) + BitVec.ofInt 64 0
      simp
    · show BitVec.ofNat 64 32 + (A + BitVec.ofNat 64 c) = (A + BitVec.ofNat 64 c) + BitVec.ofInt 64 32
      rw [BitVec.add_comm]; rfl
    · show Sv + BitVec.ofNat 64 c = (Sv + BitVec.ofNat 64 c) + BitVec.ofInt 64 0
      simp

/-- **An iteration's bytes**: the destination chunk is the source chunk. -/
theorem rl_bytes {m d : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : RLoopOk m A Sv B c)
    (hm : Match (rlEnv m A Sv B c) wRL.S0 d) {i : Nat} (hi : i < 64) :
    d.dmem.get? (A + BitVec.ofNat 64 c + BitVec.ofNat 64 i) =
      m.dmem.get? (Sv + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
  rw [hm.mem 0 (A + BitVec.ofNat 64 c) 64 rfl i hi]
  unfold memByte
  rw [wRL_bytes i hi]
  simp only
  rw [show (Sym.load 1 (8 * (i / 8)) 8).eval (rlEnv m A Sv B c) =
    (rlEnv m A Sv B c).load 1 (8 * (i / 8)) 8 from rfl, byteOf_load (by omega) (by decide)]
  rw [show 8 * (i / 8) + i % 8 = i by omega]
  have hmap := h.src i (by have := h.cB; omega)
  show some (((m.dmem.get? (Sv + BitVec.ofNat 64 c + BitVec.ofNat 64 i))).getD 0) = _
  revert hmap
  cases m.dmem.get? (Sv + BitVec.ofNat 64 c + BitVec.ofNat 64 i) <;> simp

/-- **An iteration writes only its destination chunk.** -/
theorem rl_same {m d : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : RLoopOk m A Sv B c)
    (hm : Match (rlEnv m A Sv B c) wRL.S0 d) :
    SameOutside m.dmem d.dmem (InRange (A + BitVec.ofNat 64 c) 64) := by
  refine ((hm.sameOutside_within (rl_wf h) wRL_within).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ ↦ ?_)
  simp only [List.mem_singleton] at hp
  subst hp
  have hb' : (A + BitVec.ofNat 64 c, 64) = (b, sz) := Option.some.inj hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hb'
  simp only at h1 h2
  have := h.dstNoWrap
  have := h.cB
  rw [inRange_iff (by omega)]
  omega

/-- **An iteration keeps the registers but RAX and RCX.** -/
theorem rl_regs {m d : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : RLoopOk m A Sv B c)
    (hm : Match (rlEnv m A Sv B c) wRL.S0 d) {r : Reg64} (h1 : r ≠ .rax) (h2 : r ≠ .rcx) :
    d.regs.get64 r = m.regs.get64 r := by
  have hr := (wRL_regs.2 r (mem_allRegs r) h1 h2)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (rLT_some r (mem_allRegs r))
  exact (rl_match h).reg_eq hm hv (hr.trans hv)

omit [Kraken.Labels] in
theorem add_shift (x : BitVec 64) (c : Nat) :
    x + BitVec.ofNat 64 (c + 64) = x + BitVec.ofNat 64 c + 64#64 := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

omit [Kraken.Labels] in
theorem toNat_shift {x : BitVec 64} {c : Nat} (h : (x + BitVec.ofNat 64 c).toNat + 64 < 2 ^ 64) :
    (x + BitVec.ofNat 64 (c + 64)).toNat = (x + BitVec.ofNat 64 c).toNat + 64 := by
  rw [add_shift, BitVec.toNat_add_of_lt (by rw [show (64#64).toNat = 64 from rfl]; omega)]
  rfl

omit [Kraken.Labels] in
theorem addr_more (x : BitVec 64) (c i : Nat) :
    x + BitVec.ofNat 64 (c + 64) + BitVec.ofNat 64 i = x + BitVec.ofNat 64 c + BitVec.ofNat 64 (64 + i) := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]

/-- **The next iteration's head.** -/
theorem rl_next {m d : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : RLoopOk m A Sv B c)
    (hm : Match (rlEnv m A Sv B c) wRL.S0 d) (hcB : c + 128 ≤ B) : RLoopOk d A Sv B (c + 64) where
  rbx := (rl_regs h hm (by decide) (by decide)).trans h.rbx
  r12 := (rl_regs h hm (by decide) (by decide)).trans h.r12
  r15 := (rl_regs h hm (by decide) (by decide)).trans h.r15
  rax := by
    rw [hm.regs .rax _ wRL_regs.1]
    show BitVec.ofNat 64 64 + BitVec.ofNat 64 c = _
    rw [← BitVec.ofNat_add, Nat.add_comm]
  cB := hcB
  Bmod := h.Bmod
  cmod := by have := h.cmod; omega
  Blt := h.Blt
  Aal := h.Aal
  dst i hi := by
    rw [addr_more]
    exact hm.kept_ro (rl_wf h) _ (h.dst (64 + i) (by omega))
  dstNoWrap := by
    have := h.dstNoWrap
    rw [toNat_shift (by omega)]
    omega
  src i hi := by
    rw [addr_more]
    exact hm.kept_ro (rl_wf h) _ (h.src (64 + i) (by omega))
  srcNoWrap := by
    have := h.srcNoWrap
    rw [toNat_shift (by omega)]
    omega
  apart := by
    have := h.apart
    have h1 := h.dstNoWrap
    have h2 := h.srcNoWrap
    unfold Apart at *
    rw [toNat_shift (by omega), toNat_shift (by omega)]
    omega

/-- The loop's condition at offset `c`: back to the head while `c + 64 < B`. -/
theorem rl_cond {m : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : RLoopOk m A Sv B c) :
    (SBool.cmp .ult .W64 (.bin .add .W64 (.lit 64) (.var 71)) (.var 61)).eval (rlEnv m A Sv B c) =
      decide (c + 64 < B) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, rlEnv, Tpl.env, Env.ofMachine, rlVars,
    low_W64, ext_W64]
  simp only [show (71 = 70) = False by decide, show (61 = 70) = False by decide,
    show (61 = 71) = False by decide, show (61 = 72) = False by decide, ite_false, ite_true]
  have := h.Blt; have := h.cB
  simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 64 < 2 ^ 64 by decide), Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 64 + c < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show B < 2 ^ 64 by omega),
    Nat.add_comm]

end

section
variable [Host] {k : Nat}

/-- **One iteration of the loop**, as `ntLoop` asks: the 64 bytes at `Sv + c` copied to `A + c`,
memory written only there, the registers but RAX and RCX and the direction flag kept, back to the
head while `c + 64 < B`. -/
public theorem rloop_iter (hp : Placed code k) {A Sv : BitVec 64} {B : Nat} (c : Nat)
    (m : MachineData) (h : RLoopOk m A Sv B c) :
    Eventually (step1 Host.exe) (fun st ↦
      Copied m.dmem st.data.dmem (A + BitVec.ofNat 64 c) (Sv + BitVec.ofNat 64 c) 64 ∧
      SameOutside m.dmem st.data.dmem (InRange (A + BitVec.ofNat 64 c) 64) ∧
      Kept m.dmem st.data.dmem ∧
      ((∀ r, r ≠ .rax → r ≠ .rcx → st.data.regs.get64 r = m.regs.get64 r) ∧ st.data.df = m.df) ∧
      (c + 64 < B → st.pc = Host.addrOf (k + rlAt) ∧ RLoopOk st.data A Sv B (c + 64)) ∧
      (B ≤ c + 64 → st.pc = Host.addrOf (k + rlOut))) ⟨m, Host.addrOf (k + rlAt)⟩ := by
  obtain ⟨cd, hw, hcd⟩ := wRL_leaves
  subst hcd
  have hwf := rl_wf h
  have hc := rl_cond h
  refine walk_then hp hw hwf ⟨trivial, trivial, trivial⟩ rfl (rl_match h)
    ⟨fun st hl ↦ ?_, fun st hl ↦ ?_, trivial⟩
  all_goals
    obtain ⟨hm, ⟨hcs, -⟩, hpc⟩ := hl
    simp only at hcs
    rw [hc] at hcs
    refine .done _ ⟨fun i hi ↦ rl_bytes h hm hi, rl_same h hm, hm.kept_ro hwf,
      ⟨fun r h1 h2 ↦ rl_regs h hm h1 h2, hm.df⟩, fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · exact ⟨hpc, rl_next h hm (by have := h.Bmod; have := h.cmod; omega)⟩
  · simp at hcs; omega
  · simp at hcs; omega
  · exact hpc

end

end ProverAsm.Witness.X64.Tramp.Fc
