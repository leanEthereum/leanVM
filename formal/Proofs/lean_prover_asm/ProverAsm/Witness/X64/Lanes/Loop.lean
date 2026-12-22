module

public import ProverAsm.Witness.X64.Lanes.CommitWalks
public import ProverAsm.Heavy
public meta import ProverAsm.Witness.X64.Lanes.CommitWalks

/-!
# The commit's loop of non-temporal stores

`Stream::copy_uninit`'s middle (`loopAt`): RAX the destination's 64-byte aligned address `A`, R15 the
source's `Sv`, RCX the offset `c`, R12 the bound `B`; each iteration copies the 64 bytes at `Sv + c`
to `A + c` by two `vmovups`/`vmovntdq` pairs, adds 64 to RCX and repeats while RCX is below R12.

- `LoopOk m A Sv B c`: the machine state at the loop's head, the chunks from `c` to `B` mapped, not
  wrapping, the destination's apart from the source's;
- `loop_spec`: the machine reaches the loop's exit (`loopOut`) with the bytes from `A + c` to `A + B`
  the source's from `Sv + c`, memory outside them as it was, and the registers but RCX, RDX the
  start's.
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure1Closure1

-- The leaves: a back edge and an exit, the copy's bytes, the registers.
theorem wCL_leaves : ∃ c, run code (jumpTable code) [loopAt, loopOut] loopAt cLT.S =
    some [⟨[(c, true)], wCL.S0, .at loopAt⟩, ⟨[(c, false)], wCL.S0, .at loopOut⟩] ∧
    c = .cmp .ult .W64 (.bin .add .W64 (.lit 64) (.var 71)) (.var 61) := by
  exact ⟨_, wCL, rfl⟩

theorem wCL_bytes : ∀ i < 64, findWrite 0 i wCL.S0.mem = some (.load 1 (8 * (i / 8)) 8, i % 8) := by
  decide +kernel

theorem wCL_regs : wCL.S0.reg .rcx = some (.bin .add .W64 (.lit 64) (.var 71)) ∧
    ∀ r ∈ allRegs, r ≠ .rcx → r ≠ .rdx → wCL.S0.reg r = cLT.S.reg r := by
  decide +kernel

theorem wCL_within : writesWithin wCL.S0 [(0, 0, 64)] = true := by decide +kernel

section
variable [Kraken.Labels]

/-- The loop's regions at offset `c`: the destination's and the source's 64 bytes. -/
@[expose] public def loopRegions (A Sv : BitVec 64) (c : Nat) : List (BitVec 64 × Nat) :=
  [(A + BitVec.ofNat 64 c, 64), (Sv + BitVec.ofNat 64 c, 64)]

/-- The loop's ghosts. -/
@[expose] public def loopVars (A Sv : BitVec 64) (B c : Nat) (j : Nat) : BitVec 64 :=
  if j = 70 then A else if j = 71 then BitVec.ofNat 64 c else if j = 72 then Sv
  else if j = 61 then BitVec.ofNat 64 B else 0

/-- The loop's environment. -/
@[expose] public def loopEnv (m : MachineData) (A Sv : BitVec 64) (B c : Nat) : Env :=
  cLT.env m (loopRegions A Sv c) (loopVars A Sv B c)

/-- **The loop's head**: RAX, R15, R12 and RCX; the bound a multiple of 64 past `c`; the chunks from
`c` to `B` mapped, not wrapping, apart. -/
public structure LoopOk (m : MachineData) (A Sv : BitVec 64) (B c : Nat) : Prop where
  rax : m.regs.get64 .rax = A
  r15 : m.regs.get64 .r15 = Sv
  r12 : m.regs.get64 .r12 = BitVec.ofNat 64 B
  rcx : m.regs.get64 .rcx = BitVec.ofNat 64 c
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
theorem loop_wf {m : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : LoopOk m A Sv B c) :
    (loopEnv m A Sv B c).WFRo := by
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro hne hb hb' ↦ ?_)
  · simp only [loopRegions, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨fun i hi ↦ h.dst i (by have := h.cB; omega),
        show (A + BitVec.ofNat 64 c).toNat + 64 ≤ 2 ^ 64 by have := h.dstNoWrap; have := h.cB; omega⟩
    · exact ⟨fun i hi ↦ h.src i (by have := h.cB; omega),
        show (Sv + BitVec.ofNat 64 c).toNat + 64 ≤ 2 ^ 64 by have := h.srcNoWrap; have := h.cB; omega⟩
  · have hr : r = 0 := by
      rcases r with _ | _ | r
      · rfl
      · exact absurd (by simp [cLT]) hro
      · simp [loopRegions] at hb
    subst hr
    rcases r' with _ | _ | r'
    · exact absurd rfl hne
    · simp only [loopRegions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb hb'
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨rfl, rfl⟩ := hb'
      have := h.apart
      have := h.cB
      unfold Apart at *
      omega
    · simp [loopRegions] at hb'

theorem loop_match {m : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : LoopOk m A Sv B c) :
    Match (loopEnv m A Sv B c) cLT.S m := by
  have hal : (A + BitVec.ofNat 64 c).toNat % 32 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 64),
      Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 64)]
    have := h.Aal; have := h.cmod; omega
  refine Tpl.match_of (by simp [RegionsOk, loopRegions, cLT]) (fun p hp ↦ ?_) (fun p hp ↦ by
    simp [cLT] at hp) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun w hw ↦ by simp [cLT] at hw)
    (fun p hp ↦ by simp [cLT] at hp)
  · simp only [cLT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h.rax
    · exact h.rcx
    · exact h.r15
    · exact h.r12
  · simp only [cLT, List.mem_singleton] at hp
    subst hp
    exact align_bound (r := 0) (k := 5) (by decide) hal
  · simp only [cLT, dstAddr, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show A + BitVec.ofNat 64 c = (A + BitVec.ofNat 64 c) + BitVec.ofInt 64 0
      simp
    · show BitVec.ofNat 64 32 + (A + BitVec.ofNat 64 c) = (A + BitVec.ofNat 64 c) + BitVec.ofInt 64 32
      rw [BitVec.add_comm]; rfl
    · show Sv + BitVec.ofNat 64 c = (Sv + BitVec.ofNat 64 c) + BitVec.ofInt 64 0
      simp

end

theorem cLT_some : ∀ r ∈ allRegs, (cLT.S.reg r).isSome = true := by decide +kernel

public section

variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- The byte at offset `i` of the chunk at offset `c` of `A`. -/
theorem addr_shift (A : BitVec 64) (c i : Nat) :
    A + BitVec.ofNat 64 c + BitVec.ofNat 64 i = A + BitVec.ofNat 64 (c + 64) + BitVec.ofNat 64 (i - 64) ∨
      i < 64 := by
  by_cases h : i < 64
  · exact .inr h
  · left
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      show c + i = c + 64 + (i - 64) by omega]

omit [Kraken.Labels] in
theorem add_shift (x : BitVec 64) (c : Nat) : x + BitVec.ofNat 64 (c + 64) = x + BitVec.ofNat 64 c + 64#64 := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

omit [Kraken.Labels] in
theorem toNat_shift {x : BitVec 64} {c : Nat} (h : (x + BitVec.ofNat 64 c).toNat + 64 < 2 ^ 64) :
    (x + BitVec.ofNat 64 (c + 64)).toNat = (x + BitVec.ofNat 64 c).toNat + 64 := by
  rw [add_shift, BitVec.toNat_add_of_lt (by rw [show (64#64).toNat = 64 from rfl]; omega)]
  rfl

omit [Kraken.Labels] in
theorem toNat_off {x : BitVec 64} {i n : Nat} (hx : x.toNat + n ≤ 2 ^ 64) (hi : i < n) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

omit [Kraken.Labels] in
theorem addr_more (x : BitVec 64) (c i : Nat) :
    x + BitVec.ofNat 64 (c + 64) + BitVec.ofNat 64 i = x + BitVec.ofNat 64 c + BitVec.ofNat 64 (64 + i) := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]

/-- **An iteration's bytes**: the destination chunk is the source chunk. -/
theorem loop_bytes {m d : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : LoopOk m A Sv B c)
    (hm : Match (loopEnv m A Sv B c) wCL.S0 d) {i : Nat} (hi : i < 64) :
    d.dmem.get? (A + BitVec.ofNat 64 c + BitVec.ofNat 64 i) =
      m.dmem.get? (Sv + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
  rw [hm.mem 0 (A + BitVec.ofNat 64 c) 64 rfl i hi]
  unfold memByte
  rw [wCL_bytes i hi]
  simp only
  rw [show (Sym.load 1 (8 * (i / 8)) 8).eval (loopEnv m A Sv B c) =
    (loopEnv m A Sv B c).load 1 (8 * (i / 8)) 8 from rfl, byteOf_load (by omega) (by decide)]
  rw [show 8 * (i / 8) + i % 8 = i by omega]
  have hmap := h.src i (by have := h.cB; omega)
  show some (((m.dmem.get? (Sv + BitVec.ofNat 64 c + BitVec.ofNat 64 i))).getD 0) = _
  revert hmap
  cases m.dmem.get? (Sv + BitVec.ofNat 64 c + BitVec.ofNat 64 i) <;> simp

/-- **An iteration writes only its destination chunk.** -/
theorem loop_same {m d : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : LoopOk m A Sv B c)
    (hm : Match (loopEnv m A Sv B c) wCL.S0 d) :
    SameOutside m.dmem d.dmem (InRange (A + BitVec.ofNat 64 c) 64) := by
  refine ((hm.sameOutside_within (loop_wf h) wCL_within).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ ↦ ?_)
  simp only [List.mem_singleton] at hp
  subst hp
  have hb' : (A + BitVec.ofNat 64 c, 64) = (b, sz) := Option.some.inj hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hb'
  simp only at h1 h2
  have := h.dstNoWrap
  have := h.cB
  rw [inRange_iff (by omega)]
  omega

/-- **An iteration keeps the registers but RCX and RDX.** -/
theorem loop_regs {m d : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : LoopOk m A Sv B c)
    (hm : Match (loopEnv m A Sv B c) wCL.S0 d) {r : Reg64} (h1 : r ≠ .rcx) (h2 : r ≠ .rdx) :
    d.regs.get64 r = m.regs.get64 r := by
  have hr := (wCL_regs.2 r (mem_allRegs r) h1 h2)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (cLT_some r (mem_allRegs r))
  exact (loop_match h).reg_eq hm hv (hr.trans hv)

/-- **The next iteration's head.** -/
theorem loop_next {m d : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : LoopOk m A Sv B c)
    (hm : Match (loopEnv m A Sv B c) wCL.S0 d) (hcB : c + 128 ≤ B) : LoopOk d A Sv B (c + 64) where
  rax := (loop_regs h hm (by decide) (by decide)).trans h.rax
  r15 := (loop_regs h hm (by decide) (by decide)).trans h.r15
  r12 := (loop_regs h hm (by decide) (by decide)).trans h.r12
  rcx := by
    rw [hm.regs .rcx _ wCL_regs.1]
    show BitVec.ofNat 64 64 + BitVec.ofNat 64 c = _
    rw [← BitVec.ofNat_add, Nat.add_comm]
  cB := hcB
  Bmod := h.Bmod
  cmod := by have := h.cmod; omega
  Blt := h.Blt
  Aal := h.Aal
  dst i hi := by
    rw [addr_more]
    exact hm.kept_ro (loop_wf h) _ (h.dst (64 + i) (by omega))
  dstNoWrap := by
    have := h.dstNoWrap
    rw [toNat_shift (by omega)]
    omega
  src i hi := by
    rw [addr_more]
    exact hm.kept_ro (loop_wf h) _ (h.src (64 + i) (by omega))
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

end

section
variable [Host] {k : Nat}

/-- **The loop**: from its head with `B - c = 64·(n + 1)`, the machine reaches its exit, the bytes
from `A + c` to `A + B` the source's from `Sv + c`, memory outside them as it was, the registers but
RCX and RDX and the direction flag the start's. -/
public theorem loop_spec (hp : Placed code k) : ∀ (n : Nat) {m : MachineData} {A Sv : BitVec 64}
    {B c : Nat}, B - c = 64 * (n + 1) → LoopOk m A Sv B c →
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + loopOut) ∧
      (∀ i < B - c, st.data.dmem.get? (A + BitVec.ofNat 64 c + BitVec.ofNat 64 i) =
        m.dmem.get? (Sv + BitVec.ofNat 64 c + BitVec.ofNat 64 i)) ∧
      SameOutside m.dmem st.data.dmem (InRange (A + BitVec.ofNat 64 c) (B - c)) ∧
      (∀ r, r ≠ .rcx → r ≠ .rdx → st.data.regs.get64 r = m.regs.get64 r) ∧
      Kept m.dmem st.data.dmem ∧ st.data.df = m.df) ⟨m, Host.addrOf (k + loopAt)⟩ := by
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro m A Sv B c hn h
    obtain ⟨cd, hw, hcd⟩ := wCL_leaves
    subst hcd
    have hwf := loop_wf h
    refine walk_then hp hw hwf ⟨trivial, trivial, trivial⟩ rfl (loop_match h)
      ⟨fun st hl ↦ ?_, fun st hl ↦ ?_, trivial⟩
  -- n = 0: the back edge is not taken.
  · obtain ⟨-, hc, -⟩ := hl
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, loopEnv, Tpl.env,
      Env.ofMachine, loopVars] at hc
    have h1 := hc.1
    simp only [low_W64, ext_W64] at h1
    have h2 : (BitVec.ofNat 64 64 + BitVec.ofNat 64 c).toNat < (BitVec.ofNat 64 B).toNat := by
      simpa [BitVec.ult] using h1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h2
    have := h.Blt
    have := h.cB
    omega
  · obtain ⟨hm, -, hpc⟩ := hl
    refine .done _ ⟨hpc, fun i hi ↦ loop_bytes h hm (by omega), by rw [hn]; exact loop_same h hm,
      fun r h1 h2 ↦ loop_regs h hm h1 h2, hm.kept_ro hwf, hm.df⟩
  -- n + 1: the back edge, then the rest.
  · obtain ⟨hm, -, hpc⟩ := hl
    have h' := loop_next h hm (by omega)
    have hwf := loop_wf h
    obtain ⟨d, pc⟩ := st
    simp only [Stop.Ok] at hpc
    subst hpc
    refine (ih (by omega) h').mono fun st ⟨hpc2, hb2, hs2, hr2, hk2, hd2⟩ ↦ ?_
    have hs1 := loop_same h hm
    have hdn := h.dstNoWrap
    have hsn := h.srcNoWrap
    have hap := h.apart
    unfold Apart at hap
    have e1 := toNat_shift (x := A) (c := c) (by omega)
    have hBc : B - (c + 64) = B - c - 64 := by omega
    refine ⟨hpc2, fun i hi ↦ ?_, fun a ha ↦ ?_, fun r h1 h2 ↦ (hr2 r h1 h2).trans (loop_regs h hm h1 h2),
      fun a ha ↦ hk2 _ (hm.kept_ro hwf _ ha), hd2.trans hm.df⟩
    · by_cases hi64 : i < 64
      · rw [hs2 _ fun hin ↦ ?_]
        · exact loop_bytes h hm hi64
        · rw [inRange_iff (by rw [e1]; omega), e1, toNat_off hdn hi] at hin
          omega
      · have := hb2 (i - 64) (by omega)
        rw [addr_more, addr_more, show 64 + (i - 64) = i by omega] at this
        rw [this, hs1 _ fun hin ↦ ?_]
        rw [inRange_iff (by omega), toNat_off hsn hi] at hin
        omega
    · rw [hs2 a fun hin ↦ ha ?_, hs1 a fun hin ↦ ha ?_]
      · rw [inRange_iff (by omega)] at hin ⊢
        omega
      · rw [inRange_iff (by rw [e1]; omega), e1] at hin
        rw [inRange_iff (by omega)]
        omega
  · obtain ⟨-, hc, -⟩ := hl
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, loopEnv, Tpl.env,
      Env.ofMachine, loopVars] at hc
    have h1 := hc.1
    simp only [low_W64, ext_W64] at h1
    have h2 : ¬ (BitVec.ofNat 64 64 + BitVec.ofNat 64 c).toNat < (BitVec.ofNat 64 B).toNat := by
      simpa [BitVec.ult] using h1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h2
    have := h.Blt
    have := h.cB
    omega

end

end ProverAsm.Witness.X64.Lanes
