module

public import ProverAsm.Witness.X64.Lanes.Tpl
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Layout.FillJob.Keccak.Cuts
public meta import ProverAsm.Layout.FillJob.Keccak.Cuts
public import ProverAsm.Witness.X64.Tramp.Stream

/-!
# `KECCAK`'s fill's trampoline: the streaming loop's walk

The middle of a column's stream copy (`.LBB420_235`, directive `2555`): R12 the destination's 64-byte
aligned address `A`, RCX the source's `Sv` plus `32`, RDX the offset `c`, RAX the bound `B`; each
iteration copies the 64 bytes at `Sv + c` to `A + c` by two `vmovups`/`vmovntdq` pairs, adds 64 to
RDX and repeats while RDX is below RAX. Region `0` is the destination's 64 bytes at `A + c`,
region `1` the source's at `Sv + c`.
-/

namespace ProverAsm.Contract.Layout.FillJobKeccak

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Witness.Closure0Closure2
open ProverAsm.Witness.X64.Lanes (Tpl)

@[expose] public section

/-- The loop's head and exit. -/
def lAt : Nat := 2555
def lOut : Nat := 2566

/-- The destination's 64 bytes at `A + c` (ghosts `70`, `71`). -/
def lDst : Sym := .bin .add .W64 (.var 70) (.var 71)

/-- The loop's template: the destination's and the source's 64 bytes (`A + c`, `Sv + c`, RCX ghost
`72` the source plus `32`), the bound (RAX, ghost `61`). -/
def lT : Tpl where
  sizes := [64, 64]
  ro := [1]
  regs := [(.r12, .var 70), (.rdx, .var 71), (.rcx, .var 72), (.rax, .var 61)]
  bounds := [alignFact 0 32]
  aliases := [(lDst, 0, 0), (.bin .add .W64 (.lit 32) lDst, 0, 32), (.bin .add .W64 lDst (.lit 32), 0, 32),
    (.bin .add .W64 (.var 72) (.var 71), 1, 32)]

end

set_option Elab.async false

public section

sym_walk wL := run code jt [lAt, lOut] lAt lT.S

end

theorem wL_leaves : ∃ c, run code jt [lAt, lOut] lAt lT.S =
    some [⟨[(c, true)], wL.S0, .at lAt⟩, ⟨[(c, false)], wL.S0, .at lOut⟩] ∧
    c = .cmp .ult .W64 (.bin .add .W64 (.lit 64) (.var 71)) (.var 61) :=
  ⟨_, wL, rfl⟩

theorem wL_bytes : ∀ i < 64, findWrite 0 i wL.S0.mem = some (.load 1 (8 * (i / 8)) 8, i % 8) := by
  decide +kernel

theorem wL_regs : wL.S0.reg .rdx = some (.bin .add .W64 (.lit 64) (.var 71)) ∧
    ∀ r ∈ allRegs, r ≠ .rdx → r ≠ .rsi → wL.S0.reg r = lT.S.reg r := by
  decide +kernel

theorem wL_within : writesWithin wL.S0 [(0, 0, 64)] = true := by decide +kernel

theorem lT_some : ∀ r ∈ allRegs, (lT.S.reg r).isSome = true := by decide +kernel

section
variable [Kraken.Labels]

/-- The loop's regions at offset `c`: the destination's and the source's 64 bytes. -/
@[expose] public def lRegions (A Sv : BitVec 64) (c : Nat) : List (BitVec 64 × Nat) :=
  [(A + BitVec.ofNat 64 c, 64), (Sv + BitVec.ofNat 64 c, 64)]

/-- The loop's ghosts. -/
@[expose] public def lVars (A Sv : BitVec 64) (B c : Nat) (j : Nat) : BitVec 64 :=
  if j = 70 then A else if j = 71 then BitVec.ofNat 64 c else if j = 72 then Sv + 32#64
  else if j = 61 then BitVec.ofNat 64 B else 0

/-- The loop's environment. -/
@[expose] public def lEnv (m : MachineData) (A Sv : BitVec 64) (B c : Nat) : Env :=
  lT.env m (lRegions A Sv c) (lVars A Sv B c)

/-- **The loop's head**: R12, RCX, RAX and RDX; the bound a multiple of 64 past `c`; the chunks
from `c` to `B` mapped, not wrapping, apart. -/
public structure LOk (m : MachineData) (A Sv : BitVec 64) (B c : Nat) : Prop where
  r12 : m.regs.get64 .r12 = A
  rcx : m.regs.get64 .rcx = Sv + 32#64
  rax : m.regs.get64 .rax = BitVec.ofNat 64 B
  rdx : m.regs.get64 .rdx = BitVec.ofNat 64 c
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
theorem l_wf {m : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : LOk m A Sv B c) :
    (lEnv m A Sv B c).WFRo := by
  refine ProverAsm.Witness.X64.Lanes.Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro hne hb hb' ↦ ?_)
  · simp only [lRegions, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨fun i hi ↦ h.dst i (by have := h.cB; omega),
        show (A + BitVec.ofNat 64 c).toNat + 64 ≤ 2 ^ 64 by have := h.dstNoWrap; have := h.cB; omega⟩
    · exact ⟨fun i hi ↦ h.src i (by have := h.cB; omega),
        show (Sv + BitVec.ofNat 64 c).toNat + 64 ≤ 2 ^ 64 by have := h.srcNoWrap; have := h.cB; omega⟩
  · have hr : r = 0 := by
      rcases r with _ | _ | r
      · rfl
      · exact absurd (by simp [lT]) hro
      · simp [lRegions] at hb
    subst hr
    rcases r' with _ | _ | r'
    · exact absurd rfl hne
    · simp only [lRegions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb hb'
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨rfl, rfl⟩ := hb'
      have := h.apart
      have := h.cB
      unfold Apart at *
      omega
    · simp [lRegions] at hb'

theorem l_match {m : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : LOk m A Sv B c) :
    Match (lEnv m A Sv B c) lT.S m := by
  have hal : (A + BitVec.ofNat 64 c).toNat % 32 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 64),
      Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 64)]
    have := h.Aal; have := h.cmod; omega
  refine ProverAsm.Witness.X64.Lanes.Tpl.match_of (by simp [RegionsOk, lRegions, lT]) (fun p hp ↦ ?_)
    (fun p hp ↦ by simp [lT] at hp) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun w hw ↦ by simp [lT] at hw)
    (fun p hp ↦ by simp [lT] at hp)
  · simp only [lT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h.r12
    · exact h.rdx
    · exact h.rcx
    · exact h.rax
  · simp only [lT, List.mem_singleton] at hp
    subst hp
    exact ProverAsm.Witness.X64.Lanes.align_bound (r := 0) (k := 5) (by decide) hal
  · simp only [lT, lDst, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show A + BitVec.ofNat 64 c = (A + BitVec.ofNat 64 c) + BitVec.ofInt 64 0
      simp
    · show BitVec.ofNat 64 32 + (A + BitVec.ofNat 64 c) = (A + BitVec.ofNat 64 c) + BitVec.ofInt 64 32
      rw [BitVec.add_comm]; rfl
    · show (A + BitVec.ofNat 64 c) + BitVec.ofNat 64 32 = (A + BitVec.ofNat 64 c) + BitVec.ofInt 64 32
      rfl
    · show (Sv + 32#64) + BitVec.ofNat 64 c = (Sv + BitVec.ofNat 64 c) + BitVec.ofInt 64 32
      rw [show BitVec.ofInt 64 32 = 32#64 from rfl]
      ac_rfl

/-- **An iteration's bytes**: the destination chunk is the source chunk. -/
theorem l_bytes {m d : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : LOk m A Sv B c)
    (hm : Match (lEnv m A Sv B c) wL.S0 d) {i : Nat} (hi : i < 64) :
    d.dmem.get? (A + BitVec.ofNat 64 c + BitVec.ofNat 64 i) =
      m.dmem.get? (Sv + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
  rw [hm.mem 0 (A + BitVec.ofNat 64 c) 64 rfl i hi]
  unfold memByte
  rw [wL_bytes i hi]
  simp only
  rw [show (Sym.load 1 (8 * (i / 8)) 8).eval (lEnv m A Sv B c) =
    (lEnv m A Sv B c).load 1 (8 * (i / 8)) 8 from rfl, byteOf_load (by omega) (by decide)]
  rw [show 8 * (i / 8) + i % 8 = i by omega]
  have hmap := h.src i (by have := h.cB; omega)
  show some (((m.dmem.get? (Sv + BitVec.ofNat 64 c + BitVec.ofNat 64 i))).getD 0) = _
  revert hmap
  cases m.dmem.get? (Sv + BitVec.ofNat 64 c + BitVec.ofNat 64 i) <;> simp

/-- **An iteration writes only its destination chunk.** -/
theorem l_same {m d : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : LOk m A Sv B c)
    (hm : Match (lEnv m A Sv B c) wL.S0 d) :
    SameOutside m.dmem d.dmem (InRange (A + BitVec.ofNat 64 c) 64) := by
  refine ((hm.sameOutside_within (l_wf h) wL_within).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ ↦ ?_)
  simp only [List.mem_singleton] at hp
  subst hp
  have hb' : (A + BitVec.ofNat 64 c, 64) = (b, sz) := Option.some.inj hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hb'
  simp only at h1 h2
  have := h.dstNoWrap
  have := h.cB
  rw [inRange_iff (by omega)]
  omega

/-- **An iteration keeps the registers but RDX and RSI.** -/
theorem l_regs {m d : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : LOk m A Sv B c)
    (hm : Match (lEnv m A Sv B c) wL.S0 d) {r : Reg64} (h1 : r ≠ .rdx) (h2 : r ≠ .rsi) :
    d.regs.get64 r = m.regs.get64 r := by
  have hr := (wL_regs.2 r (mem_allRegs r) h1 h2)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (lT_some r (mem_allRegs r))
  exact (l_match h).reg_eq hm hv (hr.trans hv)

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
theorem l_next {m d : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : LOk m A Sv B c)
    (hm : Match (lEnv m A Sv B c) wL.S0 d) (hcB : c + 128 ≤ B) : LOk d A Sv B (c + 64) where
  r12 := (l_regs h hm (by decide) (by decide)).trans h.r12
  rcx := (l_regs h hm (by decide) (by decide)).trans h.rcx
  rax := (l_regs h hm (by decide) (by decide)).trans h.rax
  rdx := by
    rw [hm.regs .rdx _ wL_regs.1]
    show BitVec.ofNat 64 64 + BitVec.ofNat 64 c = _
    rw [← BitVec.ofNat_add, Nat.add_comm]
  cB := hcB
  Bmod := h.Bmod
  cmod := by have := h.cmod; omega
  Blt := h.Blt
  Aal := h.Aal
  dst i hi := by
    rw [addr_more]
    exact hm.kept_ro (l_wf h) _ (h.dst (64 + i) (by omega))
  dstNoWrap := by
    have := h.dstNoWrap
    rw [toNat_shift (by omega)]
    omega
  src i hi := by
    rw [addr_more]
    exact hm.kept_ro (l_wf h) _ (h.src (64 + i) (by omega))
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
theorem l_cond {m : MachineData} {A Sv : BitVec 64} {B c : Nat} (h : LOk m A Sv B c) :
    (SBool.cmp .ult .W64 (.bin .add .W64 (.lit 64) (.var 71)) (.var 61)).eval (lEnv m A Sv B c) =
      decide (c + 64 < B) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, lEnv, ProverAsm.Witness.X64.Lanes.Tpl.env,
    Env.ofMachine, lVars, low_W64, ext_W64]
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
memory written only there, the registers but RDX and RSI and the direction flag kept, back to the
head while `c + 64 < B`. -/
public theorem loop_iter (hp : Placed code k) {A Sv : BitVec 64} {B : Nat} (c : Nat)
    (m : MachineData) (h : LOk m A Sv B c) :
    Eventually (step1 Host.exe) (fun st ↦
      ProverAsm.Witness.X64.Tramp.Copied m.dmem st.data.dmem (A + BitVec.ofNat 64 c) (Sv + BitVec.ofNat 64 c) 64 ∧
      SameOutside m.dmem st.data.dmem (InRange (A + BitVec.ofNat 64 c) 64) ∧
      Kept m.dmem st.data.dmem ∧
      ((∀ r, r ≠ .rdx → r ≠ .rsi → st.data.regs.get64 r = m.regs.get64 r) ∧ st.data.df = m.df) ∧
      (c + 64 < B → st.pc = Host.addrOf (k + lAt) ∧ LOk st.data A Sv B (c + 64)) ∧
      (B ≤ c + 64 → st.pc = Host.addrOf (k + lOut))) ⟨m, Host.addrOf (k + lAt)⟩ := by
  obtain ⟨cd, hw, hcd⟩ := wL_leaves
  subst hcd
  have hwf := l_wf h
  have hc := l_cond h
  refine walk_then hp hw hwf ⟨trivial, trivial, trivial⟩ rfl (l_match h)
    ⟨fun st hl ↦ ?_, fun st hl ↦ ?_, trivial⟩
  all_goals
    obtain ⟨hm, ⟨hcs, -⟩, hpc⟩ := hl
    simp only at hcs
    rw [hc] at hcs
    refine .done _ ⟨fun i hi ↦ l_bytes h hm hi, l_same h hm, hm.kept_ro hwf,
      ⟨fun r h1 h2 ↦ l_regs h hm h1 h2, hm.df⟩, fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · exact ⟨hpc, l_next h hm (by have := h.Bmod; have := h.cmod; omega)⟩
  · simp at hcs; omega
  · simp at hcs; omega
  · exact hpc

end

end ProverAsm.Contract.Layout.FillJobKeccak
