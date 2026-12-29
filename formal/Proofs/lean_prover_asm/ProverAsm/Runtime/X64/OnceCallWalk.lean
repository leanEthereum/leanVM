module

public import Bridge.ProverAsm.Statement.Runtime.Once
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.Ranges
public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Frame
public import Elf.X64.Sym
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
public meta import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall

/-!
# The walks of the pinned `Once::call`

Runs of the symbolic executor over `Once::call`'s code (`Isa.OnceCall.code`). Three of them together cover it from the
two words it starts with in the sequential view, `3` and `0`:

- from the entry with the word `0` (`entry0_eq`) the one exit is the return;
- from the entry with the word `3` (`entry3_eq`) the one exit is the call of the closure through the vtable's
  `call_mut` word, returning to directive 77: the word set to `1`, the six callee-saved registers and the state
  `0` in the frame;
- from directive 77 with the word `1` (`back_eq`) the one exit is the return: the word set to what the state holds.

The futex wait and wake, and the call of `__errno_location`, are in none of them. Two more walks are for the
concurrent view: from directive 77 with the word `5`, a caller waiting, the one exit is the futex wake (`wake_eq`), and
from the wake's return, directive 87, the one exit is the return (`tail_eq`). `entry_match` puts every `OncePre`
state in the first two walks' environment.
-/

namespace ProverAsm.Runtime.OnceWalk

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Isa
open ProverX64V3Clmul.KeccakGkr (scratchRet_iff toNat_add_of_lt toNat_sub_of_le stackOk_mapped)

@[expose] public section

/-- The entry's environment: region 0 the 112 bytes below RSP and the return address, 1 the `Once` word, 2 and 3 the
GOT slots of `syscall` and `__errno_location`, 4 the vtable's `call_mut` word (2 to 4 read only), which holds `f`
(variable 0). -/
abbrev envE [Kraken.Labels] (m : MachineData) (f ret : BitVec 64) : Env :=
  { Env.ofMachine m [(rspOf m - 112#64, 120), (reg m .rdi, 4), (gotAddr "syscall", 8),
      (gotAddr "__errno_location", 8), (reg m .rdx + 32#64, 8)] (fun _ ↦ f) ret with
    roRegions := [2, 3, 4] }

/-- The entry's walk state, before the words: RSP at 112 in region 0, RDI region 1, RDX 32 below region 4, the GOT
labels at regions 2 and 3. -/
def sEntry0 : SState :=
  { init [120, 4, 8, 8, 8] [(.rsp, .ptr 0 112), (.rdi, .ptr 1 0), (.rdx, .ptr 4 (-32))]
      [("syscall@GOTPCREL", 2), ("__errno_location@GOTPCREL", 3)] with roRegions := [2, 3, 4] }

/-- The entry's walk state with the `Once` word `w` and the closure's address known. -/
def sEntry (w : Nat) : SState := (sEntry0.withKnownBytes 4 0 8 (.var 0)).withKnownBytes 1 0 4 (.lit w)

/-- The variables of the return's walk: the callee-saved registers at the entry `m`. -/
def savedVars (m : MachineData) : Nat → BitVec 64
  | 0 => reg m .rbx
  | 1 => reg m .r12
  | 2 => reg m .r13
  | 3 => reg m .r14
  | 4 => reg m .r15
  | _ => reg m .rbp

/-- The return's environment, in the closure's memory `m2`: the frame with the return address, and the word. -/
abbrev envB [Kraken.Labels] (m m2 : MachineData) : Env :=
  Env.ofMachine m2 [(rspOf m - 112#64, 120), (reg m .rdi, 4)] (savedVars m) 0

/-- The state at the closure's return (directive 77), before what the frame holds. -/
def sBack0 : SState := init [120, 4] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 104), (.rbx, .ptr 1 0)]

/-- `S₀` with the frame's six pushed registers. -/
def withSaves (S₀ : SState) : SState :=
  ((((((S₀.withKnownBytes 0 64 8 (.var 0)).withKnownBytes 0 72 8 (.var 1)).withKnownBytes 0 80 8
    (.var 2)).withKnownBytes 0 88 8 (.var 3)).withKnownBytes 0 96 8 (.var 4)).withKnownBytes 0 104 8
    (.var 5))

/-- The state at the closure's return: the frame holds the six pushed registers, the word is `1`. -/
def sBack : SState := (withSaves sBack0).withKnownBytes 1 0 4 (.lit 1)

/-- The variables of the walk to the wake: those of `savedVars`, and `syscall`'s address (variable 6). -/
def wakeVars (m : MachineData) (sys : BitVec 64) : Nat → BitVec 64
  | 6 => sys
  | n => savedVars m n

/-- The environment of the walk to the wake: the return's, with the GOT slot of `syscall` (region 2, read only). -/
abbrev envQ [Kraken.Labels] (m m2 : MachineData) (sys ret : BitVec 64) : Env :=
  { Env.ofMachine m2 [(rspOf m - 112#64, 120), (reg m .rdi, 4), (gotAddr "syscall", 8)] (wakeVars m sys) ret with
    roRegions := [2] }

/-- `sBack0` with the GOT slot of `syscall`. -/
def sWake0 : SState :=
  { init [120, 4, 8] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 104), (.rbx, .ptr 1 0)] [("syscall@GOTPCREL", 2)] with
    roRegions := [2] }

/-- The state at the closure's return with a waiting caller: the word is `5`. -/
def sWake : SState := ((withSaves sWake0).withKnownBytes 2 0 8 (.var 6)).withKnownBytes 1 0 4 (.lit 5)

/-- The environment after the wake, in its memory `m4`: the frame. -/
abbrev envT [Kraken.Labels] (m m4 : MachineData) : Env :=
  Env.ofMachine m4 [(rspOf m - 112#64, 120)] (savedVars m) 0

/-- The state after the wake, before what the frame holds. -/
def sTail0 : SState := init [120] [(.rsp, .ptr 0 8)]

/-- The state after the wake (directive 87). -/
def sTail : SState := withSaves sTail0

end

set_option Elab.async false

sym_walk e0W := run OnceCall.code OnceCall.jumpTargets [] 0 (sEntry 0)
sym_walk e3W := run OnceCall.code OnceCall.jumpTargets [] 0 (sEntry 3)
sym_walk backW := run OnceCall.code OnceCall.jumpTargets [] 77 sBack
sym_walk wakeW := run OnceCall.code OnceCall.jumpTargets [] 77 sWake
sym_walk tailW := run OnceCall.code OnceCall.jumpTargets [] 87 sTail

public section

/-- **From the word `0`**: the one exit is the return. -/
theorem entry0_eq : run OnceCall.code OnceCall.jumpTargets [] 0 (sEntry 0) =
    some [⟨[], e0W.S0, .ret (.load 0 112 8)⟩] := e0W

/-- **From the word `3`**: the one exit is the call of the closure, returning to directive 77. -/
theorem entry3_eq : run OnceCall.code OnceCall.jumpTargets [] 0 (sEntry 3) =
    some [⟨[], e3W.S0, .callAt (.var 0) 77⟩] := e3W

/-- **From the closure's return, the word `1`**: the one exit is the return. -/
theorem back_eq : run OnceCall.code OnceCall.jumpTargets [] 77 sBack =
    some [⟨[], backW.S0, .ret (.load 0 112 8)⟩] := backW

/-- **From the closure's return, the word `5`** (a caller waits): the one exit is the futex wake, returning to
directive 87. -/
theorem wake_eq : run OnceCall.code OnceCall.jumpTargets [] 77 sWake =
    some [⟨[], wakeW.S0, .callAt (.var 6) 87⟩] := wakeW

/-- **From the wake's return**: the one exit is the return. -/
theorem tail_eq : run OnceCall.code OnceCall.jumpTargets [] 87 sTail =
    some [⟨[], tailW.S0, .ret (.load 0 112 8)⟩] := tailW

/-- Every write is in the 112 bytes of the frame or in the word. -/
@[expose] def inFrame (S : SState) : Bool :=
  S.mem.all fun w ↦ (w.r == 0 && decide (w.off + w.n ≤ 112)) || (w.r == 1 && decide (w.off + w.n ≤ 4))

theorem e0_facts : e0W.S0.reg .rsp = some (.ptr 0 120) ∧ keeps (sEntry 0) e0W.S0 = true ∧
    (e0W.S0.mem.all fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 112)) = true := by decide +kernel

/-- The state at the closure's call: RSP the return address's slot, RBP at 104, RBX the word, RDI the closure's
data, RSI the state. -/
theorem e3_regs : e3W.S0.reg .rsp = some (.ptr 0 0) ∧ e3W.S0.reg .rbp = some (.ptr 0 104) ∧
    e3W.S0.reg .rbx = some (.ptr 1 0) ∧ e3W.S0.reg .rdi = some (.reg .rsi) ∧
    e3W.S0.reg .rsi = some (.ptr 0 40) ∧ inFrame e3W.S0 = true := by decide +kernel

/-- The word holds `1`. -/
theorem e3_word : ∀ i < 4, findWrite 1 (0 + i) e3W.S0.mem = some (.lit 1, i) := by decide +kernel

/-- The state holds `0`. -/
theorem e3_state : ∀ i < 4, findWrite 0 (40 + i) e3W.S0.mem = some (.lit 0, i) := by decide +kernel

/-- The frame holds the callee-saved registers. -/
theorem e3_saved : ∀ i < 8, findWrite 0 (64 + i) e3W.S0.mem = some (.reg .rbx, i) ∧
    findWrite 0 (72 + i) e3W.S0.mem = some (.reg .r12, i) ∧
    findWrite 0 (80 + i) e3W.S0.mem = some (.reg .r13, i) ∧
    findWrite 0 (88 + i) e3W.S0.mem = some (.reg .r14, i) ∧
    findWrite 0 (96 + i) e3W.S0.mem = some (.reg .r15, i) ∧
    findWrite 0 (104 + i) e3W.S0.mem = some (.reg .rbp, i) := by decide +kernel

/-- The registers at the return are the entry's. -/
theorem back_regs : backW.S0.reg .rsp = some (.ptr 0 120) ∧ backW.S0.reg .rbx = some (.var 0) ∧
    backW.S0.reg .r12 = some (.var 1) ∧ backW.S0.reg .r13 = some (.var 2) ∧ backW.S0.reg .r14 = some (.var 3) ∧
    backW.S0.reg .r15 = some (.var 4) ∧ backW.S0.reg .rbp = some (.var 5) ∧ inFrame backW.S0 = true := by
  decide +kernel

/-- The word at the return is the state's. -/
theorem back_word : ∀ i < 4, findWrite 1 (0 + i) backW.S0.mem = some (.load 0 40 4, i) := by decide +kernel

/-- The word at the wake is the state's. -/
theorem wake_word : ∀ i < 4, findWrite 1 (0 + i) wakeW.S0.mem = some (.load 0 40 4, i) := by decide +kernel

/-- The wake's arguments, RSP at the return address's slot, and the writes: that slot, or the word. -/
theorem wake_regs : wakeW.S0.reg .rsp = some (.ptr 0 0) ∧ wakeW.S0.reg .rdi = some (.lit 202) ∧
    wakeW.S0.reg .rdx = some (.lit 129) ∧
    (wakeW.S0.mem.all fun w ↦ (w.r == 0 && decide (w.off + w.n ≤ 8)) || (w.r == 1 && decide (w.off + w.n ≤ 4))) =
      true := by decide +kernel

/-- The registers at the return after the wake are the entry's, and the code after the wake writes nothing. -/
theorem tail_regs : tailW.S0.reg .rsp = some (.ptr 0 120) ∧ tailW.S0.reg .rbx = some (.var 0) ∧
    tailW.S0.reg .r12 = some (.var 1) ∧ tailW.S0.reg .r13 = some (.var 2) ∧ tailW.S0.reg .r14 = some (.var 3) ∧
    tailW.S0.reg .r15 = some (.var 4) ∧ tailW.S0.reg .rbp = some (.var 5) ∧ tailW.S0.mem = [] := by
  decide +kernel

theorem entry_zero : OnceCall.entryOffset = 0 := by decide +kernel

/-! ## The entry -/

/-- Two ranges are apart when no byte of the second is in the first. -/
theorem apart_of_no_byte {b g : BitVec 64} {n l : Nat} (hn : 0 < n) (hl : 0 < l) (hb : b.toNat + n ≤ 2 ^ 64)
    (h : ∀ i < l, ¬ InRange b n (g + BitVec.ofNat 64 i)) : Apart b n g l := by
  unfold Apart
  refine Classical.byContradiction fun hc ↦ ?_
  by_cases hle : b.toNat ≤ g.toNat
  · refine h 0 hl ?_
    rw [inRange_iff hb, BitVec.add_zero]
    omega
  · have := b.isLt
    refine h (b.toNat - g.toNat) (by omega) ?_
    rw [inRange_iff hb, toNat_add_of_lt (by omega)]
    omega

section Entry

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {f : Int64} {m : MachineData}

theorem frame_toNat (hrt : RtPre rt (S + onceFrame) σ m) :
    (rspOf m - 112#64).toNat = (rspOf m).toNat - 112 ∧ 112 ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have hR := hrt.1.1
  have hof : S + onceFrame = S + 112 := rfl
  exact ⟨toNat_sub_of_le (by omega), by omega, hrt.1.2.1⟩

/-- The 120 bytes from `rsp − 112` are on the stack `OncePre` gives. -/
theorem stack_in (hrt : RtPre rt (S + onceFrame) σ m) {q : BitVec 64}
    (hq : InRange (rspOf m - 112#64) 120 q) : scratchRet m (S + onceFrame) q := by
  obtain ⟨h112, hR, htop⟩ := frame_toNat hrt
  have hof : S + onceFrame = S + 112 := rfl
  rw [inRange_iff (by omega), h112] at hq
  rw [scratchRet_iff hrt.1.1 htop]
  omega

/-- The stack region: data memory, not wrapping around. -/
theorem stack_region (hrt : RtPre rt (S + onceFrame) σ m) :
    Mapped m.dmem (rspOf m - 112#64) 120 ∧ NoWrap (rspOf m - 112#64) 120 := by
  obtain ⟨h112, hR, htop⟩ := frame_toNat hrt
  refine ⟨fun i hi ↦ stackOk_mapped hrt.1 (stack_in hrt ?_), by unfold NoWrap; omega⟩
  rw [inRange_iff (by omega), toNat_add_of_lt (by omega)]
  omega

/-- **`Once::call`'s entry, whatever its word holds**: `OncePre` without the clause that the word is `3` or `0`. -/
@[expose] def EntryOk (rt : Runtime) (S : Nat) (σ : RtState) (f : Int64) (m : MachineData) : Prop :=
  RtPre rt (S + onceFrame) σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ NoWrap (reg m .rdi) 4 ∧
    (∀ p, InRange (reg m .rdi) 4 p → ¬ σ.own p ∧ ¬ scratchRet m (S + onceFrame) p) ∧
    GotApart (reg m .rdi) 4 ∧ WordAt m.dmem (reg m .rdx + 32#64) 8 f.toBitVec.toNat ∧
    NoWrap (reg m .rdx + 32#64) 8 ∧
    (∀ p, InRange (reg m .rdx + 32#64) 8 p → ¬ scratchRet m (S + onceFrame) p ∧ ¬ InRange (reg m .rdi) 4 p) ∧
    OnceErrnoSlot (S + onceFrame) m ∧ Apart (reg m .rdi) 4 (gotAddr "__errno_location") 8

theorem OncePre.entryOk (h : OncePre rt S σ f m) : EntryOk rt S σ f m := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- The frame is apart from the word. -/
theorem EntryOk.frame_word (hpre : EntryOk rt S σ f m) : Apart (rspOf m - 112#64) 120 (reg m .rdi) 4 :=
  apart_of_no_byte (by decide) (by decide) (stack_region hpre.1).2 fun _ hi hin ↦
    (hpre.2.2.2.2.1 _ (inRange_add hi)).2 (stack_in hpre.1 hin)

theorem frame_word (hpre : OncePre rt S σ f m) : Apart (rspOf m - 112#64) 120 (reg m .rdi) 4 :=
  (OncePre.entryOk hpre).frame_word

/-- **The entry walks' environment is well formed and matches** every entry state with the word `w`: the writable
frame and word apart from each other and from the read-only GOT slots and `call_mut` word. -/
theorem EntryOk.entry_match (hpre : EntryOk rt S σ f m) {w : Nat} (hw : WordAt m.dmem (reg m .rdi) 4 w)
    (hwv : (BitVec.ofNat 64 w).toNat = w) (ret : BitVec 64) :
    (envE m f.toBitVec ret).WFRo ∧ Match (envE m f.toBitVec ret) (sEntry w) m := by
  have a01 := hpre.frame_word
  obtain ⟨hrt, -, -, hnwW, -, hgotW, hf, hnwf, hsa, hE, hEa⟩ := hpre
  obtain ⟨hsm, hsn⟩ := stack_region hrt
  have hsys : "syscall" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgs := hrt.2.2.2.2.1.1 "syscall" hsys
  have a02 : Apart (rspOf m - 112#64) 120 (gotAddr "syscall") 8 :=
    apart_of_no_byte (by decide) (by decide) hsn fun i hi hin ↦ hrt.2.2.2.2.2 _ hsys i hi (stack_in hrt hin)
  have a03 : Apart (rspOf m - 112#64) 120 (gotAddr "__errno_location") 8 :=
    apart_of_no_byte (by decide) (by decide) hsn fun i hi hin ↦ hE.2.2 i hi (stack_in hrt hin)
  have a04 : Apart (rspOf m - 112#64) 120 (reg m .rdx + 32#64) 8 :=
    apart_of_no_byte (by decide) (by decide) hsn fun _ hi hin ↦
      (hsa _ (inRange_add hi)).1 (stack_in hrt hin)
  have a12 : Apart (reg m .rdi) 4 (gotAddr "syscall") 8 :=
    apart_of_no_byte (by decide) (by decide) hnwW fun i hi hin ↦ hgotW _ hsys i hi hin
  have a14 : Apart (reg m .rdi) 4 (reg m .rdx + 32#64) 8 :=
    apart_of_no_byte (by decide) (by decide) hnwW fun _ hi hin ↦ (hsa _ (inRange_add hi)).2 hin
  have hwf : (envE m f.toBitVec ret).WFRo := by
    refine Env.wf_of_ro ⟨⟨hsm, hsn⟩, ⟨hw.1, hnwW⟩, ⟨hgs.1.1, hgs.2.1⟩, ⟨hE.1, hE.2.1⟩, ⟨hf.1, hnwf⟩,
      trivial⟩ ?_
    intro r r' b b' n n' hro hne hb hb'
    match r, r', hb, hb' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, hb, hb' => cases hb; cases hb'; exact a01
    | 0, 2, hb, hb' => cases hb; cases hb'; exact a02
    | 0, 3, hb, hb' => cases hb; cases hb'; exact a03
    | 0, 4, hb, hb' => cases hb; cases hb'; exact a04
    | 1, 0, hb, hb' => cases hb; cases hb'; exact Or.symm a01
    | 1, 1, _, _ => exact absurd rfl hne
    | 1, 2, hb, hb' => cases hb; cases hb'; exact a12
    | 1, 3, hb, hb' => cases hb; cases hb'; exact hEa
    | 1, 4, hb, hb' => cases hb; cases hb'; exact a14
    | 0, _ + 5, _, hb' => nomatch hb'
    | 1, _ + 5, _, hb' => nomatch hb'
    | 2, _, _, _ => exact (hro (show 2 ∈ [2, 3, 4] by decide)).elim
    | 3, _, _, _ => exact (hro (show 3 ∈ [2, 3, 4] by decide)).elim
    | 4, _, _, _ => exact (hro (show 4 ∈ [2, 3, 4] by decide)).elim
    | _ + 5, _, hb, _ => nomatch hb
  have hm0 : Match (envE m f.toBitVec ret) sEntry0 m := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ ⟨?_, ?_, trivial⟩
      trivial trivial
    · show rspOf m = (rspOf m - 112#64) + BitVec.ofInt 64 112
      rw [show BitVec.ofInt 64 112 = 112#64 by decide, BitVec.sub_add_cancel]
    · show reg m .rdi = reg m .rdi + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    · show reg m .rdx = (reg m .rdx + 32#64) + BitVec.ofInt 64 (-32)
      rw [show BitVec.ofInt 64 (-32) = -BitVec.ofNat 64 32 by decide, ← BitVec.sub_eq_add_neg,
        BitVec.add_sub_cancel]
    · show gotAddr "syscall" = _
      rw [gotAddr, show gotLabel "syscall" = "syscall@GOTPCREL" by decide]
    · show gotAddr "__errno_location" = _
      rw [gotAddr, show gotLabel "__errno_location" = "__errno_location@GOTPCREL" by decide]
  refine ⟨hwf, (hm0.withKnownBytes fun i hi ↦ ?_).withKnownBytes fun i hi ↦ ?_⟩
  · show m.dmem.get? (reg m .rdx + 32#64 + BitVec.ofNat 64 (0 + i)) =
      some (UInt8.ofNat (f.toBitVec.toNat / 2 ^ (8 * i)))
    rw [Nat.zero_add, hf.byte hi, Nat.pow_mul]
  · show m.dmem.get? (reg m .rdi + BitVec.ofNat 64 (0 + i)) =
      some (UInt8.ofNat ((BitVec.ofNat 64 w).toNat / 2 ^ (8 * i)))
    rw [Nat.zero_add, hw.byte hi, hwv, Nat.pow_mul]

theorem entry_match (hpre : OncePre rt S σ f m) {w : Nat} (hw : WordAt m.dmem (reg m .rdi) 4 w)
    (hwv : (BitVec.ofNat 64 w).toNat = w) (ret : BitVec 64) :
    (envE m f.toBitVec ret).WFRo ∧ Match (envE m f.toBitVec ret) (sEntry w) m :=
  (OncePre.entryOk hpre).entry_match hw hwv ret

/-- What a walk writes, in the frame or the word. -/
theorem written_in {env : Env} {S₁ : SState} (h0 : env.regions[0]? = some (rspOf m - 112#64, 120))
    (h1 : env.regions[1]? = some (reg m .rdi, 4)) (hS : inFrame S₁ = true)
    (hrt : RtPre rt (S + onceFrame) σ m) (hnw : NoWrap (reg m .rdi) 4) {p : BitVec 64}
    (hp : Written env S₁ p) : onceFrameAt m p ∨ InRange (reg m .rdi) 4 p := by
  obtain ⟨w, hw, b, sz, hb, hlo, hhi⟩ := hp
  have hw' := List.all_eq_true.mp hS w hw
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
  obtain ⟨h112, hR, htop⟩ := frame_toNat hrt
  rcases hw' with ⟨hr, hle⟩ | ⟨hr, hle⟩
  · rw [hr, h0] at hb
    cases hb
    left
    show InRange (rspOf m - 112#64) 112 p
    rw [inRange_iff (by omega)]
    omega
  · rw [hr, h1] at hb
    cases hb
    right
    rw [inRange_iff hnw]
    omega

/-- The frame's 112 bytes are on the call's stack, below the entry's RSP. -/
theorem frame_scratch (hrt : RtPre rt (S + onceFrame) σ m) {p : BitVec 64} (hp : onceFrameAt m p) :
    scratch m (S + onceFrame) p ∧ scratchRet m (S + onceFrame) p := by
  obtain ⟨h112, hR, htop⟩ := frame_toNat hrt
  have hof : S + onceFrame = S + 112 := rfl
  have hR' := hrt.1.1
  have hp' : InRange (rspOf m - 112#64) 112 p := hp
  rw [inRange_iff (by omega), h112] at hp'
  refine ⟨(ProverX64V3Clmul.KeccakGkr.scratch_iff hR').mpr (by omega), (scratchRet_iff hR' htop).mpr (by omega)⟩

end Entry

section Reach

variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {f : Int64} {m : MachineData} {k : Nat}

theorem entry_pc (hp : NativeRustcX64.Placed OnceCall.code k) : Kraken.label! onceCallLabel = Host.addrOf (k + 0) := by
  rw [show onceCallLabel = OnceCall.entryLabel from rfl, hp.label OnceCall.entry_at, entry_zero]

/-- **From an entry with the word `0` the run reaches the return**, and nothing else. -/
theorem entry0_reaches (hp : NativeRustcX64.Placed OnceCall.code k) (hpre : OncePre rt S σ f m)
    (h0 : WordAt m.dmem (reg m .rdi) 4 0) :
    Eventually (step1 Host.exe)
      (fun t ↦ Leaf.Holds (envE m f.toBitVec 0) k ⟨[], e0W.S0, .ret (.load 0 112 8)⟩ t)
      ⟨m, Kraken.label! onceCallLabel⟩ := by
  obtain ⟨hwf, hm⟩ := entry_match hpre h0 rfl 0
  rw [entry_pc hp]
  exact walk_then (st := ⟨m, Host.addrOf (k + 0)⟩) hp entry0_eq hwf ⟨trivial, trivial⟩ rfl hm
    ⟨fun st h ↦ .done _ h, trivial⟩

/-- **From an entry with the word `3` the run reaches the call of the closure**, and nothing else. -/
theorem entry3_reaches (hp : NativeRustcX64.Placed OnceCall.code k) (hpre : OncePre rt S σ f m)
    (h3 : WordAt m.dmem (reg m .rdi) 4 3) :
    Eventually (step1 Host.exe)
      (fun t ↦ Leaf.Holds (envE m f.toBitVec (Host.addrOf (k + 77)).toBitVec) k
        ⟨[], e3W.S0, .callAt (.var 0) 77⟩ t)
      ⟨m, Kraken.label! onceCallLabel⟩ := by
  obtain ⟨hwf, hm⟩ := entry_match hpre h3 rfl (Host.addrOf (k + 77)).toBitVec
  rw [entry_pc hp]
  exact walk_then (st := ⟨m, Host.addrOf (k + 0)⟩) hp entry3_eq hwf ⟨rfl, trivial⟩ rfl hm
    ⟨fun st h ↦ .done _ h, trivial⟩

end Reach

end

end ProverAsm.Runtime.OnceWalk
