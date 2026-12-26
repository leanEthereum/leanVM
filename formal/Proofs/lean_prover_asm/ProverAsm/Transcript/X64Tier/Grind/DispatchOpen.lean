module

public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Runtime.QuietKit
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind

/-!
# `grind`'s window dispatch: from the opening to the end of the wait, the checks (x86-64)

Directives 182 to 194 with the wake loop (280 to 309) are the window from the store that opens the dispatch to `drain`'s call: the
certificate `openCert` (`open_check`). Directives 195 to 213 are the wait: `drain`'s return, the loop that closes `Pool::entry` and the
spin on `Pool::exited` (`wait_check`, `grind_quiet`, `grind_out`). The site holds the pool in R12 and the closing bit in RBP, and has no
slot of its own in either.
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Transcript.ProverStateGrind (code)

@[expose] public section

/-! ## The window -/

def openCert : Open.Cert := ⟨194, 291, [.r14], [], [], [(".LProverStateGrind_26", 280), (".LProverStateGrind_27", 290),
  (".LProverStateGrind_28", 286), (".LProverStateGrind_29", 191), (".LProverStateGrind_60", 465)]⟩

/-- At the read of worker `t + 1`'s flag. -/
def openHead : Open.St := Open.cutOf openCert code 60 182 (Open.openSt .r12 [] openCert)

/-- The callee-saved registers at `drain`'s call: R12 the pool, R15 and RBP as at the opening. -/
def openFin : Open.Vals := Open.finalsOf openCert code 60 [] openHead

/-! ## The wait -/

/-- The wait's directives. -/
def waitCode : List Directive := (code.drop 195).take 19

/-- The registers of known value: RBP, the closing bit. -/
def waitKn : List (Reg64 × Nat) := [(.rbp, 2 ^ 63)]

/-- The checker's states of the wait. -/
def waitTable : List (Nat × Quiet.AS) := Quiet.table .r12 [] waitCode 18 (Quiet.start waitKn)

/-- What the code after the wait uses, as at the call. -/
def waitRegs : List (Reg64 × Quiet.AV) := [(.rsp, .ini .rsp 0), (.r12, .ini .r12 0), (.r15, .ini .r15 0), (.rbp, .lit (2 ^ 63))]

/-- The site: its call entered at `m`, for the pool at `p`. -/
abbrev waitCtx (p : BitVec 64) (m : MachineData) : Quiet.Ctx := ⟨p, m, .r12, []⟩

end

public section

theorem open_check : Open.check openCert openFin code openHead 60 182 (Open.openSt .r12 [] openCert) = true := by decide +kernel

theorem open_fixed : openFin.fixed openCert = true := by decide +kernel

theorem open_regs : openFin.regs.lookup .r12 = some (.var 1) ∧ openFin.regs.lookup .rbp = some (.var 27) ∧
    openFin.regs.lookup .r15 = some (.var 35) := by decide +kernel

theorem wait_check : Quiet.check .r12 [] waitCode 18 (Quiet.start waitKn) = true := by decide +kernel

/-- At `out` the wait is over, and those registers are as at the call. -/
theorem wait_regs : waitTable.all (fun x ↦ decide (x.1 ≤ 18) && (decide (x.1 ≠ 18) || (decide (x.2.ph = .waited) &&
    waitRegs.all fun y ↦ decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true := by decide +kernel

theorem wait_last : Quiet.isInstr waitCode[18 - 1]? = true := by decide +kernel

section
variable [Host] {k : Nat} {p : BitVec 64} {m : MachineData}

/-- **The site meets `QuietWait`**: its call entered at `m` with the pool in R12 and the closing bit in RBP; `J` its states before the call. -/
theorem grind_quiet (hp : Placed code k) {J : MachineState → Prop}
    (hJ : ∀ st₀, J st₀ → st₀.pc = Kraken.label! drainLabel → rspOf st₀.data = rspOf m → reg st₀.data .rdi = p →
      ∀ g, calleeSaved g = true → st₀.data.regs.get64 g = m.regs.get64 g) (hK : (waitCtx p m).Ok) (hbp : m.regs.get64 .rbp = BitVec.ofNat 64 (2 ^ 63))
    (hret : retOf m = Host.addrOf (k + 195)) :
    QuietWait Host.exe p (waitCtx p m).Slot m J (Host.addrOf (k + 213)) (Quiet.Inv (waitCtx p m) (k + 195) waitTable) := by
  refine Quiet.quietWait_of (K := waitCtx p m) (o := 18) (kn := waitKn) (Quiet.Frag.of_placed hp 195 19) hK hJ (fun r n h ↦ ?_) hret wait_check
  have e : waitKn.lookup r = if r = .rbp then some (2 ^ 63) else none := by cases r <;> rfl
  rw [e] at h
  split at h
  · rename_i hr
    cases h
    rw [hr]
    exact hbp
  · cases h

/-- **At `out`** the wait is over, RSP, R12 and R15 are as the call left them, and RBP is the closing bit. -/
theorem grind_out (hp : Placed code k) {st : MachineState} (h : Quiet.Inv (waitCtx p m) (k + 195) waitTable st)
    (hpc : st.pc = Host.addrOf (k + 213)) :
    rspOf st.data = rspOf m + 8#64 ∧ st.data.regs.get64 .r12 = m.regs.get64 .r12 ∧ st.data.regs.get64 .r15 = m.regs.get64 .r15 ∧
      st.data.regs.get64 .rbp = BitVec.ofNat 64 (2 ^ 63) ∧ st.data.df = false := by
  have hall := List.all_eq_true.mp wait_regs
  obtain ⟨x, hx, hxo, t, hs⟩ := Quiet.Inv.out (o := 18) (Quiet.Frag.of_placed hp 195 19) h hpc
    (fun x hx ↦ of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1) wait_last
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall x hx)).2 with h | h
  · exact absurd hxo (of_decide_eq_true h)
  have hr : ∀ y ∈ waitRegs, y ∈ x.2.regs := fun y hy ↦
    Quiet.getR_mem (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 y hy))
  have hreg := fun y hy ↦ hs.regs y (hr y hy)
  have hini : ∀ {r : Reg64}, r ≠ .rsp → (Quiet.AV.ini r 0).Ok (waitCtx p m) t st.data.dmem (st.data.regs.get64 r) →
      st.data.regs.get64 r = m.regs.get64 r := by
    intro r hne h
    have h : st.data.regs.get64 r = Quiet.Ctx.ini (waitCtx p m) r + BitVec.ofNat 64 0 := h
    rw [h, BitVec.add_zero, Quiet.Ctx.ini, ite_eq_right hne]
  refine ⟨?_, hini nofun (hreg (.r12, .ini .r12 0) (by simp [waitRegs])), hini nofun (hreg (.r15, .ini .r15 0) (by simp [waitRegs])),
    hreg (.rbp, .lit (2 ^ 63)) (by simp [waitRegs]), hs.df⟩
  have h : st.data.regs.get64 .rsp = Quiet.Ctx.ini (waitCtx p m) .rsp + BitVec.ofNat 64 0 := hreg (.rsp, .ini .rsp 0) (by simp [waitRegs])
  rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_left rfl] at h
  exact h

end

end

end ProverAsm.Transcript.X64Tier.Grind
