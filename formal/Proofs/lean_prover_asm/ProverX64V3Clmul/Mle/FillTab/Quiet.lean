module

public import ProverAsm.Runtime.QuietKit
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqTable

/-!
# `fill_eq_table`'s dispatch leaves the workers' memory alone while it waits (`QuietWait`, x86-64)

The wait is directives 202 to 220: `drain`'s return, the loop that closes `Pool::entry`, the spin on `Pool::exited`, and the locks' release,
its `out`. It holds the pool in R14 and the closing bit in R12, and reads no slot of its frame.
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Quiet
open ProverX64V3Clmul.Field.MultilinearFillEqTable (code)

@[expose] public section

/-- The wait's directives. -/
def waitCode : List Directive := (code.drop 202).take 19

/-- The registers of known value: R12, the closing bit. -/
def waitKn : List (Reg64 × Nat) := [(.r12, 2 ^ 63)]

/-- The checker's states of the wait. -/
def waitTable : List (Nat × AS) := table .r14 [] waitCode 18 (start waitKn)

/-- What the code after the wait uses, as at the call. -/
def waitRegs : List (Reg64 × AV) := [(.rsp, .ini .rsp 0), (.r14, .ini .r14 0)]

/-- The site: its call entered at `m`, for the pool at `p`. -/
abbrev waitCtx (p : BitVec 64) (m : MachineData) : Ctx := ⟨p, m, .r14, []⟩

end

public section

theorem wait_check : check .r14 [] waitCode 18 (start waitKn) = true := by decide +kernel

/-- At `out` the wait is over, and those registers are as at the call. -/
theorem wait_regs : waitTable.all (fun x ↦ decide (x.1 ≤ 18) && (decide (x.1 ≠ 18) || (decide (x.2.ph = .waited) &&
    waitRegs.all fun y ↦ decide (getR x.2.regs y.1 = some y.2)))) = true := by decide +kernel

theorem wait_last : isInstr waitCode[18 - 1]? = true := by decide +kernel

section
variable [Host] {k : Nat} {p : BitVec 64} {m : MachineData}

/-- **The site meets `QuietWait`**: its call entered at `m` with the pool in R14 and the closing bit in R12; `J` its states before the call. -/
theorem fill_quiet (hp : Placed code k) {J : MachineState → Prop}
    (hJ : ∀ st₀, J st₀ → st₀.pc = Kraken.label! drainLabel → rspOf st₀.data = rspOf m → reg st₀.data .rdi = p →
      ∀ g, calleeSaved g = true → st₀.data.regs.get64 g = m.regs.get64 g) (hK : (waitCtx p m).Ok) (h12 : m.regs.get64 .r12 = BitVec.ofNat 64 (2 ^ 63))
    (hret : retOf m = Host.addrOf (k + 202)) :
    QuietWait Host.exe p (waitCtx p m).Slot m J (Host.addrOf (k + 220)) (Quiet.Inv (waitCtx p m) (k + 202) waitTable) := by
  refine quietWait_of (K := waitCtx p m) (o := 18) (kn := waitKn) (Frag.of_placed hp 202 19) hK hJ (fun r n h ↦ ?_) hret wait_check
  have e : waitKn.lookup r = if r = .r12 then some (2 ^ 63) else none := by cases r <;> rfl
  rw [e] at h
  split at h
  · rename_i hr
    cases h
    rw [hr]
    exact h12
  · cases h

/-- **At `out`** the wait is over, and RSP and R14 are as the call left them. -/
theorem fill_out (hp : Placed code k) {st : MachineState} (h : Quiet.Inv (waitCtx p m) (k + 202) waitTable st)
    (hpc : st.pc = Host.addrOf (k + 220)) :
    rspOf st.data = rspOf m + 8#64 ∧ st.data.regs.get64 .r14 = m.regs.get64 .r14 ∧ st.data.df = false := by
  have hall := List.all_eq_true.mp wait_regs
  obtain ⟨x, hx, hxo, t, hs⟩ := Quiet.Inv.out (o := 18) (Frag.of_placed hp 202 19) h hpc
    (fun x hx ↦ of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1) wait_last
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall x hx)).2 with h | h
  · exact absurd hxo (of_decide_eq_true h)
  have hr : ∀ y ∈ waitRegs, y ∈ x.2.regs := fun y hy ↦
    getR_mem (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 y hy))
  have hreg := fun y hy ↦ hs.regs y (hr y hy)
  have hini : ∀ {r : Reg64}, r ≠ .rsp → (AV.ini r 0).Ok (waitCtx p m) t st.data.dmem (st.data.regs.get64 r) →
      st.data.regs.get64 r = m.regs.get64 r := by
    intro r hne h
    have h : st.data.regs.get64 r = Ctx.ini (waitCtx p m) r + BitVec.ofNat 64 0 := h
    rw [h, BitVec.add_zero, Ctx.ini, ite_eq_right hne]
  refine ⟨?_, hini nofun (hreg (.r14, .ini .r14 0) (by simp [waitRegs])), hs.df⟩
  · have h : st.data.regs.get64 .rsp = Ctx.ini (waitCtx p m) .rsp + BitVec.ofNat 64 0 := hreg (.rsp, .ini .rsp 0) (by simp [waitRegs])
    rw [BitVec.add_zero, Ctx.ini, ite_eq_left rfl] at h
    exact h

#guard_axioms fill_quiet
#guard_axioms fill_out

end

end

end ProverX64V3Clmul.Mle.FillTab
