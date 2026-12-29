module

public import ProverAsm.Inventory.Statement
public import Elf.X64.Sym.Cfg.Step1
import ProverAsm.Heavy

/-!
# The symbolic executor is sound at each directive of placed code

`usedFormSound`: `UsedFormSound` at each directive, from the soundness of the executor's one-instruction functions
(`stepD_okE` and the others) and of its division rules (`Elf.X64.Sym.Div`). It needs no check of the directive, because
`UsedFormSound` says nothing where no rule gives a result.
-/

namespace ProverAsm.Inventory

open NativeRustcX64 NativeRustcX64.Sym

public section

/-- A directive of placed code is an infix of the program. -/
theorem infix_at_index [Host] {code : Program} {k i : Nat} (hp : Placed code k) {d : Directive}
    (hd : code[i]? = some d) : [d].IsInfixAt Host.prog (k + i) :=
  List.isInfixAt_iff_getElem?.mpr fun j hj => by
    obtain rfl : j = 0 := by simpa using hj
    exact hp.1.getElem?_of hd rfl

/-- **The division rules at a placed directive**: by a byte register, by a word register, by an operand of 32 or 64
bits that the executor reads, and by a register of 32 or 64 bits, for any bounds on the accesses. The numeric
premises exclude the divide error. -/
theorem div_sound [Host] {code : Program} {i : Nat} {d : Directive} (hd : code[i]? = some d) {k : Nat}
    (hp : Placed code k) (S : SState) (env : Env) (m : MachineData) (hwf : env.WFRo) (hm : Match env S m) :
    (∀ r : Reg64, d = divbDir r → (m.regs.get (.low r .W8)).toNat ≠ 0 →
      (m.regs.get (.low .rax .W16)).toNat / (m.regs.get (.low r .W8)).toNat < 256 →
      Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + i + 1) ∧
        Match env ((S.setReg .rax none).setFlags unknownFlags) st.data ∧
        (st.data.regs.get64 .rax).setWidth 8 =
          BitVec.ofNat 8 ((m.regs.get (.low .rax .W16)).toNat / (m.regs.get (.low r .W8)).toNat) ∧
        ((st.data.regs.get64 .rax) >>> 8).setWidth 8 =
          BitVec.ofNat 8 ((m.regs.get (.low .rax .W16)).toNat % (m.regs.get (.low r .W8)).toNat) ∧
        (st.data.regs.get64 .rax) >>> 16 = (m.regs.get64 .rax) >>> 16 ∧ st.data.dmem = m.dmem)
        ⟨m, Host.addrOf (k + i)⟩) ∧
    (∀ (r : Reg64) (q s : Nat), d = divwDir r → (low .W16 (m.regs.get64 r)).toNat ≠ 0 →
      divwN (m.regs.get64 .rax) (m.regs.get64 .rdx) / (low .W16 (m.regs.get64 r)).toNat < 2 ^ 16 →
      env.vars q = (m.regs.get64 .rax).replaceLow (BitVec.ofNat 16
        (divwN (m.regs.get64 .rax) (m.regs.get64 .rdx) / (low .W16 (m.regs.get64 r)).toNat)) →
      env.vars s = (m.regs.get64 .rdx).replaceLow (BitVec.ofNat 16
        (divwN (m.regs.get64 .rax) (m.regs.get64 .rdx) % (low .W16 (m.regs.get64 r)).toNat)) →
      Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + i + 1) ∧ Match env (afterDiv q s S) st.data)
        ⟨m, Host.addrOf (k + i)⟩) ∧
    (∀ (w : Width) (o : RegOrMem w) (v : Sym) (q s : Nat), (w = .W32 ∨ w = .W64) →
      d = .instr (.regular .W64 w (.div o)) → S.readRM o = some v →
      low w (m.regs.get64 .rdx) = 0 → low w (v.eval env) ≠ 0 →
      env.vars q = udivW w (m.regs.get64 .rax) (v.eval env) →
      env.vars s = umodW w (m.regs.get64 .rax) (v.eval env) →
      Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + i + 1) ∧ Match env (afterDiv q s S) st.data)
        ⟨m, Host.addrOf (k + i)⟩) ∧
    (∀ (w : Width) (r : Reg64) (q s : Nat), (w = .W32 ∨ w = .W64) → d = divDir w r →
      low w (m.regs.get64 .rdx) = 0 → low w (m.regs.get64 r) ≠ 0 →
      env.vars q = udivW w (m.regs.get64 .rax) (m.regs.get64 r) →
      env.vars s = umodW w (m.regs.get64 .rax) (m.regs.get64 r) →
      ∀ rd wr : BitVec 64 → Prop, Eventually (step1Acc rd wr Host.exe)
        (fun st => st.pc = Host.addrOf (k + i + 1) ∧ Match env (afterDiv q s S) st.data)
        ⟨m, Host.addrOf (k + i)⟩) := by
  have hdp := infix_at_index hp hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro r rfl hb hq
    exact step_divb hdp hm (fun h => hb (by rw [h]; rfl)) hq
  · rintro r q s rfl hb hn hq hs
    exact step_divw hdp hm (fun h => hb (by rw [h]; rfl)) hn hq hs
  · rintro w o v q s hw rfl hv hrdx hb hq hs
    exact step_divRM hw hdp hm hwf hv hrdx hb hq hs
  · rintro w r q s hw rfl hrdx hb hq hs rd wr
    exact step_divAcc hw hdp hm hrdx hb hq hs

/-- **The four one-instruction functions at a placed directive**: each that succeeds describes the machine's
execution of the directive, for every matching state. A call needs the environment's return address to be the address
after it. -/
theorem step_sound [Host] {code : Program} {i : Nat} {d : Directive} (hd : code[i]? = some d) {k : Nat}
    (hp : Placed code k) (S : SState) (env : Env) (m : MachineData) (hwf : env.WFRo) (hm : Match env S m) :
    (∀ s x, stepD d S = some (s, x) → (∀ l, x = .call l → env.ret = (Host.addrOf (k + i + 1)).toBitVec) →
      Eventually (step1Env env Host.exe)
        (fun st => Match env s st.data ∧ PcOk env x (Host.addrOf (k + i + 1)) st) ⟨m, Host.addrOf (k + i)⟩) ∧
    (∀ s v, stepCallVal d S = some (s, v) → env.ret = (Host.addrOf (k + i + 1)).toBitVec →
      Eventually (step1Env env Host.exe)
        (fun st => Match env s st.data ∧ st.pc = Int64.ofBitVec (v.eval env) ∧
          retOf st.data = Host.addrOf (k + i + 1)) ⟨m, Host.addrOf (k + i)⟩) ∧
    (∀ v, stepJmpVal d S = some v →
      Eventually (step1Env env Host.exe)
        (fun st => Match env S st.data ∧ st.pc = Int64.ofBitVec (v.eval env)) ⟨m, Host.addrOf (k + i)⟩) ∧
    (∀ st sf c, stepCmpxchg d S = some (st, sf, c) →
      Eventually (step1Env env Host.exe)
        (fun m' => ((Match env st m'.data ∧ c.eval env = true) ∨ (Match env sf m'.data ∧ c.eval env = false)) ∧
          m'.pc = Host.addrOf (k + i + 1)) ⟨m, Host.addrOf (k + i)⟩) :=
  have hdp := infix_at_index hp hd
  ⟨fun _ _ hs hret => stepD_okE hdp hwf hm hs hret, fun _ _ hs hret => stepCallVal_okE hdp hwf hm hs hret,
    fun _ hs => stepJmpVal_okE hdp hwf hm hs, fun _ _ _ hs => stepCmpxchg_okE hdp hwf hm hs⟩

/-- **Every directive of placed code is sound where the symbolic executor runs it.** -/
theorem usedFormSound {code : Program} {j : Nat} {d : Directive} (hd : code[j]? = some d) : UsedFormSound code j d :=
  fun _ hp S env m hwf hm ↦
    have h := step_sound hd hp S env m hwf hm
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, div_sound hd hp S env m hwf hm⟩

end

#guard_axioms usedFormSound

end ProverAsm.Inventory
