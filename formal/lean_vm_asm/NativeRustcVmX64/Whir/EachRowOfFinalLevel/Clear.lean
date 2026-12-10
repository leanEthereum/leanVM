module

public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Mid
public import NativeRustcVmX64.Code.Vm.EachRowOfFinalLevel.Names

/-!
# `each_row` with `final_level`'s closure: clearing the lanes (x86-64)

`b9` stores eight zero words at `RSP + RAX + 8` for RAX from 56 in steps of 64 below 1080: the
lanes `[72, 1096)` of the frame. An iteration (`clear_step`) runs `b9` in a region of its own (the
72 bytes from `RSP + RAX`), keeps the frame, the registers of `keepL` and memory outside the
lanes; sixteen of them (`clear_loop`) reach `b10`.
-/

namespace NativeRustcVmX64.Whir.EachRowOfFinalLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVmX64.Vm.EachRowOfFinalLevel
open NativeRustcVm (Region)

@[expose] public section

/-- The registers the lanes' clearing keeps. -/
def keepL : List Reg64 := [.rbx, .r12, .r13, .r14, .r15, .rdx, .rsp]

end

public section

variable {a : Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData}

abbrev HitL (m0 : MachineData) : BitVec 64 → Prop := EachRow.Hit m0 2416 eachRowFinalStack 72 1096

theorem clear_writes : ∀ w ∈ (after b9 zS).mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 72 := by
  rw [after_eq run_b9]; decide

theorem clear_keeps : ∀ r ∈ keepL, (after b9 zS).reg r = some (.reg r) := by
  rw [after_eq run_b9]; decide

variable [Host] {k : Nat}

/-- **An iteration of the lanes' clearing.** -/
theorem clear_step (hp : Placed code k) (hpre : EachRowFinalPre a q rows m0) {ms m : MachineData}
    {i : Nat} (hi : i ≤ 15) (hfr : FR m0 8 m) (hrax : reg m .rax = BitVec.ofNat 64 (56 + 64 * i))
    (hs : SameOutside ms.dmem m.dmem (HitL m0)) (hk : ∀ r ∈ keepL, reg m r = reg ms r)
    {R : MachineState → Prop}
    (next : ∀ m', i < 15 → FR m0 8 m' → reg m' .rax = BitVec.ofNat 64 (56 + 64 * (i + 1)) →
      SameOutside ms.dmem m'.dmem (HitL m0) → (∀ r ∈ keepL, reg m' r = reg ms r) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b9Offset)⟩)
    (done : ∀ m', FR m0 8 m' → SameOutside ms.dmem m'.dmem (HitL m0) →
      (∀ r ∈ keepL, reg m' r = reg ms r) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b10Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b9Offset)⟩ := by
  have hl := lay hpre
  have hsp := hl.sp
  have htop := hl.ok.2.1
  have hb : (fb m0 + BitVec.ofNat 64 (64 + 64 * i)).toNat =
      (rspOf m0).toNat - 2416 + (64 + 64 * i) := hl.addr (by omega)
  let env := Env.ofMachine m [(fb m0 + BitVec.ofNat 64 (64 + 64 * i), 72)]
  have hwf : env.WF :=
    Env.wf_of ⟨⟨fun j hj ↦ by
        rw [addr_add]
        exact hfr.kept _ (hl.mapped0 _ (by omega)), by
        show _ + 72 ≤ _
        rw [hb]
        have : eachRowFinalStack = 3568 := rfl
        omega⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hm : Match env zS m :=
    match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨by
      show (Sym.bin .add .W64 (.reg .rsp) (.reg .rax)).eval env =
        fb m0 + BitVec.ofNat 64 (64 + 64 * i) + BitVec.ofInt 64 0
      rw [NativeRustcVmX64.Arrays.eval_add]
      show m.regs.get64 .rsp + m.regs.get64 .rax = _
      rw [show m.regs.get64 .rsp = _ from hfr.rsp, show m.regs.get64 .rax = _ from hrax, addr_add,
        show 8 + (56 + 64 * i) = 64 + 64 * i by omega]
      exact (BitVec.add_zero _).symm, trivial⟩
  have hk9 : b9.IsInfixAt Host.prog (k + b9Offset) := b9_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk9 run_b9 hwf (fun _ h ↦ by cases h) hm fun st hm' hpc ↦ ?_
  rw [← after_eq run_b9] at hm'
  have hs' : SameOutside m.dmem st.data.dmem (HitL m0) := by
    intro q hq
    refine hm'.get?_mem0 hwf fun ⟨w, hw, b', sz, hb', h1, h2⟩ ↦ hq ?_
    obtain ⟨hr, ho1, ho2⟩ := clear_writes w hw
    rw [hr] at hb'
    have hb'' : ([(fb m0 + BitVec.ofNat 64 (64 + 64 * i), 72)] : List (BitVec 64 × Nat))[0]? =
      some (b', sz) := hb'
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb''
    obtain ⟨rfl, rfl⟩ := hb''
    rw [hb] at h1 h2
    show EachRow.Hit m0 2416 eachRowFinalStack 72 1096 q
    rw [hl.hit_iff (by decide) (by decide)]
    left
    omega
  have hfr' : FR m0 8 st.data :=
    hfr.step hl (by decide) (by decide) ((rv hm' (v := .reg .rsp) (clear_keeps _ (by simp [keepL]))).trans
      hfr.rsp) (hm'.kept hwf) hs' (by decide)
  have hso : SameOutside ms.dmem st.data.dmem (HitL m0) := fun q hq ↦ (hs' q hq).trans (hs q hq)
  have hkeep : ∀ r ∈ keepL, reg st.data r = reg ms r := fun r hr ↦
    (rv hm' (clear_keeps r hr)).trans (hk r hr)
  have hra : env.regs .rax = BitVec.ofNat 64 (56 + 64 * i) := hrax
  simp only [PcOk] at hpc
  rw [after_eq run_b9] at hm'
  split at hpc
  · rename_i hc
    have hi15 : i < 15 := by
      rcases Nat.lt_or_ge i 15 with h | h
      · exact h
      · obtain rfl : i = 15 := by omega
        simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hra] at hc
        exact absurd hc (by decide)
    rw [show Labels.label label_5 = Host.addrOf (k + b9Offset) from hp.label label_5_at]
      at hpc
    obtain ⟨d, pc⟩ := st
    simp only at hpc hfr' hso hkeep hm'
    subst hpc
    refine next d hi15 hfr' ?_ hso hkeep
    rw [rv hm' (v := .bin .add .W64 (.lit 64) (.reg .rax)) rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hra]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show Width.W64.bits = 64 from rfl]
    omega
  · obtain ⟨d, pc⟩ := st
    simp only at hpc hfr' hso hkeep
    subst hpc
    exact done d hfr' hso hkeep

/-- **The lanes' clearing**, from iteration `i`. -/
theorem clear_loop (hp : Placed code k) (hpre : EachRowFinalPre a q rows m0) {ms : MachineData}
    {R : MachineState → Prop}
    (done : ∀ m', FR m0 8 m' → SameOutside ms.dmem m'.dmem (HitL m0) →
      (∀ r ∈ keepL, reg m' r = reg ms r) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b10Offset)⟩) :
    ∀ n i m, 15 - i = n → i ≤ 15 → FR m0 8 m → reg m .rax = BitVec.ofNat 64 (56 + 64 * i) →
      SameOutside ms.dmem m.dmem (HitL m0) → (∀ r ∈ keepL, reg m r = reg ms r) →
      Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b9Offset)⟩ := by
  intro n
  induction n with
  | zero =>
    intro i m hn hi hfr hrax hs hk
    exact clear_step hp hpre hi hfr hrax hs hk (fun _ hlt ↦ absurd hlt (by omega)) done
  | succ n ih =>
    intro i m hn hi hfr hrax hs hk
    exact clear_step hp hpre hi hfr hrax hs hk
      (fun m' _ hfr' hrax' hs' hk' ↦ ih (i + 1) m' (by omega) (by omega) hfr' hrax' hs' hk') done

end

end NativeRustcVmX64.Whir.EachRowOfFinalLevel
