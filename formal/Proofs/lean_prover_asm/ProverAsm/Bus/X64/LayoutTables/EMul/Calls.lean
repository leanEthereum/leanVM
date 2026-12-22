module

public import ProverAsm.Bus.X64.LayoutTables.EMul.Entry
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.LinSpec
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.EMul.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.MulMul

/-!
# `<E as Mul>::mul`: the products

From each cut `c1` to `c5`, the walk (`w1` to `w5`) spills the last product's words or keeps them in
callee-saved registers, forms the next operands and calls `clmul`; the edge's check (`c2_ok` to
`c6_ok`) and its writes on the frame (`c2_cov` to `c6_cov`). Each step adds the product to the
cut's facts (`prodOk_new`). The last call's return, `c6`, has `out` as a new region (`fresh_out`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.EMul

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverX64V3Clmul.Verifier.MulMul

set_option Elab.async false

@[expose] public section

sym_walk w1 := run code (jumpTable code) cuts c1.i c1.S

sym_walk w2 := run code (jumpTable code) cuts c2.i c2.S

sym_walk w3 := run code (jumpTable code) cuts c3.i c3.S

sym_walk w4 := run code (jumpTable code) cuts c4.i c4.S

sym_walk w5 := run code (jumpTable code) cuts c5.i c5.S

/-- The edge from `c1` to `c2`. -/
theorem c2_ok : callOk2 [] [(.rax, 26), (.rdx, 27)] [] c1 c2 1 w1.S0 [(0, 0, 128)] [] [] = true := by
  decide +kernel

/-- The leaf's writes are `c2`'s dirty ranges. -/
theorem c2_cov :
    ((c1.dirty ++ [(0, 0, 128)] ++ []).all (covered [] (exOf [(.rax, 26), (.rdx, 27)] []) c1 c2)) = true := by
  decide +kernel

/-- The edge from `c2` to `c3`. -/
theorem c3_ok : callOk2 [] [(.rax, 28), (.rdx, 29)] [] c2 c3 1 w2.S0 [(0, 0, 128)] [] [] = true := by
  decide +kernel

/-- The leaf's writes are `c3`'s dirty ranges. -/
theorem c3_cov :
    ((c2.dirty ++ [(0, 0, 128)] ++ []).all (covered [] (exOf [(.rax, 28), (.rdx, 29)] []) c2 c3)) = true := by
  decide +kernel

/-- The edge from `c3` to `c4`. -/
theorem c4_ok : callOk2 [] [(.rax, 30), (.rdx, 31)] [] c3 c4 1 w3.S0 [(0, 0, 128)] [] [] = true := by
  decide +kernel

/-- The leaf's writes are `c4`'s dirty ranges. -/
theorem c4_cov :
    ((c3.dirty ++ [(0, 0, 128)] ++ []).all (covered [] (exOf [(.rax, 30), (.rdx, 31)] []) c3 c4)) = true := by
  decide +kernel

/-- The edge from `c4` to `c5`. -/
theorem c5_ok : callOk2 [] [(.rax, 32), (.rdx, 33)] [] c4 c5 1 w4.S0 [(0, 0, 128)] [] [] = true := by
  decide +kernel

/-- The leaf's writes are `c5`'s dirty ranges. -/
theorem c5_cov :
    ((c4.dirty ++ [(0, 0, 128)] ++ []).all (covered [] (exOf [(.rax, 32), (.rdx, 33)] []) c4 c5)) = true := by
  decide +kernel

/-- The edge from `c5` to `c6`. -/
theorem c6_ok : callOk2 [] [(.rax, 34), (.rdx, 35)] [] c5 c6 1 w5.S0 [(0, 0, 128)] [] [] = true := by
  decide +kernel

/-- The leaf's writes are `c6`'s dirty ranges. -/
theorem c6_cov :
    ((c5.dirty ++ [(0, 0, 128)] ++ []).all (covered [] (exOf [(.rax, 34), (.rdx, 35)] []) c5 c6)) = true := by
  decide +kernel

section
variable [Host] {k S Sc : Nat} {m0 : MachineData} {x y : E}

/-- **`out`, new at `c6`**: data memory, apart from the frame, not outer memory. -/
theorem fresh_out (hpre : EMulPre S x y m0) (hS : 128 ≤ S) {g' : Nat → BitVec 64} {d : MachineData}
    (hk : Kept m0.dmem d.dmem) (h5 : g' 5 = reg m0 .rdi) (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 128) :
    Fresh2 m0 d (Out S m0) c6 g' 1 := by
  have hoO := hpre.2.2.2.2.2.2.1
  have hmO : Mapped m0.dmem (reg m0 .rdi) 24 := hpre.2.2.2.2.2.1
  intro r hr b n hb
  have hlt := regions_lt (B := c6.toCut) hb
  have hl : c6.rs.length = 2 := rfl
  obtain rfl : r = 1 := by omega
  rw [Cut.regions_get] at hb
  simp only [c6, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [h5]
  refine ⟨fun i hi => hk _ (hmO i hi), hoO.1, fun r2 b2 n2 hne hb2 _ => ?_, fun _ => (off_frame hpre hS hoO).2,
    fun h => by simp [c6] at h⟩
  have hlt2 := regions_lt (B := c6.toCut) hb2
  obtain rfl : r2 = 0 := by omega
  rw [Cut.regions_get] at hb2
  simp only [c6, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
  obtain ⟨rfl, rfl⟩ := hb2
  rw [h17]
  exact (off_frame hpre hS hoO).1

/-- **From `c1` to `c2`**: product 2. -/
theorem c1_step (hp : Placed code k) (hc : ClmulSpec Sc) (hpre : EMulPre S x y m0) (hS : Sc + 128 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 128 (Out S m0) NoH c1 (PAt S m0 x y 1) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 128 (Out S m0) NoH c2 (PAt S m0 x y 2) g st) st := by
  obtain ⟨⟨hdf, hsame⟩, hl, hpr⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w1 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine call_step hc hpre hS hA rfl (by decide) rfl hm hpc rfl rfl (σ := []) (res := [(.rax, 26), (.rdx, 27)])
    (p := 1) (lim := [(0, 0, 128)]) (by decide) c2_ok (fun d a h => covered_all (gC_gok _ _ _ _ _) c2_cov h)
    (fun _ _ => fresh2_none (by decide)) rfl rfl hdf hsame
    fun st2 hq hP0 => ⟨hP0, limbs_of (fun i _ _ => gC_old (by simp [exOf]; omega)) hl, fun j hj => ?_⟩
  rcases Nat.lt_or_ge j 1 with hj1 | hj1
  · exact prodOk_of (fun i _ _ => gC_old (by simp [exOf]; omega)) hj1 (hpr j hj1)
  · obtain rfl : j = 1 := by omega
    exact prodOk_new hq rfl rfl (hm.regs .rdi (.var 19) rfl) (hm.regs .rsi (.var 22) rfl)

/-- **From `c2` to `c3`**: product 3. -/
theorem c2_step (hp : Placed code k) (hc : ClmulSpec Sc) (hpre : EMulPre S x y m0) (hS : Sc + 128 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 128 (Out S m0) NoH c2 (PAt S m0 x y 2) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 128 (Out S m0) NoH c3 (PAt S m0 x y 3) g st) st := by
  obtain ⟨⟨hdf, hsame⟩, hl, hpr⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w2 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine call_step hc hpre hS hA rfl (by decide) rfl hm hpc rfl rfl (σ := []) (res := [(.rax, 28), (.rdx, 29)])
    (p := 1) (lim := [(0, 0, 128)]) (by decide) c3_ok (fun d a h => covered_all (gC_gok _ _ _ _ _) c3_cov h)
    (fun _ _ => fresh2_none (by decide)) rfl rfl hdf hsame
    fun st2 hq hP0 => ⟨hP0, limbs_of (fun i _ _ => gC_old (by simp [exOf]; omega)) hl, fun j hj => ?_⟩
  rcases Nat.lt_or_ge j 2 with hj1 | hj1
  · exact prodOk_of (fun i _ _ => gC_old (by simp [exOf]; omega)) hj1 (hpr j hj1)
  · obtain rfl : j = 2 := by omega
    exact prodOk_new hq rfl rfl (hm.regs .rdi (.var 20) rfl) (hm.regs .rsi (.var 23) rfl)

/-- **From `c3` to `c4`**: product 4. -/
theorem c3_step (hp : Placed code k) (hc : ClmulSpec Sc) (hpre : EMulPre S x y m0) (hS : Sc + 128 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 128 (Out S m0) NoH c3 (PAt S m0 x y 3) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 128 (Out S m0) NoH c4 (PAt S m0 x y 4) g st) st := by
  obtain ⟨⟨hdf, hsame⟩, hl, hpr⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w3 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine call_step hc hpre hS hA rfl (by decide) rfl hm hpc rfl rfl (σ := []) (res := [(.rax, 30), (.rdx, 31)])
    (p := 1) (lim := [(0, 0, 128)]) (by decide) c4_ok (fun d a h => covered_all (gC_gok _ _ _ _ _) c4_cov h)
    (fun _ _ => fresh2_none (by decide)) rfl rfl hdf hsame
    fun st2 hq hP0 => ⟨hP0, limbs_of (fun i _ _ => gC_old (by simp [exOf]; omega)) hl, fun j hj => ?_⟩
  rcases Nat.lt_or_ge j 3 with hj1 | hj1
  · exact prodOk_of (fun i _ _ => gC_old (by simp [exOf]; omega)) hj1 (hpr j hj1)
  · obtain rfl : j = 3 := by omega
    exact prodOk_new hq rfl rfl ((hm.regs .rdi (.bin .xor .W64 (.var 19) (.var 18)) rfl).trans (Lin.xor_apply _ _))
      ((hm.regs .rsi (.bin .xor .W64 (.var 22) (.var 21)) rfl).trans (Lin.xor_apply _ _))

/-- **From `c4` to `c5`**: product 5. -/
theorem c4_step (hp : Placed code k) (hc : ClmulSpec Sc) (hpre : EMulPre S x y m0) (hS : Sc + 128 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 128 (Out S m0) NoH c4 (PAt S m0 x y 4) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 128 (Out S m0) NoH c5 (PAt S m0 x y 5) g st) st := by
  obtain ⟨⟨hdf, hsame⟩, hl, hpr⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w4 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine call_step hc hpre hS hA rfl (by decide) rfl hm hpc rfl rfl (σ := []) (res := [(.rax, 32), (.rdx, 33)])
    (p := 1) (lim := [(0, 0, 128)]) (by decide) c5_ok (fun d a h => covered_all (gC_gok _ _ _ _ _) c5_cov h)
    (fun _ _ => fresh2_none (by decide)) rfl rfl hdf hsame
    fun st2 hq hP0 => ⟨hP0, limbs_of (fun i _ _ => gC_old (by simp [exOf]; omega)) hl, fun j hj => ?_⟩
  rcases Nat.lt_or_ge j 4 with hj1 | hj1
  · exact prodOk_of (fun i _ _ => gC_old (by simp [exOf]; omega)) hj1 (hpr j hj1)
  · obtain rfl : j = 4 := by omega
    exact prodOk_new hq rfl rfl ((hm.regs .rdi (.bin .xor .W64 (.var 18) (.var 20)) rfl).trans (Lin.xor_apply _ _))
      ((hm.regs .rsi (.bin .xor .W64 (.var 21) (.var 23)) rfl).trans (Lin.xor_apply _ _))

/-- **From `c5` to `c6`**: product 6. -/
theorem c5_step (hp : Placed code k) (hc : ClmulSpec Sc) (hpre : EMulPre S x y m0) (hS : Sc + 128 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 128 (Out S m0) NoH c5 (PAt S m0 x y 5) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 128 (Out S m0) NoH c6 (PAt S m0 x y 6) g st) st := by
  obtain ⟨⟨hdf, hsame⟩, hl, hpr⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w5 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine call_step hc hpre hS hA rfl (by decide) rfl hm hpc rfl rfl (σ := []) (res := [(.rax, 34), (.rdx, 35)])
    (p := 1) (lim := [(0, 0, 128)]) (by decide) c6_ok (fun d a h => covered_all (gC_gok _ _ _ _ _) c6_cov h)
    (fun st2 hsv => fresh_out hpre (by omega) (hA.kept.trans ((hm.kept_ro hA.wf).trans hsv.2))
      (by have h := hA.fixed.regs .rdi; exact h) (by have h := frame_base hA; exact h)) rfl rfl hdf hsame
    fun st2 hq hP0 => ⟨hP0, limbs_of (fun i _ _ => gC_old (by simp [exOf]; omega)) hl, fun j hj => ?_⟩
  rcases Nat.lt_or_ge j 5 with hj1 | hj1
  · exact prodOk_of (fun i _ _ => gC_old (by simp [exOf]; omega)) hj1 (hpr j hj1)
  · obtain rfl : j = 5 := by omega
    exact prodOk_new hq rfl rfl ((hm.regs .rdi (.bin .xor .W64 (.var 20) (.var 19)) rfl).trans (Lin.xor_apply _ _))
      ((hm.regs .rsi (.bin .xor .W64 (.var 23) (.var 22)) rfl).trans (Lin.xor_apply _ _))

end

end

end ProverAsm.Bus.X64.LayoutTables.EMul
