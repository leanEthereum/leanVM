module

public import ProverAsm.Bus.X64.LayoutTables.EMul.Facts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.EMul.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.MulMul

/-!
# `<E as Mul>::mul`: from the entry to the first product

The entry's regions: the frame, `x` and `y` read-only (`entry_regions`, `entry_wf`). The walk from
the entry (`wEntry`) pushes, spills `out` and loads the limbs into the callee-saved registers, which
the edge to `c1` names ghosts 18 to 23 (`σ1`, the loads' values `x`'s and `y`'s limbs, `load_limb`),
and calls `clmul(a0, b0)`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.EMul

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverX64V3Clmul.Verifier.MulMul

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

/-- The limbs' loads: `x`'s from region 1, `y`'s from region 2. -/
def σ1 : List (Nat × Sym) :=
  [(18, .load 1 0 8), (19, .load 1 8 8), (20, .load 1 16 8), (21, .load 2 0 8), (22, .load 2 8 8),
    (23, .load 2 16 8)]

/-- The edge to `c1`. -/
theorem c1_ok :
    callOk2 σ1 [(.rax, 24), (.rdx, 25)] [] entry c1 1 wEntry.S0 [(0, 0, 128)] [] [] = true := by
  decide +kernel

/-- The leaf's writes are `c1`'s dirty range. -/
theorem c1_cov :
    ((entry.dirty ++ [(0, 0, 128)] ++ []).all (covered σ1 (exOf [(.rax, 24), (.rdx, 25)] []) entry c1)) =
      true := by
  decide +kernel

section
variable [Host] {k S Sc : Nat} {m0 : MachineData} {x y : E}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 128 []

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 128, 136), (reg m0 .rsi, 24), (reg m0 .rdx, 24)] := by
  show [(g0 m0 17, 136), (g0 m0 4, 24), (g0 m0 3, 24)] = _
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 128 := by rw [g0, entryG_low (by decide)]; rfl
  have h4 : g0 m0 4 = reg m0 .rsi := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 128 .rsi
  have h3 : g0 m0 3 = reg m0 .rdx := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 128 .rdx
  rw [h17, h4, h3]

/-- A range off the stack is apart from the frame and outside the outer memory. -/
theorem off_frame (hpre : EMulPre S x y m0) (hS : 128 ≤ S) {b : BitVec 64} {n : Nat}
    (h : OffStack m0 S b n) :
    Apart b n (rspOf m0 - BitVec.ofNat 64 128) 136 ∧ ∀ i < n, ¬Out S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hnw, hap⟩ := h
  unfold Apart at hap ⊢
  unfold NoWrap at hnw
  rw [rsp_sub hS0] at hap
  refine ⟨by rw [rsp_sub (by omega)]; omega, fun i hi ho => ?_⟩
  have := out_bounds hpre hS ho
  rw [toNat_add_ofNat _ _ (by omega)] at this
  omega

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hpre : EMulPre S x y m0) (hS : 128 ≤ S) : (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hFX := (off_frame hpre hS hpre.2.2.2.2.2.2.2.1).1
  have hFY := (off_frame hpre hS hpre.2.2.2.2.2.2.2.2).1
  obtain ⟨⟨-, -, hmapS⟩, -, -, hx, hy, -, -, hoX, hoY⟩ := hpre
  have hlo := rsp_sub (x := rspOf m0) (n := 128) (by omega)
  have hmapF : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 128) 136 := fun i hi => by
    have := hmapS (S - 128 + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 128 + i) =
      rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
          toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
        omega] at this
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; show _ + 136 ≤ _; rw [hlo]; omega
    | 1, hb => cases hb; exact hoX.1
    | 2, hb => cases hb; exact hoY.1
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hmapF
    | 1, hb => cases hb; exact esAt_mapped hx
    | 2, hb => cases hb; exact esAt_mapped hy
  · have hro' : r ∉ [1, 2] := hro
    rw [entry_regions] at hb hb'
    unfold Apart at hFX hFY
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; omega
    | 0, 2, hb, hb' => cases hb; cases hb'; omega
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, _, _, _ => simp at hro'
    | 2, _, _, _ => simp at hro'

/-- **At the entry.** -/
theorem entry_at (hpre : EMulPre S x y m0) (hS : 128 ≤ S) :
    At2 k m0 128 (Out S m0) NoH entry (P0 S m0) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  refine At2.entry2 (entry_wf hpre hS) (fun w hw => by cases hw) (fun r b n hr i hi => ?_)
    ⟨rfl, fun _ _ => rfl⟩
  have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
  rw [entry_regions] at hr'
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlo := rsp_sub (x := rspOf m0) (n := 128) (by omega)
  match r, hr' with
  | 0, hr =>
    cases hr
    intro ho
    have := out_bounds hpre hS ho
    rw [toNat_add_ofNat _ _ (by omega), hlo] at this
    omega
  | 1, hr => cases hr; exact (off_frame hpre hS hpre.2.2.2.2.2.2.2.1).2 i hi
  | 2, hr => cases hr; exact (off_frame hpre hS hpre.2.2.2.2.2.2.2.2).2 i hi

/-- **From the entry to `c1`**: the limbs loaded, `clmul(a0, b0)`. -/
theorem entry_step (hp : Placed code k) (hc : ClmulSpec Sc) (hpre : EMulPre S x y m0) (hS : Sc + 128 ≤ S) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 128 (Out S m0) NoH c1 (PAt S m0 x y 1) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hpre (by omega)
  have hx := hpre.2.2.2.1
  have hy := hpre.2.2.2.2.1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let E0 := entry.envAt k (g0 m0) m0
  have hb1 : E0.base 1 = reg m0 .rsi := by
    show ((E0.regions[1]?).map (·.1)).getD 0 = _
    rw [entry_regions]; rfl
  have hb2 : E0.base 2 = reg m0 .rdx := by
    show ((E0.regions[2]?).map (·.1)).getD 0 = _
    rw [entry_regions]; rfl
  refine call_step hc hpre hS hA rfl (by decide) rfl hm hpc rfl rfl (σ := σ1)
    (res := [(.rax, 24), (.rdx, 25)]) (p := 1) (lim := [(0, 0, 128)]) (by decide) c1_ok
    (fun d a h => covered_all (gC_gok _ _ _ _ _) c1_cov h) (fun _ _ => fresh2_none (by decide)) rfl rfl
    rfl (fun _ _ => rfl) fun st2 hq hP0 => ⟨hP0, ?_, fun j hj => ?_⟩
  · exact ⟨load_limb hb1 hx 0, load_limb hb1 hx 1, load_limb hb1 hx 2, load_limb hb2 hy 0,
      load_limb hb2 hy 1, load_limb hb2 hy 2⟩
  · obtain rfl : j = 0 := by omega
    exact prodOk_new hq rfl rfl (hm.regs .rdi (.load 1 0 8) rfl) (hm.regs .rsi (.load 2 0 8) rfl)

end

end

end ProverAsm.Bus.X64.LayoutTables.EMul
