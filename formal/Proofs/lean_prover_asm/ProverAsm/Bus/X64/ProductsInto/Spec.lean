module

public import ProverAsm.Bus.X64.ProductsInto.Entry
public import ProverAsm.Bus.X64.ProductsInto.F
public import ProverAsm.Bus.X64.ProductsInto.O
public import ProverAsm.Bus.X64.ProductsInto.K
public import ProverAsm.Bus.X64.ProductsInto.K2
public import ProverAsm.Bus.X64.ProductsInto.T
public import ProverAsm.Bus.X64.ProductsInto.B
public import ProverAsm.Bus.X64.ProductsInto.P
public import ProverAsm.Bus.X64.ProductsInto.TailMul
public import ProverAsm.Bus.X64.ProductsInto.Kernel.Spec
public import ProverAsm.Heavy

/-!
# `gkr::products_into`'s contract

`products_into_spec`: the ingested code and its kernel's placed on the host meet `ProductsIntoSpec`,
given `memcpy`'s contract with `Sm` bytes of stack and `Sm + 3704`, `4096` bytes for `products_into`;
the kernel meets `VerticalProductsSpec` with `392` (`Kernel.vertical_products_spec`), the tail's
product is `tailMulEq`. The cuts as a table (`node`,
`fact`), each step strictly decreasing `μ`: five per block left, two per tail row left.
-/

namespace ProverAsm.Bus.X64.ProductsInto

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProductsInto

set_option Elab.async false

@[expose] public section

/-- The cuts. -/
def node : Nat → Cut2
  | 0 => f | 1 => o | 2 => mc | 3 => k1 | 4 => k2 | 5 => t | 6 => b | 7 => p16 | 8 => p17 | 9 => p18
  | _ => p19

section
variable [Host] {k kk S Sm Sk : Nat} {cur : List E} {m0 : MachineData}

/-- The cuts' facts. -/
def fact (S : Nat) (cur : List E) (m0 : MachineData) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => Base S cur m0 | 1 => Po S cur m0 | 2 => Pmc S cur m0 | 3 => Pk1 S cur m0
  | 4 => Pk2 S cur m0 | 5 => Pt S cur m0 | 6 => Pb S cur m0 | _ => fun _ _ => True

/-- The measure: above the tail's `2 R + 2`, five per block left; in the tail, two per row left. -/
def μ (cur : List E) (j : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  let R := cur.length / 4
  let V := 2 * R + 2 + 5 * (cur.length / 64 - (g 22).toNat)
  match j with
  | 0 => 2 * R + 7 + 5 * (cur.length / 64) | 1 => V + 4 | 2 => V + 3 | 3 => V + 2 | 4 => V + 1
  | 5 => 2 * (R - (g 27).toNat) + 1 | 6 => 2 * (R - (g 27).toNat) | _ => 0

/-- **Each cut's step.** -/
theorem cut_step (hp : Placed code k) (hcpy : MemcpySpec Sm) (hk : VerticalProductsSpec Sk)
    (hmul : TailMulEq) (hSm : Sm + 3704 ≤ S) (hSk : Sk + 3704 ≤ S) (hpre : ProductsIntoPre S cur m0)
    (j : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 48 (Out S m0) ((fun _ => Hout cur m0) j) (node j) (fact S cur m0 j) g st) :
    Eventually (step1 Host.exe) (fun st' => Done S cur m0 st' ∨ ∃ j' g',
      At2 k m0 48 (Out S m0) ((fun _ => Hout cur m0) j') (node j') (fact S cur m0 j') g' st' ∧
        μ cur j' g' st'.data < μ cur j g st.data) st := by
  have hS : 3704 ≤ S := by omega
  match j, hA with
  | 0, hA =>
    refine Eventually.mono (f_step hp hpre hS hA) fun st' h => .inr ?_
    rcases h with ⟨g', h⟩ | ⟨g', h⟩ | ⟨g', h⟩ | ⟨g', h⟩
    · exact ⟨1, g', h, by simp only [μ]; omega⟩
    · exact ⟨5, g', h, by simp only [μ]; omega⟩
    · exact ⟨8, g', h, by simp only [μ]; omega⟩
    · exact ⟨9, g', h, by simp only [μ]; omega⟩
  | 1, hA =>
    have hb := hA.p.blk
    exact Eventually.mono (o_step hp hpre hS hcpy hSm hA) fun st' ⟨g', h, he⟩ =>
      .inr ⟨2, g', h, by simp only [μ, he]; omega⟩
  | 2, hA =>
    exact Eventually.mono (mc_step hp hpre hS hk hSk hA) fun st' ⟨g', h, he⟩ =>
      .inr ⟨3, g', h, by simp only [μ, he]; omega⟩
  | 3, hA =>
    exact Eventually.mono (k1_step hp hpre hS hk hSk hA) fun st' ⟨g', h, he⟩ =>
      .inr ⟨4, g', h, by simp only [μ, he]; omega⟩
  | 4, hA =>
    have hb := hA.p.blk
    refine Eventually.mono (k2_step hp hpre hS hA) fun st' h => ?_
    rcases h with ⟨g', h, he⟩ | ⟨g', h⟩ | h
    · exact .inr ⟨1, g', h, by simp only [μ, he]; omega⟩
    · exact .inr ⟨6, g', h, by simp only [μ]; omega⟩
    · exact .inl h
  | 5, hA =>
    have hr := hA.p.row
    refine Eventually.mono (t_step hp hpre hS hA) fun st' h => ?_
    rcases h with ⟨g', h, he⟩ | h
    · exact .inr ⟨6, g', h, by simp only [μ, he]; omega⟩
    · exact .inl h
  | 6, hA =>
    have hr := hA.p.row
    exact Eventually.mono (b_step hp hpre hS hmul hA) fun st' ⟨g', h, he⟩ =>
      .inr ⟨5, g', h, by simp only [μ, he]; omega⟩
  | 7, hA => exact Eventually.mono (p16_step hp hA) fun _ h => .inl (.inr h)
  | 8, hA => exact Eventually.mono (p17_step hp hA) fun _ h => .inl (.inr h)
  | 9, hA => exact Eventually.mono (p18_step hp hA) fun _ h => .inl (.inr h)
  | j + 10, hA => exact Eventually.mono (p19_step hp hA) fun _ h => .inl (.inr h)

/-- **`gkr::products_into` meets its contract**, with `memcpy`'s contract for `Sm` bytes of stack,
its kernel placed at `kk`, and `Sm + 3704`, `4096` bytes for `products_into`. -/
theorem products_into_spec (hp : Placed code k)
    (hpk : Placed ProverX64V3Clmul.Bus.ProductsIntoClosure0.code kk) (hcpy : MemcpySpec Sm)
    (hSm : Sm + 3704 ≤ S) (hSk : 4096 ≤ S) : ProductsIntoSpec S := by
  intro cur m0 hpre
  have hk := Kernel.vertical_products_spec hpk (Sk := 392) (by decide)
  have hS : 3704 ≤ S := by omega
  have hl : Kraken.label! productsIntoLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hpre hS) fun st ⟨g, hA⟩ => ?_
  exact Cfg.spec2 node (fun _ => Hout cur m0) (fact S cur m0) (μ cur)
    (fun j g st hA => cut_step hp hcpy hk tailMulEq hSm hSk hpre j g st hA) (j := 0) hA

end

end

#guard_axioms products_into_spec

end ProverAsm.Bus.X64.ProductsInto
