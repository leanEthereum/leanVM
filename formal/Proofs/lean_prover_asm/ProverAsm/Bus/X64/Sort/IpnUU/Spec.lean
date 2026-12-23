module

public import ProverAsm.Bus.X64.Sort.IpnUU.Rev
public import ProverAsm.Bus.X64.Sort.IpnKey.Table
public import ProverAsm.Heavy

/-!
# `ipnsort<(usize, usize)>`'s contract

`ipnsort_spec`: given its `quicksort`'s contract for limits up to `127` with the same stack, at least `8` bytes of it
(the pushed RBX), the ingested code placed on the host meets `IpnsortUUSpec`. The cuts are `IpnKey`'s table, the
reverse's after `fin`: `rv` by its index `2j` (ghost 24), then `tl`.
-/

namespace ProverAsm.Bus.X64.Sort.IpnUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey ProverAsm.Bus.X64.Sort.Ipn16
open ProverX64V3Clmul.Std.UsizeUsizeLt

set_option Elab.async false

@[expose] public section

/-- The reverse's cuts. -/
def tail : Nat → Cut2
  | 0 => rv | _ => tl

/-- The reverse's measure: `rv` by `2j`, then `tl`. -/
def tμ : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, g, _ => 2 ^ 64 - (g 24).toNat + 1
  | _, _, _ => 0

/-- The reverse's facts. -/
def tfact (rt : Runtime) (σ : RtState) (xs : List (Nat × Nat)) (m0 : MachineData) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PRv Lt rt σ xs m0 | _ => PTl Lt rt σ xs m0

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List (Nat × Nat)} {m0 : MachineData}

/-- **Each cut's step.** -/
theorem cut_step (hq : QuicksortSpec quicksortUULabel rt S PairAt 16 LexLe 127) (hp : Placed code k)
    (hpre : Pre elem rt S σ xs m0) (hS : 8 ≤ S) (n : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : AtP elem k S xs m0 (node elem tail n) (fact elem rt σ xs m0 (tfact rt σ xs m0) n) g st) :
    Eventually (step1 Host.exe) (Next elem k S rt σ xs m0 tail (tfact rt σ xs m0) tμ (μ tμ n g st.data)) st := by
  have h24 : ∀ g' : Nat → BitVec 64, (g' 24).toNat < 2 ^ 64 := fun g' => (g' 24).isLt
  match n, hA with
  | 0, hA | 1, hA | 2, hA => exact scan_cut_step (C := elem) (Cd := scanCode) hq hp hpre hS (by decide) hA
  | 3, hA =>
    exact Eventually.mono (fin_step hp hpre hS hA) fun st' h =>
      h.imp id fun ⟨g', h⟩ => ⟨4, g', h, by show 2 ^ 64 - _ + 1 < 2 ^ 65; omega⟩
  | 4, hA =>
    exact Eventually.mono (rv_step revCode hp hpre hS (Lt := Lt) (R := frame) lt_le (fun _ _ _ => lexLe_trans) hA) fun st' h => by
      rcases h with h | ⟨g', h, hl⟩ | ⟨g', h⟩
      · exact .inl h
      · exact .inr ⟨4, g', h, by show 2 ^ 64 - _ + 1 < 2 ^ 64 - _ + 1; have := h24 g'; omega⟩
      · exact .inr ⟨5, g', h, by show 0 < 2 ^ 64 - _ + 1; omega⟩
  | n + 5, hA =>
    exact Eventually.mono (tl_step revCode hp hpre hS (Lt := Lt) (R := frame) lt_le (fun _ _ _ => lexLe_trans) hA)
      fun _ h => .inl h

/-- **`ipnsort<(usize, usize)>` meets its contract**, given its `quicksort`'s for limits up to `127`. -/
theorem ipnsort_spec (hp : Placed code k) (hq : QuicksortSpec quicksortUULabel rt S PairAt 16 LexLe 127)
    (hS : 8 ≤ S) : IpnsortUUSpec rt S := by
  intro σ xs m0 hpre
  have hl : Kraken.label! ipnsortUULabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  exact table_spec (Cd := scanCode) hp hpre hS (cut_step hq hp hpre hS)

end

end

#guard_axioms ipnsort_spec

end ProverAsm.Bus.X64.Sort.IpnUU
