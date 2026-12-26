module

public import ProverAsm.Whir.X64.FoldRows.Out

/-!
# `fold_rows` meets its contract

The cuts as a table (`node`, `fact`), each cut's step (`cut_step`), and `Cfg.spec2` with the
measure `μ`: past the prologue's cuts (each above every loop cut), ten per output left and the
cut's phase within an output (`oh` 9, `ih` 8, `ihh` 7, `ib` 6, `l1` 5, `l2` 4). The outputs done
are the length (ghost 26) and the row index (41, one past the output at `l1`, `l2`).
-/

namespace ProverAsm.Whir.X64.FoldRows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverX64V3Clmul.Whir.WhirLanesFoldRows

set_option Elab.async false

@[expose] public section

/-- The cuts. -/
def node : Nat → Cut2
  | 0 => d64 | 1 => d32 | 2 => q64 | 3 => q32 | 4 => cp | 5 => c5 | 6 => pm | 7 => vs
  | 8 => oh | 9 => ih | 10 => ihh | 11 => ib | 12 => l1 | _ => l2

/-- The cuts' facts. -/
def fact [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (rows : List E) (w : Nat) (r : E) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PD rt σ0 m0 rows.length w false | 1 => PD rt σ0 m0 rows.length w true
  | 2 => PQ rt σ0 m0 rows.length w false | 3 => PQ rt σ0 m0 rows.length w true
  | 4 => PCp rt σ0 m0 rows.length w | 5 => PC5 rt σ0 m0 rows.length w
  | 6 => PPm rt σ0 m0 rows.length w | 7 => PVs rt σ0 m0 rows w r
  | 8 => POh rt σ0 m0 rows w r | 9 => PIh rt σ0 m0 rows w r | 10 => PIhh rt σ0 m0 rows w r
  | 11 => PIb rt σ0 m0 rows w r | 12 => PL1 rt σ0 m0 rows w r | _ => PL2 rt σ0 m0 rows w r

/-- Above every loop cut's measure. -/
def big : Nat := 2 ^ 80

/-- Above the outputs done. -/
def mx : Nat := 2 ^ 66

/-- The outputs done at an outputs' loop cut. -/
abbrev dn (g : Nat → BitVec 64) : Nat := (g 26).toNat + (g 41).toNat

/-- The measure. -/
def μ : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, _, _ => big + 20 | 1, _, _ => big + 19 | 2, _, _ => big + 18 | 3, _, _ => big + 17
  | 4, _, _ => big + 16 | 5, _, _ => big + 15 | 6, _, _ => big + 14 | 7, _, _ => big + 13
  | 8, g, _ => 10 * (mx - (g 26).toNat) + 9
  | 9, g, _ => 10 * (mx - dn g) + 8
  | 10, g, _ => 10 * (mx - dn g) + 7
  | 11, g, _ => 10 * (mx - dn g) + 6
  | 12, g, _ => 10 * (mx - (dn g - 1)) + 5
  | _, g, _ => 10 * (mx - (dn g - 1)) + 4

theorem loop_lt (g : Nat → BitVec 64) : 10 * (mx - (g 26).toNat) + 9 < big := by
  unfold mx big; omega

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {rows : List E} {w : Nat} {r : E}
  {m0 : MachineData}

/-- **Each cut's step.** -/
theorem cut_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 176 ≤ S)
    (hpre : FoldRowsPre rt S σ0 rows w r m0) (j : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) (node j) (fact rt σ0 m0 rows w r j) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 rows w r m0 st' ∨ ∃ j' g',
      At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) (node j') (fact rt σ0 m0 rows w r j') g' st' (rtRel σ0.own) ∧
        μ j' g' st'.data < μ j g st.data) st := by
  have hS : 176 ≤ S := by omega
  have hb := fun g => loop_lt g
  have h26 : ∀ g : Nat → BitVec 64, (g 26).toNat < 2 ^ 64 := fun g => (g 26).isLt
  have h41 : ∀ g : Nat → BitVec 64, (g 41).toNat < 2 ^ 64 := fun g => (g 41).isLt
  match j, hA with
  | 0, hA =>
    exact Eventually.mono (d64_step hp hpre hA) fun st' ⟨g', h⟩ =>
      .inr ⟨2, g', h, by simp [μ]⟩
  | 1, hA =>
    exact Eventually.mono (d32_step hp hpre hA) fun st' ⟨g', h⟩ =>
      .inr ⟨3, g', h, by simp [μ]⟩
  | 2, hA =>
    exact Eventually.mono (q64_step hp hpre hS hA) fun st' ⟨g', h⟩ =>
      .inr ⟨4, g', h, by simp [μ]⟩
  | 3, hA =>
    exact Eventually.mono (q32_step hp hpre hS hA) fun st' ⟨g', h⟩ =>
      .inr ⟨4, g', h, by simp [μ]⟩
  | 4, hA =>
    exact Eventually.mono (cp_step hp hpre hS hA) fun st' h =>
      h.elim (fun h => .inl (.inr h)) fun ⟨g', h⟩ => .inr ⟨5, g', h, by simp [μ]⟩
  | 5, hA =>
    exact Eventually.mono (c5_step hp hmal hSr hpre hA) fun st' h =>
      h.elim (fun ⟨g', h⟩ => .inr ⟨7, g', h, by simp [μ]⟩) fun ⟨g', h⟩ => .inr ⟨6, g', h, by simp [μ]⟩
  | 6, hA =>
    exact Eventually.mono (pm_step hp hpre hS hA) fun st' h =>
      h.elim (fun h => .inl (.inr h)) fun ⟨g', h⟩ => .inr ⟨7, g', h, by simp [μ]⟩
  | 7, hA =>
    exact Eventually.mono (vs_step hp hpre hS hA) fun st' h =>
      h.imp id fun ⟨g', h⟩ => ⟨8, g', h, by have := hb g'; simp only [μ]; omega⟩
  | 8, hA =>
    exact Eventually.mono (oh_step hp hpre hS hA) fun st' h =>
      h.imp id fun ⟨g', h, e26, e41⟩ => ⟨9, g', h, by simp only [μ, dn, e26, e41]; simp⟩
  | 9, hA =>
    exact Eventually.mono (ih_step hp hpre hS hA) fun st' h => .inr (h.elim
      (fun ⟨g', h, e26, e41⟩ => ⟨11, g', h, by simp only [μ, dn, e26, e41]; omega⟩)
      fun ⟨g', h, e26, e41⟩ => ⟨10, g', h, by simp only [μ, dn, e26, e41]; omega⟩)
  | 10, hA =>
    exact Eventually.mono (ihh_step hp hpre hS hA) fun st' ⟨g', h, e26, e41⟩ =>
      .inr ⟨11, g', h, by simp only [μ, dn, e26, e41]; omega⟩
  | 11, hA =>
    obtain ⟨c, t, ⟨-, -, -, -, -, -, -, ht, -⟩, ht41, -⟩ := hA.p
    obtain ⟨-, -, -, -, -, -, -, -, -, hw2, -⟩ := pre_parts hpre
    exact Eventually.mono (ib_step hp hpre hA) fun st' ⟨g', h, e26, e41⟩ =>
      .inr ⟨12, g', h, by
        have : (g' 41).toNat = (g 41).toNat + 1 := by
          rw [e41, BitVec.toNat_add, ht41]; simp; omega
        simp only [μ, dn, e26, this]; omega⟩
  | 12, hA =>
    exact Eventually.mono (l1_step hp hA) fun st' ⟨g', h, e26, e41⟩ =>
      .inr ⟨13, g', h, by simp only [μ, dn, e26, e41]; omega⟩
  | j + 13, hA =>
    obtain ⟨c, t, ⟨-, -, hlt, -, -, -, -, -, -, -, hc26, -, -, -, -, -, -, hv⟩, ht41, -⟩ := hA.p
    obtain ⟨-, -, -, -, -, hle, -⟩ := hv
    have hμ : μ (j + 13) g st.data = 10 * (mx - (dn g - 1)) + 4 := by
      unfold μ; split <;> omega
    exact Eventually.mono (l2_step hp hpre hS hA) fun st' h => by
      rcases h with h | ⟨g', h, e26⟩ | ⟨g', h, e26, e41⟩
      · exact .inl h
      · refine .inr ⟨8, g', h, ?_⟩
        have : (g' 26).toNat = (g 41).toNat + (g 26).toNat := by
          rw [e26, BitVec.toNat_add, ht41, hc26]; unfold lmax at hlt; omega
        rw [hμ]; simp only [μ, dn, this]; unfold mx; omega
      · refine .inr ⟨9, g', h, ?_⟩
        rw [hμ]; simp only [μ, dn, e26, e41]; unfold mx; omega

/-- **`whir_lanes::fold_rows` meets its contract**, with `malloc`'s contract for `Sr` bytes of stack
and `Sr + 176` bytes for `fold_rows`. -/
theorem foldRowsSpec (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 176 ≤ S) :
    FoldRowsSpec rt S := by
  intro σ0 rows w r m0 hpre
  have hS : 176 ≤ S := by omega
  have hl : Kraken.label! foldRowsLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hpre hS) fun st h => ?_
  rcases h with h | ⟨g, hA⟩ | ⟨g, hA⟩
  · exact .done _ (.inr h)
  · exact Cfg.spec2 node (fun _ => Hp σ0 m0) (fact rt σ0 m0 rows w r) μ
      (fun j g st hA => cut_step hp hmal hSr hpre j g st hA) (j := 0) hA
  · exact Cfg.spec2 node (fun _ => Hp σ0 m0) (fact rt σ0 m0 rows w r) μ
      (fun j g st hA => cut_step hp hmal hSr hpre j g st hA) (j := 1) hA

end

end

end ProverAsm.Whir.X64.FoldRows
