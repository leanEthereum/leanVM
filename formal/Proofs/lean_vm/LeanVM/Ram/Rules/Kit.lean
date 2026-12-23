module

public import LeanVM.Ram.Runs
import LeanVM.Ram.Code.Data
import LeanVM.Ram.Repr
import Mathlib.Data.Nat.Basic

/-!
# What the core rules share

The snippets' lemmas (`Ram/Code/Data.lean`, re-exported here for the core rules: `fetch_op`,
`put_word`, `alloc_tail`, `fields_spec`, …) are stated at a bound `Hmax` on the heap pointer and
`limbs Hmax ≤ a`. The core rules run them at `Hmax = heapCap - 1` and `a = A`: a construct's own
price is positive, so the heap pointer is below `heapCap` when its own code runs (`Inv.below`),
and back at `heapCap` after (`Inv.cap`). Their writes are below `Hmax`, so they keep the
dictionary (`DictOK.frame`). A child of a node runs into its operand by `RunsS.sub`, any term into
a destination by `RunsS.code`.
-/

namespace LeanVM.Ram

open LeanVM.Ram.Lang (MachineValue MachineProgram Term)
open LeanVM.CostMachine (Instruction State limbs)

@[expose] public section

theorem heapTop_lt : heapCap - 1 < heapCap := Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos

/-- The heap's last address has `A` limbs. -/
theorem limbs_heapTop : limbs (heapCap - 1) ≤ A :=
  (LeanVM.Ram.Lang.limbs_le_iff (by native_decide)).2 heapTop_lt

/-- Below `heapCap`, an address has at most `A` limbs. -/
theorem limbs_le_A {x : ℕ} (hx : x < heapCap) : limbs x ≤ A := limbs_le_of limbs_heapTop (by omega)

theorem regEnd_lt_heapCap : regEnd < heapCap := by native_decide

/-- The heap's share of a price's parts, `W` cells per unit: `x` for the children, `y` cells of
the construct's own. -/
theorem heap_le {W x y z : ℕ} (hW : 0 < W) (h : x + y ≤ z) : W * x + y ≤ W * z :=
  calc W * x + y ≤ W * x + W * y := Nat.add_le_add_left (Nat.le_mul_of_pos_left y hW) _
    _ = W * (x + y) := (Nat.mul_add ..).symm
    _ ≤ W * z := Nat.mul_le_mul_left W h

section Cap

variable {L : Layout} {D : ℕ → Prop} {s : State}

/-- The heap pointer below `heapCap`: the snippets' bound. -/
theorem Inv.below (h : Inv L D s heapCap) (hp : s.m rHP < heapCap) : Inv L D s (heapCap - 1) :=
  { h with hp := ⟨h.hp.1, by omega⟩ }

theorem Inv.cap (h : Inv L D s (heapCap - 1)) : Inv L D s heapCap :=
  { h with hp := ⟨h.hp.1, by have := h.hp.2; omega⟩ }

end Cap

/-- Memory unchanged from `heapCap` on keeps the dictionary. -/
theorem DictOK.frame {m m' : ℕ → ℕ} {d : Dict} (h : DictOK m d)
    (hm : ∀ x, heapCap - 1 < x → m' x = m x) : DictOK m' d := fun k ↦ by
  rw [hm _ (Nat.lt_of_lt_of_le heapTop_lt (heapCap_le_dictAddr k))]; exact h k

/-- A register is below `heapCap`. -/
theorem ne_of_heapTop {x r : ℕ} (hx : heapCap - 1 < x) (hr : r < regEnd := by native_decide) : x ≠ r := by
  have := regEnd_lt_heapCap; omega

variable {P : MachineProgram} {env : List MachineValue}

/-- A child of a node, its code, operand and slot counter `r` (`subTerm`): a leaf's operand, or
its code into the fresh slot `next`. -/
theorem RunsS.sub {d d' : Dict} {t : Term} {v : MachineValue} {c : ℕ} {ops : List Operand}
    {next pc : ℕ} {s : State} {D : ℕ → Prop} {f fp : ℕ} {r : List Instruction × Operand × ℕ}
    (ht : RunsS P env d t v d' c) (hP : RamSupported P = true) (hin : InProgram P t)
    (hr : subTerm (layoutOf P) ops next pc t = r) (hc : CodeAt (compile P) pc r.1)
    (hpc : s.pc = pc) (hle : r.2.2 ≤ (layoutOf P).frameSize f) (hI : Inv (layoutOf P) D s heapCap)
    (hF : FrameInv (layoutOf P) D s f fp next) (hE : EnvOK (layoutOf P) D s.m fp ops env)
    (hops : ∀ off, Operand.slot off ∈ ops → off < next) (hd : DictOK s.m d)
    (hH : s.m rHP + ((layoutOf P).maxFrame + 2) * c ≤ heapCap) :
    ∃ s' D', RunPost P s s' D D' d' c ∧ s'.pc = pc + r.1.length ∧
      FrameInv (layoutOf P) D' s' f fp r.2.2 ∧ Footprint D D' fp next r.2.2 .res (s.m rHP) ∧
      OpOK (layoutOf P) D' s'.m fp r.2.1 v ∧
      (∀ off, Operand.slot off ∈ r.2.1 :: ops → off < r.2.2) ∧ next ≤ r.2.2 := by
  subst hr
  cases hl : isLeaf t
  · rw [subTerm_of_not_leaf hl] at hc hle ⊢
    dsimp only at hc hle ⊢
    have hn := compileTerm_next_le (layoutOf P) ops (next + 1) pc (.slot next) t
    have hnf : next < (layoutOf P).frameSize f := by omega
    obtain ⟨s', D', h, hpc', hF', hfp, hdh⟩ :=
      (ht hP hin).2 hl hc hpc hle hI (hF.mono_next (Nat.le_succ _)) hE
        (fun off ho ↦ Nat.lt_succ_of_lt (hops off ho))
        ⟨Nat.lt_succ_self _, hF.unwritten _ (Nat.le_refl _) hnf⟩ hd hH
    refine ⟨s', D', h, hpc', hF',
      (hfp.mono (Nat.le_succ _) (Nat.le_refl _) (Nat.le_refl _)).res_of_slot (Nat.le_refl _)
        (by omega),
      ⟨fun off ho ↦ by cases ho; exact hdh.1, hdh.2⟩, fun off ho ↦ ?_, by omega⟩
    rcases List.mem_cons.1 ho with ho | ho
    · cases ho; omega
    · have := hops off ho; omega
  · rw [subTerm_of_leaf hl] at hc hle ⊢
    dsimp only at hc hle ⊢
    obtain ⟨rfl, hop⟩ := (ht hP hin).1 hl
    refine ⟨s, D, (RunPost.refl hI hd).mono (Nat.zero_le _), by simp [hpc], hF, Footprint.refl,
      hop hI.static hE, fun off ho ↦ ?_, Nat.le_refl _⟩
    rcases List.mem_cons.1 ho with ho | ho
    · exact hops off (leafOp_mem ho.symm)
    · exact hops off ho

/-- Any term into a destination, a leaf included (`leafI`: `fetch`, `put`). -/
theorem RunsS.code {d d' : Dict} {t : Term} {v : MachineValue} {c : ℕ}
    (h : RunsS P env d t v d' c) (hP : RamSupported P = true) (hin : InProgram P t) :
    RunsCode P env d t v d' (c + Price.leaf) := by
  cases hl : isLeaf t
  · exact ((h hP hin).2 hl).mono (Nat.le_add_right _ _)
  obtain ⟨rfl, hop⟩ := (h hP hin).1 hl
  intro ops next pc dest s D f fp
  dsimp only
  rw [compileTerm_leaf hl]
  intro hc hpc hle hI hF hE hops hdf hd hH
  dsimp only at hc hle ⊢
  unfold leafI at hc
  have hX : Price.leaf = 4 * A := rfl
  have hA : A = 3 := rfl
  have hL := regEnd_le_heapBase (P := P)
  have := heap_le (W := (layoutOf P).maxFrame + 2) (y := 1) (by omega)
    (Nat.add_le_add_left (by omega : 1 ≤ Price.leaf) c)
  have hI₀ := hI.below (by omega)
  obtain ⟨s₁, h₁, hpc₁, hk₁, hx₁, -, hv₁⟩ := fetch_op (R := rV) hc.left hpc limbs_heapTop hI₀
    hF (hop hI.static hE)
    (fun off ho ↦ Nat.lt_trans (Nat.lt_of_lt_of_le (hops off (leafOp_mem ho)) hle)
      (frameSize_lt_poolSize f))
    (by native_decide) (by native_decide)
  obtain ⟨hdl, -, -⟩ := destCell_lt hL (hI₀.keeps hk₁) (hF.keeps hk₁) hdf hle
  obtain ⟨s₂, h₂, hpc₂, hk₂, hw₂, hx₂⟩ :=
    put_word hc.right hpc₁ limbs_heapTop (hI₀.keeps hk₁) (hF.keeps hk₁) hdf hle (by native_decide)
  obtain ⟨hI', hF', hE', hfp', hd'⟩ := freeze_dest hL
    ((hI₀.keeps hk₁).keeps hk₂) ((hF.keeps hk₁).keeps hk₂) hdf hle
  have hk := hk₁.trans hk₂
  have := (hI₀.keeps hk₁).hp.2
  refine ⟨s₂, _, ⟨(h₁.trans h₂).mono (by omega), hI'.cap, hk.ext.trans hE', by rw [hk.hp],
    by rw [hk.hp]; exact Nat.le_add_right _ _, hd.frame fun x hx ↦ ?_⟩, ?_, hF', hfp' _ _ _,
    destHolds_of (by rw [hw₂]; exact hv₁.mono (hk₂.ext.trans hE')) hd'⟩
  · rw [hx₂ x (ne_of_heapTop hx) (by omega), hx₁ x (ne_of_heapTop hx) (ne_of_heapTop hx)]
  · rw [hpc₂, leafI, List.length_append, putI_length, Nat.add_assoc]

end

end LeanVM.Ram
