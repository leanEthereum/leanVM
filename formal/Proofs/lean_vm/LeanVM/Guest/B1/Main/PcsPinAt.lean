/-
  LeanVM.Guest.B1.Main.PcsPinAt

  `main`'s loop over the leanPCS table's slots (`main_loop6`) on a memory whose slots hold statements' cells: complete placed within its static bound, by trees that pop nothing.
-/

module

public import LeanVM.Guest.B1.Main.PcsPin
public import LeanVM.Guest.B1.Main.RawPcsData
public import LeanVM.Guest.B1.Main.IterK
public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Guest.Memory.NoWitness
public import LeanVM.Core.Memory.LoopPre
public import LeanVM.Core.Memory.Size
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop6
import LeanVM.Guest.KernelLit
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.B1.Main.RawAt
import LeanVM.Guest.B1.Main.RawAtSP
import LeanVM.Guest.B1.Main.ClaimParse
import LeanVM.Guest.ClaimCells
import LeanVM.Guest.B1.Digest.LoopComplete
import LeanVM.Guest.Memory.GuestWf
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# The loop over the leanPCS table's slots, placed

`main_loop6` at slot `s` (`xs = g^s`) reads the third cell of the slot at `pc_table · g^(SLOT_CELLS s)`, asserts it in `K`, stores `0` in the slot's fourth and fifth cells, then calls itself on `xs · g` while `xs · g ≠ g^P`. It has no hint and places nothing.

* `pcsPinPre`, `pcsPinTail`, `pcsPin_body`: its body; `pcsPinσ`: its honest valuation;
* `pcsPin_pure`, `pcsPin_noWit`: it places nothing, calls only itself and pops nothing;
* `pcsPin_relIn`: on a memory whose slots below `P` hold statements' cells (`Prover.pcsStatementCells`), it runs from every slot below `P`, loading the slots' last three cells only;
* `pcsPin_completeAtB`: complete placed within its static bound.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Digest (claimCells slotCells)
open LeanVM.Guest.B1.Da (SlOk slEvs_holds limb0_gen_pow_mul)
open LeanVM.Node (pcsStatementCells_pad pcsStatementCells_zero length_pcsStatementBytes)
open LeanVM.Guest.B1 (CompleteAtDTB Returns completeAtDTB_of_relIn)

@[expose] public section

/-! ## The body -/

/-- `main_loop6`'s statements before its tail call. -/
def pcsPinPre : List Stmt := [
    .atom (.mul (.n (val% «main_loop6» "slot~0")) (.n (val% «main_loop6» "xs")) (.n (val% «main_loop6» "xs"))),
    .atom (.mul (.n (val% «main_loop6» "slot~1")) (.n (val% «main_loop6» "slot~0")) (.n (val% «main_loop6» "xs"))),
    .atom (.mul (.n (val% «main_loop6» "slot~2")) (.n (val% «main_loop6» "slot~1")) (.n (val% «main_loop6» "slot~1"))),
    .atom (.mul (.n (val% «main_loop6» "slot")) (.n (val% «main_loop6» "pc_table")) (.n (val% «main_loop6» "slot~2"))),
    .atom (.load (.n (val% «main_loop6» "fifth")) (.n (val% «main_loop6» "slot")) 2),
    .atom (.assertInK (.n (val% «main_loop6» "fifth")) (.n (val% «main_loop6» "fifth"))),
    .atom (.const (.n (val% «main_loop6» "s3#0")) (word 0 0)),
    .atom (.load (.n (val% «main_loop6» "s3#0")) (.n (val% «main_loop6» "slot")) 3),
    .atom (.const (.n (val% «main_loop6» "s4#0")) (word 0 0)),
    .atom (.load (.n (val% «main_loop6» "s4#0")) (.n (val% «main_loop6» "slot")) 4),
    .atom (.const (.n (val% «main_loop6» "s6#0")) (word 2 0)),
    .atom (.mul (.n (val% «main_loop6» "s6#1")) (.n (val% «main_loop6» "xs")) (.n (val% «main_loop6» "s6#0"))),
    .atom (.add (.n (val% «main_loop6» "s6#2")) (.n (val% «main_loop6» "s6#1")) (.n (val% «main_loop6» "bound"))),
    .atom (.const (.n (val% «main_loop6» "s6#3")) (word 2 0)),
    .atom (.mul (.n (val% «main_loop6» "s6#4")) (.n (val% «main_loop6» "xs")) (.n (val% «main_loop6» "s6#3")))]

/-- The arguments of `main_loop6`'s tail call. -/
def pcsPinTailArgs : List V :=
  [.n (val% «main_loop6» "s6#4"), .n (val% «main_loop6» "bound"), .n (val% «main_loop6» "pc_table")]

/-- `main_loop6`'s tail call. -/
def pcsPinTail : Stmt := .callIf (.n (val% «main_loop6» "s6#2")) fn_idx% «main_loop6» pcsPinTailArgs

kernel_rfl pcsPin_body :
    Fn.body fn% «main_loop6» = pcsPinPre ++ [pcsPinTail, .ret []]

theorem pcsPin_params : (fn% «main_loop6»).params = (List.range 3).map V.n := by decide +kernel

theorem pcsPin_straight : (pcsPinPre ++ [pcsPinTail]).all Main.Stmt.straight = true := by decide

theorem pcsPin_walk (σ : Val) :
    walk σ (fn% «main_loop6»).body = .ret ((pcsPinPre ++ [pcsPinTail]).flatMap (Main.slEvs σ)) [] := by
  have h := Main.walk_straight σ [] (pcsPinPre ++ [pcsPinTail]) pcsPin_straight
  rw [pcsPin_body]
  simpa using h

/-- **`main_loop6` places nothing and calls only itself.** -/
theorem pcsPin_pure : coreProgram.PureIn [fn_idx% «main_loop6»] := by
  intro g hg fn hf
  obtain rfl := List.mem_singleton.mp hg
  obtain rfl := Option.some.inj (pcsPin_idx.symm.trans hf)
  rw [pcsPin_body]
  decide +kernel

/-- **`main_loop6` has no witness hint**: every valid tree of it pops nothing (`pops_nil_of_noWitness`). -/
theorem pcsPin_noWit : NoWitG fn_idx% «main_loop6» :=
  ⟨1, idx% «main_loop6», by decide +kernel, by decide +kernel⟩

/-! ## The honest values -/

/-- **`main_loop6`'s honest values** at slot `s` of `P`, the table at `g^tb`, the slot's third cell `c`. -/
def pcsPinVals (s P tb : ℕ) (c : E) : List E :=
  [gen ^ s, gen ^ P, gen ^ tb, gen ^ s * gen ^ s, gen ^ s * gen ^ s * gen ^ s,
    gen ^ s * gen ^ s * gen ^ s * (gen ^ s * gen ^ s * gen ^ s),
    gen ^ tb * (gen ^ s * gen ^ s * gen ^ s * (gen ^ s * gen ^ s * gen ^ s)), c, word 0 0, word 0 0,
    word 2 0, gen ^ s * word 2 0, gen ^ s * word 2 0 + gen ^ P, word 2 0, gen ^ s * word 2 0]

/-- `main_loop6`'s honest valuation. -/
def pcsPinσ (s P tb : ℕ) (c : E) : Val := B1.Val.ofArgs (pcsPinVals s P tb c)

section Honest

variable {rd : Reader} {s P tb : ℕ} {c : E}

theorem pcsPinσ_n (i : ℕ) : pcsPinσ s P tb c (.n i) = (pcsPinVals s P tb c).getD i 0 := rfl

/-- The honest valuation holds the arguments in its first three cells. -/
theorem pcsPin_args : (fn% «main_loop6»).params.map (pcsPinσ s P tb c) = [gen ^ s, gen ^ P, gen ^ tb] := by
  rw [pcsPin_params]; rfl

/-- The slot is `SLOT_CELLS · s` words past the table's first. -/
theorem pcsPin_ptr :
    gen ^ tb * (gen ^ s * gen ^ s * gen ^ s * (gen ^ s * gen ^ s * gen ^ s)) = gen ^ (tb + slotCells * s) := by
  simp only [← pow_add]
  congr 1
  simp only [slotCells]
  ring

/-- The slot's pointer `pc_table · g^(SLOT_CELLS s)`. -/
theorem pcsPin_slot : pcsPinσ s P tb c (.n (val% «main_loop6» "slot")) = gen ^ (tb + slotCells * s) := by
  simp only [pcsPinσ_n, pcsPinVals, List.getD_cons_succ, List.getD_cons_zero]
  exact pcsPin_ptr

/-- The tail call's words are the next slot's. -/
theorem pcsPin_tailArgs :
    pcsPinTailArgs.map (pcsPinσ s P tb c) = [gen ^ (s + 1), gen ^ P, gen ^ tb] := by
  simp only [pcsPinTailArgs, List.map_cons, List.map_nil, pcsPinσ_n, pcsPinVals, List.getD_cons_succ,
    List.getD_cons_zero]
  rw [word_gen, pow_succ]

/-- **`main_loop6`'s block holds at its honest values**: the slot's third cell in `K`, its last two zero. -/
theorem pcsPin_holds (hc : IsInK c) (h2 : LoadHolds rd (gen ^ (tb + slotCells * s)) 2 c)
    (h3 : LoadHolds rd (gen ^ (tb + slotCells * s)) 3 0) (h4 : LoadHolds rd (gen ^ (tb + slotCells * s)) 4 0) :
    ∀ e ∈ (pcsPinPre ++ [pcsPinTail]).flatMap (Main.slEvs (pcsPinσ s P tb c)),
      e.Holds rd (pcsPinσ s P tb c) := by
  refine slEvs_holds fun st hst ↦ ?_
  simp only [pcsPinPre, pcsPinTail, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [SlOk, Atom.Holds, pcsPinσ_n, pcsPinVals, List.getD_cons_succ, List.getD_cons_zero,
    pcsPin_ptr]
  · exact h2
  · exact ⟨hc, hc⟩
  · rw [word_zero]; exact h3
  · rw [word_zero]; exact h4
  · rw [word_gen, ← pow_succ]
    exact Digest.gen_pow_add_isInK _ _

end Honest

/-! ## One slot, then the loop -/

/-- **One slot of `main_loop6` loads from the caller's words**, given the next one's: the slot's third cell `c` in `K`, its last two zero, the three among the caller's words. -/
theorem pcsPin_step {Lin : Layout} {rd : Reader} {s P tb : ℕ} {c : E} (hP : P < 2 ^ 34) (hs : s < P)
    (hc : IsInK c) (h2 : LoadHolds rd (gen ^ (tb + slotCells * s)) 2 c)
    (h3 : LoadHolds rd (gen ^ (tb + slotCells * s)) 3 0) (h4 : LoadHolds rd (gen ^ (tb + slotCells * s)) 4 0)
    (hreg : ∀ k < claimCells, RegionL Lin (tb + slotCells * s + k))
    (hnext : s + 1 < P →
      coreProgram.RelIn rd (RegionL Lin) fn_idx% «main_loop6» [gen ^ (s + 1), gen ^ P, gen ^ tb] []) :
    coreProgram.RelIn rd (RegionL Lin) fn_idx% «main_loop6» [gen ^ s, gen ^ P, gen ^ tb] [] := by
  refine relIn_of_walk coreProgram_wf pcsPin_idx pcsPin_args (pcsPin_walk (pcsPinσ s P tb c)) rfl
    (pcsPin_holds hc h2 h3 h4) (fun A hA => ?_) fun cl hcl ht => ?_
  · rw [B1.loadAddrs_straight _ _ pcsPin_straight,
      show (pcsPinPre ++ [pcsPinTail]).filterMap B1.Stmt.loadS =
        [(.n (val% «main_loop6» "slot"), 2), (.n (val% «main_loop6» "slot"), 3),
          (.n (val% «main_loop6» "slot"), 4)] from rfl] at hA
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, pcsPin_slot,
      limb0_gen_pow_mul] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨_, rfl, hreg 2 (by decide)⟩
    · exact ⟨_, rfl, hreg 3 (by decide)⟩
    · exact ⟨_, rfl, hreg 4 (by decide)⟩
  · rw [(Main.straight_parts _ _ pcsPin_straight).2.2.2,
      show (pcsPinPre ++ [pcsPinTail]).filterMap Main.Stmt.callS =
        [(some (.n (val% «main_loop6» "s6#2")), fn_idx% «main_loop6», pcsPinTailArgs, [])] from rfl] at hcl
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hcl
    subst hcl
    have ht' : decide (gen ^ s * word 2 0 + gen ^ P ≠ 0) = true := ht
    have hne : s + 1 ≠ P := of_decide_eq_true ((guard_taken hP (by omega)).symm.trans ht')
    show coreProgram.RelIn rd (RegionL Lin) fn_idx% «main_loop6» (pcsPinTailArgs.map (pcsPinσ s P tb c)) []
    rw [pcsPin_tailArgs]
    exact hnext (by omega)

/-- **`main_loop6` loads from the caller's words**, from every slot below the bound, on a memory whose slots hold statements' cells. -/
theorem pcsPin_relIn {Lin : Layout} {rd : Reader} {P tb : ℕ} (hP : P < 2 ^ 34)
    (hcells : ∀ s < P, ∃ st : LeanPcs.Statement,
      ReadsAt rd (gen ^ (tb + slotCells * s)) (LeanVM.Guest.Prover.pcsStatementCells st))
    (hreg : ∀ s < P, ∀ k < claimCells, RegionL Lin (tb + slotCells * s + k)) :
    ∀ s < P, coreProgram.RelIn rd (RegionL Lin) fn_idx% «main_loop6» [gen ^ s, gen ^ P, gen ^ tb] [] := by
  have step : ∀ s (hs : s < P), (s + 1 < P →
      coreProgram.RelIn rd (RegionL Lin) fn_idx% «main_loop6» [gen ^ (s + 1), gen ^ P, gen ^ tb] []) →
      coreProgram.RelIn rd (RegionL Lin) fn_idx% «main_loop6» [gen ^ s, gen ^ P, gen ^ tb] [] := by
    intro s hs hnext
    obtain ⟨st, hst⟩ := hcells s hs
    have hl := pcsStatementCells_length st
    have hk : ∀ k (hk : k < 5), LoadHolds rd (gen ^ (tb + slotCells * s)) k
        ((LeanVM.Guest.Prover.pcsStatementCells st).getD k 0) := fun k hk => by
      rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hk)]
      exact hst k (by rw [hl]; exact hk)
    have h3 := hk 3 (by decide)
    have h4 := hk 4 (by decide)
    rw [pcsStatementCells_zero st (Or.inl rfl)] at h3
    rw [pcsStatementCells_zero st (Or.inr rfl)] at h4
    refine pcsPin_step hP hs ⟨pcsStatementCells_pad st, ?_⟩ (hk 2 (by decide)) h3 h4 (hreg s hs) hnext
    simp [LeanVM.Guest.Prover.pcsStatementCells, LeanVM.Guest.Prover.cellsOfBytes,
      LeanVM.Guest.Prover.cellOfBytes, length_pcsStatementBytes, limb_ofLimbs, List.range_succ]
  have key : ∀ t s, s + 1 + t = P →
      coreProgram.RelIn rd (RegionL Lin) fn_idx% «main_loop6» [gen ^ s, gen ^ P, gen ^ tb] [] := by
    intro t
    induction t with
    | zero => intro s hs; exact step s (by omega) fun h => absurd h (by omega)
    | succ t ih => intro s hs; exact step s (by omega) fun _ => ih (s + 1) (by omega)
  exact fun s hs => key (P - s - 1) s (by omega)

/-- **`main_loop6` within its static bound, placed**, from every slot below the bound. -/
theorem pcsPin_completeAtB (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Lin : Layout} {P tb : ℕ} (hP : P < 2 ^ 34)
    (hcells : ∀ rd, MemL rd Lin → ∀ s < P, ∃ st : LeanPcs.Statement,
      ReadsAt rd (gen ^ (tb + slotCells * s)) (LeanVM.Guest.Prover.pcsStatementCells st))
    (hreg : ∀ s < P, ∀ k < claimCells, RegionL Lin (tb + slotCells * s + k)) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop6» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop6» + fs fn_idx% «main_loop6»)) :
    ∀ s < P, CompleteAtDTB fs cert 23 fn_idx% «main_loop6» Lin [gen ^ s, gen ^ P, gen ^ tb] (Returns [])
      (fun _ => True) (P * iterK fs SK fn_idx% «main_loop6» + fs fn_idx% «main_loop6») := fun s hs =>
  completeAtDTB_of_relIn pcsPin_pure (by simp)
    (fun rd t rets' hn hv hb => by
      have := hT rd t _ rets' hn (loopPre_pow hs (by omega) _) hv hb
      simpa [logG_gen_pow (show P < 2 ^ 64 - 1 by omega)] using this)
    fun rd _ hL => pcsPin_relIn hP (hcells rd hL) hreg s hs

end
end LeanVM.Guest.B1.Main
