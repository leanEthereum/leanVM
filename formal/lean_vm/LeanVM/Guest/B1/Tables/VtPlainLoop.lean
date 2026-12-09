/-
  LeanVM.Guest.B1.Tables.VtPlainLoop

  The table sumcheck's loop reads, but by its token loads, only its records' data words, its rounds' stream words,
  its challenges and its running products.
-/

module

public import LeanVM.Guest.B1.Tables.VtKSpec
public import LeanVM.Guest.B1.Common.PlainKid
import LeanVM.Guest.B1.Tables.Kids.Loop10
import LeanVM.Guest.B1.Tables.VtC.AMain
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Memory.LowDef
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.Ring

/-!
# The loop's plain reads

On round `j`, records at `bR`, challenges at `bK`, products at `bP` and the stream at `c` (record `j`'s second word
the stream's pointer `c·g^(15 + 3j)`), an iteration's loads but its token loads read record `j`'s words `1`, `2`,
record `j + 1`'s words `1`, `2`, the stream's three words, challenge `j` and products `j`, `j + 1` (`l10_plainLoads`,
by the kernel). `vt_loop_readsIn`: so does the loop's re-chosen tree, rounds `0 ..< n` (`vtLoopReg`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec

@[expose] public section

/-- The loop's loads but its token loads: through the record (`8`) at `1, 2, 4, 5`, the stream (`9`) at `0 ..< 3`,
the challenge (`35`) and the products (`38`, `41` at `1`). -/
theorem l10_plainLoads : (B2C.lAtoms (fn% «verify_tables_loop0»).body).all (fun a => match a with
    | .load d p off => guestTk fn_idx% «verify_tables_loop0» d ||
        (p == .n 8 && (off == 1 || off == 2 || off == 4 || off == 5)) || (p == .n 9 && Nat.blt off 3) ||
        (p == .n 35 && off == 0) || (p == .n 38 && off == 0) || (p == .n 41 && off == 1)
    | .hint _ | .frameAddr .. => false
    | _ => true) = true := by decide +kernel

/-- The atoms giving the loop's other pointers are on its spine. -/
theorem l10_ptr_spine' : ∀ a ∈ [Atom.mul (.n 35) (.n 4) (.n 0), .mul (.n 38) (.n 5) (.n 0),
    .mul (.n 41) (.n 5) (.n 0), .load (.n 9) (.n 8) 1], a ∈ Bridge.spine (fn% «verify_tables_loop0»).body := by
  decide +kernel

/-- **An iteration's pointers**: round `j < n`, the record's, the challenge's and the products' from their buffers'
pointers, the stream's read from record `j`. -/
def VtL0V (n : ℕ) (R Kp P cur0 : E) (g : FnId) (σ : Val) : Prop :=
  g = fn_idx% «verify_tables_loop0» ∧ ∃ j < n, σ (.n 8) = R * gen ^ (3 * j) ∧ σ (.n 35) = Kp * gen ^ j ∧
    σ (.n 38) = P * gen ^ j ∧ σ (.n 41) = P * gen ^ j ∧ σ (.n 9) = cur0 * gen ^ (3 * j)

variable {H : VtHonest} {rd : Reader} {R Kp P cur0 : E}

/-- **Every iteration has its values**, the loop from round `j` on, `d + 1` rounds left. -/
theorem l10_everyV (hR : ReadsAt rd R (zcRoundsW (fun _ ↦ 0) H.Sz H.target cur0 H.xsR H.n))
    {tabs : E} :
    ∀ (d j : ℕ) (t : Memory.Tree) {rets : List E}, j + d + 1 = H.n → t.name = fn_idx% «verify_tables_loop0» →
      t.Valid coreProgram rd [gen ^ j, gen ^ H.n, R, tabs, Kp, P] rets → t.Every (VtL0V H.n R Kp P cur0) := by
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j t rets hjd hn' hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    obtain ⟨fn, hf, hp, es, vs, hw, -, hes, hk⟩ := hv
    simp only [Memory.Tree.name] at hn'
    subst hn'
    rw [find_l10, Option.some.injEq] at hf
    subst hf
    rw [l10_fn.1] at hp
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.cons.injEq, and_true] at hp
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hp
    have m := fun a ha => hes (.atom a) (Bridge.spine_on_path _ hw a (l10_ptr_spine a ha))
    have m6 : σ (.n 6) = σ (.n 0) * σ (.n 0) := m (.mul (.n 6) (.n 0) (.n 0)) (by simp)
    have m7 : σ (.n 7) = σ (.n 6) * σ (.n 0) := m (.mul (.n 7) (.n 6) (.n 0)) (by simp)
    have m8 : σ (.n 8) = σ (.n 2) * σ (.n 7) := m (.mul (.n 8) (.n 2) (.n 7)) (by simp)
    have e8 : σ (.n 8) = R * gen ^ (3 * j) := by rw [m8, m7, m6, p2, p0, pow_mul]; ring
    have l9 : LoadHolds rd (σ (.n 8)) 1 (σ (.n 9)) :=
      hes (.atom (.load (.n 9) (.n 8) 1)) (Bridge.spine_on_path _ hw _ (l10_ptr_spine' _ (by simp)))
    have e9 : σ (.n 9) = cur0 * gen ^ (3 * j) := by
      rw [e8] at l9
      have r := zcRoundsW_reads hR j (by omega)
      have l1 := tb_load_of r (k := 1) (by simp [zcRecW_len])
      rw [loadHolds_unique l9 l1]
      simp [zcRecW]
    have m' := fun a ha => hes (.atom a) (Bridge.spine_on_path _ hw a (l10_ptr_spine' a ha))
    have m35 : σ (.n 35) = σ (.n 4) * σ (.n 0) := m' (.mul (.n 35) (.n 4) (.n 0)) (by simp)
    have m38 : σ (.n 38) = σ (.n 5) * σ (.n 0) := m' (.mul (.n 38) (.n 5) (.n 0)) (by simp)
    have m41 : σ (.n 41) = σ (.n 5) * σ (.n 0) := m' (.mul (.n 41) (.n 5) (.n 0)) (by simp)
    have hq : VtL0V H.n R Kp P cur0 fn_idx% «verify_tables_loop0» σ :=
      ⟨rfl, j, by omega, e8, by rw [m35, p4, p0], by rw [m38, p5, p0], by rw [m41, p5, p0], e9⟩
    obtain ⟨-, -, -, -, -, e44, e46⟩ := l10_facts hw hes
    rw [calls_of_walk_flat find_l10 (by rw [l10_fn.2, l10Body_eq]) l10_flat
      (fun s hs => dispOk_of_noDisp (List.all_eq_true.mp l10_noDisp s hs)) _ es vs find_l10 hw, flatCalls,
      filterMap_callSF l10_noDisp, l10_calls] at hk
    simp only [List.map_cons, List.map_nil, mkCall] at hk
    rw [Memory.Tree.every_node]
    refine ⟨hq, ?_⟩
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      rw [Memory.Tree.EveryKids, Memory.Tree.EveryKids]
      refine ⟨?_, trivial⟩
      by_cases h44 : σ (.n 44) = 0
      · simp only [h44, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
        exact Memory.Tree.every_phantom
      · simp only [h44, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
        rw [e46, p0, ← pow_succ, p1, p2, p3, p4, p5] at hkv
        first
          | exact ih (j + 1) k (by omega) hkn hkv
          | exact absurd (by
              rw [e44, p0, p1, ← pow_succ, show j + 1 = H.n by omega]; exact e_add_eq_zero_iff.mpr rfl) h44
    · exact hk.2.2.elim

/-- **The loop's reads**: rounds `j < n`, record `j`'s data words `1, 2, 4, 5` from `bR`, challenge `j` at `bK`,
products `j, j + 1` at `bP`, the stream's words `15 + 3j ..< 18 + 3j` at `c`. -/
def vtLoopReg (n bR bK bP c : ℕ) (i : ℕ) : Prop :=
  ∃ j < n, (∃ off, (off = 1 ∨ off = 2 ∨ off = 4 ∨ off = 5) ∧ i = bR + 3 * j + off) ∨ i = bK + j ∨
    i = bP + j ∨ i = bP + j + 1 ∨ ∃ off < 3, i = c + 15 + 3 * j + off

/-- **An iteration reads in `vtLoopReg`**, its events by kind. -/
theorem l10_node_reads {n bR bK bP c : ℕ} {σ : Val}
    (hq : VtL0V n (ofK (addressOfIndex bR)) (ofK (addressOfIndex bK)) (ofK (addressOfIndex bP))
      (ofK (addressOfIndex c) * gen ^ 15) fn_idx% «verify_tables_loop0» σ)
    (hsh : ∀ e ∈ (Memory.Tree.node fn_idx% «verify_tables_loop0» σ [] []).events coreProgram,
      e.PlainShaped (guestTk fn_idx% «verify_tables_loop0») σ) :
    ∀ e ∈ (Memory.Tree.node fn_idx% «verify_tables_loop0» σ [] []).events coreProgram,
      ∀ A ∈ e.plainAddrs (guestTk fn_idx% «verify_tables_loop0») σ, ∃ i, A = addressOfIndex i ∧
        vtLoopReg n bR bK bP c i := by
  obtain ⟨-, j, hj, h8, h35, h38, h41, h9⟩ := hq
  have hw := walk_flat σ [] l10Pre l10_flat (fun s hs => dispOk_of_noDisp (List.all_eq_true.mp l10_noDisp s hs))
  rw [← l10Body_eq, ← l10_fn.2] at hw
  have hat := path_atoms_all hw l10_plainLoads
  rw [Memory.events_node find_l10 hw]
  intro e he A hA
  have hat' : ∀ a, e = .atom a → _ := fun a ha => hat a (by subst ha; exact he)
  rcases hsh e (by rwa [Memory.events_node find_l10 hw]) A hA with hl | hh | ⟨p, r, rs, hr, -⟩
  · cases e with
    | atom a =>
      cases a with
      | load d p off =>
        have hd : guestTk fn_idx% «verify_tables_loop0» d = false := by
          cases hd' : guestTk fn_idx% «verify_tables_loop0» d
          · rfl
          · simp [Ev.plainAddrs, hd'] at hA
        simp only [Ev.loadAddr?, Option.toList_some, List.mem_singleton] at hl
        subst hl
        have hc := hat' _ rfl
        simp only [hd, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
        rcases hc with ((((⟨rfl, ho⟩ | ⟨rfl, ho⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
        · rw [h8, ofK_addr_mul_gen_pow, Main.addr_ofK]
          exact ⟨_, rfl, j, hj, Or.inl ⟨off, by omega, by ring⟩⟩
        · rw [h9, mul_assoc, ← pow_add, ofK_addr_mul_gen_pow, Main.addr_ofK]
          exact ⟨_, rfl, j, hj, Or.inr (Or.inr (Or.inr (Or.inr ⟨off, ho, by ring⟩)))⟩
        · rw [h35, ofK_addr_mul_gen_pow, Main.addr_ofK]
          exact ⟨_, rfl, j, hj, Or.inr (Or.inl rfl)⟩
        · rw [h38, ofK_addr_mul_gen_pow, Main.addr_ofK]
          exact ⟨_, rfl, j, hj, Or.inr (Or.inr (Or.inl rfl))⟩
        · rw [h41, ofK_addr_mul_gen_pow, Main.addr_ofK]
          exact ⟨_, rfl, j, hj, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      | _ => simp [Ev.loadAddr?] at hl
    | _ => simp [Ev.loadAddr?] at hl
  · cases e with
    | atom a =>
      cases a with
      | hint h => exact absurd (hat' _ rfl) (by simp)
      | _ => simp [Ev.hintAddrs] at hh
    | _ => simp [Ev.hintAddrs] at hh
  · simp only [List.mem_singleton] at hr
    exact absurd (hat' _ hr.symm) (by simp)

/-- **The loop's re-chosen tree reads in `vtLoopReg`**: rounds `0 ..< n`, records at `bR`, challenges at `bK`,
products at `bP`, the stream at `c`. -/
theorem vt_loop_readsIn {ν : FnId → Val → V → E} (hfree : rd.free = true)
    {bR bK bP c : ℕ} (hc0 : cur0 = ofK (addressOfIndex c) * gen ^ 15)
    (hR : ReadsAt rd (ofK (addressOfIndex bR)) (zcRoundsW (fun _ ↦ 0) H.Sz H.target cur0 H.xsR H.n))
    {tabs : E} {t : Memory.Tree} {rets : List E} (hpos : 0 < H.n)
    (hname : t.name = fn_idx% «verify_tables_loop0»)
    (hv : t.Valid coreProgram rd [gen ^ 0, gen ^ H.n, ofK (addressOfIndex bR), tabs, ofK (addressOfIndex bK),
      ofK (addressOfIndex bP)] rets) :
    ∀ A ∈ (t.reout vtU ν).plainAddrs coreProgram guestTk, ∃ i, A = addressOfIndex i ∧
      vtLoopReg H.n bR bK bP c i := by
  subst hc0
  have hE := l10_everyV (H := H) (Kp := ofK (addressOfIndex bK)) (P := ofK (addressOfIndex bP)) hR (H.n - 1) 0 t
    (by omega) hname hv
  have hE' : (t.reout vtU ν).Every (VtL0V H.n (ofK (addressOfIndex bR)) (ofK (addressOfIndex bK))
      (ofK (addressOfIndex bP)) (ofK (addressOfIndex c) * gen ^ 15)) :=
    every_reout t hE fun g σ ⟨hg, j, hj, h8, h35, h38, h41, h9⟩ => by
      subst hg
      have hk : ∀ v ∈ [V.n 8, .n 35, .n 38, .n 41, .n 9],
          reoutVal vtU ν fn_idx% «verify_tables_loop0» σ v = σ v := fun v hv =>
        reoutVal_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp [vtU, vtL0U])
      exact ⟨rfl, j, hj, by rw [hk _ (by simp), h8], by rw [hk _ (by simp), h35], by rw [hk _ (by simp), h38],
        by rw [hk _ (by simp), h41], by rw [hk _ (by simp), h9]⟩
  have hv' := valid_reout (ν := ν) vtU_outOnly hfree t hv
  exact readsIn_of_every _ ((hE'.and (plainShapedAll guestTk rd _ _ _ hv')).mono fun f _ h => by
    obtain ⟨hq, hs⟩ := h
    have hf := hq.1
    subst hf
    exact l10_node_reads hq hs)

end

end LeanVM.Guest.B1.Tables
