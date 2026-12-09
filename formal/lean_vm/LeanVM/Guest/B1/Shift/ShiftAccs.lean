/-
  LeanVM.Guest.B1.Shift.ShiftAccs

  `verify_shift`'s honest tree, re-chosen, owns its token accesses: its round records' chain.
-/

module

public import LeanVM.Guest.B1.Shift.ShiftKSpec
public import LeanVM.Guest.B1.Common.ChainAccs
public import LeanVM.Guest.B1.Common.StaticAccs
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Tables.FlatAt
import LeanVM.Guest.B1.Whir.Finish
import LeanVM.Parameters.Generator
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.KernelLit
import LeanVM.Guest.Bridge.Pair

/-!
# `verify_shift`'s token accesses

`verify_shift` stores its chain's last token into round record `0`, its rounds' `shift_round`s each read record `i`
and store record `i + 1` (`opening_tail_round` loads no token), and it reads record `τ`: its accesses are the chain
of its records `recCell R (6i)` (`vsh_accs`, `chainAccs`). Those cells are distinct and lie in its records' `HeapBuf`,
so the re-chosen honest tree owns its accesses (`vsh_tokOwn`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Tables (recCell recCell_gen_pow)

@[expose] public section

/-! ## The functions' static accesses -/

theorem atoms_flEvs (σ : Val) : ∀ l : List Atom, (l.map Stmt.atom).flatMap (flEvs σ) = l.map Ev.atom
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.flatMap_cons, atoms_flEvs σ l]; rfl

theorem otr_sFlat : (otrList.map Stmt.atom).all sFlat = true := by decide +kernel

theorem otr_sItems : sItems (guestTk fn_idx% «opening_tail_round»)
    ((fn% «opening_tail_round»).params.filter (guestTk fn_idx% «opening_tail_round»)) (otrList.map Stmt.atom) = [] := by
  decide +kernel

/-- **`opening_tail_round` loads no token.** -/
theorem otr_accs (σ : Val) (bufs : List ℕ) (kids : List Memory.Tree) :
    (Memory.Tree.node fn_idx% «opening_tail_round» σ bufs kids).accs coreProgram guestTk = [] := by
  rw [accs_node find_opening_tail_round (otr_walk σ), ← atoms_flEvs σ, evAccs_flat _ _ _ otr_sFlat, otr_sItems]
  rfl

theorem sr_sFlat : srPre.all sFlat = true := by decide +kernel

theorem sr_sItems : sItems (guestTk fn_idx% «shift_round»)
    ((fn% «shift_round»).params.filter (guestTk fn_idx% «shift_round»)) srPre =
      [.ld false (.n 5) (.n 0) 0, .kid, .ld true (.n 8) (.n 0) 6] := by decide +kernel

theorem vl_sFlat : vlPre.all sFlat = true := by decide +kernel

theorem vl_sItems : sItems (guestTk fn_idx% «verify_shift_loop0»)
    ((fn% «verify_shift_loop0»).params.filter (guestTk fn_idx% «verify_shift_loop0»)) vlPre = [.kid, .kid] := by
  decide +kernel

theorem vsh_sFlat : vshPre.all sFlat = true := by decide +kernel

theorem vsh_sItems : sItems (guestTk fn_idx% «verify_shift»)
    ((fn% «verify_shift»).params.filter (guestTk fn_idx% «verify_shift»)) vshPre =
      [.ld true (.n 32) (.n 440) 0, .kid, .ld false (.n 592) (.n 450) 0] := by decide +kernel

theorem vsh_sAllocs : sAllocs vshPre = [.n 8, .n 440] := by decide +kernel

/-! ## The rounds -/

section Rounds

variable {rd : Reader} {U : FnId → List V} {ν : FnId → Val → V → E}

/-- **Round `j`'s `shift_round` reads record `j` and stores record `j + 1`.** -/
theorem sr_accs (hUs : U fn_idx% «shift_round» = []) {R c rho tabs : E} {j : ℕ} {k : Memory.Tree} {rets : List E}
    (hn : k.name = fn_idx% «shift_round»)
    (hk : k.Valid coreProgram rd [R * gen ^ (6 * j), c, rho, gen ^ j, tabs] rets) :
    (k.reout U ν).accs coreProgram guestTk = [(false, recCell R (6 * j)), (true, recCell R (6 * j + 6))] := by
  cases k with
  | phantom => exact hk.elim
  | node f σ bufs kids =>
    simp only [Memory.Tree.name] at hn
    subst hn
    obtain ⟨fn, hf, hp, es, vs, hw, -, -, hkv⟩ := hk
    rw [find_sr, Option.some.injEq] at hf
    subst hf
    have hσ : reoutVal U ν fn_idx% «shift_round» σ = σ := funext fun v => reoutVal_eq (by simp [hUs])
    rw [sr_params] at hp
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨p0, -, -, -, -⟩ := hp
    have hdo : ∀ s ∈ srPre, DispOk σ s := fun s hs => Tables.dispOk_of_noDisp (List.all_eq_true.mp sr_noDisp s hs)
    have hwf := walk_flat σ [] srPre sr_flat hdo
    rw [← sr_body] at hwf
    have hcs : calls es = [⟨fn_idx% «opening_tail_round», [.n 5, .n 6, .n 7, .n 4], [.n 8, .n 9, .n 10, .n 11],
        true⟩] := by
      rw [calls_of_walk_flat find_sr sr_body sr_flat hdo _ es vs find_sr hw, flatCalls,
        Tables.filterMap_callSF sr_noDisp, sr_calls]
      rfl
    rw [hcs] at hkv
    obtain _ | ⟨k0, _ | ⟨k1, ks⟩⟩ := kids
    · exact hkv.elim
    · obtain ⟨hkn, hkv0, -⟩ := hkv
      simp only [↓reduceIte] at hkv0
      cases k0 with
      | phantom => exact hkv0.elim
      | node g σ0 b0 ks0 =>
        simp only [Memory.Tree.name] at hkn
        subst hkn
        rw [reout_node', hσ, accs_node find_sr hwf, evAccs_flat _ _ _ sr_sFlat, sr_sItems, reoutKids_eq_map,
          List.map_cons, List.map_nil, reout_node', accsKids_cons, otr_accs]
        simp only [realize, List.nil_append, ldAddr, p0, recCell_gen_pow, Nat.add_zero]
    · exact hkv.2.2.elim

/-- **The rounds' loop from round `j` on**, `d + 1` rounds left: each round reads its record and stores the next. -/
theorem vl_accs (hUl : U fn_idx% «verify_shift_loop0» = []) (hUs : U fn_idx% «shift_round» = []) {τ : ℕ}
    (hτ : τ < 2 ^ 64 - 1) {R chi rho tabs : E} :
    ∀ (d j : ℕ) (t : Memory.Tree) {rets : List E}, j + d + 1 = τ → t.name = fn_idx% «verify_shift_loop0» →
      t.Valid coreProgram rd [gen ^ j, gen ^ τ, R, chi, rho, tabs] rets →
      (t.reout U ν).accs coreProgram guestTk = rndAccs (fun i => recCell R (6 * i)) j (d + 1) := by
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j t rets hjd hn' hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    simp only [Memory.Tree.name] at hn'
    subst hn'
    obtain ⟨fn, hf, hp, es, vs, hw, -, hes, hkv⟩ := hv
    rw [find_vl, Option.some.injEq] at hf
    subst hf
    have hσ : reoutVal U ν fn_idx% «verify_shift_loop0» σ = σ := funext fun v => reoutVal_eq (by simp [hUl])
    rw [vl_params] at hp
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.cons.injEq, and_true] at hp
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hp
    have hdo : ∀ s ∈ vlPre, DispOk σ s := fun s hs => Tables.dispOk_of_noDisp (List.all_eq_true.mp vl_noDisp s hs)
    have hwf := walk_flat σ [] vlPre vl_flat hdo
    rw [← vl_body] at hwf
    have hcs : calls es = [⟨fn_idx% «shift_round», [.n 9, .n 11, .n 4, .n 0, .n 5], [], true⟩,
        ⟨fn_idx% «verify_shift_loop0», [.n 16, .n 1, .n 2, .n 3, .n 4, .n 5], [], decide (σ (.n 14) ≠ 0)⟩] := by
      rw [calls_of_walk_flat find_vl vl_body vl_flat hdo _ es vs find_vl hw, flatCalls,
        Tables.filterMap_callSF vl_noDisp, vl_calls]
      rfl
    have A : ∀ a ∈ vlAtoms, a.Holds rd σ := fun a ha => hes (.atom a) (Bridge.spine_on_path _ hw a (vl_spine a ha))
    have m6 : σ (.n 6) = σ (.n 0) * σ (.n 0) := A (.mul (.n 6) (.n 0) (.n 0)) (by simp [vlAtoms])
    have m7 : σ (.n 7) = σ (.n 6) * σ (.n 0) := A (.mul (.n 7) (.n 6) (.n 0)) (by simp [vlAtoms])
    have m8 : σ (.n 8) = σ (.n 7) * σ (.n 7) := A (.mul (.n 8) (.n 7) (.n 7)) (by simp [vlAtoms])
    have m9 : σ (.n 9) = σ (.n 2) * σ (.n 8) := A (.mul (.n 9) (.n 2) (.n 8)) (by simp [vlAtoms])
    have c12 : σ (.n 12) = word 2 0 := A (.const (.n 12) (word 2 0)) (by simp [vlAtoms])
    have m13 : σ (.n 13) = σ (.n 0) * σ (.n 12) := A (.mul (.n 13) (.n 0) (.n 12)) (by simp [vlAtoms])
    have a14 : σ (.n 14) = σ (.n 13) + σ (.n 1) := A (.add (.n 14) (.n 13) (.n 1)) (by simp [vlAtoms])
    have c15 : σ (.n 15) = word 2 0 := A (.const (.n 15) (word 2 0)) (by simp [vlAtoms])
    have m16 : σ (.n 16) = σ (.n 0) * σ (.n 15) := A (.mul (.n 16) (.n 0) (.n 15)) (by simp [vlAtoms])
    have e9 : σ (.n 9) = R * gen ^ (6 * j) := by rw [m9, m8, m7, m6, p2, p0]; ring
    have e16 : σ (.n 16) = gen ^ (j + 1) := by rw [m16, c15, B1.word_gen, p0, pow_succ]
    have e14 : σ (.n 14) = gen ^ (j + 1) + gen ^ τ := by rw [a14, m13, c12, B1.word_gen, p0, p1, pow_succ]
    rw [hcs] at hkv
    obtain _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, ks⟩⟩⟩ := kids
    · exact hkv.elim
    · exact hkv.2.2.elim
    · obtain ⟨hkn0, hkv0, hkn1, hkv1, -⟩ := hkv
      simp only [↓reduceIte, List.map_cons, List.map_nil, e9, p4, p0, p5] at hkv0
      have h0 := sr_accs (ν := ν) hUs hkn0 hkv0
      rw [reout_node', hσ, accs_node find_vl hwf, evAccs_flat _ _ _ vl_sFlat, vl_sItems, reoutKids_eq_map,
        List.map_cons, List.map_cons, List.map_nil, accsKids_cons, accsKids_cons, h0, rndAccs_succ,
        show 6 * j + 6 = 6 * (j + 1) by ring]
      simp only [realize, List.cons_append, List.nil_append, List.append_nil]
      congr 2
      by_cases ht : σ (.n 14) = 0
      · simp only [ht, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv1
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv1
        rw [reout_phantom, accs_phantom]
        first
          | rfl
          | (exfalso; rw [e14] at ht
             have := gen_pow_inj (by omega) (by omega) (e_add_eq_zero_iff.mp ht); omega)
      · simp only [ht, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil, e16, p1,
          p2, p3, p4, p5] at hkv1
        first
          | exact ih (j + 1) k1 (by omega) hkn1 hkv1
          | exact absurd (by rw [e14, show j + 1 = τ by omega]; exact e_add_eq_zero_iff.mpr rfl) ht
    · exact hkv.2.2.2.2.elim

end Rounds

/-! ## `verify_shift` -/

/-- **`verify_shift`'s re-chosen honest tree accesses its records' chain**: it stores record `0`, its rounds read
and store, and it reads record `τ`. -/
theorem vsh_accs {rd : Reader} {ν : FnId → Val → V → E} {τ : ℕ} (h0 : 0 < τ) (h28 : τ ≤ 28)
    {R cur rho tok chi wd ow tb : E}
    {σ : Val} {bufs : List ℕ} {ks : List Memory.Tree} {rets : List E}
    (hv : (Memory.Tree.node fn_idx% «verify_shift» σ bufs ks).Valid coreProgram rd
      [tok, cur, gen ^ τ, chi, wd, rho, ow, tb] rets) (h440 : σ (.n 440) = R) :
    ((Memory.Tree.node fn_idx% «verify_shift» σ bufs ks).reout vshU ν).accs coreProgram guestTk =
      chainAccs (fun i => recCell R (6 * i)) τ := by
  obtain ⟨fn, hf, hp, es, vs, hw, -, hes, hkv⟩ := hv
  rw [vsh_find, Option.some.injEq] at hf
  subst hf
  rw [vsh_params'] at hp
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true] at hp
  obtain ⟨-, -, p2, -, -, -, -, -⟩ := hp
  have A : ∀ a ∈ vshAtoms, a.Holds rd σ := fun a ha => hes (.atom a) (Bridge.spine_on_path _ hw a (vsh_spine a ha))
  have c444 : σ (.n 444) = word 1 0 := A (.const (.n 444) (word 1 0)) (by simp [vshAtoms])
  have a445 : σ (.n 445) = σ (.n 444) + σ (.n 2) := A (.add (.n 445) (.n 444) (.n 2)) (by simp [vshAtoms])
  have c446 : σ (.n 446) = word 1 0 := A (.const (.n 446) (word 1 0)) (by simp [vshAtoms])
  have m447 : σ (.n 447) = σ (.n 2) * σ (.n 2) := A (.mul (.n 447) (.n 2) (.n 2)) (by simp [vshAtoms])
  have m448 : σ (.n 448) = σ (.n 447) * σ (.n 2) := A (.mul (.n 448) (.n 447) (.n 2)) (by simp [vshAtoms])
  have m449 : σ (.n 449) = σ (.n 448) * σ (.n 448) := A (.mul (.n 449) (.n 448) (.n 448)) (by simp [vshAtoms])
  have m450 : σ (.n 450) = σ (.n 440) * σ (.n 449) := A (.mul (.n 450) (.n 440) (.n 449)) (by simp [vshAtoms])
  have e450 : σ (.n 450) = R * gen ^ (6 * τ) := by rw [m450, m449, m448, m447, p2, h440]; ring
  have e445 : σ (.n 445) ≠ 0 := by
    rw [a445, c444, word_one, p2]
    intro h
    have := gen_pow_inj (a := 0) (b := τ) (by omega) (by omega) (by rw [pow_zero]; exact e_add_eq_zero_iff.mp h)
    omega
  have keep : ∀ v, v ∉ vshD → reoutVal vshU ν fn_idx% «verify_shift» σ v = σ v :=
    fun v hv => reoutVal_eq (by simpa [vshU] using hv)
  have hwf' := walk_flat (reoutVal vshU ν fn_idx% «verify_shift» σ) [.n 592, .n 595, .n 596, .n 599] vshPre
    vsh_flat (vsh_dispOk _)
  rw [← vsh_body'] at hwf'
  have hcs : calls es = [⟨fn_idx% «verify_shift_loop0», [.n 446, .n 2, .n 440, .n 3, .n 5, .n 7], [],
      decide (σ (.n 445) ≠ 0)⟩] := by
    rw [calls_of_walk_flat vsh_find vsh_body' vsh_flat (vsh_dispOk σ) _ es vs vsh_find hw, flatCalls,
      Tables.filterMap_callSF vsh_noDisp, vsh_calls]
    rfl
  rw [hcs] at hkv
  obtain _ | ⟨k0, _ | ⟨k1, ks⟩⟩ := ks
  · exact hkv.elim
  · obtain ⟨hkn, hkv0, -⟩ := hkv
    simp only [e445, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv0
    rw [c446, word_one, p2, h440, ← pow_zero gen] at hkv0
    have hl := vl_accs (U := vshU) (ν := ν) (by simp [vshU]) (by simp [vshU]) (τ := τ) (by omega) (τ - 1) 0 k0
      (by omega) hkn hkv0
    rw [show τ - 1 + 1 = τ by omega] at hl
    rw [reout_node', accs_node vsh_find hwf', evAccs_flat _ _ _ vsh_sFlat, vsh_sItems, reoutKids_eq_map,
      List.map_cons, List.map_nil, accsKids_cons, hl]
    simp only [realize, ldAddr, keep (.n 440) (by decide), keep (.n 450) (by decide), h440, e450, chainAccs,
      recCell_gen_pow, Nat.add_zero]
    rfl
  · exact hkv.2.2.elim

/-- **`verify_shift`'s re-chosen honest tree owns its accesses**: its records' chain, at distinct cells of its
records' `HeapBuf`. -/
theorem vsh_tokOwn {rd : Reader} {ν : FnId → Val → V → E} {τ : ℕ} (h0 : 0 < τ) (h28 : τ ≤ 28) {eR : ℕ}
    {cur rho tok chi wd ow tb : E} {σ : Val} {ks : List Memory.Tree} {rets : List E}
    (hv : (Memory.Tree.node fn_idx% «verify_shift» σ (vshSizes τ) ks).Valid coreProgram rd
      [tok, cur, gen ^ τ, chi, wd, rho, ow, tb] rets) (h440 : σ (.n 440) = ofK (addressOfIndex eR)) :
    ((Memory.Tree.node fn_idx% «verify_shift» σ (vshSizes τ) ks).reout vshU ν).TokOwn coreProgram guestTk := by
  set R := ofK (addressOfIndex eR) with hR
  have hR0 : R.limb 0 ≠ 0 := by rw [hR, limb_ofK]; exact pow_ne_zero _ g_ne_zero
  have hinj : ∀ i ≤ τ, ∀ i' ≤ τ, recCell R (6 * i) = recCell R (6 * i') → i = i' := fun i hi i' hi' e => by
    have e' := mul_left_cancel₀ hR0 e
    have := gpow_injOn (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega) e'
    omega
  have hacc := vsh_accs (ν := ν) h0 h28 hv h440
  obtain ⟨fn, hf, -, es, vs, hw, -, -, -⟩ := hv
  rw [vsh_find, Option.some.injEq] at hf
  subst hf
  have hwf' := walk_flat (reoutVal vshU ν fn_idx% «verify_shift» σ) [.n 592, .n 595, .n 596, .n 599] vshPre
    vsh_flat (vsh_dispOk _)
  rw [← vsh_body'] at hwf'
  have k440 : reoutVal vshU ν fn_idx% «verify_shift» σ (.n 440) = σ (.n 440) := reoutVal_eq (by simp [vshU, vshD])
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · rw [hacc] at hx
    obtain ⟨i, hi, e⟩ := chainAccs_addr hx
    rw [e, reout_node', bufAddrs_node]
    left
    refine ⟨(.n 440, 6 * (τ + 1)), ?_, 6 * i, by omega, ?_⟩
    · rw [LeanVM.Guest.Memory.events_node vsh_find hwf', allocDsts_flat vsh_sFlat, vsh_sAllocs]
      simp [vshSizes]
    · rw [k440, h440]
      rfl
  · rw [hacc]; exact (chainAccs_ok hinj).1
  · rw [hacc]; exact (chainAccs_ok hinj).2

end
end LeanVM.Guest.B1
