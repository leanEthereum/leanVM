/-
  LeanVM.Guest.CoreMode.Fn.verify_keccak.Cur

  `verify_keccak`'s returned cursor, from its relation: `cursor·tau_g^36·g^1159`, so `36(h - 3) + 1267` words past its
  cursor at `tau_g = g^h` (`vk_retCur`), from each `keccak_layer` call's `cursor·step_g^48·rem_g^3·g^96`
  (`klRel_cur`) and `keccak_plain_rounds`' `cursor·g^(3n)` (`plain60_cur`, `plain41_cur`).
-/

module

public import LeanVM.Guest.CoreMode.Fn.keccak_layer.SoundA
public import LeanVM.Guest.B1.Whir.Flat
public import LeanVM.Guest.B1.KeccakGkr.VkHolds
public import LeanVM.Guest.B1.KeccakGkr.Plain
public meta import LeanVM.Guest.CoreRef

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.B1.VerifySub
open LeanVM.Guest.Value (gen_pow_eq_ofK)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-! ## Flat bodies, by their atoms and calls -/

/-- A block's last statement's words, when it is a `ret`. -/
def retOf (ss : List Stmt) : Option (List V) :=
  ss.getLast?.bind fun
    | .ret vs => some vs
    | _ => none

/-- A block's atoms. -/
def atomsOf (ss : List Stmt) : List Atom :=
  ss.filterMap fun
    | .atom a => some a
    | _ => none

/-- A block's calls. -/
def callsOf (ss : List Stmt) : List (String × List V × List V) :=
  ss.filterMap fun
    | .call f args rets => some (f, args, rets)
    | _ => none

end

public section

/-- **A flat block ending in a `ret`** holds: every statement before it, and the returns are its words. -/
theorem flat_ret {C : CallRel} {rd : Reader} {σ : Val} {ss : List Stmt} {vs : List V} {kret : List E → Prop}
    (hl : retOf ss = some vs) (hf : ss.dropLast.all B1.Whir.Stmt.flat = true)
    (h : Stmt.HoldsList C rd σ ss False kret) : B1.Whir.AllOk C rd σ ss.dropLast ∧ kret (vs.map σ) := by
  have e : ss = ss.dropLast ++ [.ret vs] := by
    unfold retOf at hl
    cases hg : ss.getLast? with
    | none => rw [hg] at hl; cases hl
    | some s =>
      rw [hg] at hl
      cases s <;> simp only [Option.bind_some, reduceCtorEq] at hl
      cases hl
      exact (List.dropLast_append_getLast? _ hg).symm
  rw [e] at h
  exact (B1.Whir.holdsList_flat_ret _ hf vs kret).1 h

theorem atom_of {C : CallRel} {rd : Reader} {σ : Val} {ss : List Stmt} (h : B1.Whir.AllOk C rd σ ss) {a : Atom}
    (ha : a ∈ atomsOf ss) : a.Holds rd σ := by
  obtain ⟨s, hs, e⟩ := List.mem_filterMap.mp ha
  cases s <;> simp at e
  subst e
  exact h _ hs

theorem call_of {C : CallRel} {rd : Reader} {σ : Val} {ss : List Stmt} (h : B1.Whir.AllOk C rd σ ss) {f : String}
    {args rets : List V} (hc : (f, args, rets) ∈ callsOf ss) : C f (args.map σ) (rets.map σ) := by
  obtain ⟨s, hs, e⟩ := List.mem_filterMap.mp hc
  cases s <;> simp at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact h _ hs

/-! ## `keccak_layer` -/

set_option maxHeartbeats 4000000 in
/-- **`keccak_layer`'s dispatches' cursor** on a run of its body: the dispatch on `rem_g` returns
`cursor·step_g^48·rem_g^3·g^48` (`packT_holds`, `lrCall_cur`; `kl_retCur`'s argument). -/
theorem klBody_cur {rd : Reader} {σ : Val} {first : ℕ} (hf : first < 2) {next : Prop} {kret : List E → Prop}
    (hb : Stmt.HoldsList (coreProgram.Rel rd) rd σ (layerT first) next kret) :
    σ (.n (preOff first + 803)) = σ (.n 7) * σ (.n 9) ^ 48 * σ (.n 10) ^ 3 * gen ^ 48 := by
  rw [layerT] at hb
  rw [holdsList_append, holdsList_append, holdsList_append, holdsList_append, holdsList_append,
    holdsList_append, holdsList_append, holdsList_append] at hb
  replace hb := ((holdsList_atoms (allAtoms_of_all (by interval_cases first <;> decide +kernel)) _ _).1 hb).2
  replace hb := ((holdsList_atoms (allAtoms_of_all (rmfeBlock_atoms _)) _ _).1 hb).2
  replace hb := ((holdsList_atoms (allAtoms_of_all (by interval_cases first <;> decide +kernel)) _ _).1 hb).2
  obtain ⟨-, ⟨j1, hj1, hsg, hc1⟩, ⟨j2, hj2, hrg, hc2⟩, -, -⟩ := packT_holds hb
  generalize preOff first = o at hc1 hc2 ⊢
  have hn1 : stepNames.getD j1 "" = lrNames.getD (16 * j1) "" := by interval_cases j1 <;> rfl
  have hn2 : remNames.getD j2 "" = lrNames.getD j2 "" := by interval_cases j2 <;> rfl
  rw [hn1] at hc1
  have e1 := lrCall_cur (by omega) hc1
  rw [hn2] at hc2
  have e2 := lrCall_cur (by omega) hc2
  simp only [cap5, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getD_cons_succ,
    List.getD_cons_zero] at e1
  rw [List.getD_append _ _ _ _ (by simp), show (List.range 7).map (fun k ↦ σ (.n (o + 785 + k))) =
    [σ (.n (o + 785 + 0)), σ (.n (o + 785 + 1)), σ (.n (o + 785 + 2)), σ (.n (o + 785 + 3)), σ (.n (o + 785 + 4)),
      σ (.n (o + 785 + 5)), σ (.n (o + 785 + 6))] from rfl] at e2
  simp only [List.getD_cons_succ, List.getD_cons_zero] at e2
  rw [show o + 785 + 5 = o + 790 by omega] at e1 e2
  rw [show o + 798 + 5 = o + 803 by omega] at e2
  have hs : σ (.n 9) ^ 48 = gen ^ (3 * (16 * j1)) := by rw [hsg, ← pow_mul]; ring_nf
  have hr : σ (.n 10) ^ 3 = gen ^ (3 * j2) := by rw [hrg, ← pow_mul]; ring_nf
  rw [e2, e1, hs, hr]; ring

theorem word_g48 : word 281474976710656 0 = gen ^ 48 := by
  rw [show (281474976710656 : ℕ) = 2 ^ 48 by norm_num]; exact word_two_pow (by norm_num)

theorem word_g2 : word 4 0 = gen ^ 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact word_two_pow (by norm_num)

/-- **A `keccak_layer` call's returned cursor**: its cursor argument times `step_g^48·rem_g^3·g^96` (arguments
`7`, `9`, `10`). -/
theorem klRel_cur {rd : Reader} {first : ℕ} (hf : first < 2) {args rets : List E}
    (h : coreProgram.Rel rd (layerName first) args rets) :
    rets.getD 5 0 = args.getD 7 0 * args.getD 9 0 ^ 48 * args.getD 10 0 ^ 3 * gen ^ 96 := by
  interval_cases first
  · obtain ⟨σ, hpar, hb⟩ := (rel_iff_sem find_layer265 args rets).mp h
    rw [show (fn% «keccak_layer__L0»).params = [.n 0, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7, .n 8, .n 9, .n 10,
      .n 11, .n 12, .n 13, .n 14] from rfl] at hpar
    subst hpar
    have hc : σ (.n 803) = σ (.n 7) * σ (.n 9) ^ 48 * σ (.n 10) ^ 3 * gen ^ 48 :=
      klBody_cur (first := 0) (by decide) (by rw [← layer_body265]; exact hb)
    obtain ⟨hok, rfl⟩ := flat_ret (vs := [.n 2988, .n 2989, .n 2990, .n 2991, .n 2992, .n 2995])
      (by decide +kernel) (by decide +kernel) hb
    have a1 := atom_of hok (a := .const (.n 2993) (word 281474976710656 0)) (by decide +kernel)
    have a2 := atom_of hok (a := .mul (.n 2994) (.n 803) (.n 2993)) (by decide +kernel)
    have a3 := atom_of hok (a := .copy (.n 2995) (.n 2994)) (by decide +kernel)
    simp only [Atom.Holds] at a1 a2 a3
    simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero]
    rw [a3, a2, a1, word_g48, hc]
    ring
  · obtain ⟨σ, hpar, hb⟩ := (rel_iff_sem find_layer264 args rets).mp h
    rw [show (fn% «keccak_layer__L1»).params = [.n 0, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7, .n 8, .n 9, .n 10,
      .n 11, .n 12, .n 13, .n 14] from rfl] at hpar
    subst hpar
    have hc : σ (.n 823) = σ (.n 7) * σ (.n 9) ^ 48 * σ (.n 10) ^ 3 * gen ^ 48 :=
      klBody_cur (first := 1) (by decide) (by rw [← layer_body264]; exact hb)
    obtain ⟨hok, rfl⟩ := flat_ret (vs := [.n 2659, .n 2660, .n 2661, .n 2662, .n 2663, .n 2666])
      (by decide +kernel) (by decide +kernel) hb
    have a1 := atom_of hok (a := .const (.n 2664) (word 281474976710656 0)) (by decide +kernel)
    have a2 := atom_of hok (a := .mul (.n 2665) (.n 823) (.n 2664)) (by decide +kernel)
    have a3 := atom_of hok (a := .copy (.n 2666) (.n 2665)) (by decide +kernel)
    simp only [Atom.Holds] at a1 a2 a3
    simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero]
    rw [a3, a2, a1, word_g48, hc]
    ring

/-! ## `verify_keccak` -/

theorem find_vkC : coreProgram.find? "verify_keccak" = some fn% «verify_keccak» := B1.VerifySub.find_vk

set_option maxHeartbeats 8000000 in
/-- **`verify_keccak`'s returned cursor** (return `5`): its cursor argument (`5`) times `tau_g^36·g^1159` (`tau_g`
argument `6`), as `·g^108` on both sides. -/
theorem vk_retCur {rd : Reader} {args rets : List E} (h : coreProgram.Rel rd "verify_keccak" args rets) :
    rets.getD 5 0 * gen ^ 108 = args.getD 5 0 * args.getD 6 0 ^ 36 * gen ^ 1267 := by
  obtain ⟨σ, hpar, hb⟩ := (rel_iff_sem find_vkC args rets).mp h
  rw [show (fn% «verify_keccak»).params = [.n 0, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7, .n 8, .n 9, .n 10,
    .n 11] from rfl] at hpar
  subst hpar
  obtain ⟨hok, rfl⟩ := flat_ret (vs := [.n 3426, .n 3427, .n 3428, .n 3429, .n 3430, .n 3433, .n 3434])
    (by decide +kernel) (by decide +kernel) hb
  have a17 := atom_of hok (a := .const (.n 17) (word 8070450532247928836 0)) (by decide +kernel)
  have a18 := atom_of hok (a := .mul (.n 18) (.n 6) (.n 17)) (by decide +kernel)
  have a49 := atom_of hok (a := .mul (.n 49) (.n 29) (.n 29)) (by decide +kernel)
  have a50 := atom_of hok (a := .mul (.n 50) (.n 49) (.n 49)) (by decide +kernel)
  have a51 := atom_of hok (a := .mul (.n 51) (.n 50) (.n 50)) (by decide +kernel)
  have a52 := atom_of hok (a := .mul (.n 52) (.n 51) (.n 51)) (by decide +kernel)
  have a53 := atom_of hok (a := .mul (.n 53) (.n 52) (.n 48)) (by decide +kernel)
  have a54 := atom_of hok (a := .const (.n 54) (word 2 0)) (by decide +kernel)
  have a55 := atom_of hok (a := .mul (.n 55) (.n 18) (.n 54)) (by decide +kernel)
  have a5355 := atom_of hok (a := .assertEq (.n 53) (.n 55)) (by decide +kernel)
  have a539 := atom_of hok (a := .const (.n 539) (word 4 0)) (by decide +kernel)
  have a540 := atom_of hok (a := .mul (.n 540) (.n 5) (.n 539)) (by decide +kernel)
  have a1260 := atom_of hok (a := .const (.n 1260) (word 2 0)) (by decide +kernel)
  have a1261 := atom_of hok (a := .mul (.n 1261) (.n 991) (.n 1260)) (by decide +kernel)
  have a3431 := atom_of hok (a := .const (.n 3431) (word 27 0)) (by decide +kernel)
  have a3432 := atom_of hok (a := .mul (.n 3432) (.n 1400) (.n 3431)) (by decide +kernel)
  have a3433 := atom_of hok (a := .copy (.n 3433) (.n 3432)) (by decide +kernel)
  simp only [Atom.Holds] at a17 a18 a49 a50 a51 a52 a53 a54 a55 a5355 a539 a540 a1260 a1261 a3431 a3432 a3433
  -- `step_g^16·rem_g·g^3 = tau_g`, so a layer's `step_g^48·rem_g^3·g^9 = tau_g^3`
  have e1 : σ (.n 29) ^ 16 * σ (.n 48) = σ (.n 6) * σ (.n 17) * gen := by
    calc σ (.n 29) ^ 16 * σ (.n 48) = σ (.n 53) := by rw [a53, a52, a51, a50, a49]; ring
      _ = σ (.n 55) := eq_of_add_eq_zero' a5355
      _ = _ := by rw [a55, a18, a54, word_gen]
  have hA : σ (.n 29) ^ 48 * σ (.n 48) ^ 3 * gen ^ 9 = σ (.n 6) ^ 3 := by
    calc σ (.n 29) ^ 48 * σ (.n 48) ^ 3 * gen ^ 9 = (σ (.n 29) ^ 16 * σ (.n 48)) ^ 3 * gen ^ 9 := by ring
      _ = (σ (.n 6) * (σ (.n 17) * gen ^ 4)) ^ 3 := by rw [e1]; ring
      _ = σ (.n 6) ^ 3 := by rw [a17, word_ginv4_mul]; ring
  -- the calls, in order
  have c0 := klRel_cur (first := 1) (by decide)
    (call_of hok (f := "keccak_layer__L1")
      (args := [.n 215, .n 216, .n 217, .n 218, .n 219, .n 221, .n 222, .n 540, .n 542, .n 29, .n 48, .n 223, .n 544, .n 538, .n 11])
      (rets := [.n 545, .n 546, .n 547, .n 548, .n 549, .n 550]) (by decide +kernel))
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at c0
  have c1 := klRel_cur (first := 0) (by decide)
    (call_of hok (f := "keccak_layer__L0")
      (args := [.n 545, .n 546, .n 547, .n 548, .n 549, .n 572, .n 573, .n 550, .n 575, .n 29, .n 48, .n 577, .n 579, .n 571, .n 11])
      (rets := [.n 580, .n 581, .n 582, .n 583, .n 584, .n 585]) (by decide +kernel))
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at c1
  have c2 := klRel_cur (first := 0) (by decide)
    (call_of hok (f := "keccak_layer__L0")
      (args := [.n 580, .n 581, .n 582, .n 583, .n 584, .n 606, .n 607, .n 585, .n 609, .n 29, .n 48, .n 611, .n 613, .n 605, .n 11])
      (rets := [.n 614, .n 615, .n 616, .n 617, .n 618, .n 619]) (by decide +kernel))
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at c2
  have c3 := klRel_cur (first := 0) (by decide)
    (call_of hok (f := "keccak_layer__L0")
      (args := [.n 614, .n 615, .n 616, .n 617, .n 618, .n 649, .n 650, .n 619, .n 652, .n 29, .n 48, .n 654, .n 656, .n 648, .n 11])
      (rets := [.n 657, .n 658, .n 659, .n 660, .n 661, .n 662]) (by decide +kernel))
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at c3
  have c4 := klRel_cur (first := 0) (by decide)
    (call_of hok (f := "keccak_layer__L0")
      (args := [.n 657, .n 658, .n 659, .n 660, .n 661, .n 690, .n 691, .n 662, .n 693, .n 29, .n 48, .n 695, .n 697, .n 689, .n 11])
      (rets := [.n 698, .n 699, .n 700, .n 701, .n 702, .n 703]) (by decide +kernel))
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at c4
  have c5 := klRel_cur (first := 0) (by decide)
    (call_of hok (f := "keccak_layer__L0")
      (args := [.n 698, .n 699, .n 700, .n 701, .n 702, .n 733, .n 734, .n 703, .n 736, .n 29, .n 48, .n 738, .n 740, .n 732, .n 11])
      (rets := [.n 741, .n 742, .n 743, .n 744, .n 745, .n 746]) (by decide +kernel))
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at c5
  have c6 := klRel_cur (first := 0) (by decide)
    (call_of hok (f := "keccak_layer__L0")
      (args := [.n 741, .n 742, .n 743, .n 744, .n 745, .n 766, .n 767, .n 746, .n 769, .n 29, .n 48, .n 771, .n 773, .n 765, .n 11])
      (rets := [.n 774, .n 775, .n 776, .n 777, .n 778, .n 779]) (by decide +kernel))
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at c6
  have c7 := klRel_cur (first := 0) (by decide)
    (call_of hok (f := "keccak_layer__L0")
      (args := [.n 774, .n 775, .n 776, .n 777, .n 778, .n 807, .n 808, .n 779, .n 810, .n 29, .n 48, .n 812, .n 814, .n 806, .n 11])
      (rets := [.n 815, .n 816, .n 817, .n 818, .n 819, .n 820]) (by decide +kernel))
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at c7
  have c8 := klRel_cur (first := 0) (by decide)
    (call_of hok (f := "keccak_layer__L0")
      (args := [.n 815, .n 816, .n 817, .n 818, .n 819, .n 845, .n 846, .n 820, .n 848, .n 29, .n 48, .n 850, .n 852, .n 844, .n 11])
      (rets := [.n 853, .n 854, .n 855, .n 856, .n 857, .n 858]) (by decide +kernel))
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at c8
  have c9 := klRel_cur (first := 0) (by decide)
    (call_of hok (f := "keccak_layer__L0")
      (args := [.n 853, .n 854, .n 855, .n 856, .n 857, .n 888, .n 889, .n 858, .n 891, .n 29, .n 48, .n 893, .n 895, .n 887, .n 11])
      (rets := [.n 896, .n 897, .n 898, .n 899, .n 900, .n 901]) (by decide +kernel))
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at c9
  have c10 := klRel_cur (first := 0) (by decide)
    (call_of hok (f := "keccak_layer__L0")
      (args := [.n 896, .n 897, .n 898, .n 899, .n 900, .n 929, .n 930, .n 901, .n 932, .n 29, .n 48, .n 934, .n 936, .n 928, .n 11])
      (rets := [.n 937, .n 938, .n 939, .n 940, .n 941, .n 942]) (by decide +kernel))
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at c10
  have c11 := klRel_cur (first := 0) (by decide)
    (call_of hok (f := "keccak_layer__L0")
      (args := [.n 937, .n 938, .n 939, .n 940, .n 941, .n 969, .n 970, .n 942, .n 972, .n 29, .n 48, .n 974, .n 976, .n 968, .n 11])
      (rets := [.n 977, .n 978, .n 979, .n 980, .n 981, .n 982]) (by decide +kernel))
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at c11
  have c12 := plain60_cur
    (call_of hok (f := "keccak_plain_rounds__L6_L0")
      (args := [.n 977, .n 978, .n 979, .n 980, .n 981, .n 984, .n 985, .n 982, .n 220, .n 983, .n 11])
      (rets := [.n 986, .n 987, .n 988, .n 989, .n 990, .n 991, .n 992]) (by decide +kernel))
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at c12
  have c13 := plain41_cur
    (call_of hok (f := "keccak_plain_rounds__L4_L1")
      (args := [.n 986, .n 987, .n 988, .n 989, .n 990, .n 994, .n 995, .n 1261, .n 1262, .n 1264, .n 11])
      (rets := [.n 1265, .n 1266, .n 1267, .n 1268, .n 1269, .n 1270, .n 1271]) (by decide +kernel))
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at c13
  have c14 := plain60_cur
    (call_of hok (f := "keccak_plain_rounds__L6_L0")
      (args := [.n 1265, .n 1266, .n 1267, .n 1268, .n 1269, .n 1393, .n 1394, .n 1270, .n 1271, .n 1392, .n 11])
      (rets := [.n 1395, .n 1396, .n 1397, .n 1398, .n 1399, .n 1400, .n 1401]) (by decide +kernel))
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at c14
  simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero]
  rw [a3433, a3432, a3431, c14, c13, a1261, a1260, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0, a540, a539, word_g2, word_g64, word_gen,
    show σ (.n 6) ^ 36 = (σ (.n 6) ^ 3) ^ 12 by ring, ← hA]
  ring

end

end LeanVM.Guest.EndExec
