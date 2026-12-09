/-
  LeanVM.Guest.CoreMode.Fam.RefKeccakFns

  The functions of the guest's core IR with a `KECCAK` atom (`keccakFns`), decided by the kernel on ranges of the
  core IR, and no `KECCAK` on a path of any other function (`noKeccak_of_not_mem`).
-/

module

public import LeanVM.Guest.Exact.Atoms
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.CoreRef

/-!
# The functions with `KECCAK` atoms

`Fn.hasKeccak fn`: some atom of `fn`'s body, in nested blocks too, is a `KECCAK`. `keccakIds a n`: the indices
(`Fn.id`) of the functions with one among the `n` from the `a`-th of `coreProgram`. The ranges of
`keccakIds_*` join into `keccakIds_all : keccakIds 0 coreProgram.length = keccakFns`, so a function of the guest
not in `keccakFns` has no `KECCAK` atom (`hasKeccak_of_mem`), and none on its paths (`walk_noKeccak`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- A `KECCAK` atom. -/
def _root_.LeanVM.Guest.Core.Atom.isKeccak : Atom → Bool
  | .keccak .. => true
  | _ => false

/-- **Some atom of the body is a `KECCAK`**, in nested blocks too. -/
def _root_.LeanVM.Guest.Core.Fn.hasKeccak (fn : Fn) : Bool := !Stmt.atomsAll (fun a => !Atom.isKeccak a) fn.body

/-- The indices of the functions with a `KECCAK` atom among the `n` from the `a`-th. -/
noncomputable def keccakIds (a n : ℕ) : List FnId :=
  ((coreProgram.drop a).take n).filterMap fun fn => cond fn.hasKeccak (some fn.id) none

/-- **The functions with a `KECCAK` atom**, by index (`Fn.id`). -/
def keccakFns : List FnId :=
  [1, 9, 11, 13, 15, 16, 22, 23, 24, 26, 27, 28, 29, 30, 31, 36, 39, 42, 43, 304, 306, 307, 308, 309, 310, 346, 347, 348, 349,
    350, 351, 352, 353, 354, 355, 356, 357, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 384, 386, 387,
    388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409,
    410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431,
    432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453,
    454, 455, 456, 457, 458, 459, 460, 461, 478, 480, 493, 494, 495, 496, 497, 498, 507, 508, 514, 532, 538, 543,
    548, 560, 566, 571, 576, 588, 594, 599, 604, 616, 638, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784,
    785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806,
    807, 808, 809, 810, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 829,
    831, 833, 835, 836, 838, 839, 840, 842, 843, 846, 847, 850, 862, 874, 887, 900, 907, 909, 910, 917, 924, 931,
    939, 947, 953, 954, 955, 956, 957, 958, 959, 960, 961, 962, 963, 964, 979, 980, 988, 1004, 1005, 1008, 1013, 1014,
    1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 1028, 1029, 1030, 1031, 1032,
    1033, 1034, 1035, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 1044, 1045, 1046, 1047, 1048, 1049, 1050,
    1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060, 1061, 1062, 1063, 1064, 1065, 1066, 1067, 1068,
    1069, 1070, 1071, 1072, 1073, 1074, 1075, 1076]

/-- The entries of `keccakFns` among the `n` functions from the `a`-th (indices `a + 1` to `a + n`). -/
def keccakFnsIn (a n : ℕ) : List FnId := keccakFns.filter fun i => Nat.blt a i && Nat.ble i (a + n)

/-- Two adjacent ranges are one. -/
theorem keccakIds_append (a n m : ℕ) : keccakIds a (n + m) = keccakIds a n ++ keccakIds (a + n) m := by
  unfold keccakIds
  rw [List.take_add, List.filterMap_append, List.drop_drop]

/-! ## The ranges -/

theorem keccakIds_0 : keccakIds 0 36 = keccakFnsIn 0 36 := by decide +kernel
theorem keccakIds_36 : keccakIds 36 264 = keccakFnsIn 36 264 := by decide +kernel
theorem keccakIds_300 : keccakIds 300 47 = keccakFnsIn 300 47 := by decide +kernel
theorem keccakIds_347 : keccakIds 347 213 = keccakFnsIn 347 213 := by decide +kernel
theorem keccakIds_560 : keccakIds 560 220 = keccakFnsIn 560 220 := by decide +kernel
theorem keccakIds_780 : keccakIds 780 140 = keccakFnsIn 780 140 := by decide +kernel
theorem keccakIds_920 : keccakIds 920 (core_count% - 920) = keccakFnsIn 920 (core_count% - 920) := by
  decide +kernel

/-- **The functions with a `KECCAK` atom are `keccakFns`.** -/
theorem keccakIds_all : keccakIds 0 coreProgram.length = keccakFns := by
  have e : coreProgram.length = 36 + 264 + 47 + 213 + 220 + 140 + (core_count% - 920) := by
    rw [coreProgram_length]
  rw [e, keccakIds_append, keccakIds_append, keccakIds_append, keccakIds_append, keccakIds_append,
    keccakIds_append, keccakIds_0, keccakIds_36, keccakIds_300, keccakIds_347, keccakIds_560, keccakIds_780,
    keccakIds_920]
  decide +kernel

/-- **A function of the guest with a `KECCAK` atom is in `keccakFns`.** -/
theorem hasKeccak_of_mem {fn : Fn} (hfn : fn ∈ coreProgram) (h : fn.hasKeccak = true) : fn.id ∈ keccakFns := by
  rw [← keccakIds_all, keccakIds, List.drop_zero, List.take_length]
  exact List.mem_filterMap.mpr ⟨fn, hfn, by rw [h]; rfl⟩

/-- **No `KECCAK` atom on a path of a body without one.** -/
theorem walk_noKeccak {fn : Fn} (h : fn.hasKeccak = false) {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) : ∀ a, Ev.atom a ∈ es → Atom.isKeccak a = false := by
  have hb : Stmt.atomsAll (fun a => !Atom.isKeccak a) fn.body = true := by
    simpa [Fn.hasKeccak] using h
  have hp := walk_partnered (σ := σ) (q := fun _ _ => false) fn.body (blockNextOk_of_atomsAll _ hb)
  rw [hw] at hp
  simp only [Out.evs] at hp
  intro a ha
  cases hk : Atom.isKeccak a
  · rfl
  · obtain ⟨_, _, hq⟩ := hp a ha hk
    exact absurd hq Bool.false_ne_true

end
end LeanVM.Guest.EndExec
