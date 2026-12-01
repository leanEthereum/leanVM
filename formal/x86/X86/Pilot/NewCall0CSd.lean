module

public import X86.Pilot.NewCall0CLoSt
public import X86.Pilot.NewCall0CLyK
public import X86.Pilot.TmDefs

/-!
# `New_call`: the bus sides' stacked sizes at `gen_verify`'s check

`try_map`'s three layouts (frame 2256) are `stack_offsets` of the kappas `layout_of` returned, read through the
slices at frame 1184 (`TmIn`). `kP`, `kC`: the kappas of `push`/`pull` and of `count` (they read the rows only through
the taus, not the coordinates, flushes or final pc); `side_eq`: slice `t`'s `soT` is the model's side `t`
(`sideL` of `sidesL`), so the layout's `mu` at frame `2280 + 32 t` is the model's.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel
  X86.Pilot.LayoutOf

@[expose] public section

/-- The kappas of `pushM`'s (and `pullM`'s) blocks. -/
def kP (lb lm : BitVec 64) (rows : Nat → Nat) (n : Nat) : List (BitVec 64) :=
  [0, lm, lb] ++ (List.range n).flatMap fun t => (List.range (flN.getD t 0)).map fun _ => BitVec.ofNat 64 (tau rows t)

/-- The kappas of `countM`'s blocks. -/
def kC (rows : Nat → Nat) (n : Nat) : List (BitVec 64) :=
  (List.range n).flatMap fun t =>
    (List.range (ccEnd.getD t 0 - ccStart.getD t 0)).map fun _ => BitVec.ofNat 64 (tau rows t)

theorem pushM_k (g : Nat → BitVec 64) (rows : Nat → Nat) (fl : Nat → Nat → FlushM) (lb lm fpc : BitVec 64)
    (n : Nat) : (pushM g rows fl lb lm fpc n).map (·.kappa) = kP lb lm rows n := by
  simp [pushM, pushT, boundary, full, tblock, kP, List.map_flatMap, Function.comp_def]

theorem pullM_k (g : Nat → BitVec 64) (rows : Nat → Nat) (fl : Nat → Nat → FlushM) (lb lm fpc : BitVec 64)
    (n : Nat) : (pullM g rows fl lb lm fpc n).map (·.kappa) = kP lb lm rows n := by
  simp [pullM, pullT, boundary, full, tblock, kP, List.map_flatMap, Function.comp_def]

theorem countM_k (g : Nat → BitVec 64) (rows : Nat → Nat) (n : Nat) :
    (countM g rows n).map (·.kappa) = kC rows n := by
  simp [countM, countT, tblock, kC, List.map_flatMap, Function.comp_def]

theorem kP_congr {lb lm : BitVec 64} {rows rows' : Nat → Nat} {n : Nat} (h : ∀ t < n, rows t = rows' t) :
    kP lb lm rows n = kP lb lm rows' n := by
  unfold kP
  congr 1
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, ih fun t ht => h t (by omega)]
    simp [tau, h n (by omega)]

theorem kC_congr {rows rows' : Nat → Nat} {n : Nat} (h : ∀ t < n, rows t = rows' t) : kC rows n = kC rows' n := by
  unfold kC
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, ih fun t ht => h t (by omega)]
    simp [tau, h n (by omega)]

theorem side_k {bs bs' : List BlockM} (h : bs.map (·.kappa) = bs'.map (·.kappa)) :
    Mso.stackOffsets (fun j => (bs.map (·.kappa)).getD j 0) bs.length = sideL bs' := by
  unfold sideL LayoutOf.offsets
  rw [← h, List.length_map]

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [XHostV] in
/-- **A slice's `soT`** is `stack_offsets` of the kappas of the `Vec<Block>` at frame `1232 + 24 t` in `layout_of`'s
result (`d1`), read through `try_map`'s slices. -/
theorem soT_of {m1 m2 d1 : MachineData} {st : MachineState} (hpre : NewCall0Model.Pre m) (hB : CB m i d0 st)
    (hkp : Kept d0 m1.dmem) (htm : TmIn m d1.dmem m2) (hown : Own m1 d1) {t : Nat} (ht : t < 3) {bs : List BlockM}
    (hv : vA m (1232 + 24 * t) ∈ oH m1) (hb : BlocksAt d1.dmem (YR m1 d1) (vA m (1232 + 24 * t)) bs) :
    TryMap.soT m2 t = Mso.stackOffsets (fun j => (bs.map (·.kappa)).getD j 0) bs.length := by
  have hn : TryMap.nT m2 t = bs.length := by
    show (TryMap.nW m2 t).toNat = _
    rw [htm.n t ht, ← vA_add]
    exact hb.1
  unfold TryMap.soT
  rw [hn]
  refine TryMap.stackOffsets_congr fun j hj => ?_
  obtain ⟨-, -, -, -, -, -, -, -, hk, -⟩ := hb.2 j hj
  obtain ⟨hle, -, -, hcap⟩ := hown.1 _ hv
  have hc : capAt d1.dmem (vA m (1232 + 24 * t)) ≠ 0 := by
    have := hb.1
    omega
  obtain ⟨-, -, hmap, hnw, hap, hfr⟩ := hcap hc
  have hnw' := hnw
  unfold NoWrap at hnw'
  have hlen := hb.1
  unfold TryMap.kap
  rw [htm.bp t ht, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
    Option.getD_some, ← hk, BitVec.add_assoc, show BitVec.ofNat 64 (80 * j) + 64#64 = BitVec.ofNat 64 (80 * j + 64)
      from (BitVec.ofNat_add _ _).symm]
  refine htm.k.word fun b hb hX => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hX
  have hi : 80 * j + 64 + b < capAt d1.dmem (vA m (1232 + 24 * t)) * 80 := by omega
  have hin := inRange_add hnw hi
  rcases hX with hX | hX | hX | hX
  · refine fresh_Z hpre hB (p := ptrAt d1.dmem (vA m (1232 + 24 * t))) (n := capAt d1.dmem (vA m (1232 + 24 * t)) * 80)
      (fun q hq => ?_) hin ⟨hX.1, by omega⟩
    cases e : d0.get? (ptrAt d1.dmem (vA m (1232 + 24 * t)) + BitVec.ofNat 64 q) with
    | none => rfl
    | some _ =>
      have := hkp _ (by rw [e]; rfl)
      rw [hfr q hq] at this
      cases this
  · refine fresh_Z hpre hB (p := ptrAt d1.dmem (vA m (1232 + 24 * t))) (n := capAt d1.dmem (vA m (1232 + 24 * t)) * 80)
      (fun q hq => ?_) hin ⟨by
        obtain ⟨g0, -, g2, -, -, -, -⟩ := NewCall0Steps1.geo hpre
        have hK : KS = 65536 := rfl
        omega, hX.2⟩
    cases e : d0.get? (ptrAt d1.dmem (vA m (1232 + 24 * t)) + BitVec.ofNat 64 q) with
    | none => rfl
    | some _ =>
      have := hkp _ (by rw [e]; rfl)
      rw [hfr q hq] at this
      cases this
  · exact not_inRange_of_apart hap hnw base_nw hi hX
  · have := hmap _ hi
    rw [hX] at this
    cases this

omit [AllocModel] [XHostV] in
theorem smRows {pt : List E} {t : Nat} (ht : t < 6) : (smOf m i pt).rows.getD t 0 = annLo (cIn m i).z (t + 1) := by
  simp [smOf, ht]

omit [AllocModel] in
/-- **`layout_of`'s kappas are the model's**, side by side: they read `log_bytecode`, `log_memory` and the rows'
taus only. -/
theorem kps_eq {m1 : MachineData} (hlo : LoIn m i d0 m1) (pt : List E) :
    (pushOf m1 6).map (·.kappa) = (pushL m.dmem (kbcOf m) (smOf m i pt)).map (·.kappa) ∧
      (pullOf m1 6).map (·.kappa) = (pullL m.dmem (kbcOf m) (smOf m i pt)).map (·.kappa) ∧
      (countOf m1 6).map (·.kappa) = (countL m.dmem (kbcOf m) (smOf m i pt)).map (·.kappa) := by
  have hr : ∀ t < 6, rowsOf m1 t = (smOf m i pt).rows.getD t 0 := fun t ht => by
    rw [smRows ht]
    unfold rowsOf annLo
    rw [hlo.rw t ht]
  have hlm : lmOf m1 = BitVec.ofNat 64 (smOf m i pt).lm := by
    rw [hlo.lm]
    simp [smOf, annLo]
  unfold pushOf pullOf countOf pushL pullL countL
  rw [pushM_k, pushM_k, pullM_k, pullM_k, countM_k, countM_k, hlo.lb, hlm, kP_congr hr, kC_congr hr]
  exact ⟨rfl, rfl, rfl⟩

/-- **Each side's `soT` at `try_map`'s call is the model's side**. -/
theorem side_eq {m1 m2 d1 : MachineData} {st : MachineState} {pt : List E} (hpre : NewCall0Model.Pre m)
    (hB : CB m i d0 st) (hlo : LoIn m i d0 m1) (hP : LayoutOf.Post m1 d1) (htm : TmIn m d1.dmem m2) {t : Nat}
    (ht : t < 3) : TryMap.soT m2 t = sideL ((sidesL m.dmem (kbcOf m) (smOf m i pt)).getD t []) := by
  obtain ⟨hpu, hpl, hco, -, -, -, -, -, hown, -⟩ := hP
  obtain ⟨k0, k1, k2⟩ := kps_eq hlo pt
  rw [hlo.out] at hpu hpl hco
  have hv : ∀ o, o < 3 → vA m (1232 + 24 * o) ∈ oH m1 := fun o ho => by
    unfold oH
    rw [hlo.out]
    rcases (show o = 0 ∨ o = 1 ∨ o = 2 by omega) with rfl | rfl | rfl
    · simp
    · simp [vA_add]
    · simp [vA_add]
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
  · exact (soT_of hpre hB hlo.kp htm hown (t := 0) (by decide) (hv 0 (by decide)) hpu).trans (side_k k0)
  · exact (soT_of hpre hB hlo.kp htm hown (t := 1) (by decide) (hv 1 (by decide))
      (by rw [show vA m (1232 + 24 * 1) = vA m 1232 + 24#64 from (vA_add m 1232 24).symm]; exact hpl)).trans
      (side_k k1)
  · exact (soT_of hpre hB hlo.kp htm hown (t := 2) (by decide) (hv 2 (by decide))
      (by rw [show vA m (1232 + 24 * 2) = vA m 1232 + 48#64 from (vA_add m 1232 48).symm]; exact hco)).trans
      (side_k k2)

end

end X86.Pilot.NewCall0CCuts
