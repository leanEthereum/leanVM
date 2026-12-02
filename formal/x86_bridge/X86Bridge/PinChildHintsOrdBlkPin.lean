module

public import X86Bridge.PinChildHintsOrdBlk

/-!
# C12 composed: `block_pin : BlockPin hV`

Both sides list the three bus sides' groups, each side in `stackOrder` of its block sizes (`block_model`: the model's
one insertion sort over `(side, offset)` places; `block_formal`: `formal/`'s fold over the sides). The groups agree
(decided), and `runHeads` splits at the sides (`side_bounds`).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open LeanVM.Protocol.EndToEnd.Complete (stackOrder blockOffset perm_stackOrder)
open X86Bridge.BatchAD (vE)
open X86.Pilot.NewCall0CModel (Sm grpOrd blockMs sidesL sideL tauL)
open X86.Pilot.NewCall0XModel (cnt)
open X86.Pilot.LayoutOf (BlockM)

/-! ## Sides of blocks below `2^30` each -/

theorem side_sum {T : List Nat} (h : ∀ x ∈ T, x ≤ 30) (hl : T.length ≤ 54) : (T.map (2 ^ ·)).sum < 2 ^ 64 := by
  have := sum_pow_le T h
  have : T.length * 2 ^ 30 ≤ 54 * 2 ^ 30 := Nat.mul_le_mul_right _ hl
  omega

/-- A side's offsets: `formal/`'s `blockOffset`s, below `2^64`. -/
theorem side_offs {bs : List BlockM} {T : List Nat} (hk : bs.map (·.kappa) = T.map (BitVec.ofNat 64))
    (h : ∀ x ∈ T, x ≤ 30) (hl : T.length ≤ 54) {b : Nat} (hb : b < T.length) :
    ((sideL bs).offs b).toNat = blockOffset T b ∧ blockOffset T b < 2 ^ 64 := by
  have hs := side_sum h hl
  refine ⟨?_, ?_⟩
  · unfold sideL
    rw [hk]
    exact offsets_toNat T (fun x hx => by have := h x hx; omega) hs b hb
  · exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (blockOffset_add_le T hb)) hs

theorem blockOrder_eq (sizes : List Nat) : blockOrder sizes = stackOrder sizes :=
  mergeSort_off sizes.length (blockOffset sizes) _ (perm_stackOrder sizes) (blockOffset_strict sizes)

theorem mem_stackOrder_lt {T : List Nat} {b : Nat} (h : b ∈ stackOrder T) : b < T.length := by
  have := (perm_stackOrder T).subset h
  rwa [List.mem_range] at this

/-! ## The model's side -/

section
variable (hV : X86.XHostV)

/-- **`block_group_order`'s model** over three sides of sizes `T0`, `T1`, `T2` with the fixed owners: `cnt` over the
runs of the three sides' `stackOrder`s, mapped to `formal/`'s groups. -/
theorem block_model (d : DataMem) (P Q C : List BlockM) (T0 T1 T2 : List Nat)
    (hkP : P.map (·.kappa) = T0.map (BitVec.ofNat 64)) (hkQ : Q.map (·.kappa) = T1.map (BitVec.ofNat 64))
    (hkC : C.map (·.kappa) = T2.map (BitVec.ofNat 64)) (hoP : P.map (·.owner) = ownP)
    (hoQ : Q.map (·.owner) = ownP) (hoC : C.map (·.owner) = ownC) (h0 : ∀ x ∈ T0, x ≤ 30)
    (h1 : ∀ x ∈ T1, x ≤ 30) (h2 : ∀ x ∈ T2, x ≤ 30) :
    grpOrd d (blockMs [P, Q, C]) = (runHeads ((stackOrder T0).map (grp0.getD · 0) ++
      (stackOrder T1).map (grp1.getD · 0) ++ (stackOrder T2).map (grp2.getD · 0))).map (cnt d) := by
  have lP : P.length = 54 := by rw [← ownP_length, ← hoP, List.length_map]
  have lQ : Q.length = 54 := by rw [← ownP_length, ← hoQ, List.length_map]
  have lC : C.length = 45 := by rw [← ownC_length, ← hoC, List.length_map]
  have l0 : T0.length = 54 := by rw [← lP, ← List.length_map (f := BitVec.ofNat 64), ← hkP, List.length_map]
  have l1 : T1.length = 54 := by rw [← lQ, ← List.length_map (f := BitVec.ofNat 64), ← hkQ, List.length_map]
  have l2 : T2.length = 45 := by rw [← lC, ← List.length_map (f := BitVec.ofNat 64), ← hkC, List.length_map]
  rw [blockMs_eq]
  generalize hms : mS 0 P ++ mS 1 Q ++ mS 2 C = ms
  have hlen : ms.length = 153 := by rw [← hms]; simp [mS_length, lP, lQ, lC]
  have hsnd : ms.map (·.2) = flAll := by rw [← hms]; simp only [List.map_append, mS_snd, hoP, hoQ, hoC]; rfl
  have hA : (mS 0 P ++ mS 1 Q).length = 108 := by simp [mS_length, lP, lQ]
  have hkey0 : ∀ b < 54, keyE (elOf ms b) = blockOffset T0 b := by
    intro b hb
    show (ms.getD b ((0, 0), false)).1.1.toNat * 2 ^ 64 + (ms.getD b ((0, 0), false)).1.2.toNat = _
    rw [← hms, List.getD_append _ _ _ _ (by rw [hA]; omega), List.getD_append _ _ _ _ (by rw [mS_length]; omega),
      mS_getD 0 P (by omega), (side_offs hkP h0 (by omega) (by omega)).1]
    simp
  have hkey1 : ∀ b < 54, keyE (elOf ms (54 + b)) = 2 ^ 64 + blockOffset T1 b := by
    intro b hb
    show (ms.getD (54 + b) ((0, 0), false)).1.1.toNat * 2 ^ 64 + (ms.getD (54 + b) ((0, 0), false)).1.2.toNat = _
    rw [← hms, List.getD_append _ _ _ _ (by rw [hA]; omega), List.getD_append_right _ _ _ _ (by rw [mS_length]; omega),
      mS_length, lP, show 54 + b - 54 = b by omega, mS_getD 1 Q (by omega),
      (side_offs hkQ h1 (by omega) (by omega)).1]
    simp
  have hkey2 : ∀ b < 45, keyE (elOf ms (108 + b)) = 2 * 2 ^ 64 + blockOffset T2 b := by
    intro b hb
    show (ms.getD (108 + b) ((0, 0), false)).1.1.toNat * 2 ^ 64 + (ms.getD (108 + b) ((0, 0), false)).1.2.toNat = _
    rw [← hms, List.getD_append_right _ _ _ _ (by rw [hA]; omega), hA, show 108 + b - 108 = b by omega,
      mS_getD 2 C (by omega), (side_offs hkC h2 (by omega) (by omega)).1]
    simp
  have bd0 : ∀ b < 54, blockOffset T0 b < 2 ^ 64 := fun b hb => (side_offs hkP h0 (by omega) (by omega)).2
  have bd1 : ∀ b < 54, blockOffset T1 b < 2 ^ 64 := fun b hb => (side_offs hkQ h1 (by omega) (by omega)).2
  have hperm : ((stackOrder T0 ++ (stackOrder T1).map (54 + ·)) ++ (stackOrder T2).map (108 + ·)).Perm
      (List.range ms.length) := by
    rw [hlen, show 153 = 108 + 45 by rfl, List.range_add, show 108 = 54 + 54 by rfl, List.range_add]
    refine List.Perm.append (List.Perm.append ?_ (List.Perm.map _ ?_)) (List.Perm.map _ ?_)
    · rw [← l0]; exact perm_stackOrder _
    · rw [← l1]; exact perm_stackOrder _
    · rw [← l2]; exact perm_stackOrder _
  have hsort : ((stackOrder T0 ++ (stackOrder T1).map (54 + ·)) ++ (stackOrder T2).map (108 + ·)).Pairwise
      fun i j => keyE (elOf ms i) < keyE (elOf ms j) := by
    have m0 : ∀ i ∈ stackOrder T0, i < 54 := fun i hi => l0 ▸ mem_stackOrder_lt hi
    have m1 : ∀ i ∈ stackOrder T1, i < 54 := fun i hi => l1 ▸ mem_stackOrder_lt hi
    have m2 : ∀ i ∈ stackOrder T2, i < 45 := fun i hi => l2 ▸ mem_stackOrder_lt hi
    rw [List.pairwise_append, List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · refine (blockOffset_strict T0).imp_of_mem fun {i j} hi hj h => ?_
      rw [hkey0 i (m0 i hi), hkey0 j (m0 j hj)]; exact h
    · refine (blockOffset_strict T1).imp_of_mem fun {i j} hi hj h => ?_
      rw [hkey1 i (m1 i hi), hkey1 j (m1 j hj)]; omega
    · intro i hi j hj
      obtain ⟨j, hj', rfl⟩ := List.mem_map.mp hj
      rw [hkey0 i (m0 i hi), hkey1 j (m1 j hj')]
      have := bd0 i (m0 i hi)
      omega
    · refine (blockOffset_strict T2).imp_of_mem fun {i j} hi hj h => ?_
      rw [hkey2 i (m2 i hi), hkey2 j (m2 j hj)]; omega
    · intro i hi j hj
      obtain ⟨j, hj', rfl⟩ := List.mem_map.mp hj
      rw [hkey2 j (m2 j hj')]
      rcases List.mem_append.mp hi with hi | hi
      · rw [hkey0 i (m0 i hi)]
        have := bd0 i (m0 i hi)
        omega
      · obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hi
        rw [hkey1 i (m1 i hi')]
        have := bd1 i (m1 i hi')
        omega
  rw [grpOrd_eq hV d ms (by omega) _ hperm hsort]
  congr 2
  simp only [List.map_append, List.map_map]
  have hg : ∀ j, gN ms j = gNF flAll j := fun j => by rw [gN_flags, hsnd]; rfl
  congr 1
  · congr 1
    · exact List.map_congr_left fun j hj => by
        rw [hg]; exact gNF_side0 j (l0 ▸ mem_stackOrder_lt hj)
    · exact List.map_congr_left fun j hj => by
        simp only [Function.comp_apply]; rw [hg]; exact gNF_side1 j (l1 ▸ mem_stackOrder_lt hj)
  · exact List.map_congr_left fun j hj => by
      simp only [Function.comp_apply]; rw [hg]; exact gNF_side2 j (l2 ▸ mem_stackOrder_lt hj)

end

/-! ## `formal/`'s side -/

/-- The push and pull sides' table keys. -/
def keysT : List Nat := (List.range 6).flatMap fun t => List.replicate (flushN.getD t 0) (3 + t)

/-- **`blockGroupOrder`** at sides of sizes `T0`, `T1`, `T2` and the fixed keys: `count` over each side's runs. -/
theorem block_formal {L : LeanVM.Protocol.Verifier.Layout} {T0 T1 T2 : List Nat}
    (hT0 : [0, L.logMemory, L.logBytecode] ++ L.push.map (·.logRows) = T0)
    (hT1 : [0, L.logMemory, L.logBytecode] ++ L.pull.map (·.logRows) = T1) (hT2 : L.count.map (·.logRows) = T2)
    (hK0 : L.push.map blockKey = keysT) (hK1 : L.pull.map blockKey = keysT) (hK2 : L.count.map blockKey = keysC) :
    blockGroupOrder L = (runHeads ((stackOrder T0).map (grp0.getD · 0))).map count ++
      (runHeads ((stackOrder T1).map (grp1.getD · 0))).map count ++
      (runHeads ((stackOrder T2).map (grp2.getD · 0))).map count := by
  unfold blockGroupOrder
  simp only [List.foldl_cons, List.foldl_nil, hT0, hT1, hT2, hK0, hK1, hK2, blockOrder_eq, List.nil_append]
  rfl

/-! ## C12 -/

theorem runs_count (hV : X86.XHostV) {d : DataMem} (hc : ∀ n, n < 2 ^ 32 → vE (cnt d n) = count n) (T : List Nat)
    (g : List Nat) (hg : ∀ b ∈ T.length |> List.range, g.getD b 0 < 24) :
    ((runHeads ((stackOrder T).map (g.getD · 0))).map (cnt d)).map vE =
      (runHeads ((stackOrder T).map (g.getD · 0))).map count := by
  rw [List.map_map]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (mem_runHeads hx)
  have := hg b ((perm_stackOrder T).subset hb)
  exact hc _ (by omega)

theorem disj_sides {T0 T1 : List Nat} {g0 g1 : List Nat} {lo hi : Nat}
    (h0 : ∀ b ∈ stackOrder T0, g0.getD b 0 < lo) (h1 : ∀ b ∈ stackOrder T1, lo ≤ g1.getD b 0 ∧ g1.getD b 0 < hi) :
    ∀ x ∈ (stackOrder T0).map (g0.getD · 0), ∀ y ∈ (stackOrder T1).map (g1.getD · 0), x ≠ y := by
  intro x hx y hy
  obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, hj', rfl⟩ := List.mem_map.mp hy
  have := h0 i hi'
  have := h1 j hj'
  omega

variable (hV : X86.XHostV) in
/-- **C12: `block_group_order`'s cells are `formal/`'s `blockGroupOrder`**, at every layout `build_layout` returns at
the model's sizes, over an image whose `g_pow` is `count`. -/
theorem block_pin : BlockPin hV := by
  intro d kb sm bytecode L hc hkb hL
  have C := capsL_of hkb hL
  obtain ⟨r0, r1, r2, r3, r4, r5, hrs, -, -, -, -, -, -, hh, -⟩ := buildLayout_some hkb hL
  have hlen : L.tableLogHeights.length = 6 := by rw [hh]; rfl
  have hrl : sm.rows.length = 6 := by rw [hrs]; rfl
  obtain ⟨hpu, hpl, hco⟩ := buildLayout_blocks hL
  obtain ⟨k0, k1, k2⟩ := keys_busBlocks L.tableLogHeights sm.rows hlen hrl
  have hfw : ∀ x ∈ [0, sm.lm, kb], x ≤ 30 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    have := C.lm30; have := C.kb30
    omega
  have bP := (sideNs_bnd C [0, sm.lm, kb] flushN hfw (by simp) (by decide)).1
  have bC := (sideNs_bnd C [] countN (by simp) (by decide) (by decide)).1
  unfold BlockAgr
  show (grpOrd d (blockMs [_, _, _])).map vE = _
  rw [block_model hV d _ _ _ _ _ _ (kappas_push d kb sm) (kappas_pull d kb sm) (kappas_count d kb sm)
    (owners_push d _ sm) (owners_pull d _ sm) (owners_count d _ sm) bP bP bC,
    block_formal (fw_side C _ _ C.push) (fw_side C _ _ C.pull) C.count (hpu ▸ k0) (hpl ▸ k1) (hco ▸ k2)]
  have l0 : (sideNs [0, sm.lm, kb] flushN (tauL sm)).length = 54 := by rw [sideNs_length]; rfl
  have l2 : (sideNs [] countN (tauL sm)).length = 45 := by rw [sideNs_length]; rfl
  obtain ⟨s0, s1, s2⟩ := side_bounds
  have m0 : ∀ b ∈ stackOrder (sideNs [0, sm.lm, kb] flushN (tauL sm)), b < 54 := fun b hb =>
    l0 ▸ mem_stackOrder_lt hb
  have m2 : ∀ b ∈ stackOrder (sideNs [] countN (tauL sm)), b < 45 := fun b hb => l2 ▸ mem_stackOrder_lt hb
  rw [runHeads_append, runHeads_append, List.map_append, List.map_append, List.map_append, List.map_append]
  · rw [runs_count hV hc _ _ (fun b hb => by have := s0 b (l0 ▸ List.mem_range.mp hb); omega),
      runs_count hV hc _ _ (fun b hb => by have := (s1 b (l0 ▸ List.mem_range.mp hb)).2; omega),
      runs_count hV hc _ _ (fun b hb => (s2 b (l2 ▸ List.mem_range.mp hb)).2)]
  · exact disj_sides (lo := 9) (hi := 18) (fun b hb => s0 b (m0 b hb)) (fun b hb => s1 b (m0 b hb))
  · intro x hx y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    have := (s2 j (m2 j hj)).1
    rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    · have := s0 i (m0 i hi); omega
    · have := (s1 i (m0 i hi)).2; omega

end X86Bridge.Pin

end
