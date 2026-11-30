module

public import X86.Pilot.NewCall0XKit
public import X86.Pilot.Drop5

/-!
# `__aggregate_with`'s witness task (`New_call`): the hints' streams dropped

`<Vec<(String, Vec<Vec<E>>)> as Drop>::drop` over the hints' streams (`Drop5`): its blocks are the hints' blocks
but the streams' entries' block, nonempty, in another order (`blks_perm`); `drop_pre`: its precondition from `HAt`.
-/

namespace X86.Pilot.NewCall0XKit16

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
open X86.Pilot.DropCoord (capOf ptrOf lenOf szOf bufB)

@[expose] public section

variable [AllocModel]

/-- The hints' blocks of the first `n` streams, the entries' block left out. -/
def hT (d : DataMem) (v : BitVec 64) (hs : List Strm) (n : Nat) : List (BitVec 64 × Nat) :=
  (List.range n).flatMap fun i => blkR d (hEnt d v i) 1 :: blkR d (hEnt d v i + BitVec.ofNat 64 24) 24 ::
    (List.range (hs.getD i ([], [])).2.length).map fun j => blkR d (sEnt d v i j) 16

omit [AllocModel] in
theorem hBlksOf_eq (d : DataMem) (v : BitVec 64) (hs : List Strm) :
    hBlksOf d v hs = blkR d v 48 :: hT d v hs hs.length := rfl

omit [AllocModel] in
theorem hT_succ (d : DataMem) (v : BitVec 64) (hs : List Strm) (n : Nat) :
    hT d v hs (n + 1) = hT d v hs n ++ (blkR d (hEnt d v n) 1 :: blkR d (hEnt d v n + BitVec.ofNat 64 24) 24 ::
      (List.range (hs.getD n ([], [])).2.length).map fun j => blkR d (sEnt d v n j) 16) := by
  simp only [hT, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- A vector's buffer block, as `Drop5` reads it. -/
theorem bufB_eq {d : DataMem} {e : BitVec 64} {n : Nat} (hv : VecAt d e n) (hn : 0 < n) :
    bufB d e = [blkR d e n].filter (·.2 ≠ 0) := by
  by_cases h0 : capAt d e = 0
  · have hc : capOf d e = 0#64 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_zero]; exact h0)
    unfold bufB blkR blkAt
    simp [hc, h0]
  · have hc : capOf d e ≠ 0#64 := fun h => h0 (congrArg BitVec.toNat h)
    have hl : live d (ptrAt d e) = some (capAt d e * n) := (hv.own h0).2.1
    have hsz : capAt d e * n ≠ 0 := Nat.mul_ne_zero h0 (by omega)
    show (if capOf d e = 0 then [] else [(ptrAt d e, (live d (ptrAt d e)).getD 0)]) =
      [(ptrAt d e, if capAt d e = 0 then 0 else capAt d e * n)].filter (·.2 ≠ 0)
    rw [hl]
    simp [hc, h0, hsz]

theorem ins_eq {d : DataMem} {v : BitVec 64} {hs : List Strm} (hH : HintsAt d v hs) {i : Nat} (hi : i < hs.length) :
    ∀ L, L ≤ hs[i].2.length → Drop5.ins d (hEnt d v i) L =
      ((List.range L).map fun j => blkR d (sEnt d v i j) 16).filter (·.2 ≠ 0)
  | 0, _ => rfl
  | L + 1, hL => by
    rw [Drop5.ins_succ, ins_eq hH hi L (by omega), List.range_succ, List.map_append, List.filter_append]
    congr 1
    exact bufB_eq ((hH.2.2 i hi).2.2.2.2 L (by omega)).1 (by decide)

theorem eblk_eq {d : DataMem} {v : BitVec 64} {hs : List Strm} (hH : HintsAt d v hs) {i : Nat}
    (hi : i < hs.length) : Drop5.eblk d (hEnt d v i) =
      [blkR d (hEnt d v i) 1].filter (·.2 ≠ 0) ++
        (((List.range hs[i].2.length).map fun j => blkR d (sEnt d v i j) 16).filter (·.2 ≠ 0) ++
          [blkR d (hEnt d v i + BitVec.ofNat 64 24) 24].filter (·.2 ≠ 0)) := by
  have hE := hH.2.2 i hi
  have hlen : lenOf d (Drop5.vv (hEnt d v i)) = hs[i].2.length := hE.2.2.2.1
  unfold Drop5.eblk
  rw [hlen, bufB_eq hE.1 (by decide), ins_eq hH hi _ (Nat.le_refl _)]
  rw [show Drop5.vv (hEnt d v i) = hEnt d v i + BitVec.ofNat 64 24 from rfl, bufB_eq hE.2.2.1 (by decide)]

/-- **The drop's blocks are the hints' but the entries' block, nonempty, reordered.** -/
theorem blks_perm {d : DataMem} {v : BitVec 64} {hs : List Strm} (hH : HintsAt d v hs) :
    ∀ n, n ≤ hs.length → (Drop5.blks d (ptrAt d v) n).Perm ((hT d v hs n).filter (·.2 ≠ 0))
  | 0, _ => .nil
  | n + 1, hn => by
    rw [Drop5.blks_succ, hT_succ, List.filter_append]
    refine (blks_perm hH n (by omega)).append ?_
    rw [show Drop5.eAt (ptrAt d v) n = hEnt d v n from rfl, eblk_eq hH (by omega),
      show (hs.getD n ([], [])).2.length = hs[n].2.length by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]]
    rw [show ∀ (x y : BitVec 64 × Nat) (E : List (BitVec 64 × Nat)), x :: y :: E = [x] ++ ([y] ++ E) from
      fun _ _ _ => rfl, List.filter_append, List.filter_append]
    exact List.Perm.append_left _ List.perm_append_comm

/-- A block of the hints but the entries' one is a vector's buffer. -/
theorem hT_vec {d : DataMem} {v : BitVec 64} {hs : List Strm} (hH : HintsAt d v hs) {n : Nat} (hn : n ≤ hs.length)
    {b : BitVec 64 × Nat} (hb : b ∈ hT d v hs n) : ∃ e k, VecAt d e k ∧ b = blkR d e k := by
  simp only [hT, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map] at hb
  obtain ⟨i, hi, hb⟩ := hb
  have hE := hH.2.2 i (by omega)
  rcases hb with rfl | rfl | ⟨j, hj, rfl⟩
  · exact ⟨_, _, hE.1, rfl⟩
  · exact ⟨_, _, hE.2.2.1, rfl⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hj
    exact ⟨_, _, ((hE.2.2.2.2 j hj).1), rfl⟩

/-- **The drop's precondition** from the hints at `v` (one stream at least): RDI their entries, RSI their count, the
stack range data memory at the head too. -/
theorem drop_pre {d0 : DataMem} {md : MachineData} {v : BitVec 64} {hs : List Strm} (hH : HAt d0 md.dmem v hs)
    (hne : 0 < hs.length) (hrdi : reg md .rdi = ptrAt md.dmem v) (hrsi : (reg md .rsi).toNat = hs.length)
    (hsp : Drop5.K ≤ (rspOf md).toNat) (hWm : Mapped md.dmem (Drop5.W md) (Drop5.K + 8))
    (hWn : NoWrap (Drop5.W md) (Drop5.K + 8)) (hWg : Apart (Drop5.W md) (Drop5.K + 8) base size)
    (hW0 : Mapped d0 (Drop5.W md) (Drop5.K + 8)) (hdf : md.df = false) :
    Drop5.Pre md ∧ ∀ b ∈ Drop5.blkM md, b ∈ hT md.dmem v hs hs.length ∧ b.2 ≠ 0 ∧
      Apart (ptrAt md.dmem v) (capAt md.dmem v * 48) b.1 b.2 := by
  obtain ⟨hA, hS, hF⟩ := hH
  have hp : Drop5.pM md = ptrAt md.dmem v := hrdi
  have hn : Drop5.nM md = hs.length := hrsi
  have hbl : Drop5.blkM md = Drop5.blks md.dmem (ptrAt md.dmem v) hs.length := by
    unfold Drop5.blkM
    rw [hp, hn]
  have hperm := blks_perm hA hs.length (Nat.le_refl _)
  rw [← hbl] at hperm
  have hmem : ∀ b ∈ Drop5.blkM md, b ∈ hT md.dmem v hs hs.length ∧ b.2 ≠ 0 := fun b hb => by
    have := hperm.mem_iff.mp hb
    rw [List.mem_filter] at this
    exact ⟨this.1, of_decide_eq_true this.2⟩
  -- The entries' block.
  have hlen : lenAt md.dmem v = hs.length := hA.2.1
  have hc0 : capAt md.dmem v ≠ 0 := by have := hA.1.le; omega
  have hFv : FB d0 md.dmem (ptrAt md.dmem v) (capAt md.dmem v * 48) := by
    have := hF (blkR md.dmem v 48) (List.mem_cons_self ..)
    simp only [blkR, blkAt, hc0, ↓reduceIte] at this
    exact this (Nat.mul_ne_zero hc0 (by decide))
  have hle : 48 * hs.length ≤ capAt md.dmem v * 48 := by have := hA.1.le; omega
  have hvn := hFv.nw
  unfold NoWrap at hvn
  have hvW : Apart (ptrAt md.dmem v) (capAt md.dmem v * 48) (Drop5.W md) (Drop5.K + 8) :=
    apart_fresh hFv.pos (by omega) hFv.nw hFv.fresh hW0
  have hsepT : Sep (blkR md.dmem v 48 :: hT md.dmem v hs hs.length) := (List.pairwise_cons.mp hS).2
  have hvb : ∀ b ∈ hT md.dmem v hs hs.length, b.2 ≠ 0 →
      Apart (ptrAt md.dmem v) (capAt md.dmem v * 48) b.1 b.2 := fun b hb hb0 => by
    have := (List.pairwise_cons.mp hsepT).1 b hb
    simp only [blkR, blkAt, hc0, ↓reduceIte] at this
    exact this (Nat.mul_ne_zero hc0 (by decide)) hb0
  refine ⟨?_, fun b hb => ⟨(hmem b hb).1, (hmem b hb).2, hvb b (hmem b hb).1 (hmem b hb).2⟩⟩
  refine ⟨hsp, hWm, hWn, hWg, ?_, ?_, ?_, ?_, hdf, ?_, ?_, ?_⟩
  · rw [hp, hn]
    exact mapped_sub hFv.map hFv.nw (Nat.le_refl _) (by omega)
  · rw [hp, hn]
    unfold NoWrap
    omega
  · rw [hp, hn]
    exact hvW.mono hle (Nat.le_refl _)
  · rw [hp, hn]
    exact hFv.rg.mono hle (Nat.le_refl _)
  · show ∀ j < Drop5.nM md, Drop5.GoodE md.dmem (Drop5.eAt (Drop5.pM md) j)
    rw [hp, hn]
    intro j hj
    have hE := hA.2.2 j hj
    have hv24 := hE.2.2.1
    have hl24 : lenOf md.dmem (Drop5.vv (Drop5.eAt (ptrAt md.dmem v) j)) = hs[j].2.length := hE.2.2.2.1
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hle' := hv24.le
      have h0 : capAt md.dmem (hEnt md.dmem v j + BitVec.ofNat 64 24) = 0 := congrArg BitVec.toNat h
      unfold lenOf
      exact Nat.le_zero.mp (h0 ▸ hle')
    · have h0 : capAt md.dmem (hEnt md.dmem v j + BitVec.ofNat 64 24) ≠ 0 := fun h' =>
        h (BitVec.eq_of_toNat_eq (h'.trans (by decide)))
      have hl := (hv24.own h0).2.1
      show 24 * lenAt md.dmem (hEnt md.dmem v j + BitVec.ofNat 64 24) ≤
        (live md.dmem (ptrAt md.dmem (hEnt md.dmem v j + BitVec.ofNat 64 24))).getD 0
      rw [hl, Option.getD_some]
      have := hv24.le
      omega
  · intro b hb
    obtain ⟨hbT, hb0⟩ := hmem b hb
    obtain ⟨e, k, hv, rfl⟩ := hT_vec hA (Nat.le_refl _) hbT
    have hce : capAt md.dmem e ≠ 0 := fun h => hb0 (by simp only [blkR, blkAt, h, ↓reduceIte])
    have hsz : blkAt md.dmem e k = capAt md.dmem e * k := by simp only [blkAt, hce, ↓reduceIte]
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hv.own hce
    have hfb := hF _ (List.mem_cons_of_mem _ hbT) hb0
    simp only [blkR] at hfb hb0 ⊢
    rw [hsz] at hfb hb0 ⊢
    unfold Drop5.OwnB
    rw [hp, hn]
    exact ⟨h1, h2, h3, h4, h5, apart_fresh hfb.pos (by omega) hfb.nw hfb.fresh hW0,
      ((hvb _ hbT (by simp only [blkR]; rw [hsz]; exact hb0)).mono hle (by simp only [blkR]; rw [hsz]; omega)).symm⟩
  · refine (List.Perm.pairwise_iff (fun h => ⟨h.1.symm, h.2.symm⟩) hperm).mpr ?_
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb h => ?_) ((List.pairwise_cons.mp hsepT).2.sublist
      List.filter_sublist)
    rw [List.mem_filter] at ha hb
    have ha0 := of_decide_eq_true ha.2
    have hb0 := of_decide_eq_true hb.2
    have hab := h ha0 hb0
    refine ⟨fun e => ?_, hab⟩
    unfold Apart at hab
    rw [e] at hab
    omega

end

end X86.Pilot.NewCall0XKit16
