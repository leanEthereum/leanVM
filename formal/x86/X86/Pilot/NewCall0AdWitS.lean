module

public import X86.Pilot.NewCall0AdCongr

/-!
# `New_call`'s adapter: `lean_sphincs_hints`' model reads only the element and `g_pow`'s tables

`lsHs_eq`: `NewCall0SModel.lsHs` agrees over two memories whose 7804 bytes from the elements agree and whose `count`
agrees, through every definition it is built from (each read at an offset inside the element).
-/

namespace X86.Pilot.NewCall0AdWitS

open X86 X86.Alloc X86.Pilot.ADCallees X86.Pilot.NewCall0XModel X86.Pilot.NewCall0SModel X86.Pilot.NewCall0AdCongr

@[expose] public section

theorem bytes0 {N n : Nat} {d1 d2 : DataMem} {T1 T2 : BitVec 64} (h : Ag N d1 T1 d2 T2) (hn : n ≤ N) :
    bytesOf d1 T1 n = bytesOf d2 T2 n := by
  unfold bytesOf
  exact List.map_congr_left fun i hi => by rw [h i (by have := List.mem_range.mp hi; omega)]

/-- A tree node's index on layer `l`, below the layers' 26 path nodes. -/
theorem pn_lt {l z : Nat} (hl : l < 3) (hz : z < hL l) : sL l + z < 26 := by
  unfold sL hL at *; split at hz <;> omega

section
variable {d1 d2 : DataMem} {T1 T2 : BitVec 64} (h : Ag 7804 d1 T1 d2 T2)
include h

theorem seedB_eq : seedB d1 T1 = seedB d2 T2 := bytes0 h (by omega)
theorem rootS_eq : rootS d1 T1 = rootS d2 T2 := h.bytes (by omega)
theorem msgS_eq : msgS d1 T1 = msgS d2 T2 := h.bytes (by omega)
theorem randB_eq : bytesOf d1 (randA T1) 16 = bytesOf d2 (randA T2) 16 := h.bytes (by omega)
theorem randW_eq : word128 d1 (randA T1) = word128 d2 (randA T2) := h.w128 (by omega)
theorem secB_eq {c : Nat} (hc : c < 24) : bytesOf d1 (secA T1 c) 16 = bytesOf d2 (secA T2 c) 16 := h.bytes (by omega)
theorem secW_eq {c : Nat} (hc : c < 24) : word128 d1 (secA T1 c) = word128 d2 (secA T2 c) := h.w128 (by omega)
theorem fpB_eq {c z : Nat} (hc : c < 24) (hz : z < 10) : bytesOf d1 (fpA T1 c z) 16 = bytesOf d2 (fpA T2 c z) 16 :=
  h.bytes (by omega)
theorem pnB_eq {n : Nat} (hn : n < 26) : bytesOf d1 (pnA T1 n) 16 = bytesOf d2 (pnA T2 n) 16 := h.bytes (by omega)
theorem wB_eq {l c : Nat} (hl : l < 3) (hc : c < 64) : bytesOf d1 (wA T1 l c) 16 = bytesOf d2 (wA T2 l c) 16 :=
  h.bytes (by omega)
theorem wW_eq {l c : Nat} (hl : l < 3) (hc : c < 64) : word128 d1 (wA T1 l c) = word128 d2 (wA T2 l c) :=
  h.w128 (by omega)
theorem ctrN_eq {l : Nat} (hl : l < 3) : ctrN d1 T1 l = ctrN d2 T2 l := by
  unfold ctrN lyA
  rw [BitVec.add_assoc T1, ← BitVec.ofNat_add, BitVec.add_assoc T2, ← BitVec.ofNat_add, h.wdN (by omega)]

theorem zB_eq : zB d1 T1 = zB d2 T2 := by unfold zB; rw [randB_eq h, seedB_eq h, rootS_eq h, msgS_eq h]
theorem hmsgB_eq : hmsgB d1 T1 = hmsgB d2 T2 := by unfold hmsgB; rw [zB_eq h]
theorem leafS_eq : leafS d1 T1 = leafS d2 T2 := by funext c; unfold leafS; rw [hmsgB_eq h]
theorem idxS_eq : idxS d1 T1 = idxS d2 T2 := by unfold idxS; rw [hmsgB_eq h]
theorem tr0_eq : tr0 d1 T1 = tr0 d2 T2 := by unfold tr0; rw [idxS_eq h]
theorem lf0_eq : lf0 d1 T1 = lf0 d2 T2 := by unfold lf0; rw [idxS_eq h]
theorem trL_eq : trL d1 T1 = trL d2 T2 := by funext l; unfold trL; rw [idxS_eq h]
theorem lfL_eq : lfL d1 T1 = lfL d2 T2 := by funext l; unfold lfL; rw [idxS_eq h]
theorem fnode_eq : fnode d1 T1 = fnode d2 T2 := by
  funext c z j ch; unfold fnode; rw [seedB_eq h, tr0_eq h, lf0_eq h]
theorem tnode_eq : tnode d1 T1 = tnode d2 T2 := by
  funext l z j ch; unfold tnode; rw [seedB_eq h, trL_eq h]

theorem fleaf_eq {c : Nat} (hc : c < 24) : fleaf d1 T1 c = fleaf d2 T2 c := by
  unfold fleaf; rw [fnode_eq h, leafS_eq h, secB_eq h hc]

theorem fkids_eq {c z : Nat} (hc : c < 24) (hz : z < 10) (cur : List UInt8) :
    fkids d1 T1 c cur z = fkids d2 T2 c cur z := by
  unfold fkids; rw [leafS_eq h, fpB_eq h hc hz]

theorem fcur_eq {c n : Nat} (hc : c < 24) (hn : n ≤ 10) : fcur d1 T1 c n = fcur d2 T2 c n := by
  unfold fcur
  rw [fleaf_eq h hc, fnode_eq h, leafS_eq h]
  exact foldl_congr2 rfl fun z hz cur => by
    simp only [fkids_eq h hc (z := z) (by have := List.mem_range.mp hz; omega)]

theorem fkey_eq : fkey d1 T1 = fkey d2 T2 := by
  unfold fkey
  rw [seedB_eq h, tr0_eq h, lf0_eq h,
    flatMap_congr2 fun c hc => fcur_eq h (List.mem_range.mp hc) (Nat.le_refl 10)]

theorem encD_eq {l : Nat} (hl : l < 3) (sg : List UInt8) : encD d1 T1 l sg = encD d2 T2 l sg := by
  unfold encD; rw [seedB_eq h, trL_eq h, lfL_eq h, ctrN_eq h hl]

theorem chainS_eq {l i : Nat} (hl : l < 3) (hi : i < 64) (x : Nat) : chainS d1 T1 l i x = chainS d2 T2 l i x := by
  unfold chainS; rw [seedB_eq h, trL_eq h, lfL_eq h, wB_eq h hl hi]

theorem wleaf_eq {l : Nat} (hl : l < 3) (e : List UInt8) : wleaf d1 T1 l e = wleaf d2 T2 l e := by
  unfold wleaf
  rw [seedB_eq h, trL_eq h, lfL_eq h, flatMap_congr2 fun i hi => chainS_eq h hl (List.mem_range.mp hi) (dgt e i)]

theorem tkids_eq {l z : Nat} (hl : l < 3) (hz : z < hL l) (cur : List UInt8) :
    tkids d1 T1 l cur z = tkids d2 T2 l cur z := by
  unfold tkids; rw [lfL_eq h, pnB_eq h (pn_lt hl hz)]

theorem tcur_eq {l n : Nat} (hl : l < 3) (hn : n ≤ hL l) (lf : List UInt8) :
    tcur d1 T1 l lf n = tcur d2 T2 l lf n := by
  unfold tcur
  rw [tnode_eq h, lfL_eq h]
  exact foldl_congr2 rfl fun z hz cur => by
    simp only [tkids_eq h hl (z := z) (by have := List.mem_range.mp hz; omega)]

section
variable [XHostV] (hk : cnt d1 = cnt d2)
include hk

omit h in
theorem expB_eq : expB d1 = expB d2 := by funext bs; unfold expB; rw [hk]
omit h in
theorem digS_eq : digS d1 = digS d2 := by funext e; unfold digS; rw [hk]

theorem hsSec_eq {n : Nat} (hn : n ≤ 24) : hsSec d1 T1 n = hsSec d2 T2 n := by
  unfold hsSec
  rw [randW_eq h, hmsgB_eq h, expB_eq hk]
  exact foldl_congr2 rfl fun c hc hs => by
    simp only [secW_eq h (c := c) (by have := List.mem_range.mp hc; omega)]

omit [XHostV] hk in
theorem hsNode_eq {c n : Nat} (hc : c < 24) (hn : n ≤ 10) (hs : List Strm) :
    hsNode d1 T1 c n hs = hsNode d2 T2 c n hs := by
  unfold hsNode
  exact foldl_congr2 rfl fun z hz hs => by
    have := List.mem_range.mp hz
    simp only [fcur_eq h hc (n := z) (by omega), fkids_eq h hc (z := z) (by omega)]

theorem hsF_eq {c : Nat} (hc : c ≤ 24) : hsF d1 T1 c = hsF d2 T2 c := by
  unfold hsF
  rw [hsSec_eq h hk (Nat.le_refl 24)]
  exact foldl_congr2 rfl fun c' hc' hs => hsNode_eq h (by have := List.mem_range.mp hc'; omega) (Nat.le_refl 10) hs

theorem hsDig_eq {l : Nat} (hl : l < 3) (e : List UInt8) (g : Nat) (hs : List Strm) :
    hsDig d1 T1 l e g hs = hsDig d2 T2 l e g hs := by
  unfold hsDig; rw [digS_eq hk, expB_eq hk, ctrN_eq h hl]

omit [XHostV] hk in
theorem hsCs_eq {l c : Nat} (hl : l < 3) (hc : c ≤ 64) (hs : List Strm) : hsCs d1 T1 l c hs = hsCs d2 T2 l c hs := by
  unfold hsCs
  exact foldl_congr2 rfl fun c' hc' hs => by
    simp only [wW_eq h hl (c := c') (by have := List.mem_range.mp hc'; omega)]

omit [XHostV] hk in
theorem hsSib_eq {l n : Nat} (hl : l < 3) (hn : n ≤ hL l) (lf : List UInt8) (hs : List Strm) :
    hsSib d1 T1 l lf n hs = hsSib d2 T2 l lf n hs := by
  unfold hsSib
  exact foldl_congr2 rfl fun z hz hs => by
    have := List.mem_range.mp hz
    simp only [tcur_eq h hl (n := z) (by omega), tkids_eq h hl (z := z) (by omega)]

theorem hsLay_eq {l : Nat} (hl : l < 3) (e lf : List UInt8) (hs : List Strm) :
    hsLay d1 T1 l e lf hs = hsLay d2 T2 l e lf hs := by
  unfold hsLay
  rw [hsDig_eq h hk hl, hsCs_eq h hl (Nat.le_refl 64), hsSib_eq h hl (Nat.le_refl _)]

theorem layS_eq {l : Nat} (hl : l < 3) (s : Option (List UInt8 × List Strm)) : layS d1 T1 l s = layS d2 T2 l s := by
  rcases s with _ | ⟨sg, hs⟩
  · rfl
  · simp only [layS]
    rw [encD_eq h hl, wleaf_eq h hl, tcur_eq h hl (Nat.le_refl _), hsLay_eq h hk hl]

theorem stL_eq {l : Nat} (hl : l ≤ 3) : stL d1 T1 l = stL d2 T2 l := by
  unfold stL
  rw [fkey_eq h, hsF_eq h hk (Nat.le_refl 24)]
  exact foldl_congr2 rfl fun l' hl' s => layS_eq h hk (by have := List.mem_range.mp hl'; omega) s

/-- **`lean_sphincs_hints`' model reads only the element and `count`.** -/
theorem lsHs_eq : lsHs d1 T1 = lsHs d2 T2 := by
  unfold lsHs; rw [stL_eq h hk (Nat.le_refl 3)]

end

end

end

end X86.Pilot.NewCall0AdWitS
