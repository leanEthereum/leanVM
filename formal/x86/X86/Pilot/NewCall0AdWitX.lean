module

public import X86.Pilot.NewCall0AdCongr

/-!
# `New_call`'s adapter: `lean_xmss_hints`' model reads only the element and `g_pow`'s tables

`lxHs_eq`: `NewCall0XModel.lxHs` agrees over two memories whose 2468 bytes from the elements agree and whose `count`
agrees, through every definition it is built from (each read at an offset inside the element).
-/

namespace X86.Pilot.NewCall0AdWitX

open X86 X86.Alloc X86.Pilot.ADCallees X86.Pilot.NewCall0XModel X86.Pilot.NewCall0AdCongr

@[expose] public section

section
variable {d1 d2 : DataMem} {T1 T2 : BitVec 64} (h : Ag 2468 d1 T1 d2 T2)
include h

theorem ppB_eq : ppB d1 T1 = ppB d2 T2 := h.bytes (by omega)
theorem msgB_eq : msgB d1 T1 = msgB d2 T2 := h.bytes (by omega)
theorem idxN_eq : idxN d1 T1 = idxN d2 T2 := by unfold idxN; rw [h.wdN (by omega)]

theorem rdB_eq {l : Nat} (hl : l ≤ 1) : bytesOf d1 (rdA T1 l) 16 = bytesOf d2 (rdA T2 l) 16 :=
  h.bytes (by unfold lsO; omega)
theorem rdW_eq {l : Nat} (hl : l ≤ 1) : word128 d1 (rdA T1 l) = word128 d2 (rdA T2 l) :=
  h.w128 (by unfold lsO; omega)
theorem sibB_eq {l k : Nat} (hl : l ≤ 1) (hk : k < 16) : bytesOf d1 (sibA T1 l k) 16 = bytesOf d2 (sibA T2 l k) 16 :=
  h.bytes (by unfold lsO; omega)
theorem sibW_eq {l k : Nat} (hl : l ≤ 1) (hk : k < 16) : word128 d1 (sibA T1 l k) = word128 d2 (sibA T2 l k) :=
  h.w128 (by unfold lsO; omega)
theorem cvB_eq {l c : Nat} (hl : l ≤ 1) (hc : c < 58) : bytesOf d1 (cvA T1 l c) 16 = bytesOf d2 (cvA T2 l c) 16 :=
  h.bytes (by unfold lsO; omega)
theorem cvW_eq {l c : Nat} (hl : l ≤ 1) (hc : c < 58) : word128 d1 (cvA T1 l c) = word128 d2 (cvA T2 l c) :=
  h.w128 (by unfold lsO; omega)

theorem mdD_eq {l : Nat} (hl : l ≤ 1) (e : Nat) (msg : List UInt8) : mdD d1 T1 l e msg = mdD d2 T2 l e msg := by
  unfold mdD; rw [ppB_eq h, rdB_eq h hl]

theorem chStep_eq : chStep d1 T1 = chStep d2 T2 := by
  funext l e i f v; unfold chStep; rw [ppB_eq h]

theorem chEnd_eq {l i : Nat} (hl : l ≤ 1) (hi : i < 58) (e x : Nat) : chEnd d1 T1 l e i x = chEnd d2 T2 l e i x := by
  unfold chEnd; rw [cvB_eq h hl hi, chStep_eq h]

theorem leafB_eq {l : Nat} (hl : l ≤ 1) (e : Nat) (x : BitVec 128) : leafB d1 T1 l e x = leafB d2 T2 l e x := by
  unfold leafB
  rw [ppB_eq h, flatMap_congr2 fun i hi => chEnd_eq h hl (List.mem_range.mp hi) e (WotsCodeword.digit x i)]

theorem nodeB_eq {lv : Nat} (hlv : lv ≤ 16) (e : Nat) (cur : List UInt8) :
    nodeB d1 T1 e lv cur = nodeB d2 T2 e lv cur := by
  simp only [nodeB]; rw [ppB_eq h, sibB_eq h (l := 0) (by omega) (k := lv - 1) (by omega)]

theorem rootN_eq {n : Nat} (hn : n ≤ 16) (e : Nat) (leaf : List UInt8) :
    rootN d1 T1 e leaf n = rootN d2 T2 e leaf n :=
  foldl_congr2 rfl fun lv hlv c => nodeB_eq h (by have := List.mem_range.mp hlv; omega) e c

theorem dgB_eq : dgB d1 T1 = dgB d2 T2 := by unfold dgB; rw [idxN_eq h, msgB_eq h, mdD_eq h (by omega)]
theorem rootB_eq : rootB d1 T1 = rootB d2 T2 := by
  unfold rootB; rw [idxN_eq h, dgB_eq h, leafB_eq h (by omega), rootN_eq h (by omega)]
theorem dgT_eq : dgT d1 T1 = dgT d2 T2 := by unfold dgT; rw [rootB_eq h, idxN_eq h, mdD_eq h (by omega)]

theorem lxIdx_eq : lxIdx d1 T1 = lxIdx d2 T2 := by unfold lxIdx; rw [idxN_eq h]

section
variable [XHostV] (hc : cnt d1 = cnt d2)
include hc

theorem lxWin_eq : lxWin d1 T1 = lxWin d2 T2 := by unfold lxWin; rw [idxN_eq h, hc]
omit h in
theorem digHs_eq : digHs d1 = digHs d2 := by funext x; unfold digHs; rw [hc]

theorem layerHs_eq {l : Nat} (hl : l ≤ 1) (x : BitVec 128) (hs : List Strm) :
    layerHs d1 T1 l x hs = layerHs d2 T2 l x hs := by
  simp only [layerHs]
  refine foldl_congr2 ?_ fun c hcm a => by simp only [cvW_eq h hl (List.mem_range.mp hcm)]
  rw [rdW_eq h hl, digHs_eq hc]
  have hF : (List.range 16).foldl (fun hs k => hPush hs (nm "lx_path") [word128 d1 (sibA T1 l k)]) hs =
      (List.range 16).foldl (fun hs k => hPush hs (nm "lx_path") [word128 d2 (sibA T2 l k)]) hs :=
    foldl_congr2 rfl fun k hk a => by simp only [sibW_eq h hl (List.mem_range.mp hk)]
  rw [hF]

theorem hs0_eq : hs0 d1 T1 = hs0 d2 T2 := by unfold hs0; rw [lxIdx_eq h, lxWin_eq h hc]

/-- **`lean_xmss_hints`' model reads only the element and `count`.** -/
theorem lxHs_eq : lxHs d1 T1 = lxHs d2 T2 := by
  unfold lxHs
  rw [dgB_eq h, dgT_eq h, hs0_eq h hc, layerHs_eq h hc (l := 0) (by omega), layerHs_eq h hc (l := 1) (by omega)]

end

end

end

end X86.Pilot.NewCall0AdWitX
