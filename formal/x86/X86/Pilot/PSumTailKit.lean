module

public import X86.Pilot.PSumFree
public meta import X86.Code.F.Sumcheck_product_sumcheck_79cce789
public meta import X86.Sym

/-!
# `sumcheck::product_sumcheck`: the round's end, its environment and its writes

`w218`'s environment: the stack, `G_SPILL` (`.LCPI.Leaves_4f5325c5.5`, its words from the image), `b`'s header, `a`'s, the slot
(`ET`, `et_wf`, `et_sb`). Its writes, `b`'s header and the slot, miss every other range of `wrL` (`wr_disj`), so the
vectors other than `b` keep; `b`'s header takes `fold`'s result's words (`Mem.hdrCopy`).
-/

namespace X86.Pilot.PSumTailKit

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumStep X86.Pilot.PSumSmp X86.Pilot.PSumFreeKit X86.Pilot.PSumWalks X86.Code.F.Sumcheck_product_sumcheck_79cce789
open X86.Pilot.ADCallees (blkR ImgByte)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

theorem lcpi280 : ((X86.Code.image.find ".LCPI.Leaves_4f5325c5.5").map fun p => usizes p.1) = some 16 := by decide +kernel

section
variable [AllocModel] [XHostV]

/-- Two ranges of `wrL`: apart. -/
theorem wr_disj {m : MachineData} (hpre : Pre m) {i j : Nat} (hij : i ≠ j)
    {r r' : BitVec 64 × Nat} (hr : (wrL m)[i]? = some r) (hr' : (wrL m)[j]? = some r') {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : ¬InRange r'.1 r'.2 q := by
  have hs := (List.pairwise_append.mp hpre.sep).1
  have hn := wr_nw hpre r (List.mem_of_getElem? hr)
  have hn' := wr_nw hpre r' (List.mem_of_getElem? hr')
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact notIn_of_apart (PSumHead.sep_at hs h hr hr') hn hn' hq
  · exact notIn_of_apart (fun a b => (PSumHead.sep_at hs h hr' hr b a).symm) hn hn' hq

/-- The table apart from a range of `wrL`. -/
theorem t280_wr {m : MachineData} (hpre : Pre m) {j : Nat} {r : BitVec 64 × Nat}
    (hr : (wrL m)[j]? = some r) (h0 : 0 < r.2) : Apart T280 16 r.1 r.2 :=
  ADEqT.apart_img lcpi280 (by decide) (by decide) hpre.imgSep (List.mem_append_left _ (List.mem_of_getElem? hr))
    (wr_nw hpre r (List.mem_of_getElem? hr)) h0

/-- The round's end's environment. -/
abbrev ET (m : MachineData) (st : MachineState) : Env :=
  Env.ofMachine st.data [(r0 m, 232), (T280, 16), (bV m, 24), (aV m, 24), (outP m, 72)] (fun _ => 0) 0

omit [XHostV] in
/-- **`b`'s header a copy of `fold`'s result's**: the vectors with `b` for the result. -/
theorem _root_.X86.Pilot.PSumCuts.Mem.hdrCopy {m : MachineData} {d : DataMem}
    (hm : Mem m d [aV m, sV m, pV m, oV m]) (h0 : word d (bV m) = word d (oV m))
    (h8 : ptrAt d (bV m) = ptrAt d (oV m)) (h16 : lenAt d (bV m) = lenAt d (oV m)) : Mem m d (vs0 m) := by
  have hc : capAt d (bV m) = capAt d (oV m) := by unfold capAt; rw [h0]
  have hbl : blkR d (bV m) 16 = blkR d (oV m) 16 := by simp only [blkR, blkAt, hc, h8]
  have ho := hm.vec (oV m) (by simp)
  have hvb : VecAt d (bV m) 16 := by
    refine ⟨by rw [h16, hc]; exact ho.le, by rw [hc]; exact ho.capOk, fun hc0 => ?_⟩
    rw [hc] at hc0 ⊢
    rw [h8]
    obtain ⟨o1, o2, o3, o4, o5, -⟩ := ho.own hc0
    refine ⟨o1, o2, o3, o4, o5, ?_⟩
    have h := (List.pairwise_append.mp hm.sep).2.2 (bV m, 24) (by simp [wrL]) (blkR d (oV m) 16) (by simp)
    simp only [blkR, blkAt, hc0, ↓reduceIte] at h
    exact (h (by simp) (by have := ho.capOk; omega)).symm
  have hp : [blkR d (aV m) 16, blkR d (sV m) 16, blkR d (pV m) 16, blkR d (oV m) 16].Perm
      [blkR d (aV m) 16, blkR d (oV m) 16, blkR d (sV m) 16, blkR d (pV m) 16] := by
    exact List.Perm.cons _ (List.perm_append_singleton (blkR d (oV m) 16) [blkR d (sV m) 16, blkR d (pV m) 16])
  refine ⟨fun v hv => ?_, hm.ps, ?_, fun v hv => ?_, hm.ground, hm.n4⟩
  · simp only [vs0, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hm.vec _ (by simp)
    · exact hvb
    · exact hm.vec _ (by simp)
    · exact hm.vec _ (by simp)
  · show X86.Pilot.ADCallees.Sep (wrL m ++ [blkR d (aV m) 16, blkR d (bV m) 16, blkR d (sV m) 16, blkR d (pV m) 16])
    rw [hbl]
    exact (List.Perm.pairwise_iff (fun h hy hx => (h hx hy).symm) (hp.append_left _)).mp hm.sep
  · simp only [vs0, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hm.nb _ (by simp)
    · rw [hbl]; exact hm.nb _ (by simp)
    · exact hm.nb _ (by simp)
    · exact hm.nb _ (by simp)

end

end

end X86.Pilot.PSumTailKit
