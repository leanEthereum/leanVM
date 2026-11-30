module

public import X86.Pilot.PSumFree
public meta import X86.Code.F.Sumcheck_product_sumcheck
public meta import X86.Sym

/-!
# `sumcheck::product_sumcheck`: the round's end, its environment and its writes

`w218`'s environment: the stack, `G_SPILL` (`.LCPI280_0`, its words from the image), `b`'s header, `a`'s, the slot
(`ET`, `et_wf`, `et_sb`). Its writes, `b`'s header and the slot, miss every other range of `wrL` (`wr_disj`), so the
vectors other than `b` keep; `b`'s header takes `fold`'s result's words (`Mem.hdrCopy`).
-/

namespace X86.Pilot.PSumTailKit

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumStep X86.Pilot.PSumSmp X86.Pilot.PSumFreeKit X86.Pilot.PSumWalks X86.Code.F.Sumcheck_product_sumcheck
open X86.Pilot.ADCallees (blkR ImgByte)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

theorem lcpi280 : ((X86.Code.image.find ".LCPI280_0").map fun p => usizes p.1) = some 16 := by decide +kernel

section
variable [AllocModel] [XHost]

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

/-- `G_SPILL`'s copy here: its bytes from the image, kept at every cut. -/
theorem t280 {m : MachineData} (hpre : Pre m) {d : DataMem} (hfr : SameOutside m.dmem d (Wr m))
    (hko : KeptOut m.dmem d (Blk0 m)) :
    Mapped d T280 16 ∧ word d T280 = BitVec.ofNat 64 G0 ∧ word d (T280 + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1 := by
  have hb : BytesAt m.dmem T280 ImageFacts.gSpill := Loaded.bytesAt hpre.img (by decide +kernel)
  have hM := Mapped.of_bytesAt hb
  have himg : ∀ i < 16, ImgByte (T280 + BitVec.ofNat 64 i) := fun i hi => ADEqT.imgByte_of lcpi280 (by decide) hi
  have hn : ∀ i < 16, ¬Wr m (T280 + BitVec.ofNat 64 i) := fun i hi hw => by
    obtain ⟨h1, h2⟩ := img_notWr hpre (himg i hi)
    rcases hw with hw | hw | hw
    · exact h1 hw
    · exact h2 hw
    · have := hM i hi; rw [hw] at this; exact absurd this (by simp)
  obtain ⟨g0, g1⟩ := ImageFacts.gSpill_words hb
  refine ⟨fun i hi => hko _ (img_notWr hpre (himg i hi)).2 (hM i hi), ?_, ?_⟩
  · rw [hfr.word (a := T280) fun i hi => hn i (by omega)]
    exact g0
  · rw [hfr.word (a := T280 + BitVec.ofNat 64 8) fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hn _ (by omega)]
    exact g1

/-- The table apart from a range of `wrL`. -/
theorem t280_wr {m : MachineData} (hpre : Pre m) {j : Nat} {r : BitVec 64 × Nat}
    (hr : (wrL m)[j]? = some r) (h0 : 0 < r.2) : Apart T280 16 r.1 r.2 :=
  ADEqT.apart_img lcpi280 (by decide) (by decide) hpre.imgSep (List.mem_append_left _ (List.mem_of_getElem? hr))
    (wr_nw hpre r (List.mem_of_getElem? hr)) h0

/-- The round's end's environment. -/
abbrev ET (m : MachineData) (st : MachineState) : Env :=
  Env.ofMachine st.data [(r0 m, 232), (T280, 16), (bV m, 24), (aV m, 24), (outP m, 72)] (fun _ => 0) 0

theorem et_wf {m : MachineData} (hpre : Pre m) {st : MachineState} (bd : Body m st) : (ET m st).WF := by
  obtain ⟨hsp, hhi, -, hr, hs, hsz, -⟩ := geo hpre
  have hk : KS = 856 := rfl
  have hw := hpre.wMap
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hw
  obtain ⟨⟨oM, oN⟩, -, ⟨aM, aN⟩, ⟨bM, bN⟩⟩ := hw
  have tS := t280_wr hpre (j := 0) rfl (by simp [Stack])
  have tB := t280_wr hpre (j := 4) rfl (by simp)
  have tA := t280_wr hpre (j := 3) rfl (by simp)
  have tO := t280_wr hpre (j := 1) rfl (by simp)
  have hs0 := (List.pairwise_append.mp hpre.sep).1
  have sB : Apart (Stack m).1 (Stack m).2 (bV m) 24 := PSumHead.sep_at hs0 (i := 0) (j := 4) (by decide) rfl rfl
    (by simp [Stack]) (by simp)
  have sA : Apart (Stack m).1 (Stack m).2 (aV m) 24 := PSumHead.sep_at hs0 (i := 0) (j := 3) (by decide) rfl rfl
    (by simp [Stack]) (by simp)
  have sO : Apart (Stack m).1 (Stack m).2 (outP m) 72 := PSumHead.sep_at hs0 (i := 0) (j := 1) (by decide) rfl rfl
    (by simp [Stack]) (by simp)
  have aB : Apart (aV m) 24 (bV m) 24 := PSumHead.sep_at hs0 (i := 3) (j := 4) (by decide) rfl rfl (by simp) (by simp)
  have oB : Apart (outP m) 72 (bV m) 24 := PSumHead.sep_at hs0 (i := 1) (j := 4) (by decide) rfl rfl (by simp)
    (by simp)
  have oA : Apart (outP m) 72 (aV m) 24 := PSumHead.sep_at hs0 (i := 1) (j := 3) (by decide) rfl rfl (by simp)
    (by simp)
  have tN := (hpre.tbls PSumWalks.tL (by simp)).1
  unfold Apart at tS tB tA tO sB sA sO aB oB oA
  unfold NoWrap at tN
  rw [hs, hsz] at tS sB sA sO
  have tM := (t280 hpre bd.fr bd.ko).1
  refine Env.wf_of ⟨r0_ok hpre bd, ⟨tM, tN⟩, ⟨mapped_wr hpre bd (r := (bV m, 24)) (by simp [wrL]) bM, bN⟩,
    ⟨mapped_wr hpre bd (r := (aV m, 24)) (by simp [wrL]) aM, aN⟩,
    ⟨mapped_wr hpre bd (r := (outP m, 72)) (by simp [wrL]) oM, oN⟩, trivial⟩ ?_
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons ?_ List.Pairwise.nil))))
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · show Apart (r0 m) 232 T280 16; unfold Apart; rw [hr]; omega_only [tS, hsp, hhi, hk]
    · show Apart (r0 m) 232 (bV m) 24; unfold Apart; rw [hr]; omega_only [sB, hsp, hhi, hk]
    · show Apart (r0 m) 232 (aV m) 24; unfold Apart; rw [hr]; omega_only [sA, hsp, hhi, hk]
    · show Apart (r0 m) 232 (outP m) 72; unfold Apart; rw [hr]; omega_only [sO, hsp, hhi, hk]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · show Apart T280 16 (bV m) 24; unfold Apart; omega_only [tB]
    · show Apart T280 16 (aV m) 24; unfold Apart; omega_only [tA]
    · show Apart T280 16 (outP m) 72; unfold Apart; omega_only [tO]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · show Apart (bV m) 24 (aV m) 24; unfold Apart; omega_only [aB]
    · show Apart (bV m) 24 (outP m) 72; unfold Apart; omega_only [oB]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    show Apart (aV m) 24 (outP m) 72; unfold Apart; omega_only [oA]
  · intro e he
    cases he

/-- `S218` matches a cut's machine (`b`'s header in RBX, `a`'s in R13). -/
theorem et_sb {m : MachineData} (hpre : Pre m) {st : MachineState} (bd : Body m st)
    (hbx : reg st.data .rbx = bV m) (h13 : reg st.data .r13 = aV m) : Match (ET m st) S218 st.data := by
  have hsp : rspOf st.data = r0 m + BitVec.ofNat 64 16 := bd.rsp.trans (b_r0 m)
  have h0 : Match (ET m st) (init [232, 16, 24, 24, 72] [(.rsp, .ptr 0 16)] [(tL, 1)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 16).symm, trivial⟩ ⟨rfl, trivial⟩
      trivial trivial
  obtain ⟨tM, t0, t1⟩ := t280 hpre bd.fr bd.ko
  have tal := (hpre.tbls PSumWalks.tL (by simp)).2.1
  refine ((((h0.withAlign (r := 0) (k := 4) (r0_al hpre)).withAlign (r := 1) (k := 4) ?_).withKnownWords ?_).withAlias
    (x := .reg .rbx) (r := 2) (o := 0) ?_ |>.withAlias (x := .reg .r13) (r := 3) (o := 0) ?_).withAlias
    (x := .load 0 48 8) (r := 4) (o := 0) ?_
  · rw [Env.base_eq (r := 1) rfl]; exact tal
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨rfl, T280, 16, rfl, tM.shift (by decide), by rw [BitVec.add_zero]; exact t0⟩
    · exact ⟨rfl, T280, 16, rfl, tM.shift (by decide), t1⟩
  · rw [Env.base_eq (r := 2) rfl]; show reg st.data .rbx = _; rw [hbx]; simp
  · rw [Env.base_eq (r := 3) rfl]; show reg st.data .r13 = _; rw [h13]; simp
  · rw [Env.base_eq (r := 4) rfl]
    show (ET m st).load 0 (32 + 16) 8 = _
    rw [load_eq (r := 0) rfl (r0_ok hpre bd).1 (by decide), r0_add,
      bd.ws (32, outP m) (List.mem_append_right _ (by simp [rWs]))]
    simp

omit [XHost] in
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
