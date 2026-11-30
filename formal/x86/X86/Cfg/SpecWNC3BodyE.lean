module

public import X86.Cfg.SpecWNC3BodyKit2
public import X86.Cfg.SpecWMapSumsKit
public import X86.Cfg.SpecWLeaf
public import X86.Pilot.NC3BodyS298
public import X86.Pilot.NC3BodyS327

/-!
# `product::polynomial`'s fold body, every step's writes confined: the `map_sums`, the sums chunks

The pilot's `s298` (`astep`: `map_sums` its frame and output, below the frame's top (`covLo`); `bstep`) and `s327`
(`cstep`: `mul_unreduced` into the frame; `xstep`: the XOR into the sums, fresh since the task's head (`covBlk`))
over `wstepX Alloc.Reg (Wt m)`.
-/

namespace X86.Pilot.NC3BodyS298Call

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyKit2 X86.Pilot.NC3BodyIface
open X86.Pilot.NC3BodyS298Defs X86.Pilot.NC3BodyS298Walks X86.Pilot.NC3BodyS298Val

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **`map_sums` number `v`**: from its head to the call and back, `block[64 v ..]` the model's. -/
theorem astepW {k : Nat} (hp : Placed code k)
  (hms : SpecWX Alloc.Reg (Labels.label msL) MapSums.Pre MapSums.Wt MapSums.Post)
    {m : MachineData} (hpre : Pre m) (hb : BPS298 m) {c : Cf} {i j : Nat} {d0 : DataMem} {sp bp : BitVec 64}
    {v : Nat} (st : MachineState) (hH : H298 k c m i j d0 sp bp v st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (C312 k c m i j d0 sp bp v) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hH.kt.bk
  have hI := hB.it
  have hk := hI.fx.cf.kept
  have hv := hH.lv
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 312)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SA0 st.data := by match_auto using [SA0, fr] [hI.rsp, hI.fx.rbp]
  have hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (38400 - 8 * v) := by
    rw [hH.rcx, show 38400 - 8 * v = 38400 - 8 * v from rfl]
  have hr15v : r15S.eval E = BitVec.ofNat 64 (38400 - 8 * (v + 1)) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 18446744073709551608) = _
    rw [hrcx, r15_val hv]
  ok_split NC3BodyS298Walks.wA_ok with r150 hc hdi hsi h8 h9 h12 h15 hkp h224 hww hrg
  unfold kp at hkp
  walk_leavesWX hp NC3BodyS298Walks.wA hwf
    (allWithin_box NC3BodyS298Walks.wA NC3BodyS298Walks.wA_w (r := 0) (lo := 0) (hi := 35584) rfl (by decide)
      (covF hpre))
    hH.pc hm [] as st1 hm1 hc1 hpc1
  · have h1 := hc1.1
    change CmpOp.apply .eq .W64 (r15S.eval E) (BitVec.ofNat 64 18446744073709551600) = true at h1
    rw [hr15v] at h1
    simp only [CmpOp.apply, low_W64, r15_ne hv] at h1
    exact absurd h1 (by decide)
  unfold NC3Walks.callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hX1 : ∀ p, limF m [(0, 24, 32), (0, 224, 232)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hA1 := av_lim (m := m) (lim := [(0, 24, 32), (0, 224, 232)]) (by decide) (by decide) (by decide)
  have hL1 : ∀ p, limF m [(0, 24, 32), (0, 224, 232)] p →
      ((F m).toNat + 24 ≤ p.toNat ∧ p.toNat < (F m).toNat + 32) ∨
      ((F m).toNat + 224 ≤ p.toNat ∧ p.toNat < (F m).toNat + 232) := fun p ⟨q, hq, a, b⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp only at a b <;> omega
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    (reg_of hm1 hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)
  have hkp' : ∀ q ∈ [Reg64.rbx, .r13, .r14, .rdx, .rcx], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm1 hkp hq
  have hF1 := fx_keep hpre hI.fx hI.k0 hf1 (fun p hp => .inl (hX1 p hp)) hrbp1 (hkp' .rbx (by simp))
    (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm1.df hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 hsp).trans (eval_ptr rfl 24)
  have hsp1n : (rspOf st1.data).toNat = (F m).toNat + 24 := by rw [hsp1, f_add hpre (by decide)]
  have hk01 : Kept m.dmem st1.data.dmem := hk.trans hk1
  -- The arguments.
  have hmA : MapSums.mapsA st1.data = mpP m := by
    rw [MapSums.mapsA, reg_of hm1 hdi]
    show E.load 0 184 8 = _
    rw [load_eq rfl hmF (by decide)]; exact hH.kt.w184
  have hnO : MapSums.nOf st1.data = (mN m).toNat := by
    rw [MapSums.nOf, reg_of hm1 hsi]
    show (E.load 0 176 8).toNat = _
    rw [load_eq rfl hmF (by decide)]; exact congrArg BitVec.toNat hH.kt.w176
  have hwA : MapSums.wordsA st1.data = bp + BitVec.ofNat 64 (64 * v) := by
    rw [MapSums.wordsA, hkp' .rdx (by simp)]; exact hH.rdx
  have hlen : MapSums.lenOf st1.data = 38400 - 8 * v := by
    rw [MapSums.lenOf, hkp' .rcx (by simp), hrcx]
    simp only [BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  have hs : MapSums.sOf st1.data = 192 := by rw [MapSums.sOf, reg_of hm1 h8]; rfl
  have hoA : MapSums.outA st1.data = F m + BitVec.ofNat 64 (10984 + 1024 * v) := by
    rw [MapSums.outA, reg_of hm1 h9]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 10952) (BinOp.apply .add .W64 ((Sym.ptr 0 32).eval E)
      (st.data.regs.get64 .r12)) = _
    have hp32 : (Sym.ptr 0 32).eval E = F m + BitVec.ofNat 64 32 := eval_ptr rfl 32
    rw [hp32, hH.r12]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [bvadd, BitVec.add_comm, bvadd, show 32 + 1024 * v + 10952 = 10984 + 1024 * v by omega]
  have hFb : (MapSums.Fb st1.data).toNat = (F m).toNat - 6448 := by
    rw [MapSums.Fb, BitVec.toNat_sub, hsp1n, BitVec.toNat_ofNat]; omega
  have hoAn : (F m + BitVec.ofNat 64 (10984 + 1024 * v)).toNat = (F m).toNat + 10984 + 1024 * v := by
    rw [f_add hpre (o := 10984 + 1024 * v) (by omega)]; omega
  have hwAn : (bp + BitVec.ofNat 64 (64 * v)).toNat = bp.toNat + 64 * v := by
    have := hB.bnb.nw; unfold NoWrap at this; exact toNat_add_ofNat _ _ (by omega)
  -- Places.
  have bnw := hB.bnb.nw
  have mnw := hb.maps.nw
  have mK := hb.maps.k
  have t1nw := hb.t1.nw
  have t2nw := hb.t2.nw
  have t1K := hb.t1.k
  have t2K := hb.t2.k
  have bK := fresh_apart hB.bnb.fresh hB.bnb.nw (hpre.kMap.of_kept hI.k0) (by decide) (by unfold KN; omega)
  have mB := fresh_apart hB.bnb.fresh hB.bnb.nw (hb.maps.map.of_kept hI.k0) (by decide) (by have := hb.mPos; omega)
  unfold NoWrap at bnw mnw t1nw t2nw
  unfold Apart KN at mK t1K t2K bK
  unfold Apart at mB
  have hN := hb.mLe
  have hNp := hb.mPos
  -- What the walk and the callee write.
  have hXc : ∀ p, (InRange (MapSums.Fb st1.data) 6472 p ∨ InRange (MapSums.outA st1.data) 1024 p) →
      ((F m).toNat - 6448 ≤ p.toNat ∧ p.toNat < (F m).toNat + 24) ∨
      ((F m).toNat + 10984 + 1024 * v ≤ p.toNat ∧ p.toNat < (F m).toNat + 10984 + 1024 * v + 1024) := fun p h => by
    rcases h with h | h
    · rw [inRange_iff (by rw [hFb]; omega_only [g1, g2, g3, g4, g5]), hFb] at h
      exact .inl ⟨h.1, by omega_only [h, g1]⟩
    · rw [hoA, inRange_iff (by rw [hoAn]; omega_only [hnF, hv]), hoAn] at h
      exact .inr h
  have hXZ : ∀ p, (limF m [(0, 24, 32), (0, 224, 232)] p ∨ InRange (MapSums.Fb st1.data) 6472 p ∨
      InRange (MapSums.outA st1.data) 1024 p) → Z m d0 p ∧ (Lo m p → Av m p) ∧ Lo m p ∧
      (((F m).toNat - 6448 ≤ p.toNat ∧ p.toNat < (F m).toNat + 32) ∨
        ((F m).toNat + 224 ≤ p.toNat ∧ p.toNat < (F m).toNat + 232) ∨
        ((F m).toNat + 10984 + 1024 * v ≤ p.toNat ∧ p.toNat < (F m).toNat + 10984 + 1024 * v + 1024)) :=
    fun p h => by
      rcases h with h | h
      · have := hL1 p h
        exact ⟨.inl (hX1 p h), fun _ => hA1 p h, (hX1 p h).1, by omega_only [this, g1]⟩
      · have := hXc p h
        have hlo : Lo m p := by unfold Lo; omega_only [this, g1, hv]
        exact ⟨.inl ⟨hlo, by unfold Cs; omega_only [this, g1, hv]⟩,
          fun _ => by unfold Av; omega_only [this, g1, hv],
          hlo, by omega_only [this, g1, hv]⟩
  have hro : ∀ (a : BitVec 64) (n : Nat), a.toNat + n ≤ 2 ^ 64 →
      (a.toNat + n ≤ (T0 m).toNat ∨ (T0 m).toNat + (stack + 43856 + 8) ≤ a.toNat) →
      ∀ o < n, ¬limF m [(0, 24, 32), (0, 224, 232)] (a + BitVec.ofNat 64 o) := fun a n hn ha o ho hl => by
    have h1 := (hX1 _ hl).1
    unfold Lo at h1
    rw [toNat_add_ofNat _ _ (by omega)] at h1
    omega_only [h1, ha, ho, g1, g2, g3, g4]
  -- The precondition.
  have hP : MapSums.Pre st1.data := by
    refine ⟨by rw [hsp1n]; omega_only [g1], by rw [hsp1n]; omega_only [g0], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, by rw [hs]; decide, by rw [hs]; decide, by rw [hlen]; omega, ?_, ?_, ?_, hb.t1Al, ?_, ?_, ?_, ?_,
      ?_, ?_, hb.t12, hm1.df.trans (hI.fx.cf.df.trans hpre.df)⟩
    · exact (mapped_sub hpre.kMap hpre.kNw (by rw [hFb]; omega_only [g1])
        (by rw [hFb]; unfold KN; omega_only [g1, g2, g3, g4]))
        |>.of_kept hk01
    · unfold NoWrap; rw [hFb]; omega_only [g1, g2, g3, g4, g5]
    · rw [hmA, hnO]; exact hb.maps.map.of_kept hk01
    · rw [hmA, hnO]; exact hb.maps.nw
    · rw [hwA, hlen]
      exact (mapped_sub hB.bnb.map hB.bnb.nw (by rw [hwAn]; omega) (by rw [hwAn]; omega)).of_kept hk1
    · rw [hwA, hlen]; unfold NoWrap; rw [hwAn]; omega
    · rw [hoA]; exact (mapped_sub hmF (by unfold NoWrap; exact hnF) (by rw [hoAn]; omega) (by rw [hoAn]; omega))
        |>.of_kept hk1
    · rw [hoA]; unfold NoWrap; rw [hoAn]; omega
    · rw [hmA, hnO]; unfold Apart; rw [hFb]; omega_only [mK, g1, g2, g3, g4]
    · rw [hwA, hlen]; unfold Apart; rw [hFb, hwAn]; omega_only [bK, g1, g2, g3, g4, hv]
    · rw [hoA]; unfold Apart; rw [hFb, hoAn]; omega
    · rw [hmA, hnO, hwA, hlen]; unfold Apart; rw [hwAn]; omega_only [mB, hv]
    · rw [hmA, hnO, hoA]; unfold Apart; rw [hoAn]; omega_only [mK, g1, g2, g3, g4, hv]
    · rw [hwA, hlen, hoA]; unfold Apart; rw [hwAn, hoAn]; omega_only [bK, g1, g2, g3, g4, hv]
    · rw [hs, hnO, hlen]; intro _; omega_only [hN, hv]
    · intro o ho
      rw [hf1 _ (hro _ 32 t1nw (by omega_only [t1K]) o (by rw [TransposeBytes.t1Bytes_length] at ho; exact ho)),
        rdIB hpre hI hb.t1 (by rw [TransposeBytes.t1Bytes_length] at ho; exact ho)]
      exact hb.t1At o ho
    · exact hb.t1.nw
    · unfold Apart; rw [hFb]; omega_only [t1K, g1, g2, g3, g4]
    · rw [hoA]; unfold Apart; rw [hoAn]; omega_only [t1K, g1, g2, g3, g4, hv]
    · intro o ho
      rw [hf1 _ (hro _ 8 t2nw (by omega_only [t2K]) o (by rw [TransposeBytes.t2Bytes_length] at ho; exact ho)),
        rdIB hpre hI hb.t2 (by rw [TransposeBytes.t2Bytes_length] at ho; exact ho)]
      exact hb.t2At o ho
    · exact hb.t2.nw
    · unfold Apart; rw [hFb]; omega_only [t2K, g1, g2, g3, g4]
    · rw [hoA]; unfold Apart; rw [hoAn]; omega_only [t2K, g1, g2, g3, g4, hv]
  refine CallFrame.stepWX (env := E) hF1.cf hpc1 hms hP
    (fun p h => covLo hpre p (hXZ p (.inr h)).2.2.1) (fun d' hq => ⟨hq.2.1, hq.2.2⟩)
    (ws_avoidZ hpre hI.k0 fun p hp => (hXZ p (.inr hp)).1) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  have hf2 : SameOutside st.data.dmem st2.data.dmem (fun p => limF m [(0, 24, 32), (0, 224, 232)] p ∨
      InRange (MapSums.Fb st1.data) 6472 p ∨ InRange (MapSums.outA st1.data) 1024 p) :=
    (hf1.trans hq.2.1).mono fun _ h => h
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hq.2.2.2.1
  have kw : ∀ o, o + 8 ≤ 35584 → (32 ≤ o ∧ o + 8 ≤ 224 ∨ 232 ≤ o ∧ o + 8 ≤ 10984 + 1024 * v ∨
      10984 + 1024 * v + 1024 ≤ o) → fw m st2.data.dmem o = fw m st.data.dmem o :=
    fun o h1 h2 => fw_keep hpre hf2 h1 fun p hp => by have := (hXZ p hp).2.2.2; omega_only [this, h2]
  have hbk := bk_keep hpre hB hf2 (fun p h => (hXZ p h).1) (fun p h hl => (hXZ p h).2.1 hl)
    (by rw [rsp_back hsp1 hsp2]) (by rw [hcs2 .rbp rfl]; exact hrbp1) (by rw [hcs2 .rbx rfl]; exact hkp' .rbx (by simp))
    (by rw [hcs2 .r13 rfl]; exact hkp' .r13 (by simp)) (by rw [hcs2 .r14 rfl]; exact hkp' .r14 (by simp))
    (hcf2.df.trans hI.fx.cf.df.symm) hk2
  have hns : ∀ p, (limF m [(0, 24, 32), (0, 224, 232)] p ∨ InRange (MapSums.Fb st1.data) 6472 p ∨
      InRange (MapSums.outA st1.data) 1024 p) → ¬InRange sp 49152 p := fun p h hs => by
    obtain ⟨b, hb', rfl⟩ := in_off hs
    exact stk_some hpre hI.k0 (hXZ _ h).2.2.1 (hB.snb.fresh b hb')
  have hnb : ∀ p, (limF m [(0, 24, 32), (0, 224, 232)] p ∨ InRange (MapSums.Fb st1.data) 6472 p ∨
      InRange (MapSums.outA st1.data) 1024 p) → ¬InRange bp 307200 p := fun p h hs => by
    obtain ⟨b, hb', rfl⟩ := in_off hs
    exact stk_some hpre hI.k0 (hXZ _ h).2.2.1 (hB.bnb.fresh b hb')
  have hW1 : ∀ o, o + 8 ≤ 35584 → fw m st1.data.dmem o = (loadSym NC3BodyS298Walks.wA.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 35584) (by rw [hrg]; rfl) rfl ho
  refine ⟨hpc2, kt_of hH.kt hbk fun o ho => kw o (by omega) (by omega), acc_keep hH.acc hB.snb.nw hf2 hns, hv, ?_,
    ?_, ?_,
    bitsT_keep hH.bits (.inr ⟨rfl, rfl⟩) hB.bnb.nw hf2 hnb, fun e he h hh => ?_⟩
  · rw [hcs2 .r12 rfl, reg_of hm1 h12]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 1024) (st.data.regs.get64 .r12) = _
    rw [hH.r12, r12_val]
  · rw [hcs2 .r15 rfl, reg_of hm1 h15, hr15v]
  · rw [fw_keep hpre hq.2.1 (by decide) fun p hp => by have := hXc p hp; omega_only [this, hv], hW1 224 (by decide),
      h224]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 64) = _
    rw [hH.rdx]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [bvadd, show 64 * v + 64 = 64 * (v + 1) by omega]
  by_cases hlt : e < 64 * v
  · exact (kw _ (by omega) (by omega)).trans (hH.blk e hlt h hh)
  have hn : e - 64 * v < 64 := by omega
  have hmap2 : Mapped st2.data.dmem (MapSums.outA st1.data) 1024 := by
    rw [hoA]
    exact (mapped_sub hmF (by unfold NoWrap; exact hnF) (by rw [hoAn]; omega) (by rw [hoAn]; omega)).of_kept hk2
  have hmat : ∀ i < (mN m).toNat, ∀ r < 16, MapSums.matW st1.data i r = matW m i r := fun i hi r hr => by
    unfold MapSums.matW matW
    rw [hmA, hf1.word fun b hb hx => hro _ (128 * (mN m).toNat) mnw (by omega_only [mK]) (128 * i + 8 * r + b)
      (by omega) (by rw [bvadd] at hx; exact hx)]
    exact rdIW hpre hI hb.maps (by omega)
  have hsrc : ∀ i < (mN m).toNat, ∀ n < 64, MapSums.srcB st1.data i n = srcB m j i v n := fun i hi n hn' => by
    unfold MapSums.srcB
    rw [hwA, hs, MapSums.memByte_same hf1 fun hx => stk_some hpre hI.k0 (hX1 _ (by rw [bvadd] at hx; exact hx)).1
      (hB.bnb.fresh _ (show 64 * v + (8 * 192 * i + n) < 307200 by omega))]
    exact src_val hH.bits hB.bnb.map hB.bnb.nw (by omega) hv hn'
  unfold fw
  rw [show F m + BitVec.ofNat 64 (10984 + 16 * e + 8 * h) =
      MapSums.outA st1.data + BitVec.ofNat 64 (16 * (e - 64 * v) + 8 * h) by
    rw [hoA, bvadd, show 10984 + 1024 * v + (16 * (e - 64 * v) + 8 * h) = 10984 + 16 * e + 8 * h by omega],
    blk_val hq.1 hmap2 hnO hmat hsrc hn hh, show 64 * v + (e - 64 * v) = e by omega]

end

end

end X86.Pilot.NC3BodyS298Call

namespace X86.Pilot.NC3BodyS298Next

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyKit2 X86.Pilot.NC3BodyIface
open X86.Pilot.NC3BodyS298Defs X86.Pilot.NC3BodyS298Walks

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **After `map_sums` number `v`**: the next, or the weight and sums chunk 0. -/
theorem bstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hb : BPS298 m) {c : Cf} {i j : Nat}
    {d0 : DataMem} {sp bp : BitVec 64} {v : Nat} (st : MachineState) (hH : C312 k c m i j d0 sp bp v st) :
    Eventually (wstepX Alloc.Reg (Wt m))
      (fun st' => H298 k c m i j d0 sp bp (v + 1) st' ∨ (v = 23 ∧ H327 k c m i j d0 sp bp 0 st'))
      st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hH.kt.bk
  have hI := hB.it
  have hk := hI.fx.cf.kept
  have hv := hH.lv
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  have hjt : j < (tkN m).toNat := Nat.lt_of_lt_of_le hB.lt (hb.tLen i hI.ge hI.lt)
  have cN := hb.clo.nw
  have tN := hb.tks.nw
  have cK := hb.clo.k
  have tK := hb.tks.k
  have tC := hb.tC
  unfold NoWrap at cN tN
  unfold Apart KN at cK tK
  unfold Apart at tC
  have htj : (tkP m + BitVec.ofNat 64 (16 * j)).toNat = (tkP m).toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
  have hmC : Mapped st.data.dmem (fcP m) 32 := hb.clo.map.of_kept hk
  have hmT : Mapped st.data.dmem (tkP m + BitVec.ofNat 64 (16 * j)) 16 :=
    (mapped_sub hb.tks.map hb.tks.nw (by rw [htj]; omega) (by rw [htj]; omega)).of_kept hk
  have hnT : (tkP m + BitVec.ofNat 64 (16 * j)).toNat + 16 ≤ 2 ^ 64 := by rw [htj]; omega
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56), (fcP m, 32), (tkP m + BitVec.ofNat 64 (16 * j), 16)]
    (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have h88 : E.load 0 88 8 = fcP m := by rw [load_eq rfl hmF (by decide)]; exact hI.fx.c88
  have h96 : E.load 0 96 8 = BitVec.ofNat 64 j := by rw [load_eq rfl hmF (by decide)]; exact hB.w96
  have hc16 : E.load 2 16 8 = tkP m := by
    rw [load_eq (r := 2) rfl hmC (by decide)]; exact rdIW hpre hI hb.clo (by decide)
  have hc24 : E.load 2 24 8 = tkN m := by
    rw [load_eq (r := 2) rfl hmC (by decide)]; exact rdIW hpre hI hb.clo (by decide)
  have hm0 : Match E (fr [32, 16]) st.data := by match_auto using [fr] [hI.rsp, hI.fx.rbp]
  have hm1 : Match E ((fr [32, 16]).withAlias (.load 0 88 8) 2 0) st.data := hm0.withAlias (by
    rw [Env.base_eq (b := fcP m) (n := 32) rfl]
    show E.load 0 88 8 = _
    rw [h88, BitVec.ofInt_ofNat, BitVec.add_zero])
  have hm : Match E SB0 st.data := hm1.withAlias (by
    rw [tkS_eq, Env.base_eq (b := tkP m + BitVec.ofNat 64 (16 * j)) (n := 16) rfl]
    show BinOp.apply .add .W64 (E.load 2 16 8) (BinOp.apply .shl .W64 (E.load 0 96 8) (BitVec.ofNat 64 4)) = _
    rw [hc16, h96, shl4 (by omega), BitVec.ofInt_ofNat, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64])
  ok_split NC3BodyS298Walks.wB_ok with f0 cx0 dx0 kp0 ww0 rg0 f2 r12 r15 kp2 ws2 ww2 rg2
  unfold frOk at f0 f2
  ok_split f0 with sp0 bp0
  ok_split f2 with sp2 bp2
  unfold kp at kp0 kp2
  have hcv : ∀ b : Bool, cV.eval E = b → (b = true ↔ v ≠ 23) := fun b h => by
    have e : cV.eval E = !(BitVec.ofNat 64 (1024 * (v + 1)) == BitVec.ofNat 64 24576) := by
      show (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 24576))) = _
      rw [hH.r12]
      rfl
    rw [← h, e, v_eq hv]
    simp
  walk_leavesWX hp NC3BodyS298Walks.wB hwf
    (allWithin_box NC3BodyS298Walks.wB NC3BodyS298Walks.wB_w (r := 0) (lo := 0) (hi := 35584) rfl (by decide)
      (covF hpre))
    hH.pc hm []
  · -- The next `map_sums`.
    have hf := frW hm' hwf ww0 (m := m) (sz := 35584) rfl (by decide)
    have hno : ∀ p, ¬limF m [] p := fun p ⟨q, hq, _⟩ => by simp at hq
    have hwd : ∀ a, word st'.data.dmem a = word st.data.dmem a := fun a => hf.word fun _ _ h => hno _ h
    have hkp : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm' kp0 hq
    have hbk := bk_keep hpre hB hf (fun p h => absurd h (hno p)) (fun p h => absurd h (hno p))
      ((reg_of hm' sp0).trans (eval_ptr rfl 32)) ((reg_of hm' bp0).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm))
      (hkp .rbx (by simp)) (hkp .r13 (by simp)) (hkp .r14 (by simp)) hm'.df (hm'.kept hwf)
    have h1 := (hcv _ hc.1).mp rfl
    refine .done _ (.inl ⟨hpc', kt_of hH.kt hbk fun o _ => hwd _, fun w hw => (hwd _).trans (hH.acc w hw),
      by omega, ?_, ?_, by rw [hkp .r12 (by simp), hH.r12, show 1024 * (v + 1) = 1024 * v + 1024 by omega],
      fun t w a b c => (hwd _).trans (hH.bits t w a b c), fun e he h hh => (hwd _).trans (hH.blk e he h hh)⟩)
    · rw [reg_of hm' cx0]
      show st.data.regs.get64 .r15 = _
      rw [hH.r15, show 38400 - 8 * (v + 1) = 38400 - 8 * v - 8 by omega]
    · rw [reg_of hm' dx0]
      show E.load 0 224 8 = _
      rw [load_eq rfl hmF (by decide), show 64 * (v + 1) = 64 * v + 64 by omega]
      exact hH.w224
  · -- `j ≥ tasks.len`: refuted.
    have h1 := hc.1
    change (!(CmpOp.apply .ult .W64 (E.load 0 96 8) (E.load 2 24 8))) = true at h1
    rw [h96, hc24] at h1
    have hlt : (BitVec.ofNat 64 j).ult (tkN m) = true := by
      rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hjt
    simp only [CmpOp.apply, low_W64, hlt] at h1
    exact absurd h1 (by decide)
  · -- Sums chunk 0.
    have hf := frW hm' hwf ww2 (m := m) (sz := 35584) rfl (by decide)
    have hX : ∀ p, limF m [(0, 224, 256)] p → Lo m p ∧ Cs m p := fun p hp =>
      ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
    have hA := av_lim (m := m) (lim := [(0, 224, 256)]) (by decide) (by decide) (by decide)
    have hkp : ∀ q ∈ [Reg64.rbx, .r13, .r14], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm' kp2 hq
    have hbk := bk_keep hpre hB hf (fun p h => .inl (hX p h)) (fun p h _ => hA p h)
      ((reg_of hm' sp2).trans (eval_ptr rfl 32)) ((reg_of hm' bp2).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm))
      (hkp .rbx (by simp)) (hkp .r13 (by simp)) (hkp .r14 (by simp)) hm'.df (hm'.kept hwf)
    have kw : ∀ o, o + 8 ≤ 35584 → (o + 8 ≤ 224 ∨ 256 ≤ o) → fw m st'.data.dmem o = fw m st.data.dmem o :=
      fun o h1 h2 => fw_keep hpre hf h1 fun p hp => by
        have := limF_in (m := m) (lim := [(0, 224, 256)]) (lo := 224) (hi := 256) (by decide) p hp
        omega_only [this, h2]
    have hns : ∀ p, limF m [(0, 224, 256)] p → ¬InRange sp 49152 p := fun p h hs => by
      obtain ⟨b, hb', rfl⟩ := in_off hs
      exact stk_some hpre hI.k0 (hX _ h).1 (hB.snb.fresh b hb')
    have hnb : ∀ p, limF m [(0, 224, 256)] p → ¬InRange bp 307200 p := fun p h hs => by
      obtain ⟨b, hb', rfl⟩ := in_off hs
      exact stk_some hpre hI.k0 (hX _ h).1 (hB.bnb.fresh b hb')
    have h23 : v = 23 := Classical.byContradiction fun hne => absurd ((hcv _ hc.2.1).mpr hne) (by decide)
    have hW : ∀ o, o + 8 ≤ 35584 → fw m st'.data.dmem o = (loadSym NC3BodyS298Walks.wB.S2.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 35584) (by rw [rg2]; rfl) rfl ho
    subst h23
    refine .done _ (.inr ⟨rfl, hpc', kt_of hH.kt hbk fun o ho => kw o (by omega) (by omega), by decide,
      reg_of hm' r12, ?_, fun t ht => ?_, fun e he h hh => (kw _ (by omega) (by omega)).trans (hH.blk e he h hh),
      fun w hw => ?_⟩)
    · rw [reg_of hm' r15]
      show E.load 0 80 8 = _
      rw [load_eq rfl hmF (by decide)]
      exact hB.w80
    · rw [hW _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp ws2 t (List.mem_range.mpr ht)), bc_lane E ht,
        load_eq (r := 3) rfl hmT (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
        rdIW hpre hI hb.tks (by omega)]
      rfl
    · rw [(acc_keep hH.acc hB.snb.nw hf hns) w hw]
      simp

end

end

end X86.Pilot.NC3BodyS298Next

namespace X86.Pilot.NC3BodyS298

open X86.Sym X86.Code.F.New_call_3 X86.Pilot.NC3Model X86.Pilot.NC3BodyModel X86.Pilot.NC3BodyIface
open X86.Pilot.NC3BodyS298Defs

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **`map_sums` number `v`**, then the next or, after the last, the weight. -/
theorem s298W {k : Nat} (hp : Placed code k)
  (hms : SpecWX Alloc.Reg (Labels.label msL) MapSums.Pre MapSums.Wt MapSums.Post)
    {BP : MachineData → Prop} (hb : ∀ m, BP m → BPS298 m) : S298W k BP := fun m hpre hbp _ _ _ _ _ _ st hH =>
  Eventually.bindWX (NC3BodyS298Call.astepW hp hms hpre (hb m hbp) st hH) fun st1 h1 =>
    NC3BodyS298Next.bstepW hp hpre (hb m hbp) st1 h1

end

end

end X86.Pilot.NC3BodyS298

namespace X86.Pilot.NC3BodyS327Call

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyKit2 X86.Pilot.NC3BodyIface
open X86.Pilot.NC3BodyS327Walks

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **Chunk `g`'s product**: from its head to `mul_unreduced` and back. -/
theorem cstepW {k : Nat} (hp : Placed code k)
  (hmu : SpecWX Alloc.Reg (Labels.label muL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    {c : Cf} {m : MachineData} (hpre : Pre m) {i j : Nat} {d0 : DataMem} {sp bp : BitVec 64} {g : Nat}
    (st : MachineState) (hH : H327 k c m i j d0 sp bp g st) : Eventually (wstepX Alloc.Reg (Wt m))
      (C346 k c m i j d0 sp bp g) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hH.kt.bk
  have hI := hB.it
  have hk := hI.fx.cf.kept
  have hg := hH.lg
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 346)).toBitVec
  have hwf : E.WF := by env_auto
  have hm0 : Match E (fr []) st.data := by match_auto using [fr] [hI.rsp, hI.fx.rbp]
  have hr12 : (st.data.regs.get64 .r12).toNat = 128 * g := by
    simp only [hH.r12, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  have hm : Match E SC st.data := hm0.withBound (show (st.data.regs.get64 .r12).toNat < 24449 by omega)
  ok_split wC_ok with hc hdi hsi hdx hkp hself hrhs hww hrg
  unfold kp at hkp
  walk_leavesWX hp wC hwf
    (allWithin_box wC wC_w (r := 0) (lo := 0) (hi := 35584) rfl (by decide) (covF hpre)) hH.pc hm [] as st1 hm1 hc1 hpc1
  unfold NC3Walks.callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hX1 : ∀ p, limF m [(0, 24, 32), (0, 320, 448), (0, 544, 672)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hL1 := limF_in (m := m) (lim := [(0, 24, 32), (0, 320, 448), (0, 544, 672)]) (lo := 24) (hi := 672)
    (by decide)
  have hA1 := av_lim (m := m) (lim := [(0, 24, 32), (0, 320, 448), (0, 544, 672)]) (by decide) (by decide)
    (by decide)
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    (reg_of hm1 hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)
  have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm1 hkp hq
  have hF1 := fx_keep hpre hI.fx hI.k0 hf1 (fun p hp => .inl (hX1 p hp)) hrbp1 (hkp' .rbx (by simp))
    (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm1.df hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 hsp).trans (eval_ptr rfl 24)
  have hdi1 : MulUnreduced.outOf st1.data = F m + BitVec.ofNat 64 736 := (reg_of hm1 hdi).trans (eval_ptr rfl 736)
  have hsi1 : MulUnreduced.selfOf st1.data = F m + BitVec.ofNat 64 544 :=
    (reg_of hm1 hsi).trans hI.fx.r13
  have hdx1 : MulUnreduced.rhsOf st1.data = F m + BitVec.ofNat 64 320 := (reg_of hm1 hdx).trans (eval_ptr rfl 320)
  have hW1 : ∀ o, o + 8 ≤ 35584 → fw m st1.data.dmem o = (loadSym wC.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 35584) (by rw [hrg]; rfl) rfl ho
  have hfm : ∀ o n, o + n ≤ 35584 → Mapped st1.data.dmem (F m + BitVec.ofNat 64 o) n ∧
      NoWrap (F m + BitVec.ofNat 64 o) n ∧ (F m + BitVec.ofNat 64 o).toNat = (F m).toNat + o := fun o n h => by
    have e := f_add hpre (o := o) (by omega)
    exact ⟨(mapped_sub hmF (by unfold NoWrap; exact hnF) (by rw [e]; omega_only []) (by rw [e]; omega_only [h]))
      |>.of_kept hk1, by unfold NoWrap; rw [e]; omega_only [h, hnF], e⟩
  obtain ⟨m544, n544, e544⟩ := hfm 544 128 (by decide)
  obtain ⟨m320, n320, e320⟩ := hfm 320 128 (by decide)
  obtain ⟨m736, n736, e736⟩ := hfm 736 256 (by decide)
  obtain ⟨m24, n24, e24⟩ := hfm 24 8 (by decide)
  have hP : MulUnreduced.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [MulUnreduced.selfOf, MulUnreduced.rhsOf, MulUnreduced.outOf] at hsi1 hdx1 hdi1 ⊢
    all_goals simp only [hsi1, hdx1, hdi1, hsp1]
    all_goals first
      | with_reducible exact m544 | with_reducible exact n544 | with_reducible exact m320
      | with_reducible exact n320 | with_reducible exact m736 | with_reducible exact n736
      | with_reducible exact m24 | with_reducible exact n24
      | (rw [e544]; omega_only [g0])
      | (rw [e320]; omega_only [g0])
      | (rw [e736]; omega_only [g0])
      | (unfold Apart; rw [e544, e320]; omega_only [])
      | (unfold Apart; rw [e544, e736]; omega_only [])
      | (unfold Apart; rw [e544, e24]; omega_only [])
      | (unfold Apart; rw [e320, e736]; omega_only [])
      | (unfold Apart; rw [e320, e24]; omega_only [])
      | (unfold Apart; rw [e736, e24]; omega_only [])
  have hXo : ∀ p, InRange (MulUnreduced.outOf st1.data) 256 p →
      (F m).toNat + 736 ≤ p.toNat ∧ p.toNat < (F m).toNat + 992 := fun p h => by
    rw [hdi1, inRange_iff n736, e736] at h
    omega_only [h]
  have hXZ : ∀ p, (limF m [(0, 24, 32), (0, 320, 448), (0, 544, 672)] p ∨
      InRange (MulUnreduced.outOf st1.data) 256 p) → Z m d0 p ∧ (Lo m p → Av m p) ∧
      (((F m).toNat + 24 ≤ p.toNat ∧ p.toNat < (F m).toNat + 32) ∨
        ((F m).toNat + 320 ≤ p.toNat ∧ p.toNat < (F m).toNat + 992)) := fun p h => by
    rcases h with h | h
    · have a1 := hL1 p h
      have a2 := limF_av (m := m) (lim := [(0, 24, 32), (0, 320, 448), (0, 544, 672)]) (lo := 32) (hi := 320)
        (by decide) p h
      exact ⟨.inl (hX1 p h), fun _ => hA1 p h, by omega_only [a1, a2]⟩
    · have := hXo p h
      refine ⟨.inl ⟨⟨by omega_only [this, g1], by omega_only [this]⟩, by unfold Cs; omega_only [this]⟩,
        fun _ => by unfold Av; omega_only [this], by omega_only [this]⟩
  refine CallFrame.stepWX (env := E) hF1.cf hpc1 hmu hP
    (fun p h => covF hpre p (by have := hXo p h; omega_only [this]) (by have := hXo p h; omega_only [this]))
      (fun d' hq => ⟨hq.2.1, hq.2.2⟩)
    (ws_avoidZ hpre hI.k0 fun p hp => (hXZ p (.inr hp)).1) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  have hf2 : SameOutside st.data.dmem st2.data.dmem (fun p => limF m [(0, 24, 32), (0, 320, 448), (0, 544, 672)] p ∨
      InRange (MulUnreduced.outOf st1.data) 256 p) := (hf1.trans hq.2.1).mono fun _ h => h
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hq.2.2.2.1
  have kw : ∀ o, o + 8 ≤ 35584 → (o + 8 ≤ 24 ∨ (32 ≤ o ∧ o + 8 ≤ 320) ∨ 992 ≤ o) →
      fw m st2.data.dmem o = fw m st.data.dmem o :=
    fun o h1 h2 => fw_keep hpre hf2 h1 fun p hp => by have := (hXZ p hp).2.2; omega_only [this, h2]
  have hbk := bk_keep hpre hB hf2 (fun p h => (hXZ p h).1) (fun p h hl => (hXZ p h).2.1 hl)
    (by rw [rsp_back hsp1 hsp2]) (by rw [hcs2 .rbp rfl]; exact hrbp1) (by rw [hcs2 .rbx rfl]; exact hkp' .rbx (by simp))
    (by rw [hcs2 .r13 rfl]; exact hkp' .r13 (by simp)) (by rw [hcs2 .r14 rfl]; exact hkp' .r14 (by simp))
    (hcf2.df.trans hI.fx.cf.df.symm) hk2
  have hns : ∀ p, (limF m [(0, 24, 32), (0, 320, 448), (0, 544, 672)] p ∨
      InRange (MulUnreduced.outOf st1.data) 256 p) → ¬InRange sp 49152 p := fun p h hs => by
    obtain ⟨b, hb, rfl⟩ := in_off hs
    have := (hXZ _ h).2.2
    exact stk_some hpre hI.k0 ⟨by omega_only [this, g1], by omega_only [this, g1]⟩ (hB.snb.fresh b hb)
  -- The operands, as the walk left them.
  have hA : ∀ e < 8, ∀ h < 2, MulUnreduced.aW st1.data e h = blkW m j (8 * g + e) h := fun e he h hh => by
    unfold MulUnreduced.aW
    rw [hsi1, fadd, show 544 + (16 * e + 8 * h) = 544 + 8 * (2 * e + h) by omega]
    show fw m st1.data.dmem _ = _
    rw [hW1 _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hself (2 * e + h) (List.mem_range.mpr (by omega)))]
    show E.load 0 (10984 + 8 * (2 * e + h) + (st.data.regs.get64 .r12).toNat) 8 = _
    rw [hr12, load_eq rfl hmF (by omega), show 10984 + 8 * (2 * e + h) + 128 * g = 10984 + 16 * (8 * g + e) + 8 * h by
      omega]
    exact hH.blk _ (by omega) h hh
  have hBw : ∀ e < 8, ∀ h < 2, MulUnreduced.bW st1.data e h = tk m j h := fun e he h hh => by
    unfold MulUnreduced.bW
    rw [hdx1, fadd, show 320 + (16 * e + 8 * h) = 320 + 8 * (2 * e + h) by omega]
    show fw m st1.data.dmem _ = _
    rw [hW1 _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hrhs (2 * e + h) (List.mem_range.mpr (by omega)))]
    show E.load 0 (224 + 8 * ((2 * e + h) % 4)) 8 = _
    rw [load_eq rfl hmF (by omega)]
    refine (hH.wt _ (Nat.mod_lt _ (by decide))).trans ?_
    rw [show (2 * e + h) % 4 % 2 = h by omega]
  refine ⟨hpc2, kt_of hH.kt hbk fun o ho => kw o (by omega) (by omega), hg,
    by rw [hcs2 .r12 rfl, hkp' .r12 (by simp)]; exact hH.r12, by rw [hcs2 .r15 rfl, hkp' .r15 (by simp)]; exact hH.r15,
    fun t ht => (kw _ (by omega) (by omega)).trans (hH.wt t ht),
    fun e he h hh => (kw _ (by omega) (by omega)).trans (hH.blk e he h hh),
    accG_keep hH.acc hB.snb.nw hf2 hns, fun o ho => ?_⟩
  have he : 2 * (o / 8) + o % 4 / 2 < 8 := by omega
  have h1 := hq.1 (2 * (o / 8) + o % 4 / 2) he (o % 8 / 4) (by omega) (o % 2) (by omega)
  rw [hdi1, fadd, show 736 + (64 * ((2 * (o / 8) + o % 4 / 2) / 2) + 32 * (o % 8 / 4) +
    16 * ((2 * (o / 8) + o % 4 / 2) % 2) + 8 * (o % 2)) = 736 + 8 * o by omega, hA _ he 0 (by decide),
    hA _ he 1 (by decide), hBw _ he 0 (by decide), hBw _ he 1 (by decide)] at h1
  refine h1.trans ?_
  unfold cW
  rw [show (32 * g + o) / 32 = g by omega, show (32 * g + o) % 32 = o by omega, show (32 * g + o) % 2 = o % 2 by omega,
    Nat.add_assoc (8 * g)]

end

end

end X86.Pilot.NC3BodyS327Call

namespace X86.Pilot.NC3BodyS327Xor

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyKit2 X86.Pilot.NC3BodyIface
open X86.Pilot.NC3BodyS327Walks X86.Pilot.NC3BodyS327Call

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **Chunk `g`'s XOR**: on to chunk `g + 1`, or after the last to the next task or the fold's end. -/
theorem xstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} {d0 : DataMem}
    {sp bp : BitVec 64} {g : Nat} (st : MachineState) (hH : C346 k cF m i j d0 sp bp g st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => H327 k cF m i j d0 sp bp (g + 1) st' ∨ (g = 191 ∧
      ((∃ bc' bp', T67 k cF m i (j + 1) d0 sp bc' bp' st') ∨ ∃ bc' bp', A385 k cF m i d0 sp bc' bp' st')))
      st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hH.kt.bk
  have hI := hB.it
  have hk := hI.fx.cf.kept
  have hg := hH.lg
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  have snw := hB.snb.nw
  rw [NoWrap] at snw
  have hsg : (sp + BitVec.ofNat 64 (256 * g)).toNat = sp.toNat + 256 * g := toNat_add_ofNat _ _ (by omega)
  have hmG : Mapped st.data.dmem (sp + BitVec.ofNat 64 (256 * g)) 256 :=
    mapped_sub hB.snb.map hB.snb.nw (by rw [hsg]; omega) (by rw [hsg]; omega)
  have hnG : (sp + BitVec.ofNat 64 (256 * g)).toNat + 256 ≤ 2 ^ 64 := by rw [hsg]; omega
  have hap := fresh_apart hB.snb.fresh hB.snb.nw (hpre.kMap.of_kept hI.k0) (by decide) (by unfold KN; omega)
  unfold Apart KN at hap
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56), (sp + BitVec.ofNat 64 (256 * g), 256)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm0 : Match E (fr [256]) st.data := by match_auto using [fr] [hI.rsp, hI.fx.rbp]
  have hal : Match E ((fr [256]).withAlias chS 2 0) st.data := hm0.withAlias (by
    rw [chS_eq, Env.base_eq (b := sp + BitVec.ofNat 64 (256 * g)) (n := 256) rfl]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r15)
      (BinOp.apply .mul .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 2)) = _
    rw [hH.r15, hH.r12]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat, BitVec.add_zero]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega)
  have hm : Match E SD st.data := hal.withAlign (by
    rw [Env.base_eq (b := sp + BitVec.ofNat 64 (256 * g)) (n := 256) rfl, hsg]
    have := hB.sal
    omega)
  ok_split wD_ok with d0k h15 d1k hcx h15'
  -- What a leaf keeps: the frame, the sums outside chunk `g`.
  have kD : ∀ (S : SState) (st' : MachineState), Match E S st'.data → dOk S = true →
      SameOutside st.data.dmem st'.data.dmem (fun q => sp.toNat + 256 * g ≤ q.toNat ∧
        q.toNat < sp.toNat + 256 * g + 256) ∧
      (∀ o, o + 8 ≤ 35584 → fw m st'.data.dmem o = fw m st.data.dmem o) ∧
      Bk cF m i j d0 sp bp st' ∧
      st'.data.regs.get64 .r12 = BitVec.ofNat 64 (128 * (g + 1)) ∧
      (∀ w < 6144, word st'.data.dmem (sp + BitVec.ofNat 64 (8 * w)) =
        if w / 32 < g + 1 then accV cF m i (j - loN m i) w ^^^ cF m j w else accV cF m i (j - loN m i) w) := by
    intro S st' hm' hok
    unfold dOk at hok
    ok_split hok with hfo hkp hr12 hxs hww hrg
    unfold frOk at hfo
    ok_split hfo with hsp hbp
    unfold kp at hkp
    have hf := frR hm' hwf hww (r := 2) rfl (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, Nat.add_zero, hsg] at hf
    have hXs : ∀ q, (sp.toNat + 256 * g ≤ q.toNat ∧ q.toNat < sp.toNat + 256 * g + 256) →
        ∃ b < 49152, q = sp + BitVec.ofNat 64 b := fun q hq => ⟨q.toNat - sp.toNat, by omega, by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
    have hnl : ∀ q, (sp.toNat + 256 * g ≤ q.toNat ∧ q.toNat < sp.toNat + 256 * g + 256) → ¬Lo m q :=
        fun q hq hl => by
      obtain ⟨b, hb, rfl⟩ := hXs q hq
      exact stk_some hpre hI.k0 hl (hB.snb.fresh b hb)
    have hfw : ∀ o, o + 8 ≤ 35584 → fw m st'.data.dmem o = fw m st.data.dmem o := fun o ho =>
      fw_keep hpre hf ho fun q hq => by
        have := hnl q hq
        unfold Lo at this
        omega_only [this, g1, ho]
    have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
    have hkp' : ∀ q ∈ [Reg64.rbx, .r13, .r14], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm' hkp hq
    have hbk := bk_keep hpre hB hf (fun q hq => by
        obtain ⟨b, hb, rfl⟩ := hXs q hq
        exact .inr (.inr (hB.snb.fresh b hb))) (fun q hq hl => absurd hl (hnl q hq))
      ((reg_of hm' hsp).trans (eval_ptr rfl 32)) ((reg_of hm' hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm))
      (hkp' .rbx (by simp)) (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm'.df hk'
    refine ⟨hf, hfw, hbk, ?_, fun w hw => ?_⟩
    · rw [reg_of hm' hr12]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 18446744073709551488) = _
      rw [hH.r12, r12_next hg]
    by_cases hin : w / 32 = g
    · have ht : w - 32 * g < 32 := by omega
      have e1 : sp + BitVec.ofNat 64 (8 * w) =
          sp + BitVec.ofNat 64 (256 * g) + BitVec.ofNat 64 (8 * (w - 32 * g)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 256 * g + 8 * (w - 32 * g) = 8 * w by omega]
      rw [e1, hm'.word hwf (r := 2) (sz := 256) (by rw [hrg]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hxs (w - 32 * g) (List.mem_range.mpr ht))]
      show E.load 0 (736 + 8 * (w - 32 * g)) 8 ^^^ E.load 2 (8 * (w - 32 * g)) 8 = _
      rw [load_eq rfl hmF (by omega), load_eq (r := 2) rfl hmG (by omega), ← e1,
        iteT (show w / 32 < g + 1 by omega)]
      have h1 := hH.out (w - 32 * g) ht
      have h2 := hH.acc w hw
      rw [iteF (show ¬w / 32 < g by omega)] at h2
      unfold fw at h1
      rw [h1, h2, show 32 * g + (w - 32 * g) = w by omega, BitVec.xor_comm]
      rfl
    · rw [hf.word fun b hb hx => by
        have ha : (sp + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 b).toNat = sp.toNat + 8 * w + b := by
          rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
        rw [ha] at hx
        omega, hH.acc w hw]
      by_cases hlt : w / 32 < g
      · rw [iteT hlt, iteT (by omega)]
      · rw [iteF hlt, iteF (by omega)]
  have hkt : ∀ st' : MachineState, (∀ o, o + 8 ≤ 35584 → fw m st'.data.dmem o = fw m st.data.dmem o) →
      Bk cF m i j d0 sp bp st' → Kt cF m i j d0 sp bp st' := fun st' hfw hbk =>
    kt_of hH.kt hbk fun o ho => hfw o (by omega)
  have h152 : E.load 0 152 8 = BitVec.ofNat 64 (j + 1) := by rw [load_eq rfl hmF (by decide)]; exact hH.kt.w152
  have h144 : E.load 0 144 8 = hiV m i := by rw [load_eq rfl hmF (by decide)]; exact hB.w144
  have h160 : E.load 0 160 8 = 38400 := by rw [load_eq rfl hmF (by decide)]; exact hH.kt.w160
  have hgr : ∀ b : Bool, (cG.eval E = b) → (b = true ↔ g ≠ 191) := fun b h => by
    have e : cG.eval E = !(BitVec.ofNat 64 (128 * (g + 1)) == BitVec.ofNat 64 24576) := by
      show (!(CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (st.data.regs.get64 .r12)
        (BitVec.ofNat 64 18446744073709551488)) (BitVec.ofNat 64 24576))) = _
      rw [hH.r12, r12_next hg]
      rfl
    rw [← h, e, r12_eq hg]
    simp
  have hlt := hB.lt
  have hge := hB.ge
  have hhi : hiV m i = BitVec.ofNat 64 (hiN m i) := by unfold hiN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hhn : hiN m i < 2 ^ 64 := (hiV m i).isLt
  have hjr : ∀ b : Bool, (cJ.eval E = b) → (b = true ↔ j + 1 ≠ hiN m i) := fun b h => by
    have e : cJ.eval E = !(BitVec.ofNat 64 (j + 1) == BitVec.ofNat 64 (hiN m i)) := by
      show (!(CmpOp.apply .eq .W64 (E.load 0 152 8) (E.load 0 144 8))) = _
      rw [h152, h144, hhi]
      rfl
    rw [← h, e]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro hne heq; exact hne (by rw [heq])
    · intro hne heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.reducePow] at this
      exact hne (by omega)
  have hsums : ∀ st' : MachineState, Bk cF m i j d0 sp bp st' →
      (∀ w < 6144, word st'.data.dmem (sp + BitVec.ofNat 64 (8 * w)) =
        if w / 32 < g + 1 then accV cF m i (j - loN m i) w ^^^ cF m j w else accV cF m i (j - loN m i) w) →
      g = 191 → Sums cF m i (j + 1 - loN m i) d0 st'.data.dmem sp := fun st' hbk hw h191 =>
    ⟨hbk.snb, hbk.sal, fun w hw' => by
      rw [hw w hw', iteT (by omega), show j + 1 - loN m i = j - loN m i + 1 by omega, acc_succ,
        show loN m i + (j - loN m i) = j by omega]⟩
  walk_leavesWX hp wD hwf (allWithin_box wD wD_w (r := 2) (lo := 0) (hi := 256) rfl (by decide)
        (fun a h1 h2 => covBlk hI.k0 hB.snb.fresh hB.snb.nw a (by omega_only [h1, hsg]) (by omega_only [h2, hsg, hg])))
          hH.pc hm []
  · -- The next chunk.
    obtain ⟨hf, hfw, hbk, hr12, hacc⟩ := kD _ _ hm' d0k
    have hc1 := (hgr _ hc.1).mp rfl
    refine .done _ (.inl ⟨hpc', hkt st' hfw hbk, by omega, hr12, ?_,
      fun t ht => (hfw _ (by omega)).trans (hH.wt t ht),
      fun e he h hh => (hfw _ (by omega)).trans (hH.blk e he h hh), hacc⟩)
    rw [reg_of hm' h15]; exact hH.r15
  · -- The next task.
    obtain ⟨hf, hfw, hbk, hr12, hacc⟩ := kD _ _ hm' d1k
    have h191 : g = 191 := Classical.byContradiction fun hne => absurd ((hgr _ hc.2.1).mpr hne) (by decide)
    have hj1 := (hjr _ hc.1).mp rfl
    refine .done _ (.inr ⟨h191, .inl ⟨38400, bp, hpc', hbk.it, by omega, by omega, ?_, ?_, hbk.w56, hbk.w64,
      hbk.w80, hbk.w144, hsums st' hbk hacc h191, .inr ⟨rfl, hbk.bnb, hbk.bsp⟩⟩⟩)
    · rw [reg_of hm' hcx]; exact h152
    · rw [reg_of hm' h15']; exact h160
  · -- The fold's end.
    obtain ⟨hf, hfw, hbk, hr12, hacc⟩ := kD _ _ hm' d1k
    have h191 : g = 191 := Classical.byContradiction fun hne => absurd ((hgr _ hc.2.1).mpr hne) (by decide)
    have hj1 : j + 1 = hiN m i := Classical.byContradiction fun hne => absurd ((hjr _ hc.1).mpr hne) (by decide)
    refine .done _ (.inr ⟨h191, .inr ⟨38400, bp, hpc', hbk.it, ?_, hbk.w56, hbk.w64, hbk.w80, ?_,
      .inr ⟨by omega, rfl, hbk.bnb, hbk.bsp⟩⟩⟩)
    · rw [reg_of hm' h15']; exact h160
    · rw [← hj1]; exact hsums st' hbk hacc h191

end

end

end X86.Pilot.NC3BodyS327Xor

namespace X86.Pilot.NC3BodyS327

open X86.Sym X86.Code.F.New_call_3 X86.Pilot.NC3Model X86.Pilot.NC3BodyModel X86.Pilot.NC3BodyIface

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **A sums chunk**: `sums[g] ^= mul_unreduced(block[8 g ..], splat(tasks[j]))`. -/
theorem s327W {k : Nat} (hp : Placed code k)
  (hmu : SpecWX Alloc.Reg (Labels.label muL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    {BP : MachineData → Prop} : S327W k BP := fun _ hpre _ _ _ _ _ _ _ st hH =>
  Eventually.bindWX (NC3BodyS327Call.cstepW hp hmu hpre st hH) fun st1 h1 => NC3BodyS327Xor.xstepW hp hpre st1 h1

end

end

end X86.Pilot.NC3BodyS327
