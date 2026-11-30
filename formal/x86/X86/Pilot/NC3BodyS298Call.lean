module

public import X86.Pilot.NC3BodyS298Defs
public import X86.Pilot.NC3BodyS298Walks
public import X86.Pilot.NC3BodyS298Val

/-!
# `product::polynomial`'s pool task (`New_call_3`): a `map_sums`

`map_sums` number `v`'s head (298): `map_sums(maps, mN, &bits[8 v], 38400 - 8 v, 192, &block[64 v])` and back (312,
`astep`): its precondition from `BPS298` and the body's points, `block[64 v ..]` the model's `blkW` (`blk_val`). The
`ud2` leaf (`RCX - 8 = -16`) is refuted by `RCX = 38400 - 8 v`.
-/

namespace X86.Pilot.NC3BodyS298Call

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyKit2 X86.Pilot.NC3BodyIface
open X86.Pilot.NC3BodyS298Defs X86.Pilot.NC3BodyS298Walks X86.Pilot.NC3BodyS298Val

@[expose] public section

theorem r15_val {v : Nat} (hv : v < 24) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 (38400 - 8 * v)) (BitVec.ofNat 64 18446744073709551608) =
      BitVec.ofNat 64 (38400 - 8 * (v + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add, show 38400 - 8 * v + 18446744073709551608 = 38400 - 8 * (v + 1) + 18446744073709551616
    by omega]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (2 : Nat) ^ 64 = 18446744073709551616 from rfl, Nat.add_mod_right]

theorem r15_ne {v : Nat} (hv : v < 24) :
    (BitVec.ofNat 64 (38400 - 8 * (v + 1)) == BitVec.ofNat 64 18446744073709551600) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.reducePow] at this
  omega

theorem r12_val (v : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 1024) (BitVec.ofNat 64 (1024 * v)) = BitVec.ofNat 64 (1024 * (v + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add, show 1024 + 1024 * v = 1024 * (v + 1) by omega]

theorem bvadd (x : BitVec 64) (a b : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

variable [AllocModel] [XHost]

/-- **`map_sums` number `v`**: from its head to the call and back, `block[64 v ..]` the model's. -/
theorem astep {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label msL) MapSums.Pre MapSums.Post)
    {m : MachineData} (hpre : Pre m) (hb : BPS298 m) {c : Cf} {i j : Nat} {d0 : DataMem} {sp bp : BitVec 64}
    {v : Nat} (st : MachineState) (hH : H298 k c m i j d0 sp bp v st) :
    Eventually stepX (C312 k c m i j d0 sp bp v) st := by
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
  walk_leaves hp NC3BodyS298Walks.wA hwf hH.pc hm [] as st1 hm1 hc1 hpc1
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
  refine CallFrame.step (env := E) hF1.cf hpc1 hms hP (fun d' hq => ⟨hq.2.1, hq.2.2⟩)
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

end X86.Pilot.NC3BodyS298Call
