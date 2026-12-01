module

public import X86.Pilot.SdTail
public meta import X86.Code.F.Statement_statement_digest_33f03de4
public meta import X86.Sym

/-!
# `statement_digest`: the digest's calls

`t91`: from `E91`, the vector's bytes hashed into `Z + 72` and copied to `out` (`E103`).
-/

namespace X86.Pilot.Sd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Statement_statement_digest_33f03de4 X86.Pilot.SdWalks
open X86.Model.Keccak X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.PushKit
open X86.Pilot.HasherModel (keccak256L)
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)

@[expose] public section

section
variable [AllocModel] [XHostV]

omit [XHostV] in
/-- Known bytes outside the stack, the registry and the new bytes, kept. -/
theorem bytesAtFr {m : MachineData} (g : Geo m) {d : DataMem} (hf : SameOutside m.dmem d (Fr m)) {a : BitVec 64}
    {bs : List UInt8} (hb : BytesAt m.dmem a bs) (hn : NoWrap a bs.length) (hA : Apart a bs.length (K m) (stack + 2432))
    (hG : Apart a bs.length base size) : BytesAt d a bs := fun i hi => by
  have b0 := base_nw (self := ‹AllocModel›)
  have hn' := hn
  unfold Apart at hG
  unfold NoWrap at b0 hn'
  rw [hf _ fun hx => ?_]
  · exact hb i hi
  rcases hx with hx | hx | hx
  · exact outK g hn hA hi hx
  · rw [inRange_iff b0, toNat_add_ofNat _ _ (by omega)] at hx; omega
  · rw [hb i hi] at hx; exact absurd hx (Option.some_ne_none _)

omit [XHostV] in
/-- Two windows inside the stack. -/
theorem ivK {m : MachineData} (g : Geo m) {X : BitVec 64 → Prop} {a b a' b' : Nat}
    (hX : ∀ q, X q → Iv a b q ∨ Iv a' b' q) (ha : (Z m).toNat - (stack + 2144) ≤ a)
    (hb : b ≤ (Z m).toNat + 280) (ha' : (Z m).toNat - (stack + 2144) ≤ a') (hb' : b' ≤ (Z m).toNat + 280)
    (o : BitVec 64) :
    ∀ q, X q → InRange o 32 q ∨ InRange (K m) (stack + 2424) q := fun q hq => by
  rcases hX q hq with ⟨x1, x2⟩ | ⟨x1, x2⟩
  · exact .inr (inK g (by omega) (by omega))
  · exact .inr (inK g (by omega) (by omega))

/-- **The digest.** -/
theorem t91 {k : Nat} (hp : Placed code k) (htop : TopOk)
    (hfs : Spec (Labels.label X86.Code.F.Keccak256_hash_from_state_5df1209d.sym) HashFromState.Pre HashFromState.Post)
    (hts : Spec (Labels.label X86.Code.F.Merkle_hash_to_scalars_729d8cd6.sym) HashScalars.Pre HashScalars.Post)
    {m : MachineData} (hpre : Pre m) {dw : Nat → BitVec 64} {d0 : DataMem} {c cw : BitVec 64}
    (fx : Fx m dw d0 c cw) (st : MachineState) (hE : E91 k m dw d0 c cw st) :
    Eventually stepX (E103 k m dw (word st.data.dmem (Z m + BitVec.ofNat 64 80))
      (word st.data.dmem (Z m + BitVec.ofNat 64 72))) st := by
  have g := geo hpre.sp hpre.kNw
  have hZ := g.hZ; have hK := g.hK; have h0 := g.h0; have k0 := g.k0; have e0 := g.e0
  have hal := hpre.al
  have hk := hE.cf.kept
  have kG := hpre.kG
  have oK := hpre.oK
  have oG := hpre.oG
  have oN := hpre.oNw
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at kG oK oG
  unfold NoWrap at b0 oN
  obtain ⟨zM, zNw⟩ := kPart g hpre.kMap hk (b := Z m) (n := 288) (by omega_only [hZ, hK, h0])
    (by omega_only [hZ, hK, h0, k0])
  have z72 := zN g (a := 72) (by omega_only [])
  have z56 := zSub g (a := 56) (by omega_only [])
  -- the vector
  generalize hp0 : word st.data.dmem (Z m + BitVec.ofNat 64 80) = p0
  generalize hcv : word st.data.dmem (Z m + BitVec.ofNat 64 72) = cv
  have hv := hE.vec
  have hd := hv.hdr
  have hpw : ptrW st.data.dmem (V Gv (mH m d0)) = p0 := by rw [← hp0]; unfold ptrW; rw [vZ, ← add_ofNat_add]
  have hcw : capW st.data.dmem (V Gv (mH m d0)) = cv.toNat := by rw [← hcv]; unfold capW; rw [vZ]
  have hlen := hv.len
  have hle := hd.lenle
  rw [bsP_length m dw (by omega)] at hlen
  have hc0 : cv.toNat ≠ 0 := by omega
  obtain ⟨o1, o2, o3, o4, o5, -, -⟩ := hd.own (by rw [hcw]; exact hc0)
  rw [hpw] at o1
  rw [hpw, hcw, Nat.mul_one] at o2 o3 o4 o5
  have hfr := hv.fresh
  rw [hpw, hcw] at hfr
  have bN := o4
  unfold NoWrap at bN
  have aK := fresh_apart hfr o4 (hpre.kMap.of_kept fx.k0) (by omega) (by omega)
  have bG := o5
  unfold Apart at aK bG
  have hbn : ∀ i < cv.toNat, m.dmem.get? (p0 + BitVec.ofNat 64 i) = none := fun i hi => none_of_kept fx.k0 (hfr i hi)
  have aO : ∀ i < cv.toNat, ¬InRange (outOf m) 32 (p0 + BitVec.ofNat 64 i) := fun i hi hx => by
    obtain ⟨j, hj, he⟩ := of_inRange hx
    have := hpre.oMap j hj
    rw [← he, hbn i hi] at this
    exact absurd this (by decide)
  have hL0 : lenW st.data.dmem (V Gv (mH m d0)) = 16 * (8 + (nC m + 1)) := hlen
  -- `w91`
  let E := Env.ofMachine st.data [(Z m, 288)] (fun _ => 0) (Host.addrOf (k + 100)).toBitVec
  have hwf : E.WF := by env_with [⟨zM, zNw⟩] []
  have hm : Match E S91 st.data := by match_with using [S91] [hE.rsp, hE.rbp] [hZ, hal, h0]
  ok_split w91_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  walk_open hp w91 hwf hE.pc hm [] [] as st1 hm1 hc1 hpc1
  have hL : ∀ o, o + 8 ≤ 288 → E.load 0 o 8 = word st.data.dmem (Z m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl zM ho
  have hf1 := frR hm1 hwf a12 (r := 0) rfl rfl
  have iv1 := ivWalk (m := m) (lo := 8) (hi := 16) (lim := [(0, 8, 16)]) (by decide)
  have cfw : CallFrame m (Z m) (ws m) st.data :=
    ⟨fun p hp => hE.cf.words p (List.mem_append_left _ (List.mem_append_left _ hp)), hE.cf.df, hk⟩
  have cf1 : CallFrame m (Z m) (ws m) st1.data :=
    cfw.walk hm1 hwf a12 (r := 0) rfl (by simp [wordsAvoid, ws]) (by simp)
  have hfrK : ∀ {d d' : DataMem} {X : BitVec 64 → Prop}, SameOutside d d' X →
      (∀ q, X q → InRange (outOf m) 32 q ∨ InRange (K m) (stack + 2424) q) →
      SameOutside d d' (fun q => InRange (outOf m) 32 q ∨ InRange (K m) (stack + 2424) q) :=
    fun hf hX => hf.mono hX
  have w1 := hfrK hf1 (ivK g iv1 (by omega_only [hZ, h0]) (by omega_only []) (by omega_only [hZ, h0]) (by omega_only [])
    (outOf m))
  have fr1 : SameOutside m.dmem st1.data.dmem (Fr m) := (hE.fr.trans hf1).mono fun q hq => hq.elim id fun hq => by
    rcases iv1 q hq with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> exact .inl (inK g (by omega_only [x1, hZ, h0]) (by omega_only [x2]))
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsi1 : st1.data.regs.get64 .rsi = p0 := by
    rw [reg_of hm1 a5]; show E.load 0 80 8 = _; rw [hL 80 (by decide), hp0]
  have hdx1 : (st1.data.regs.get64 .rdx).toNat = 16 * (8 + (nC m + 1)) := by
    rw [reg_of hm1 a4]; show (E.load 0 88 8).toNat = _
    rw [hL 88 (by decide), ← hL0]; unfold lenW; rw [vZ, ← add_ofNat_add]
  have hzA := hpre.zAt
  have hz1 : BytesAt st1.data.dmem (tbl zL) (List.replicate 200 0) :=
    bytesAtFr g fr1 hzA (by rw [List.length_replicate]; exact hpre.zNw) (by rw [List.length_replicate]; exact hpre.zK)
      (by rw [List.length_replicate]; exact hpre.zG)
  have hrcA := (ImageFacts.keccakF_tables hpre.img).1
  have hrcl : rcBytes.length = 192 := rcBytes_length
  have hrc1 : BytesAt st1.data.dmem (tbl rcL) rcBytes :=
    bytesAtFr g fr1 hrcA (hrcl ▸ hpre.rcNw) (hrcl ▸ hpre.rcK) (hrcl ▸ hpre.rcG)
  refine hfsStep g hpre.kMap hal hpc1 hfs cf1 ((reg_of hm1 a8).trans (eval_ptr rfl 8))
    ((hm1.df.trans hE.cf.df).trans hpre.df) ((reg_of hm1 a6).trans (eval_ptr rfl 72)) hsi1 hdx1
    ((reg_of hm1 a3).trans (DaDigest.trunc_lab _ hpre.zLo)) ((o3.mono (by omega)).of_kept hk1)
    (by have := htop _ _ _ o2; omega)
    (apartHfs g (by unfold Apart; omega_only [aK, hle, hL0, hcw]))
    hz1 hpre.zNw (apartHfs g hpre.zK) hrc1 hpre.rcNw (apartHfs g hpre.rcK) fun st2 hpc2 hsp2 hout2 hf2 cf2 hcs2 => ?_
  have w2 := hfrK hf2 (ivK g (ivHfs g) (by omega_only [hZ, h0]) (by omega_only []) (by omega_only [hZ, h0])
    (by omega_only []) (outOf m))
  -- `w100`
  obtain ⟨zM2, -⟩ := kPart g hpre.kMap cf2.kept (b := Z m) (n := 288) (by omega_only [hZ, hK, h0])
    (by omega_only [hZ, hK, h0, k0])
  let E2 := Env.ofMachine st2.data [(Z m, 288)] (fun _ => 0) (Host.addrOf (k + 103)).toBitVec
  have hwf2 : E2.WF := by env_with [⟨zM2, zNw⟩] []
  have hbx2 : st2.data.regs.get64 .rbx = Z m + BitVec.ofNat 64 72 :=
    (hcs2 .rbx rfl).trans ((reg_of hm1 a2).trans (eval_ptr rfl 72))
  have hbp2 : st2.data.regs.get64 .rbp = Z m + BitVec.ofNat 64 48 :=
    (hcs2 .rbp rfl).trans ((reg_of hm1 a7).trans (eval_ptr rfl 48))
  have hm2 : Match E2 S100 st2.data := by match_with using [S100] [hbx2, hsp2, hbp2] [hZ, hal, h0]
  ok_split w100_ok with b1 b2 b3 b4 b5 b6 b7 b8 b9
  walk_open hp w100 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
  have hf3 := frR hm3 hwf2 b8 (r := 0) rfl rfl
  have w3 := hfrK hf3 (ivK g iv1 (by omega_only [hZ, h0]) (by omega_only []) (by omega_only [hZ, h0]) (by omega_only [])
    (outOf m))
  have cf3 : CallFrame m (Z m) (ws m) st3.data :=
    cf2.walk hm3 hwf2 b8 (r := 0) rfl (by simp [wordsAvoid, ws]) (by simp)
  have hsp3 : rspOf st3.data = Z m + BitVec.ofNat 64 8 := (reg_of hm3 b6).trans (eval_ptr rfl 8)
  have hout3 : HashScalars.outOf st3.data = outOf m := by
    show st3.data.regs.get64 .rdi = _
    rw [reg_of hm3 b4]
    show E2.load 0 40 8 = _
    rw [load_eq (r := 0) rfl zM2 (by decide),
      keepIv g hf2 (ivHfs g) (by decide) (by omega_only [hZ, h0]) (by omega_only [hZ, h0]),
      keepIv g hf1 iv1 (by decide) (by omega_only [hZ, h0]) (by omega_only [hZ, h0])]
    exact hE.cf.words (40, outOf m) (by simp [wsL])
  have hh3 : HashScalars.hashOf st3.data = Z m + BitVec.ofNat 64 72 := (reg_of hm3 b3).trans (eval_ptr rfl 72)
  have hz3 : HashScalars.zoneOf st3.data = Z m - BitVec.ofNat 64 56 := by
    unfold HashScalars.zoneOf
    rw [hsp3]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by rw [zN g (a := 8) (by omega_only [])]; omega_only [hZ, h0]), zN g (a := 8) (by omega_only []),
      z56]
    omega_only [hZ, h0]
  have hk3 : Kept m.dmem st3.data.dmem := cf3.kept
  obtain ⟨hM, hN⟩ := kPart g hpre.kMap hk3 (b := Z m + BitVec.ofNat 64 72) (n := 32)
    (by omega_only [z72, hZ, hK, h0]) (by omega_only [z72, hZ, hK, h0, k0])
  obtain ⟨zzM, zzN⟩ := kPart g hpre.kMap hk3 (b := Z m - BitVec.ofNat 64 56) (n := 72)
    (by omega_only [z56, hZ, hK, h0]) (by omega_only [z56, hZ, hK, h0, k0])
  have hP : HashScalars.Pre st3.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hout3]; exact hpre.oMap.of_kept hk3
    · rw [hout3]; exact hpre.oNw
    · rw [hh3]; exact hM
    · rw [hh3]; exact hN
    · rw [hz3]; exact zzM
    · rw [hz3]; exact zzN
    · rw [hsp3, zN g (a := 8) (by omega_only [])]; omega_only [hZ, h0]
    · rw [hout3, hh3]; unfold Apart; rw [z72]; omega_only [oK, hZ, hK, h0]
    · rw [hout3, hz3]; unfold Apart; rw [z56]; omega_only [oK, hZ, hK, h0]
    · rw [hh3, hz3]; unfold Apart; rw [z72, z56]; omega_only [hZ, h0]
  refine CallFrame.step cf3 hpc3 hts hP (X := fun q => InRange (outOf m) 32 q ∨ InRange (Z m - BitVec.ofNat 64 56) 64 q)
    (fun d' hq => ⟨by have := hq.2.1; rw [hout3, hz3] at this; exact this, hq.2.2⟩)
    (fun p hp j hj hx => by
      have hp1 : 232 ≤ p.1 ∧ p.1 ≤ 280 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [← add_ofNat_add] at hx
      have e := zN g (a := p.1 + j) (by omega)
      rcases hx with hx | hx
      · rw [inRange_iff oN, e] at hx; omega_only [hx, oK, hZ, hK, h0, hp1, hj]
      · have := zr' g (a := 56) (by omega_only []) (by omega_only []) hx
        rw [e] at this; omega_only [this, hp1, hj])
    fun st4 hpc4 hsp4 hq4 cf4 hcs4 => .done _ ?_
  have hf4 : SameOutside st3.data.dmem st4.data.dmem
      (fun q => InRange (outOf m) 32 q ∨ InRange (Z m - BitVec.ofNat 64 56) 64 q) := by
    have := hq4.2.1; rw [hout3, hz3] at this; exact this
  have w4 := hfrK hf4 fun q hq => by
    rcases hq with hq | hq
    · exact .inl hq
    · have := zr' g (a := 56) (by omega_only []) (by omega_only []) hq
      exact .inr (inK g (by omega_only [this, hZ, h0]) (by omega_only [this, hZ, h0]))
  have hW : SameOutside st.data.dmem st4.data.dmem
      (fun q => InRange (outOf m) 32 q ∨ InRange (K m) (stack + 2424) q) :=
    (w1.trans (w2.trans (w3.trans w4))).mono fun q hq => by rcases hq with h | h | h | h <;> exact h
  have hgb : ∀ i < size, ¬(InRange (outOf m) 32 (base + BitVec.ofNat 64 i) ∨
      InRange (K m) (stack + 2424) (base + BitVec.ofNat 64 i)) := fun i hi hx => by
    rcases hx with hx | hx
    · rw [inRange_iff oN, toNat_add_ofNat _ _ (by omega)] at hx; omega_only [hx, oG, hi]
    · rw [inRange_iff (by omega_only [hK, k0]), toNat_add_ofNat _ _ (by omega)] at hx
      omega_only [hx, kG, hK, h0, hi]
  have hlv : ∀ q, live st4.data.dmem q = live st.data.dmem q := MallocKit.live_eq hW hgb
  have hbK : ∀ i < cv.toNat, ¬(InRange (outOf m) 32 (p0 + BitVec.ofNat 64 i) ∨
      InRange (K m) (stack + 2424) (p0 + BitVec.ofNat 64 i)) := fun i hi hx => by
    rcases hx with hx | hx
    · exact aO i hi hx
    · rw [inRange_iff (by omega_only [hK, k0]), toNat_add_ofNat _ _ (by omega)] at hx
      omega_only [hx, aK, hK, h0, hi]
  have hby : bytesOf st1.data.dmem p0 (16 * (8 + (nC m + 1))) = msgL m.dmem (gOf m) (lsOf m) (dfOf m) dw := by
    rw [bytesOf_congr hf1 fun i hi hx => hbK i (by omega) (.inr (by
      rcases iv1 _ hx with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> exact inK g (by omega_only [x1, hZ, h0]) (by omega_only [x2]))),
      ← bsP_last, ← hv.bytes, hpw, bsP_length m dw (by omega)]
  refine ⟨hpc4, rsp_back (o := 8) hsp3 hsp4, (hcs4 .rbx rfl).trans ((reg_of hm3 b2).trans (eval_ptr rfl 72)),
    (hcs4 .rbp rfl).trans ((reg_of hm3 b5).trans (eval_ptr rfl 48)), ?_, ?_, cf4, fx.dok, fun j hj => ?_, hc0, o1,
    by rw [hlv]; exact o2, fun i hi => by rw [hW _ (hbK i hi)]; exact o3 i hi, o4, o5, hbn,
    fun q hq => by
      rw [hlv]; exact hE.reg q (by show q ≠ ptrW st.data.dmem (V Gv (mH m d0)); rw [hpw]; exact hq), ?_⟩
  · refine (hcs4 .r14 rfl).trans ((reg_all hm3 b1 (q := .r14) (by simp)).trans ((hcs2 .r14 rfl).trans ?_))
    rw [reg_of hm1 a9]; show E.load 0 80 8 = _; rw [hL 80 (by decide), hp0]
  · refine (hcs4 .r15 rfl).trans ((reg_all hm3 b1 (q := .r15) (by simp)).trans ((hcs2 .r15 rfl).trans ?_))
    rw [reg_of hm1 a10]; show E.load 0 72 8 = _; rw [hL 72 (by decide), hcv]
  · have := hq4.1 j hj
    rw [hout3, hh3, ← add_ofNat_add,
      keepIv g hf3 iv1 (by omega) (by omega_only [hZ, h0]) (by omega_only [hZ, h0]), hout2 j hj, hby] at this
    exact this
  · refine (hE.fr.trans hW).mono fun q hq => ?_
    rcases hq with hq | hq | hq
    · exact .inr hq
    · exact .inl hq
    · exact .inr (.inl hq)

end

end

end X86.Pilot.Sd
