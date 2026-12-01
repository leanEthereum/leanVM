module

public import X86.Pilot.SdA2
public meta import X86.Code.F.Statement_statement_digest_33f03de4
public meta import X86.Sym

/-!
# `statement_digest`: the commitment's digest

From `A39`: `w39` then `da::digest(Z + 72, da_commitment)`, `w43` then `hash_to_scalars(&header[6], Z + 72)`: the
digest `dw` (`DaOk`) at `Z + 200` (`A46`).
-/

namespace X86.Pilot.Sd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Statement_statement_digest_33f03de4 X86.Pilot.SdWalks
open X86.Model.Keccak
open X86.Pilot.HasherModel (keccak256L)
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length rhoBytes_length piBytes_length tbl)

@[expose] public section

/-- The seeded sponge reads the root's first four words. -/
theorem s0_congr {f g : Nat → BitVec 64} (h : ∀ j < 4, f j = g j) : DaDigestModel.s0 f = DaDigestModel.s0 g := by
  unfold DaDigestModel.s0 DaDigestModel.newS
  have e : (fun j : Fin 25 => UInt64.ofBitVec (if j.val < 4 then DaDigestModel.ivW j.val else
      if j.val < 8 then f (j.val - 4) else 0)) = fun j : Fin 25 => UInt64.ofBitVec (if j.val < 4 then
      DaDigestModel.ivW j.val else if j.val < 8 then g (j.val - 4) else 0) := funext fun j => by
    by_cases h1 : j.val < 4
    · simp only [h1, ↓reduceIte]
    · by_cases h2 : j.val < 8
      · simp only [h1, h2, ↓reduceIte, h (j.val - 4) (by omega)]
      · simp only [h1, h2, ↓reduceIte]
  rw [e]

section
variable [AllocModel]

/-- The frame's words miss a callee's windows below `Z + 232`. -/
theorem wsIv {m : MachineData} (g : Geo m) {X : BitVec 64 → Prop} {a b a' b' : Nat}
    (hX : ∀ q, X q → Iv a b q ∨ Iv a' b' q) (hb : b ≤ (Z m).toNat + 232) (hb' : b' ≤ (Z m).toNat + 232) :
    ∀ p ∈ ws m, ∀ j < 8, ¬X (Z m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  intro p hp j hj hx
  have hp1 : 232 ≤ p.1 ∧ p.1 ≤ 280 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [← add_ofNat_add] at hx
  have e := zN g (a := p.1 + j) (by omega)
  rcases hX _ hx with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> rw [e] at x1 x2 <;> omega

/-- `da::digest`'s change, as windows. -/
theorem ivDa {m : MachineData} (g : Geo m) :
    ∀ q, (InRange (Z m + BitVec.ofNat 64 72) 32 q ∨ InRange (Z m - BitVec.ofNat 64 2144) 2152 q) →
      Iv ((Z m).toNat + 72) ((Z m).toNat + 104) q ∨ Iv ((Z m).toNat - 2144) ((Z m).toNat + 8) q := fun q hq => by
  have hZ := g.hZ; have h0 := g.h0
  rcases hq with hq | hq
  · have := zr g (o := 72) (by omega) hq
    exact .inl ⟨this.1, by omega⟩
  · have := zr' g (a := 2144) (by omega) (by omega) hq
    exact .inr ⟨this.1, by omega⟩

variable [XHostV]

/-- Back from the commitment's digest at directive 46. -/
structure A46 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 46)
  rsp : rspOf st.data = Z m + BitVec.ofNat 64 16
  cf : CallFrame m (Z m) (ws m) st.data
  sv : WordsAt st.data.dmem (Z m) (sv m)
  rbp : st.data.regs.get64 .rbp = Z m + BitVec.ofNat 64 72
  rbx : st.data.regs.get64 .rbx = Z m + BitVec.ofNat 64 72
  r12 : st.data.regs.get64 .r12 = Z m + BitVec.ofNat 64 72
  r14 : st.data.regs.get64 .r14 = Z m + BitVec.ofNat 64 104
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 128
  seed : ∀ t < 4, word st.data.dmem (Z m + BitVec.ofNat 64 (104 + 8 * t)) =
    word m.dmem (gOf m + BitVec.ofNat 64 (128 + 8 * t))
  d0 : ∀ t < 4, word st.data.dmem (Z m + BitVec.ofNat 64 (136 + 8 * t)) =
    (lane (keccak256L (lB m.dmem (lsOf m) 0)) t).toBitVec
  d1 : ∀ t < 4, word st.data.dmem (Z m + BitVec.ofNat 64 (168 + 8 * t)) =
    (lane (keccak256L (lB m.dmem (lsOf m) 1)) t).toBitVec
  dd : ∃ dw, DaOk m.dmem (daOf m) dw ∧ ∀ t < 4, word st.data.dmem (Z m + BitVec.ofNat 64 (200 + 8 * t)) = dw t
  fr : SameOutside m.dmem st.data.dmem (InRange (K m) (stack + 2424))

/-- **The commitment's digest.** -/
theorem s39 {k : Nat} (hp : Placed code k)
    (hda : Spec (Labels.label X86.Code.F.Da_digest_f98daad0.sym) DaDigest.Pre DaDigest.Post)
    (hts : Spec (Labels.label X86.Code.F.Merkle_hash_to_scalars_729d8cd6.sym) HashScalars.Pre HashScalars.Post)
    {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : A39 k m st) : Eventually stepX (A46 k m) st := by
  have g := geo hpre.sp hpre.kNw
  have hZ := g.hZ; have hK := g.hK; have h0 := g.h0; have k0 := g.k0; have e0 := g.e0
  have hal := hpre.al
  have hk := hA.cf.kept
  obtain ⟨zM, zNw⟩ := kPart g hpre.kMap hk (b := Z m) (n := 288) (by omega_only [hZ, hK, h0])
    (by omega_only [hZ, hK, h0, k0])
  let E := Env.ofMachine st.data [(Z m, 288)] (fun _ => 0) (Host.addrOf (k + 43)).toBitVec
  have hwf : E.WF := by env_with [⟨zM, zNw⟩] []
  have hm : Match E S39 st.data := by
    match_with using [S39] [hA.r12, hA.r14, hA.rbx, hA.rsp, hA.rbp] [hZ, hal, h0]
  ok_split w39_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  walk_open hp w39 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm1.kept hwf)
  have hf1 := frR hm1 hwf a10 (r := 0) rfl rfl
  have iv1 := ivWalk (m := m) (lo := 8) (hi := 16) (lim := [(0, 8, 16)]) (by decide)
  have hfr1 := frIv g hA.fr hf1 iv1 (by omega_only [hZ, h0]) (by omega_only []) (by omega_only [hZ, h0])
    (by omega_only [])
  have cf1 : CallFrame m (Z m) (ws m) st1.data :=
    hA.cf.walk hm1 hwf a10 (r := 0) rfl (by simp [wordsAvoid, ws]) (by simp)
  have hsp1 : rspOf st1.data = Z m + BitVec.ofNat 64 8 := (reg_of hm1 a6).trans (eval_ptr rfl 8)
  have z8 := zN g (a := 8) (by omega_only [])
  have z72 := zN g (a := 72) (by omega_only [])
  have z2144 := zSub g (a := 2144) (by omega_only [])
  have hout : DaDigest.outOf st1.data = Z m + BitVec.ofNat 64 72 := (reg_of hm1 a4).trans (eval_ptr rfl 72)
  have hrt : DaDigest.rtOf st1.data = daOf m := (reg_of hm1 a3).trans hA.r13
  have hG : DaDigest.G st1.data = Z m - BitVec.ofNat 64 2144 := by
    unfold DaDigest.G
    rw [hsp1]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by rw [z8]; omega_only [hZ, h0]), z8, z2144]
    omega_only [hZ, h0]
  have rN := hpre.rNw; have rK := hpre.rK; have lbN := hpre.lbNw; have lbK := hpre.lbK
  unfold NoWrap at rN lbN
  unfold Apart at rK lbK
  obtain ⟨oM, oN⟩ := kPart g hpre.kMap hk1 (b := Z m + BitVec.ofNat 64 72) (n := 32)
    (by omega_only [z72, hZ, hK, h0]) (by omega_only [z72, hZ, hK, h0, k0])
  obtain ⟨gM, gN⟩ := kPart g hpre.kMap hk1 (b := Z m - BitVec.ofNat 64 2144) (n := 2160)
    (by omega_only [z2144, hZ, hK, h0]) (by omega_only [z2144, hZ, hK, h0, k0])
  obtain ⟨rcA, rhoA, piA⟩ := ImageFacts.keccakF_tables hpre.img
  have hget : st1.data.dmem.get? (daOf m) = m.dmem.get? (daOf m) := by
    have := hfr1 _ (outK g hpre.rNw hpre.rK (j := 0) (by decide))
    rwa [show daOf m + BitVec.ofNat 64 0 = daOf m from BitVec.add_zero _] at this
  have hasR : DaDigest.hasRoot st1.data ↔ hasRoot m.dmem (daOf m) := by
    unfold DaDigest.hasRoot hasRoot
    rw [hrt, hget]
  have hS : DaDigest.S st1.data = spg m.dmem (daOf m) := by
    unfold DaDigest.S spg
    refine s0_congr fun j hj => ?_
    unfold DaDigest.rootW rootW
    rw [hrt]
    exact wordK g hfr1 hpre.rNw hpre.rK (o := 1 + 8 * j) (by omega)
  have hB : DaDigest.rootB st1.data = DaDigestModel.bytesAt m.dmem (daOf m + BitVec.ofNat 64 1) 32 := by
    unfold DaDigest.rootB DaDigestModel.bytesAt
    rw [hrt]
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.mp hi
    rw [← add_ofNat_add, hfr1 _ (outK g hpre.rNw hpre.rK (j := 1 + i) (by omega))]
  have hP : DaDigest.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hpre.lbNw, hpre.lbLo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, hpre.rcLo, ?_,
      ?_, hpre.rhoNw, ?_, ?_, hpre.piNw, ?_, hpre.rhoPi, ?_, ?_, ?_, ?_⟩
    · rw [hout]; exact oM
    · rw [hout]; exact oN
    · rw [hrt]; exact hpre.rMap.of_kept hk1
    · rw [hrt]; exact hpre.rNw
    · exact bytesAtK g hfr1 hpre.lAt (by rw [show DaDigestModel.label.length = 23 from rfl]; exact hpre.lbNw)
        (by rw [show DaDigestModel.label.length = 23 from rfl]; exact hpre.lbK)
    · rw [hsp1, z8]; omega_only [hZ, h0]
    · rw [hG]; exact gM
    · rw [hG]; exact gN
    · rw [hsp1, z8]; omega_only [hZ, h0, hal]
    · exact (hm1.df.trans hA.cf.df).trans hpre.df
    · rw [hout, hG]; unfold Apart; rw [z72, z2144]; omega_only [hZ, h0]
    · rw [hrt, hG]; unfold Apart; rw [z2144]; omega_only [rK, hZ, hK, h0]
    · rw [hG]; unfold Apart; rw [z2144]; omega_only [lbK, hZ, hK, h0]
    · exact bytesAtK g hfr1 rcA (by rw [rcBytes_length]; exact hpre.rcNw) (by rw [rcBytes_length]; exact hpre.rcK)
    · have := hpre.rcK; rw [hG]; unfold Apart at this ⊢; rw [z2144]; omega_only [this, hZ, hK, h0]
    · exact bytesAtK g hfr1 rhoA (by rw [rhoBytes_length]; exact hpre.rhoNw)
        (by rw [rhoBytes_length]; exact hpre.rhoK)
    · have := hpre.rhoK; rw [hG]; unfold Apart at this ⊢; rw [z2144]; omega_only [this, hZ, hK, h0]
    · exact bytesAtK g hfr1 piA (by rw [piBytes_length]; exact hpre.piNw) (by rw [piBytes_length]; exact hpre.piK)
    · have := hpre.piK; rw [hG]; unfold Apart at this ⊢; rw [z2144]; omega_only [this, hZ, hK, h0]
    · rw [hout, hrt]; unfold Apart; rw [z72]; omega_only [rK, hZ, hK, h0]
    · rw [hout]; unfold Apart; rw [z72]; omega_only [lbK, hZ, hK, h0]
    · rw [hrt]; exact hpre.rL
    · intro hr
      obtain ⟨n, hn, ho⟩ := hpre.found (hasR.mp hr)
      exact ⟨n, hn, by rw [hS]; exact ho⟩
  refine CallFrame.step cf1 hpc1 hda hP
    (X := fun p => InRange (Z m + BitVec.ofNat 64 72) 32 p ∨ InRange (Z m - BitVec.ofNat 64 2144) 2152 p)
    (fun d' hq => ⟨by have := hq.2.2.1; rw [hout, hG] at this; exact this, hq.2.2.2⟩)
    (wsIv g (ivDa g) (by omega_only []) (by omega_only [])) fun st2 hpc2 hsp2 hq2 cf2 hcs2 => ?_
  have hf2 : SameOutside st1.data.dmem st2.data.dmem
      (fun p => InRange (Z m + BitVec.ofNat 64 72) 32 p ∨ InRange (Z m - BitVec.ofNat 64 2144) 2152 p) := by
    have := hq2.2.2.1; rw [hout, hG] at this; exact this
  have hfr2 := frIv g hfr1 hf2 (ivDa g) (by omega_only [hZ, h0]) (by omega_only []) (by omega_only [hZ, h0])
    (by omega_only [])
  let dw : Nat → BitVec 64 := fun j => word st2.data.dmem (Z m + BitVec.ofNat 64 (72 + 8 * j))
  have hDa : DaOk m.dmem (daOf m) dw := by
    refine ⟨fun hn j hj => ?_, fun hr => ?_⟩
    · have := hq2.1 (fun h => hn (hasR.mp h)) j hj
      rw [hout, ← add_ofNat_add] at this
      exact this
    · obtain ⟨n, hn, hok, hmin, hw⟩ := hq2.2.1 (hasR.mpr hr)
      rw [hS] at hok hmin
      refine ⟨n, hn, hok, hmin, fun j hj => ?_⟩
      have := hw j hj
      rw [hout, hS, hB, ← add_ofNat_add] at this
      exact this
  have hsp2' : rspOf st2.data = Z m + BitVec.ofNat 64 16 := rsp_back (o := 8) hsp1 hsp2
  have r12_2 : st2.data.regs.get64 .r12 = Z m + BitVec.ofNat 64 72 :=
    (hcs2 .r12 rfl).trans ((reg_of hm1 a7).trans (eval_ptr rfl 72))
  have r14_2 : st2.data.regs.get64 .r14 = Z m + BitVec.ofNat 64 104 :=
    (hcs2 .r14 rfl).trans ((reg_of hm1 a8).trans (eval_ptr rfl 104))
  have rbx_2 : st2.data.regs.get64 .rbx = Z m + BitVec.ofNat 64 72 :=
    (hcs2 .rbx rfl).trans ((reg_of hm1 a2).trans (eval_ptr rfl 72))
  have rbp_2 : st2.data.regs.get64 .rbp = Z m + BitVec.ofNat 64 72 :=
    (hcs2 .rbp rfl).trans ((reg_of hm1 a5).trans (eval_ptr rfl 72))
  obtain ⟨zM2, -⟩ := kPart g hpre.kMap cf2.kept (b := Z m) (n := 288) (by omega_only [hZ, hK, h0])
    (by omega_only [hZ, hK, h0, k0])
  let E2 := Env.ofMachine st2.data [(Z m, 288)] (fun _ => 0) (Host.addrOf (k + 46)).toBitVec
  have hwf2 : E2.WF := by env_with [⟨zM2, zNw⟩] []
  have hm2 : Match E2 S43 st2.data := by
    match_with using [S43] [r12_2, r14_2, rbx_2, hsp2', rbp_2] [hZ, hal, h0]
  ok_split w43_ok with b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  walk_open hp w43 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
  have hf3 := frR hm3 hwf2 b10 (r := 0) rfl rfl
  have hfr3 := frIv g hfr2 hf3 iv1 (by omega_only [hZ, h0]) (by omega_only []) (by omega_only [hZ, h0])
    (by omega_only [])
  have cf3 : CallFrame m (Z m) (ws m) st3.data :=
    cf2.walk hm3 hwf2 b10 (r := 0) rfl (by simp [wordsAvoid, ws]) (by simp)
  have z200 := zN g (a := 200) (by omega_only [])
  have z56 := zSub g (a := 56) (by omega_only [])
  obtain ⟨hM3, hN3⟩ := kPart g hpre.kMap cf3.kept (b := Z m + BitVec.ofNat 64 72) (n := 32)
    (by omega_only [z72, hZ, hK, h0]) (by omega_only [z72, hZ, hK, h0, k0])
  refine htsStep g hpre.kMap hpc3 hts cf3 ((reg_of hm3 b6).trans (eval_ptr rfl 8)) (o := 200) (by decide)
    (by decide) ((reg_of hm3 b4).trans (eval_ptr rfl 200)) ((reg_of hm3 b3).trans (eval_ptr rfl 72)) hM3 hN3
    (by unfold Apart; omega_only [z72, z200]) (by unfold Apart; rw [z72, z56]; omega_only [hZ, h0])
    fun st4 hpc4 hsp4 hw4 hf4 cf4 hcs4 => .done _ ?_
  have iv4 := ivHts g (o := 200) (by decide)
  refine ⟨hpc4, hsp4, cf4, ?_, ?_, ?_, ?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    ⟨dw, hDa, fun t ht => ?_⟩, ?_⟩
  · refine wordsIv g hf4 iv4 (wordsIv g hf3 iv1 (wordsIv g hf2 (ivDa g) (wordsIv g hf1 iv1 hA.sv ?_) ?_) ?_) ?_ <;>
    · intro p hp
      simp only [sv, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> omega_only [hZ, h0]
  · exact (hcs4 .rbp rfl).trans ((reg_of hm3 b5).trans (eval_ptr rfl 72))
  · exact (hcs4 .rbx rfl).trans ((reg_of hm3 b2).trans (eval_ptr rfl 72))
  · exact (hcs4 .r12 rfl).trans ((reg_of hm3 b7).trans (eval_ptr rfl 72))
  · exact (hcs4 .r14 rfl).trans ((reg_of hm3 b8).trans (eval_ptr rfl 104))
  · exact (hcs4 .r15 rfl).trans ((reg_all hm3 b1 (q := .r15) (by simp)).trans
      ((hcs2 .r15 rfl).trans ((reg_all hm1 a1 (q := .r15) (by simp)).trans hA.r15)))
  · rw [keepIv g hf4 iv4 (by omega_only [ht]) (by omega_only [ht, hZ, h0]) (by omega_only [ht, hZ, h0]),
      keepIv g hf3 iv1 (by omega_only [ht]) (by omega_only [ht, hZ, h0]) (by omega_only [ht, hZ, h0]),
      keepIv g hf2 (ivDa g) (by omega_only [ht]) (by omega_only [ht, hZ, h0]) (by omega_only [ht, hZ, h0]),
      keepIv g hf1 iv1 (by omega_only [ht]) (by omega_only [ht, hZ, h0]) (by omega_only [ht, hZ, h0])]
    exact hA.seed t ht
  · rw [keepIv g hf4 iv4 (by omega_only [ht]) (by omega_only [ht, hZ, h0]) (by omega_only [ht, hZ, h0]),
      keepIv g hf3 iv1 (by omega_only [ht]) (by omega_only [ht, hZ, h0]) (by omega_only [ht, hZ, h0]),
      keepIv g hf2 (ivDa g) (by omega_only [ht]) (by omega_only [ht, hZ, h0]) (by omega_only [ht, hZ, h0]),
      keepIv g hf1 iv1 (by omega_only [ht]) (by omega_only [ht, hZ, h0]) (by omega_only [ht, hZ, h0])]
    exact hA.d0 t ht
  · rw [keepIv g hf4 iv4 (by omega_only [ht]) (by omega_only [ht, hZ, h0]) (by omega_only [ht, hZ, h0]),
      keepIv g hf3 iv1 (by omega_only [ht]) (by omega_only [ht, hZ, h0]) (by omega_only [ht, hZ, h0]),
      keepIv g hf2 (ivDa g) (by omega_only [ht]) (by omega_only [ht, hZ, h0]) (by omega_only [ht, hZ, h0]),
      keepIv g hf1 iv1 (by omega_only [ht]) (by omega_only [ht, hZ, h0]) (by omega_only [ht, hZ, h0])]
    exact hA.d1 t ht
  · rw [hw4 t ht, ← add_ofNat_add,
      keepIv g hf3 iv1 (by omega_only [ht]) (by omega_only [ht, hZ, h0]) (by omega_only [ht, hZ, h0])]
  · exact frIv g hfr3 hf4 iv4 (by omega_only [hZ, h0]) (by omega_only []) (by omega_only [hZ, h0])
      (by omega_only [])

end

end

end X86.Pilot.Sd
