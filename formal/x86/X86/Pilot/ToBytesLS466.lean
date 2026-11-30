module

public import X86.Pilot.ToBytesLBytes
public import X86.Pilot.ToBytesLFreeKit
public import X86.Cfg.Tac2Kit
public import X86.Pilot.ToBytesWalksL1
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: past a level

`s466`: from `A466`, `w466` frees `nodes` (its capacity `dN` nonzero: the leaves skipping the call are refuted),
`CallFrame.free`; `distinct`, the vector and the frame survive. Then `w472`: the next level (`A351 (l + 1)`) or the
phase's end (`A501`, `lb351_top`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort X86.Pilot.ToBytesSearch

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **Past a level.** -/
theorem s466 {k : Nat} (hp : Placed code k) (hlibc : Alloc.Libc) {m : MachineData} (hpre : Pre m) (p : Nat)
    (c q : BitVec 64) (l : Nat) (nb : BitVec 64) (st : MachineState) (hA : A466 k m p c q l nb st) :
    Eventually (stepX) (fun st' => A351 k m p c q (l + 1) st' ∨ A501 k m p c q st') st := by
  have hwin := hpre.win
  obtain ⟨hB, hWc, hE, hal, hV⟩ := gT hwin
  have gh : G.h = 104 := rfl
  have gc : G.c = 264 := rfl
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  obtain ⟨fM0, -, -⟩ := frameT hwin (Kept.refl m.dmem)
  have hph := hpre.phase p hA.lt
  have hdN : 0 < dN m p := ldN_pos hph.pos
  have hdNle := ldN_le m p
  have hN := hph.le
  have hht : heightOf m p ≤ 32 := hph.height
  have hdNlt : dN m p < 2 ^ 64 := by omega
  have w72 : word st.data.dmem (fa m 72) = BitVec.ofNat 64 (dN m p) :=
    hM.cf.word_at (o := 72) (v := BitVec.ofNat 64 (dN m p)) (by simp [ws411])
  let E := Env.ofMachine st.data [(B G m, 288)] (fun _ => 0) (Host.addrOf (k + 472)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hm : Match E S466 st.data := by match_with using [S466] [hA.rsp, hA.regs.r13, hA.regs.r14] [hal]
  have l72 : E.load 0 72 8 = BitVec.ofNat 64 (dN m p) := by rw [load_eq (r := 0) rfl fM (by decide)]; exact w72
  ok_split w466_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b1 b2 b3 b4 b5 b6 b7 b8
  walk_open hp w466 hwf hA.ip hm [l72] [hdN, hdNlt] as st1 hm1 hc1 hpc1
  -- `free(nodes)`
  have hM1 := Mid.walk0 hwin hM hm1 hwf b7 rfl rfl rfl
  have hc1' := lfr hwin hm1 hwf b7 rfl rfl
  have hbf1 := hA.buf.lkeep hwin hc1'
  have hdv1 := hA.dv.lkeep hwin hc1'
  have hstk := stkT hwin
  obtain ⟨hWn, hRn⟩ := hstk.nat
  have hs0 := hstk.sp
  have hsp1 : rspOf st1.data = MallocKit.R 272 m := (reg_of hm1 b3).trans ((eval_ptr rfl 8).trans (rT m).symm)
  have hdi : reg st1.data .rdi = nb := (reg_of hm1 b2).trans hA.r12
  have hk1 := hM1.cf.kept
  have hwe : Alloc.win st1.data = MallocKit.W 272 m := by
    unfold Alloc.win
    rw [hsp1]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by omega), hRn, hWn]
    omega
  have hwS : ∀ x, InRange (Alloc.win st1.data) stack x → (m.dmem.get? x).isSome := fun x hx => by
    rw [hwe] at hx
    obtain ⟨j, hj, rfl⟩ := of_inRange hx
    exact hstk.wMap j (by omega)
  have wNw := hstk.wNw
  unfold NoWrap at wNw
  have hwN : ∀ x, InRange (Alloc.win st1.data) stack x → x.toNat + stack < (B G m).toNat + 8 + stack ∧
      (B G m).toNat + 8 ≤ x.toNat + stack := fun x hx => by
    rw [hwe, inRange_iff (by omega)] at hx
    omega
  have hnz := hbf1.nz
  have hnw := hbf1.nw
  have hown : Owned st1.data (reg st1.data .rdi) (40 * dN m p) := by
    unfold Owned
    rw [hdi, hwe]
    exact ⟨hbf1.lv, hbf1.map, hnw, hbf1.reg,
      fresh_apart hbf1.fresh hnw (hstk.wMap.mono (by omega)) (by omega) (by omega)⟩
  have hP : FreePre st1.data := ⟨MallocKit.mallocPre hstk hsp1 hk1 hM1.cf.df, .inr ⟨_, hown⟩⟩
  have hlv1 : live st1.data.dmem (reg st1.data .rdi) = some (40 * dN m p) := by rw [hdi]; exact hbf1.lv
  have hnz1 : reg st1.data .rdi ≠ 0 := by rw [hdi]; exact hnz
  refine X86.Cfg.CallFrame.free hM1.cf hpc1 hlibc.free hP (X := fun a => InRange nb (40 * dN m p) a ∨
    InRange base size a ∨ InRange (Alloc.win st1.data) stack a) (Rf := InRange nb (40 * dN m p))
    (fun d' hq => ?_) (fun w hw j hj hx => ?_) fun st2 hpc2 hsp2 hq hcfo hcs2 => ?_
  · have h := hq.2 _ hlv1 hnz1
    rw [hdi] at h
    exact ⟨h.2.2.2.1, h.2.2.2.2⟩
  · have hw' := (WsOk.of_check rfl : WsOk G (ws411 m p c q nb l)) w hw
    rw [← add_ofNat_add] at hx
    have e : (B G m + BitVec.ofNat 64 (w.1 + j)).toNat = (B G m).toNat + (w.1 + j) :=
      toNat_add_ofNat _ _ (by omega_only [hB, hE, hw', hj, gh, gc])
    rcases hx with hx | hx | hx
    · exact fresh_not hbf1.fresh (fM0 _ (by omega_only [hw', hj, gh, gc])) hx
    · have b0 := base_nw (self := ‹AllocModel›)
      unfold NoWrap at b0
      unfold Apart at fG
      rw [inRange_iff b0, e] at hx
      omega_only [hx, fG, hw', hj, gh, gc]
    · have := hwN _ hx
      rw [e] at this
      omega_only [this, hw', hj, gh, gc]
  -- after the call
  obtain ⟨hnone, -, hlvo, hfr2, -⟩ := hq.2 _ hlv1 hnz1
  rw [hdi] at hnone hlvo hfr2
  unfold AFrame at hfr2
  have hkm2 : Kept m.dmem st2.data.dmem := fun a ha => hcfo.kept a (fresh_not hbf1.fresh ha) ha
  have hcf2 : CallFrame m (B G m) (ws411 m p c q nb l) st2.data := X86.Cfg.CallFrame.rebase hcfo rfl hkm2
  have hv1 := hM1.vec
  have hd1 := hv1.hdr
  have hc0 : capW st1.data.dmem (V G m) ≠ 0 := by
    have h1 := hd1.lenle
    have h2 := hv1.len
    have h3 := lb430_pos m p l (nodesOf m p l).length
    rw [lb430_end] at h3
    omega
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hd1.own hc0
  simp only [Nat.mul_one] at o2 o3 o4 o5 o6 o7
  have hsN := hd1.sNw
  have b0 := base_nw (self := ‹AllocModel›)
  -- the changed bytes miss the vector's header
  have hXV : ∀ x, (InRange nb (40 * dN m p) x ∨ InRange base size x ∨ InRange (Alloc.win st1.data) stack x) →
      ¬InRange (V G m) 24 x := fun x hx hxV => by
    obtain ⟨j, hj, rfl⟩ := of_inRange hxV
    rcases hx with hx | hx | hx
    · exact fresh_not hbf1.fresh (hdr_mapped hwin j hj) hx
    · exact lnot_in hd1.sG hsN b0 (lin_self hsN hj) hx
    · have := hwN _ hx
      unfold NoWrap at hsN
      rw [toNat_add_ofNat _ _ (by omega), hV] at this
      omega
  have hv2 : VecOk G m st2.data.dmem (b351 m p (l + 1)) := by
    refine lvec_keep hv1 hfr2 hXV (fun _ x hx hxP => ?_) fun _ => hlvo _ ?_
    · rcases hx with hx | hx | hx
      · exact lnot_in (hbf1.out hc0) hnw o4 hx hxP
      · exact lnot_in o5 o4 b0 hxP hx
      · exact fresh_not hv1.fresh (hwS _ hx) hxP
    · exact (lne_of_apart (hbf1.out hc0) (by omega) (by omega)).symm
  have hfr : SameOutside m.dmem st2.data.dmem (Xf G m) := (hM1.fr.trans hfr2).mono fun x hx => hx.elim id
    fun hx => by
      rcases hx with hx | hx | hx
      · exact .inr (.inr (none_of_in hbf1.fresh hx))
      · exact .inr (.inl hx)
      · have := hwN _ hx
        have wN := hwin.wNw
        rw [gc] at wN
        unfold NoWrap at wN
        have h' : InRange (Wc G m) (stack + G.c + 256) x := by
          rw [gc]
          exact (inRange_iff (by omega_only [wN])).mpr
            ⟨by omega_only [this, hB, hWc], by omega_only [this, hB, hWc]⟩
        exact .inl h'
  have hM2 : Mid G (ws411 m p c q nb l) m (b351 m p (l + 1)) st2.data :=
    Mid.ofLv ⟨hcf2, hv2, hfr⟩ hM1 fun x hx => hlvo x fun e => by
      have h0 := hbf1.fresh 0 (by omega)
      rw [BitVec.add_zero, ← e] at h0
      rw [h0] at hx
      exact absurd hx (by decide)
  have hdv2 : DV m p c q (dIdx m p) st2.data.dmem := by
    refine hdv1.lchg hwin hfr2 (fun h0 i hi hx => ?_) hXV fun h0 => hlvo _ ?_
    · have hq := hdv1.buf h0
      rcases hx with hx | hx | hx
      · exact lnot_in (hA.apQ h0).symm hq.nw hnw (lin_self hq.nw hi) hx
      · exact lnot_in hq.reg hq.nw b0 (lin_self hq.nw hi) hx
      · have := hwS _ hx
        rw [hq.fresh i hi] at this
        exact absurd this (by decide)
    · exact (lne_of_apart (hA.apQ h0) (by omega) (by omega)).symm
  -- `w472`: the next level or the phase's end
  obtain ⟨gM, -, -⟩ := frameT hwin hkm2
  have hsp2' : rspOf st2.data = B G m + BitVec.ofNat 64 16 := by
    rw [hsp2, hsp1, rT, BitVec.add_assoc]
    rfl
  have h13 : st2.data.regs.get64 .r13 = fa m 64 := (hcs2 .r13 rfl).trans ((reg_of hm1 b4).trans (eval_ptr rfl 64))
  have h14 : st2.data.regs.get64 .r14 = fa m 120 := (hcs2 .r14 rfl).trans ((reg_of hm1 b5).trans (eval_ptr rfl 120))
  let E3 := Env.ofMachine st2.data [(B G m, 288)] (fun _ => 0) 0
  have hwf3 : E3.WF := by env_with [⟨gM, fN⟩] []
  have hm3 : Match E3 S472 st2.data := by match_with using [S472] [hsp2', h13, h14] [hal]
  have m112 : E3.load 0 112 8 = BitVec.ofNat 64 (l + 1) := by
    rw [load_eq (r := 0) rfl gM (by decide)]
    exact hcf2.word_at (o := 112) (v := BitVec.ofNat 64 (l + 1)) (by simp [ws411])
  have m96 : E3.load 0 96 8 = BitVec.ofNat 64 (heightOf m p) := by
    rw [load_eq (r := 0) rfl gM (by decide)]
    refine (hcf2.word_at (o := 96) (v := hW m p) (by simp [ws411, ws382, ws351, wsQ])).trans ?_
    simp only [heightOf, path, pathAt, List.length_map, List.length_range]
    exact wN _
  have m24 : E3.load 0 24 8 = BitVec.ofNat 64 (40 * dN m p) := by
    rw [load_eq (r := 0) rfl gM (by decide)]
    exact hcf2.word_at (o := 24) (v := BitVec.ofNat 64 (40 * dN m p)) (by simp [ws411])
  have m88 : E3.load 0 88 8 = BitVec.ofNat 64 (dN m p) := by
    rw [load_eq (r := 0) rfl gM (by decide)]
    exact hcf2.word_at (o := 88) (v := BitVec.ofNat 64 (dN m p)) (by simp [ws411, ws382, ws351])
  have hhl := hA.hl
  have hend : ∀ v, CmpOp.apply .eq .W64 (E3.load 0 112 8) (E3.load 0 96 8) = v →
      (l + 1 = heightOf m p ↔ v = true) :=
    fun v hv => by rw [← hv, ceq, m112, m96, lofNat_eq (by omega) (by omega)]
  ok_split w472_ok with c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  have hww : writesWithin w472.S0 [] = true := by simp only [writesWithin, c9, List.all_nil]
  walk_open hp w472 hwf3 hpc2 hm3 [] [] as st3 hm4 hc3 hpc3
  · -- the next level
    have hl : (!CmpOp.apply .eq .W64 (E3.load 0 112 8) (E3.load 0 96 8)) = true := hc3.1
    rw [Bool.not_eq_true'] at hl
    have hne : l + 1 ≠ heightOf m p := fun e => absurd ((hend _ hl).mp e) (by decide)
    have hd3 : st3.data.dmem = st2.data.dmem := hm4.dmem_eq hwf3 c9
    refine .done _ (.inl ⟨hpc3, hA.lt, by omega, (reg_of hm4 c4).trans (eval_ptr rfl 16),
      (reg_of hm4 c8).trans m112, (reg_of hm4 c5).trans m88, (reg_of hm4 c3).trans m24,
      ⟨(reg_of hm4 c6).trans (eval_ptr rfl 64), (reg_of hm4 c7).trans (eval_ptr rfl 120)⟩,
      Mid.sub (Mid.walk0 hwin hM2 hm4 hwf3 hww rfl rfl rfl) fun x hx => ?_, hd3 ▸ hdv2⟩)
    simp only [ws411, ws382, List.mem_append]
    exact .inl (.inl hx)
  · -- the phase's end
    have hl : (!CmpOp.apply .eq .W64 (E3.load 0 112 8) (E3.load 0 96 8)) = false := hc3.1
    rw [Bool.not_eq_false'] at hl
    have he := (hend _ hl).mpr rfl
    have hd3 : st3.data.dmem = st2.data.dmem := hm4.dmem_eq hwf3 c9
    refine .done _ (.inr ⟨hpc3, hA.lt, (reg_of hm4 c4).trans (eval_ptr rfl 16), ?_, hd3 ▸ hdv2⟩)
    rw [← lb351_top hph.pos, ← he]
    refine Mid.sub (Mid.walk0 hwin hM2 hm4 hwf3 hww rfl rfl rfl) fun x hx => ?_
    simp only [ws501, ws411, ws382, ws351, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with hx | hx
    · exact .inl (.inl (.inl hx))
    · exact .inl (.inl (.inr (.inr (.inr hx))))

end

end

end X86.Pilot.ToBytes
