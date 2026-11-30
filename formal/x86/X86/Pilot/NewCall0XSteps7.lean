module

public import X86.Pilot.NewCall0XKit9
public import X86.Pilot.NewCall0XSteps1
public import X86.Code.F.Hints_digit_hints
import all X86.Pilot.NewCall0W5
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's `digit_hints`

Given `digit_hints`' contract (`DigH`) and a nonempty registry: `s1511`, `digit_hints(layer l's codeword digits, 4)`
into the vector at frame 576 (`digHs`, its block fresh and apart from the hints'). `xl_out`: `XL` through a change of
the frame outside the vector's header. `g_pow`'s tables from the image (`NewCall0XKit8`).
-/

namespace X86.Pilot.NewCall0XSteps7

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Code.F.New_call X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel
  X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2
  X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XKit8 X86.Pilot.NewCall0XKit9 X86.Pilot.NewCall0XSteps1
  X86.Pilot.NewCall0W5 X86.Pilot.PushLoopKit

@[expose] public section

/-- **`XL` through a change** of the frame from offset 16 outside the vector's header at 592. -/
theorem xl_out {m : MachineData} {i : Nat} {d d' : DataMem} {l : Nat} (h : XL m i d l)
    (hk : ∀ o, 16 ≤ o → o < 3392 → (o < 592 ∨ 616 ≤ o) →
      d'.get? (R m + BitVec.ofNat 64 o) = d.get? (R m + BitVec.ofNat 64 o)) : XL m i d' l := by
  obtain ⟨lt, ok0, ok1, ⟨p0, p1, c0⟩, c1, cw, fl⟩ := h
  have hw : ∀ o, 600 ≤ o → o + 8 ≤ 3376 →
      word d' (SP m + BitVec.ofNat 64 o) = word d (SP m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => word_congr fun j hj => by rw [sp_add]; exact hk _ (by omega) (by omega) (by omega)
  have hc : ∀ {o s n : Nat} {x : BitVec 128}, 600 ≤ o → o + n ≤ 3376 →
      CwSeg d (SP m + BitVec.ofNat 64 o) x s n → CwSeg d' (SP m + BitVec.ofNat 64 o) x s n := fun h1 h2 hc j hj => by
    rw [← hc j hj, sp_add]; exact hk _ (by omega) (by omega) (by omega)
  refine ⟨lt, ok0, ok1, ⟨(hw _ (by decide) (by decide)).trans p0, (hw _ (by decide) (by decide)).trans p1,
    hc (by decide) (by decide) c0⟩, hc (by decide) (by decide) c1, hc (by decide) (by decide) cw, ?_⟩
  rw [← fl, sp_r]
  exact hk _ (by decide) (by decide) (by decide)

variable [AllocModel] [XHost]

/-- **`digit_hints`** (1511 to 1517). -/
theorem s1511 {k : Nat} (hp : Placed code k) (hsz : 0 < size)
    (hdh : Spec (Labels.label X86.Code.F.Hints_digit_hints.sym) DigH.Pre DigH.Post) : S1511 k := by
  intro m hpre hx i d0 l st h0 hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1517)).toBitVec
  have hwf : E.WF := env0 hpre hX.xh.xb.cf.kept _
  have hm : Match E S1511 st.data := by
    have h0' : Match E (init [3392] [(.rbx, .ptr 0 192), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.rbx.trans (sp_r m 176)).trans (eval_ptr rfl 192).symm,
        hX.xh.xb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w1511_ok with kp bx cx dx si di sp r15 ra ww rg
  walk_open hp w1511 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hB := hX.xh.xb
  have hf1 := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8 := (reg_of hm1 sp).trans (eval_ptr rfl 8)
  have hrdi : reg st1.data .rdi = SP m + BitVec.ofNat 64 576 :=
    (reg_of hm1 di).trans ((eval_ptr rfl 592).trans (sp_r m 576).symm)
  have hrsi : reg st1.data .rsi = SP m + BitVec.ofNat 64 2240 :=
    (reg_of hm1 si).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)
  have hrdx : reg st1.data .rdx = BitVec.ofNat 64 58 := reg_of hm1 dx
  have hrcx : reg st1.data .rcx = BitVec.ofNat 64 4 := reg_of hm1 cx
  have hl58 : DigH.lenOf st1.data = 58 := by unfold DigH.lenOf; rw [hrdx]; rfl
  have hs4 : DigH.szOf st1.data = 4 := by unfold DigH.szOf; rw [hrcx]; rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hv : (SP m + BitVec.ofNat 64 176).toNat = (R m).toNat + 192 := by rw [sp_r]; exact r_off hpre (by decide)
  have he : (SP m + BitVec.ofNat 64 576).toNat = (R m).toNat + 592 := by rw [sp_r]; exact r_off hpre (by decide)
  have hc2 : (SP m + BitVec.ofNat 64 2240).toNat = (R m).toNat + 2256 := by rw [sp_r]; exact r_off hpre (by decide)
  have hW1 : (MallocKit.W 312 st1.data).toNat = (R m).toNat + 8 - (stack + 312) := by
    unfold MallocKit.W
    rw [hsp1]
    rw [toNat_below (by rw [hR8]; omega_only [g0, g3, hK]), hR8]
  have hW1' : (DigH.W st1.data).toNat = (R m).toNat + 8 - (stack + 312) := hW1
  have kG := hpre.kG
  unfold Apart at kG
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans hk01
  have hlv1 : live st1.data.dmem = live st.data.dmem := live_walk hpre hf1 (by decide)
  have hfr0 : ∀ q, (R m).toNat ≤ q.toNat → q.toNat < (R m).toNat + 3392 → (d0.get? q).isSome :=
    fun q h1 h2 => STKAt.mapped_in (z_d0 hpre hB) (r_in_Z hpre h1 h2)
  have hfr1 : Fr m d0 st1.data.dmem := (hB.fr.trans hf1).mono fun q hq => by
    rcases hq with hq | ⟨p, hp, h1, h2⟩
    · exact hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2]))
  have tb := tbl_st hx hfr1 h0
  obtain ⟨gl, gh, gm, glh⟩ := hx.gT
  have hZ : ∀ {l : Label} {n : Nat}, ((X86.Code.image.find l).map fun p => usizes p.1) = some n → 0 < n →
      n < 2 ^ 64 → Apart (Labels.label l).toBitVec n (Z m) (stack + KS + 8) := fun hz h0 h1 =>
    ADEqT.apart_img hz h0 h1 hx.imgA (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hpre.kNw
      (by show 0 < stack + KS + 8; omega_only [hK])
  have hG : ∀ {l : Label} {n : Nat}, ((X86.Code.image.find l).map fun p => usizes p.1) = some n → 0 < n →
      n < 2 ^ 64 → Apart (Labels.label l).toBitVec n base size := fun hz h0 h1 =>
    ADEqT.apart_img hz h0 h1 hx.imgA (List.mem_cons_of_mem _ List.mem_cons_self) base_nw hsz
  have zl : Apart GPow.loT 524288 (Z m) (stack + KS + 8) := hZ loImg (by decide) (by decide)
  have zh : Apart GPow.hiT 524288 (Z m) (stack + KS + 8) := hZ hiImg (by decide) (by decide)
  have zm : Apart GPow.mT 8 (Z m) (stack + KS + 8) := hZ mImg (by decide) (by decide)
  have hwin : ∀ {a : BitVec 64} {n : Nat}, Apart a n (Z m) (stack + KS + 8) →
      Apart a n (DigH.W st1.data) (stack + 320) := fun h => by
    unfold Apart at h ⊢; omega_only [h, hW1', g0, g2, g3, hK]
  have hcw : DigH.cwOf st1.data = SP m + BitVec.ofNat 64 2240 := hrsi
  have hout : DigH.outOf st1.data = SP m + BitVec.ofNat 64 576 := hrdi
  have hdf1 : st1.data.df = false := hm1.df.trans (hB.cf.df.trans hpre.df)
  have hpre1 : DigH.Pre st1.data := by
    refine ⟨⟨by rw [hsp1, hR8]; omega_only [g0, g3, hK], ?_, ?_, ?_, hdf1⟩, by rw [hsp1, hR8]; omega_only [g5],
      by rw [hs4]; decide, by rw [hl58]; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, gl, ?_, gh,
      name_st (l := GPow.mL) (bs := GPow.mBytes) hx hfr1 h0 mImg (by decide)
        (Loaded.bytesAt (l := GPow.mL) (bs := GPow.mBytes) hx.img (by decide +kernel)) (by decide), gm, glh,
      hwin zl, hwin zh, hwin zm, hG loImg (by decide) (by decide), hG hiImg (by decide) (by decide),
      hG mImg (by decide) (by decide), by unfold DigH.nG; rw [hl58, hs4]; decide⟩
    · exact (part_ok hpre.kMap hpre.kNw hkm1 (by omega_only [hW1, g0, g2, g3, hK])
        (by omega_only [hW1, g0, g2, g3, hK])).1
    · exact (part_ok hpre.kMap hpre.kNw hkm1 (by omega_only [hW1, g0, g2, g3, hK])
        (by omega_only [hW1, g0, g2, g3, hK])).2
    · unfold Apart; omega_only [hW1, kG, g0, g2, g3, hK]
    · rw [hcw, hl58]
      exact (part_ok hpre.kMap hpre.kNw hkm1 (by rw [hc2]; omega_only [g0, g2, g3, hK])
        (by rw [hc2]; omega_only [g0, g2, g3, hK])).1
    · rw [hcw, hl58]
      exact (part_ok hpre.kMap hpre.kNw hkm1 (by rw [hc2]; omega_only [g0, g2, g3, hK])
        (by rw [hc2]; omega_only [g0, g2, g3, hK])).2
    · rw [hcw, hl58]; unfold Apart; rw [hc2]; omega_only [hW1', g0, g3, hK]
    · rw [hcw, hl58]; unfold Apart; rw [hc2]; omega_only [kG, g0, g2, g3, hK]
    · rw [hout]
      exact (part_ok hpre.kMap hpre.kNw hkm1 (by rw [he]; omega_only [g0, g2, g3, hK])
        (by rw [he]; omega_only [g0, g2, g3, hK])).1
    · rw [hout]
      exact (part_ok hpre.kMap hpre.kNw hkm1 (by rw [he]; omega_only [g0, g2, g3, hK])
        (by rw [he]; omega_only [g0, g2, g3, hK])).2
    · rw [hout]; unfold Apart; rw [he]; omega_only [hW1', g0, g3, hK]
    · rw [hout]; unfold Apart; rw [he]; omega_only [kG, g0, g2, g3, hK]
    · have := Mapped.of_bytesAt tb.1
      rwa [lo_len] at this
    · have := Mapped.of_bytesAt tb.2
      rwa [hi_len] at this
  have hcw1 : CwAt st1.data.dmem (SP m + BitVec.ofNat 64 2240) (xL m.dmem (xT m i) l) := fun j hj => by
    rw [← hX.xl.cw j hj, sp_add]
    exact hf1 _ fun ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      rw [r_off hpre (by omega)] at h1 h2
      omega
  refine call_leaf hpc1 hdh hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hvr, hel, hf2, hcs, hk2, hdf2⟩ := hQ
  rw [hout] at hvr hel hf2
  obtain ⟨-, hvv⟩ := digHs_of (mc := st1.data) (by rw [hcw]; exact hcw1) hl58 hs4 (gpE_st hx hfr1 h0) hel
  have hvN : NoWrap (SP m + BitVec.ofNat 64 176) 24 := by unfold NoWrap; rw [hv]; omega_only [g0, g6]
  have heN : NoWrap (SP m + BitVec.ofNat 64 576) 24 := by unfold NoWrap; rw [he]; omega_only [g0, g6]
  have hWN : NoWrap (DigH.W st1.data) (stack + 312) := by unfold NoWrap; omega_only [hW1', g0, g3, g6, hK]
  have hbnw := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbnw
  -- The new block's bytes were not data memory at the call.
  have hnb : ∀ q, InRange (ptrAt st2.data.dmem (SP m + BitVec.ofNat 64 576))
      (capAt st2.data.dmem (SP m + BitVec.ofNat 64 576) * 16) q → st1.data.dmem.get? q = none :=
    fun q h => fresh_at (fun j hj => hvr.nb j hj not_in0) h
  have hfm : ∀ q, (R m).toNat ≤ q.toNat → q.toNat < (R m).toNat + 3392 → (st1.data.dmem.get? q).isSome :=
    fun q h1 h2 => hk01 q (hfr0 q h1 h2)
  refine (hat_move2 hX.xh.h (hf1.trans hf2) ?hv ?hB ?hlv).elim fun H2 hbl => ?_
  case hv =>
    -- The header misses the changes.
    intro k hk hq
    have hq' : (SP m + BitVec.ofNat 64 176 + BitVec.ofNat 64 k).toNat = (R m).toNat + 192 + k := by
      rw [sp_add, r_off hpre (by omega_only [hk])]
      omega_only []
    rcases hq with ⟨p, hp, h1, h2⟩ | hq | hq | hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      rw [hq'] at h2
      omega
    · rw [inRange_iff heN, he, hq'] at hq
      omega
    · have h1 := hfm (SP m + BitVec.ofNat 64 176 + BitVec.ofNat 64 k) (by rw [hq']; omega) (by rw [hq']; omega)
      rw [hnb _ hq] at h1
      exact absurd h1 (by decide)
    · rw [inRange_iff hbnw, hq'] at hq
      omega_only [hq, kG, g0, g2, g3, hK, hk]
    · rw [inRange_iff hWN, hW1', hq'] at hq
      omega_only [hq, g0, g3, hK, hk]
  case hB =>
    -- The hints' blocks miss the changes.
    intro r hr hne k hk hq
    have fb := hX.xh.h.2.2 r hr hne
    have hf0 := fb.fresh k hk
    have hnw := fb.nw
    unfold NoWrap at hnw
    have hq' : (r.1 + BitVec.ofNat 64 k).toNat = r.1.toNat + k := toNat_add_ofNat _ _ (by omega)
    rcases hq with ⟨p, hp, h1, h2⟩ | hq | hq | hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      have h := hfr0 (r.1 + BitVec.ofNat 64 k) (by omega_only [h1]) (by omega_only [h2])
      rw [hf0] at h
      exact absurd h (by decide)
    · rw [inRange_iff heN, he] at hq
      have h := hfr0 (r.1 + BitVec.ofNat 64 k) (by omega_only [hq]) (by omega_only [hq])
      rw [hf0] at h
      exact absurd h (by decide)
    · have h := hk1 _ (fb.map k hk)
      rw [hnb _ hq] at h
      exact absurd h (by decide)
    · have hrg := fb.rg
      unfold Apart at hrg
      rw [inRange_iff hbnw, hq'] at hq
      omega_only [hq, hrg, hk]
    · rw [inRange_iff hWN, hW1'] at hq
      have h : (d0.get? (r.1 + BitVec.ofNat 64 k)).isSome :=
        STKAt.mapped_in (z_d0 hpre hB) (by rw [inRange_iff g4]; omega_only [hq, g0, g2, g3, hK])
      rw [hf0] at h
      exact absurd h (by decide)
  case hlv =>
    -- Their registry entries kept.
    intro r hr hne
    have fb := hX.xh.h.2.2 r hr hne
    have h0' := fb.map 0 fb.pos
    rw [BitVec.add_zero] at h0'
    rw [vr_live hvr (by decide) (hk1 _ h0'), hlv1]
  have hB2 : XB m i d0 st2 := by
    refine xb_move hpre hB (hf1.trans hf2) (fun q hq => ?_) (fun q hq => ?_) (hk01.trans hk2)
      (hdf2.trans hm1.df) (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl)
      (fun q hq => by rw [vr_live hvr (by decide) (hk01 q hq), hlv1])
    · rcases hq with ⟨p, hp, h1, h2⟩ | hq | hq | hq | hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        dsimp only at h1 h2
        exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2]))
      · rw [inRange_iff heN, he] at hq
        exact .inl (r_in_Z hpre (by omega_only [hq]) (by omega_only [hq]))
      · exact .inr (.inr (STPush.none_of_kept hk01 (hnb q hq)))
      · exact .inr (.inl hq)
      · rw [inRange_iff hWN, hW1'] at hq
        exact .inl (by rw [inRange_iff g4]; omega_only [hq, g0, g2, g3, hK])
    · intro o' ho'
      have h832 : 832 ≤ o' ∧ o' + 8 ≤ 3392 := by
        simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
      rcases hq with ⟨p, hp, h1, h2⟩ | hq | hq | hq | hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        dsimp only at h1 h2
        exact .inl (by omega_only [h2, h832])
      · rw [inRange_iff heN, he] at hq
        exact .inl (by omega_only [hq, h832])
      · have hc : capAt st2.data.dmem (SP m + BitVec.ofNat 64 576) ≠ 0 := fun hc => by
          rw [hc, Nat.zero_mul] at hq; exact not_in0 hq
        obtain ⟨-, -, -, o4, -, -⟩ := hvr.vec.own hc
        exact fresh_xbO hpre hB (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide)) o4
          (fun j hj => STPush.none_of_kept hk01 (hvr.nb j hj not_in0)) hq o' ho'
      · rw [inRange_iff hbnw] at hq
        omega_only [hq, kG, g0, g2, g3, hK, h832]
      · rw [inRange_iff hWN, hW1'] at hq
        exact .inl (by omega_only [hq, h832, g0, g3, hK])
  have hXL : XL m i st2.data.dmem l := xl_out hX.xl fun o h16 h3 hh => (hf1.trans hf2) _ fun hq => by
    have hq' : (R m + BitVec.ofNat 64 o).toNat = (R m).toNat + o := r_off hpre h3
    rcases hq with ⟨p, hp, h1, h2⟩ | hq | hq | hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      omega_only [h2, hq', h16]
    · rw [inRange_iff heN, he, hq'] at hq
      omega_only [hq, hh]
    · have h1 := hfm (R m + BitVec.ofNat 64 o) (by omega_only [hq']) (by omega_only [hq', h3])
      rw [hnb _ hq] at h1
      exact absurd h1 (by decide)
    · rw [inRange_iff hbnw, hq'] at hq
      omega_only [hq, kG, g0, g2, g3, hK, h3]
    · rw [inRange_iff hWN, hW1', hq'] at hq
      omega_only [hq, h16, g0, g3, hK]
  exact .done _ ⟨hpc2, ⟨hB2, H2⟩, hXL, vat_new hvr hk01 hvv, dsep_new hX.xh.h hk1 hbl hvr,
    (hcs .r14 rfl).trans ((reg_all hm1 kp (q := .r14) (by simp)).trans hX.r14),
    (hcs .r15 rfl).trans ((reg_of hm1 r15).trans ((eval_ptr rfl 592).trans (sp_r m 576).symm)),
    (hcs .rbx rfl).trans ((reg_of hm1 bx).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm)),
    (hcs .r12 rfl).trans ((reg_all hm1 kp (q := .r12) (by simp)).trans hX.r12),
    (hcs .r13 rfl).trans ((reg_all hm1 kp (q := .r13) (by simp)).trans hX.r13),
    (hcs .rbp rfl).trans ((reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp)⟩

end

end X86.Pilot.NewCall0XSteps7
