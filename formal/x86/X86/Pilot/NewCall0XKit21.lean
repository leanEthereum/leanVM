module

public import X86.Pilot.NewCall0XKit20
public import X86.Pilot.NewCall0XKit9
public import X86.Pilot.PushSiteKit
public import X86.Pilot.GrowOne
public import X86.Code.F.Grow_one_24935e26

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's index loop, its vectors' growth

`vst st st1`: a walk's end with its start's registers (RSP the frame's), for a callee's lemma that takes `XB` before
the call (`xb_vst`). `vat_kb`: a vector `VAt` through kept header and block bytes. `gr_call`: from a walk's call of
`grow_one` (the walk writing the return address) on the full vector at frame `ov`, the other at `ow`: back at the
return with `XB`, the callee-saved registers, the vector's elements in a larger block, the other vector kept, their
blocks apart, the frame outside the vector's capacity and pointer kept.
-/

namespace X86.Pilot.NewCall0XKit21

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.STHPush X86.Pilot.GrowKit
  X86.Pilot.PushSiteKit

@[expose] public section

/-- A walk's end `st1` with the registers of its start `st`. -/
def vst (st st1 : MachineState) : MachineState := ⟨{ st1.data with regs := st.data.regs }, st1.pc⟩

/-- The elements at `p'` in `d'` are those at `p` in `d` when the bytes are. -/
theorem elV_moved {d d' : DataMem} {p p' : BitVec 64} {n : Nat}
    (h : ∀ j < 16 * n, d'.get? (p' + BitVec.ofNat 64 j) = d.get? (p + BitVec.ofNat 64 j)) :
    elV d' p' n = elV d p n := by
  unfold elV
  refine List.map_congr_left fun t ht => ?_
  have ht' := List.mem_range.mp ht
  unfold word128
  have hA : word d' (p' + BitVec.ofNat 64 (16 * t)) = word d (p + BitVec.ofNat 64 (16 * t)) :=
    word_shift fun j hj => by
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h _ (by omega)
  have hB : word d' (p' + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 8) =
      word d (p + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 8) :=
    word_shift fun j hj => by
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h _ (by omega)
  rw [hA, hB]

theorem vsep_symm {d : DataMem} {a b : BitVec 64} (h : VSep d a b) : VSep d b a := fun hb ha => (h ha hb).symm

theorem ncap_le {c : Nat} (h : c < 4) : ncap 16 c ≤ 8 := by
  unfold ncap GrowAmortized.minNZ
  simp only [show (16 = 1) = False from by decide, show (16 < 1025) = True from by decide, ↓reduceIte]
  omega

variable [AllocModel] {d0 : DataMem}

/-- **A vector `VAt`** through kept header bytes and kept block bytes and registry entry. -/
theorem vat_kb {d d' : DataMem} {e : BitVec 64} {es : List V} (h : VAt d0 d e es) (hw : KB d d' e 24)
    (hb : BK d d' (blkR d e 16)) : VAt d0 d' e es ∧ ptrAt d' e = ptrAt d e ∧ capAt d' e = capAt d e := by
  obtain ⟨hV, hes, hF⟩ := h
  obtain ⟨c, p, l⟩ := hdr_at (x := e) (x' := e) hw (Nat.le_refl _)
  have hc : capAt d' e = capAt d e := by unfold capAt; rw [c]
  refine ⟨⟨vec_keep hV (by decide) hw hb, by rw [vecV_move hV p l hb]; exact hes, fun h0 => ?_⟩, p, hc⟩
  rw [hc] at h0
  rw [hc, p]
  have fb := hF h0
  have hb' := hb (by rw [blk_of h0]; exact Nat.mul_ne_zero h0 (by decide))
  rw [blk_of h0] at hb'
  exact ⟨fb.pos, fb.nw, fun j hj => by rw [hb'.1 j hj]; exact fb.map j hj, fb.rg, fb.fresh,
    by rw [hb'.2]; exact fb.lv⟩

variable [XHostV] {m : MachineData} {i : Nat}

omit [XHostV] in
/-- **`XB` at a walk's end with its start's registers**. -/
theorem xb_vst (hpre : Pre m) {st st1 : MachineState} (h : XB m i d0 st) {Y : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st1.data.dmem Y)
    (hY : ∀ q, Y q → InRange (Z m) (stack + KS + 8) q ∨ InRange base size q ∨ d0.get? q = none)
    (hP : ∀ q, Y q → ∀ o ∈ xbO, q.toNat < (R m).toNat + o ∨ (R m).toNat + o + 8 ≤ q.toNat)
    (hk : Kept st.data.dmem st1.data.dmem) (hdf : st1.data.df = st.data.df)
    (hlv : ∀ q, (d0.get? q).isSome → live st1.data.dmem q = live st.data.dmem q) : XB m i d0 (vst st st1) :=
  xb_move (st' := vst st st1) hpre h hf hY hP (h.kp.trans hk) hdf h.rsp hlv

omit [XHostV] in
/-- **A vector at frame `o` kept** through a change of bytes in the stack window or in a range `X` apart from its block,
missing its header, its block's registry entry kept. -/
theorem vat_keepY (hpre : Pre m) {st : MachineState} (hB : XB m i d0 st) {d' : DataMem} {Y : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem d' Y) {o : Nat} {es : List V}
    (hV : VAt d0 st.data.dmem (SP m + BitVec.ofNat 64 o) es)
    (hh : ∀ k < 24, ¬Y (SP m + BitVec.ofNat 64 o + BitVec.ofNat 64 k)) {X : BitVec 64 × Nat} (hXn : NoWrap X.1 X.2)
    (hY : ∀ q, Y q → InRange (Z m) (stack + KS + 8) q ∨ InRange X.1 X.2 q)
    (hX : capAt st.data.dmem (SP m + BitVec.ofNat 64 o) ≠ 0 → X.2 ≠ 0 →
      Apart (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 o)) (capAt st.data.dmem (SP m + BitVec.ofNat 64 o) * 16)
        X.1 X.2)
    (hlv : capAt st.data.dmem (SP m + BitVec.ofNat 64 o) ≠ 0 →
      live d' (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 o)) =
        live st.data.dmem (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 o))) :
    VAt d0 d' (SP m + BitVec.ofNat 64 o) es ∧
      ptrAt d' (SP m + BitVec.ofNat 64 o) = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 o) ∧
      capAt d' (SP m + BitVec.ofNat 64 o) = capAt st.data.dmem (SP m + BitVec.ofNat 64 o) := by
  refine vat_kb hV (fun k hk => hf _ (hh k hk)) fun hne => ?_
  have h0 : capAt st.data.dmem (SP m + BitVec.ofNat 64 o) ≠ 0 := fun h0 =>
    hne (by simp only [blkR, blkAt, h0, ↓reduceIte])
  rw [blk_of h0]
  have fb := hV.2.2 h0
  refine ⟨fun k hk => hf _ fun hy => ?_, hlv h0⟩
  rcases hY _ hy with hq | hq
  · exact not_inRange_of_apart (apart_fresh fb.pos (by omega_only []) fb.nw fb.fresh (z_d0 hpre hB)) fb.nw
      hpre.kNw hk hq
  · have hX0 : X.2 ≠ 0 := fun e => by unfold InRange at hq; omega
    exact not_inRange_of_apart (hX h0 hX0) fb.nw hXn hk hq

/-- **A `grow_one` call** on the full vector at frame `ov` from a walk's leaf, the other vector at `ow`. -/
theorem gr_call {k ret : Nat} {env : Env}
    (hg : Spec (Labels.label X86.Code.F.Grow_one_24935e26.sym) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16))
    (hpre : Pre m) {st st1 : MachineState} (hB : XB m i d0 st) {ov ow : Nat}
    (hov : (ov = 824 ∧ ow = 848) ∨ (ov = 848 ∧ ow = 824)) {es es' : List V}
    (hV : VAt d0 st.data.dmem (SP m + BitVec.ofNat 64 ov) es)
    (hW : VAt d0 st.data.dmem (SP m + BitVec.ofNat 64 ow) es')
    (hS : VSep st.data.dmem (SP m + BitVec.ofNat 64 ov) (SP m + BitVec.ofNat 64 ow))
    (hfull : lenAt st.data.dmem (SP m + BitVec.ofNat 64 ov) = capAt st.data.dmem (SP m + BitVec.ofNat 64 ov))
    (hc4 : capAt st.data.dmem (SP m + BitVec.ofNat 64 ov) < 4)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))], (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) (hrdi : reg st1.data .rdi = SP m + BitVec.ofNat 64 ov)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Grow_one_24935e26.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → XB m i d0 st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      VAt d0 st2.data.dmem (SP m + BitVec.ofNat 64 ov) es →
      capAt st2.data.dmem (SP m + BitVec.ofNat 64 ov) = ncap 16 (capAt st.data.dmem (SP m + BitVec.ofNat 64 ov)) →
      VAt d0 st2.data.dmem (SP m + BitVec.ofNat 64 ow) es' →
      capAt st2.data.dmem (SP m + BitVec.ofNat 64 ow) = capAt st.data.dmem (SP m + BitVec.ofNat 64 ow) →
      VSep st2.data.dmem (SP m + BitVec.ofNat 64 ov) (SP m + BitVec.ofNat 64 ow) →
      (∀ o, 16 ≤ o → o < 3392 → (o < 16 + ov ∨ 32 + ov ≤ o) →
        st2.data.dmem.get? (R m + BitVec.ofNat 64 o) = st.data.dmem.get? (R m + BitVec.ofNat 64 o)) →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have ho1 : 824 ≤ ov ∧ ov ≤ 848 := by omega
  have ho2 : 824 ≤ ow ∧ ow ≤ 848 := by omega
  have hvN' : (SP m + BitVec.ofNat 64 ov).toNat = (R m).toNat + (16 + ov) := by
    rw [sp_r]; exact r_off hpre (by omega)
  have hwN' : (SP m + BitVec.ofNat 64 ow).toNat = (R m).toNat + (16 + ow) := by
    rw [sp_r]; exact r_off hpre (by omega)
  have kG := hpre.kG
  unfold Apart at kG
  have hbnw := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbnw
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans hk01
  have hlv1 : live st1.data.dmem = live st.data.dmem := live_walk hpre hf1 (by decide)
  have hfr0 : ∀ q, (R m).toNat ≤ q.toNat → q.toNat < (R m).toNat + 3392 → (d0.get? q).isSome :=
    fun q h1 h2 => STKAt.mapped_in (z_d0 hpre hB) (r_in_Z hpre h1 h2)
  have hY0 : ∀ q, (∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))],
      (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2) → (d0.get? q).isSome :=
    fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      exact hfr0 q (by omega_only [h1]) (by omega_only [h2])
  have hlvq : ∀ q, d0.get? q = none → live st1.data.dmem q = live st.data.dmem q := fun q _ => by rw [hlv1]
  have hmiss : ∀ {o : Nat}, 16 + o + 24 ≤ 3392 → 16 ≤ o → ∀ k < 24,
      ¬(∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))],
      (R m).toNat + p.2.1 ≤ (SP m + BitVec.ofNat 64 o + BitVec.ofNat 64 k).toNat ∧
        (SP m + BitVec.ofNat 64 o + BitVec.ofNat 64 k).toNat < (R m).toNat + p.2.2) := fun {o} h1 h2 k hk => by
    rintro ⟨p, hp, h3, h4⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    dsimp only at h3 h4
    rw [sp_add, r_off hpre (by omega)] at h3 h4
    omega
  obtain ⟨V1, hp1, hc1⟩ := NewCall0XKit6.vat_move hV hf1 (hmiss (by omega) (by omega)) hY0 hlvq
  obtain ⟨W1, hpw1, hcw1⟩ := NewCall0XKit6.vat_move hW hf1 (hmiss (by omega) (by omega)) hY0 hlvq
  have hl1 : lenAt st1.data.dmem (SP m + BitVec.ofNat 64 ov) = lenAt st.data.dmem (SP m + BitVec.ofNat 64 ov) :=
    (hdr_at (n := 24) (x := SP m + BitVec.ofNat 64 ov) (x' := SP m + BitVec.ofNat 64 ov)
      (fun k hk => hf1 _ (hmiss (by omega) (by omega) k hk)) (Nat.le_refl _)).2.2
  generalize hv : SP m + BitVec.ofNat 64 ov = v at *
  generalize hw : SP m + BitVec.ofNat 64 ow = w at *
  have hfull1 : lenAt st1.data.dmem v = capAt st1.data.dmem v := by rw [hl1, hc1, hfull]
  -- grow_one's window, below the return address.
  have hW1 : (GrowOne.W st1.data).toNat = (R m).toNat + 8 - (stack + 216) := by
    unfold GrowOne.W
    rw [hsp1, toNat_below (by rw [hR8]; omega_only [g0, g3, hK]), hR8]
  have hWd0 := part_ok (z_d0 hpre hB) hpre.kNw (Kept.refl _) (b := GrowOne.W st1.data) (n := stack + 224)
    (by omega_only [hW1, g0, g2, g3, hK]) (by omega_only [hW1, g0, g2, g3, hK])
  have hwN : NoWrap (GrowOne.W st1.data) (stack + 224) := hWd0.2
  have hvM := part_ok hpre.kMap hpre.kNw hkm1 (b := v) (n := 24) (by rw [hvN']; omega_only [g0, g2, g3, hK])
    (by rw [hvN']; omega_only [g0, g2, g3, hK, ho1])
  have hvG : Apart v 24 base size := by unfold Apart; rw [hvN']; omega_only [kG, g0, g2, g3, hK, ho1]
  have hvW : Apart v 24 (GrowOne.W st1.data) (stack + 224) := by
    unfold Apart; rw [hvN', hW1]; omega_only [g0, g3, hK]
  have hfit : ncap 16 (capAt st1.data.dmem v) * 16 ≤ 2 ^ 63 - 8 := by
    have := ncap_le (c := capAt st1.data.dmem v) (by rw [hc1]; exact hc4)
    omega
  have hpre1 : GrowOne.PreNN 8 16 st1.data :=
    growPre hrdi V1.1 hfit (by rw [hsp1, hR8]; omega_only [g0, g3, hK]) (by rw [hsp1, hR8]; omega_only [g5])
      (hWd0.1.of_kept hk01) hwN (by unfold Apart; rw [hW1]; omega_only [kG, g0, g2, g3, hK]) hvM.1 hvM.2 hvG hvW
      (fun h0 => NewCall0XKit6.vat_fresh V1 hWd0.1 (by omega_only []) h0) (hdf1.trans (hB.cf.df.trans hpre.df))
  refine call_leaf hpc hg hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hV2, hcap2, hlen2, -, hM, hF, hSv⟩ := growPost (w := 2) hrdi V1.1 hfull1 hfit (by decide) rfl (by decide)
    hvM.1 hvM.2 hvG hvW hwN hQ
  have in_self : ∀ {a : BitVec 64} {n : Nat}, 0 < n → InRange a n a := fun h => by
    unfold InRange; rw [BitVec.sub_self]; exact h
  have hold : ∀ q, InRange (ptrAt st1.data.dmem v) (blkAt st1.data.dmem v 16) q → d0.get? q = none := fun q hq => by
    unfold blkAt at hq
    split at hq
    · exact absurd hq PushLoopKit.not_in0
    · next h0 => exact fresh_at (V1.2.2 h0).fresh hq
  have hnpos : 0 < ncap 16 (capAt st1.data.dmem v) * 16 := Nat.mul_pos (by unfold ncap; omega_only []) (by decide)
  have hnew : ∀ q, InRange (ptrAt st2.data.dmem v) (ncap 16 (capAt st1.data.dmem v) * 16) q → d0.get? q = none :=
      fun q hq => by
    obtain ⟨j, hj, rfl⟩ := of_inRange hq
    by_cases hin :
        InRange (ptrAt st1.data.dmem v) (blkAt st1.data.dmem v 16) (ptrAt st2.data.dmem v + BitVec.ofNat 64 j)
    · exact hold _ hin
    · exact STPush.none_of_kept hk01 (hM.2.2.2.2.2.2.1 j hj hin)
  have hnfresh : ∀ j < ncap 16 (capAt st1.data.dmem v) * 16,
      d0.get? (ptrAt st2.data.dmem v + BitVec.ofNat 64 j) = none := fun j hj => hnew _ (inRange_add hM.2.1 hj)
  have hd0none : ∀ q, (d0.get? q).isSome → d0.get? q = none → False := fun q h1 h2 => by
    rw [h2] at h1; exact absurd h1 (by decide)
  have hvNW : NoWrap v 16 := hvM.2.mono (by decide)
  have hWNW : NoWrap (GrowOne.W st1.data) (stack + 216) := hwN.mono (by omega)
  have hB2 : XB m i d0 st2 := by
    refine xb_move hpre hB (hf1.trans hF) (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_) (hSv.2.2.trans hdf1)
      (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl) (fun q hq => ?_)
    · rcases hq with ⟨p, hp, h1, h2⟩ | hq | hq | hq | hq | hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        dsimp only at h1 h2
        exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2]))
      · rw [inRange_iff hvNW, hvN'] at hq
        exact .inl (r_in_Z hpre (by omega_only [hq]) (by omega_only [hq, ho1]))
      · exact .inr (.inr (hold q hq))
      · exact .inr (.inr (hnew q hq))
      · exact .inr (.inl hq)
      · rw [inRange_iff hWNW, hW1] at hq
        exact .inl (by rw [inRange_iff g4]; omega_only [hq, g0, g2, g3, hK])
    · intro o' ho'
      have h832 : (o' = 832 ∨ 1072 ≤ o') ∧ o' + 8 ≤ 3392 := by
        simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
      rcases hq with ⟨p, hp, h1, h2⟩ | hq | hq | hq | hq | hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        dsimp only at h1 h2
        exact .inl (by omega_only [h2, h832])
      · rw [inRange_iff hvNW, hvN'] at hq
        omega_only [hq, h832, ho1]
      · unfold blkAt at hq
        split at hq
        · exact absurd hq PushLoopKit.not_in0
        · next h0 =>
          have fb := V1.2.2 h0
          exact fresh_xbO hpre hB fb.pos fb.nw fb.fresh hq o' ho'
      · exact fresh_xbO hpre hB hnpos hM.2.1 hnfresh hq o' ho'
      · rw [inRange_iff hbnw] at hq
        omega_only [hq, kG, g0, g2, g3, hK, h832]
      · rw [inRange_iff hWNW, hW1] at hq
        exact .inl (by omega_only [hq, h832, g0, g3, hK])
    · exact hSv.2.1 q (fun hin => hd0none q hq (hold q hin)) (hk01 q hq)
    · rw [hM.2.2.2.2.2.2.2.2.2.2 q (fun hn0 heq => ?_) (fun heq => ?_), hlv1]
      · exact hd0none q hq (hold q (by rw [heq]; exact in_self (Nat.pos_of_ne_zero hn0)))
      · exact hd0none q hq (hnew q (by rw [heq]; exact in_self hnpos))
  have hes2 : vecV st2.data.dmem v = es := by
    refine Eq.trans ?_ V1.2.1
    unfold vecV
    rw [hlen2]
    refine elV_moved fun j hj => hM.2.2.2.2.2.1 j ?_
    rw [PushLoopKit.blkAt_eq]
    rw [hfull1] at hj
    have : capAt st1.data.dmem v + 1 ≤ ncap 16 (capAt st1.data.dmem v) := by unfold ncap; omega_only []
    refine Nat.lt_min.mpr ⟨by omega, ?_⟩
    have := Nat.mul_le_mul_right 16 this
    omega
  have hV2' : VAt d0 st2.data.dmem v es := ⟨hV2, hes2, fun _ => by
    rw [hcap2]
    exact ⟨hnpos, hM.2.1, hM.2.2.1, hM.2.2.2.1, hnfresh, hM.2.2.2.2.2.2.2.2.1⟩⟩
  -- The other vector: its header in the frame, its block apart from the vector's old and new ones.
  have hS1 : VSep st1.data.dmem v w := by
    intro h1 h2
    rw [hc1] at h1; rw [hcw1] at h2
    rw [hp1, hc1, hpw1, hcw1]
    exact hS h1 h2
  have hfrq : ∀ {o : Nat}, o < 3392 → (R m + BitVec.ofNat 64 o).toNat = (R m).toNat + o := fun h => r_off hpre h
  have hKB : KB st1.data.dmem st2.data.dmem w 24 := fun k hk => by
    have e1 : (w + BitVec.ofNat 64 k).toNat = (R m).toNat + (16 + ow + k) := by
      rw [← hw, sp_add, hfrq (by omega)]
    have hs := hfr0 (w + BitVec.ofNat 64 k) (by omega_only [e1]) (by omega_only [e1, ho2, hk])
    refine hF _ fun hq => ?_
    rcases hq with hq | hq | hq | hq | hq
    · rw [inRange_iff hvNW, hvN', e1] at hq
      omega_only [hq, hov, hk]
    · exact hd0none _ hs (hold _ hq)
    · exact hd0none _ hs (hnew _ hq)
    · rw [inRange_iff hbnw, e1] at hq
      omega_only [hq, kG, g0, g2, g3, hK, ho2, hk]
    · rw [inRange_iff hWNW, hW1, e1] at hq
      omega_only [hq, g0, g3, hK]
  have hBK : BK st1.data.dmem st2.data.dmem (blkR st1.data.dmem w 16) := fun hne => by
    have h0 : capAt st1.data.dmem w ≠ 0 := fun h0 => hne (by simp only [blkR, blkAt, h0, ↓reduceIte])
    rw [blk_of h0]
    have fb := W1.2.2 h0
    have hout : ∀ k < capAt st1.data.dmem w * 16,
        ¬InRange (ptrAt st1.data.dmem v) (blkAt st1.data.dmem v 16) (ptrAt st1.data.dmem w + BitVec.ofNat 64 k) :=
        fun k hk hin => by
      unfold blkAt at hin
      split at hin
      · exact PushLoopKit.not_in0 hin
      · next hv0 =>
        exact not_inRange_of_apart (hS1 hv0 h0).symm fb.nw (V1.2.2 hv0).nw hk hin
    refine ⟨fun k hk => hF _ fun hq => ?_, ?_⟩
    · rcases hq with hq | hq | hq | hq | hq
      · rw [inRange_iff hvNW, hvN'] at hq
        exact hd0none _ (hfr0 _ (by omega_only [hq]) (by omega_only [hq, ho1])) (fb.fresh k hk)
      · exact hout k hk hq
      · exact hM.not_new (fb.map k hk) (hout k hk) hq
      · exact not_inRange_of_apart fb.rg fb.nw base_nw hk hq
      · exact not_inRange_of_apart (apart_fresh fb.pos (by omega_only []) fb.nw fb.fresh hWd0.1) fb.nw hwN hk
          (inRange_le hq (by omega))
    · rw [hM.2.2.2.2.2.2.2.2.2.2 _ (fun hn0 heq => ?_) (fun heq => ?_)]
      · dsimp only at heq
        have := hout 0 fb.pos
        rw [BitVec.add_zero, heq] at this
        exact this (in_self (Nat.pos_of_ne_zero hn0))
      · dsimp only at heq
        have := hM.not_new (fb.map 0 fb.pos) (hout 0 fb.pos)
        rw [BitVec.add_zero, heq] at this
        exact this (in_self hnpos)
  obtain ⟨W2, hpw2, hcw2⟩ := vat_kb W1 hKB hBK
  have hS2 : VSep st2.data.dmem v w := fun hv0 hw0 => by
    rw [hcap2]
    rw [hcw2] at hw0 ⊢
    rw [hpw2]
    have fb := W1.2.2 hw0
    refine apart_of_out hM.2.1 hnpos fb.pos fun k hk hin => ?_
    refine hM.not_new (fb.map k hk) (fun hin' => ?_) hin
    unfold blkAt at hin'
    split at hin'
    · exact PushLoopKit.not_in0 hin'
    · next hv1 => exact not_inRange_of_apart (hS1 hv1 hw0).symm fb.nw (V1.2.2 hv1).nw hk hin'
  refine cont st2 hpc2 hB2 hSv.1 hV2' (by rw [hcap2, hc1]) W2 (hcw2.trans hcw1) hS2 fun o h16 h3 hh => ?_
  have e1 := hfrq h3
  have hs := hfr0 (R m + BitVec.ofNat 64 o) (by omega_only [e1]) (by omega_only [e1, h3])
  refine (hF _ fun hq => ?_).trans (hf1 _ fun ⟨p, hp, h1, h2⟩ => ?_)
  · rcases hq with hq | hq | hq | hq | hq
    · rw [inRange_iff hvNW, hvN', e1] at hq
      omega_only [hq, hh]
    · exact hd0none _ hs (hold _ hq)
    · exact hd0none _ hs (hnew _ hq)
    · rw [inRange_iff hbnw, e1] at hq
      omega_only [hq, kG, g0, g2, g3, hK, h3]
    · rw [inRange_iff hWNW, hW1, e1] at hq
      omega_only [hq, h16, g0, g3, hK]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    dsimp only at h1 h2
    omega_only [h2, e1, h16]

end

end X86.Pilot.NewCall0XKit21
