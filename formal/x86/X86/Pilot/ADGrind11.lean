module

public import X86.Pilot.ADGrind10
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s grind: the nonce pushed, the challenges' vector, the low weights (`step230`)
-/

namespace X86.Pilot.ADGrind

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.SampleVecModel
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

theorem r0_1024 (hpre : Pre K Kc m) : R0 m + BitVec.ofNat 64 1024 = rspOf m + 16#64 := by
  obtain ⟨-, -, h3, -, -, -, hr, -⟩ := geo hpre
  have := w_le hpre
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), hr]
  omega

/-- `sums`' length, as at the entry. -/
theorem sums_len (hpre : Pre K Kc m) {d : DataMem} (h : SumsAt m d) :
    word d (sv m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (1024 * nc m) := by
  have hvn := hpre.sNw
  unfold NoWrap at hvn
  rw [word_congr fun i hi => h _ (.inl (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega))]
  apply BitVec.eq_of_toNat_eq
  rw [← hpre.s1024, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (word m.dmem (sv m + BitVec.ofNat 64 16)).isLt).symm

/-- The bytes `from_elem` may write (at frame offset 104, the registry, its stack, bytes not data memory) as
numbers. -/
theorem fe_fr (hpre : Pre K Kc m) {d : MachineData} (hsp : rspOf d = R0 m) {q : BitVec 64}
    (h : InRange (fa m 104) 24 q ∨ InRange base size q ∨ InRange (FromElemF128.W d) (stack + 296) q ∨
      d.dmem.get? q = none) :
    ((R0 m).toNat + 112 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 136) ∨ InRange base size q ∨
      ((W K m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat) ∨ d.dmem.get? q = none := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  obtain ⟨f0, -, -⟩ := fa_win hpre (o := 104) (n := 24) (by decide)
  have hW : (FromElemF128.W d).toNat = (R0 m).toNat - (stack + 296) := by
    unfold FromElemF128.W; rw [hsp, toNat_below (by omega_only [hr0, h1, h2])]
  rcases h with h | h | h | h
  · rw [inRange_iff (by omega_only [f0, hr0, h3, h1, h2]), f0] at h
    exact .inl ⟨by omega_only [h], by omega_only [h]⟩
  · exact .inr (.inl h)
  · rw [inRange_iff (by omega_only [hW, hr0, h1, h2, h3]), hW] at h
    exact .inr (.inr (.inl ⟨by omega_only [h, hw, hw4, hr0, h1, h2], by omega_only [h, hr0, h1, h2]⟩))
  · exact .inr (.inr (.inr h))

/-- **After `from_elem`**: the point `A245` from the walk's facts and `from_elem`'s contract. -/
theorem fe_after (hpre : Pre K Kc m) {k n : Nat} {st st1 st2 : MachineState} (hA : A230 k K m n st)
    {P : BitVec 64} (hP : ptrAt st.data.dmem (fa m 232) = P) (hPm : Mapped st.data.dmem P 64)
    (hPn : P.toNat + 64 ≤ 2 ^ 64) (hPb : Apart P 64 base size)
    (hPr0 : P.toNat + 64 ≤ (W K m).toNat ∨ (R0 m).toNat + 1032 ≤ P.toNat)
    {X : BitVec 64 → Prop} (hf1 : SameOutside st.data.dmem st1.data.dmem X)
    (hX : ∀ q, X q → ((R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8) ∨
      ((R0 m).toNat + 64 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 88) ∨
      ((R0 m).toNat + 256 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 264) ∨ (P.toNat ≤ q.toNat ∧ q.toNat < P.toNat + 16))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q) (hsp1 : rspOf st1.data = R0 m)
    (hdi1 : reg st1.data .rdi = fa m 104) (hsi1 : reg st1.data .rsi = BitVec.ofNat 64 (1024 * nc m))
    (h13 : st1.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx) (h14 : st1.data.regs.get64 .r14 = fa m 232)
    (hn0 : word st1.data.dmem P = BitVec.ofNat 64 n) (hn8 : word st1.data.dmem (P + BitVec.ofNat 64 8) = 0)
    (hl248 : word st1.data.dmem (fa m 248) = 1) (h72 : word st1.data.dmem (fa m 72) = 0)
    (h240 : word st1.data.dmem (fa m 240) = P) (hH1 : Heap K m st1.data.dmem [sv m, fa m 232, fa m 56] [])
    (hpc2 : st2.pc = Host.addrOf (k + 245)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hq : FeLv st1.data st2.data) : A245 k K m n st2 := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  obtain ⟨⟨hlen2, hncap, hcapOk, hown, hz, -, hf2, hsv2⟩, hlv2⟩ := hq
  have hO : FromElemF128.outOf st1.data = fa m 104 := hdi1
  have hnc := hpre.c2
  have hnp := hpre.n32
  have hN : FromElemF128.nOf st1.data = 1024 * nc m := by
    unfold FromElemF128.nOf; rw [hsi1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_only [hnc, hnp])
  have hcapE : FromElemF128.capO st1.data st2.data = capAt st2.data.dmem (fa m 104) := by
    unfold FromElemF128.capO ExtKit.capW; rw [hO]; rfl
  have hptrE : FromElemF128.ptrO st1.data st2.data = ptrAt st2.data.dmem (fa m 104) := by
    unfold FromElemF128.ptrO ExtKit.ptrW; rw [hO]; rfl
  rw [hO] at hlen2 hf2
  rw [hN, hcapE] at hncap
  rw [hcapE] at hcapOk
  rw [hcapE, hptrE] at hown
  rw [hN, hptrE] at hz hlv2
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1, ← r0_8]
  have hko1 : KeptOut m.dmem st1.data.dmem (InRange (sBlk m).1 (sBlk m).2) := hA.bd.ko.trans hk1
  have hwin1 := (win_map hpre hA.bd.ko).of_kept hk1
  -- What `from_elem` misses.
  have hnY : ∀ q, (st1.data.dmem.get? q).isSome → ¬InRange base size q →
      ¬((R0 m).toNat + 112 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 136) →
      ¬((W K m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat) →
      ¬(InRange (fa m 104) 24 q ∨ InRange base size q ∨ InRange (FromElemF128.W st1.data) (stack + 296) q ∨
        st1.data.dmem.get? q = none) := fun q a b c e h => by
    rcases fe_fr hpre hsp1 h with h | h | h | h
    · exact c h
    · exact b h
    · exact e h
    · rw [h] at a; exact absurd a (by decide)
  have hwY : ∀ q, (R0 m).toNat ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 →
      ¬((R0 m).toNat + 112 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 136) →
      ¬(InRange (fa m 104) 24 q ∨ InRange base size q ∨ InRange (FromElemF128.W st1.data) (stack + 296) q ∨
        st1.data.dmem.get? q = none) := fun q a b c => by
    obtain ⟨nb, hm1⟩ := win_ok hpre hko1 (q := q) (by omega_only [a, hw4]) b
    exact hnY q hm1 nb c (by omega_only [a])
  have hPm1 := hPm.of_kept hk1
  have hPY : ∀ i < 64, ¬(InRange (fa m 104) 24 (P + BitVec.ofNat 64 i) ∨
      InRange base size (P + BitVec.ofNat 64 i) ∨
      InRange (FromElemF128.W st1.data) (stack + 296) (P + BitVec.ofNat 64 i) ∨
      st1.data.dmem.get? (P + BitVec.ofNat 64 i) = none) := fun i hi => by
    have e : (P + BitVec.ofNat 64 i).toNat = P.toNat + i := toNat_add_ofNat _ _ (by omega_only [hPn, hi])
    refine hnY _ (hPm1 i hi) (fun hb => ?_) (by rw [e]; omega_only [hPr0, hi, hr0, hw4])
      (by rw [e]; omega_only [hPr0, hi])
    have bn := AllocModel.base_nw
    unfold NoWrap at bn
    unfold Apart at hPb
    rw [inRange_iff bn, e] at hb
    omega_only [hb, hPb, hi]
  -- `P`'s block is new since the entry.
  have hsb : blkR st.data.dmem (sv m) 16 = sBlk m := by
    have hvn := hpre.sNw
    unfold NoWrap at hvn
    have hw' : ∀ o, o ≤ 16 → word st.data.dmem (sv m + BitVec.ofNat 64 o) = word m.dmem (sv m + BitVec.ofNat 64 o) :=
      fun o ho => word_congr fun i hi => hA.sm _ (.inl (by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold InRange
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega_only [ho, hi, hvn]))
    have e0 := hw' 0 (by decide)
    rw [BitVec.add_zero] at e0
    unfold sBlk blkR blkAt capAt ptrAt
    rw [e0, hw' 8 (by decide)]
  have hblk : blkR st.data.dmem (fa m 232) 16 = (P, 64) := by unfold blkR blkAt; rw [hA.cap, hP]; rfl
  have hsep0 := (List.pairwise_cons.mp hA.hp.sep).1 (blkR st.data.dmem (fa m 232) 16) (by simp)
  dsimp only at hsep0
  rw [hsb, hblk] at hsep0
  have hNB := hA.hp.new (blkR st.data.dmem (fa m 232) 16) (by simp)
  rw [hblk] at hNB
  have hnew : ∀ q, P.toNat ≤ q.toNat → q.toNat < P.toNat + 16 → m.dmem.get? q = none := fun q a b => by
    have e : q = P + BitVec.ofNat 64 (q.toNat - P.toNat) :=
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega_only [a, b, hPn])]; omega_only [a])
    rw [e]
    refine hNB _ (by omega_only [b, a]) fun hin => ?_
    have hsn := wr_nw hpre (sBlk m) (by simp [wrL])
    unfold NoWrap at hsn
    have h0 : (sBlk m).2 ≠ 0 := fun e' => by unfold InRange at hin; rw [e'] at hin; omega
    have ha := hsep0 h0 (by simp)
    unfold Apart at ha
    rw [inRange_iff hsn, toNat_add_ofNat _ _ (by omega_only [a, b, hPn])] at hin
    omega_only [ha, hin, a, b]
  have hYb : ∀ q, (X q ∨ (InRange (fa m 104) 24 q ∨ InRange base size q ∨
      InRange (FromElemF128.W st1.data) (stack + 296) q ∨ st1.data.dmem.get? q = none)) →
      Lo K m q ∨ InRange base size q ∨ st.data.dmem.get? q = none ∨ m.dmem.get? q = none := fun q h => by
    rcases h with h | h
    · rcases hX q h with h | h | h | h
      · exact .inl (lo_nat hpre (by omega_only [h]) (by omega_only [h]))
      · exact .inl (lo_nat hpre (by omega_only [h]) (by omega_only [h]))
      · exact .inl (lo_nat hpre (by omega_only [h]) (by omega_only [h]))
      · exact .inr (.inr (.inr (hnew q h.1 h.2)))
    · rcases fe_fr hpre hsp1 h with h | h | h | h
      · exact .inl (lo_nat hpre (by omega_only [h]) (by omega_only [h]))
      · exact .inr (.inl h)
      · exact .inl ⟨h.1, by omega_only [h, hs, hr0]⟩
      · refine .inr (.inr (.inl ?_))
        cases hq : st.data.dmem.get? q with
        | none => rfl
        | some b => have := hk1 q (by rw [hq]; rfl); rw [h] at this; exact absurd this (by decide)
  have hlvB : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hq => by
    have hq1 := hk1 q hq
    rw [hlv2 q (fun hn0 he => ?_) hq1, hlv1 q]
    have hc0 : capAt st2.data.dmem (fa m 104) ≠ 0 := by omega_only [hncap, hn0]
    have := (hown hc0).2.1.2.1 0 (by omega_only [hc0])
    rw [BitVec.add_zero, ← he] at this
    rw [this] at hq1
    exact absurd hq1 (by decide)
  have hf12 := hf1.trans hf2
  have hB2 : Body K m st2 :=
    body_alloc (pc := st2.pc) hpre hA.bd hf12 hYb (hk1.trans hsv2.2.1) (hsv2.2.2.trans hdf1) hsp2' hlvB
  -- The vectors.
  obtain ⟨f0', f1', f2'⟩ := fa_win hpre (o := 104) (n := 24) (by decide)
  have hM104 := (win_part hpre hwin1 f1' f2').1
  have hlenA : lenAt st2.data.dmem (fa m 104) = 1024 * nc m := by
    unfold lenAt; rw [hlen2, hsi1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_only [hnc, hnp])
  have hv104 : VecAt st2.data.dmem (fa m 104) 16 := by
    refine ⟨by rw [hlenA]; exact hncap, hcapOk, fun hc0 => ?_⟩
    obtain ⟨hp0, hF, hl⟩ := hown hc0
    exact ⟨hp0, hl, hF.2.2.1, hF.1, hF.2.2.2, apart_fresh hF.2.1 hF.1 hM104 (by omega_only [hc0]) (by decide)⟩
  have hfr104 : ∀ i < blkAt st2.data.dmem (fa m 104) 16,
      st1.data.dmem.get? (ptrAt st2.data.dmem (fa m 104) + BitVec.ofNat 64 i) = none := fun i hi => by
    have hc0 : capAt st2.data.dmem (fa m 104) ≠ 0 := fun e => by unfold blkAt at hi; rw [ite_eq_left e] at hi; omega
    unfold blkAt at hi; rw [ite_eq_right hc0] at hi
    exact (hown hc0).2.1.2.1 i hi
  have hw : ∀ u ∈ [sv m, fa m 232, fa m 56], ∀ o, o ≤ 16 →
      word st2.data.dmem (u + BitVec.ofNat 64 o) = word st1.data.dmem (u + BitVec.ofNat 64 o) := by
    intro u hu o ho
    refine hf2.word fun i hi hx => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · have hvn := hpre.sNw
      unfold NoWrap at hvn
      have e : (sv m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (sv m).toNat + o + i := by
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      have hin : InRange (sv m) 24 (sv m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
        rw [inRange_iff hvn, e]; omega
      obtain ⟨hm0, hnl, hnb⟩ := sums_byte hpre (.inl hin)
      have hs1 : (st1.data.dmem.get? (sv m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome := by
        have := hk1 _ (by rw [hA.sm _ (.inl hin)]; exact hm0); exact this
      have aSW : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
        (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
      unfold Apart at aSW
      exact hnY _ hs1 hnb (by rw [e]; omega) (by rw [e]; omega) hx
    · rw [fa_off] at hx
      have e := faI_nat hpre (o := 232 + o) (i := i) (by omega)
      exact hwY _ (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega) hx
    · rw [fa_off] at hx
      have e := faI_nat hpre (o := 56 + o) (i := i) (by omega)
      exact hwY _ (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega) hx
  have hH2 := heap_fe hpre hH1 hko1 hsv2.2.1 hw (p := ptrAt st2.data.dmem (fa m 104))
    (fun q hq hb => hlv2 q (fun hn0 => hb (by
      have hc0 : capAt st2.data.dmem (fa m 104) ≠ 0 := by omega_only [hncap, hn0]
      unfold blkAt; rw [ite_eq_right hc0]; omega_only [hc0])) hq) hv104 rfl hfr104
  -- The frame words, the transcript.
  have hws : WordsAt st2.data.dmem (G m) ((160, BitVec.ofNat 64 (vars m)) :: wsT m) := by
    refine hA.ws.keep hf12 fun p hp i hi hx => ?_
    have hp1 : 32 ≤ p.1 ∧ p.1 ≤ 168 ∧ (p.1 ≤ 40 ∨ 152 ≤ p.1) := by
      simp only [wsT, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    have e : (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (R0 m).toNat + 8 + p.1 + i := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      omega
    rcases hx with hx | hx
    · have := hX _ hx; rw [e] at this; omega
    · exact hwY _ (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega) hx
  have hfs2 : FsAt m st2.data.dmem (gl (inOf m) n).1 := by
    refine fsAt_keep hA.fs hf12 fun i hi hx => ?_
    have e := fs_nat hpre hi
    rcases hx with hx | hx
    · have := hX _ hx; rw [e] at this; omega
    · exact hwY _ (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega) hx
  -- The messages' and challenges' vectors.
  have hk2 : ∀ o, (8 ≤ o ∧ o + 8 ≤ 112 ∨ 136 ≤ o ∧ o + 8 ≤ 1016) →
      word st2.data.dmem (R0 m + BitVec.ofNat 64 o) = word st1.data.dmem (R0 m + BitVec.ofNat 64 o) := fun o ho =>
    hf2.word fun i hi hx => by
      have e : (R0 m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (R0 m).toNat + o + i := by
        rw [toNat_add_ofNat _ i (by rw [toNat_add_ofNat (R0 m) o (by omega)]; omega),
          toNat_add_ofNat (R0 m) o (by omega)]
      exact hwY _ (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega) hx
  have hptr2 : ptrAt st2.data.dmem (fa m 232) = P := by
    show word st2.data.dmem (fa m 232 + BitVec.ofNat 64 8) = P
    rw [fa_off, ← r0_add, hk2 _ (by decide), r0_add]; exact h240
  have hl2 : lenAt st2.data.dmem (fa m 232) = 1 := by
    unfold lenAt; rw [fa_off, ← r0_add, hk2 _ (by decide), r0_add, hl248]; rfl
  have hPw : ∀ o, o + 8 ≤ 64 →
      word st2.data.dmem (P + BitVec.ofNat 64 o) = word st1.data.dmem (P + BitVec.ofNat 64 o) :=
    fun o ho => hf2.word fun i hi hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      exact hPY (o + i) (by omega) hx
  refine ⟨hpc2, hB2, hws, hH2, sums_alloc hpre hA.sm hf12 hYb, hfs2, ?_, ?_, ?_, ?_, ?_, hlenA, fun t ht => ?_⟩
  · rw [hsv2.1 .r13 rfl, h13]; exact hA.r13
  · rw [hsv2.1 .rbx rfl, hbx]; exact hA.rbx
  · rw [hsv2.1 .r14 rfl, h14]
  · unfold vecV elV
    rw [hptr2, hl2]
    show [word128 st2.data.dmem (P + BitVec.ofNat 64 (16 * 0))] = _
    rw [Nat.mul_zero]
    unfold word128
    have e0 := hPw 0 (by decide)
    rw [BitVec.add_zero] at e0
    rw [BitVec.add_zero, hPw 8 (by decide), hn8, e0, hn0]
    rfl
  · unfold vecV elV
    have : lenAt st2.data.dmem (fa m 56) = 0 := by
      unfold lenAt; rw [fa_off, ← r0_add, hk2 _ (by decide), r0_add, h72]; rfl
    rw [this]; rfl
  · obtain ⟨z0, z8⟩ := hz t ht
    unfold word128
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, z8, z0]
    decide

/-- **The nonce pushed, the challenges' vector, the low weights** (230 to 245). -/
theorem step230 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n : Nat} {st : MachineState}
    (hA : A230 k K m n st) : Eventually stepX (A245 k K m n) st := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  have hvM := hA.hp.vec (fa m 232) (by simp)
  have hc4 : capAt st.data.dmem (fa m 232) ≠ 0 := by rw [hA.cap]; decide
  obtain ⟨hP0, hPl, hPm, hPn, hPb, hPh⟩ := hvM.own hc4
  rw [hA.cap] at hPl hPm hPn hPb hPh
  have hblk : blkR st.data.dmem (fa m 232) 16 = (ptrAt st.data.dmem (fa m 232), 64) := by
    unfold blkR blkAt; rw [hA.cap]; rfl
  have aPW := heap_fix hA.hp (v := fa m 232) (by simp) (r := (W K m, stack + K + 8)) (by simp [fixL])
  have aPA := heap_fix hA.hp (v := fa m 232) (by simp) (r := (rspOf m + 8#64, 16)) (by simp [fixL])
  have aPS := heap_fix hA.hp (v := fa m 232) (by simp) (r := (sv m, 24)) (by simp [fixL])
  rw [hblk] at aPW aPA aPS
  have aPW' := aPW (by simp) (by show stack + K + 8 ≠ 0; omega)
  have aPA' := aPA (by simp) (by simp)
  have aPS' := aPS (by simp) (by simp)
  have aSW : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
    (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
  have aSA : Apart (rspOf m + 8#64) 16 (sv m) 24 := Sep.ap hpre.wSep (i := 2) (j := 3) (by decide)
    (by simp [wrL]) (by simp [wrL]) (by simp [wrL])
  dsimp only at aPW' aPA' aPS'
  unfold Apart at aPW' aPA' aPS' aSW aSA
  unfold NoWrap at hPn
  have hsvM := kept_map hpre hA.bd.ko hpre.sMap hpre.sNw fun h0 => (wsep hpre h0).2.2.2
  have hsvN := hpre.sNw
  unfold NoWrap at hsvN
  have hP16 := part_ok hPm (by unfold NoWrap; omega) (Kept.refl _) (b := ptrAt st.data.dmem (fa m 232)) (n := 16)
    (Nat.le_refl _) (by omega)
  let E := Env.ofMachine st.data [(R0 m, 1032), (ptrAt st.data.dmem (fa m 232), 16), (sv m, 24)] (fun _ => 0)
    (Host.addrOf (k + 245)).toBitVec
  have hwf : E.WF := by
    env_with [hR, hP16, ⟨hsvM, by unfold NoWrap; omega⟩] [aPW', aPA', aPS', aSW, aSA, hw, h8, hr, h1, h2, h3, hPn,
      hsvN]
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 240 := hA.r14.trans (r0_fa m rfl).symm
  have hpw : word st.data.dmem (fa m 240) = ptrAt st.data.dmem (fa m 232) := by
    rw [show fa m 240 = fa m 232 + BitVec.ofNat 64 8 from (fa_off m 232 8).symm]; rfl
  have hlw : word st.data.dmem (fa m 248) = 0 := by
    have := hA.len
    unfold lenAt at this
    rw [fa_off] at this
    exact BitVec.eq_of_toNat_eq this
  have hal1 : (Sym.bin .add .W64 (.load 0 248 8) (.bin .shl .W64 (.load 0 256 8) (.lit 4))).eval E =
      E.base 1 + BitVec.ofInt 64 0 := by
    refine Eq.trans ?_ (ptr0 (env := E) (r := 1) rfl).symm
    show BinOp.apply .add .W64 (E.load 0 248 8) (BinOp.apply .shl .W64 (E.load 0 256 8) (BitVec.ofNat 64 4)) = _
    rw [load_eq (r := 0) rfl hR.1 (by decide), load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 240) rfl,
      r0_fa m (o := 248) rfl, hpw, hlw]
    simp only [BinOp.apply, low_W64, ext_W64]
    simp
  have hal2 : (Sym.load 0 1024 8).eval E = E.base 2 + BitVec.ofInt 64 0 := by
    refine Eq.trans ?_ (ptr0 (env := E) (r := 2) rfl).symm
    show E.load 0 1024 8 = _
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_1024 hpre]
    exact hA.bd.args.2
  have hm : Match E S230 st.data := by
    match_with using [S230] [hrsp, hr14] []
    all_goals first | exact hal1 | exact hal2
  -- The block's place, as one fact; the apartness facts dropped.
  have hPr0 : (ptrAt st.data.dmem (fa m 232)).toNat + 64 ≤ (W K m).toNat ∨
      (R0 m).toNat + 1032 ≤ (ptrAt st.data.dmem (fa m 232)).toNat := by
    omega_only [aPW', aPA', hw, h8, hr, h1, h2, h3]
  have hPS : (ptrAt st.data.dmem (fa m 232)).toNat + 16 ≤ (sv m).toNat ∨
      (sv m).toNat + 24 ≤ (ptrAt st.data.dmem (fa m 232)).toNat := by omega_only [aPS']
  have hSr0 : (sv m).toNat + 24 ≤ (W K m).toNat ∨ (R0 m).toNat + 1032 ≤ (sv m).toNat := by
    omega_only [aSW, aSA, hw, h8, hr, h1, h2, h3]
  clear aPW aPA aPS aPW' aPA' aPS' aSW aSA hal1 hal2
  ok_split w230_ok with k230 hax hcx hdx hsi hdi hsp h14 r0 w80 w72 w64 w256 e8 e0 hww hrg
  walk_open hp w230 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 := (fr3 hm1 hwf hww).mono (R' := fun q =>
      ((R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8) ∨
      ((R0 m).toNat + 64 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 88) ∨
      ((R0 m).toNat + 256 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 264) ∨
      ((ptrAt st.data.dmem (fa m 232)).toNat ≤ q.toNat ∧ q.toNat < (ptrAt st.data.dmem (fa m 232)).toNat + 16))
    fun q ⟨p, hp, h⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> dsimp only at h <;> omega_only [h]
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 104 := (reg_of hm1 hdi).trans ((eval_ptr rfl 112).trans (r0_fa m rfl))
  have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 (1024 * nc m) := (reg_of hm1 hsi).trans (by
    show E.load 2 16 8 = _
    rw [load_eq (r := 2) rfl hsvM (by decide)]
    exact sums_len hpre hA.sm)
  have hw0 : ∀ o, o + 8 ≤ 1032 →
      word st1.data.dmem (R0 m + BitVec.ofNat 64 o) = (loadSym w230.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz' := 1032) (by rw [hrg]; rfl) rfl ho
  have hw1 : ∀ o, o + 8 ≤ 16 →
      word st1.data.dmem (ptrAt st.data.dmem (fa m 232) + BitVec.ofNat 64 o) = (loadSym w230.S0.mem 1 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 1) (sz' := 16) (by rw [hrg]; rfl) rfl ho
  have hn0 : word st1.data.dmem (ptrAt st.data.dmem (fa m 232)) = BitVec.ofNat 64 n := by
    have := hw1 0 (by decide); rw [BitVec.add_zero] at this; rw [this, e0]; exact hA.rbp
  have hn8 : word st1.data.dmem (ptrAt st.data.dmem (fa m 232) + BitVec.ofNat 64 8) = 0 := by
    rw [hw1 8 (by decide), e8]; exact hA.r15
  have hl248 : word st1.data.dmem (fa m 248) = 1 := by
    rw [← r0_add, hw0 _ (by decide), w256]
    show BinOp.apply .add .W64 (E.load 0 256 8) (BitVec.ofNat 64 1) = _
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 248) rfl, hlw]
    rfl
  have h56 : word st1.data.dmem (fa m 56) = 0 := by rw [← r0_add, hw0 _ (by decide), w64]; exact hA.r15
  have h72 : word st1.data.dmem (fa m 72) = 0 := by rw [← r0_add, hw0 _ (by decide), w80]; exact hA.r15
  have hk0 : ∀ o, (8 ≤ o ∧ o + 8 ≤ 64 ∨ 88 ≤ o ∧ o + 8 ≤ 256 ∨ 264 ≤ o ∧ o + 8 ≤ 1032) →
      word st1.data.dmem (R0 m + BitVec.ofNat 64 o) = word st.data.dmem (R0 m + BitVec.ofNat 64 o) := fun o ho =>
    keepW hf1 (by rw [toNat_add_ofNat _ _ (by omega_only [ho, hr, h3, h1, h2])]; omega_only [ho, hr, h3, h1, h2])
      fun q hq => by
        rw [toNat_add_ofNat _ _ (by omega_only [ho, hr, h3, h1, h2])]; omega_only [hq, ho, hPr0, hw4]
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_eq hf1 fun i hi hx => by
    have bn := AllocModel.base_nw
    unfold NoWrap at bn
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [bn, hi])
    have hwr := fun (a : (R0 m).toNat ≤ (base + BitVec.ofNat 64 i).toNat)
      (b : (base + BitVec.ofNat 64 i).toNat < (R0 m).toNat + 264) =>
      win_reg hpre (q := base + BitVec.ofNat 64 i) (by omega_only [a, hw4]) (by omega_only [b, hr, h1, h2]) i hi rfl
    rcases hx with h | h | h | h
    · exact hwr (by omega_only [h]) (by omega_only [h])
    · exact hwr (by omega_only [h]) (by omega_only [h])
    · exact hwr (by omega_only [h]) (by omega_only [h])
    · unfold Apart at hPb; rw [e] at h; omega_only [h, hPb, hi]
  have hko1 := hA.bd.ko.trans hk1
  have hH1 : Heap K m st1.data.dmem [sv m, fa m 232, fa m 56] [] := by
    refine heap_w230 hpre hA.hp hko1 hk1 hlv1 (fun o ho => hf1.word fun i hi hx => ?_) ?_ ?_ ?_ h56 h72
    · have e : (sv m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (sv m).toNat + o + i := by
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega_only [hsvN, ho])]; omega_only [hsvN, ho, hi]),
          toNat_add_ofNat _ _ (by omega_only [hsvN, ho])]
      rw [e] at hx; omega_only [hx, hSr0, hPS, ho, hi, hw4]
    · rw [← r0_add]; exact hk0 240 (by decide)
    · rw [← r0_add]; exact hk0 248 (by decide)
    · unfold lenAt; rw [fa_off, hl248, hA.cap]; decide
  have h240 : word st1.data.dmem (fa m 240) = ptrAt st.data.dmem (fa m 232) := by
    rw [← r0_add, hk0 248 (by decide), r0_add]; exact hpw
  have hwin1 := (win_map hpre hA.bd.ko).of_kept hk1
  have hdf1 : st1.data.df = false := hm1.df.trans (hA.bd.df.trans hpre.df)
  have hn16 : 16 * (reg st1.data .rsi).toNat ≤ 9223372036854775800 := by
    have hnc := hpre.c2
    have hnp := hpre.n32
    rw [hsi1, BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.mod_le _ _)) (by omega_only [hnc, hnp])
  refine call_leaf hpc1 hc.fe (fe_pre hpre hwin1 hdf1 hsp1 (o := 104) (by decide) hdi1 hn16)
    fun st2 hpc2 hsp2 hq => .done _ ?_
  exact fe_after hpre hA rfl hPm (by omega_only [hPn]) hPb hPr0 hf1 (fun q h => h) hk1 hm1.df hlv1 hsp1 hdi1 hsi1
    (reg_all hm1 k230 (by simp)) (reg_all hm1 k230 (by simp))
    ((reg_of hm1 h14).trans ((eval_ptr rfl 240).trans (r0_fa m rfl))) hn0 hn8 hl248 h72 h240 hH1 hpc2 hsp2 hq

end

end

end X86.Pilot.ADGrind
