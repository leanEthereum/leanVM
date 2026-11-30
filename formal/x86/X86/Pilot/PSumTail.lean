module

public import X86.Pilot.PSumTailKit
public meta import X86.Code.F.Sumcheck_product_sumcheck
public meta import X86.Sym

/-!
# `sumcheck::product_sumcheck`: the round's end (218 to 32, or the return)

`w218`: `b`'s header takes `fold`'s result's; while `width` is below `a`'s new length, the next round's head
(`G_SPILL` reloaded); else the slot gets `a`, `b` and the point, the saves popped, the return. Both leaves write only
`b`'s header and the slot (`XT`), which miss every other range the cuts read.
-/

namespace X86.Pilot.PSumTail

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumStep X86.Pilot.PSumSmp X86.Pilot.PSumFreeKit X86.Pilot.PSumTailKit X86.Pilot.PSumWalks
  X86.Code.F.Sumcheck_product_sumcheck
open X86.Pilot.StackOpenDefs (psOf PSOk at')
open X86.Pilot.ADCallees (blkR)

@[expose] public section

/-- `a`'s new length bounds the fuel left. -/
theorem fold_len {x w f : Nat} (hw : 1 ≤ w) (hx : w < x) (hf : x ≤ f) : x / (2 * w) * w ≤ f - 1 := by
  have h := Nat.div_mul_le_self x (2 * w)
  have e : x / (2 * w) * (2 * w) = 2 * (x / (2 * w) * w) := by
    rw [Nat.mul_comm 2 w, ← Nat.mul_assoc, Nat.mul_comm _ 2]
  omega

section
variable [AllocModel] [XHost]

/-- What the round's end writes: `b`'s header and the slot. -/
def XT (m : MachineData) (q : BitVec 64) : Prop := InRange (bV m) 24 q ∨ InRange (outP m) 72 q

/-- A range of `wrL` other than `b`'s header and the slot misses them. -/
theorem xt_out {m : MachineData} (hpre : Pre m) {j : Nat} (hj : j ≠ 1 ∧ j ≠ 4) {r : BitVec 64 × Nat}
    (hr : (wrL m)[j]? = some r) {q : BitVec 64} (hq : InRange r.1 r.2 q) : ¬XT m q := by
  rintro (h | h)
  · exact wr_disj hpre (i := 4) (j := j) (by omega) rfl hr h hq
  · exact wr_disj hpre (i := 1) (j := j) (by omega) rfl hr h hq

omit [XHost] in
/-- A vector's header copied: a vector, given its block apart from the copy. -/
theorem vec_copy {d : DataMem} {v v' : BitVec 64} (h : VecAt d v 16) (h0 : word d v' = word d v)
    (h8 : ptrAt d v' = ptrAt d v) (h16 : lenAt d v' = lenAt d v)
    (ha : capAt d v ≠ 0 → Apart (ptrAt d v) (capAt d v * 16) v' 24) : VecAt d v' 16 := by
  have hc : capAt d v' = capAt d v := by unfold capAt; rw [h0]
  refine ⟨by rw [h16, hc]; exact h.le, by rw [hc]; exact h.capOk, fun hc0 => ?_⟩
  rw [hc] at hc0 ⊢
  rw [h8]
  obtain ⟨o1, o2, o3, o4, o5, -⟩ := h.own hc0
  exact ⟨o1, o2, o3, o4, o5, ha hc0⟩

omit [AllocModel] [XHost] in
/-- The three header words of `v'` those of `v`. -/
theorem hdr3 {d : DataMem} {v v' : BitVec 64}
    (h : ∀ o, o = 0 ∨ o = 8 ∨ o = 16 → word d (v' + BitVec.ofNat 64 o) = word d (v + BitVec.ofNat 64 o)) :
    word d v' = word d v ∧ ptrAt d v' = ptrAt d v ∧ lenAt d v' = lenAt d v := by
  have h0 := h 0 (.inl rfl)
  simp only [BitVec.add_zero] at h0
  exact ⟨h0, h 8 (.inr (.inl rfl)), by unfold lenAt; rw [h 16 (.inr (.inr rfl))]⟩

omit [AllocModel] [XHost] in
theorem vecP_hdr {d : DataMem} {v v' : BitVec 64} (h8 : ptrAt d v' = ptrAt d v) (h16 : lenAt d v' = lenAt d v) :
    vecP d v' = vecP d v := by
  unfold vecP; rw [h8, h16]

/-- **The round's end.** -/
theorem tailOk {k : Nat} (hp : Placed code k) : TailOk k := by
  intro m g c st hpre hA
  have bd := hA.tl.bd
  obtain ⟨hsp0, hhi, hb0, hr0, hs0, hsz0, -⟩ := geo hpre
  have hK : KS = 856 := rfl
  have hwf := et_wf hpre bd
  have hm := et_sb hpre bd hA.rbx hA.tl.r13
  ok_split w218_ok with c0 k0 ax0 sp0 v70 b8a b0a b16a ww0 rg0 k1 ax1 bx1 cx1 bp1 sp1 r121 r131 r141 r151 o64 o56 o48
    o40 o32 o24 o16 o8 o0 b8b b0b b16b ra1 ww1 rg1
  simp only [PSumWalks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at k0
  obtain ⟨kbx, -, -, -, -, -, -, -, -, -, -, k13, k14, -⟩ := k0
  -- what both leaves give
  have hl0 : ∀ o, o + 16 + 8 ≤ 232 → (ET m st).load 0 (o + 16) 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => by rw [load_eq (r := 0) rfl (r0_ok hpre bd).1 ho, r0_add]
  have hlA : ∀ o, o + 8 ≤ 24 → (ET m st).load 3 o 8 = word st.data.dmem (aV m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 3) rfl (mapped_wr hpre bd (r := (aV m, 24)) (by simp [wrL])
      (hpre.wMap (aV m, 24) (by simp)).1) ho
  have common : ∀ (S : SState) (st' : MachineState), Match (ET m st) S st'.data →
      SameOutside st.data.dmem st'.data.dmem (XT m) →
      (∀ o, o = 0 ∨ o = 8 ∨ o = 16 → loadSym S.mem 2 o 8 = .load 0 (120 + o) 8) → S.regions = [232, 16, 24, 24, 72] →
      SameOutside m.dmem st'.data.dmem (Wr m) ∧ KeptOut m.dmem st'.data.dmem (Blk0 m) ∧ LiveK m st'.data.dmem ∧
      WordsAt st'.data.dmem (B m) (svWs m ++ rWs m) ∧ Mem m st'.data.dmem (vs0 m) ∧
      Mem m st'.data.dmem [aV m, sV m, pV m, oV m] ∧
      (∀ v ∈ [aV m, sV m, pV m, oV m], vecP st'.data.dmem v = vecP st.data.dmem v ∧
        (∀ o, o + 8 ≤ 24 → word st'.data.dmem (v + BitVec.ofNat 64 o) = word st.data.dmem (v + BitVec.ofNat 64 o))) ∧
      vecP st'.data.dmem (bV m) = vecP st.data.dmem (oV m) ∧ psAt m st'.data.dmem = psAt m st.data.dmem ∧
      word st'.data.dmem (B m) = word st.data.dmem (B m) := by
    intro S st' hm' hf hb hr
    have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
    have stX : ∀ q, InRange (Stack m).1 (Stack m).2 q → ¬XT m q := fun q hq => xt_out hpre (j := 0) (by omega) rfl hq
    have psX : ∀ i < 256, ¬XT m (psP m + BitVec.ofNat 64 i) := fun i hi =>
      xt_out hpre (j := 2) (by omega) rfl (inRange_add (ps_nw hpre) hi)
    have regX : ∀ i < size, ¬XT m (base + BitVec.ofNat 64 i) := fun i hi =>
      xt_out hpre (j := 5) (by omega) rfl (inRange_add base_nw hi)
    have hl : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hf regX
    have hfr : SameOutside m.dmem st'.data.dmem (Wr m) := (bd.fr.trans hf).mono fun q h => by
      rcases h with h | h | h
      · exact h
      · exact .inl ⟨(bV m, 24), by simp [wrL], h⟩
      · exact .inl ⟨(outP m, 72), by simp [wrL], h⟩
    have hko : KeptOut m.dmem st'.data.dmem (Blk0 m) := bd.ko.trans hk'
    have hlv : LiveK m st'.data.dmem := fun q h1 h2 => (hl q).trans (bd.lv q h1 h2)
    have hmA := hA.mem
    have hh : ∀ v ∈ [aV m, sV m, pV m, oV m], ∀ i < 24, ¬XT m (v + BitVec.ofNat 64 i) := fun v hv i hi => by
      have hps := ps_nw hpre
      unfold NoWrap at hps
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact xt_out hpre (j := 3) (by omega) rfl (inRange_add (wr_nw hpre (aV m, 24) (by simp [wrL])) hi)
      · rw [sV, at_add]; exact psX _ (by omega)
      · rw [pV, fa, BitVec.add_assoc, ← BitVec.ofNat_add]; exact stX _ (fa_stack hpre (by omega))
      · rw [oV, fa, BitVec.add_assoc, ← BitVec.ofNat_add]; exact stX _ (fa_stack hpre (by omega))
    have hbk : ∀ v ∈ [aV m, sV m, pV m, oV m], ∀ q, InRange (blkR st.data.dmem v 16).1 (blkR st.data.dmem v 16).2 q →
        ¬XT m q := fun v hv q hq h => by
      rcases h with h | h
      · exact wrL_out hpre hmA (r := (bV m, 24)) (by simp [wrL]) h hv hq
      · exact wrL_out hpre hmA (r := (outP m, 72)) (by simp [wrL]) h hv hq
    have hmem4 : Mem m st'.data.dmem [aV m, sV m, pV m, oV m] :=
      hmA.keepG (List.Sublist.refl _) hf hh hbk (fun _ _ _ => hl _) psX (by simp) (mk_vec hpre hfr hko hlv)
    have hw : ∀ v ∈ [aV m, sV m, pV m, oV m], ∀ o, o + 8 ≤ 24 →
        word st'.data.dmem (v + BitVec.ofNat 64 o) = word st.data.dmem (v + BitVec.ofNat 64 o) := fun v hv o ho =>
      hf.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hh v hv _ (by omega)
    have hbo : ∀ o, o = 0 ∨ o = 8 ∨ o = 16 →
        word st'.data.dmem (bV m + BitVec.ofNat 64 o) = word st'.data.dmem (oV m + BitVec.ofNat 64 o) := fun o ho => by
      have hob : o + 8 ≤ 24 := by omega
      rw [hm'.word hwf (r := 2) (sz := 24) (o := o) (by rw [hr]; rfl) rfl hob, hb o ho, hw (oV m) (by simp) o hob,
        show 120 + o = (104 + o) + 16 by omega]
      show (ET m st).load 0 ((104 + o) + 16) 8 = _
      rw [hl0 _ (by omega), oV, fa, BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨e0, e8, e16⟩ := hdr3 hbo
    refine ⟨hfr, hko, hlv, bd.ws.keep hf fun p hp i hi => ?_, hmem4.hdrCopy e0 e8 e16, hmem4,
      fun v hv => ⟨vecP_keep hf (hmA.vec v hv) (hh v hv) (hbk v hv), hw v hv⟩,
      (vecP_hdr e8 e16).trans (vecP_keep hf (hmA.vec _ (by simp)) (hh _ (by simp)) (hbk _ (by simp))), ?_,
      hf.word fun i hi => stX _ (fa_stack hpre (by omega))⟩
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      refine stX _ (fa_stack hpre ?_)
      simp only [svWs, rWs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only <;> omega
    · refine StackOpenHead.psOf_eq (fun q hq => hf q ?_) ?_ ((mk_fr hpre hfr).trans (mk_fr hpre bd.fr).symm)
      · have h := psX (q - psP m).toNat (by unfold InRange at hq; omega)
        rwa [inRange_back] at h
      · have hs4 : sV m ∈ [aV m, sV m, pV m, oV m] := by simp
        exact stream_keep hf (hmA.vec _ hs4) (hh _ hs4) (hbk _ hs4)
  have hla : (nx m g c).a.length < 2 ^ 64 := by
    rw [← hA.ea]; simp only [vecP, elP, List.length_map, List.length_range, lenAt]; exact BitVec.isLt _
  have hlen : (ET m st).load 3 16 8 = BitVec.ofNat 64 (nx m g c).a.length := by
    rw [hlA 16 (by decide), ← hA.ea]
    simp only [vecP, elP, List.length_map, List.length_range, lenAt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hw64 : wOf m < 2 ^ 64 := by have := hpre.w32; omega
  have hcond : CmpOp.apply .ult .W64 (reg st.data .r15) ((ET m st).load 3 16 8) =
      decide (wOf m < (nx m g c).a.length) := by
    rw [hlen, hA.tl.r15]
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hla, Nat.mod_eq_of_lt hw64]
  have hbN : NoWrap (bV m) 24 := wr_nw hpre (bV m, 24) (by simp [wrL])
  have hoN : NoWrap (outP m) 72 := wr_nw hpre (outP m, 72) (by simp [wrL])
  have within : ∀ q : BitVec 64, (∃ p ∈ [((2 : Nat), (0 : Nat), (24 : Nat)), (4, 0, 72)], ∃ b sz,
      (ET m st).regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) → XT m q := by
    rintro q ⟨p, hp, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      exact .inl (by rw [inRange_iff hbN]; omega)
    · simp at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      exact .inr (by rw [inRange_iff hoN]; omega)
  have hfa : ∀ st' : MachineState, Match (ET m st) w218.S0 st'.data →
      SameOutside st.data.dmem st'.data.dmem (XT m) := fun st' hm' =>
    (hm'.sameOutside_within hwf ww0).mono fun q ⟨p, hp, h⟩ => within q ⟨p, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; exact .inl hp, h⟩
  refine walk_then hp w218 hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · -- the next round
    have hgt : wOf m < (nx m g c).a.length := by
      have h : CmpOp.apply .ult .W64 (reg st.data .r15) ((ET m st).load 3 16 8) = true := hc'.1
      rw [hcond] at h; exact of_decide_eq_true h
    obtain ⟨hfr, hko, hlv, hws, hmem, hmem4, hv4, hbv, hps, hB⟩ := common _ st' hm' (hfa st' hm')
      (fun o ho => by rcases ho with rfl | rfl | rfl <;> first | exact b0a | exact b8a | exact b16a) rg0
    have hrsp : rspOf st'.data = B m := (hm'.regs .rsp _ sp0).trans ((eval_ptr rfl 16).trans (b_r0 m).symm)
    have hvp := hv4 (pV m) (by simp)
    have hvs := hv4 (sV m) (by simp)
    have hlenS : lenAt st'.data.dmem (sV m) = lenAt st.data.dmem (sV m) := by unfold lenAt; rw [hvs.2 16 (by decide)]
    have hcapP : capAt st'.data.dmem (pV m) = capAt st.data.dmem (pV m) := by
      have := hvp.2 0 (by decide); rw [BitVec.add_zero] at this; unfold capAt; rw [this]
    have gk0 := hA.tl.gk
    have hpl : (nx m g c).pt.length = g.pt.length + 1 := by
      show (g.pt ++ [ofV c]).length = _; rw [List.length_append, List.length_singleton]
    have hal : (nx m g c).a.length = g.a.length / (2 * wOf m) * wOf m := by
      show (foldL g.a (wOf m) (ofV c)).length = _; simp only [foldL, List.length_map, List.length_range]
    have hw1 := hpre.w1
    refine ⟨hpc', ⟨⟨hrsp, hws, hm'.df.trans bd.df, hfr, hko, hlv⟩, hmem, ⟨hgt, ?_, ?_, ?_⟩,
      (hv4 (aV m) (by simp)).1.trans hA.ea, hbv.trans hA.eb, hvp.1.trans hA.tl.ep, hB.trans hA.tl.lp,
      by rw [hcapP]; exact hA.tl.pcap, (hm'.regs _ _ k14).trans hA.tl.r14⟩,
      ⟨by rw [hlenS, hA.tl.tr.slen, hpl]; omega, fun r s' h => hA.tl.tr.cont r s' (by rw [← hps]; exact h)⟩,
      (hm'.regs .rax _ ax0).trans hlen, (hm'.regs _ _ k13).trans hA.tl.r13, (hm'.regs _ _ kbx).trans hA.rbx,
      (hm'.vregs .mm7 _ v70).trans (LayerMulAdd.tV_val _)⟩
    · rw [hpl]; show g.pt.length + 1 + (g.f - 1) = _; have := gk0.fuel; have := gk0.gt; have := gk0.alen; omega
    · rw [hal]; exact fold_len hw1 gk0.gt gk0.alen
    · show (foldL g.b _ _).length = (foldL g.a _ _).length
      simp only [foldL, List.length_map, List.length_range, gk0.blen]
  · -- the return
    have hle : (nx m g c).a.length ≤ wOf m := by
      have h : CmpOp.apply .ult .W64 (reg st.data .r15) ((ET m st).load 3 16 8) = false := hc'.1
      rw [hcond] at h; have := of_decide_eq_false h; omega
    obtain ⟨hfr, hko, hlv, hws, hmem, hmem4, hv4, hbv, hps, hB⟩ := common _ st' hm'
      ((hm'.sameOutside_within hwf ww1).mono fun q h => within q h)
      (fun o ho => by rcases ho with rfl | rfl | rfl <;> first | exact b0b | exact b8b | exact b16b) rg1
    have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
    have hrest : restG m (nx m g c) = .ret ((nx m g c).a, (nx m g c).b, (nx m g c).pt) := by
      unfold restG
      cases (nx m g c).f with
      | zero => rfl
      | succ f' => simp only [roundsM, hle, ite_true]
    -- the slot
    have slot : ∀ (v : BitVec 64), v ∈ [aV m, sV m, pV m, oV m] → ∀ o, o + 24 ≤ 72 →
        (∀ j, j = 0 ∨ j = 8 ∨ j = 16 →
          word st'.data.dmem (outP m + BitVec.ofNat 64 (o + j)) = word st'.data.dmem (v + BitVec.ofNat 64 j)) →
        VecAt st'.data.dmem (at' (outP m) o) 16 ∧ vecP st'.data.dmem (at' (outP m) o) = vecP st'.data.dmem v ∧
          blkR st'.data.dmem (at' (outP m) o) 16 = blkR st'.data.dmem v 16 := by
      intro v hv o ho h
      obtain ⟨e0, e8, e16⟩ := hdr3 (v := v) (v' := at' (outP m) o) fun j hj => by
        rw [at_add]; exact h j hj
      have hc : capAt st'.data.dmem (at' (outP m) o) = capAt st'.data.dmem v := by unfold capAt; rw [e0]
      refine ⟨vec_copy (hmem4.vec v hv) e0 e8 e16 fun hc0 => ?_, vecP_hdr e8 e16, by simp only [blkR, blkAt, hc, e8]⟩
      have hs := (List.pairwise_append.mp hmem4.sep).2.2 (outP m, 72) (by simp [wrL]) (blkR st'.data.dmem v 16)
        (List.mem_map_of_mem hv)
      simp only [blkR, blkAt, hc0, ↓reduceIte] at hs
      have ha := hs (by simp) (by have := (hmem4.vec v hv).capOk; omega)
      unfold NoWrap at hoN
      unfold Apart at ha ⊢
      simp only [at']
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    have hl3 : ∀ j, j + 8 ≤ 24 → (ET m st).load 3 j 8 = word st'.data.dmem (aV m + BitVec.ofNat 64 j) :=
      fun j hj => (hlA j hj).trans ((hv4 (aV m) (by simp)).2 j hj).symm
    have hw4 : ∀ o, o + 8 ≤ 72 → word st'.data.dmem (outP m + BitVec.ofNat 64 o) =
        (loadSym w218.S1.mem 4 o 8).eval (ET m st) := fun o ho =>
      hm'.word hwf (r := 4) (sz := 72) (o := o) (by rw [rg1]; rfl) rfl ho
    have hfrW : ∀ (o : Nat) (v : BitVec 64), v ∈ [aV m, sV m, pV m, oV m] → v = fa m o → ∀ j,
        o + j + 16 + 8 ≤ 232 → j + 8 ≤ 24 →
        (ET m st).load 0 (o + j + 16) 8 = word st'.data.dmem (v + BitVec.ofNat 64 j) := by
      intro o v hv hvo j h1 hj
      rw [hl0 _ h1, (hv4 v hv).2 j hj, hvo, fa, BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨va, pa, ba⟩ := slot (aV m) (by simp) 0 (by decide) fun j hj => by
      rcases hj with rfl | rfl | rfl
      · rw [hw4 0 (by decide), o0]; exact hl3 0 (by decide)
      · rw [hw4 8 (by decide), o8]; exact hl3 8 (by decide)
      · rw [hw4 16 (by decide), o16]; exact hl3 16 (by decide)
    obtain ⟨vb, pb, bb⟩ := slot (oV m) (by simp) 24 (by decide) fun j hj => by
      rcases hj with rfl | rfl | rfl
      · rw [hw4 24 (by decide), o24]; exact hfrW 104 (oV m) (by simp) rfl 0 (by decide) (by decide)
      · rw [hw4 32 (by decide), o32]; exact hfrW 104 (oV m) (by simp) rfl 8 (by decide) (by decide)
      · rw [hw4 40 (by decide), o40]; exact hfrW 104 (oV m) (by simp) rfl 16 (by decide) (by decide)
    obtain ⟨vp, pp, bp⟩ := slot (pV m) (by simp) 48 (by decide) fun j hj => by
      rcases hj with rfl | rfl | rfl
      · rw [hw4 48 (by decide), o48]; exact hfrW 8 (pV m) (by simp) rfl 0 (by decide) (by decide)
      · rw [hw4 56 (by decide), o56]; exact hfrW 8 (pV m) (by simp) rfl 8 (by decide) (by decide)
      · rw [hw4 64 (by decide), o64]; exact hfrW 8 (pV m) (by simp) rfl 16 (by decide) (by decide)
    have e0 : at' (outP m) 0 = outP m := BitVec.add_zero _
    have sv : ∀ i (h : i < (svWs m).length), word st.data.dmem (B m + BitVec.ofNat 64 ((svWs m)[i]).1) =
        ((svWs m)[i]).2 := fun i h => bd.ws _ (List.mem_append_left _ (List.getElem_mem h))
    rw [e0] at va pa ba
    have hb216 : r0 m + BitVec.ofNat 64 224 = rspOf m + 8#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), hr0, toNat_add_ofNat _ _ (by omega)]
      omega
    refine ⟨exit_ret (r := 0) rfl (r0_ok hpre bd).1 (o := 216) (by decide)
      (by rw [show (216 : Nat) = 200 + 16 from rfl, r0_add]; exact sv 6 (by simp [svWs])) hpc',
      exit_rsp hm' rfl sp1 (k := 224) hb216, ⟨((nx m g c).a, (nx m g c).b, (nx m g c).pt),
      hA.tl.tr.cont _ _ (by rw [← hps, hrest]; exact .ret), ⟨va, pa.trans ((hv4 _ (by simp)).1.trans hA.ea),
      by rw [ba]; exact hmem4.nb _ (by simp)⟩, ⟨vb, pb.trans ((hv4 _ (by simp)).1.trans hA.eb),
      by rw [bb]; exact hmem4.nb _ (by simp)⟩, ⟨vp, pp.trans ((hv4 _ (by simp)).1.trans hA.tl.ep),
      by rw [bp]; exact hmem4.nb _ (by simp)⟩⟩, hmem.ps, hmem4.nb _ (by simp), ?_, hfr,
      ⟨exit_saved hm' rfl (r0_ok hpre bd).1 w218_pops (fun p hp => ?_) (fun q hq hn => ?_), hko,
        hm'.df.trans bd.df⟩, hlv⟩
    · rw [ba, bb, bp]
      have h := (List.pairwise_append.mp hmem4.sep).2.1
      exact (List.Perm.pairwise_iff (fun h hy hx => (h hx hy).symm) (by
        show [blkR st'.data.dmem (aV m) 16, blkR st'.data.dmem (sV m) 16, blkR st'.data.dmem (pV m) 16,
          blkR st'.data.dmem (oV m) 16].Perm _
        exact List.Perm.cons _ (List.reverse_perm _).symm)).mp h
    · simp only [PSumWalks.pops, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, by rw [show (168 : Nat) = 152 + 16 from rfl, r0_add]; exact sv 0 (by simp [svWs])⟩
      · exact ⟨by decide, by rw [show (176 : Nat) = 160 + 16 from rfl, r0_add]; exact sv 1 (by simp [svWs])⟩
      · exact ⟨by decide, by rw [show (184 : Nat) = 168 + 16 from rfl, r0_add]; exact sv 2 (by simp [svWs])⟩
      · exact ⟨by decide, by rw [show (192 : Nat) = 176 + 16 from rfl, r0_add]; exact sv 3 (by simp [svWs])⟩
      · exact ⟨by decide, by rw [show (200 : Nat) = 184 + 16 from rfl, r0_add]; exact sv 4 (by simp [svWs])⟩
      · exact ⟨by decide, by rw [show (208 : Nat) = 192 + 16 from rfl, r0_add]; exact sv 5 (by simp [svWs])⟩
    · exfalso
      cases q <;> simp [calleeSaved, PSumWalks.pops] at hq hn

end

end

end X86.Pilot.PSumTail
