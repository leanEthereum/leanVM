module

public import X86.Pilot.PSumFoldA
public import X86.Pilot.PSumTail
public meta import X86.Code.F.Sumcheck_product_sumcheck
public meta import X86.Sym

/-!
# `sumcheck::product_sumcheck`: `a` replaced and `fold(b)` (199 to 214)

`w199` copies the folded `a`'s header from 104 to `&a` (`afterNew` with `H` that header, `Mem.copyTo`), then calls
`fold(b)` into 104 (`foldCall`).
-/

namespace X86.Pilot.PSumFoldB

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumStep X86.Pilot.PSumSmp X86.Pilot.PSumFreeKit X86.Pilot.PSumNewKit X86.Pilot.PSumFoldKit
  X86.Pilot.PSumWalks X86.Code.F.Sumcheck_product_sumcheck
open X86.Pilot.StackOpenDefs (psOf PSOk at')
open X86.Pilot.ADCallees (InAny blkR)

@[expose] public section

section
variable [AllocModel] [XHost]

omit [XHost] in
/-- **A vector's header copied** to a header range of `wrL`: the copy replaces it among the live vectors. -/
theorem _root_.X86.Pilot.PSumCuts.Mem.copyTo {m : MachineData} {d : DataMem} {us : List (BitVec 64)}
    {v v' : BitVec 64} (hm : Mem m d (us ++ [v])) (h0 : word d v' = word d v) (h8 : ptrAt d v' = ptrAt d v)
    (h16 : lenAt d v' = lenAt d v) (hw : (v', 24) ∈ wrL m) : Mem m d (us ++ [v']) := by
  have hc : capAt d v' = capAt d v := by unfold capAt; rw [h0]
  have hbl : blkR d v' 16 = blkR d v 16 := by simp only [blkR, blkAt, hc, h8]
  have hvm : v ∈ us ++ [v] := List.mem_append_right _ (List.mem_singleton_self _)
  have hV := hm.vec v hvm
  have hV' : VecAt d v' 16 := PSumTail.vec_copy hV h0 h8 h16 fun hc0 => by
    have h := (List.pairwise_append.mp hm.sep).2.2 (v', 24) hw (blkR d v 16) (List.mem_map_of_mem hvm)
    simp only [blkR, blkAt, hc0, ↓reduceIte] at h
    exact (h (by decide) (by have := hV.capOk; omega)).symm
  refine ⟨fun u hu => ?_, hm.ps, ?_, fun u hu => ?_, hm.ground, hm.n4⟩
  · rcases List.mem_append.mp hu with h | h
    · exact hm.vec u (List.mem_append_left _ h)
    · rw [List.mem_singleton.mp h]; exact hV'
  · have := hm.sep
    simp only [List.map_append, List.map_cons, List.map_nil] at this ⊢
    rw [hbl]
    exact this
  · rcases List.mem_append.mp hu with h | h
    · exact hm.nb u (List.mem_append_left _ h)
    · rw [List.mem_singleton.mp h, hbl]; exact hm.nb v hvm

/-- **`a` replaced and `fold(b)`.** -/
theorem foldBOk {k : Nat} (hp : Placed code k)
    (hfo : Spec (Labels.label X86.Code.F.Multilinear_fold.sym) MlFold.Pre MlFold.Post) : FoldBOk k := by
  intro m g c st hpre hA
  have bd := hA.tl.bd
  obtain ⟨hsp0, hhi, hb0, hr0, hs0, hsz0, hal0⟩ := geo hpre
  have hK : KS = 856 := rfl
  have haM : Mapped st.data.dmem (aV m) 24 :=
    mapped_wr hpre bd (r := (aV m, 24)) (by simp [wrL]) (hpre.wMap (aV m, 24) (by simp)).1
  have haN : NoWrap (aV m) 24 := (hpre.wMap (aV m, 24) (by simp)).2
  have hbM : Mapped st.data.dmem (bV m) 24 :=
    mapped_wr hpre bd (r := (bV m, 24)) (by simp [wrL]) (hpre.wMap (bV m, 24) (by simp)).1
  have hbN : NoWrap (bV m) 24 := (hpre.wMap (bV m, 24) (by simp)).2
  obtain ⟨a1, a2, a3⟩ := PSumHead.sep3 hpre
  unfold Apart at a1 a2 a3
  rw [hs0, hsz0] at a1 a2
  have haN' := haN
  unfold NoWrap at haN'
  let E := Env.ofMachine st.data [(r0 m, 232), (aV m, 24), (bV m, 24)] (fun _ => 0) (Host.addrOf (k + 214)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨r0_ok hpre bd, ⟨haM, haN⟩, ⟨hbM, hbN⟩, trivial⟩
    (List.Pairwise.cons (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · show Apart (r0 m) 232 (aV m) 24; unfold Apart; rw [hr0]; omega
      · show Apart (r0 m) 232 (bV m) 24; unfold Apart; rw [hr0]; omega)
      (List.Pairwise.cons (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; show Apart (aV m) 24 (bV m) 24; unfold Apart; omega)
        (List.Pairwise.cons (fun _ h => by cases h) .nil)))
  have hsp : rspOf st.data = r0 m + BitVec.ofNat 64 16 := bd.rsp.trans (b_r0 m)
  have hl0 : ∀ o, o + 16 + 8 ≤ 232 → E.load 0 (o + 16) 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => by rw [load_eq (r := 0) rfl (r0_ok hpre bd).1 ho, r0_add]
  have hw64 : E.load 0 (64 + 16) 8 = bV m := (hl0 64 (by decide)).trans (bd.ws (64, bV m) (by simp [svWs, rWs]))
  have hm0 : Match E (init [232, 24, 24] [(.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  have hm : Match E S199 st.data := ((hm0.withAlign (r := 0) (k := 4) (r0_al hpre)).withAlias (x := .reg .r13)
    (r := 1) (o := 0) (by rw [Env.base_eq (r := 1) rfl]; show reg st.data .r13 = _; rw [hA.tl.r13]; simp)).withAlias
    (x := .load 0 80 8) (r := 2) (o := 0) (by
      rw [Env.base_eq (r := 2) rfl]; show E.load 0 (64 + 16) 8 = _; rw [hw64]; simp)
  ok_split w199_ok with k0 ax bx cx dx si di bp sp r8' r9' ra m18 m10 m116 ww rg
  simp only [PSumWalks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at k0
  obtain ⟨-, -, h12, h13, h14, h15⟩ := k0
  refine walk_then hp w199 hwf (by walk_ret) hA.pc hm ⟨fun st2 ⟨hm2, _, hpc2⟩ => ?_, trivial⟩
  have hfw := hm2.sameOutside_within hwf ww
  have hk2 : Kept st.data.dmem st2.data.dmem := hm2.kept hwf
  have e0 : E.regions[0]? = some (r0 m, 232) := rfl
  have e1 : E.regions[1]? = some (aV m, 24) := rfl
  have hcl : ∀ a : BitVec 64, (∃ p ∈ [(0, 8, 16), (1, 0, 24)], ∃ b sz, E.regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) →
      ((rspOf m).toNat - 208 ≤ a.toNat ∧ a.toNat < (rspOf m).toNat - 200) ∨
        ((aV m).toNat ≤ a.toNat ∧ a.toNat < (aV m).toNat + 24) := by
    rintro a ⟨p, hp, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have hb' := Option.some.inj (e0.symm.trans hb); cases hb'; simp only at h1 h2; rw [hr0] at h1 h2; omega
    · have hb' := Option.some.inj (e1.symm.trans hb); cases hb'; simp only at h1 h2; omega
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  have hSG := hpre.sG
  unfold Apart at hSG
  rw [hs0, hsz0] at hSG
  have hl2 : ∀ q, live st2.data.dmem q = live st.data.dmem q := live_eq hfw fun i hi h => by
    have haG : Apart (aV m) 24 base size :=
      PSumHead.sep_at (List.pairwise_append.mp hpre.sep).1 (i := 3) (j := 5) (by decide) rfl rfl (by simp)
        (by simp only; omega)
    unfold Apart at haG
    have e := toNat_add_ofNat base i (by omega)
    rcases hcl _ h with h | h <;> rw [e] at h <;> omega
  have hpsA : ∀ q, InRange (aV m) 24 q → ¬InRange (psP m) 256 q := fun q h =>
    notPs (wr_sep hpre) (r := (aV m, 24)) (by simp) haN (ps_nw hpre) h
  have hstA : ∀ q, InRange (Stack m).1 (Stack m).2 q → ¬InRange (aV m) 24 q := fun q h h' => by
    rw [stack_iff hpre] at h; rw [inRange_iff haN] at h'; omega
  have o1 : NewOut m (aV m, 24) st.data.dmem st2.data.dmem [bV m, sV m, pV m, oV m] (0, 0) := by
    refine afterNew (ol := []) hpre bd.fr bd.ko bd.lv bd.ws (by rw [List.append_nil]; exact hA.mem)
      (by simp [hd5, vs0]) (hfw.mono fun a h => ?_) (fun q h => ⟨3, by decide, (aV m, 24), rfl, h⟩)
      (fun o _ h => hstA _ (PSumSmp.fa_stack hpre (by omega)) h) (fun v hv i hi h => ?_) (fun q _ _ _ => hl2 q)
      (KeptOut.of_kept hk2 _) (fun i hi => absurd hi (by simp)) (fun h => absurd rfl h)
    · rcases hcl a h with h | h
      · refine .inl ?_
        have hw : (W KS m).toNat = (rspOf m).toNat - (stack + KS) := hs0
        rw [Blw, inRange_iff (by rw [hw]; omega), hw]
        omega
      · exact .inr (.inl (by rw [inRange_iff haN]; omega))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact not_inRange_of_apart (show Apart (bV m) 24 (aV m) 24 by unfold Apart; omega) hbN haN hi h
      · rw [sV, at_add] at h
        exact hpsA _ h (inRange_add (ps_nw hpre) (by omega))
      · rw [pV, fa, BitVec.add_assoc, ← BitVec.ofNat_add] at h
        exact hstA _ (PSumSmp.fa_stack hpre (by omega)) h
      · rw [oV, fa, BitVec.add_assoc, ← BitVec.ofNat_add] at h
        exact hstA _ (PSumSmp.fa_stack hpre (by omega)) h
  -- `a`'s header the folded one
  have hoW : ∀ o, o + 8 ≤ 24 → word st2.data.dmem (oV m + BitVec.ofNat 64 o) =
      word st.data.dmem (oV m + BitVec.ofNat 64 o) := fun o ho => hfw.word fun i hi h => by
    rw [oV, fa, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at h
    have e : (B m + BitVec.ofNat 64 (104 + (o + i))).toNat = (rspOf m).toNat - 200 + (104 + (o + i)) :=
      fa_nat hpre (by omega)
    rcases hcl _ h with h | h <;> rw [e] at h <;> omega
  have hcp : ∀ o, o = 0 ∨ o = 8 ∨ o = 16 → word st2.data.dmem (aV m + BitVec.ofNat 64 o) =
      word st2.data.dmem (oV m + BitVec.ofNat 64 o) := by
    intro o ho
    have h := Sym.Match.word hm2 hwf (r := 1) (sz := 24) (o := o) (by rw [rg]; rfl) e1 (by omega)
    rw [h, hoW o (by omega)]
    rcases ho with rfl | rfl | rfl
    · rw [m10]
      show E.load 0 (104 + 16) 8 = _
      rw [hl0 104 (by decide)]; unfold oV fa; rw [BitVec.add_zero]
    · rw [m18]
      show E.load 0 (112 + 16) 8 = _
      rw [hl0 112 (by decide)]; unfold oV fa; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [m116]
      show E.load 0 (120 + 16) 8 = _
      rw [hl0 120 (by decide)]; unfold oV fa; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hc0 := hcp 0 (.inl rfl)
  simp only [BitVec.add_zero] at hc0
  have hc16 : lenAt st2.data.dmem (aV m) = lenAt st2.data.dmem (oV m) := by
    unfold lenAt; rw [hcp 16 (.inr (.inr rfl))]
  have psK1 := o1.psKeep hpre bd.fr (fun i hi h => hpsA _ h (inRange_add (ps_nw hpre) hi)) (by simp)
    (hA.mem.vec (sV m) (by simp))
  have mem2 : Mem m st2.data.dmem ([bV m, sV m, pV m] ++ [oV m]) := memKeep o1
    ⟨(o1.vec (sV m) (by simp)).1, o1.mkv⟩ (psK1.2.1.trans hA.mem.ground) (by rw [psK1.2.2]; exact hA.mem.n4)
  have mem2' : Mem m st2.data.dmem [bV m, sV m, pV m, aV m] :=
    mem2.copyTo hc0 (hcp 8 (.inr (.inl rfl))) hc16 (by simp [wrL])
  -- `fold(b)`
  have hhd : ∀ v ∈ [bV m, sV m, pV m, aV m], ∀ j < 24, ¬InRange (oV m) 24 (v + BitVec.ofNat 64 j) := by
    intro v hv j hj h
    have hs := ov_stack hpre h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact wrT_out hpre (r := (bV m, 24)) (by simp [wrT]) hj hs
    · rw [sV, at_add] at hs; exact ps_out hpre (by omega) hs
    · rw [inRange_iff (show NoWrap (oV m) 24 by unfold NoWrap; rw [ov_nat hpre]; omega), ov_nat hpre, pV, fa,
        BitVec.add_assoc, ← BitVec.ofNat_add, fa_nat hpre (by omega)] at h
      omega
    · exact wrT_out hpre (r := (aV m, 24)) (by simp [wrT]) hj hs
  have hlb : E.load 2 8 8 = ptrAt st.data.dmem (bV m) := load_eq (r := 2) rfl hbM (by decide)
  have hlb16 : E.load 2 16 8 = word st.data.dmem (bV m + BitVec.ofNat 64 16) := load_eq (r := 2) rfl hbM (by decide)
  have hob := o1.hdr (bV m) (by simp)
  refine foldCall hfo hpre o1.fr o1.ko o1.lv o1.ws mem2' (by simp [hd5, vs0]) hhd (by simp) (v := bV m) (by simp)
    (by rw [hob.2.2, ← vecP_len, hA.eb, hA.tl.gk.blen]; exact hA.tl.gk.gt)
    ((hm2.regs .rsp _ sp).trans (eval_ptr rfl 8)) (hm2.df.trans bd.df)
    ((reg_of hm2 di).trans ((eval_ptr rfl 120).trans (r0_add m 104))) ((reg_of hm2 si).trans (hlb.trans hob.2.1.symm))
    ((reg_of hm2 dx).trans (by
      show E.load 2 16 8 = _
      rw [hlb16, hob.2.2]; unfold lenAt; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]))
    ((reg_of hm2 cx).trans hA.tl.r15) ((reg_of hm2 r8').trans hA.rbx) ((reg_of hm2 r9').trans hA.r12) hpc2
    fun st3 hpc3 hsp3 hdf3 hcs o3 mem3 heb psK3 => .done _ ?_
  have hlpB : ∀ i < 8, ¬InRange (oV m) 24 (B m + BitVec.ofNat 64 i) := fun i hi h => by
    rw [inRange_iff (show NoWrap (oV m) 24 by unfold NoWrap; rw [ov_nat hpre]; omega), ov_nat hpre,
      fa_nat hpre (by omega)] at h
    omega
  have hpv1 := o1.hdr (pV m) (by simp)
  have hpv3 := o3.hdr (pV m) (by simp)
  refine ⟨hpc3, ⟨⟨hsp3, o3.ws, hdf3, o3.fr, o3.ko, o3.lv⟩, hA.tl.gk,
    (o3.vec (pV m) (by simp)).2.1.trans ((o1.vec (pV m) (by simp)).2.1.trans hA.tl.ep),
    (o3.lp hlpB).trans ((o1.lp fun i _ h => hstA _ (PSumSmp.fa_stack hpre (by omega)) h).trans hA.tl.lp),
    by unfold capAt; rw [hpv3.1, hpv1.1]; exact hA.tl.pcap, ⟨?_, fun r s' h => hA.tl.tr.cont r s' ?_⟩,
    (hcs .r13 rfl).trans ((hm2.regs .r13 _ h13).trans hA.tl.r13),
    (hcs .r14 rfl).trans ((hm2.regs .r14 _ h14).trans hA.tl.r14),
    (hcs .r15 rfl).trans ((hm2.regs .r15 _ h15).trans hA.tl.r15)⟩,
    mem3.perm (List.perm_middle (l₁ := [bV m, sV m, pV m]) (l₂ := [oV m])), ?_, ?_, ?_, ?_⟩
  · rw [(o3.hdr (sV m) (by simp)).2.2, (o1.hdr (sV m) (by simp)).2.2]; exact hA.tl.tr.slen
  · rw [← psK1.1, ← psK3]; exact h
  · rw [(o3.vec (aV m) (by simp)).2.1, PSumTail.vecP_hdr (hcp 8 (.inr (.inl rfl))) hc16,
      (o1.vec (oV m) (by simp)).2.1]
    exact hA.ea
  · rw [heb, (o1.vec (bV m) (by simp)).2.1, hA.eb]; rfl
  · rw [(hcs .rbp rfl).trans ((reg_of hm2 bp).trans hlb), (o3.hdr (bV m) (by simp)).2.1, hob.2.1]
  · exact (hcs .rbx rfl).trans ((reg_of hm2 bx).trans hw64)

end

end

end X86.Pilot.PSumFoldB
