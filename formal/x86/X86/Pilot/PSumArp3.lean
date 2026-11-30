module

public import X86.Pilot.PSumArp2
public meta import X86.Code.F.Sumcheck_product_sumcheck
public meta import X86.Sym

/-!
# `sumcheck::product_sumcheck`: the round's polynomial, the step (154 to 167)

`arpAfter`: the cut's facts through `add_round_poly` (the stream's block may move: `afterNew` with `ol = [stream]`,
`H` the prover state's last 232 bytes); the transcript after is the round's two sends, the rest of the round's run
(`rest1`) its continuation. `arpOk`: the walk writing `[c0, 0, c2]`, then the call.
-/

namespace X86.Pilot.PSumArp

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.ProverTr X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit
  X86.Pilot.PSumKeep X86.Pilot.PSumChunk X86.Pilot.PSumStep X86.Pilot.PSumSmp X86.Pilot.PSumFreeKit
  X86.Pilot.PSumNewKit X86.Pilot.PSumFoldKit X86.Pilot.PSumWalks X86.Code.F.Sumcheck_product_sumcheck
open X86.Pilot.StackOpenDefs (psOf PSOk at')
open X86.Pilot.ADCallees (InAny blkR)

@[expose] public section

section
variable [AllocModel] [XHost]

omit [AllocModel] [XHost] in
/-- The rest of the run from a round's head: the round's two sends, then `rest1`. -/
theorem restG_eq {m : MachineData} {g : G} (hg : GOk m g) :
    restG m g = .send (toV (c0 m g)) (.send (toV (c2 m g)) (rest1 m g)) := by
  obtain ⟨f', hf'⟩ : ∃ f', g.f = f' + 1 := ⟨g.f - 1, by have := PSumSpec.fuel_pos hg; omega⟩
  have hgt := hg.gt
  unfold restG rest1
  rw [hf']
  simp only [roundsM, show ¬g.a.length ≤ wOf m by omega, ↓reduceIte, Nat.add_sub_cancel]
  rfl

/-- **Through `add_round_poly`.** -/
theorem arpAfter {k : Nat} {m : MachineData} (hpre : Pre m) {g : G} {st : MachineState} (hA : At154 k m g st)
    {d2 : MachineData} (hf2 : SameOutside st.data.dmem d2.dmem (Scr m)) (hk2 : Kept st.data.dmem d2.dmem)
    (hsp2 : rspOf d2 = r0 m + BitVec.ofNat 64 8) (hdf2 : d2.df = st.data.df) (hself : RoundPoly.selfOf d2 = psP m)
    (hn3 : RoundPoly.nOf d2 = 3) (heq : RoundPoly.eqOf d2 = 0)
    (he0 : RoundPoly.elemAt d2 0 = [(c0 m g).1, (c0 m g).2]) (he2 : RoundPoly.elemAt d2 2 = [(c2 m g).1, (c2 m g).2])
    {st3 : MachineState} (hq : RoundPoly.Post d2 st3.data) (hrsp3 : rspOf st3.data = B m)
    (h14 : reg st3.data .r14 = BitVec.ofNat 64 (16 * wOf m)) :
    Rd m g st3 ∧ Tr m st3.data.dmem (rest1 m g) (2 * g.pt.length + 2) := by
  have bd := hA.rd.bd
  obtain ⟨hsp0, hhi, hb0, hr0, hs0, hsz0, hal0⟩ := geo hpre
  have hK : KS = 856 := rfl
  obtain ⟨fr2, ko2, lv2, ws2, lp2⟩ := stkOut hpre bd (inStk_scr hpre) hf2 hk2
  have hX := inStk_scr hpre
  have mem2 : Mem m d2.dmem (vs0 m) := hA.rd.mem.keep0 hpre hX hf2 hk2 (hX.hdr hpre)
  have mem2' : Mem m d2.dmem ([aV m, bV m, pV m] ++ [sV m]) :=
    mem2.perm (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap (pV m) (sV m) [])))
  have vk2 : ∀ v ∈ vs0 m, vecP d2.dmem v = vecP st.data.dmem v := fun v hv =>
    vecP_keep hf2 (hA.rd.mem.vec v hv) (hX.hdr hpre v hv) (hX.blk hpre hA.rd.mem hv)
  have hv : RoundPoly.vOf d2 = sV m := by unfold RoundPoly.vOf sV at'; rw [hself]
  have hs2 : (rspOf d2).toNat = (rspOf m).toNat - 208 := by
    rw [hsp2, toNat_add_ofNat _ _ (by omega_only [hsp0, hhi, hK, hr0]), hr0]; omega_only [hsp0, hK]
  have hW : (W 648 d2).toNat = (rspOf m).toNat - 208 - (stack + 648) := by
    unfold W; rw [toNat_below (by omega_only [hs2, hsp0, hK]), hs2]
  have hpN := ps_nw hpre
  unfold NoWrap at hpN
  have hp24 : (at' (psP m) 24).toNat = (psP m).toNat + 24 := by
    simp only [at']; rw [toNat_add_ofNat _ _ (by omega_only [hpN])]
  have hH256 : ∀ q, InRange (at' (psP m) 24) 232 q → InRange (psP m) 256 q := fun q h => by
    rw [inRange_iff (show NoWrap (at' (psP m) 24) 232 by unfold NoWrap; rw [hp24]; omega_only [hpN]), hp24] at h
    rw [inRange_iff (ps_nw hpre)]; omega_only [h]
  have hold : ∀ q, InRange (RoundPoly.ptrM d2) (RoundPoly.blkM d2) q →
      InAny ([sV m].map fun v => blkR d2.dmem v 16) q := fun q h =>
    ⟨_, List.mem_singleton_self _, by
      show InRange (ptrAt d2.dmem (sV m)) (blkAt d2.dmem (sV m) 16) q
      rw [← hv]; exact h⟩
  have ⟨hT, hV3, hlen3, _, hOld, hLK, hFr, hSv⟩ := hq
  rw [hv] at hV3 hlen3
  have o : NewOut m (at' (psP m) 24, 232) d2.dmem st3.data.dmem [aV m, bV m, pV m]
      (blkR st3.data.dmem (sV m) 16) := by
    refine afterNew (ol := [sV m]) hpre fr2 ko2 lv2 ws2 mem2' (by simp [hd5, vs0]) (hFr.mono fun q h => ?_)
      (fun q h => ⟨2, by decide, (psP m, 256), rfl, hH256 q h⟩)
      (fun o _ h => stk_notPs hpre (PSumSmp.fa_stack hpre (by omega)) (hH256 _ h)) (fun v hv' i hi h => ?_)
      (fun q hq ho _ => hLK q hq fun h => ho (hold q h)) (fun q hq hs => hSv.2.1 q (fun h => hq (hold q h)) hs)
      (fun i hi ho => ?_) (fun h0 => ?_)
    · rcases h with h | h | h | h | h
      · rw [hself] at h; exact .inr (.inl h)
      · exact .inr (.inr (.inl (hold q h)))
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · refine .inl ?_
        have hw : (W KS m).toNat = (rspOf m).toNat - (stack + KS) := hs0
        rw [Blw, inRange_iff (by rw [hw]; omega_only [hsp0, hhi, hK]), hw]
        rw [inRange_iff (by rw [hW]; omega_only [hsp0, hhi, hK]), hW] at h
        omega_only [h, hsp0, hK]
      · exact .inr (.inr (.inr (.inr (.inr h))))
    · have h' := hH256 _ h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl | rfl
      · exact notPs (wr_sep hpre) (r := (aV m, 24)) (by simp) (hpre.wMap (aV m, 24) (by simp)).2 (ps_nw hpre)
          (inRange_add (hpre.wMap (aV m, 24) (by simp)).2 hi) h'
      · exact notPs (wr_sep hpre) (r := (bV m, 24)) (by simp) (hpre.wMap (bV m, 24) (by simp)).2 (ps_nw hpre)
          (inRange_add (hpre.wMap (bV m, 24) (by simp)).2 hi) h'
      · rw [pV, fa, BitVec.add_assoc, ← BitVec.ofNat_add] at h'
        exact stk_notPs hpre (PSumSmp.fa_stack hpre (by omega)) h'
    · have hle := RoundPoly.blk_le st3.data.dmem (sV m)
      have h := hOld i (by rw [hv]; simp only [blkR] at hi; omega)
      rw [hv] at h
      exact h.resolve_left fun h' => ho (hold _ h')
    · have hc : capAt st3.data.dmem (sV m) ≠ 0 := by
        intro e; simp only [blkR, blkAt, e, ↓reduceIte] at h0; exact h0 rfl
      obtain ⟨-, -, -, o4, o5, -⟩ := hV3.own hc
      simp only [blkR, blkAt, hc, ↓reduceIte]
      exact ⟨o4, o5⟩
  have h24 : ∀ q, InRange (psP m) 24 q → st3.data.dmem.get? q = d2.dmem.get? q := fun q h => by
    have hq' := h
    unfold InRange at hq'
    have := o.psB (q - psP m).toNat (by omega) fun h' => by
      rw [inRange_iff (show NoWrap (at' (psP m) 24) 232 by unfold NoWrap; rw [hp24]; omega_only [hpN]), hp24,
        toNat_add_ofNat _ _ (by omega_only [hpN, hq'])] at h'
      omega_only [h', hq']
    rwa [inRange_back] at this
  have hn42 : (tOf d2.dmem (psP m)).n ≤ 4 := mem2.n4
  have psK := arpPs hself hn3 heq he0 he2 hq hn42 h24 ((mk_fr hpre o.fr).trans (mk_fr hpre fr2).symm)
  have hps2 : psAt m d2.dmem = psAt m st.data.dmem :=
    psAt_keep' hpre hX bd.fr fr2 hA.rd.mem (by simp [vs0]) hf2
  have hg3 : word st3.data.dmem (psP m) = 0 := by
    rw [← mem2.ground]
    exact word_shift fun i hi => h24 _ (StackOpenPs.inR (by omega))
  have hn43 : (tOf st3.data.dmem (psP m)).n ≤ 4 := by
    have h := hT.2
    rw [hself] at h
    show (word st3.data.dmem (psP m + BitVec.ofNat 64 224)).toNat ≤ 4
    rw [h, BitVec.toNat_ofNat]
    have := observeAll_n (t := RoundPoly.t0 d2) (by unfold RoundPoly.t0; rw [hself]; exact hn42)
      (RoundPoly.doneL d2 (RoundPoly.nOf d2))
    have := Nat.mod_le (observeAll (RoundPoly.t0 d2) (RoundPoly.doneL d2 (RoundPoly.nOf d2))).n (2 ^ 64)
    omega
  have mem3 : Mem m st3.data.dmem ([aV m, bV m, pV m] ++ [sV m]) := memNew o hV3 rfl ⟨hV3, o.mkv⟩ hg3 hn43
  have mem3' : Mem m st3.data.dmem (vs0 m) :=
    mem3.perm (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap (sV m) (pV m) [])))
  have hpv2 := hdr_keep hf2 (hX.hdr hpre (pV m) (by simp [vs0]))
  have hsv2 := hdr_keep hf2 (hX.hdr hpre (sV m) (by simp [vs0]))
  refine ⟨⟨⟨hrsp3, o.ws, hSv.2.2.trans (hdf2.trans bd.df), o.fr, o.ko, o.lv⟩, mem3', hA.rd.gk,
    ((o.vec _ (by simp)).2.1.trans (vk2 _ (by simp [vs0]))).trans hA.rd.ea,
    ((o.vec _ (by simp)).2.1.trans (vk2 _ (by simp [vs0]))).trans hA.rd.eb,
    ((o.vec _ (by simp)).2.1.trans (vk2 _ (by simp [vs0]))).trans hA.rd.ep,
    (o.lp fun i hi h => stk_notPs hpre (PSumSmp.fa_stack hpre (by omega)) (hH256 _ h)).trans (lp2.trans hA.rd.lp),
    by unfold capAt; rw [(o.hdr (pV m) (by simp)).1, hpv2.1]; exact hA.rd.pcap, h14⟩, ⟨?_, fun r s' h => ?_⟩⟩
  · rw [hlen3, hn3, doneL3 heq]
    simp only [List.length_cons, List.length_nil]
    unfold RoundPoly.lenM
    rw [hv, hsv2.2.2, hA.tr.slen]
    omega
  · refine hA.tr.cont r s' ?_
    rw [restG_eq hA.rd.gk]
    have hg0 : (psAt m st.data.dmem).ground = none := StackOpenHead.ground_none
      ((mapped_wr hpre bd (r := (psP m, 256)) (by simp [wrL])
        ((hpre.wMap (psP m, 280) (by simp)).1.mono (by simp))).mono (by simp)) hA.rd.mem.ground
    refine .send hg0 (.send hg0 ?_)
    have e : psAt m st3.data.dmem = ((psAt m d2.dmem).send (toV (c0 m g))).send (toV (c2 m g)) := psK
    rw [← hps2, ← e]
    exact h

/-- **The round's polynomial.** -/
theorem arpOk {k : Nat} (hp : Placed code k)
    (harp : Spec (Labels.label X86.Code.F.Add_round_poly.sym) RoundPoly.Pre RoundPoly.Post) : ArpOk k := by
  intro m g st hpre hA
  have bd := hA.rd.bd
  obtain ⟨hsp0, hhi, hb0, hr0, hs0, hsz0, hal0⟩ := geo hpre
  have hK : KS = 856 := rfl
  have hwf := e0_wf hpre bd (Host.addrOf (k + 167)).toBitVec
  have hm := e0_sb hpre bd (Host.addrOf (k + 167)).toBitVec
  ok_split w154_ok with k0 bx cx dx si di sp ra m160 m152 m144 m136 m128 m120 ww rg
  simp only [PSumWalks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at k0
  obtain ⟨hax, hbp, -, -, -, -, h12, h13, h14, h15⟩ := k0
  refine walk_then hp w154 hwf (by walk_ret) hA.pc hm ⟨fun st2 ⟨hm2, _, hpc2⟩ => ?_, trivial⟩
  have hf2 : SameOutside st.data.dmem st2.data.dmem (Scr m) :=
    (X86.Match.sameOutside_lim hm2 hwf ww (r := 0) rfl (r0_ok hpre bd).2 (by decide)).mono fun q ⟨p, hp, hq⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact scr_r0 hpre (.inl ⟨by decide, by decide⟩) hq
      · exact scr_r0 hpre (.inr ⟨by decide, by decide, by decide⟩) hq
  have hk2 : Kept st.data.dmem st2.data.dmem := hm2.kept hwf
  have hsp2 : rspOf st2.data = r0 m + BitVec.ofNat 64 8 := (hm2.regs .rsp _ sp).trans (eval_ptr rfl 8)
  have hps : (E0 m st (Host.addrOf (k + 167)).toBitVec).load 0 (72 + 16) 8 = psP m :=
    load0 hpre bd _ (v := psP m) (by simp [svWs, rWs]) (by decide)
  have hself : RoundPoly.selfOf st2.data = psP m := (reg_of hm2 di).trans hps
  have hxs : RoundPoly.xsP st2.data = B m + BitVec.ofNat 64 104 :=
    (reg_of hm2 si).trans ((eval_ptr rfl 120).trans (r0_add m 104))
  have hn3 : RoundPoly.nOf st2.data = 3 := by
    have h : reg st2.data .rdx = BitVec.ofNat 64 3 := reg_of hm2 dx
    unfold RoundPoly.nOf; rw [h]; rfl
  have heq : RoundPoly.eqOf st2.data = 0 := by
    have h : reg st2.data .rcx = BitVec.ofNat 64 0 := reg_of hm2 cx
    unfold RoundPoly.eqOf; rw [h]; rfl
  have hwd : ∀ o, o + 8 ≤ 232 → word st2.data.dmem (r0 m + BitVec.ofNat 64 o) =
      (loadSym w154.S0.mem 0 o 8).eval (E0 m st (Host.addrOf (k + 167)).toBitVec) :=
    fun o ho => Sym.Match.word hm2 hwf (r := 0) (sz := 232) (by rw [rg]; rfl) rfl ho
  have hx : ∀ o, RoundPoly.xsP st2.data + BitVec.ofNat 64 o = r0 m + BitVec.ofNat 64 (o + 120) := fun o => by
    rw [hxs, ← r0_add m 104, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have he0 : RoundPoly.elemAt st2.data 0 = [(c0 m g).1, (c0 m g).2] := by
    show [word st2.data.dmem (RoundPoly.xsP st2.data + BitVec.ofNat 64 0),
      word st2.data.dmem (RoundPoly.xsP st2.data + BitVec.ofNat 64 8)] = _
    rw [hx 0, hx 8, hwd 120 (by decide), hwd 128 (by decide), m120, m128]
    show [reg st.data .rbp, reg st.data .r13] = _
    rw [hA.rbp, hA.r13]
  have he2 : RoundPoly.elemAt st2.data 2 = [(c2 m g).1, (c2 m g).2] := by
    show [word st2.data.dmem (RoundPoly.xsP st2.data + BitVec.ofNat 64 32),
      word st2.data.dmem (RoundPoly.xsP st2.data + BitVec.ofNat 64 40)] = _
    rw [hx 32, hx 40, hwd 152 (by decide), hwd 160 (by decide), m152, m160]
    show [reg st.data .rax, reg st.data .rdx] = _
    rw [hA.rax, hA.rdx]
  refine call_leaf hpc2 harp (arpPre hpre hA hf2 hk2 hsp2 hm2.df hself hxs hn3 heq) fun st3 hpc3 hsp3 hq => .done _ ?_
  have hcs := hq.2.2.2.2.2.2.2.1
  obtain ⟨hrd, htr⟩ := arpAfter hpre hA hf2 hk2 hsp2 hm2.df hself hn3 heq he0 he2 hq
    (by rw [hsp3, hsp2, b_r0, BitVec.add_assoc]; rfl) ((hcs .r14 rfl).trans ((hm2.regs .r14 _ h14).trans hA.rd.r14))
  exact ⟨hpc3, hrd, htr, (hcs .rbx rfl).trans ((reg_of hm2 bx).trans hps)⟩

end

end

end X86.Pilot.PSumArp
