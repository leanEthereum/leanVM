module

public import X86.Pilot.PSumNewKit
public import X86.Pilot.PSumFree
public meta import X86.Code.F.Sumcheck_product_sumcheck
public meta import X86.Sym

/-!
# `sumcheck::product_sumcheck`: the point's room (169 to 176)

`w169`: the challenge to RBX:R12, the point's length copy to R15; when it equals the capacity, `grow_one(&point)`
(`GrowNN.growOne_12`'s contract): the point's block moves (`afterNew` with `ol = [point]`), its elements copied.
-/

namespace X86.Pilot.PSumPush

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumChunk X86.Pilot.PSumStep X86.Pilot.PSumSmp X86.Pilot.PSumFreeKit X86.Pilot.PSumNewKit
  X86.Pilot.PSumWalks X86.Code.F.Sumcheck_product_sumcheck
open X86.Pilot.StackOpenDefs (psOf PSOk at')
open X86.Pilot.ADCallees (InAny blkR)

@[expose] public section

/-- `grow_one`'s new capacity, bounded both ways. -/
theorem ncap_b (c : Nat) : c + 1 ≤ ncap 16 c ∧ ncap 16 c ≤ 2 * c + 4 := by
  have h4 : GrowAmortized.minNZ 16 = 4 := by decide
  unfold ncap
  rw [h4]
  exact ⟨Nat.le_trans (Nat.le_max_right (2 * c) (c + 1)) (Nat.le_max_right 4 _),
    Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩⟩

section
variable [AllocModel] [XHost]

/-- The point's length is below `2 ^ 56`. -/
theorem len_lt {m : MachineData} (hpre : Pre m) {g : G} (hg : GOk m g) : g.pt.length < 2 ^ 56 := by
  have h := hg.fuel
  have ha := hpre.aLen
  have e : (aOf m).length = lenAt m.dmem (aV m) := vecP_len _ _
  omega

/-- The point's header as a number. -/
theorem pv_nat {m : MachineData} (hpre : Pre m) : (pV m).toNat = (rspOf m).toNat - 200 + 8 := fa_nat hpre (by decide)

/-- The point's header lies in the stack. -/
theorem pv_stack {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (pV m) 16 q) :
    InRange (Stack m).1 (Stack m).2 q := by
  obtain ⟨hsp, hhi, -, -, -, -, -⟩ := geo hpre
  have hk : KS = 856 := rfl
  rw [inRange_iff (by rw [pv_nat hpre]; omega), pv_nat hpre] at h
  rw [stack_iff hpre]
  omega

/-- **The point's room.** -/
theorem pushOk {k : Nat} (hp : Placed code k)
    (hg : Spec (Labels.label X86.Code.F.Grow_one_12.sym) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16)) : PushOk k := by
  intro m g c st hpre hA
  have bd := hA.rd.bd
  obtain ⟨hsp0, hhi, hb0, hr0, hs0, hsz0, hal0⟩ := geo hpre
  have hK : KS = 856 := rfl
  have hwf := e0_wf hpre bd (Host.addrOf (k + 176)).toBitVec
  have hm := e0_sb hpre bd (Host.addrOf (k + 176)).toBitVec
  ok_split w169_ok with k0 bx0 sp0 q0 f0 mem0 rg0 k1 bx1 di1 sp1 q1 f1 ra1 ww1 rg1
  simp only [PSumWalks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at k0 k1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h14⟩ := k0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h14'⟩ := k1
  have hlen : lenAt st.data.dmem (pV m) = g.pt.length := by rw [← vecP_len, hA.rd.ep]
  have hlt := len_lt hpre hA.rd.gk
  have hlp : (E0 m st (Host.addrOf (k + 176)).toBitVec).load 0 16 8 = BitVec.ofNat 64 g.pt.length :=
    (load0' hpre bd _ (o := 0) (by decide)).trans (by rw [BitVec.add_zero]; exact hA.rd.lp)
  have hcp : (E0 m st (Host.addrOf (k + 176)).toBitVec).load 0 24 8 = word st.data.dmem (pV m) :=
    load0' hpre bd _ (o := 8) (by decide)
  have hV := hA.rd.mem.vec (pV m) (by simp [vs0])
  have hle := hV.le
  have hcap : capAt st.data.dmem (pV m) = (word st.data.dmem (pV m)).toNat := rfl
  have hwl : (word st.data.dmem (pV m)).toNat < 2 ^ 64 := (word st.data.dmem (pV m)).isLt
  refine walk_then hp w169 hwf (by walk_ret) hA.pc hm ⟨fun st2 ⟨hm2, hc2, hpc2⟩ => .done _ ?_,
    fun st2 ⟨hm2, hc2, hpc2⟩ => ?_, trivial⟩
  · -- room
    have hd : st2.data.dmem = st.data.dmem := Match.dmem_eq hm2 hwf mem0
    have hne : g.pt.length ≠ capAt st.data.dmem (pV m) := by
      have h : (!CmpOp.apply .eq .W64 ((E0 m st (Host.addrOf (k + 176)).toBitVec).load 0 16 8)
          ((E0 m st (Host.addrOf (k + 176)).toBitVec).load 0 24 8)) = true := hc2.1
      rw [hlp, hcp] at h
      simp only [CmpOp.apply, low_W64, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
      intro he
      apply h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact he
    have hsp2 : rspOf st2.data = rspOf st.data :=
      (hm2.regs .rsp _ sp0).trans ((eval_ptr rfl 16).trans (b_r0 m).symm |>.trans bd.rsp.symm)
    have pc := hA.rd.pcap
    refine ⟨hpc2, bd.congr hd hsp2 hm2.df, hd ▸ hA.rd.mem, hA.rd.gk, hd ▸ hA.rd.ea, hd ▸ hA.rd.eb, hd ▸ hA.rd.ep,
      by rw [hd]; omega, by rw [hd]; omega, (hm2.regs .r14 _ h14).trans hA.rd.r14, hd ▸ hA.tr,
      (hm2.regs .rbx _ bx0).trans hA.rax, (hm2.regs .r12 _ q0).trans hA.rdx, (hm2.regs .r15 _ f0).trans hlp⟩
  · -- full: `grow_one`
    have heq : g.pt.length = capAt st.data.dmem (pV m) := by
      have h : (!CmpOp.apply .eq .W64 ((E0 m st (Host.addrOf (k + 176)).toBitVec).load 0 16 8)
          ((E0 m st (Host.addrOf (k + 176)).toBitVec).load 0 24 8)) = false := hc2.1
      rw [hlp, hcp] at h
      have h' : BitVec.ofNat 64 g.pt.length = word st.data.dmem (pV m) := by
        simpa [CmpOp.apply, low_W64] using h
      rw [hcap, ← h', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hf2 : SameOutside st.data.dmem st2.data.dmem (Blw m) :=
      (hm2.sameOutside_range hwf ww1 (r := 0) (sz := 232) (lo := 8) (hi := 16) rfl
        ((r0_ok hpre bd).2.mono (by decide)) (by simp [List.all_cons])).mono fun _ hq =>
        PSumFree.blw_r0 hpre (by decide) (by decide) hq
    have hk2 : Kept st.data.dmem st2.data.dmem := hm2.kept hwf
    have hsp2 : rspOf st2.data = r0 m + BitVec.ofNat 64 8 := (hm2.regs .rsp _ sp1).trans (eval_ptr rfl 8)
    have hs2 : (rspOf st2.data).toNat = (rspOf m).toNat - 208 := by
      rw [hsp2, toNat_add_ofNat _ _ (by omega), hr0]; omega
    have hdi2 : reg st2.data .rdi = pV m :=
      (reg_of hm2 di1).trans ((eval_ptr rfl 24).trans (r0_add m 8))
    obtain ⟨fr2, ko2, lv2, ws2, lp2⟩ := blwOut hpre bd hf2 hk2
    have hX := inStk_blw hpre
    have hmem2 : Mem m st2.data.dmem (vs0 m) := hA.rd.mem.keep0 hpre hX hf2 hk2 (hX.hdr hpre)
    have vk2 : ∀ v ∈ vs0 m, vecP st2.data.dmem v = vecP st.data.dmem v := fun v hv =>
      vecP_keep hf2 (hA.rd.mem.vec v hv) (hX.hdr hpre v hv) (hX.blk hpre hA.rd.mem hv)
    have hpv2 := hdr_keep hf2 (hX.hdr hpre (pV m) (by simp [vs0]))
    have hsv2 := hdr_keep hf2 (hX.hdr hpre (sV m) (by simp [vs0]))
    have hV2 := hmem2.vec (pV m) (by simp [vs0])
    have hc2' : capAt st2.data.dmem (pV m) = capAt st.data.dmem (pV m) := by unfold capAt; rw [hpv2.1]
    have hfull : lenAt st2.data.dmem (pV m) = capAt st2.data.dmem (pV m) := by
      rw [hpv2.2.2, hc2', hlen, heq]
    obtain ⟨n1, n2⟩ := ncap_b (capAt st2.data.dmem (pV m))
    have hfit : ncap 16 (capAt st2.data.dmem (pV m)) * 16 ≤ 2 ^ 63 - 8 := by omega
    -- `grow_one`'s precondition
    have hst2 : Mapped st2.data.dmem (Stack m).1 (Stack m).2 := (stack_ok hpre bd).1.of_kept hk2
    have hgw : (GrowOne.W st2.data).toNat = (rspOf m).toNat - 208 - (stack + 216) := by
      unfold GrowOne.W; rw [toNat_below (by omega), hs2]
    have hpv := pv_nat hpre (m := m)
    have hsG := hpre.sG
    unfold Apart at hsG
    rw [hs0, hsz0] at hsG
    have hR : capAt st2.data.dmem (pV m) ≠ 0 →
        blkR st2.data.dmem (pV m) 16 = (ptrAt st2.data.dmem (pV m), capAt st2.data.dmem (pV m) * 16) := fun h => by
      simp only [blkR, blkAt, h, ↓reduceIte]
    have hwN : NoWrap (GrowOne.W st2.data) (stack + 224) := by unfold NoWrap; rw [hgw]; omega
    have hvM : Mapped st2.data.dmem (pV m) 24 :=
      stack_part hpre hst2 (by rw [hpv, hs0]; omega) (by rw [hpv, hs0, hsz0]; omega)
    have hvN : NoWrap (pV m) 24 := by unfold NoWrap; rw [hpv]; omega
    have hvG : Apart (pV m) 24 base size := by unfold Apart; rw [hpv]; omega
    have hvW : Apart (pV m) 24 (GrowOne.W st2.data) (stack + 224) := by unfold Apart; rw [hpv, hgw]; omega
    have hP : GrowOne.PreNN 8 16 st2.data := by
      refine growPre hdi2 hV2 hfit (by omega) (by omega)
        (stack_part hpre hst2 (by rw [hgw, hs0]; omega) (by rw [hgw, hs0, hsz0]; omega)) hwN
        (by unfold Apart; rw [hgw]; omega) hvM hvN hvG hvW (fun h0 => ?_) (hm2.df.trans (bd.df.trans hpre.df))
      have h := (List.pairwise_append.mp hmem2.sep).2.2 (Stack m) (by simp [wrL]) _
        (List.mem_map_of_mem (show pV m ∈ vs0 m by simp [vs0]))
      rw [hR h0] at h
      have h' := h (by simp [Stack]) (by have := hV2.capOk; omega)
      simp only at h'
      unfold Apart at h' ⊢
      rw [hs0, hsz0] at h'
      rw [hgw]
      omega
    refine call_leaf hpc2 hg hP fun st3 hpc3 hsp3 hq => .done _ ?_
    obtain ⟨hV3, hcap3, hlen3, -, hM, hF, hSv⟩ := growPost (w := 2) hdi2 hV2 hfull hfit (by decide) rfl (by decide)
      hvM hvN hvG hvW hwN hq
    -- through the call
    have hpos : ncap 16 (capAt st2.data.dmem (pV m)) * 16 ≠ 0 := by omega
    have o : NewOut m (pV m, 16) st2.data.dmem st3.data.dmem [aV m, bV m, sV m]
        (ptrAt st3.data.dmem (pV m), ncap 16 (capAt st2.data.dmem (pV m)) * 16) := by
      refine afterNew (ol := [pV m]) hpre fr2 ko2 lv2 ws2 hmem2 (by simp [hd5, vs0]) (hF.mono fun q h => ?_)
        (fun q h => ⟨0, by decide, Stack m, rfl, pv_stack hpre h⟩) (fun o ho h => ?_) (fun v hv i hi h => ?_)
        (fun q _ h1 h2 => ?_) (fun q hq hs => hSv.2.1 q (fun h => hq ⟨_, List.mem_singleton_self _, h⟩) hs)
        (fun i hi ho => hM.2.2.2.2.2.2.1 i hi fun h => ho ⟨_, List.mem_singleton_self _, h⟩)
        (fun _ => ⟨hM.2.1, hM.2.2.2.1⟩)
      · rcases h with h | h | h | h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl ⟨_, List.mem_singleton_self _, h⟩))
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr (.inl h))))
        · refine .inl ?_
          have hw : (W KS m).toNat = (rspOf m).toNat - (stack + KS) := hs0
          rw [Blw, inRange_iff (by rw [hw]; omega), hw]
          rw [inRange_iff (by rw [hgw]; omega), hgw] at h
          omega
      · rw [inRange_iff (hvN.mono (show 16 ≤ 24 by decide)), fa_nat hpre (by omega), hpv] at h
        omega
      · have hs := pv_stack hpre h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact wrT_out hpre (r := (aV m, 24)) (by simp [wrT]) hi hs
        · exact wrT_out hpre (r := (bV m, 24)) (by simp [wrT]) hi hs
        · rw [sV, at_add] at hs; exact ps_out hpre (by omega) hs
      · refine hM.2.2.2.2.2.2.2.2.2.2 q (fun h0 he => h1 ⟨_, List.mem_singleton_self _, ?_⟩) (h2 hpos)
        rw [he]
        have := inRange_add (n := blkAt st2.data.dmem (pV m) 16) (blk_nw hV2) (i := 0) (by omega)
        rwa [BitVec.add_zero] at this
    have psK := o.psKeep hpre fr2 (fun i hi h => ps_out hpre hi (pv_stack hpre h)) (by simp)
      (hmem2.vec (sV m) (by simp [vs0]))
    have hb3 : blkR st3.data.dmem (pV m) 16 =
        (ptrAt st3.data.dmem (pV m), ncap 16 (capAt st2.data.dmem (pV m)) * 16) := by
      have : capAt st3.data.dmem (pV m) ≠ 0 := by omega
      simp only [blkR, blkAt, this, ↓reduceIte]
      rw [hcap3]
    have mem3 : Mem m st3.data.dmem ([aV m, bV m, sV m] ++ [pV m]) :=
      memNew o hV3 hb3 ⟨(o.vec (sV m) (by simp)).1, o.mkv⟩ (psK.2.1.trans hmem2.ground)
        (by rw [psK.2.2]; exact hmem2.n4)
    have hcs := hSv.1
    refine ⟨hpc3, ⟨by rw [hsp3, hsp2, b_r0, BitVec.add_assoc]; rfl, o.ws, hSv.2.2.trans (hm2.df.trans bd.df), o.fr,
      o.ko, o.lv⟩, mem3, hA.rd.gk, ((o.vec _ (by simp)).2.1.trans (vk2 _ (by simp [vs0]))).trans hA.rd.ea,
      ((o.vec _ (by simp)).2.1.trans (vk2 _ (by simp [vs0]))).trans hA.rd.eb, ?_, by omega, by omega,
      (hcs .r14 rfl).trans ((hm2.regs .r14 _ h14').trans hA.rd.r14), ⟨?_, fun r s' h => hA.tr.cont r s' ?_⟩,
      (hcs .rbx rfl).trans ((hm2.regs .rbx _ bx1).trans hA.rax),
      (hcs .r12 rfl).trans ((hm2.regs .r12 _ q1).trans hA.rdx), (hcs .r15 rfl).trans ((hm2.regs .r15 _ f1).trans hlp)⟩
    · refine Eq.trans ?_ ((vk2 _ (by simp [vs0])).trans hA.rd.ep)
      show elP st3.data.dmem (ptrAt st3.data.dmem (pV m)) (lenAt st3.data.dmem (pV m)) =
        elP st2.data.dmem (ptrAt st2.data.dmem (pV m)) (lenAt st2.data.dmem (pV m))
      rw [hlen3]
      refine elP_moved fun i hi => hM.2.2.2.2.2.1 i ?_
      have hc0 : capAt st2.data.dmem (pV m) ≠ 0 := by omega
      simp only [blkAt, hc0, ↓reduceIte]
      have : 16 * lenAt st2.data.dmem (pV m) ≤ capAt st2.data.dmem (pV m) * 16 := by omega
      have : capAt st2.data.dmem (pV m) * 16 ≤ ncap 16 (capAt st2.data.dmem (pV m)) * 16 :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · rw [(o.hdr _ (by simp)).2.2, hsv2.2.2]; exact hA.tr.slen
    · rw [← psAt_keep' hpre hX bd.fr fr2 hA.rd.mem (by simp [vs0]) hf2, ← psK.1]; exact h

end

end

end X86.Pilot.PSumPush
