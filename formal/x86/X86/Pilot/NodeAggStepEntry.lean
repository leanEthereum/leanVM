module

public import X86.Pilot.NodeAggKit
public import X86.Pilot.NodeAggWalks
import all X86.Pilot.NodeAggWalks
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`'s entry (0 to 56)

Walk `w0`: the pushes, the rate's check (refuted by `ok_rate`) and the count's (by `ok_count`), the points' loop set
up: the count's multiples, the table's length and its `tzcnt` (`vars`, from `Pre.pow2`), at 56 with no child checked.
-/

namespace X86.Pilot.NodeAggStepEntry

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel]

/-- **The entry** (0 to 56). -/
theorem entryOk {F : Fns} {k K Kc D : Nat} : EntryOk F k K Kc D := by
  intro hp _ m hpre
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hR := r0_map hpre (Kept.refl m.dmem)
  obtain ⟨oa1, oa2⟩ := out_ap hpre
  have hGm := hpre.roMap (gP m, 160) (by simp [roL])
  dsimp only at hGm
  obtain ⟨ga1, ga2, ga3⟩ := ro_ap hpre (r := (gP m, 160)) (by simp [roL]) (by simp)
  have hon := hpre.oMap.2
  have hgn := hGm.2
  have hal := hpre.al
  dsimp only at ga1 ga2 ga3
  unfold Apart at oa1 oa2 ga1 ga2 ga3
  unfold NoWrap at hon hgn
  let E := Env.ofMachine m [(R0 m, 1424), (outOf m, 32), (gP m, 128)] (fun _ => 0) (Host.addrOf (k + 56)).toBitVec
  have hwf : E.WF := by
    env_with [hR, ⟨hpre.oMap.1.mono (by decide), hpre.oMap.2.mono (by decide)⟩,
      ⟨hGm.1.mono (by decide), hGm.2.mono (by decide)⟩] [h1, h2, h3, hw, hr, h8, oa1, oa2, ga1, ga2, ga3, hon, hgn]
  have hrsp : m.regs.get64 .rsp = R0 m + BitVec.ofNat 64 1400 := rsp_r0 hpre
  have hm : Match E S0 m := by match_with using [S0] [hrsp, outOf, gP] [hr, hal, h1, h2]
  have hL : E.load 0 1408 8 = BitVec.ofNat 64 (rate m) := by
    have e : R0 m + BitVec.ofNat 64 1408 = rspOf m + 8#64 := by
      rw [rsp_r0 hpre, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [load_eq (r := 0) rfl hR.1 (by decide), e]
    unfold rate
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
  have hrt := rate_ok hpre
  have hrt1 := hrt.1
  have hrt2 := hrt.2
  have hn16 : (m.regs.get64 .rcx).toNat ≤ 16 := nch_le hpre
  ok_split w0_ok with a0 k1 ax1 cx1 di1 sp1 r81 r91 r101 r111 r131 r141 r151 l88 s0 s8 s16 s24 s32 s40 ww1 rg1
    b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19
  walk_open hp w0 hwf rfl hm [hL] [hrt1, hrt2, hn16] as st1 hm1 hc1 hpc1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside m.dmem st1.data.dmem (InLim m [(0, 88, 96), (0, 1352, 1400)]) :=
    frR hm1 hwf ww1 (r := 0) rfl (by decide)
  have hw1 : ∀ o, o + 8 ≤ 1424 → word st1.data.dmem (R0 m + BitVec.ofNat 64 o) = (loadSym w0.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz' := 1424) (by rw [rg1]; rfl) rfl ho
  have hlt : nCh m < 17 := Nat.lt_succ_of_le (nch_le hpre)
  have hrc : E.regs .rcx = BitVec.ofNat 64 (nCh m) := rcx_eq m
  have hgl : ∀ o, o + 8 ≤ 128 → E.load 2 o 8 = word m.dmem (gP m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 2) rfl (hGm.1.mono (by decide)) ho
  have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp1).trans ((eval_ptr rfl 32).trans (r0_g m))
  refine .done _ ⟨hpc1, body_entry hpre hf1 (fun q h => ?_) (fun p hp h48 => ?_) hk1 hm1.df hsp1,
    by rw [nC_eq]; omega, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
  · have := inLim_le (lo := 88) (hi := 1400) (by decide) h
    omega
  · simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at h48 ⊢
    · rw [sa_r0 hpre, hw1 _ (by decide), s0]; rfl
    · rw [sa_r0 hpre, hw1 _ (by decide), s8]; rfl
    · rw [sa_r0 hpre, hw1 _ (by decide), s16]; rfl
    · rw [sa_r0 hpre, hw1 _ (by decide), s24]; rfl
    · rw [sa_r0 hpre, hw1 _ (by decide), s32]; rfl
    · rw [sa_r0 hpre, hw1 _ (by decide), s40]; rfl
    · exact absurd h48 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reg_of hm1 ax1, Nat.sub_zero]
    simp only [Sym.eval]
    rw [hrc, (shl5 _ hlt).1, (shl5 _ hlt).2]
  · rw [reg_of hm1 cx1]
    show m.regs.get64 .rdx = chP m + BitVec.ofNat 64 (160 * 0)
    rw [Nat.mul_zero, BitVec.add_zero]
    rfl
  · rw [reg_all hm1 k1 (q := .rdx) (by simp)]; rfl
  · rw [reg_all hm1 k1 (q := .rsi) (by simp)]; rfl
  · rw [reg_of hm1 di1]; exact hgl 120 (by decide)
  · rw [reg_of hm1 r81]; rfl
  · rw [reg_of hm1 r91]; exact hgl 112 (by decide)
  · rw [reg_of hm1 r101]
    show UnOp.apply .tzcnt .W64 (E.load 2 120 8) = _
    rw [hgl 120 (by decide)]
    exact tz_vars hpre
  · rw [reg_of hm1 r111]
    show BinOp.apply .shl .W64 (E.regs .rcx) (BitVec.ofNat 64 5) = _
    rw [hrc, (shl5 _ hlt).1]
  · rw [reg_of hm1 r131]; rfl
  · rw [reg_of hm1 r141]; rfl
  · rw [reg_of hm1 r151]; rfl
  · rw [← r0_fa m 56, hw1 _ (by decide), l88]
    simp only [Sym.eval]
    rw [hrc, (shl5 _ hlt).1, (shl5 _ hlt).2]
  · exfalso
    leaf_only hc1 [hL, Bool.or_eq_false_iff] [hrt1, hrt2, hn16]

end

end X86.Pilot.NodeAggStepEntry
