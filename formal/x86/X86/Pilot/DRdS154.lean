module

public import X86.Pilot.DRdS154d
import all X86.Pilot.DRdWalks
public meta import X86.Code.F.Deferred_round
public meta import X86.Sym

/-!
# `round`: the messages pushed and `reserve(0)` (154 to 167)

The walk stores `g1`, `g_inf` at the slot (`16 len` into the messages' block) and the length plus two, then calls
`reserve(messages, 0)` (`rs2_pre`, `rs2_post`).
-/

namespace X86.Pilot.DRd.F1

open X86 X86.Sym

@[expose] public section

theorem addShl (p w : BitVec 64) :
    BinOp.apply .add .W64 p (BinOp.apply .shl .W64 w (BitVec.ofNat 64 4)) = p + BitVec.ofNat 64 (16 * w.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
  rw [Nat.mul_comm]

end

end X86.Pilot.DRd.F1

namespace X86.Pilot.DRd

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)
open X86.Pilot.DRdWalks X86.Code.F.Deferred_round
open X86.Pilot.DRd.F1

@[expose] public section

section
variable [XHost] [AllocModel] {K : Nat}

/-- **154 to 167**: the messages' two words and length, `reserve(0)`. -/
theorem s154 {k : Nat} (hp : Placed code k) (hcl : Calls) : S154 k K := by
  intro m st hpre hA
  have hG : HdrG K := fun m h => h.hG
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨hb, hbn, hroom, hlt, hs⟩ := slotG hpre hA
  have hL := hA.h2.lay
  have hW := hpre.rd.stk.wNw
  have hn := ms_nw hpre
  have hWm : Mapped st.data.dmem (W K m) (stack + K + 8) := (hL.fx (W K m, stack + K + 8) (by simp [Fx])).1
  have hsm : Mapped st.data.dmem (msOf m) 24 := (hL.fx (msOf m, 24) (by simp [Fx])).1
  have hbm : Mapped st.data.dmem (ptrAt st.data.dmem (msOf m)) (capAt st.data.dmem (msOf m) * 16) := by
    have := (hL.map (blkR st.data.dmem (msOf m) 16) (by simp)).1
    rw [hb] at this
    exact this
  unfold NoWrap at hW hn
  obtain ⟨hBm, hBn⟩ := part_ok hWm (by unfold NoWrap; omega) (Kept.refl _) (b := B m) (n := 160) (by omega)
    (by omega)
  obtain ⟨hSlm, hSln⟩ := part_ok hbm (by unfold NoWrap; omega) (Kept.refl _) (b := slot m st.data.dmem) (n := 32)
    (by omega) (by omega)
  have a15 := layAp hL (i := 1) (j := 5) (by decide) rfl rfl (by simp) (by simp)
  have a510 := layAp hL (i := 5) (j := 10) (by decide) rfl rfl (by simp) (by rw [hb]; simp only; omega)
  have a110 := layAp hL (i := 1) (j := 10) (by decide) rfl rfl (by simp) (by rw [hb]; simp only; omega)
  rw [hb] at a510 a110
  simp only at a15 a510 a110
  unfold Apart at a15 a510 a110
  unfold NoWrap at hBn hSln
  let E := Env.ofMachine st.data [(B m, 160), (msOf m, 24), (slot m st.data.dmem, 32)] (fun _ => 0)
    (Host.addrOf (k + 167)).toBitVec
  have hwf : E.WF := by env_auto
  have hl8 : E.load 1 8 8 = ptrAt st.data.dmem (msOf m) := load_eq rfl hsm (by decide)
  have hl16 : E.load 1 16 8 = word st.data.dmem (msOf m + BitVec.ofNat 64 16) := load_eq rfl hsm (by decide)
  have hm : Match E DRdWalks.S154 st.data := by
    have h0 : Match E (init [160, 24, 32] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hA.h2.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial
        trivial
    refine ((h0.withAlign ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := B m) (n := 160) rfl]
      have := hpre.rd.al
      omega
    · show reg st.data .rbp = E.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := msOf m) (n := 24) rfl, hA.rbp]; simp
    · show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .shl .W64 (E.load 1 16 8) (BitVec.ofNat 64 4)) =
        E.base 2 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := slot m st.data.dmem) (n := 32) rfl, hl8, hl16, addShl]
      simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
      rfl
  ok_split w154_ok with hcs k1 ax1 cx1 dx1 si1 di1 sp1 ra1 m16 m24 m16b m8 m0 ww1 rg1
  walk_leaves hp w154 hwf hA.pc hm []
  have hsw : ∀ o, o + 8 ≤ 32 → ∀ r : Reg64, loadSym w154.S0.mem 2 o 8 = .reg r →
      word st'.data.dmem (slot m st.data.dmem + BitVec.ofNat 64 o) = reg st.data r := fun o ho r e => by
    have := hm'.word hwf (r := 2) (o := o) (by rw [rg1]; rfl) rfl ho
    rw [e] at this
    exact this
  have hR : R2 K m st.data st'.data := by
    refine ⟨(reg_of hm' sp1).trans (eval_ptr rfl 8), (reg_of hm' di1).trans hA.rbp, reg_of hm' si1, ?_,
      hm'.kept hwf, hm'.df, fun r hr => reg_cs hm' hcs hr, ?_, ?_, ?_, ?_, ?_⟩
    · refine (hm'.sameOutside_within hwf ww1).mono fun q hq => ?_
      obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      all_goals simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb
      all_goals obtain ⟨rfl, rfl⟩ := hb
      all_goals dsimp only at h1 h2
      · right; right; omega
      · left
        rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
        omega
      · right; left
        rw [inRange_iff (by omega)]
        omega
    · have := hm'.word hwf (r := 1) (o := 16) (by rw [rg1]; rfl) rfl (by decide)
      rw [m16] at this
      rw [this]
      show (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (E.load 1 16 8)).toNat = _
      rw [hl16]
      have hl : (word st.data.dmem (msOf m + BitVec.ofNat 64 16)).toNat = lenAt st.data.dmem (msOf m) := rfl
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat, hl]
      omega
    · have := hsw 0 (by decide) .r15 m0
      rw [BitVec.add_zero] at this
      exact this.trans hA.msgr.r15
    · exact (hsw 8 (by decide) .rbx m8).trans hA.msgr.rbx
    · exact (hsw 16 (by decide) .r14 m16b).trans hA.msgr.r14
    · exact (hsw 24 (by decide) .r12 m24).trans hA.msgr.r12
  exact call_leaf (env := E) hpc' hcl.rs (rs2_pre hG hpre hA hR) fun st2 hpc2 hsp2 hq =>
    .done _ (rs2_post hpre hA hR hq hpc2 hsp2)

end

end

end X86.Pilot.DRd
