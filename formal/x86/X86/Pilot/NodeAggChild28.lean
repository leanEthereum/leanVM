module

public import X86.Pilot.NodeAggChild27
import all X86.Pilot.NodeAggWalksChild2
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the children's loop, 647 to 653

Walk `wC647`: `reserve(280, n)` (`At653C`, `resPre`), the sums' capacity at 336 to R15; back at 653: `L653` from
`R653` (`c647Ok`).
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- **`reserve`** (647 to 653). -/
theorem c647Ok : C647Ok F k K Kc D := by
  intro hp hc m hpre i st hA
  obtain ⟨hi0, L⟩ := hA.inv
  have hi : i < nCh m := by rw [nC_eq] at hi0; exact hi0
  have hB := hA.bd
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hal := hpre.al
  have hn16 := nch_le hpre
  have hwf := envB (k := k) hpre hB 653
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have hm : Match (EB k m st 653) D0 st.data := by match_with using [D0] [hrsp] [hr, hal, h1, h2]
  have ld := ldB (k := k) hpre hB 653
  ok_split wC647_ok with k0 si0 di0 sp0 r150 l24 ww0 rg0
  refine walk_then hp wC647 hwf ?_ hA.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  intro st1 hl
  have hm1 := hl.1
  have hpc1 := hl.2.2
  clear hl
  dsimp -failIfUnchanged only at hm1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 24, 32)]) :=
    frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_lim hpre hf1 (by decide)
  have hsp1 : rspOf st1.data = R0 m + BitVec.ofNat 64 24 := (reg_of hm1 sp0).trans (eval_ptr rfl 24)
  have n1024 : lenAt st.data.dmem (fa m 336) = 1024 := len336 L.sv L.n336
  have l280 : lenAt st.data.dmem (fa m 280) = (sumsOf ((cSumsM F m).take i)).length + 1024 := by
    have e := congrArg List.length L.z280
    simp only [vecV, elV, List.length_map, List.length_range, List.length_append, List.length_replicate] at e
    rw [e, n1024]
  have hsl := sumsOf_len L.sl
  have hC : At653C F m i st.data.dmem st1.data := ⟨hi, (reg_of hm1 di0).trans L.rbx,
    (reg_of hm1 si0).trans (L.r13.trans (by rw [n1024])), hsp1, hm1.df.trans (hB.df.trans hpre.df), hB.ko, hk1, hf1,
    hlv1, L.mem, L.vp, L.s280, L.s336, L.sep, by omega, by omega⟩
  refine call_leaf hpc1 hc.rs2 (hC.resPre hpre hc.kc) fun st2 hpc2 hsp2 hq => .done _ ?_
  have R := hC.r653_of hpre hc.kc hq
  have G := R.g
  have hsv := hq.2.2
  have kw : ∀ o, o + 8 ≤ 1376 → (o + 8 ≤ 280 ∨ 304 ≤ o) →
      word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho hb => G.kw hpre ho hb
  obtain ⟨N3, -, E336⟩ := G.s336k hpre
  have l3 : lenAt st2.data.dmem (fa m 336) = lenAt st.data.dmem (fa m 336) := lenAt_of_vecV E336
  have p336 : ptrAt st2.data.dmem (fa m 336) = ptrAt st.data.dmem (fa m 336) := by
    unfold PushKit.ptrAt; rw [fa_add]; exact kw (336 + 8) (by omega) (by omega)
  have hB2 : Body K m ⟨st2.data, st2.pc⟩ := body_newE hpre hB G.hf (sewX_body hpre hB.ko G.sfr G.hR)
    (fun q hq' => G.dk q (fun hx => by
        rw [in_blk (P := fun q => m.dmem.get? q = none) (newBlk_fr G.sfr) hx] at hq'
        exact absurd hq' (by decide)) (hB.ko q hq'))
    (hsv.2.2.trans hm1.df) (by rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, r0_g])
    fun q hq' => G.lvE q hq'
  refine ⟨hpc2, hB2, hi0, ⟨⟨⟨(hsv.1 .rbp rfl).trans ((reg_all hm1 k0 (q := .rbp) (by simp)).trans L.lw.rbp),
    (hsv.1 .r12 rfl).trans ((reg_all hm1 k0 (q := .r12) (by simp)).trans L.lw.r12), ?_,
    (kw 40 (by omega) (by omega)).trans L.lw.w40, (kw 56 (by omega) (by omega)).trans L.lw.w56,
    (kw 64 (by omega) (by omega)).trans L.lw.w64⟩,
    (hsv.1 .rbx rfl).trans ((reg_all hm1 k0 (q := .rbx) (by simp)).trans L.rbx),
    (hsv.1 .r13 rfl).trans ((reg_all hm1 k0 (q := .r13) (by simp)).trans (L.r13.trans (by rw [l3]))),
    (hsv.1 .r14 rfl).trans ((reg_all hm1 k0 (q := .r14) (by simp)).trans L.r14),
    (kw 16 (by omega) (by omega)).trans L.w16, (kw 24 (by omega) (by omega)).trans (L.w24.trans p336.symm),
    (G.mkw hpre).1, (G.vp2 hpre).1, R.s280 hpre, by rw [R.v280, L.z280, l3], N3, by rw [E336]; exact L.sv,
    G.sep2 hpre, L.n336, L.sl⟩, ?_, ?_⟩⟩
  · rw [kw 8 (by omega) (by omega), kw 312 (by omega) (by omega)]; exact L.lw.w8
  · refine (hsv.1 .r15 rfl).trans ((reg_of hm1 r150).trans ?_)
    show (EB k m st 653).load 0 368 8 = _
    rw [ld 336 368 rfl (by omega), kw 336 (by omega) (by omega)]
  · rw [R.len, l3, n1024]; exact R.room

end

end X86.Pilot.NodeAggChild
