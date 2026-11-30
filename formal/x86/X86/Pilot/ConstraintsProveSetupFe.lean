module

public import X86.Pilot.ConstraintsProveSetupEq
import all X86.Pilot.ConstraintsProveWalksA
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`'s setup: `chi` (83 to 86)

Walk `w83`: `n` in RSI, the call to `vec![F128::ZERO; n]` (`from_elem`, the registry kept, `FromElemF128.PostLv`)
writing frame 584. After it (`C86`): `chi` at 584 (`n` zeros, its block owned), the owned blocks as the rounds list
them (`blks`), the rest as at 83.
-/

namespace X86.Pilot.ConstraintsProveSetupFe

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveKit X86.Pilot.ConstraintsProveSetupPre
open X86.Pilot.ConstraintsProveSetupEq
open X86.Pilot.ConstraintsProveWalksA X86.Code.F.Constraints_prove
open X86.Pilot.StackOpenDefs (at' PsBytes)

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **After `from_elem`** (86): `n` in RBX, the tables in R13, the `eq` table at 472, `chi` at 584, the owned blocks
the rounds' (`blks`). -/
structure C86 (k K : Nat) (m : MachineData) (tp : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 86)
  bd : Body K m st
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nOf m)
  r13 : reg st.data .r13 = tp
  ws : WordsAt st.data.dmem (G m) (wsE m)
  tabs : TabsAt m st.data.dmem tp ((airsOf m).map Tab.new) (fun _ => nOf m) fun _ => 0
  eqV : VecAt st.data.dmem (fa m 472) 16 ∧ vecV st.data.dmem (fa m 472) = eqTab ((zetaOf m).take (nOf m - 1))
  eqC : capAt st.data.dmem (fa m 472) = 2 ^ (nOf m - 1)
  chiV : VecAt st.data.dmem (fa m 584) 16 ∧ vecV st.data.dmem (fa m 584) = List.replicate (nOf m) 0
  hp : Heap K m st.data.dmem (blks m st.data.dmem tp)
  ps : psAt m st.data.dmem = s0 m

/-- **`chi`** (83 to 86). -/
theorem toC86 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc D m) {tp : BitVec 64}
    {st : MachineState} (h : C83 k K m tp st) : Eventually stepX (C86 k K m tp) st := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hB := h.bd
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  have h40 := n40 hpre
  let E := Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) (Host.addrOf (k + 86)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_32 m).symm
  have hm : Match E S83 st.data := by
    have h0 : Match E (init [832] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlign (r := 0) (k := 5) ?_
    rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
  ok_split w83_ok with cs1 _kp1 si1 di1 sp1 _ra1 ww1 _rg1
  refine walk_then hp w83 hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
  have hlim : [(0, 24, 32)].all (fun p => decide (p.2.2 ≤ 832)) = true := by decide
  have hf1 : SameOutside st.data.dmem d1.dmem (Xof m [(0, 24, 32)]) := frR hm1 hwf ww1 (r := 0) rfl (by decide)
  have hL1 : ∀ q, Xof m [(0, 24, 32)] q → Lo K m q := fun q hq => xof_lo hpre hlim hq
  have hlv1 : ∀ q, live d1.dmem q = live st.data.dmem q :=
    live_eq hf1 fun i hi hx => lo_reg hpre (hL1 _ hx) i hi rfl
  have hko1 : KeptOut m.dmem d1.dmem (PsBlocks m) := hB.ko.trans hk1
  have hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 24)
  have hsp1N : (rspOf d1).toNat = (G m).toNat - 8 := by rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
  have hdi1 : reg d1 .rdi = fa m 584 := (hm1.regs .rdi _ di1).trans ((eval_ptr rfl 616).trans (r0_add m 584))
  have hcs1 : ∀ q, calleeSaved q = true → d1.regs.get64 q = st.data.regs.get64 q := hm1.calleeSaved cs1
  have hsi1 : reg d1 .rsi = BitVec.ofNat 64 (nOf m) := (hm1.regs .rsi _ si1).trans h.rbx
  have hdf1 : d1.df = false := hm1.df.trans (hB.df.trans hpre.df)
  have hn1 : FromElemF128.nOf d1 = nOf m := by
    unfold FromElemF128.nOf; rw [hsi1, BitVec.toNat_ofNat]; omega
  have hout : FromElemF128.outOf d1 = fa m 584 := hdi1
  have hdL := hpre.dLo
  have hWn : (FromElemF128.W d1).toNat = (G m).toNat - 8 - (stack + 296) := by
    unfold FromElemF128.W; rw [toNat_below (by omega_only [hsp1N, gg, g1, g2, hdL]), hsp1N]
  have hf584 := fa_nat hpre (o := 584) (by decide)
  obtain ⟨wM, wN, wG, -⟩ := win hpre hko1 (b := FromElemF128.W d1) (n := stack + 304)
    (by omega_only [hWn, gw, gg, g1, g2, hdL]) (by omega_only [hWn, gg, g1, g2, hdL])
  have wN' := wN
  unfold NoWrap at wN'
  obtain ⟨oM, oN, oG, -⟩ := win hpre hko1 (b := fa m 584) (n := 24) (by omega_only [hf584, gw, gg, g1, g2])
    (by omega_only [hf584])
  have hP : FromElemF128.Pre d1 := by
    refine ⟨by omega_only [hsp1N, gg, g1, g2, hdL], by rw [hsp1N]; omega_only [gg, g1, g2, hdL], wM, wN, wG,
      by rw [hout]; exact oM, by rw [hout]; exact oN, ?_, by rw [hout]; exact oG, by rw [hn1]; omega_only [h40],
      hdf1⟩
    rw [hout]; unfold Apart; omega_only [hf584, hWn, gg, g1, g2, hdL]
  -- The words before the call.
  have hWs1 : WordsAt d1.dmem (G m) (wsE m) := wordsAt_miss hpre h.ws hf1 (os := [168, 280, 312, 616, 72, 608]) rfl
    (by decide)
  refine call_leaf (env := E) hpc1 hc.fe hP fun st2 hpc2 hsp2 hq => ?_
  have hlvC := FromElemF128.PostLv.lvC hq
  obtain ⟨hlen, hroom, hcapOk, hown, hzero, -, hf2, hsv⟩ := hq.1
  rw [hn1] at hroom hzero
  have hcapE : FromElemF128.capO d1 st2.data = capAt st2.data.dmem (fa m 584) := by
    unfold FromElemF128.capO; rw [hout]; rfl
  have hptrE : FromElemF128.ptrO d1 st2.data = ptrAt st2.data.dmem (fa m 584) := by
    unfold FromElemF128.ptrO; rw [hout]; rfl
  rw [hcapE] at hroom hcapOk hown hlvC
  rw [hptrE] at hown hzero hlvC
  replace hf2 : SameOutside d1.dmem st2.data.dmem (fun q => InRange (fa m 584) 24 q ∨ InRange base size q ∨
      InRange (FromElemF128.W d1) (stack + 296) q ∨ d1.dmem.get? q = none) := by rw [← hout]; exact hf2
  -- What the step writes: the walk's bytes, then the callee's.
  let X : BitVec 64 → Prop := fun q => Xof m [(0, 24, 32)] q ∨ (InRange (fa m 584) 24 q ∨ InRange base size q ∨
    InRange (FromElemF128.W d1) (stack + 296) q ∨ d1.dmem.get? q = none)
  have hf : SameOutside st.data.dmem st2.data.dmem X := hf1.trans hf2
  have hnone : ∀ q, d1.dmem.get? q = none → st.data.dmem.get? q = none := fun q hq => by
    rcases hs : st.data.dmem.get? q with _ | x
    · rfl
    · have := hk1 q (by rw [hs]; rfl); rw [hq] at this; exact absurd this (by simp)
  have hX : ∀ q, X q → CallX K m st.data.dmem q := by
    intro q hq
    rcases hq with hq | hq | hq | hq | hq
    · exact .inl (hL1 q hq)
    · rw [inRange_iff (by omega), hf584] at hq
      exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inl hq)
    · rw [inRange_iff (by omega_only [wN']), hWn] at hq
      obtain ⟨a, b⟩ := hq
      exact .inl ⟨by omega_only [a, gw, gg, g1, g2, hdL], by omega_only [b, gg, gs, g1, g2, hdL]⟩
    · exact .inr (.inr (hnone q hq))
  have hk : Kept st.data.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hlv : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hq => by
    have hq1 := hk1 q hq
    refine (hlvC q (fun hc0 he => ?_) hq1).trans (hlv1 q)
    have := (hown hc0).2.1.2.1 0 (Nat.mul_pos (Nat.pos_of_ne_zero hc0) (by decide))
    rw [add_ofNat_zero, ← he] at this
    rw [this] at hq1
    exact absurd hq1 (by simp)
  have hdf : st2.data.df = st.data.df := hsv.2.2.trans hm1.df
  have hsp : rspOf st2.data = G m := by
    rw [hsp2, hsp1, BitVec.add_assoc]
    exact r0_32 m
  have hcs : ∀ q, calleeSaved q = true → reg st2.data q = reg st.data q := fun q hq =>
    (hsv.1 q hq).trans (hcs1 q hq)
  have hbp : reg st2.data .rbp = SA m + 40#64 := (hcs .rbp rfl).trans hB.rbp
  have hps := ps_call hB hf hX
  -- The frame's words through the call: the setup's, and the `eq` table's header.
  have hX2 : ∀ q, (InRange (fa m 584) 24 q ∨ InRange base size q ∨ InRange (FromElemF128.W d1) (stack + 296) q ∨
      d1.dmem.get? q = none) → CallG K m d1.dmem q ∨ InRange (fa m 584) 24 q := by
    intro q hq
    rcases hq with hq | hq | hq | hq
    · exact .inr hq
    · exact .inl (.inr (.inl hq))
    · rw [inRange_iff (by omega_only [wN']), hWn] at hq
      obtain ⟨a, b⟩ := hq
      exact .inl (.inl ⟨by omega_only [a, gw, gg, g1, g2, hdL], by omega_only [b, gg, g1, g2, hdL]⟩)
    · exact .inl (.inr (.inr hq))
  have hws2 : WordsAt st2.data.dmem (G m) (wsE m) := by
    refine ws_callF hpre hB hk1 hWs1 hf2 (a := 584) (n := 24) (by decide) hX2 fun p hp => ?_
    simp only [wsE, ws0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | rfl | rfl | rfl) | rfl | rfl <;> simp
  have heqw : ∀ o, o ∈ [0, 8, 16] → word st2.data.dmem (fa m 472 + BitVec.ofNat 64 o) =
      word st.data.dmem (fa m 472 + BitVec.ofNat 64 o) := by
    intro o ho
    have hw0 : WordsAt st.data.dmem (G m) [(472 + o, word st.data.dmem (fa m 472 + BitVec.ofNat 64 o))] := by
      intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      show word st.data.dmem (G m + BitVec.ofNat 64 (472 + o)) = _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl
    have hw1 := wordsAt_miss hpre hw0 hf1 (os := [472 + o]) rfl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl <;> decide)
    have hw2 := ws_callF hpre hB hk1 hw1 hf2 (a := 584) (n := 24) (by decide) hX2 fun p hp => by
      rw [List.mem_singleton] at hp
      subst hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl <;> simp
    have := hw2 _ (List.mem_singleton_self _)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    exact this
  have hT : (tp, 72 * nA m) ∈ [blkR st.data.dmem (fa m 472) 16, (tp, 72 * nA m)] := by simp
  have hE : blkR st.data.dmem (fa m 472) 16 ∈ [blkR st.data.dmem (fa m 472) 16, (tp, 72 * nA m)] := by simp
  have h0 := heqw 0 (by simp)
  rw [add_ofNat_zero] at h0
  have hcapEq : capAt st2.data.dmem (fa m 472) = capAt st.data.dmem (fa m 472) := by unfold capAt; rw [h0]
  have hblkE : blkR st2.data.dmem (fa m 472) 16 = blkR st.data.dmem (fa m 472) 16 := by
    unfold blkR blkAt ptrAt
    rw [hcapEq, heqw 8 (by simp)]
  have hH0 := heap_call hB h.hp hf hX hk hlv
  have htabs := tabs_keep0 h.tabs (fun i hi => by rw [getD_new m hi]; rfl) (h.hp.map _ hT).2
    (keepB_call hpre h.hp hT hf hX)
  -- `chi`: `n` zeros, in a fresh block (none for a zero capacity).
  have hlenC : lenAt st2.data.dmem (fa m 584) = nOf m := by
    have e : FromElemF128.outOf d1 + BitVec.ofNat 64 16 = fa m 584 + BitVec.ofNat 64 16 := by rw [hout]
    unfold lenAt; rw [← e, hlen, hsi1, BitVec.toNat_ofNat]; omega
  have hchi : VecAt st2.data.dmem (fa m 584) 16 ∧ vecV st2.data.dmem (fa m 584) = List.replicate (nOf m) 0 := by
    refine ⟨⟨by rw [hlenC]; exact hroom, hcapOk, fun hc0 => ?_⟩, ?_⟩
    · obtain ⟨hnz, hF, hl⟩ := hown hc0
      refine ⟨hnz, hl, hF.2.2.1, hF.1, hF.2.2.2, ?_⟩
      exact apart_new (r := (ptrAt st2.data.dmem (fa m 584), capAt st2.data.dmem (fa m 584) * 16))
        (fun i hi _ => hF.2.1 i hi) hF.1 oM (Nat.mul_ne_zero hc0 (by decide)) (by decide)
    · unfold vecV elV
      rw [hlenC, List.eq_replicate_iff]
      refine ⟨by simp, fun b hb => ?_⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
      have ht := List.mem_range.mp ht
      obtain ⟨z0, z8⟩ := hzero t ht
      unfold word128
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, z8, z0]
      decide
  -- The owned blocks, as the rounds list them.
  have hstb : stBlks st2.data.dmem tp (nA m) = [] := stBlks_nil fun i hi => tab_none htabs hi
  have hHc : Heap K m st2.data.dmem (blkR st2.data.dmem (fa m 584) 16 ::
      [blkR st.data.dmem (fa m 472) 16, (tp, 72 * nA m)]) := by
    by_cases hc0 : capAt st2.data.dmem (fa m 584) = 0
    · have e : blkR st2.data.dmem (fa m 584) 16 = (ptrAt st2.data.dmem (fa m 584), 0) := by
        unfold blkR blkAt; simp only [hc0, ↓reduceIte]
      rw [e]
      exact heap_cons0 hH0 _
    · have e : blkR st2.data.dmem (fa m 584) 16 =
          (ptrAt st2.data.dmem (fa m 584), capAt st2.data.dmem (fa m 584) * 16) := by
        unfold blkR blkAt; simp only [hc0, ↓reduceIte]
      obtain ⟨-, hF, hl⟩ := hown hc0
      rw [e]
      exact heap_add hpre hB h.hp ⟨hF.1, fun i hi => hnone _ (hF.2.1 i hi), hF.2.2.1, hF.2.2.2⟩ hH0 hl hps
  refine .done _ ⟨hpc2, body_call hpre hB hf hX hk hlv hdf hsp hbp, (hcs .rbx rfl).trans h.rbx,
    (hcs .r13 rfl).trans h.r13, hws2, htabs, ?_, by rw [hcapEq]; exact h.eqC, hchi, ?_,
    (X86.Pilot.StackOpenPs.psOf_congr hps).trans h.ps⟩
  · refine vec_callK h.eqV hk hlv h0 ?_ ?_ (keepB_call hpre h.hp hE hf hX)
    · exact heqw 8 (by simp)
    · exact heqw 16 (by simp)
  · unfold blks
    rw [hstb, List.append_nil, hblkE]
    exact heap_perm hHc (List.reverse_perm _).symm

end

end

end X86.Pilot.ConstraintsProveSetupFe
