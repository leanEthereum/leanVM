module

public import X86.Pilot.NodeAggChild23
import all X86.Pilot.NodeAggWalksChild2
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the children's loop, 631 to 647 with sums

Walk `wC631`'s call leaf: the carried claim to slot `2 i + 1`, the claims' block to 72, `2 i + 2` to 272 (as
`from631`), then `spec_extend_with(280, n, 0)` (`At647C`, `sewPre`), back at 647: `L647` from `S647` (`fin647`).
`c631nzOk` closes `C631NZOk`.
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

omit [XHost] [AllocModel] in
/-- The carried claim's sums have 1024 elements. -/
theorem len336 {i : Nat} {d : DataMem} (hs : (cSumsM F m)[i]? = some (vecV d (fa m 336)))
    (hn : ((cSumsM F m).getD i []).length = 1024) : lenAt d (fa m 336) = 1024 := by
  rw [List.getD_eq_getElem?_getD, hs, Option.getD_some] at hn
  simpa [vecV, elV] using hn

/-- **631 to 647, with sums.** -/
theorem c631nzOk : C631NZOk F k K Kc D := by
  intro hp hc m hpre i st0 st hA0 hA hpc h0
  obtain ⟨hi0, L⟩ := hA0.inv
  have hi : i < nCh m := by rw [nC_eq] at hi0; exact hi0
  have hB0 := hA0.bd
  have hB := hA.bd
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hal := hpre.al
  have hn16 := nch_le hpre
  have hV := L.vs.vp
  have hR := r0_map hpre hB.ko
  have cb := hV.cblk (by omega)
  have cn := cb.nw
  unfold NoWrap at cn
  have hk0 : Kept m.dmem st0.data.dmem := hB0.ko
  have hS0 := outMK631 hpre L.mem hk0 hi hV L.sep
  have n1024 : lenAt st0.data.dmem (fa m 336) = 1024 := len336 L.sv L.n336
  have hfA : SameOutside st0.data.dmem st.data.dmem (X631 m st0.data.dmem i) := hA.hf.mono fun q h => by
    rcases h with ⟨p, hp', a, b⟩ | h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      refine .inl ⟨p, ?_, a, b⟩
      rcases hp' with rfl | rfl <;> simp [lim631]
    · exact .inr (.inl h)
    · exact .inr (.inr (by rw [cP_eq]; unfold InRange at h ⊢; omega))
  have kwA : ∀ o, o + 8 ≤ 1376 → (∀ t < 8, ¬B631 (o + t)) →
      word st.data.dmem (fa m o) = word st0.data.dmem (fa m o) :=
    fun o ho h => fwordN hpre hk0 hS0 hfA ho h
  have aS : Apart (cP m st0.data.dmem i) 80 (R0 m) 1424 :=
    slot_r0 hpre cb (a := 80 * i) (s := 80) (by omega) (by omega)
  unfold Apart at aS
  have hS : Mapped st.data.dmem (cP m st0.data.dmem i) 80 ∧ NoWrap (cP m st0.data.dmem i) 80 :=
    ⟨mapped_sub (cb.map.of_kept hA.hk) (by omega), nw_sub cb.nw (by omega)⟩
  have hcn : (cP m st0.data.dmem i).toNat = (ptrAt st0.data.dmem (fa m 256)).toNat + 80 * i :=
    toNat_add_ofNat _ _ (by omega)
  let E := Env.ofMachine st.data [(R0 m, 1424), (cP m st0.data.dmem i, 80)] (fun _ => 0)
    (Host.addrOf (k + 647)).toBitVec
  have hwf : E.WF := by env_with [hR, hS] [h1, h2, h3, hw, hr, h8, aS, hcn, cn, hi]
  have ldE : ∀ (o x : Nat), x = o + 32 → o + 40 ≤ 1424 → E.load 0 x 8 = word st.data.dmem (fa m o) :=
    fun o x hx ho => by rw [load_eq (r := 0) rfl hR.1 (by omega), hx, r0_fa]
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have hbpE : E.regs .rbp = BitVec.ofNat 64 (80 * i) := hA.rbp
  have x264 : E.load 0 296 8 = ptrAt st0.data.dmem (fa m 256) := by
    rw [ldE 264 296 rfl (by omega), kwA 264 (by omega) (fun t _ => by unfold B631; omega)]
    unfold PushKit.ptrAt; rw [fa_add]
  have hm : Match E C631 st.data := by
    match_with using [C631] [hrsp, hbpE, x264, addBB, cP] [hr, hal, h1, h2]
  have h13 : E.regs .r13 = BitVec.ofNat 64 1024 := by rw [show E.regs .r13 = _ from hA.r13, n1024]
  ok_split wC631_ok with k0 sp0 w0 ww0 k1 sp1 dx1 si1 di1 l24 w1 ww1
  refine walk_then hp wC631 hwf ?_ hpc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  repeat' apply And.intro
  all_goals
    intro st2 hl
    have hm2 := hl.1
    have hc2 := hl.2.1
    have hpc2 := hl.2.2
    clear hl
    dsimp -failIfUnchanged only at hm2 hc2 hpc2
  · exfalso
    have c : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .r13) (E.regs .r13)) (BitVec.ofNat 64 0) =
      true := hc2.1
    rw [h13] at c
    exact absurd c (by decide)
  -- The call leaf: the walk's change.
  unfold w631W at w1
  ok_split w1 with l304 l104 c40 c48 c56 c64 c72 ax0 cx0 r140 rg0
  have pb := hV.pblk (by omega)
  have hPC := sep_pc (L.sep : VSepX _ _ _ _ _ _ _).1
  have hf2 : SameOutside st.data.dmem st2.data.dmem (fun q => InLim m [(0, 24, 32), (0, 104, 112), (0, 304, 312)] q ∨
      ((cP m st0.data.dmem i).toNat + 40 ≤ q.toNat ∧ q.toNat < (cP m st0.data.dmem i).toNat + 80)) :=
    (hm2.sameOutside_within hwf ww1).mono fun q ⟨pr, hpr, b, sz, hb, a1, a2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact .inl ⟨(0, 24, 32), by simp, a1, a2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact .inl ⟨(0, 104, 112), by simp, a1, a2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact .inl ⟨(0, 304, 312), by simp, a1, a2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact .inr ⟨a1, a2⟩
  have inC : ∀ q, (cP m st0.data.dmem i).toNat + 40 ≤ q.toNat → q.toNat < (cP m st0.data.dmem i).toNat + 80 →
      InRange (ptrAt st0.data.dmem (fa m 256)) (80 * nCh m) q := fun q a b => by
    rw [inRange_iff cb.nw]; omega
  have hfX : SameOutside st0.data.dmem st2.data.dmem (X631 m st0.data.dmem i) :=
    (hfA.trans hf2).mono fun q h => by
      rcases h with h | ⟨p, hp', a, b⟩ | ⟨a, b⟩
      · exact h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        refine .inl ⟨p, ?_, a, b⟩
        rcases hp' with rfl | rfl | rfl <;> simp [lim631]
      · exact .inr (.inr (by rw [cP_eq]; exact (inRange_iff hS.2).mpr ⟨by omega, by omega⟩))
  have hk2 : Kept st.data.dmem st2.data.dmem := hm2.kept hwf
  have hlv2 : ∀ q, live st2.data.dmem q = live st0.data.dmem q := live_eq hfX (x631_reg hpre hi hV)
  -- What the walk keeps.
  have nF : ∀ o, o < 1376 → (o < 72 ∨ (80 ≤ o ∧ o < 272) ∨ 280 ≤ o) →
      ¬(InLim m [(0, 24, 32), (0, 104, 112), (0, 304, 312)] (fa m o) ∨
        ((cP m st0.data.dmem i).toNat + 40 ≤ (fa m o).toNat ∧
          (fa m o).toNat < (cP m st0.data.dmem i).toNat + 80)) :=
    fun o ho h hx => by
    have hq := fa_nat hpre (o := o) (by omega)
    rcases hx with ⟨p, hp', a, b⟩ | ⟨a, b⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl <;> (dsimp only at a b; omega)
    · have := fr_some hpre (Kept.refl _) ho
      rw [in_blk (P := fun q => m.dmem.get? q = none) cb.fr (inC _ a b)] at this
      exact absurd this (by decide)
  have w208 : word st2.data.dmem (fa m 208) = BitVec.ofNat 64 (i + 1) :=
    (hf2.word fun t ht => by rw [fa_add]; exact nF _ (by omega) (by omega)).trans hA.w208
  have sP : ∀ j < 4, word st2.data.dmem (stP m st0.data.dmem i + BitVec.ofNat 64 (8 * j)) =
      word st0.data.dmem (fa m 928 + BitVec.ofNat 64 (8 * j)) := fun j hj => by
    refine (hf2.word fun t ht hx => ?_).trans (hA.sP j hj)
    rw [add3] at hx
    have e : (stP m st0.data.dmem i + BitVec.ofNat 64 (8 * j + t)).toNat =
        (ptrAt st0.data.dmem (fa m 192)).toNat + 32 * i + (8 * j + t) := by
      have pn := pb.nw; unfold NoWrap at pn
      unfold stP; rw [add3, toNat_add_ofNat _ _ (by omega_only [pn, hi, hj, ht])]; omega
    have hin : InRange (ptrAt st0.data.dmem (fa m 192)) (32 * nCh m) (stP m st0.data.dmem i +
        BitVec.ofNat 64 (8 * j + t)) := by rw [inRange_iff pb.nw, e]; omega
    rcases hx with hx | ⟨a, b⟩
    · have := lim_some hpre (lim := [(0, 24, 32), (0, 104, 112), (0, 304, 312)]) (by decide) hx
      rw [in_blk (P := fun q => m.dmem.get? q = none) pb.fr hin] at this
      exact absurd this (by decide)
    · exact ap_out (hPC (by omega) (by omega)) pb.nw cb.nw hin (inC _ a b)
  have sE : WordsAt st2.data.dmem (cP m st0.data.dmem i) [(0, 0), (8, 8), (16, 0), (24, 0), (32, 0)] := by
    intro p hp
    have h32 : p.1 ≤ 32 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
    refine (hf2.word fun t ht hx => ?_).trans (hA.sE p hp)
    rw [add3] at hx
    have e : (cP m st0.data.dmem i + BitVec.ofNat 64 (p.1 + t)).toNat = (cP m st0.data.dmem i).toNat + (p.1 + t) :=
      toNat_add_ofNat _ _ (by omega)
    rcases hx with hx | ⟨a, b⟩
    · have := lim_some hpre (lim := [(0, 24, 32), (0, 104, 112), (0, 304, 312)]) (by decide) hx
      rw [in_blk (P := fun q => m.dmem.get? q = none) cb.fr (by rw [inRange_iff cb.nw, e]; omega)] at this
      exact absurd this (by decide)
    · omega
  -- What it writes.
  have wr : ∀ (x : Nat) (s : Sym), x + 8 ≤ 1424 → loadSym wC631.S1.mem 0 x 8 = s →
      word st2.data.dmem (R0 m + BitVec.ofNat 64 x) = s.eval E := fun x s hx e => by
    rw [hm2.word hwf (r := 0) (sz' := 1424) (by rw [rg0]; rfl) rfl hx, e]
  have ws : ∀ (x : Nat) (s : Sym), x + 8 ≤ 80 → loadSym wC631.S1.mem 1 x 8 = s →
      word st2.data.dmem (cP m st0.data.dmem i + BitVec.ofNat 64 x) = s.eval E := fun x s hx e => by
    rw [hm2.word hwf (r := 1) (sz' := 80) (by rw [rg0]; rfl) rfl hx, e]
  have w272 : word st2.data.dmem (fa m 272) = BitVec.ofNat 64 (2 * i + 2) := by
    rw [← r0_fa m 272, show 272 + 32 = 304 from rfl, wr 304 _ (by omega) l304]
    show BinOp.apply .add .W64 (E.regs .r14) (BitVec.ofNat 64 1) = _
    rw [show E.regs .r14 = _ from hA.r14, addBB, ← BitVec.ofNat_add]
  have w72 : word st2.data.dmem (fa m 72) = ptrAt st0.data.dmem (fa m 256) := by
    rw [← r0_fa m 72, show 72 + 32 = 104 from rfl, wr 104 _ (by omega) l104]
    exact x264
  have sC : ∀ j < 5, word st2.data.dmem (cSlot m st0.data.dmem i 40 + BitVec.ofNat 64 (8 * j)) =
      word st0.data.dmem (fa m 384 + BitVec.ofNat 64 (8 * j)) := fun j hj => by
    have ea : cSlot m st0.data.dmem i 40 + BitVec.ofNat 64 (8 * j) =
        cP m st0.data.dmem i + BitVec.ofNat 64 (40 + 8 * j) := by
      unfold cSlot cP; rw [add3, add3, show 80 * i + 40 + 8 * j = 80 * i + (40 + 8 * j) by omega]
    rw [ea, fa_add, ← kwA (384 + 8 * j) (by omega) (fun t _ => by unfold B631; omega)]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · exact (ws 40 _ (by omega) c40).trans (ldE 384 416 rfl (by omega))
    · exact (ws 48 _ (by omega) c48).trans (ldE 392 424 rfl (by omega))
    · exact (ws 56 _ (by omega) c56).trans (ldE 400 432 rfl (by omega))
    · exact (ws 64 _ (by omega) c64).trans (ldE 408 440 rfl (by omega))
    · exact (ws 72 _ (by omega) c72).trans (ldE 416 448 rfl (by omega))
  have M := fin631 hpre ⟨hi, hk0, L.mem, L.vs, L.sep, L.s336, L.sv, L.c384, L.st, hfX, hA.hk.trans hk2, hlv2, w208,
    w272, w72, sP, sE, sC⟩
  have kw2 : ∀ o, o + 8 ≤ 1376 → (∀ t < 8, ¬B631 (o + t)) →
      word st2.data.dmem (fa m o) = word st0.data.dmem (fa m o) :=
    fun o ho h => fwordN hpre hk0 hS0 hfX ho h
  have l336 : lenAt st2.data.dmem (fa m 336) = lenAt st0.data.dmem (fa m 336) := by
    unfold lenAt; rw [fa_add, show 336 + 16 = 352 from rfl, kw2 352 (by omega) (fun t _ => by unfold B631; omega)]
  have l280 : lenAt st2.data.dmem (fa m 280) ≤ 2048 * i := by
    have e := congrArg List.length M.sc
    simp only [vecV, elV, List.length_map, List.length_range] at e
    rw [e]; exact sumsOf_len L.vs.sl
  -- The call.
  have hC : At647C F m i st2.data := ⟨hi, (reg_of hm2 di1).trans hA.rbx,
    (reg_of hm2 si1).trans (hA.r13.trans (by rw [l336])), reg_of hm2 dx1, (reg_of hm2 sp1).trans (eval_ptr rfl 24),
    hm2.df.trans (hB.df.trans hpre.df), hk0.trans (hA.hk.trans hk2), M, by rw [l336, n1024]; decide,
    by rw [l336, n1024]; omega⟩
  refine call_leaf hpc2 hc.sew (hC.sewPre hpre hc.kc) fun st3 hpc3 hsp3 hq => .done _ ?_
  have S := hC.s647_of hpre hc.kc hq
  have M7 := fin647 hpre S
  have hsv := hq.1.2.2.2.2
  have kw3 : ∀ o, o + 8 ≤ 1376 →
      (o + 8 ≤ 72 ∨ (80 ≤ o ∧ o + 8 ≤ 208) ∨ (216 ≤ o ∧ o + 8 ≤ 272) ∨ 304 ≤ o) →
      word st3.data.dmem (fa m o) = word st0.data.dmem (fa m o) := fun o ho hb =>
    (S.g.kw hpre ho (by omega)).trans (kw2 o ho fun t _ => by unfold B631; omega)
  obtain ⟨-, -, E336⟩ := S.g.s336k hpre
  have l3 : lenAt st3.data.dmem (fa m 336) = lenAt st2.data.dmem (fa m 336) := lenAt_of_vecV E336
  have p336 : ptrAt st3.data.dmem (fa m 336) = ptrAt st0.data.dmem (fa m 336) := by
    unfold PushKit.ptrAt; rw [fa_add, show 336 + 8 = 344 from rfl, kw3 344 (by omega) (by omega)]
  have hB3 : Body K m ⟨st3.data, st3.pc⟩ := body_newE hpre hB0 (hfX.trans S.hf)
    (fun q h => h.elim (x631_body hpre hi hV q) (sewX_body hpre hC.hk M.sfr S.g.hR q))
    (fun q hq' => S.dk q (fun hx => by
        rw [in_blk (P := fun q => m.dmem.get? q = none) (newBlk_fr M.sfr) hx] at hq'
        exact absurd hq' (by decide)) (hC.hk q hq'))
    (hsv.2.2.trans (hm2.df.trans (hB.df.trans hB0.df.symm)))
    (by rw [hsp3, hC.sp, BitVec.add_assoc, ← BitVec.ofNat_add, r0_g])
    fun q hq' => (S.g.lvE q hq').trans (hlv2 q)
  refine ⟨hpc3, hB3, hi0, ⟨⟨(hsv.1 .rbp rfl).trans ((reg_all hm2 k1 (q := .rbp) (by simp)).trans hA.rbp),
    (hsv.1 .r12 rfl).trans ((reg_all hm2 k1 (q := .r12) (by simp)).trans hA.r12), ?_,
    (kw3 40 (by omega) (by omega)).trans L.lw.w40, (kw3 56 (by omega) (by omega)).trans L.lw.w56,
    (kw3 64 (by omega) (by omega)).trans L.lw.w64⟩,
    (hsv.1 .rbx rfl).trans ((reg_all hm2 k1 (q := .rbx) (by simp)).trans hA.rbx),
    (hsv.1 .r13 rfl).trans ((reg_all hm2 k1 (q := .r13) (by simp)).trans (hA.r13.trans (by rw [l3, l336]))),
    (hsv.1 .r14 rfl).trans ?_, (kw3 16 (by omega) (by omega)).trans L.w16,
    (kw3 24 (by omega) (by omega)).trans (L.w24.trans p336.symm), M7.mem, M7.vp, M7.s280,
    by rw [M7.z280, l3], M7.s336, M7.v336, M7.sep, L.n336, L.vs.sl⟩⟩
  · rw [kw3 8 (by omega) (by omega), kw3 312 (by omega) (by omega)]; exact L.lw.w8
  · refine (reg_of hm2 r140).trans ?_
    show BinOp.apply .add .W64 (E.regs .r14) (BitVec.ofNat 64 1) = _
    rw [show E.regs .r14 = _ from hA.r14, addBB, ← BitVec.ofNat_add]

end

end X86.Pilot.NodeAggChild
