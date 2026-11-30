module

public import X86.Pilot.NodeAggChild16
import all X86.Pilot.NodeAggWalksChild2
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the children's loop, 616 to 631

Walk `wC616`: the empty claim `{0, 8, 0, 0, 0}` to slot `2 i` (40 bytes at `ptr + 80 i`), `2 i + 1` to 272; the claims'
`grow_one` refuted (`2 i + 1 ≠ 2 n`). At 631: `A631`, the memory against 595's.
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- The claims' slots of child `i` (80 bytes). -/
def cP (m : MachineData) (d : DataMem) (i : Nat) : BitVec 64 := ptrAt d (fa m 256) + BitVec.ofNat 64 (80 * i)

omit [XHost] [AllocModel] in
theorem cP_eq (m : MachineData) (d : DataMem) (i : Nat) : cSlot m d i 0 = cP m d i := rfl

/-- **At 631**: 616's registers but `fa 280` in RBX and `2 i + 1` in R14; against 595's memory `d0`: also 272 and the
claims' slot `2 i` (the empty claim) changed. -/
structure A631 (K : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  bd : Body K m st
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (80 * i)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (lenAt d0 (fa m 336))
  rbx : st.data.regs.get64 .rbx = fa m 280
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (2 * i + 1)
  hf : SameOutside d0 st.data.dmem
    (fun q => InLim m [(0, 240, 248), (0, 304, 312)] q ∨ InRange (stP m d0 i) 32 q ∨ InRange (cP m d0 i) 40 q)
  hk : Kept d0 st.data.dmem
  lv : ∀ q, live st.data.dmem q = live d0 q
  w208 : word st.data.dmem (fa m 208) = BitVec.ofNat 64 (i + 1)
  sP : ∀ j < 4, word st.data.dmem (stP m d0 i + BitVec.ofNat 64 (8 * j)) =
    word d0 (fa m 928 + BitVec.ofNat 64 (8 * j))
  sE : WordsAt st.data.dmem (cP m d0 i) [(0, 0), (8, 8), (16, 0), (24, 0), (32, 0)]

/-- **616 to 631.** -/
theorem from616 (hp : Placed code k) (hpre : Pre K Kc F m) {i : Nat} {st0 st : MachineState}
    (hA0 : At k K m 595 (I595 F m i) st0) (hA : A616 K m i st0.data.dmem st) (hpc : st.pc = Host.addrOf (k + 616))
    {Q : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 631) → A631 K m i st0.data.dmem st2 →
      Eventually stepX Q st2) : Eventually stepX Q st := by
  obtain ⟨hi0, L⟩ := hA0.inv
  have hi : i < nCh m := by rw [nC_eq] at hi0; exact hi0
  have hB := hA.bd
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hal := hpre.al
  have hn16 := nch_le hpre
  have hV := L.vs.vp
  have hR := r0_map hpre hB.ko
  have cb := hV.cblk (by omega)
  have pb := hV.pblk (by omega)
  have cn := cb.nw
  unfold NoWrap at cn
  have aS : Apart (cP m st0.data.dmem i) 40 (R0 m) 1424 :=
    slot_r0 hpre cb (a := 80 * i) (s := 40) (by omega) (by omega)
  unfold Apart at aS
  have hS : Mapped st.data.dmem (cP m st0.data.dmem i) 40 ∧ NoWrap (cP m st0.data.dmem i) 40 :=
    ⟨mapped_sub (cb.map.of_kept hA.hk) (by omega), nw_sub cb.nw (by omega)⟩
  have hcn : (cP m st0.data.dmem i).toNat = (ptrAt st0.data.dmem (fa m 256)).toNat + 80 * i :=
    toNat_add_ofNat _ _ (by omega)
  let E := Env.ofMachine st.data [(R0 m, 1424), (cP m st0.data.dmem i, 40)] (fun _ => 0)
    (Host.addrOf (k + 631)).toBitVec
  have hwf : E.WF := by env_with [hR, hS] [h1, h2, h3, hw, hr, h8, aS, hcn, cn, hi]
  have ldE : ∀ (o x : Nat), x = o + 32 → o + 40 ≤ 1424 → E.load 0 x 8 = word st.data.dmem (fa m o) :=
    fun o x hx ho => by rw [load_eq (r := 0) rfl hR.1 (by omega), hx, r0_fa]
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have haxE : E.regs .rax = ptrAt st0.data.dmem (fa m 256) := hA.rax
  have hbpE : E.regs .rbp = BitVec.ofNat 64 (80 * i) := hA.rbp
  have hbxE : E.regs .rbx = BitVec.ofNat 64 (2 * i) := hA.rbx
  have hm : Match E C616 st.data := by
    match_with using [C616] [hrsp, haxE, hbpE, addBB, cP] [hr, hal, h1, h2]
  -- The frame bytes outside 208 are 595's.
  have kf : ∀ o, o < 1376 → (o < 208 ∨ 216 ≤ o) → st.data.dmem.get? (fa m o) = st0.data.dmem.get? (fa m o) :=
    fun o ho h => hA.hf _ fun hx => by
      have hq := fa_nat hpre (o := o) (by omega)
      rcases hx with ⟨p, hp', a, b⟩ | hx
      · simp only [List.mem_singleton] at hp'
        subst hp'
        dsimp only at a b
        omega
      · have := fr_some hpre (Kept.refl _) ho
        have hin : InRange (ptrAt st0.data.dmem (fa m 192)) (32 * nCh m) (fa m o) := by
          have e := inR_nat pb.nw (a := 32 * i) (s := 32) (by omega) hx
          rw [inRange_iff pb.nw]; omega
        rw [in_blk (P := fun q => m.dmem.get? q = none) pb.fr hin] at this
        exact absurd this (by decide)
  have kw : ∀ o, o + 8 ≤ 1376 → (o + 8 ≤ 208 ∨ 216 ≤ o) → word st.data.dmem (fa m o) = word st0.data.dmem (fa m o) :=
    fun o ho h => word_congr fun j hj => by rw [fa_add]; exact kf _ (by omega) (by omega)
  have hc256 : (word st.data.dmem (fa m 256)).toNat = 2 * nCh m := by
    rw [kw 256 (by omega) (by omega)]; exact hV.ccap
  ok_split wC616_ok with k0 bx0 cx0 sp0 r140 l304 e0 e8 e16 e24 e32 ww0 rg0
  refine walk_then hp wC616 hwf ?_ hpc hm ?_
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
  rotate_left
  · exfalso
    leaf_only hc2 [hbxE, ldE 256 288 rfl (by omega)] [hc256, hi, hn16]
  have hf2 : SameOutside st.data.dmem st2.data.dmem
      (fun q => InLim m [(0, 304, 312)] q ∨ InRange (cP m st0.data.dmem i) 40 q) :=
    (hm2.sameOutside_within hwf ww0).mono fun q ⟨pr, hpr, b, sz, hb, a1, a2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact .inl ⟨_, List.mem_singleton_self _, a1, a2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at a1 a2
        exact .inr ((inRange_iff hS.2).mpr ⟨by omega, by omega⟩)
  have hk2 : Kept st.data.dmem st2.data.dmem := hm2.kept hwf
  have inC : ∀ q, InRange (cP m st0.data.dmem i) 40 q → InRange (ptrAt st0.data.dmem (fa m 256)) (80 * nCh m) q :=
    fun q hq => by rw [inRange_iff hS.2, hcn] at hq; rw [inRange_iff cb.nw]; omega
  have hlv2 : ∀ q, live st2.data.dmem q = live st.data.dmem q := live_eq hf2 fun j hj hx => by
    rcases hx with hx | hx
    · exact win_reg hpre (by have := (inLim_le (lo := 304) (hi := 312) (by decide) hx).1; omega)
        (by have := (inLim_le (lo := 304) (hi := 312) (by decide) hx).2; omega) j hj rfl
    · exact ap_out cb.ag cb.nw AllocModel.base_nw (inC _ hx) (inR AllocModel.base_nw hj)
  have hsp2 : rspOf st2.data = G m := (reg_of hm2 sp0).trans ((eval_ptr rfl 32).trans (r0_g m))
  have hB2 : Body K m ⟨st2.data, st2.pc⟩ := body_new hpre hB hf2 (fun q hq => by
      rcases hq with hq | hq
      · have := inLim_le (lo := 304) (hi := 312) (by decide) hq
        exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inr (in_blk (P := fun q => m.dmem.get? q = none) cb.fr (inC q hq)))) hk2 hm2.df hsp2
    fun q _ => hlv2 q
  -- What 616's facts keep: 208 and the statement's slot (in the statements' block, apart from the claims').
  have hPC := sep_pc (L.sep : VSepX _ _ _ _ _ _ _).1
  have nS : ∀ q, InRange (stP m st0.data.dmem i) 32 q →
      ¬(InLim m [(0, 304, 312)] q ∨ InRange (cP m st0.data.dmem i) 40 q) :=
    fun q hq hx => by
      have e := inR_nat pb.nw (a := 32 * i) (s := 32) (by omega) hq
      have hin : InRange (ptrAt st0.data.dmem (fa m 192)) (32 * nCh m) q := by rw [inRange_iff pb.nw]; omega
      rcases hx with hx | hx
      · have := lim_some hpre (lim := [(0, 304, 312)]) (by decide) hx
        rw [in_blk (P := fun q => m.dmem.get? q = none) pb.fr hin] at this
        exact absurd this (by decide)
      · exact ap_out (hPC (by omega) (by omega)) pb.nw cb.nw hin (inC _ hx)
  have hsn : ∀ j < 4, NoWrap (stP m st0.data.dmem i) 32 := fun _ _ => nw_sub pb.nw (by omega)
  have sP : ∀ j < 4, word st2.data.dmem (stP m st0.data.dmem i + BitVec.ofNat 64 (8 * j)) =
      word st0.data.dmem (fa m 928 + BitVec.ofNat 64 (8 * j)) := fun j hj =>
    (hf2.word fun t ht => nS _ (by rw [add3]; exact inR (hsn j hj) (by omega))).trans (hA.sP j hj)
  have w208 : word st2.data.dmem (fa m 208) = BitVec.ofNat 64 (i + 1) := by
    refine (hf2.word fun t ht hx => ?_).trans hA.w208
    rw [fa_add] at hx
    have hq := fa_nat hpre (o := 208 + t) (by omega)
    rcases hx with ⟨p, hp', a, b⟩ | hx
    · simp only [List.mem_singleton] at hp'
      subst hp'
      dsimp only at a b
      omega
    · have := fr_some hpre (Kept.refl _) (o := 208 + t) (by omega)
      rw [in_blk (P := fun q => m.dmem.get? q = none) cb.fr (inC _ hx)] at this
      exact absurd this (by decide)
  have ws : ∀ (x : Nat) (s : Sym), x + 8 ≤ 40 → loadSym wC616.S0.mem 1 x 8 = s →
      word st2.data.dmem (cP m st0.data.dmem i + BitVec.ofNat 64 x) = s.eval E := fun x s hx e => by
    rw [hm2.word hwf (r := 1) (sz' := 40) (by rw [rg0]; rfl) rfl hx, e]
  have sE : WordsAt st2.data.dmem (cP m st0.data.dmem i) [(0, 0), (8, 8), (16, 0), (24, 0), (32, 0)] := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ws 0 _ (by omega) e0
    · exact ws 8 _ (by omega) e8
    · exact ws 16 _ (by omega) e16
    · exact ws 24 _ (by omega) e24
    · exact ws 32 _ (by omega) e32
  refine cont st2 hpc2 ⟨hB2, ?_, ?_, ?_, ?_, ?_, (hA.hf.trans hf2).mono fun q h => by
      rcases h with (h | h) | (h | h)
      · exact .inl (by obtain ⟨p, hp', a, b⟩ := h; exact ⟨p, by simp at hp' ⊢; exact .inl hp', a, b⟩)
      · exact .inr (.inl h)
      · exact .inl (by obtain ⟨p, hp', a, b⟩ := h; exact ⟨p, by simp at hp' ⊢; exact .inr hp', a, b⟩)
      · exact .inr (.inr h), hA.hk.trans hk2, fun q => (hlv2 q).trans (hA.lv q), w208, sP, sE⟩
  · exact (reg_all hm2 k0 (q := .rbp) (by simp)).trans hA.rbp
  · exact (reg_all hm2 k0 (q := .r12) (by simp)).trans hA.r12
  · exact (reg_all hm2 k0 (q := .r13) (by simp)).trans hA.r13
  · exact (reg_of hm2 bx0).trans ((eval_ptr rfl 312).trans (r0_fa m 280))
  · rw [reg_of hm2 r140]
    show BinOp.apply .add .W64 (E.regs .rbx) (BitVec.ofNat 64 1) = _
    rw [hbxE, addBB, ← BitVec.ofNat_add]

end

end X86.Pilot.NodeAggChild
