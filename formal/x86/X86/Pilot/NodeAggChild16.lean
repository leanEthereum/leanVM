module

public import X86.Pilot.NodeAggChildFin
import all X86.Pilot.NodeAggWalksChild2
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the children's loop, 595 to 616

Walk `wC595`: the statements' length (`i`) to RBX; their `grow_one` refuted (`i < n`, the capacity). Walk `wC600`:
the statement (928's 32 bytes) to slot `i`, `i + 1` to 208; the claims' `grow_one` refuted (`2 i < 2 n`). At 616:
`A616`, the memory against 595's.
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- **At 616**: the registers the turn keeps, `2 i` in RBX, the claims' block in RAX; against 595's memory `d0`: only
208 (`i + 1`) and the statements' slot `i` (the statement) changed. -/
structure A616 (K : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  bd : Body K m st
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (80 * i)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (lenAt d0 (fa m 336))
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (2 * i)
  rax : st.data.regs.get64 .rax = ptrAt d0 (fa m 256)
  hf : SameOutside d0 st.data.dmem (fun q => InLim m [(0, 240, 248)] q ∨ InRange (stP m d0 i) 32 q)
  hk : Kept d0 st.data.dmem
  lv : ∀ q, live st.data.dmem q = live d0 q
  w208 : word st.data.dmem (fa m 208) = BitVec.ofNat 64 (i + 1)
  sP : ∀ j < 4, word st.data.dmem (stP m d0 i + BitVec.ofNat 64 (8 * j)) =
    word d0 (fa m 928 + BitVec.ofNat 64 (8 * j))

/-- A slot inside a block new since the entry is apart from the frame. -/
theorem slot_r0 (hpre : Pre K Kc F m) {d : DataMem} {p : BitVec 64} {N a s : Nat} (hb : Blk m d p N)
    (h : a + s ≤ N) (hs : 0 < s) : Apart (p + BitVec.ofNat 64 a) s (R0 m) 1424 :=
  apart_fresh (fun j hj => by rw [add3]; exact hb.fr _ (by omega)) (r0_map hpre (Kept.refl _)).1
    (nw_sub hb.nw h) hs (by omega)

/-- **595 to 616.** -/
theorem from595 (hp : Placed code k) (hpre : Pre K Kc F m) {i : Nat} {st : MachineState}
    (hA : At k K m 595 (I595 F m i) st) {Q : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 616) → A616 K m i st.data.dmem st2 →
      Eventually stepX Q st2) : Eventually stepX Q st := by
  obtain ⟨hi0, L⟩ := hA.inv
  have hi : i < nCh m := by rw [nC_eq] at hi0; exact hi0
  have hB := hA.bd
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hal := hpre.al
  have hn16 := nch_le hpre
  have hwf := envB (k := k) hpre hB 600
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have hm : Match (EB k m st 600) D0 st.data := by match_with using [D0] [hrsp] [hr, hal, h1, h2]
  have ld := ldB (k := k) hpre hB 600
  have hV := L.vs.vp
  have hpl : (word st.data.dmem (fa m 208)).toNat = i := by
    have := hV.plen; unfold lenAt at this; rwa [fa_add] at this
  have hpc0 : (word st.data.dmem (fa m 192)).toNat = nCh m := hV.pcap
  ok_split wC595_ok with k0 bx0 sp0 ww0 rg0
  refine walk_then hp wC595 hwf ?_ hA.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  repeat' apply And.intro
  all_goals
    intro st1 hl
    have hm1 := hl.1
    have hc1 := hl.2.1
    have hpc1 := hl.2.2
    clear hl
    dsimp -failIfUnchanged only at hm1 hc1 hpc1
  rotate_left
  · exfalso
    leaf_only hc1 [ld 208 240 rfl (by omega), ld 192 224 rfl (by omega)] [hpl, hpc0, hi, hn16]
  -- At 600.
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m []) := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp0).trans ((eval_ptr rfl 32).trans (r0_g m))
  have hB1 : Body K m ⟨st1.data, st1.pc⟩ := body_r0 hpre hB hf1 (by decide) hk1 hm1.df hsp1
  have e1 : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q => hf1 q fun ⟨_, h, _⟩ => by simp at h
  have kw1 : ∀ o, word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o => word_congr fun j _ => e1 _
  have hbx1 : st1.data.regs.get64 .rbx = BitVec.ofNat 64 i := by
    rw [reg_of hm1 bx0]
    show (EB k m st 600).load 0 240 8 = _
    rw [ld 208 240 rfl (by omega), ← hpl, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hR1 := r0_map hpre hB1.ko
  have pb := hV.pblk (by omega)
  have pn := pb.nw
  unfold NoWrap at pn
  have aS : Apart (stP m st.data.dmem i) 32 (R0 m) 1424 := slot_r0 hpre pb (a := 32 * i) (s := 32) (by omega)
    (by omega)
  unfold Apart at aS
  have hS1 : Mapped st1.data.dmem (stP m st.data.dmem i) 32 ∧ NoWrap (stP m st.data.dmem i) 32 :=
    ⟨mapped_sub (pb.map.of_kept hk1) (by omega), nw_sub pb.nw (by omega)⟩
  have hsn : (stP m st.data.dmem i).toNat = (ptrAt st.data.dmem (fa m 192)).toNat + 32 * i :=
    toNat_add_ofNat _ _ (by omega)
  let E := Env.ofMachine st1.data [(R0 m, 1424), (stP m st.data.dmem i, 32)] (fun _ => 0)
    (Host.addrOf (k + 615)).toBitVec
  have hwf1 : E.WF := by env_with [hR1, hS1] [h1, h2, h3, hw, hr, h8, aS, hsn, pn, hi]
  have ldE : ∀ (o x : Nat), x = o + 32 → o + 40 ≤ 1424 → E.load 0 x 8 = word st1.data.dmem (fa m o) :=
    fun o x hx ho => by rw [load_eq (r := 0) rfl hR1.1 (by omega), hx, r0_fa]
  have hrsp1 : st1.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hsp1.trans (r0_g m).symm
  have hbxE : E.regs .rbx = BitVec.ofNat 64 i := hbx1
  have x200 : E.load 0 232 8 = ptrAt st.data.dmem (fa m 192) := by
    rw [ldE 200 232 rfl (by omega), kw1]; unfold PushKit.ptrAt; rw [fa_add]
  have hmE : Match E C600 st1.data := by
    match_with using [C600] [hrsp1, hbxE, x200, (shl5 i (by omega)).1, addBB, stP] [hr, hal, h1, h2]
  have hc64 : (word st1.data.dmem (fa m 64)).toNat = 2 * i := by
    rw [kw1, L.lw.w64, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hc256 : (word st1.data.dmem (fa m 256)).toNat = 2 * nCh m := by rw [kw1]; exact hV.ccap
  ok_split wC600_ok with k2 ax2 bx2 cx2 sp2 l240 s0 s8 s16 s24 ww2 rg2
  refine walk_then hp wC600 hwf1 ?_ hpc1 hmE ?_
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
    leaf_only hc2 [ldE 64 96 rfl (by omega), ldE 256 288 rfl (by omega)] [hc64, hc256, hi, hn16]
  -- At 616.
  have hf2 : SameOutside st1.data.dmem st2.data.dmem
      (fun q => InLim m [(0, 240, 248)] q ∨ InRange (stP m st.data.dmem i) 32 q) :=
    (hm2.sameOutside_within hwf1 ww2).mono fun q ⟨pr, hpr, b, sz, hb, a1, a2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact .inl ⟨_, List.mem_singleton_self _, a1, a2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at a1 a2
        exact .inr ((inRange_iff hS1.2).mpr ⟨by omega, by omega⟩)
  have hk2 : Kept st1.data.dmem st2.data.dmem := hm2.kept hwf1
  have hlv2 : ∀ q, live st2.data.dmem q = live st1.data.dmem q := live_eq hf2 fun j hj hx => by
    rcases hx with hx | hx
    · exact win_reg hpre (by have := (inLim_le (lo := 240) (hi := 248) (by decide) hx).1; omega)
        (by have := (inLim_le (lo := 240) (hi := 248) (by decide) hx).2; omega) j hj rfl
    · have hin : InRange (ptrAt st.data.dmem (fa m 192)) (32 * nCh m) (base + BitVec.ofNat 64 j) := by
        rw [inRange_iff hS1.2, hsn] at hx; rw [inRange_iff pb.nw]; omega
      exact ap_out pb.ag pb.nw AllocModel.base_nw hin (inR AllocModel.base_nw hj)
  have hsp2 : rspOf st2.data = G m := (reg_of hm2 sp2).trans ((eval_ptr rfl 32).trans (r0_g m))
  have hB2 : Body K m ⟨st2.data, st2.pc⟩ := body_new hpre hB1 hf2 (fun q hq => by
      rcases hq with hq | hq
      · have := inLim_le (lo := 240) (hi := 248) (by decide) hq
        exact .inl ⟨by omega, by omega⟩
      · refine .inr (.inr ?_)
        rw [inRange_iff hS1.2, hsn] at hq
        have hin : InRange (ptrAt st.data.dmem (fa m 192)) (32 * nCh m) q := by rw [inRange_iff pb.nw]; omega
        exact in_blk (P := fun q => m.dmem.get? q = none) pb.fr hin) hk2 hm2.df hsp2
    fun q _ => hlv2 q
  have wr : ∀ (x : Nat) (s : Sym), x + 8 ≤ 1424 → loadSym wC600.S0.mem 0 x 8 = s →
      word st2.data.dmem (R0 m + BitVec.ofNat 64 x) = s.eval E := fun x s hx e => by
    rw [hm2.word hwf1 (r := 0) (sz' := 1424) (by rw [rg2]; rfl) rfl hx, e]
  have ws : ∀ (x : Nat) (s : Sym), x + 8 ≤ 32 → loadSym wC600.S0.mem 1 x 8 = s →
      word st2.data.dmem (stP m st.data.dmem i + BitVec.ofNat 64 x) = s.eval E := fun x s hx e => by
    rw [hm2.word hwf1 (r := 1) (sz' := 32) (by rw [rg2]; rfl) rfl hx, e]
  have w208 : word st2.data.dmem (fa m 208) = BitVec.ofNat 64 (i + 1) := by
    rw [← r0_fa m 208, show 208 + 32 = 240 from rfl, wr 240 _ (by omega) l240]
    show BinOp.apply .add .W64 (E.regs .rbx) (BitVec.ofNat 64 1) = _
    rw [hbxE, addBB, BitVec.ofNat_add]
  have sP : ∀ j < 4, word st2.data.dmem (stP m st.data.dmem i + BitVec.ofNat 64 (8 * j)) =
      word st.data.dmem (fa m 928 + BitVec.ofNat 64 (8 * j)) := fun j hj => by
    rw [fa_add, ← kw1]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact (ws 0 _ (by omega) s0).trans (ldE 928 960 rfl (by omega))
    · exact (ws 8 _ (by omega) s8).trans (ldE 936 968 rfl (by omega))
    · exact (ws 16 _ (by omega) s16).trans (ldE 944 976 rfl (by omega))
    · exact (ws 24 _ (by omega) s24).trans (ldE 952 984 rfl (by omega))
  refine cont st2 hpc2 ⟨hB2, ?_, ?_, ?_, ?_, ?_, (hf1.trans hf2).mono fun q h => by
      rcases h with ⟨_, h, _⟩ | h
      · simp at h
      · exact h, hk1.trans hk2, fun q => (hlv2 q).trans (live_lim hpre hf1 (by decide) q), w208, sP⟩
  · exact (reg_all hm2 k2 (q := .rbp) (by simp)).trans ((reg_all hm1 k0 (q := .rbp) (by simp)).trans L.lw.rbp)
  · exact (reg_all hm2 k2 (q := .r12) (by simp)).trans ((reg_all hm1 k0 (q := .r12) (by simp)).trans L.lw.r12)
  · exact (reg_all hm2 k2 (q := .r13) (by simp)).trans ((reg_all hm1 k0 (q := .r13) (by simp)).trans L.r13)
  · rw [reg_of hm2 bx2]
    show E.load 0 96 8 = _
    rw [ldE 64 96 rfl (by omega), kw1, L.lw.w64]
  · rw [reg_of hm2 ax2]
    show E.load 0 104 8 = _
    rw [ldE 72 104 rfl (by omega), kw1, hV.w72]

end

end X86.Pilot.NodeAggChild
