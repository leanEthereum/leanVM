module

public import X86.Pilot.ExecScalarsLinkStepF1

/-!
# `cpu::execute::execute_scalars`: the edge pushed, the chain's bound and its last edge

`lf`: `wF` from `LF` (969), the edges' slot (region 1) and the chain's (region 2): the edge pushed (`lf_post`), the
chain's bound check (228, refuted by `ok_iC`), its last edge none (989, `LG`), past the new one (228, refuted by
`ok_last`) or not (986, `LH`).
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsHeadStep
open X86.Code.F.Execute_execute_scalars

@[expose] public section

theorem ult64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

variable [AllocModel] [XHost] {S : Sem} (GR : GRep S)

/-- The chain's slot: data memory, not wrapping, apart from the frame and the edges' slot, its pair the model's. -/
theorem cslot {k : Nat} {m : MachineData} {s : StW S.G} {st : MachineState} {a1 a2 a3 : Nat} {mw0 : MemW}
    {g : S.G} {j : Nat} (hX : LF GR k m s a1 a2 a3 mw0 g j st) :
    Mapped st.data.dmem (ptrAt st.data.dmem (at' (Fr m) 328) + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j)) 8 ∧
      NoWrap (ptrAt st.data.dmem (at' (Fr m) 328) + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j)) 8 ∧
      Apart (F8 m) 1752 (ptrAt st.data.dmem (at' (Fr m) 328) + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j)) 8 ∧
      Apart (ptrAt st.data.dmem (at' (Fr m) 352) + BitVec.ofNat 64 (8 * (tC mw0 a2 a3 j).ned)) 8
        (ptrAt st.data.dmem (at' (Fr m) 328) + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j)) 8 ∧
      (u32 st.data.dmem (at' (ptrAt st.data.dmem (at' (Fr m) 328)) (8 * tI mw0 a2 a3 j + 4)) =
        ((tD mw0 a2 a3 j).chains (tI mw0 a2 a3 j)).2) := by
  have kk := hX.lk
  have bd := kk.bd
  have hMC := memHd bd
  have hI : MemInv st.data.dmem (at' (Fr m) 272) := hMC.inv
  have hok := hX.tg.ok
  have hiC0 := ok_iC hok
  rw [← lkI_A] at hiC0
  have hiC : tI mw0 a2 a3 j < (tC mw0 a2 a3 j).nch := hiC0
  clear hiC0
  have hdec : memOf st.data.dmem (at' (Fr m) 272) = tC mw0 a2 a3 j := kk.dec.1
  have e56 : at' (at' (Fr m) 272) 56 = at' (Fr m) 328 := at_add (Fr m) 272 56
  have hlen : lenAt st.data.dmem (at' (Fr m) 328) = (tC mw0 a2 a3 j).nch := by rw [← hdec, ← e56]; rfl
  have hvc := bd.rep.chains
  have hle := hvc.le
  have hc0 : capAt st.data.dmem (at' (Fr m) 328) ≠ 0 := by omega
  have hbm : vblk st.data.dmem (at' (at' (Fr m) 272) 56) 8 ∈ memBlocks st.data.dmem (at' (Fr m) 272) :=
    List.mem_of_getElem? (mb_ch _ _)
  have hblk : (vblk st.data.dmem (at' (at' (Fr m) 272) 56) 8).2 = capAt st.data.dmem (at' (Fr m) 328) * 8 := by
    rw [e56]
    show blkAt _ _ _ = _
    unfold blkAt
    simp only [hc0, ↓reduceIte]
  have hb1 : (vblk st.data.dmem (at' (at' (Fr m) 272) 56) 8).1 = ptrAt st.data.dmem (at' (Fr m) 328) := by
    rw [e56]; rfl
  obtain ⟨sM, sN, sF, sE, vN⟩ := slot bd hbm (o := 8 * tI mw0 a2 a3 j) (n := 8) (by rw [hblk]; omega) (by decide)
  rw [hb1] at sM sN sF sE
  obtain ⟨-, eN, -, eE, -, -, -, esub⟩ := eslot GR hX
  refine ⟨sM, sN, sF, apart_of_bytes (by decide) (by decide) fun q h1 h2 => ?_, ?_⟩
  · refine mb_disj hI (i := lenAt st.data.dmem (at' (Fr m) 272) + 3) (j := lenAt st.data.dmem (at' (Fr m) 272) + 2)
      (by omega) (mb_ed _ _) (mb_ch _ _) (esub q h1) ?_
    rw [hblk, hb1]
    have vN' := vN
    rw [hblk, hb1] at vN'
    unfold NoWrap at vN'
    have sN' := sN
    unfold NoWrap at sN'
    rw [X86.Sym.inRange_iff vN']
    rw [X86.Sym.inRange_iff sN'] at h2
    omega
  · have hd : (tD mw0 a2 a3 j).chains = (memOf st.data.dmem (at' (Fr m) 272)).chains := by
      rw [hdec]; rfl
    rw [hd]
    show _ = (pairAt _ (ptrAt _ (at' (at' (Fr m) 272) 56)) (lenAt _ (at' (at' (Fr m) 272) 56)) _).2
    rw [e56, hlen]
    unfold pairAt
    simp only [hiC, ↓reduceIte]

/-- **`LK` after `wF`'s writes**, and the chains' pointer kept. -/
theorem lf_lk {k : Nat} {m : MachineData} {s : StW S.G} {st st1 : MachineState} {a1 a2 a3 : Nat} {mw0 : MemW}
    {g : S.G} {j : Nat} (hX : LF GR k m s a1 a2 a3 mw0 g j st)
    (hC : SameOutside st.data.dmem st1.data.dmem fun q =>
      ((F8 m).toNat + 376 ≤ q.toNat ∧ q.toNat < (F8 m).toNat + 384) ∨
        InRange (ptrAt st.data.dmem (at' (Fr m) 352) + BitVec.ofNat 64 (8 * (tC mw0 a2 a3 j).ned)) 8 q)
    (hw : word st1.data.dmem (F8 m + BitVec.ofNat 64 376) = BitVec.ofNat 64 ((tC mw0 a2 a3 j).ned + 1))
    (hw0 : wordN st1.data.dmem (ptrAt st.data.dmem (at' (Fr m) 352) +
      BitVec.ofNat 64 (8 * (tC mw0 a2 a3 j).ned)) 4 = BitVec.ofNat 64 (ty a2 a3 j))
    (hw4 : wordN st1.data.dmem (ptrAt st.data.dmem (at' (Fr m) 352) +
      BitVec.ofNat 64 (8 * (tC mw0 a2 a3 j).ned) + BitVec.ofNat 64 4) 4 = BitVec.ofNat 64 4294967295)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf : st1.data.df = st.data.df) (hrsp : rspOf st1.data = rspOf st.data)
    (hr14 : reg st1.data .r14 = reg st.data .r14) :
    LK GR m s a1 a2 a3 (tD mw0 a2 a3 j) g st1 ∧
      ptrAt st1.data.dmem (at' (Fr m) 328) = ptrAt st.data.dmem (at' (Fr m) 328) := by
  have kk := hX.lk
  have bd := kk.bd
  have hs := bd.stk
  have hn1 := ok_ned hX.tg.ok
  have hCn : (tC mw0 a2 a3 j).ned = (tm mw0 a2 a3 j).ned := by
    rw [lkC_ned]; show (lkA _ _).ned = _; exact lkA_ned _ _
  have hy : ty a2 a3 j < 2 ^ 32 := by
    have h2 : a2 < 268435456 := kk.kp.b28
    have h3 : a3 < 268435456 := kk.kp.c28
    unfold ty; split <;> omega
  obtain ⟨-, -, sF, -, -, -, -, -⟩ := eslot GR hX
  have hl : lenAt st1.data.dmem (at' (Fr m) 352) = (tC mw0 a2 a3 j).ned + 1 := by
    unfold lenAt
    rw [show at' (Fr m) 352 + BitVec.ofNat 64 16 = F8 m + BitVec.ofNat 64 376 by
      rw [show (376 : Nat) = 8 + 368 from rfl, f8_at hs 368]; exact at_add (Fr m) 352 16, hw]
    show _ % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have hv : (u32 st1.data.dmem (at' (ptrAt st.data.dmem (at' (Fr m) 352)) (8 * (tC mw0 a2 a3 j).ned)),
      u32 st1.data.dmem (at' (ptrAt st.data.dmem (at' (Fr m) 352)) (8 * (tC mw0 a2 a3 j).ned + 4))) =
        (ty a2 a3 j, noEdge) := by
    unfold u32
    rw [← at_add _ (8 * (tC mw0 a2 a3 j).ned) 4]
    show ((wordN _ (ptrAt st.data.dmem (at' (Fr m) 352) + BitVec.ofNat 64 (8 * (tC mw0 a2 a3 j).ned)) 4).toNat,
      (wordN _ (ptrAt st.data.dmem (at' (Fr m) 352) + BitVec.ofNat 64 (8 * (tC mw0 a2 a3 j).ned) +
        BitVec.ofNat 64 4) 4).toNat) = _
    rw [hw0, hw4]
    simp only [BitVec.toNat_ofNat]
    exact Prod.ext (Nat.mod_eq_of_lt (by omega)) rfl
  refine ⟨lf_post GR hX hC hl hv hk1 hdf hrsp hr14, ?_⟩
  have e2 := fr_nat hs
  have e3 := f8_nat hs
  have hsp := hs.sp
  have hcS : cStk = 4096 := rfl
  have hFn := fr_nw hs
  unfold Apart at sF
  obtain ⟨-, sN, -, -, -, -, -, -⟩ := eslot GR hX
  unfold NoWrap at sN
  unfold PushKit.ptrAt
  refine word_congr fun i hi => hC _ fun hq => ?_
  have e4 : (at' (Fr m) 328 + BitVec.ofNat 64 8 + BitVec.ofNat 64 i).toNat = (Fr m).toNat + 336 + i := by
    unfold at'
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      toNat_add_ofNat _ _ (by omega)]
    omega
  rcases hq with ⟨h1, h2⟩ | hq
  · omega_only [h1, h2, e4, e2, e3, hsp, hcS, hi]
  · rw [X86.Sym.inRange_iff sN] at hq
    omega_only [hq, e4, e2, e3, hsp, hcS, sF, hi]

theorem lf {k : Nat} (hp : Placed code k) {m : MachineData} {s : StW S.G} {st : MachineState} {a1 a2 a3 : Nat}
    {mw0 : MemW} {g : S.G} {j : Nat} (hX : LF GR k m s a1 a2 a3 mw0 g j st) {Q : MachineState → Prop}
    (hG : ∀ st', LG GR k m s a1 a2 a3 mw0 g j st' → Eventually stepX Q st')
    (hH : ∀ st', LH GR k m s a1 a2 a3 mw0 g j st' → Eventually stepX Q st') :
    Eventually stepX Q st := by
  have kk := hX.lk
  have bd := kk.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  have hok := hX.tg.ok
  obtain ⟨eM, eN, eF, -, -, -, -, -⟩ := eslot GR hX
  obtain ⟨cM, cN, cF, ecA, -⟩ := cslot GR hX
  have hwf0 : (Env.ofMachine st.data [(F8 m, 1752),
      (ptrAt st.data.dmem (at' (Fr m) 352) + BitVec.ofNat 64 (8 * (tC mw0 a2 a3 j).ned), 8),
      (ptrAt st.data.dmem (at' (Fr m) 328) + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j), 8)] (fun _ => 0) 0).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨hF8, ⟨eM, eN⟩, ⟨cM, cN⟩, trivial⟩
    · simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
      exact ⟨⟨eF, cF⟩, ecA⟩
  let E := Env.ofMachine st.data [(F8 m, 1752),
      (ptrAt st.data.dmem (at' (Fr m) 352) + BitVec.ofNat 64 (8 * (tC mw0 a2 a3 j).ned), 8),
      (ptrAt st.data.dmem (at' (Fr m) 328) + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j), 8)] (fun _ => 0) 0
  have hwf : E.WF := hwf0
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hl368 : E.load 0 368 8 = ptrAt st.data.dmem (at' (Fr m) 352) := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), show (368 : Nat) = 8 + 360 from rfl, f8_at hs 360]
    unfold PushKit.ptrAt
    exact congrArg (word st.data.dmem) (at_add (Fr m) 352 8).symm
  have hl344 : E.load 0 344 8 = ptrAt st.data.dmem (at' (Fr m) 328) := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), show (344 : Nat) = 8 + 336 from rfl, f8_at hs 336]
    unfold PushKit.ptrAt
    exact congrArg (word st.data.dmem) (at_add (Fr m) 328 8).symm
  have hi := ok_i hok
  have hn1 := ok_nch hok
  have hiA : tI mw0 a2 a3 j = lkI (tm mw0 a2 a3 j) (tx a2 a3 j) := lkI_A _ _
  have hy : ty a2 a3 j < 2 ^ 32 := by
    have h2 : a2 < 268435456 := kk.kp.b28
    have h3 : a3 < 268435456 := kk.kp.c28
    unfold ty; split <;> omega
  have hi32 : tI mw0 a2 a3 j < 2 ^ 32 := by omega
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (tC mw0 a2 a3 j).ned := hX.r12
  have hbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (tI mw0 a2 a3 j) := hX.rbp
  have htr : UnOp.apply .trunc .W32 (st.data.regs.get64 .rbp) = BitVec.ofNat 64 (tI mw0 a2 a3 j) := by
    rw [hbp, trunc_ofNat hi32]
  have hm : Match E SE st.data := by
    match_with using [SE] [hrsp8] []
    · rw [Env.base_eq (r := 1) rfl]
      simp only [Sym.eval]
      have hE : E.regs .r12 = BitVec.ofNat 64 (tC mw0 a2 a3 j).ned := h12
      rw [hl368, hE, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, mul8']
      simp only [BinOp.apply, low_W64, ext_W64, ofInt_natLit, add_ofNat_zero]
    · rw [Env.base_eq (r := 2) rfl]
      simp only [Sym.eval]
      have hE : UnOp.apply .trunc .W32 (E.regs .rbp) = BitVec.ofNat 64 (tI mw0 a2 a3 j) := htr
      rw [hl344, hE, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, mul8']
      simp only [BinOp.apply, low_W64, ext_W64, ofInt_natLit, add_ofNat_zero]
  -- the facts the leaves read
  have hdec : memOf st.data.dmem (at' (Fr m) 272) = tC mw0 a2 a3 j := kk.dec.1
  have hlenC : lenAt st.data.dmem (at' (Fr m) 328) = (tC mw0 a2 a3 j).nch := by
    rw [← hdec, ← show at' (at' (Fr m) 272) 56 = at' (Fr m) 328 from at_add (Fr m) 272 56]; rfl
  have hiC0 := ok_iC hok
  rw [← lkI_A] at hiC0
  have hiC : tI mw0 a2 a3 j < (tC mw0 a2 a3 j).nch := hiC0
  clear hiC0
  have hcap := bd.rep.chains.capOk
  have hle := bd.rep.chains.le
  have l352 : E.load 0 352 8 = BitVec.ofNat 64 (tC mw0 a2 a3 j).nch := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), show (352 : Nat) = 8 + 344 from rfl, f8_at hs 344, ← hlenC]
    show word _ _ = BitVec.ofNat 64 (word st.data.dmem (at' (at' (Fr m) 328) 16)).toNat
    rw [at_add]
    exact (BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _) |>.symm
  obtain ⟨-, -, -, -, hlast⟩ := cslot GR hX
  have l2 : E.load 2 4 4 = BitVec.ofNat 64 ((tD mw0 a2 a3 j).chains (tI mw0 a2 a3 j)).2 := by
    rw [load_eqN (r := 2) rfl cM (by decide), ← hlast]
    apply BitVec.eq_of_toNat_eq
    show _ = _ % 2 ^ 64
    unfold u32
    rw [← at_add]
    exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
  have hl32 : ((tD mw0 a2 a3 j).chains (tI mw0 a2 a3 j)).2 < 2 ^ 32 := by
    rw [← hlast]
    unfold u32
    rw [← at_add]
    exact wordN4_lt (cM.shift (o := 4) (n' := 4) (by decide))
  have hor : (SBool.or (.cmp .ult .W64 (.load 0 352 8) (.un .trunc .W32 (.reg .rbp)))
      (.cmp .eq .W64 (.load 0 352 8) (.un .trunc .W32 (.reg .rbp)))).eval E = false := by
    show (CmpOp.apply .ult .W64 (E.load 0 352 8) (UnOp.apply .trunc .W32 (st.data.regs.get64 .rbp)) ||
      CmpOp.apply .eq .W64 (E.load 0 352 8) (UnOp.apply .trunc .W32 (st.data.regs.get64 .rbp))) = false
    rw [l352, htr, ult64 (by omega) (by omega), eq64 (by omega) (by omega)]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have heq : (SBool.cmp .eq .W64 (.load 2 4 4) (.lit 4294967295)).eval E =
      decide (((tD mw0 a2 a3 j).chains (tI mw0 a2 a3 j)).2 = noEdge) := by
    show CmpOp.apply .eq .W64 (E.load 2 4 4) (BitVec.ofNat 64 4294967295) = _
    rw [l2, eq64 (by omega) (by decide)]
    rfl
  have hult : (SBool.cmp .ult .W64 (.reg .r12) (.load 2 4 4)).eval E =
      decide ((tC mw0 a2 a3 j).ned < ((tD mw0 a2 a3 j).chains (tI mw0 a2 a3 j)).2) := by
    have hn1 := ok_ned hok
    have hCn : (tC mw0 a2 a3 j).ned = (tm mw0 a2 a3 j).ned := by
      rw [lkC_ned]; show (lkA _ _).ned = _; exact lkA_ned _ _
    show CmpOp.apply .ult .W64 (st.data.regs.get64 .r12) (E.load 2 4 4) = _
    rw [h12, l2, ult64 (by omega) (by omega)]
  have hlast2 : ((tD mw0 a2 a3 j).chains (tI mw0 a2 a3 j)).2 = noEdge ∨
      ((tD mw0 a2 a3 j).chains (tI mw0 a2 a3 j)).2 < (tC mw0 a2 a3 j).ned := by
    have := ok_last hok (y := ty a2 a3 j)
    rw [← hiA] at this
    exact this
  walk_open hp wF hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h : (SBool.or (.cmp .ult .W64 (.load 0 352 8) (.un .trunc .W32 (.reg .rbp)))
      (.cmp .eq .W64 (.load 0 352 8) (.un .trunc .W32 (.reg .rbp)))).eval E = true := hc1.1
    rw [hor] at h
    exact absurd h (by decide)
  · -- no edge yet
    ok_split wF_f1 with f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
    have hC : SameOutside st.data.dmem st1.data.dmem fun q =>
        ((F8 m).toNat + 376 ≤ q.toNat ∧ q.toNat < (F8 m).toNat + 384) ∨
          InRange (ptrAt st.data.dmem (at' (Fr m) 352) + BitVec.ofNat 64 (8 * (tC mw0 a2 a3 j).ned)) 8 q := by
      refine (hm1.sameOutside_within hwf f3).mono fun q hq => ?_
      obtain ⟨p, hp', b, sz, hb, h1, h2⟩ := hq
      change ([(F8 m, 1752),
        (ptrAt st.data.dmem (at' (Fr m) 352) + BitVec.ofNat 64 (8 * (tC mw0 a2 a3 j).ned), 8),
        (ptrAt st.data.dmem (at' (Fr m) 328) + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j), 8)] :
          List (BitVec 64 × Nat))[p.1]? = some (b, sz) at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inl ⟨h1, h2⟩
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine .inr ?_
        have eN' := eN
        unfold NoWrap at eN'
        rw [X86.Sym.inRange_iff eN']
        dsimp only at h1 h2
        omega
    have hw : word st1.data.dmem (F8 m + BitVec.ofNat 64 376) = BitVec.ofNat 64 ((tC mw0 a2 a3 j).ned + 1) := by
      rw [Match.word hm1 hwf (r := 0) (sz := 1752) (o := 376) (by rw [f2]; rfl) rfl (by decide), f4]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 1) = _
      rw [h12]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.ofNat_add _ 1).symm
    have hw0 : wordN st1.data.dmem (ptrAt st.data.dmem (at' (Fr m) 352) +
        BitVec.ofNat 64 (8 * (tC mw0 a2 a3 j).ned)) 4 = BitVec.ofNat 64 (ty a2 a3 j) := by
      have w := match_wordN hm1 hwf (r := 1) (sz := 8) (o := 0) (n := 4) (by rw [f2]; rfl) rfl (by decide)
        (by decide)
      rw [f5, add_ofNat_zero] at w
      rw [w]
      show UnOp.apply .trunc .W32 (st.data.regs.get64 .r15) = _
      rw [show st.data.regs.get64 .r15 = BitVec.ofNat 64 (ty a2 a3 j) from hX.r15, trunc_ofNat hy]
    have hw4 : wordN st1.data.dmem (ptrAt st.data.dmem (at' (Fr m) 352) +
        BitVec.ofNat 64 (8 * (tC mw0 a2 a3 j).ned) + BitVec.ofNat 64 4) 4 = BitVec.ofNat 64 4294967295 := by
      rw [match_wordN hm1 hwf (r := 1) (sz := 8) (o := 4) (n := 4) (by rw [f2]; rfl) rfl (by decide)
        (by decide), f6]
      rfl
    have hrsp1 : rspOf st1.data = rspOf st.data :=
      ((reg_of hm1 f1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
    have hkp : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => keeps_reg hm1 f11 hq
    obtain ⟨lk1, hpt⟩ := lf_lk GR hX hC hw hw0 hw4 (hm1.kept hwf) hm1.df hrsp1
      (by rw [reg, reg, hkp .r14 (by simp)])
    have h1 : (SBool.cmp .eq .W64 (.load 2 4 4) (.lit 4294967295)).eval E = true := hc1.1
    rw [heq] at h1
    refine hG st1 ⟨hpc1, lk1, ?_, (reg_of hm1 f10).trans ((eval_ptr rfl 280).trans (f8_at hs 272)),
      (reg_of hm1 f7).trans htr, (reg_of hm1 f8).trans (hl344.trans hpt.symm), (hkp .r12 (by simp)).trans h12,
      of_decide_eq_true h1, hX.tg⟩
    rw [reg, hkp .rbx (by simp)]; exact hX.rbx
  · exfalso
    have h1 : (SBool.cmp .ult .W64 (.reg .r12) (.load 2 4 4)).eval E = true := hc1.1
    have h2 : (SBool.cmp .eq .W64 (.load 2 4 4) (.lit 4294967295)).eval E = false := hc1.2.1
    rw [hult] at h1
    rw [heq] at h2
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2
    rcases hlast2 with h | h <;> omega
  · -- a last edge
    ok_split wF_f2 with f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
    have hC : SameOutside st.data.dmem st1.data.dmem fun q =>
        ((F8 m).toNat + 376 ≤ q.toNat ∧ q.toNat < (F8 m).toNat + 384) ∨
          InRange (ptrAt st.data.dmem (at' (Fr m) 352) + BitVec.ofNat 64 (8 * (tC mw0 a2 a3 j).ned)) 8 q := by
      refine (hm1.sameOutside_within hwf f3).mono fun q hq => ?_
      obtain ⟨p, hp', b, sz, hb, h1, h2⟩ := hq
      change ([(F8 m, 1752),
        (ptrAt st.data.dmem (at' (Fr m) 352) + BitVec.ofNat 64 (8 * (tC mw0 a2 a3 j).ned), 8),
        (ptrAt st.data.dmem (at' (Fr m) 328) + BitVec.ofNat 64 (8 * tI mw0 a2 a3 j), 8)] :
          List (BitVec 64 × Nat))[p.1]? = some (b, sz) at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inl ⟨h1, h2⟩
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine .inr ?_
        have eN' := eN
        unfold NoWrap at eN'
        rw [X86.Sym.inRange_iff eN']
        dsimp only at h1 h2
        omega
    have hw : word st1.data.dmem (F8 m + BitVec.ofNat 64 376) = BitVec.ofNat 64 ((tC mw0 a2 a3 j).ned + 1) := by
      rw [Match.word hm1 hwf (r := 0) (sz := 1752) (o := 376) (by rw [f2]; rfl) rfl (by decide), f4]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 1) = _
      rw [h12]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.ofNat_add _ 1).symm
    have hw0 : wordN st1.data.dmem (ptrAt st.data.dmem (at' (Fr m) 352) +
        BitVec.ofNat 64 (8 * (tC mw0 a2 a3 j).ned)) 4 = BitVec.ofNat 64 (ty a2 a3 j) := by
      have w := match_wordN hm1 hwf (r := 1) (sz := 8) (o := 0) (n := 4) (by rw [f2]; rfl) rfl (by decide)
        (by decide)
      rw [f5, add_ofNat_zero] at w
      rw [w]
      show UnOp.apply .trunc .W32 (st.data.regs.get64 .r15) = _
      rw [show st.data.regs.get64 .r15 = BitVec.ofNat 64 (ty a2 a3 j) from hX.r15, trunc_ofNat hy]
    have hw4 : wordN st1.data.dmem (ptrAt st.data.dmem (at' (Fr m) 352) +
        BitVec.ofNat 64 (8 * (tC mw0 a2 a3 j).ned) + BitVec.ofNat 64 4) 4 = BitVec.ofNat 64 4294967295 := by
      rw [match_wordN hm1 hwf (r := 1) (sz := 8) (o := 4) (n := 4) (by rw [f2]; rfl) rfl (by decide)
        (by decide), f6]
      rfl
    have hrsp1 : rspOf st1.data = rspOf st.data :=
      ((reg_of hm1 f1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
    have hkp : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => keeps_reg hm1 f11 hq
    obtain ⟨lk1, hpt⟩ := lf_lk GR hX hC hw hw0 hw4 (hm1.kept hwf) hm1.df hrsp1
      (by rw [reg, reg, hkp .r14 (by simp)])
    have h1 : (SBool.cmp .ult .W64 (.reg .r12) (.load 2 4 4)).eval E = false := hc1.1
    have h2 : (SBool.cmp .eq .W64 (.load 2 4 4) (.lit 4294967295)).eval E = false := hc1.2.1
    rw [hult] at h1
    rw [heq] at h2
    simp only [decide_eq_false_iff_not] at h1 h2
    refine hH st1 ⟨hpc1, lk1, ?_, (reg_of hm1 f10).trans ((eval_ptr rfl 280).trans (f8_at hs 272)),
      (reg_of hm1 f7).trans htr, (reg_of hm1 f8).trans (hl344.trans hpt.symm), (hkp .r12 (by simp)).trans h12,
      (reg_of hm1 f9).trans l2, h2, hlast2.resolve_left h2, hX.tg⟩
    rw [reg, hkp .rbx (by simp)]; exact hX.rbx

end

end X86.Pilot.ExecScalarsLink
