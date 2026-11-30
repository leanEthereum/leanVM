module

public import X86.Pilot.NC35TurnBlkDefs
public import X86.Pilot.WhirRow8
import all X86.Pilot.NC35TurnBlkWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): `sequences.block`'s head

From the `h` loop's head (134): the sequence divided by `s` (141), the tag; `Lanes` goes through `whir_lanes::row`
(`R187`), the others reach 150 (`R150`). R8's bit 0 is stored at frame 256 (148).
-/

namespace X86.Pilot.NC35TurnBlkHead

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35BodyPre1 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnBlkWalks X86.Pilot.NC35TurnBlkDefs

@[expose] public section

/-- `whir_lanes::row::<F64>`'s label. -/
def r8L : Label := X86.Code.F.Whir_lanes_row_2.sym

theorem udivN {a : Nat} (ha : a < 2 ^ 64) (x : BitVec 64) :
    BinOp.apply .udiv .W64 (BitVec.ofNat 64 a) x = BitVec.ofNat 64 (a / x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem umodN {a : Nat} (ha : a < 2 ^ 64) (x : BitVec 64) :
    BinOp.apply .umod .W64 (BitVec.ofNat 64 a) x = BitVec.ofNat 64 (a % x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)]

theorem shl6N (a : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (64 * a) := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [Width.bits, Nat.reducePow]
  omega

/-- `TESTB $1` of a register's low byte stored: its bit 0. -/
theorem and1_bytes (v : BitVec 64) :
    BinOp.apply .and .W8 (Sym.bytesOf v 0 1) (BitVec.ofNat 64 1) = if v.getLsbD 0 then 1 else 0 := by
  have hb : v.getLsbD 0 = decide (v.toNat % 2 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two]
    cases Nat.mod_two_eq_zero_or_one v.toNat with
    | inl h => rw [h]; rfl
    | inr h => rw [h]; rfl
  rw [hb]
  by_cases h : v.toNat % 2 = 1
  · simp only [h, decide_true, ↓reduceIte]
    show _ = BitVec.ofNat 64 1
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low, ext, Sym.bytesOf, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
      Width.bits, Nat.reducePow, Nat.reduceMul, Nat.pow_zero, Nat.div_one, Nat.reduceMod, Nat.and_one_is_mod]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    show _ = BitVec.ofNat 64 0
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low, ext, Sym.bytesOf, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
      Width.bits, Nat.reducePow, Nat.reduceMul, Nat.pow_zero, Nat.div_one, Nat.reduceMod, Nat.and_one_is_mod]
    omega

section
variable [XHost]

/-- The byte at frame 256 a walk's store of R8 left: R8's bit 0. -/
theorem w256_of {m : MachineData} {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) (hwf : E.WF)
    (hr : S.regions[0]? = some 5920) (hb : E.regions[0]? = some (F m, 5920))
    (hl : loadSym S.mem 0 288 1 = .un (.bytes 0 1) .W64 (.reg .r8))
    {p : Prop} [Decidable p] (h8 : (E.regs .r8).getLsbD 0 = decide p) :
    BinOp.apply .and .W8 (wordN d.dmem (G m + BitVec.ofNat 64 256) 1) (BitVec.ofNat 64 1) = if p then 1 else 0 := by
  have h := hm.read hwf hr (o := 288) (n := 1) (by decide) (by decide)
  rw [Env.base_eq hb, hl] at h
  rw [← f_g m 256]
  unfold wordN
  rw [show 256 + 32 = 288 from rfl, h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]
  show BinOp.apply .and .W8 (Sym.bytesOf (E.regs .r8) 0 1) (BitVec.ofNat 64 1) = _
  rw [and1_bytes, h8]
  simp only [decide_eq_true_eq]

variable [AllocModel]

/-- **Past the tag test** (150), not `Lanes`: RAX and R13 the sequence's quotient and remainder by `s`, RBX `64 h`,
RCX the tag. -/
structure R150 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 150)
  kb : KB m t h d0 A st
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (qd m t)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (qr m t)
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (64 * h)
  rcx : st.data.regs.get64 .rcx = sqT m
  tag : sqT m ≠ 0

/-- **`Lanes`' row** (187): RAX:RDX the row's slice, RBX `64 h`. -/
structure R187 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 187)
  kb : KB m t h d0 A st
  rax : st.data.regs.get64 .rax = lP m t
  rdx : st.data.regs.get64 .rdx = lN m t
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (64 * h)
  tag : sqT m = 0

/-- **The head**: the division, the tag, `Lanes`' row. -/
theorem head {k : Nat} (hp : Placed code k) (hrow : Spec (Labels.label r8L) WhirRow8.Pre WhirRow8.Post)
    {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat} {d0 : DataMem} {A : Alc} (st : MachineState)
    (hA : At134 k m t h d0 A st) :
    Eventually (stepX) (fun st' => R187 k m t h d0 A st' ∨ R150 k m t h d0 A st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hB := hA.bd
  have hk := hB.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hm1, hn1⟩ := ro_map hP (o := .cS) trivial hk
  obtain ⟨hm2, hn2⟩ := ro_map hP (o := .seqs) trivial hk
  have z1 := (hP.ro .cS trivial).2.2.1
  have z2 := (hP.ro .seqs trivial).2.2.1
  have a12 := hP.ap .cS .seqs trivial trivial (by decide)
  dsimp only [oAt] at hm1 hn1 hm2 hn2 z1 z2 a12
  unfold Apart at z1 z2 a12
  let E := Env.ofMachine st.data [(F m, 5920), (cw m 40, 8), (sqP m, 32)] (fun _ => 0)
    (Host.addrOf (k + 187)).toBitVec
  have hwf : E.WF := by
    env_with [⟨hmF, hnF⟩, ⟨hm1, hn1⟩, ⟨hm2, hn2⟩] [z1, z2, a12, f1, f2, g0, g1]
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E S134 st.data := by
    match_with using [S134] [hrsp] [hal]
    · exact alias_ld (r0 := 0) (r := 1) (o := 392) rfl hmF (by decide) rfl
        ((congrArg (word st.data.dmem) (f_g m 360)).trans hB.cst.c360)
    · exact alias_ld (r0 := 0) (r := 2) (o := 80) rfl hmF (by decide) rfl
        ((congrArg (word st.data.dmem) (f_g m 48)).trans hB.cst.c48)
  -- The loads.
  have l10 : E.load 1 0 8 = sW m := by
    have e := ro_w hpre hP (o := .cS) trivial hB (j := 0) (by exact (by decide : 0 + 8 ≤ 8))
    dsimp only [oAt] at e
    rw [load_eq (r := 1) (off := 0) rfl hm1 (by decide), e, BitVec.add_zero]
    rfl
  have rw2 : ∀ j, j + 8 ≤ 32 → E.load 2 j 8 = word m.dmem (sqP m + BitVec.ofNat 64 j) := fun j hj => by
    have e := ro_w hpre hP (o := .seqs) trivial hB hj
    dsimp only [oAt] at e
    rw [load_eq (r := 2) rfl hm2 hj, e]
  have l20 : E.load 2 0 8 = sqT m := (rw2 0 (by decide)).trans (by rw [BitVec.add_zero]; rfl)
  have l28 : E.load 2 8 8 = sqA m 8 := rw2 8 (by decide)
  have l216 : E.load 2 16 8 = sqA m 16 := rw2 16 (by decide)
  have l224 : E.load 2 24 8 = sqA m 24 := rw2 24 (by decide)
  have l0400 : E.load 0 400 8 = BitVec.ofNat 64 (seqOf m t) := by
    rw [load_eq (r := 0) (off := 400) rfl hmF (by decide),
      show F m + BitVec.ofNat 64 400 = G m + BitVec.ofNat 64 368 from f_g m 368]
    exact hB.ws _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
  -- The numbers.
  have hsn : (sW m).toNat ≠ 0 := by rcases hP.s12 with e | e <;> rw [e] <;> decide
  have hs64 : (sW m).toNat < 2 ^ 64 := (sW m).isLt
  have hq62 : seqOf m t < 2 ^ 62 := by
    have := Nat.div_le_self t (nr m)
    have := hP.e62
    have := hB.hi
    unfold seqOf
    omega
  have hh57 : h < 2 ^ 57 := by
    have := hP.nb57
    have := hA.hi
    have := Nat.min_le_right ((kOf m t + 1) * (perW m).toNat) (nbW m).toNat
    unfold bE at *
    omega
  have l10' : E.load 1 0 8 = BitVec.ofNat 64 (sW m).toNat := l10.trans (toN _)
  have vud : udS.eval E = BitVec.ofNat 64 (qd m t) := by
    show BinOp.apply .udiv .W64 (E.load 0 400 8) (E.load 1 0 8) = _
    rw [l0400, l10, udivN (by omega_only [hq62])]
    rfl
  have vum : umS.eval E = BitVec.ofNat 64 (qr m t) := by
    show BinOp.apply .umod .W64 (E.load 0 400 8) (E.load 1 0 8) = _
    rw [l0400, l10, umodN (by omega_only [hq62])]
    rfl
  have hqd : qd m t ≤ seqOf m t := Nat.div_le_self _ _
  have hqr : qr m t < (sW m).toNat := Nat.mod_lt _ (Nat.pos_of_ne_zero hsn)
  have vln : lnS.eval E = lL m t := by
    show BinOp.apply .add .W64 (umS.eval E) (BinOp.apply .mul .W64 (udS.eval E) (BitVec.ofNat 64 2)) = _
    rw [vum, vud, mulN, addN]
    unfold lL
    congr 1
    omega
  have v64 : h64S.eval E = BitVec.ofNat 64 (64 * h) := by
    show BinOp.apply .shl .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 6) = _
    rw [hA.r12, shl6N h]
  -- To the `DIV`, past it, to the row or 150.
  ok_split w134_ok with adx acx adv aww
  walk_open hp w134 hwf hA.pc hm [l10', andZ] [hsn, hs64] as st1 hm1' hc1 hpc1
  cases st1 with
  | mk d1 pc1 =>
  simp only [Stop.Ok] at hpc1
  subst hpc1
  have hdp : (divD .W64 .rcx :: b21.drop 3).IsInfixAt Host.prog (k + 141) :=
    List.IsInfixAt.trans (List.IsInfixAt.trans (show (divD .W64 .rcx :: b21.drop 3).IsInfixAt b21 2 from ⟨[], rfl⟩)
      b21_in_code (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp adv
  refine Eventually.bind (div_ok rfl hdp hwf hm1' hS' ?_ ?_) fun st2 ⟨hm2', hpc2⟩ => ?_
  · rw [hm1'.getR adx]; rfl
  · rw [get_low, reg_of hm1' acx, low_W64]
    show (E.load 1 0 8).toNat ≠ 0
    rw [l10]
    exact hsn
  have hst : S142 = S' := by unfold S142; rw [l134, hS']; rfl
  have hm2 : Match E S142 st2.data := hst ▸ hm2'
  have l20' : E.load 2 0 8 = BitVec.ofNat 64 (sqT m).toNat := l20.trans (toN _)
  have ht64 : (sqT m).toNat < 2 ^ 64 := (sqT m).isLt
  have hT : Tk m t h d0 A st := ⟨hB, hA.lo, hA.hi, hA.r12, hA.w592⟩
  ok_split w142_ok with adi asi adx' acx' abx asp akp a88 aww' arg bax b13 bbx bcx bsp bkp b88 bww brg
  walk_open hp w142 hwf (hpc2.trans (by rw [Nat.add_assoc])) hm2 [] [] as st3 hm3 hc3 hpc3
  all_goals have hk3 := hm3.kept hwf
  · -- `Lanes`: `whir_lanes::row`.
    have ht0 : (sqT m).toNat = 0 := by leaf_only hc3 [l20'] [ht64]
    have hf3 := frR hm3 hwf aww' (r := 0) rfl (by decide)
    have hsx3 := sx_fr hpre (lim := [(0, 24, 32), (0, 288, 296)]) (by decide)
    have hcf3 : CallFrame m (SA m) (svWs m) st3.data :=
      hB.cf.keep hf3 (sv_safe hpre hk fun q h => .inl (hsx3 q h).1.2) hm3.df hk3
    have hsp3 : rspOf st3.data = F m + BitVec.ofNat 64 24 := (reg_of hm3 asp).trans (eval_ptr rfl 24)
    obtain ⟨hmF3, hnF3⟩ := mapF hpre (hk.trans hk3)
    have hF24 : (F m + BitVec.ofNat 64 24).toNat = (F m).toNat + 24 := f_add hpre (by decide)
    have hPre : WhirRow8.Pre st3.data := by
      rw [WhirRow8.Pre, hsp3]
      exact ⟨mapped_sub hmF3 hnF3 (by rw [hF24]; omega_only []) (by rw [hF24]; omega_only []),
        by unfold NoWrap; rw [hF24]; omega_only [f2, (SA m).isLt]⟩
    have r_di : st3.data.regs.get64 .rdi = sqA m 16 := (reg_of hm3 adi).trans l216
    have r_si : st3.data.regs.get64 .rsi = sqA m 24 := (reg_of hm3 asi).trans l224
    have r_dx : st3.data.regs.get64 .rdx = sqA m 8 := (reg_of hm3 adx').trans l28
    have r_cx : st3.data.regs.get64 .rcx = lL m t := (reg_of hm3 acx').trans vln
    refine CallFrame.step hcf3 hpc3 hrow hPre (X := fun _ => False)
      (fun d' hq => ⟨SameOutside.of_eq hq.2.2.1 _, hq.2.2.2⟩) (fun _ _ _ _ h => h)
      fun st4 hpc4 hsp4 hq4 hcf4 hcs4 => ?_
    have hd4 : st4.data.dmem = st3.data.dmem := hq4.2.2.1
    have hk4 : Kept st3.data.dmem st4.data.dmem := hq4.2.2.2.2.1
    have hcs : ∀ q, calleeSaved q = true → q ∈ [Reg64.rbp, .r12, .r15] →
        st4.data.regs.get64 q = st.data.regs.get64 q := fun q hq hm' =>
      (hcs4 q hq).trans (reg_all hm3 akp hm')
    refine .done _ (.inl ⟨hpc4, kb_gen hpre hT hA.w168 hA.ps hA.last (hf3.trans (SameOutside.of_eq hd4 _))
      (hsx3.or (Y := fun _ => False) fun _ h => h.elim) (by decide +kernel) (hk3.trans hk4) (hq4.2.2.2.2.2.trans hm3.df)
      ((rsp_back hsp3 hsp4).trans (f32 m)) ((hcs .rbp rfl (.head _)).trans hB.rbp)
      ((hcs .r15 rfl (.tail _ (.tail _ (.head _)))).trans hB.r15) ((hcs .r12 rfl (.tail _ (.head _))).trans hA.r12)
      ?_, ?_, ?_, (hcs4 .rbx rfl).trans ((reg_of hm3 abx).trans v64), BitVec.eq_of_toNat_eq ht0⟩)
    · rw [hd4]
      exact w256_of hm3 hwf (by rw [arg]; rfl) rfl a88 hA.r8
    · rw [hq4.1]
      unfold WhirRow8.bad
      rw [r_cx, r_dx, r_si, r_di]
      rfl
    · rw [hq4.2.1]
      unfold WhirRow8.bad
      rw [r_cx, r_dx, r_si]
      rfl
  · -- Not `Lanes`: to 150.
    have ht0 : ¬(sqT m).toNat = 0 := by leaf_only hc3 [l20'] [ht64]
    have hf3 := frR hm3 hwf bww (r := 0) rfl (by decide)
    refine .done _ (.inr ⟨hpc3, kb_gen hpre hT hA.w168 hA.ps hA.last hf3
      (sx_fr hpre (lim := [(0, 288, 296)]) (by decide)) (by decide +kernel) hk3 hm3.df
      ((reg_of hm3 bsp).trans ((eval_ptr rfl 32).trans (f32 m))) ((reg_all hm3 bkp (.head _)).trans hB.rbp)
      ((reg_all hm3 bkp (.tail _ (.tail _ (.head _)))).trans hB.r15)
      ((reg_all hm3 bkp (.tail _ (.head _))).trans hA.r12)
      (w256_of hm3 hwf (by rw [brg]; rfl) rfl b88 hA.r8),
      (reg_of hm3 bax).trans vud, (reg_of hm3 b13).trans vum, (reg_of hm3 bbx).trans v64,
      (reg_of hm3 bcx).trans l20, fun e => ht0 (by rw [e]; rfl)⟩)

end

end

end X86.Pilot.NC35TurnBlkHead
