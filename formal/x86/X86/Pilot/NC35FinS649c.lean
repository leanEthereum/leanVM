module

public import X86.Pilot.NC35FinKit2
public import X86.Pilot.NC35FinWalks
public import X86.Pilot.NC35FinRingRow
import all X86.Pilot.NC35FinWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): a claim's store

Back from `dot` (684, `C684`): the claim's element of the row set to `dot`'s result (`dv`), R8, R9, R10 reloaded,
to the next claim (649), the next pattern (633) or the claims' end (702) (`step684`), `FB` carried through the
store by `NC35FinRingRow.fb_row`. `dot`'s result as `dotW` (`rv_dot`, `dotW_congr`); the branch conditions the
claim's walks share.
-/

namespace X86.Pilot.NC35FinS649c

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1 X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7 X86.Pilot.NC35FinDefs X86.Pilot.NC35FinKit X86.Pilot.NC35FinKit2
open X86.Pilot.NC35FinWalks X86.Pilot.NC35FinRingRow
open X86.Model
open X86.Pilot.FieldDot (xs)
open X86.Pilot.ReduceMap (red64)

@[expose] public section

/-! ## The walk back from `dot` -/

/-- Past the store: the registers, the row's element, the reloads. -/
def st684 (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 32) && kps S [.rbx, .rbp, .r13, .r15] && S.reg .r8 == some (.load 0 48 8) &&
    S.reg .r9 == some (.load 0 104 8) && S.reg .r10 == some (.load 0 96 8) &&
    S.reg .r14 == some (.bin .add .W64 (.lit 8) (.reg .r14)) && loadSym S.mem 1 0 8 == .reg .rax &&
    loadSym S.mem 1 8 8 == .reg .rdx && writesWithin S [(1, 0, 16)] && S.regions == [5920, 16]

theorem w684_ok : (st684 w684.S1 && st684 w684.S2 &&
    w684.S2.reg .rax == some (.bin .add .W64 (.load 0 288 8) (.lit 1))) = true := by
  decide +kernel

/-! ## Branch conditions -/

theorem gt_eval [Labels] (E : Env) (a b : Sym) :
    (SBool.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))).eval E =
      decide ((b.eval E).toNat < (a.eval E).toNat) := by
  simp only [SBool.eval, ultN, eqN]
  rw [← decide_not, ← decide_not, ← Bool.decide_and, decide_eq_decide]
  omega

theorem le_eval [Labels] (E : Env) (a b : Sym) : (SBool.or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)).eval E =
    decide ((a.eval E).toNat ≤ (b.eval E).toNat) := by
  simp only [SBool.eval, ultN, eqN]
  rw [← Bool.decide_or, decide_eq_decide]
  omega

theorem nult_eval [Labels] (E : Env) (a b : Sym) : (SBool.not (.cmp .ult .W64 a b)).eval E =
    decide ((b.eval E).toNat ≤ (a.eval E).toNat) := by
  simp only [SBool.eval, ultN]
  rw [← decide_not, decide_eq_decide]
  omega

theorem ult_eval [Labels] (E : Env) (a b : Sym) : (SBool.cmp .ult .W64 a b).eval E =
    decide ((a.eval E).toNat < (b.eval E).toNat) := by
  simp only [SBool.eval, ultN]

/-- The claims' loop test (`R14 + 8` against RBX). -/
theorem nx_eval [Labels] {E : Env} {n i : Nat} (hn : 8 * n < 2 ^ 64) (hi : i < n)
    (hbx : E.regs .rbx = BitVec.ofNat 64 (8 * n))
    (h14 : E.regs .r14 = BitVec.ofNat 64 (8 * i)) :
    (SBool.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 8) (.reg .r14))).eval E = decide (i + 1 = n) := by
  show CmpOp.apply .eq .W64 (E.regs .rbx) (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (E.regs .r14)) = _
  rw [hbx, h14, addN, eqN, lt64 hn, lt64 (by omega), decide_eq_decide]
  omega

/-- The patterns' loop test (frame 256 plus one against frame 512). -/
theorem pa_eval [Labels] {E : Env} {n p : Nat} (hn : n < 2 ^ 64) (hp : p < n)
    (h288 : E.load 0 288 8 = BitVec.ofNat 64 p)
    (h544 : E.load 0 544 8 = BitVec.ofNat 64 n) :
    (SBool.cmp .ult .W64 (.bin .add .W64 (.load 0 288 8) (.lit 1)) (.load 0 544 8)).eval E = decide (p + 1 < n) := by
  show CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (E.load 0 288 8) (BitVec.ofNat 64 1)) (E.load 0 544 8) = _
  rw [h288, h544, addN, ultN, lt64 hn, lt64 (by omega)]

/-! ## The row's element -/

theorem upd2_0 (q : Nat → BitVec 64) (c : Nat) (v : Nat → BitVec 64) : upd2 q c v (2 * c) = v 0 := by
  simp [upd2]

theorem upd2_1 (q : Nat → BitVec 64) (c : Nat) (v : Nat → BitVec 64) : upd2 q c v (2 * c + 1) = v 1 := by
  simp [upd2]

theorem upd2_ne (q : Nat → BitVec 64) (c : Nat) (v : Nat → BitVec 64) {a : Nat} (h0 : a ≠ 2 * c)
    (h1 : a ≠ 2 * c + 1) : upd2 q c v a = q a := by
  simp [upd2, h0, h1]

theorem shl4 (x : Nat) : BitVec.ofNat 64 x <<< (4 : Nat) = BitVec.ofNat 64 (16 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mul_mod,
    Nat.mul_comm]

/-! ## `dot`'s result -/

theorem xs_congr {n : Nat} {f g : Nat → BitVec 64} (h : ∀ i < n, f i = g i) : xs n f = xs n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show xs n f ^^^ f n = xs n g ^^^ g n
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

/-- `dotW` reads its words below `2 n`. -/
theorem dotW_congr (g : V) {a a' b b' : Nat → BitVec 64} {n : Nat} (c : Nat) (ha : ∀ x < 2 * n, a x = a' x)
    (hb : ∀ x < 2 * n, b x = b' x) : dotW g a b n c = dotW g a' b' n c := by
  unfold dotW
  by_cases h0 : n = 0
  · simp only [h0, ↓reduceIte]
  simp only [h0, ↓reduceIte]
  refine congr (congrArg (· ^^^ ·) (congr (congrArg red64 ?_) ?_)) ?_
  · refine xs_congr fun t ht => xs_congr fun e he => ?_
    rw [ha _ (by omega), ha _ (by omega), hb _ (by omega), hb _ (by omega)]
  · refine xs_congr fun t ht => xs_congr fun e he => ?_
    rw [ha _ (by omega), ha _ (by omega), hb _ (by omega), hb _ (by omega)]
  · refine xs_congr fun j hj => ?_
    rw [ha _ (by omega), ha _ (by omega), hb _ (by omega), hb _ (by omega)]

section
variable [XHost]

/-- **`dot`'s result as `dotW`** over its slices' words, its lengths equal. -/
theorem rv_dot (m : MachineData) {n : Nat} (hn : FieldDot.nOf m = n) (hm : FieldDot.mOf m = n) (c : Nat) :
    FieldDot.rv m c = dotW (FieldDot.gOf m) (fun x => word m.dmem (FieldDot.aP m + BitVec.ofNat 64 (8 * x)))
      (fun x => word m.dmem (FieldDot.bP m + BitVec.ofNat 64 (8 * x))) n c := by
  have hE : ∀ (P : BitVec 64) (i h : Nat),
      FieldDot.eW m.dmem P i h = word m.dmem (P + BitVec.ofNat 64 (8 * (2 * i + h))) :=
    fun P i h => by unfold FieldDot.eW; rw [show 16 * i + 8 * h = 8 * (2 * i + h) by omega]
  unfold FieldDot.rv FieldDot.part FieldDot.vsum FieldDot.pw FieldDot.tprod FieldDot.nb dotW
  rw [hn, hm]
  by_cases h0 : n = 0
  · simp only [h0, or_self, ↓reduceIte]
  simp only [h0, or_self, ↓reduceIte, hE, Nat.add_zero]

end

variable [AllocModel] [XHost]

/-! ## Back from `dot` -/

/-- Claim `c`'s range cut to the task's: its start and its end. -/
def rsOf (m : MachineData) (t c : Nat) : Nat := max (cS m c) (bS m t)
def reOf (m : MachineData) (t c : Nat) : Nat := min (cE m c) (bE m t)

/-- Claim `i` of pattern `p`'s `dot`, limb `cc`: the element `clStep` stores. -/
def dv (m : MachineData) (t : Nat) (q : Nat → BitVec 64) (p i cc : Nat) : BitVec 64 :=
  dotW (word128 m.dmem FieldMul.tableAddr) (fun a => ew m (gamP m (pcl m p i)) (16 * rsOf m t (pcl m p i) + 8 * a))
    (fun a => q (2 * (p * bL m t + (rsOf m t (pcl m p i) - bS m t)) + a))
    (reOf m t (pcl m p i) - rsOf m t (pcl m p i)) cc

omit [AllocModel] in
theorem clStep_dot {m : MachineData} {t : Nat} {q : Nat → BitVec 64} {p : Nat} {row : Nat → BitVec 64} {i : Nat}
    (h : rsOf m t (pcl m p i) < reOf m t (pcl m p i)) :
    clStep m t q p row i = upd2 row (pcl m p i) (dv m t q p i) := by
  unfold rsOf reOf at h
  simp only [clStep, h, ↓reduceIte]
  rfl

omit [AllocModel] in
theorem clStep_skip {m : MachineData} {t : Nat} {q : Nat → BitVec 64} {p : Nat} {row : Nat → BitVec 64} {i : Nat}
    (h : ¬rsOf m t (pcl m p i) < reOf m t (pcl m p i)) : clStep m t q p row i = row := by
  unfold rsOf reOf at h
  simp only [clStep, h, ↓reduceIte]

theorem nT_eq {m : MachineData} (hP : BP m) : nT m = clN m + 128 * rgN m := by
  have h16 := hP.nt16
  unfold nT nTW
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  show ((ew m (tmP m) 16).toNat + (ew m (tmP m) 64).toNat * (128 % 2 ^ 64) % 2 ^ 64) % 2 ^ 64 = _
  unfold clN rgN at *
  omega_only [h16]

/-- A pattern's claims' count times 8 is a word. -/
theorem pcN8 {m : MachineData} (hpre : Pre m) (hP : BP m) {p : Nat} (hlt : p < paN m) : 8 * pcN m p < 2 ^ 64 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  rcases Nat.eq_zero_or_pos (pcN m p) with h0 | h0
  · rw [h0]; decide
  have z := (hP.ro (.pcl p) hlt (by simp only [oAt]; omega_only [h0])).2.2.1
  have nw := (hP.ro (.pcl p) hlt (by simp only [oAt]; omega_only [h0])).2.1
  dsimp only [oAt] at z nw
  unfold Apart at z
  unfold NoWrap at nw
  omega_only [z, nw, g5]

/-- **Back from `dot`** (684) for claim `i` of pattern `p`, whose range meets the task's: RAX, RDX `dot`'s result;
R12 the claim, R13, R14, RBX the pattern's claims; frame 96 `q`'s chunk, 256 `p`. -/
structure C684 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (rc rp : BitVec 64) (p i : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 684)
  fb : FB m t d0 A rc rp st
  lt : p < paN m
  ilt : i < pcN m p
  dot : rsOf m t (pcl m p i) < reOf m t (pcl m p i)
  rax : st.data.regs.get64 .rax = dv m t (fS m t).q p i 0
  rdx : st.data.regs.get64 .rdx = dv m t (fS m t).q p i 1
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (pcl m p i)
  r13 : st.data.regs.get64 .r13 = pcP m p
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (8 * i)
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (8 * pcN m p)
  wc : WordsAt st.data.dmem (G m) (tbC m rp)
  wp : WordsAt st.data.dmem (G m) [(96, A.qp + BitVec.ofNat 64 (16 * (p * bL m t))), (256, BitVec.ofNat 64 p)]
  row : RowAt m st.data.dmem rp (rowPI m t (fS m t).q p i)

/-- **Back from `dot`** (684 to 649, 633 or 702): the element stored, the loops' tests. -/
theorem step684 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat}
    {d0 : DataMem} {A : Alc} {rc rp : BitVec 64} {p i : Nat} (st : MachineState)
    (hA : C684 k m t d0 A rc rp p i st) :
    Eventually stepX (fun st' => C649 k m t d0 A rc rp p (i + 1) st' ∨ C633 k m t d0 A rc rp (p + 1) st' ∨
      C702 k m t d0 A rc rp st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hF := hA.fb
  have hB := hF.bd
  have hk0 := hB.k0
  have hk : Kept m.dmem st.data.dmem := hk0.trans hB.kp
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hcl : pcl m p i < clN m := hP.pcl p hA.lt i hA.ilt
  have hnT := nT_eq hP
  have hcap := hF.rcap
  have hrc : rc ≠ 0 := fun e => by rw [e] at hcap; simp at hcap; omega_only [hcap, hcl, hnT]
  have hrb := hF.rb hrc
  have hrn := hrb.nw
  unfold NoWrap at hrn
  have hc16 : (rp + BitVec.ofNat 64 (16 * pcl m p i)).toNat = rp.toNat + 16 * pcl m p i :=
    toNat_add_ofNat _ _ (by omega_only [hrn, hcap, hcl, hnT])
  have hm1 : Mapped st.data.dmem (rp + BitVec.ofNat 64 (16 * pcl m p i)) 16 :=
    mapped_sub hrb.map hrb.nw (by omega_only [hc16]) (by omega_only [hc16, hcap, hcl, hnT])
  have hn1 : NoWrap (rp + BitVec.ofNat 64 (16 * pcl m p i)) 16 := by
    unfold NoWrap; omega_only [hc16, hrn, hcap, hcl, hnT]
  obtain ⟨hmF0, hnF0⟩ := mapF hpre hk0
  have ap := apart_fresh hmF0 hnF0 (by decide) hrb.fresh hrb.nw (by omega_only [hcap, hcl, hnT])
  unfold Apart at ap
  have fresh : ∀ q, InRange rp (16 * rc.toNat) q → d0.get? q = none := fun q h => by
    obtain ⟨j, hj, rfl⟩ := in_off h
    exact hrb.fresh j hj
  let E := Env.ofMachine st.data [(F m, 5920), (rp + BitVec.ofNat 64 (16 * pcl m p i), 16)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hmF, hnF⟩, ⟨hm1, hn1⟩] [ap, hc16, hcap, hcl, hnT]
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have ld : ∀ o v, (o, v) ∈ tbl m t A ∨ (o, v) ∈ cstT m ∨ (o, v) ∈ tbC m rp ∨
      (o, v) ∈ [(96, A.qp + BitVec.ofNat 64 (16 * (p * bL m t))), (256, BitVec.ofNat 64 p)] →
      E.load 0 (o + 32) 8 = v := fun o v h => by
    have ho : o + 32 + 8 ≤ 5920 := by
      rcases h with h | h | h | h <;>
        simp only [tbl, cstT, tbC, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h <;> omega
    rw [load_eq (r := 0) rfl hmF ho, f_g m o]
    rcases h with h | h | h | h
    · exact hB.ws (o, v) h
    · exact cst_ws hB.cst (o, v) h
    · exact hA.wc (o, v) h
    · exact hA.wp (o, v) h
  have hm : Match E S684 st.data := by
    match_with using [S684] [hrsp] [hal]
    rw [Env.base_eq (r := 1) rfl]
    show BinOp.apply .add .W64 (E.load 0 256 8) (BinOp.apply .shl .W64 (st.data.regs.get64 .r12)
      (BitVec.ofNat 64 4)) = _
    rw [show E.load 0 256 8 = rp from ld 224 rp (.inr (.inr (.inl (by simp [tbC])))), hA.r12]
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, shl4,
      BitVec.ofInt_ofNat, BitVec.add_zero]
  have l160 : E.load 0 160 8 = BitVec.ofNat 64 (nT m) :=
    (ld 128 _ (.inr (.inr (.inl (by simp [tbC]))))).trans (toN _)
  have hT64 : nT m < 2 ^ 64 := (nTW m).isLt
  have hc64 : pcl m p i < 2 ^ 64 := (ew m (pcP m p) (8 * i)).isLt
  ok_split w684_ok with s1 s2 s2ax
  have post : ∀ (S : SState) (st' : MachineState), Match E S st'.data → st684 S = true →
      FB m t d0 A rc rp st' ∧ WordsAt st'.data.dmem (G m) (tbC m rp) ∧
      WordsAt st'.data.dmem (G m) [(96, A.qp + BitVec.ofNat 64 (16 * (p * bL m t))), (256, BitVec.ofNat 64 p)] ∧
      RowAt m st'.data.dmem rp (rowPI m t (fS m t).q p (i + 1)) ∧
      st'.data.regs.get64 .r8 = tmP m ∧ st'.data.regs.get64 .r9 = BitVec.ofNat 64 (bE m t) ∧
      st'.data.regs.get64 .r10 = BitVec.ofNat 64 (bS m t) ∧ st'.data.regs.get64 .r13 = pcP m p ∧
      st'.data.regs.get64 .r14 = BitVec.ofNat 64 (8 * (i + 1)) ∧
      st'.data.regs.get64 .rbx = BitVec.ofNat 64 (8 * pcN m p) := by
    intro S st' hm' hS
    simp only [st684, Bool.and_eq_true, beq_iff_eq] at hS
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp, hkp⟩, h8⟩, h9⟩, h10⟩, h14⟩, hw0⟩, hw8⟩, hww⟩, hrg⟩ := hS
    have hf' := frR hm' hwf hww (r := 1) rfl (by decide)
    have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
    have hX : ∀ q, (∃ w ∈ [(1, 0, 16)], (rp + BitVec.ofNat 64 (16 * pcl m p i)).toNat + w.2.1 ≤ q.toNat ∧
        q.toNat < (rp + BitVec.ofNat 64 (16 * pcl m p i)).toNat + w.2.2) → InRange rp (16 * rc.toNat) q := by
      intro q hq
      have h := inLim (lo := 0) (hi := 16) (by decide) hq
      rw [hc16] at h
      rw [inRange_iff hrn]
      omega_only [h, hcap, hcl, hnT]
    have hsp' : rspOf st'.data = G m := (reg_of hm' hsp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hF' := fb_row hpre hF hrc hf' hX hk' hm'.df hsp' ((reg_all hm' hkp (q := .rbp) (by simp)).trans hB.rbp)
      ((reg_all hm' hkp (q := .r15) (by simp)).trans hB.r15)
    refine ⟨hF', ws_keep hpre hA.wc hf' [] (fun q h => .inr (out_frame hpre hk0 (.inl (fresh q (hX q h)))))
      [224, 128, 416, 512] rfl (by decide), ws_keep hpre hA.wp hf' [] (fun q h => .inr (out_frame hpre hk0
      (.inl (fresh q (hX q h))))) [96, 256] rfl (by decide), ?_, ?_, ?_, ?_,
      (reg_all hm' hkp (q := .r13) (by simp)).trans hA.r13, ?_, (reg_all hm' hkp (q := .rbx) (by simp)).trans hA.rbx⟩
    · rw [rowPI_succ, clStep_dot hA.dot]
      intro a ha
      have hw : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (rp + BitVec.ofNat 64 (16 * pcl m p i) + BitVec.ofNat 64 o) =
          (loadSym S.mem 1 o 8).eval E := fun o ho => hm'.word hwf (r := 1) (sz := 16) (by rw [hrg]; rfl) rfl ho
      by_cases h0 : a = 2 * pcl m p i
      · subst h0
        rw [upd2_0, show 8 * (2 * pcl m p i) = 16 * pcl m p i + 0 by omega, ← add_off, hw 0 (by decide), hw0]
        exact hA.rax
      by_cases h1 : a = 2 * pcl m p i + 1
      · subst h1
        rw [upd2_1, show 8 * (2 * pcl m p i + 1) = 16 * pcl m p i + 8 by omega, ← add_off, hw 8 (by decide), hw8]
        exact hA.rdx
      rw [upd2_ne _ _ _ h0 h1, hf'.word fun j hj hx => ?_]
      · exact hA.row a ha
      · rw [add_off] at hx
        have h := inLim (lo := 0) (hi := 16) (by decide) hx
        rw [hc16, toNat_add_ofNat _ _ (by omega_only [hrn, ha, hj, hcap])] at h
        omega_only [h, h0, h1, hj]
    · rw [reg_of hm' h8]; exact ld 16 (cw m 24) (.inr (.inl (by simp [cstT])))
    · rw [reg_of hm' h9]; exact ld 72 _ (.inl (by simp [tbl]))
    · rw [reg_of hm' h10]; exact ld 64 _ (.inl (by simp [tbl]))
    · rw [reg_of hm' h14]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .r14) = _
      rw [hA.r14, addN, show 8 + 8 * i = 8 * (i + 1) by omega]
  have hp8 := pcN8 hpre hP hA.lt
  have hpa : paN m < 2 ^ 64 := (ew m (tmP m) 40).isLt
  have l288 : E.load 0 288 8 = BitVec.ofNat 64 p := ld 256 _ (.inr (.inr (.inr (by simp))))
  have l544 : E.load 0 544 8 = BitVec.ofNat 64 (paN m) := ld 512 _ (.inr (.inr (.inl (by simp [tbC]))))
  have hnx := nx_eval (E := E) hp8 hA.ilt hA.rbx hA.r14
  have hpa' := pa_eval (E := E) hpa hA.lt l288 l544
  walk_open hp w684 hwf hA.pc hm [hA.r12, l160] [hcl, hnT, hT64, hc64] as st1 hm1 hc1 hpc1
  · obtain ⟨hF1, hwc1, hwp1, hrow1, h8, h9, h10, h13, h14, hbx⟩ := post _ _ hm1 s1
    have h : (!(SBool.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 8) (.reg .r14))).eval E) = true := hc1.1
    rw [hnx] at h
    have hi1 : i + 1 < pcN m p := by
      have := hA.ilt; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h; omega_only [this, h]
    exact .done _ (.inl ⟨hpc1, hF1, hA.lt, hi1, h8, h9, h10, h13, h14, hbx, hwc1, hwp1, hrow1⟩)
  · obtain ⟨hF1, hwc1, -, hrow1, h8, h9, h10, -, -, -⟩ := post _ _ hm1 s2
    have h : (!(SBool.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 8) (.reg .r14))).eval E) = false := hc1.2.1
    rw [hnx] at h
    have hi1 : i + 1 = pcN m p := by simpa only [Bool.not_eq_false', decide_eq_true_eq] using h
    have h' : (SBool.cmp .ult .W64 (.bin .add .W64 (.load 0 288 8) (.lit 1)) (.load 0 544 8)).eval E = true := hc1.1
    rw [hpa'] at h'
    have hax : st1.data.regs.get64 .rax = BitVec.ofNat 64 (p + 1) := by
      rw [reg_of hm1 s2ax]
      show BinOp.apply .add .W64 (E.load 0 288 8) (BitVec.ofNat 64 1) = _
      rw [l288, addN]
    refine .done _ (.inr (.inl ⟨hpc1, hF1, of_decide_eq_true h', hax, h8, h9, h10, hwc1, ?_⟩))
    rw [rowP_succ, ← hi1]; exact hrow1
  · obtain ⟨hF1, -, -, hrow1, h8, -, -, -, -, -⟩ := post _ _ hm1 s2
    have h : (!(SBool.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 8) (.reg .r14))).eval E) = false := hc1.2.1
    rw [hnx] at h
    have hi1 : i + 1 = pcN m p := by simpa only [Bool.not_eq_false', decide_eq_true_eq] using h
    have h' : (SBool.cmp .ult .W64 (.bin .add .W64 (.load 0 288 8) (.lit 1)) (.load 0 544 8)).eval E = false :=
      hc1.1
    rw [hpa'] at h'
    have hp1 : p + 1 = paN m := by have := hA.lt; have := of_decide_eq_false h'; omega_only [this, hA.lt]
    refine .done _ (.inr (.inr ⟨hpc1, hF1, h8, ?_⟩))
    rw [rowClaims_eq, ← hp1, rowP_succ, ← hi1]; exact hrow1

end

end X86.Pilot.NC35FinS649c
