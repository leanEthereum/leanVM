/-
  Rv64mc.Proof.Layout.BytecodeAb

  `Flushes::bytecode` keeps a lower bound on its value's regions: `BytecodeF`'s functional contract with `self`
  holding `fl` at `N` (`FlushesAbove.FlushesAb`) and `N` at most `NEXT` in its precondition, and `self` holding the
  result at `N` in its postcondition. The run is `BytecodeF`'s, with `counted` taken at `N` (`CountedAb`): the
  operands reach the `Flushes` only through `counted`'s `concat`, which copies them, so they need no bound.

  ## Main definitions

  * `PreN`, `PostN`, `SpecN`, `KPre2N`, `KPost2N`

  ## Main results

  * `kspecN`, `abAt`, `at68N`, `at52N`, `totalN`
-/

import Rv64mc.Proof.Layout.BytecodeF
import Rv64mc.Proof.Layout.CountedAb

namespace Rv64mc.Proof.Layout.BytecodeAb

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (FormT FormsT)
open Rv64mc.Proof.Layout.PairT (FlushesT OutT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.ConcatFormT (Acc Slots Saved SliceFT buf_live out_cases keepM)
open Rv64mc.Proof.Layout.ConcatFormF (SliceV AccV formIn_lo srcEx_of)
open Rv64mc.Proof.Layout.FormInKeep (formIn_keep)
open Rv64mc.Proof.Layout.AddScaledVals (add_add formIn_mono)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.BytecodeT (PreT PostT preS_eq PreS cnt_pre postF post7 blk out_of thru)
open Rv64mc.Gen.Verifier.Layout.Flushes.Bytecode (Link tmpl d_c8_d6dfd6bc_words)
open LeanVM.Protocol.Verifier (Form Flushes)
open Rv64mc.Proof.Layout.FlushesAbove (FlushesAb flushesAb_keep)
open Rv64mc.Proof.Layout.BytecodeF (PreF PostF sfx bytecode_eq SEPreS SEPostS se_specS accV_stepT kvals ops_at
  sePre_elim cnt_eq)

variable {env : Env}

/-- **The precondition at a bound**: `BytecodeF.PreF`, `self` holding `fl` at `N`, `N` at most `NEXT`. -/
def PreN (env : Env) (N : Nat) (fl : Flushes) (ops : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreF env fl ops regs m ∧ FlushesAb env N m (regs .x10) fl ∧ N ≤ (env.next m).toNat

/-- **The postcondition at a bound**: `BytecodeF.PostF`, `self` holding the result at `N`. -/
def PostN (env : Env) (N : Nat) (fl : Flushes) (ops : List Form) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostF env fl ops regs m r' m' ∧
    FlushesAb env N m' (regs .x10) (Model.FlushesRust.bytecode fl 0 (regs .x11).toNat (regs .x12).toNat ops)

/-- **`Flushes::bytecode`'s functional total contract at a bound.** -/
def SpecN (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ N fl ops, HoldsT env p i need (PreN env N fl ops) (PostN env N fl ops) OutT AbortStop

/-- `counted`'s precondition at a bound and its total one, sealed. -/
@[irreducible] def KPre2N (env : Env) (N : Nat) (fl : Flushes) (pre : List Form) (counter : Form)
    (suffix : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  CountedAb.PreN env N fl pre counter suffix regs m ∧ CountedT.PreT env regs m

/-- `counted`'s postcondition at a bound and its footprint one, sealed. -/
@[irreducible] def KPost2N (env : Env) (N : Nat) (fl : Flushes) (pre : List Form) (counter : Form)
    (suffix : List Form) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  CountedAb.PostN env N fl pre counter suffix regs m r' m' ∧ CountedFootT.PostF env regs m r' m'

theorem kspecN {p : Lprog (Op Reg) Reg} {i need : Nat} (h : CountedAb.SpecN env p i need)
    (h' : CountedFootT.SpecF env p i need) (N : Nat) (fl : Flushes) (pre : List Form) (counter : Form)
    (suffix : List Form) :
    HoldsT env p i need (KPre2N env N fl pre counter suffix) (KPost2N env N fl pre counter suffix) OutT
      AbortStop := by
  unfold KPre2N KPost2N; exact (h N fl pre counter suffix).and_both h'

theorem kPost2N_foot {N : Nat} {fl : Flushes} {pre suffix : List Form} {counter : Form} {regs r' : Reg → Word}
    {m m' : MachineState} (h : KPost2N env N fl pre counter suffix regs m r' m') :
    BytecodeT.KPostF env regs m r' m' := by
  unfold KPost2N at h; unfold BytecodeT.KPostF; exact h.2

theorem kPost2N_flushes {N : Nat} {fl : Flushes} {pre suffix : List Form} {counter : Form} {regs r' : Reg → Word}
    {m m' : MachineState} (h : KPost2N env N fl pre counter suffix regs m r' m') {a : Word} (ha : regs .x10 = a)
    {k : Nat} (hk : (regs .x13).toNat = k) :
    FlushesAb env N m' a (Model.FlushesRust.counted fl pre counter k suffix) := by
  unfold KPost2N at h; rw [← ha, ← hk]; exact h.1.2

/-- **`self` at `counted`'s call, at a bound**: the frame from the entry keeps `self`'s value and its bound. -/
theorem abAt {N : Nat} {m m5 : MachineState} {top : Word} {regs : Reg → Word} {fl : Flushes}
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (hlim : env.stackLimit.toNat + 160 ≤ top.toNat)
    (hW : Windows env top m) (F5 : env.Frame top Tactic.F m m5) (hFl : FlushesAb env N m (regs .x10) fl)
    (hN : N ≤ (env.next m).toNat) :
    (∀ R' : Reg → Word, R' .x10 = regs .x10 → FlushesAb env N m5 (R' .x10) fl) ∧ N ≤ (env.next m5).toNat := by
  obtain ⟨⟨hV1, hV2, ⟨ha1, ha2⟩, -⟩, -, -, -, -⟩ := hpre
  rw [h2] at ha1
  have hlay := env.layout
  have htl := hW.top_le
  have k0 := keepM (by omega) F5
  refine ⟨fun R' s10 => ?_, by have := F5.1; omega⟩
  rw [s10]
  exact flushesAb_keep hV1 hV2 hFl F5.1 (fun x hx => k0 x (.inl hx)) (fun x l1 l2 => k0 x (.inr (by omega)))


section Tail

variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needK : Nat} (hnK : 160 + Constant.need ≤ need) (hnC : 160 + needC ≤ need)
    (hnN : 160 + needK ≤ need)
    (hdrop : Runtime.DropT.DropSpecT env p L.dropGlueVecForm.idx 0)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {N : Nat} {fl : Flushes} {ops : List Form}
    (hcnt : HoldsT env p L.counted.idx needK
      (KPre2N env N fl [Model.constantRust Model.sepBytecodeRust, Model.colRust 0 0]
        (Model.colRust (regs .x11).toNat 1)
        (sfx (regs .x12) ops))
      (KPost2N env N fl [Model.constantRust Model.sepBytecodeRust, Model.colRust 0 0]
        (Model.colRust (regs .x11).toNat 1)
        (sfx (regs .x12) ops)) OutT AbortStop)
    {needS : Nat} (hnS : 160 + needS ≤ need)
    (hse : HoldsT env p L.specExtend.idx needS (SEPreS env [Model.constantRust (Model.gpowRust (regs .x12))] ops)
      (SEPostS env [Model.constantRust (Model.gpowRust (regs .x12))] ops) SpecExtendFormT.OutT AbortStop)
    (hk : ∀ r' m', HoldsT.post env (PostN env N fl ops) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m) (hFl : FlushesAb env N m (regs .x10) fl)
    (hN : N ≤ (env.next m).toNat)
include hp hL hnK hnC hnN hdrop hconst hcol hcnt hnS hse hk hstop hneed hW h16 h2 hpre hFl hN

omit hnS hse in

set_option rv_sym.heap true in
/-- **From the vector's second `spec_extend`** (instruction 136): `BytecodeF.at68F` at a bound. -/
theorem at68N :
    ∀ R M M0 n c, (R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x11 ∧ R .x9 = regs .x10 ∧
        Saved regs R) → Slots M top ret regs → env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      Acc env M0 M (top + 18446744073709551528#64) n c →
      AccV env M (top + 18446744073709551528#64) c (sfx (regs .x12) ops) → (sfx (regs .x12) ops).length = n →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 136, ret, top⟩ :: rest, R, M⟩ := by
  intro R M M0 n c hR hsl hF hS hcd hA hV hn
  have hP' : True → PreT env regs m := fun _ => hpre
  have hFl' : True → FlushesAb env N m (regs .x10) fl := fun _ => hFl
  have hN' : True → N ≤ (env.next m).toNat := fun _ => hN
  have hsl' : True → Slots M top ret regs := fun _ => hsl
  have hF' : True → env.Frame top Tactic.F m M := fun _ => hF
  have hA' : True → Acc env M0 M (top + 18446744073709551528#64) n c := fun _ => hA
  have hV' : True → AccV env M (top + 18446744073709551528#64) c (sfx (regs .x12) ops) := fun _ => hV
  have hnx : (env.next m).toNat ≤ (env.next M).toNat := hF.1
  have hnx' : (env.next M).toNat ≤ env.heapEnd.toNat := hF.2.1
  have hk' := hk
  clear hpre hsl hF hA hk hV hFl hN
  rv_introT hR
  rv_symT hp with [hL, hnK, hnC, hnN] using [hdrop, hconst (Model.ofLimbsW (4#64, 0#64)), hcol, hcnt]
  all_goals
    have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
    obtain ⟨C5, F5, k5⟩ := cnt_pre (hP' trivial) h2 hW h16 hlim (hF' trivial) (hA' trivial) hret1_14 hret2_14
      hret3_14 hret3_16 ⟨hret3_17, hret3_18⟩ rfl hret4_14 hret4_16 ⟨hret4_17, hret4_18⟩ rfl hret5_14 hret5_16
      ⟨hret5_17, hret5_18⟩ rfl
    have V5 := kvals (hP' trivial) h2 hW hlim (hF' trivial) (hA' trivial) (hV' trivial) hn (hFl' trivial).toIn hret1_14
      hret2_14 hret3_14 hret3_16 rfl hret4_14 hret4_16 rfl hret5_14 hret5_16 rfl
    obtain ⟨A5, N5⟩ := abAt (hP' trivial) h2 hlim hW F5 (hFl' trivial) (hN' trivial)
  · unfold KPre2N CountedAb.PreN CountedF.PreF
    refine ⟨⟨⟨C5 _ ?_ ?_ ?_ ?_ ?_ ?_, V5 _ ?_ ?_ ?_ ?_ ?_⟩, A5 _ ?_, N5⟩, C5 _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    all_goals rfl
  all_goals
    obtain ⟨k6, F6, P6⟩ := postF (hP' trivial) h2 hW hlim F5 hret6_14 (kPost2N_foot hret6_16) rfl
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ :=
      (hsl' trivial).keep (by omega) fun x l1 l2 => (k6 x l1 l2).trans (k5 x l1 l2)
  · exact t1
  · obtain ⟨F7, P7⟩ := post7 (hP' trivial) h2 hlim F6 (P6 _) hret7_14
    have Fl6 := kPost2N_flushes hret6_16 rfl (k := (regs .x11).toNat) rfl
    have Fl7 : FlushesAb env N m7 (regs .x10) (Model.FlushesRust.bytecode fl 0 (regs .x11).toNat (regs .x12).toNat ops)
        := by
      obtain ⟨⟨-, -, ⟨ha1, ha2⟩, -⟩, -, -, -, -⟩ := hP' trivial
      rw [h2] at ha1
      have t160 := top_sub (top := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
      have hlay := env.layout
      have k7 := thru hret7_14 (by omega) fun _ h => h.elim
      have hFF := (P6 (fun _ => 0#64)).1.1
      rw [bytecode_eq]
      exact flushesAb_keep hFF.1 hFF.2.1 Fl6 hret7_14.1 (fun b hb => k7 b (.inl hb))
        fun b h1 h2 => k7 b (.inr (by omega))
    exact ⟨⟨rfl, t2, t3, t4, t5, t6, t7, t8, rfl, rfl, rfl, rfl, rfl⟩, F7, hret7_15, ⟨P7, Fl7.toIn⟩, Fl7⟩


set_option rv_sym.heap true in
/-- **From the join after the buffer's `alloc`** (instruction 52): `BytecodeF.at52F` at a bound. -/
theorem at52N :
    ∀ R M M3 (B q l : Word), (R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x11 ∧ R .x9 = regs .x10 ∧
        R .x18 = B ∧ R .x19 = l ∧ R .x20 = q ∧ Saved regs R) → Slots M top ret regs →
      env.Frame top Tactic.F m M3 → env.Frame top Tactic.F M3 M → env.Static M → M.code = m.code →
      M3.code = m.code → SliceFT env M3 top B 1#64 → SliceFT env M3 top q l →
      SliceV env M3 B 1#64 [Model.constantRust (Model.gpowRust (regs .x12))] → SliceV env M3 q l ops →
      (R .x21).toNat = l.toNat + 1 → (R .x21).toNat * 24 < 2 ^ 63 →
      env.Fresh M3 M (R .x10) ((R .x21).toNat * 24) → (R .x10).toNat % 8 = 0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩ := by
  have h68 := at68N hp hL hnK hnC hnN hdrop hconst hcol hcnt hk hstop hneed hW h16 h2 hpre hFl hN
  intro R M M3 B q l hR hsl hF3 hFM hS hcd hcd3 hB hq hBv hqv hc hc63 hfr hal
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by simp only [Constant.need] at hnK; omega
  have hW3 : Windows env top M3 := hW.after hcd3 hF3.1
  have hlay := env.layout
  have hE := hW.heapEnd_le
  have htl := hW.top_le
  have hBw : B.toNat + 24 ≤ 0xc0000000 := by
    rcases hB with h | ⟨hw, -, -⟩
    · exact absurd h (by decide)
    · unfold InWin at hw; simp only [show (1#64).toNat = 1 from rfl] at hw; omega
  have hBr : (B + 24#64).toNat = B.toNat + 24 * (1#64).toNat := by
    rw [toNat_add_ofNat (by omega)]; rfl
  have hql := ConcatFormT.slice_lt hq hE
  obtain ⟨hA0, hF0, hS0, hk0⟩ := ConcatFormT.hdr_ok (by omega) h16 hW3 hFM hS hc63 (.inr ⟨hfr, hal⟩)
  have hsl0 := hsl.keep (by omega) hk0
  have hc0 : (ConcatFormT.hdr M top (R .x21) (R .x10)).code = m.code := by
    simp only [ConcatFormT.hdr, MachineState.code_setMem]; exact hcd
  have hk3 := keepM (by omega) hF0
  rw [hc] at hA0
  have e88 : (top + 18446744073709551528#64).toNat = top.toNat - 88 := top_sub (k := 88) rfl (by omega)
  have hV0 : AccV env (ConcatFormT.hdr M top (R .x21) (R .x10)) (top + 18446744073709551528#64) (l.toNat + 1) [] :=
    ⟨by simpa using BitVec.isLt _, fun k hk => absurd hk (by simp)⟩
  have hB' : True → SliceFT env M3 top B 1#64 := fun _ => hB
  have hq' : True → SliceFT env M3 top q l := fun _ => hq
  have hBv' : True → SliceV env M3 B 1#64 [Model.constantRust (Model.gpowRust (regs .x12))] := fun _ => hBv
  have hqv' : True → SliceV env M3 q l ops := fun _ => hqv
  have hV0' : True → AccV env (ConcatFormT.hdr M top (R .x21) (R .x10)) (top + 18446744073709551528#64)
      (l.toNat + 1) [] := fun _ => hV0
  have hF3' : True → env.Frame top Tactic.F m M3 := fun _ => hF3
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := Nat.le_trans hF3.1 hFM.1
  have hMx : (env.next M).toNat ≤ env.heapEnd.toNat := hFM.2.1
  clear hk0 hsl hfr hc hc63 hB hq hF3 hFM hBv hqv hV0
  rv_introT hR
  rv_symT hp stop [136] with [hL] using [hse]
  · unfold SEPreS
    rw [ite_eq_left (by exact hA0.2.1)]
    refine ⟨sePre_elim (BytecodeT.se_pre hW3 hlim hA0 hk3 hF0.1 hF0.2.1 (hB' trivial)
      (by rw [show (1#64).toNat = 1 from rfl]; omega) ?_ ?_ ?_ ?_), srcEx_of hA0 (hB' trivial) (hBv' trivial) hk3
      hF0.1 (by rw [show (1#64).toNat = 1 from rfl]; omega) (by exact cnt_eq rfl hBr) rfl rfl⟩
    all_goals first | rfl | exact hBr
  · have P1 := hret1_16
    unfold SEPostS at P1
    rw [ite_eq_left (by exact hA0.2.1)] at P1
    obtain ⟨hA1, hF1, hsl1⟩ := BytecodeT.call_post (l := 1) hW3 hlim hsl0 hF0 hA0 (by omega) hret1_14
      (by unfold ConcatFormT.SEPost; exact P1.1) rfl rfl hBr
    have l1 := hA1.2.1
    unfold SEPreS
    rw [ite_eq_right (fun h => by have e : (vecLen m1 (top + 18446744073709551528#64)).toNat = 0 := h; omega)]
    refine ⟨sePre_elim (BytecodeT.se_pre hW3 hlim hA1 (keepM (by omega) hF1) hF1.1 hF1.2.1 (hq' trivial) (by omega)
      ?_ ?_ ?_ ?_), srcEx_of hA1 (hq' trivial) (hqv' trivial) (keepM (by omega) hF1) hF1.1 (by omega)
      (by exact cnt_eq rfl (ConcatFormT.sh24 hql)) rfl rfl⟩
    · rfl
    · rfl
    · rfl
    · exact ConcatFormT.sh24 hql
  · have P1 := hret1_16
    unfold SEPostS at P1
    rw [ite_eq_left (by exact hA0.2.1)] at P1
    obtain ⟨hA1, hF1, hsl1⟩ := BytecodeT.call_post (l := 1) hW3 hlim hsl0 hF0 hA0 (by omega) hret1_14
      (by unfold ConcatFormT.SEPost; exact P1.1) rfl rfl hBr
    have hV1 := accV_stepT (fs := [Model.constantRust (Model.gpowRust (regs .x12))]) (hW := hW3) (hlim := by omega)
      (hA := hA0) (hV := hV0' trivial) (hacc := rfl) (hH := e88) (r10 := rfl) (hF := hF0) (hFs := hret1_14)
      (hP := P1) (hcnt := by rw [cnt_eq rfl hBr]; rfl)
      (hroom := by simp only [List.length_cons, List.length_nil]; omega)
    have l1 := hA1.2.1
    have P2 := hret2_16
    unfold SEPostS at P2
    rw [ite_eq_right (fun h => by have e : (vecLen m1 (top + 18446744073709551528#64)).toNat = 0 := h; omega)] at P2
    obtain ⟨hA2, hF2, hsl2⟩ := BytecodeT.call_post (l := l.toNat) hW3 hlim hsl1 hF1 hA1 (by omega) hret2_14
      (by unfold ConcatFormT.SEPost; exact P2.1) rfl rfl (ConcatFormT.sh24 hql)
    have hlo := (hqv' trivial).1
    have hV2 := accV_stepT (fs := ops) (hW := hW3) (hlim := by omega) (hA := hA1) (hV := hV1) (hacc := by simp)
      (hH := e88) (r10 := rfl) (hF := hF1) (hFs := hret2_14) (hP := P2)
      (hcnt := by rw [cnt_eq rfl (ConcatFormT.sh24 hql)]; omega) (hroom := by omega)
    exact h68 _ _ M3 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsl2
      ((hF3' trivial).trans hF2 (by omega) fun _ h => h.elim) hret2_15 (hret2_17.trans (hret1_17.trans hc0)) hA2
      hV2 (by simp [sfx]; omega)

end Tail

/-- The precondition at a bound, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreNS (env : Env) (N : Nat) (fl : Flushes) (ops : List Form) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreN env N fl ops regs m

theorem preNS_eq {N : Nat} {fl : Flushes} {ops : List Form} : PreNS env N fl ops = PreN env N fl ops := by
  unfold PreNS; rfl

set_option rv_sym.heap true in
/-- **`Flushes::bytecode` returns `Model.FlushesRust.bytecode` at a bound**, given its bound's word in the static
    data. -/
theorem totalN (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd : DataRef.InData env [(L.d_c8_d6dfd6bc, d_c8_d6dfd6bc_words)])
    {need needA needG needH needC needS needK : Nat} (hnA : 160 + needA ≤ need) (hnG : 160 + needG ≤ need)
    (hnK : 160 + Constant.need ≤ need) (hnH : 160 + needH ≤ need) (hnC : 160 + needC ≤ need)
    (hnS : 160 + needS ≤ need) (hnN : 160 + needK ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hgpow : GpowT.specT env p L.gpow.idx needG)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hhe : Aborts env p L.handleError.idx needH)
    (hseF : SpecExtendFormF.SpecF env p L.specExtend.idx needS)
    (hdrop : Runtime.DropT.DropSpecT env p L.dropGlueVecForm.idx 0)
    (hcol : ColAlT.colSpecT env p L.col.idx needC)
    (hcnt : CountedFootT.SpecF env p L.counted.idx needK) (hcntN : CountedAb.SpecN env p L.counted.idx needK)
    (hpanic : Aborts env p L.panicNounwindFmt.idx 0) : SpecN env p i need := by
  intro N fl ops
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hw1 := hd.words (List.mem_cons_self ..)
  suffices h : HoldsT env p i need (PreNS env N fl ops) (PostN env N fl ops) OutT AbortStop by
    rwa [preNS_eq] at h
  rv_autoT hp stop [54] with [hL, hw1] using [hal', hgpow, hpanic]
  have hN0 : PreN env N fl ops regs m := by rw [← preNS_eq]; exact hpre_6
  have hP0 := hN0.1
  have hP : PreT env regs m := hP0.1
  have hFlN : True → FlushesAb env N m (regs .x10) fl := fun _ => hN0.2.1
  have hNN : True → N ≤ (env.next m).toNat := fun _ => hN0.2.2
  clear hN0
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by simp only [Constant.need] at hnK; omega
  have hw13 := hP.2.2.2.2.1.1
  have ha13 : (regs .x13).toNat % 8 = 0 := hP.2.2.2.2.1.2.1.2.1
  unfold InWin at hw13
  simp only [Layouts.Vec.byteSize] at hw13
  have x8 : (regs .x13 + 8#64).toNat = (regs .x13).toNat + 8 := toNat_add_ofNat (by omega)
  have x16 : (regs .x13 + 16#64).toNat = (regs .x13).toNat + 16 := toNat_add_ofNat (by omega)
  have A14 := hret1_14
  have A16 := hret1_16
  have A17 := hret1_17
  have A18 := hret1_18
  have A19 := hret1_19
  have G14 := hret3_14
  have G18 := hret3_18
  obtain ⟨rA, hrA⟩ : ∃ rA, rA = r1 := ⟨_, rfl⟩
  subst hrA
  rv_symT hp stop [104] with [hL, hw1] using [hconst (Model.gpowRust (regs .x12)), hal', hhe]
  all_goals try exact (Layout.CloneFormsT.data_ok hpre_8 hd (List.mem_cons_self ..) (by decide)).1
  all_goals try exact (Layout.CloneFormsT.data_ok hpre_8 hd (List.mem_cons_self ..) (by decide)).2
  all_goals
    obtain ⟨hsl0, hF0, hS0, hc0, hn0⟩ :=
      ConcatFormT.saved_ok (top := top) (ret := ret) (regs := regs) (by omega) hpre_5 hpre_4
    simp only [ConcatFormT.saved] at hsl0 hF0 hS0 hc0 hn0
    have hblk := blk (B := rA .x10) hP hpre_2 hpre_8 hlim hsl0 hF0 A14 A16 A17 A18 G14 hret1_14 ?rc hret1_16
      ⟨hret1_17, hret1_18⟩
    case rc => rfl
    obtain ⟨sl3, F3, hB, hq, hlen⟩ := hblk
    have k0 := keepM (by omega) F3
    have hso : top.toNat ≤ (regs .x13).toNat := hpre_2 ▸ hP.2.2.2.1.1
    have e8 : MachineState.getMem m1 (regs .x13 + 8#64) = MachineState.getMem m (regs .x13 + 8#64) :=
      k0 _ (.inr (by rw [x8]; omega))
    have e16 : MachineState.getMem m1 (regs .x13 + 16#64) = MachineState.getMem m (regs .x13 + 16#64) :=
      k0 _ (.inr (by rw [x16]; omega))
    rw [e8, e16] at hq
    rw [e16] at hlen
    obtain ⟨h24, h63⟩ := ConcatFormT.sz24 hc_2
    have hS1 : (MachineState.getMem m (regs .x13 + 16#64) + 1#64).toNat =
        (MachineState.getMem m (regs .x13 + 16#64)).toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]; omega
  · exfalso
    have := congrArg BitVec.toNat hc
    rw [h24, hS1, show (0#64).toNat = 0 from rfl] at this
    omega
  · rw [h24]; omega
  · rw [h24] at hret2_18
    have t160 := top_sub (top := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
    have x2 := hret2_14.2.1
    have hlay := env.layout
    have htl := hpre_8.top_le
    have hna := hpre_8.nextAddr_ge
    have hcnt2 := kspecN hcntN hcnt N fl [Model.constantRust Model.sepBytecodeRust, Model.colRust 0 0]
      (Model.colRust (regs .x11).toNat 1) (sfx (regs .x12) ops)
    have hse2 := se_specS hseF [Model.constantRust (Model.gpowRust (regs .x12))] ops
    have hBv : SliceV env m1 (rA .x10) 1#64 [Model.constantRust (Model.gpowRust (regs .x12))] := by
      refine CountedF.sliceV_one ?_ (formIn_lo hret1_16 (by simp))
      rcases hB with h | ⟨hw, -, -⟩
      · exact absurd h (by decide)
      · unfold InWin at hw; simp only [show (1#64).toNat = 1 from rfl] at hw; omega
    have hqv := ops_at hP hpre_8 (by omega) F3 hP0.2.2
    refine at52N hp hL hnK hnC hnN hdrop hconst hcol hcnt2 hnS hse2 hk hstop hpre_3 hpre_8 hpre_7 hpre_2 hP
      (hFlN trivial) (hNN trivial) _ _ m1 _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (sl3.keep (by omega) fun x l1 l2 => fkeep hret2_14 (.inr (by omega)) (.inr (by omega))
        (fun e => by rw [e] at l1; omega) id)
      F3 ((Tactic.frame_refl hret1_14.2.1).trans hret2_14 (by omega) fun _ h => h.elim) hret2_15
      (hret2_19.trans (hret1_19.trans (G18.trans (A19.trans hc0))))
      (hret1_19.trans (G18.trans (A19.trans hc0))) hB hq hBv hqv ?_ ?_ ⟨hret2_16, ?_⟩ hret2_17
    · exact hS1
    · rw [Tactic.rf_get_x21, hS1]; omega
    · simp only [Tactic.rf_get_x21, Tactic.rf_get_x10] at hret2_18 ⊢; simp only [hS1] at hret2_18 ⊢; omega

end Rv64mc.Proof.Layout.BytecodeAb

/-- info: 'Rv64mc.Proof.Layout.BytecodeAb.totalN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BytecodeAb.totalN
