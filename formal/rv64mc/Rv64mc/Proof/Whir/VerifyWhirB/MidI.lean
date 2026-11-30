/-
  Rv64mc.Proof.Whir.VerifyWhirB.MidI

  The query loop's setup, head and basis in `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort proof
  (template steps 352 to 417, `VerifyWhirT.qs_ok`'s, `hd_ok`'s, `at_ok`'s, `ne_ok`'s and `bm_ok`'s). The spills
  overwrite no word `RB` reads (`rb_fst`); `Subspace::at` (`AtW`) spends `saN mu` of query `j`'s budget, its point
  `mu + 1` words; `novel_eval` (`NeW`) spends `neN F (mu + 1)` (`F ≤ 6 < 2^(mu + 1)`, both slices live); `base_mul`
  (`BmW`) allocates nothing, and `what[mu]`'s bound check passes by the point's `mu + 1` (its index the `mu` spill at
  `sp + 0x120`, in `VF`). `qs_okB` takes that spill and the rounds' length `F` beside `N8B`.

  ## Main definitions

  * `AtW`, `NeW`, `BmW`

  ## Main results

  * `get_ne`, `next_st`, `rb_fst`, `rb_st1`, `glen_eq`, `glen_qi`, `vf_mk`, `qs_okB`, `hd_okB`, `at_okB`, `ne_okB`,
    `bm_okB`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.MidLoopDefs
import Rv64mc.Proof.Whir.VerifyWhirB.MidD
import Rv64mc.Proof.Whir.SubspaceAtB
import Rv64mc.Proof.Whir.NovelEvalB

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirT (NM NX HS OP WS QW IT QD QE QH B0 A1 A2 A3 BaseM fr_store nm_st0 shl_m
  sliceKT_keep sl_of_vecT ownSlice_mono qd_keep it_st it_call it_refl fr_toNat' win8 win16 vecT_of3)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- `Subspace::at` with no abort and its heap use (`BoolB2a.subspaceAtW`'s form). -/
def AtW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (SubspaceAtB.PreB env)
    (fun r m r' m' => SubspaceAtT.PostT env r m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + SubspaceAtB.saBudget r m)
    (Spec.Whir.SretOut Layouts.Vec.byteSize)

/-- `novel_eval` with no abort and its heap use (`BoolB2a.novelEvalW`'s form). -/
def NeW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (NovelEvalB.PreB env)
    (fun r m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + NovelEvalB.neBudget r m)

/-- `base_mul` allocating nothing (`BoolB1a.baseMulW`'s form). -/
def BmW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun _ _ => True)
    (fun r m r' m' => Spec.Field.BaseMul.Post r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- A frame word of the spilled memory, read through the stores. -/
local macro "rd" : tactic =>
  `(tactic| simp (disch := decide) only [BitVec.reduceAdd, getMem_setMem_off, MachineState.getMem_setMem_eq])

/-- A store into the frame at a word `RB` does not read misses a word it reads. -/
theorem get_ne {M : MachineState} {top c d v : Word}
    (hd : d.toNat < 18446744073709551016 ∨ NX d.toNat ∨ 18446744073709551368 ≤ d.toNat)
    (h1 : 18446744073709551016 ≤ c.toNat) (h2 : c.toNat < 18446744073709551368) (hc : ¬ NX c.toNat) :
    (M.setMem (top + d) v).getMem (top + c) = M.getMem (top + c) := by
  refine MachineState.getMem_setMem_ne fun e => ?_
  have e' : c = d := by simpa using e
  subst e'
  rcases hd with h | h | h
  · omega
  · exact hc h
  · omega

/-- A store into the frame keeps `NEXT`. -/
theorem next_st {env : Env} {M : MachineState} {top c v : Word} (hc : 18446744073709550912 ≤ c.toNat)
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) : env.next (M.setMem (top + c) v) = env.next M :=
  Env.next_setMem_stack (by rw [BitVec.toNat_add]; have := c.isLt; omega)

/-- **`RB` across stores into the stack** (a `Frame` from `top` keeping `NEXT`) agreeing on the level's frame words
    outside `NX`. -/
theorem rb_fst {env : Env} {top fp : Word} {regs : Reg → Word} {N0 lv a k : Nat} {M X : MachineState}
    (h : RB env top regs fp N0 lv a k M) (hG : VecT env M (top + 18446744073709551320#64) 80)
    (hF : env.Frame top Tactic.F M X) (hn : env.next X = env.next M)
    (hk : ∀ c : Word, 18446744073709551016 ≤ c.toNat → c.toNat < 18446744073709551368 → ¬ NX c.toNat →
      X.getMem (top + c) = M.getMem (top + c)) :
    RB env top regs fp N0 lv a k X :=
  rb_keep_nx h hG hF.1 (by rw [hn]) (folds_frame h.2.2 hF fun _ h => h.elim) hk (buf_frame hG hF fun _ h => h.elim)

/-- **`RB` across one store into the frame** at a word it does not read. -/
theorem rb_st1 {env : Env} {top fp : Word} {regs : Reg → Word} {N0 lv a k : Nat} {M : MachineState} {d v : Word}
    (h : RB env top regs fp N0 lv a k M) (hG : VecT env M (top + 18446744073709551320#64) 80)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (h1 : 18446744073709550912 ≤ d.toNat)
    (hd : d.toNat < 18446744073709551016 ∨ NX d.toNat ∨ 18446744073709551368 ≤ d.toNat) :
    RB env top regs fp N0 lv a k (M.setMem (top + d) v) :=
  rb_fst h hG (fr_store (Env.Frame.refl hnx) (by rw [BitVec.toNat_add]; have := d.isLt; omega)
    (by rw [BitVec.toNat_add]; have := d.isLt; omega)) (next_st h1 hlim) fun _ c1 c2 c3 => get_ne hd c1 c2 c3

/-- **`glued`'s length bound** at a memory agreeing on its length word. -/
theorem glen_eq {top : Word} {regs : Reg → Word} {lv : Nat} {M X : MachineState} (h : GLen top regs lv M)
    (e : X.getMem (top + 18446744073709551336#64) = M.getMem (top + 18446744073709551336#64)) :
    GLen top regs lv X := by
  obtain ⟨-, -, -, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 X
  obtain ⟨-, -, -, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  simp only [BitVec.reduceAdd] at lX lM
  unfold GLen at h ⊢
  rw [lX, e, ← lM]
  exact h

/-- **`glued`'s length bound carried** between memories `IT` relates to the query's start (424 is not in `QW`). -/
theorem glen_qi {env : Env} {ret top : Word} {regs : Reg → Word} {m X0 M X : MachineState} {lv : Nat}
    (h : GLen top regs lv M) (hIM : IT env ret top regs m X0 M) (hIX : IT env ret top regs m X0 X) :
    GLen top regs lv X :=
  glen_eq h ((hIX.2.2.2.2 _ (by decide) (by decide)).trans (hIM.2.2.2.2 _ (by decide) (by decide)).symm)

/-- **The level's values** at a memory agreeing with `M` on their frame words, the queries' slice spilled. -/
theorem vf_mk {env : Env} {top : Word} {regs : Reg → Word} {lv : Nat} {M X : MachineState} {q20 q23 : Word}
    (hF : (M.getMem (top + 18446744073709551064#64)).toNat = FOf (LOf regs) lv)
    (hlv : (M.getMem (top + 18446744073709551064#64)).toNat = 0 ∨
      (M.getMem (top + 18446744073709551072#64)).toNat + 16 * (M.getMem (top + 18446744073709551064#64)).toNat ≤
        (env.next M).toNat)
    (hmu : (M.getMem (top + 18446744073709551000#64)).toNat = muOf regs lv) (hq : q23.toNat = qOf regs lv)
    (hql : q23.toNat = 0 ∨ q20.toNat + 8 * q23.toNat ≤ (env.next M).toNat)
    (hwq : (M.getMem (top + 18446744073709551504#64)).toNat = qOf regs lv)
    (hwl : (M.getMem (top + 18446744073709551504#64)).toNat = 0 ∨
      (M.getMem (top + 18446744073709551496#64)).toNat + 16 * (M.getMem (top + 18446744073709551504#64)).toNat ≤
        (env.next M).toNat)
    (hsub : (vecLen M (top + 18446744073709551232#64)).toNat = muOf regs lv + 1 ∧
      (vecLen M (top + 18446744073709551256#64)).toNat = muOf regs lv + 1)
    (hR : (vecLen M (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv)
    (hm12 : (M.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv) (hn : env.next X = env.next M)
    (k : ∀ c : Word, (c = 18446744073709551064#64 ∨ c = 18446744073709551072#64 ∨ c = 18446744073709551000#64 ∨
      c = 18446744073709551504#64 ∨ c = 18446744073709551496#64 ∨ c = 18446744073709551248#64 ∨
      c = 18446744073709551272#64 ∨ c = 18446744073709551360#64) → X.getMem (top + c) = M.getMem (top + c))
    (k928 : X.getMem (top + 18446744073709550928#64) = q23)
    (k936 : X.getMem (top + 18446744073709550936#64) = q20)
    (k1200 : X.getMem (top + 18446744073709551200#64) = M.getMem (top + 18446744073709551200#64)) :
    VF env top regs lv X := by
  obtain ⟨-, -, -, -, l1M⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 M
  obtain ⟨-, -, -, -, l1X⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 X
  obtain ⟨-, -, -, -, l2M⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 M
  obtain ⟨-, -, -, -, l2X⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 X
  obtain ⟨-, -, -, -, l3M⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
  obtain ⟨-, -, -, -, l3X⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 X
  simp only [BitVec.reduceAdd] at l1M l1X l2M l2X l3M l3X
  have e1 := k _ (.inl rfl)
  have e2 := k _ (.inr (.inl rfl))
  have e3 := k _ (.inr (.inr (.inl rfl)))
  have e4 := k _ (.inr (.inr (.inr (.inl rfl))))
  have e5 := k _ (.inr (.inr (.inr (.inr (.inl rfl)))))
  have e6 := k _ (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  have e7 := k _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have e8 := k _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))
  rw [l1M] at hsub
  rw [l2M] at hsub
  rw [l3M] at hR
  unfold VF
  rw [hn, k928, k936, k1200, l1X, l2X, l3X, e1, e2, e3, e4, e5, e6, e7, e8]
  exact ⟨hF, hlv, hmu, hq, hql, hwq, hwl, hsub.1, hsub.2, hR, hm12⟩

set_option rv_sym.heap true in
/-- **The query loop's setup with no abort** (steps 352 to 373): `merkle`'s `Err` to the exit, the spills (missing
    `RB`'s words), no query past the loop with `kE` left, else the loop's head at query `0` with `kJ 0`, the values
    and the rows. -/
theorem qs_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hql : ∀ R X, QLB env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 748, ret, top⟩ :: rest, R, X⟩)
    (hqe : ∀ R X, QEB env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1036, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, N8B env ret top regs m fp N0 lv R X ∧ (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
        (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 704, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨⟨h2, h19, h26, h22, h27⟩, hq, hRd, hN, hS, hOP, hWS, hT30, hV⟩, hRB, hgr, hF, hmu, hx23,
    hwq, hrows, hsub, hlv, hqv, hwl, hgl⟩, hm12, hR4⟩
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 h19
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := hstk
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27
    (And.intro hS (And.intro hOP (And.intro hWS (And.intro hT30 (And.intro hq (And.intro hV
    (And.intro hRB (And.intro hgr (And.intro hF (And.intro hmu (And.intro hx23 (And.intro hwq (And.intro hrows
    (And.intro hsub (And.intro hlv (And.intro hqv (And.intro hwl (And.intro hm12 (And.intro hR4
    hgl))))))))))))))))))))))))
  clear hN hRd h26 h22 h27 hS hOP hWS hT30 hq hV hB hRB hgr hF hmu hx23 hwq hrows hsub hlv hqv hwl hm12 hR4 hgl
  rv_symT hp stop [1250, 748, 1036] with [hlim]
  all_goals
    obtain ⟨hN, hRd, h26, h22, h27, hS, hOP, hWS, hT30, hq, hV, hRB, hgr, hF, hmu, hx23, hwq, hrows, hsub, hlv,
      hqv, hwl, hm12, hR4, hgl⟩ := hX.down
    have hlay := env.layout
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
    have h704 : 704 ≤ top.toNat := by omega
  · exact hexit _ _ ⟨rfl, hN.lv.base⟩
  all_goals
    obtain ⟨n1, x1⟩ := nm_st0 (c := 18446744073709551216#64) (v := R Reg.x27) hN hO0 hlim (by decide) (by decide)
      (.inr (.inl (by decide)))
    obtain ⟨n2, x2⟩ := nm_st0 (c := 18446744073709550936#64) (v := R Reg.x20) n1 hO0 hlim (by decide) (by decide)
      (.inl (by decide))
    obtain ⟨n3, x3⟩ := nm_st0 (c := 18446744073709550928#64) (v := R Reg.x23) n2 hO0 hlim (by decide) (by decide)
      (.inl (by decide))
    obtain ⟨-, -, cA, pA, lA⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
    obtain ⟨-, -, cR, pR, lR⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
    simp only [BitVec.reduceAdd] at cA pA lA cR pR lR
  · have hRB' : RB env top regs fp N0 lv (FOf (LOf regs) lv) (kE regs m lv)
        (((M.setMem (top + 18446744073709551216#64) (R Reg.x27)).setMem (top + 18446744073709550936#64)
          (R Reg.x20)).setMem (top + 18446744073709550928#64) (R Reg.x23)) := by
      refine rb_mono (rb_fst hRB hN.lv.g.1 ?_ ?_ fun c c1 c2 c3 => ?_) (by unfold kQ kE; omega)
      · repeat' (first | exact Env.Frame.refl hnM | refine fr_store ?_ ?_ ?_)
        all_goals tn
      · simp (disch := first | decide | assumption) only [next_st]
      · simp (disch := first | decide | assumption) only [get_ne]
    have hgr' : Ground (((M.setMem (top + 18446744073709551216#64) (R Reg.x27)).setMem
        (top + 18446744073709550936#64) (R Reg.x20)).setMem (top + 18446744073709550928#64) (R Reg.x23))
        (regs .x10) false := by
      unfold Ground at hgr ⊢
      simp (disch := first | decide | assumption) only [get_slot_hi]
      exact hgr
    have hVF : VF env top regs lv (((M.setMem (top + 18446744073709551216#64) (R Reg.x27)).setMem
        (top + 18446744073709550936#64) (R Reg.x20)).setMem (top + 18446744073709550928#64) (R Reg.x23)) :=
      vf_mk hF hlv hmu hx23 hqv hwq hwl hsub hR4 hm12 (by rw [x3, x2, x1])
        (fun c hc => by rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rd) (by rd) (by rd) (by rd)
    refine hqe _ _ ⟨⟨rfl, rfl, n3, ?_, ?_, ?_, ?_, ?_, ?_⟩, hRB', hgr', hVF, glen_eq hgl (by rd)⟩
    · unfold HS at hS ⊢; rd; exact hS
    · unfold OP at hOP ⊢; rd; exact ownSlice_mono hOP (by rw [x3, x2, x1])
    · unfold WS at hWS ⊢; rd; exact hWS
    · rd; exact hT30
    · rd; exact hq
    · obtain ⟨-, -, -, -, lA'⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64
        (((M.setMem (top + 18446744073709551216#64) (R Reg.x27)).setMem (top + 18446744073709550936#64)
          (R Reg.x20)).setMem (top + 18446744073709550928#64) (R Reg.x23))
      simp only [BitVec.reduceAdd] at lA'
      rw [lA']; rd; rw [h27, lA]
  obtain ⟨n4, x4⟩ := nm_st0 (c := 18446744073709551008#64) (v := R Reg.x20 + R Reg.x23 <<< 3) n3 hO0 hlim
    (by decide) (by decide) (.inl (by decide))
  obtain ⟨n5, x5⟩ := nm_st0 (c := 18446744073709551056#64)
    (v := M.getMem (top + 18446744073709551408#64) + M.getMem (top + 18446744073709551416#64) <<< 4) n4 hO0 hlim
    (by decide) (by decide) (.inr (.inl (by decide)))
  obtain ⟨n6, x6⟩ := nm_st0 (c := 18446744073709551048#64)
    (v := M.getMem (top + 18446744073709551496#64) + M.getMem (top + 18446744073709551504#64) <<< 4) n5 hO0 hlim
    (by decide) (by decide) (.inr (.inl (by decide)))
  gen_mem
  have hxn : env.next X = env.next M := by rw [← hXe, x6, x5, x4, x3, x2, x1]
  have hRBX : RB env top regs fp N0 lv (FOf (LOf regs) lv) (kJ regs m lv 0) X := by
    refine rb_mono (rb_fst hRB hN.lv.g.1 ?_ hxn fun c c1 c2 c3 => ?_) (by unfold kQ kJ kE; rw [Nat.sub_zero]; omega)
    · rw [← hXe]
      repeat' (first | exact Env.Frame.refl hnM | refine fr_store ?_ ?_ ?_)
      all_goals tn
    · rw [← hXe]
      simp (disch := first | decide | assumption) only [get_ne]
  have hgrX : Ground X (regs .x10) false := by
    unfold Ground at hgr ⊢
    rw [← hXe]
    simp (disch := first | decide | assumption) only [get_slot_hi]
    exact hgr
  have hVFX : VF env top regs lv X :=
    vf_mk hF hlv hmu hx23 hqv hwq hwl hsub hR4 hm12 hxn
      (fun c hc => by rw [← hXe]; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rd)
      (by rw [← hXe]; rd) (by rw [← hXe]; rd) (by rw [← hXe]; rd)
  obtain ⟨-, -, -, pR', lR'⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 X
  obtain ⟨-, -, -, -, lA'⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  simp only [BitVec.reduceAdd] at pR' lR' lA'
  obtain ⟨hv, hk⟩ := hV hc_1
  obtain ⟨hrq, hrl⟩ := hrows hc_1
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hk
  obtain ⟨-, -, -, pW, lW⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  simp only [BitVec.reduceAdd] at pW lW
  have hsl := sl_of_vecT (by omega) hv hnM
  have hlv' : (vecLen M (top + 18446744073709551400#64)).toNat = 0 ∨ env.Live M
      (vecPtr M (top + 18446744073709551400#64)) (16 * (vecLen M (top + 18446744073709551400#64)).toNat) := by
    obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := hv
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
    rcases hb with hb | ⟨-, hb, -⟩
    · exact .inl (by omega)
    · refine .inr ?_
      unfold Env.Live at hb ⊢
      have := Nat.mul_le_mul_left 16 hl
      omega
  rw [pW, lW] at hsl hlv'
  have hw0 : ∀ a : Word, a.toNat + 8 ≤ (env.next M).toNat → X.getMem a = M.getMem a := fun a ha => by
    rw [← hXe]
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
  have hrw : ∀ k < (M.getMem (top + 18446744073709551416#64)).toNat,
      X.getMem (M.getMem (top + 18446744073709551408#64) + BitVec.ofNat 64 (16 * k) + 8#64) =
        M.getMem (M.getMem (top + 18446744073709551408#64) + BitVec.ofNat 64 (16 * k) + 8#64) := by
    intro k hk'
    rcases hlv' with h | hlv'
    · omega
    rcases hsl with h | ⟨h1, -⟩
    · omega
    unfold Env.Live at hlv'
    unfold InWin at h1
    have es : (M.getMem (top + 18446744073709551408#64) + BitVec.ofNat 64 (16 * k)).toNat =
        (M.getMem (top + 18446744073709551408#64)).toNat + 16 * k := toNat_add_ofNat (by omega)
    have es8 : (M.getMem (top + 18446744073709551408#64) + BitVec.ofNat 64 (16 * k) + 8#64).toNat =
        (M.getMem (top + 18446744073709551408#64)).toNat + 16 * k + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega), es]
    exact hw0 _ (by omega)
  have hRW : RowsW regs lv X (M.getMem (top + 18446744073709551408#64))
      (M.getMem (top + 18446744073709551416#64)).toNat :=
    ⟨hrq, fun k hk' => by rw [hrw k hk']; exact hrl k (hrq ▸ hk')⟩
  have e0 : ∀ x : Word, x + BitVec.ofNat 64 (8 * 0) = x := fun x => by simp
  have e0' : ∀ x : Word, x + BitVec.ofNat 64 (16 * 0) = x := fun x => by simp
  have hlA : vecLen X (top + 18446744073709551296#64) = vecLen M (top + 18446744073709551296#64) := by
    rw [lA', lA, ← hXe]; rd
  refine hql _ _ ⟨0, (M.getMem (top + 18446744073709551416#64)).toNat, M.getMem (top + 18446744073709551408#64),
    ⟨rfl, rfl, h26.trans (by rw [pR', pR, ← hXe]; rd), h22.trans (by rw [lR', lR, ← hXe]; rd),
    by show R Reg.x20 = _; rw [← hXe]; rd; rw [e0], by show M.getMem (top + 18446744073709551408#64) = _; rw [e0'],
    by show M.getMem (top + 18446744073709551496#64) = _; rw [← hXe]; rd; rw [e0'], ?_, Nat.zero_le _,
    Nat.zero_le _, ?_, ?_, ?_, ⟨?_, fun k hk' => ?_⟩, by rw [← hXe]; exact n6, ?_, ?_, ?_, ?_, ?_,
    by rw [hlA, ← hXe]; rd; rw [h27, lA]⟩, hRBX, hgrX, hVFX, hRW, glen_eq hgl (by rw [← hXe]; rd)⟩
  all_goals rw [← hXe]
  all_goals try rd
  · exact Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  · rw [shl_m]; rfl
  · rw [shl_m]; rfl
  · rw [shl_m]; rfl
  · rcases hlv' with h | hlv'
    · exact .inl h
    rcases hsl with h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr ⟨h1, h2, by unfold Env.Live at hlv' ⊢; rw [x6, x5, x4, x3, x2, x1]; exact hlv'⟩
  · rw [hXe]
    rcases hlv' with h | hlv'
    · omega
    rcases hsl with h | ⟨h1, -⟩
    · omega
    unfold Env.Live at hlv'
    unfold InWin at h1
    have es : (M.getMem (top + 18446744073709551408#64) + BitVec.ofNat 64 (16 * k)).toNat =
        (M.getMem (top + 18446744073709551408#64)).toNat + 16 * k := toNat_add_ofNat (by omega)
    have es8 : (M.getMem (top + 18446744073709551408#64) + BitVec.ofNat 64 (16 * k) + 8#64).toNat =
        (M.getMem (top + 18446744073709551408#64)).toNat + 16 * k + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega), es]
    exact sliceKT_keep (hk k hk') (hw0 _ (by omega)) (hw0 _ (by omega)) (by rw [hxn])
  · unfold HS at hS ⊢; rd; exact hS
  · unfold OP at hOP ⊢; rd; exact ownSlice_mono hOP (by rw [x6, x5, x4, x3, x2, x1])
  · unfold WS at hWS ⊢; rd; exact hWS
  · exact hT30
  · exact hq

set_option rv_sym.heap true in
/-- **The query loop's head with no abort** (steps 374 to 390): past the loop with `kE` left, or the spills (missing
    `RB`'s words) and loads to `Subspace::at`'s call with `kJ j`. -/
theorem hd_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv j nw : Nat} {wp : Word}
    {X0 : MachineState}
    (hqe : ∀ R X, QEB env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1036, ret, top⟩ :: rest, R, X⟩)
    (hok : ∀ R X, B0B env ret top regs m fp N0 lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 782, ret, top⟩ :: rest, R, X⟩) :
    ∀ R, QHB env ret top regs m fp N0 lv j nw wp R X0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 748, ret, top⟩ :: rest, R, X0⟩ := by
  rintro R ⟨⟨h2, h19, h26, h22, h9, h18, h27, hD⟩, hRB, hgr, hVF, hRW, hgl⟩
  have hB := hD.2.2.2.2.2.2.2.1.lv.base
  have hG := hD.2.2.2.2.2.2.2.1.lv.g.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h19 (And.intro h9 (And.intro h18 h27)))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := hstk
  have hX := PLift.up (And.intro hD (And.intro h26 (And.intro h22 (And.intro hRB (And.intro hgr
    (And.intro hVF (And.intro hRW (And.intro hG hgl))))))))
  clear hD h26 h22 hRB hgr hVF hRW hG hgl
  rv_symT hp stop [1036, 782] with [hlim]
  all_goals
    obtain ⟨⟨d1, d2, d3, d4, d5, d6, ⟨w1, w2⟩, hQ⟩, h26, h22, hRB, hgr, hVF, hRW, hG, hgl⟩ := hX.down
    have hlay := env.layout
    have h704 : 704 ≤ top.toNat := by omega
  · exact hqe _ _ ⟨⟨rfl, rfl, hQ⟩, rb_mono hRB (by unfold kJ; omega), hgr, hVF, hgl⟩
  · exact hqe _ _ ⟨⟨rfl, rfl, hQ⟩, rb_mono hRB (by unfold kJ; omega), hgr, hVF, hgl⟩
  all_goals
    have hjw : j < nw := by
      refine Nat.lt_of_le_of_ne d2 fun h => hc_1 ?_
      subst h; exact d5.symm
    have hjg : j < (X0.getMem (top + 18446744073709551504#64)).toNat := by
      refine Nat.lt_of_le_of_ne d3 fun h => hc ?_
      rw [d6, ← h]
    obtain ⟨-, -, -, hWS, -, hq, -⟩ := id hQ
    unfold WS at hWS
    unfold InducedWeightT.SliceN at hWS hq
    have hwr : InWin env wp (16 * nw) ∧ wp.toNat % 8 = 0 := by
      rcases w1 with h | ⟨a1, a2, -⟩
      · omega
      · exact ⟨a1, a2⟩
    have hww : InWin env (X0.getMem (top + 18446744073709551496#64))
        (16 * (X0.getMem (top + 18446744073709551504#64)).toNat) ∧
        (X0.getMem (top + 18446744073709551496#64)).toNat % 8 = 0 := by
      rcases hWS with h | h
      · omega
      · exact h
    have hwq : InWin env (X0.getMem (top + 18446744073709550936#64))
        (8 * (X0.getMem (top + 18446744073709550928#64)).toNat) ∧
        (X0.getMem (top + 18446744073709550936#64)).toNat % 8 = 0 := by
      rcases hq with h | h
      · omega
      · exact h
    have L1 := win16 hwr.1 hwr.2 hjw hW
    have L2 := win16 hww.1 hww.2 hjg hW
    have L3 := win8 hwq.1 hwq.2 d1 hW
  · exact L1.1.1
  · exact L1.1.2
  · exact L1.2.1
  · exact L1.2.2
  · exact L3.1
  · exact L3.2
  · exact L2.1.1
  · exact L2.1.2
  · exact L2.2.1
  · exact L2.2.2
  have hwl : (wp + BitVec.ofNat 64 (16 * j)).toNat + 16 ≤ (env.next X0).toNat := by
    rcases w1 with h | ⟨a1, -, a3⟩
    · omega
    · unfold Env.Live at a3
      rw [toNat_add_ofNat (by have := a1.lt; omega)]; omega
  have k2 : ∀ a v1 v2 : Word, a.toNat + 8 ≤ (env.next X0).toNat →
      ((X0.setMem (top + 18446744073709551208#64) v1).setMem (top + 18446744073709551192#64) v2).getMem a =
        X0.getMem a := fun a v1 v2 ha => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
  have e8 : (wp + BitVec.ofNat 64 (16 * j) + 8#64).toNat = (wp + BitVec.ofNat 64 (16 * j)).toNat + 8 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  refine hok _ _ ⟨⟨rfl, rfl, rfl, rfl, k2 _ _ _ (by omega), k2 _ _ _ (by omega), rfl, rfl, h26, h22, hjw, hjg,
    ⟨d1, d2, d3, d4, d5, d6, ⟨w1, w2⟩, hQ⟩, ?_⟩, ?_, ?_, hVF, hRW, glen_eq hgl (by rd)⟩
  · exact it_st (it_st (it_st (it_st (it_refl hB) hO0 hlim (by decide) (by decide)) hO0 hlim (by decide)
      (by decide)) hO0 hlim (by decide) (by decide)) hO0 hlim (by decide) (by decide)
  · refine rb_fst hRB hG ?_ ?_ fun c c1 c2 c3 => ?_
    · repeat' (first | exact Env.Frame.refl hnM | refine fr_store ?_ ?_ ?_)
      all_goals tn
    · simp (disch := first | decide | assumption) only [next_st]
    · simp (disch := first | decide | assumption) only [get_ne]
  · unfold Ground at hgr ⊢
    simp (disch := first | decide | assumption) only [get_slot_hi]
    exact hgr

set_option rv_sym.heap true in
/-- **`Subspace::at` with no abort** (steps 391, 392) into `sp + 0x210`: `saN mu` of query `j`'s budget (the
    subspace's roots `mu + 1`, at the query's start), its point the shorter of the roots and inverses, `mu + 1`. -/
theorem at_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA : Nat} (hnA : 704 + needA ≤ need) (hat : AtW env p L.«at».idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv j nw : Nat} {wp : Word}
    {X0 : MachineState}
    (hok : ∀ R X, A1B env ret top regs m fp N0 lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 786, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, B0B env ret top regs m fp N0 lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 782, ret, top⟩ :: rest, R, X⟩ := by
  rintro R X ⟨⟨h2, h9, h18, h27, h25, h23, h10, h11, h26, h22, hjw, hjg, hD, hI⟩, hRB, hgr, hVF, hRW, hgl⟩
  obtain ⟨-, -, -, -, -, -, -, hN, -⟩ := qd_keep hD hI
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hs1 := hN.s1
  have hs2 : VecT env X (top + 18446744073709551232#64 + 24#64) 8 := by rw [BitVec.add_assoc]; exact hN.s2
  have hG := hN.lv.g.1
  clear hN
  have hlay := env.layout
  have h704 : 704 ≤ top.toNat := by omega
  -- the subspace's roots and inverses, `mu + 1` each, read at the query's start
  obtain ⟨-, -, -, -, -, -, -, v1, v2, -⟩ := id hVF
  obtain ⟨-, -, -, -, l1⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 X0
  obtain ⟨-, -, -, -, l2⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 X0
  simp only [BitVec.reduceAdd] at l1 l2
  rw [l1] at v1
  rw [l2] at v2
  have hr1 : (X.getMem (top + 18446744073709551248#64)).toNat = muOf regs lv + 1 := by
    rw [hI.2.2.2.2 _ (by decide) (by decide)]; exact v1
  have hr2 : (X.getMem (top + 18446744073709551272#64)).toNat = muOf regs lv + 1 := by
    rw [hI.2.2.2.2 _ (by decide) (by decide)]; exact v2
  have hq : j < qOf regs lv := hRW.1 ▸ hjw
  have hk := kJ_succ (m := m) hq
  have hfit : (env.next X).toNat + saN (muOf regs lv) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hRB.2.2
    rw [hk] at hb
    generalize kA regs m lv j = P at hb
    generalize saN (muOf regs lv) = S at hb ⊢
    omega
  have hR := And.intro h2 (And.intro h10 h11)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro hRB (And.intro hgr
    (And.intro hVF (And.intro hRW hgl))))))))
  clear hD hI h26 h22 hRB hgr hVF hRW hgl
  rv_symT hp stop [786] with [hL, hlim] using [hat]
  all_goals
    obtain ⟨hD, hI, h26, h22, hRB, hgr, hVF, hRW, hgl⟩ := hX.down
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hs1.2.2
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hs2.2.2
  · rw [saN_eq (by
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hr1)]
    exact hfit
  have e440 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
  have hb1 := hret1_24
  rw [saN_eq (by
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hr1)] at hb1
  have R1 := rb_frame (k' := kA regs m lv j) hRB hG hret1_14 (fun b hb => by
      simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize, e440] at hb; omega)
    (by
      rw [hk]; generalize kA regs m lv j = P
      generalize saN (muOf regs lv) = S at hb1 ⊢; omega) h704
    fun a h1 h2 _ => keep1_1 a (Tactic.le_of_toNat (by tn)) fun ho => by
      simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize, e440] at ho; omega
  have gr1 : Ground m1 (regs .x10) false := by
    unfold Ground at hgr ⊢
    rw [keep1_1 _ (Tactic.le_of_toNat (by tn)) fun ho => by
      simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize, e440] at ho; omega]
    exact hgr
  have hl1 : (vecLen m1 (top + 18446744073709551440#64)).toNat = muOf regs lv + 1 := by
    rw [hret1_22]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [hr1, hr2, Nat.min_self]
  refine hok _ _ ⟨⟨rfl, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD,
    it_call hI hO0 hlim hret1_14 hret1_25 hret1_15 (fun a ha => .inl ?_) keep1_1,
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, ?_⟩, ⟨R1, gr1, hVF, hRW, ?_⟩, hl1⟩
  · simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Vec.byteSize, e440] at ha
    unfold QW; omega
  · have := hI.2.2.1
    rcases hret1_23 with h | h
    · exact .inl h
    · exact .inr (by omega)
  · have e336 : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
    refine glen_eq hgl (keep1_1 _ (Tactic.le_of_toNat (by rw [e336]; tn)) fun ho => ?_)
    simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Vec.byteSize, e440, e336] at ho; omega

set_option rv_sym.heap true in
/-- **`novel_eval` with no abort** (steps 393 to 400) of `high` (`F ≤ 6 < 2^(mu + 1)` elements, live from the
    level's values) at `Subspace::at`'s point (`mu + 1` words, live): `neN F (mu + 1)`. -/
theorem ne_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 704 + needE ≤ need) (hne : NeW env p L.novelEval.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv j nw : Nat} {wp : Word}
    {X0 : MachineState}
    (hok : ∀ R X, A2B env ret top regs m fp N0 lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 802, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, A1B env ret top regs m fp N0 lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 786, ret, top⟩ :: rest, R, X⟩ := by
  rintro R X ⟨⟨h2, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, hI, hV, hV2⟩, ⟨hRB, hgr, hVF, hRW, hgl⟩,
    hlen⟩
  obtain ⟨-, -, -, -, -, -, -, hN, hS, -⟩ := qd_keep hD hI
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hsl := sl_of_vecT (by omega) hV hnM
  obtain ⟨-, -, -, pV, lV⟩ := Runtime.SavedT.hdr_at top 18446744073709551440#64 X
  simp only [BitVec.reduceAdd] at pV lV
  rw [pV, lV] at hsl
  unfold HS at hS
  have hG := hN.lv.g.1
  have hlay := env.layout
  have h704 : 704 ≤ top.toNat := by omega
  have hR := h2
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have kX : ∀ c : Word, 18446744073709550912 ≤ c.toNat → ¬ QW (c.toNat - 18446744073709550912) →
      X.getMem (top + c) = X0.getMem (top + c) := hI.2.2.2.2
  obtain ⟨vF, vH, -, -, -, -, -, -, -, -⟩ := id hVF
  have k64 := kX 18446744073709551064#64 (by decide) (by decide)
  have k72 := kX 18446744073709551072#64 (by decide) (by decide)
  have fF : (X.getMem (top + 18446744073709551064#64)).toNat = FOf (LOf regs) lv := by rw [k64]; exact vF
  have hhP : (X.getMem (top + 18446744073709551064#64)).toNat = 0 ∨ Runtime.WinB.Placed env X
      (X.getMem (top + 18446744073709551072#64)) (16 * (X.getMem (top + 18446744073709551064#64)).toNat) := by
    rw [k64, k72]
    rcases vH with h | h
    · exact .inl h
    · exact .inr (.inl (by have := hI.2.2.1; omega))
  have fW : (X.getMem (top + 18446744073709551456#64)).toNat = muOf regs lv + 1 := by rw [← lV]; exact hlen
  have hwP : (X.getMem (top + 18446744073709551456#64)).toNat = 0 ∨ Runtime.WinB.Placed env X
      (X.getMem (top + 18446744073709551448#64)) (8 * (X.getMem (top + 18446744073709551456#64)).toNat) := by
    obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := id hV
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
    rw [← pV, ← lV]
    rcases hb with hb | ⟨-, hb, -⟩
    · exact .inl (by omega)
    · refine .inr (.inl ?_)
      unfold Env.Live at hb
      have := Nat.mul_le_mul_left 8 hl
      omega
  have hQ := hN.lv.w.2.2.2.2.2.2.2.1
  have hlvl := (xl_get hRB.1).2.2.1
  have h6 := (folds_le _ _ hlvl).2
  have hfs := fold_sum hlvl (DeriveConfigW.adm hQ).1
  have hpow : FOf (LOf regs) lv ≤ 2 ^ (muOf regs lv + 1) := by
    have h8 : 2 ^ 3 ≤ 2 ^ (muOf regs lv + 1) := Nat.pow_le_pow_right (by decide)
      (show 3 ≤ muOf regs lv + 1 by unfold muOf; omega)
    rw [show 2 ^ 3 = 8 from rfl] at h8
    omega
  have hfitN : (env.next X).toNat + neN (FOf (LOf regs) lv) (muOf regs lv + 1) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hRB.2.2
    unfold kA at hb
    generalize kJ regs m lv (j + 1) = K at hb
    generalize loN (leafN lv (FOf (LOf regs) lv)) = W at hb
    generalize neN (FOf (LOf regs) lv) (muOf regs lv + 1) = S at hb ⊢
    omega
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro h25 (And.intro h23 (And.intro hRB (And.intro hgr (And.intro hVF
    (And.intro hRW (And.intro hlen hgl))))))))))))))
  clear hD hI h26 h22 h9 h18 h27 h25 h23 hRB hgr hVF hRW hlen hgl
  rv_symT hp stop [802] with [hL, hlim] using [hne]
  all_goals
    obtain ⟨hD, hI, h26, h22, h9, h18, h27, h25, h23, hRB, hgr, hVF, hRW, hlen, hgl⟩ := hX.down
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [fF, fW]; exact hpow
  · rw [neN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact fF)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact fW)]
    exact hfitN
  have e912 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
  have kf : ∀ c : Word, 18446744073709550912 ≤ c.toNat → m1.getMem (top + c) = X.getMem (top + c) := fun c hc =>
    keep1_1 _ (Tactic.le_of_toNat (by have := fr_toNat' (top := top) hc (by omega); omega))
  have hb1 := hret1_16
  rw [neN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact fF)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact fW)] at hb1
  have R1 := rb_frame (k' := kL regs m lv j) hRB hG hret1_14 (fun _ h => h.elim)
    (by
      unfold kL kA
      generalize kJ regs m lv (j + 1) = K
      generalize loN (leafN lv (FOf (LOf regs) lv)) = W
      generalize neN (FOf (LOf regs) lv) (muOf regs lv + 1) = S at hb1 ⊢
      omega) h704
    fun a h1 h2 _ => keep1_1 a (Tactic.le_of_toNat (by tn))
  have gr1 : Ground m1 (regs .x10) false := by
    unfold Ground at hgr ⊢
    rw [keep1_1 _ (Tactic.le_of_toNat (by tn))]
    exact hgr
  obtain ⟨-, -, -, -, lV1⟩ := Runtime.SavedT.hdr_at top 18446744073709551440#64 m1
  simp only [BitVec.reduceAdd] at lV1
  have hl1 : (vecLen m1 (top + 18446744073709551440#64)).toNat = muOf regs lv + 1 := by
    rw [lV1, kf _ (by decide)]; exact fW
  refine hok _ _ ⟨⟨rfl, h9, h18, h27, h25, h23, h26, h22, (kf _ (by decide)).symm, (kf _ (by decide)).symm, hjw,
    hjg, hD, it_call hI hO0 hlim hret1_14 hret1_17 hret1_15 (fun _ h => h.elim) (fun a ha _ => keep1_1 a ha),
    vecT_of3 hV hret1_14.1 (kf _ (by decide)) (kf _ (by decide)) (kf _ (by decide))⟩,
    ⟨R1, gr1, hVF, hRW, glen_eq hgl (kf _ (by decide))⟩, hl1⟩

set_option rv_sym.heap true in
/-- **The basis element and the two products with no abort** (steps 401 to 417): `what[mu]` in bounds (the point's
    `mu + 1` words, `mu` spilled at `sp + 0x120` at the query's start), two `base_mul`s allocating nothing, then
    `ext_row` past level `0` (pc 836) or the inline lanes at level `0` (pc 864). -/
theorem bm_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needP : Nat} (hnB : 704 + needB ≤ need) (hnP : 704 + needP ≤ need)
    (hbm : BmW env p L.baseMul.idx needB) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv j nw : Nat} {wp : Word}
    {X0 : MachineState}
    (hok : lv ≠ 0 → ∀ R X, A3B env ret top regs m fp N0 lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 836, ret, top⟩ :: rest, R, X⟩)
    (hok0 : lv = 0 → ∀ R X, A3B env ret top regs m fp N0 lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 864, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, A2B env ret top regs m fp N0 lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 802, ret, top⟩ :: rest, R, X⟩ := by
  rintro R X ⟨⟨h2, h9, h18, h27, h25, h23, h26, h22, h19, h8, hjw, hjg, hD, hI, hV⟩,
    ⟨hRB, hgr, hVF, hRW, hgl⟩, hlen⟩
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hsl := sl_of_vecT (by omega) hV hnM
  obtain ⟨-, -, -, pV, lV⟩ := Runtime.SavedT.hdr_at top 18446744073709551440#64 X
  simp only [BitVec.reduceAdd] at pV lV
  rw [pV, lV] at hsl
  rw [lV] at hlen
  have hmu : (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv := by
    rw [hI.2.2.2.2 _ (by decide) (by decide)]; exact hVF.2.2.2.2.2.2.2.2.2.2
  have hlt : (X.getMem (top + 18446744073709551200#64)).toNat < (X.getMem (top + 18446744073709551456#64)).toNat := by
    omega
  have hG := (qd_keep hD hI).2.2.2.2.2.2.2.1.lv.g.1
  have hlay := env.layout
  have h704 : 704 ≤ top.toNat := by omega
  have hR := And.intro h2 (And.intro h19 h8)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro h25 (And.intro h23 (And.intro hRB (And.intro hgr (And.intro hVF
    (And.intro hRW hgl)))))))))))))
  clear hD hI h26 h22 h9 h18 h27 h25 h23 hV hRB hgr hVF hRW hgl
  rv_symT hp stop [836, 864] with [hL, hlim] using [hbm, hpb]
  all_goals
    obtain ⟨hD, hI, h26, h22, h9, h18, h27, h25, h23, hRB, hgr, hVF, hRW, hgl⟩ := hX.down
  · intro _ _ _ _ _ _
    exact absurd (BitVec.le_def.1 hc) (by omega)
  all_goals
    have hk : (X.getMem (top + 18446744073709551200#64)).toNat < (X.getMem (top + 18446744073709551456#64)).toNat :=
      by first | exact BitVec.lt_def.1 hc | exact BitVec.lt_def.1 hc_1
    have hw : InWin env (X.getMem (top + 18446744073709551448#64))
        (8 * (X.getMem (top + 18446744073709551456#64)).toNat) ∧
        (X.getMem (top + 18446744073709551448#64)).toNat % 8 = 0 := by
      rcases hsl with h | h
      · omega
      · exact h
    have LW := win8 hw.1 hw.2 hk hW
    rw [shl_m, show 2 ^ 3 = 8 from rfl] at *
  · exact LW.1
  · exact LW.2
  all_goals
    have I2 := it_call hI hO0 hlim hret2_14 hret2_18 hret2_15 (fun _ h => h.elim) (fun a ha _ => keep2_1 a ha)
    have hG2 := (qd_keep hD I2).2.2.2.2.2.2.2.1.lv.g.1
    have hn2 := I2.1.1.1.2.1
    have R2 := rb_frame (k' := kL regs m lv j) hRB hG hret2_14 (fun _ h => h.elim) (by have := hret2_17; omega) h704
      fun a h1 h2 _ => keep2_1 a (Tactic.le_of_toNat (by tn))
    have I3 := it_call (it_st I2 hO0 hlim (by decide) (by decide)) hO0 hlim hret3_14 hret3_18 hret3_15
      (fun _ h => h.elim) (fun a ha _ => keep3_1 a ha)
    have R3 := rb_frame (k' := kL regs m lv j) (rb_st1 R2 hG2 hn2 hlim (by decide) (by decide))
      (qd_keep hD (it_st I2 hO0 hlim (by decide) (by decide))).2.2.2.2.2.2.2.1.lv.g.1 hret3_14 (fun _ h => h.elim)
      (by
        have := hret3_17
        simp (disch := first | decide | assumption) only [next_st] at this ⊢
        omega) h704 fun a h1 h2 _ => keep3_1 a (Tactic.le_of_toNat (by tn))
    have gr3 : Ground m3 (regs .x10) false := by
      unfold Ground at hgr ⊢
      rw [keep3_1 _ (Tactic.le_of_toNat (by tn)), get_slot_hi (by decide) h704 htr,
        keep2_1 _ (Tactic.le_of_toNat (by tn))]
      exact hgr
    have hLw := (qd_keep hD hI).2.2.2.2.2.2.2.1.lv.w
    have hlv64 : lv < 18446744073709551616 := by
      have := hLw.2.1; have := (X.getMem (top + 18446744073709551016#64)).isLt; omega
    rw [hLw.1] at hc
    first | refine hok ?_ _ _ ?_ | refine hok0 ?_ _ _ ?_
    · first
        | (intro h0; apply hc; rw [h0])
        | (have e := congrArg BitVec.toNat hc
           simp only [BitVec.toNat_ofNat] at e
           omega)
    exact ⟨⟨rfl, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, I3⟩, R3, gr3, hVF, hRW, glen_qi hgl hI I3⟩

end Rv64mc.Proof.Whir.VerifyWhirB
