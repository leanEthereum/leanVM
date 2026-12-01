/-
  Rv64mc.Proof.Whir.VerifyWhirW.MidI

  The query loop's setup and head in `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof
  (template steps 352 to 390), the twins of `VerifyWhirB.qs_okB` and `hd_okB`, and the join invariants of the query's
  basis (`B0F` before `Subspace::at`, `A1F` after it, `A2F` after `novel_eval`), each its B twin with the values: at
  the query's start `X0` the level's values (`QV`), the rows, the run and the first `j` queries batched (`QIF`, as
  `MidDefs.A3F` states them), at the current memory the query's locals (`QLF`: the batched value spilled at
  `sp + 0x128`, `0x118`, the claim's first limb in `x24`, the query's word in `x21`, its weight at `sp + 0x110`,
  `0x108`).

  `merkle`'s `Err` ends a failing run with its payload (`N8F`); otherwise the queries are spilled, and the level's
  values are kept by the spills (`KR`, `qv_keep`: a memory agreeing on the heap, at or above `top` and on the frame
  words outside `QX`, the loop's `QW` and the setup's spills; the rows by `arr_keep`, the run by `runAt_keep`, which
  takes the entry's transcript `ht0`). No query leaves the batched value `0` of no queries, the run `mE`'s at `0`
  (`mW_nil`). At the head the batched value `bOf j` is in `x13`/`x21`; the exits at a row or weight cursor's end
  are dead, as `j` is below the queries' count, which is the rows' and the weights' (`cur_end`).

  `Subspace::at` and `novel_eval` are called through combined forms (`AtF`, `NeF`): the B forms (`AtW`, `NeW`) with the
  functional total contracts (`SubspaceAtW.FnT`, `NovelEvalW.FnT`, here unfolded).

  ## Main definitions

  * `AtS`, `AtQ`, `AtF`, `NeS`, `NeQ`, `NeF`, `QX`, `QIF`, `QLF`, `B0F`, `A1F`, `A2F`, `KR`

  ## Main results

  * `atF_of`, `neF_of`, `fr_a`, `fr_get`, `hdr3`, `keeps_fr`, `g_rng`, `wvec_keep`, `digest_fr`, `qv_keep`,
    `kr_refl`, `kr_st`, `arr_keep`, `mW_nil`, `bOf_zero`, `cur_end`, `lo_of_next`, `get_lo`, `qs_get`, `wt_get`
  * `qs_okF`, `hd_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.MidDefs
import Rv64mc.Proof.Whir.VerifyWhirW.RoundN
import Rv64mc.Proof.Whir.VerifyWhirW.TrKeep
import Rv64mc.Proof.Whir.VerifyWhirB.MidI

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Proof.Whir.VerifyWhirB (B0B A1B A2B QHB QEB N8B VF RowsW muOf qOf LOf FOf AtW NeW kJ kQ kE RB GLen
  rb_mono rb_fst get_ne glen_eq vf_mk get_slot_hi)
open Rv64mc.Proof.Whir.VerifyWhirT (QW NM HS OP WS nm_st0 shl_m sliceKT_keep sl_of_vecT ownSlice_mono fr_store)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-! ## The callees' combined forms -/

/-- `Subspace::at`'s functional precondition, sealed for the executor. -/
@[irreducible] def AtS (env : Env) (s : Model.SubspaceRust) (regs : Reg → Word) (m : MachineState) : Prop :=
  Subspace.AtPre env s regs m

/-- `Subspace::at`'s functional postcondition, sealed for the executor. -/
@[irreducible] def AtQ (env : Env) (s : Model.SubspaceRust) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Subspace.AtPost env s regs m r' m'

/-- **`Subspace::at` with no abort and its value**: `AtW` with the functional contract. -/
def AtF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ s, HoldsT env p i need (fun regs m => SubspaceAtB.PreB env regs m ∧ AtS env s regs m)
    (fun r m r' m' => (SubspaceAtT.PostT env r m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + SubspaceAtB.saBudget r m) ∧ AtQ env s r m r' m')
    (SretOut Layouts.Vec.byteSize)

/-- `AtF` from `AtW` and `SubspaceAtW.FnT` (unfolded). -/
theorem atF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (hB : AtW env p i need)
    (hs : ∀ s, HoldsT env p i need (fun regs m => SubspaceAtT.PreT env regs m ∧ Subspace.AtPre env s regs m)
      (Subspace.AtPost env s) (SretOut Layouts.Vec.byteSize) (Stop := AbortStop)) : AtF env p i need := by
  intro s
  unfold AtS AtQ
  exact (hB.and_both (hs s)).mono
    (fun _ _ _ _ ⟨⟨he, hs', hst, hn, ⟨hP, hA⟩, hal⟩, hw⟩ => ⟨⟨he, hs', hst, hn, ⟨hP, hP.1, hA⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

/-- `novel_eval`'s functional precondition, sealed for the executor. -/
@[irreducible] def NeS (env : Env) (cs : List E) (what : List K) (regs : Reg → Word) (m : MachineState) : Prop :=
  Subspace.EvalPre env cs what regs m

/-- `novel_eval`'s functional postcondition, sealed for the executor. -/
@[irreducible] def NeQ (cs : List E) (what : List K) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Subspace.EvalPost cs what regs m r' m'

/-- **`novel_eval` with no abort and its value**: `NeW` with the functional contract. -/
def NeF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ cs what, HoldsT env p i need (fun regs m => NovelEvalB.PreB env regs m ∧ NeS env cs what regs m)
    (fun r m r' m' => (True ∧ (env.next m').toNat ≤ (env.next m).toNat + NovelEvalB.neBudget r m) ∧
      NeQ cs what r m r' m')

/-- `NeF` from `NeW` and `NovelEvalW.FnT` (unfolded). -/
theorem neF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (hB : NeW env p i need)
    (hs : ∀ cs what, HoldsT env p i need
      (fun regs m => NovelEvalT.PreT env regs m ∧ Subspace.EvalPre env cs what regs m)
      (Subspace.EvalPost cs what) (Stop := AbortStop)) : NeF env p i need := by
  intro cs what
  unfold NeS NeQ
  exact (hB.and_both (hs cs what)).mono
    (fun _ _ _ _ ⟨⟨he, hs', hst, hn, ⟨hP, hA⟩, hal⟩, hw⟩ => ⟨⟨he, hs', hst, hn, ⟨hP, hP.1, hA⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

/-! ## The query's values -/

/-- The frame words (offsets from `sp`) the query loop writes (`QW`), and the setup's spills: the queries' pointer
    and length (`0x18`, `0x10`), the three ends (`0x60`, `0x90`, `0x88`), `alphas`' length (`0x130`). -/
def QX (k : Nat) : Prop :=
  QW k ∨ k = 16 ∨ k = 24 ∨ k = 96 ∨ k = 136 ∨ k = 144 ∨ k = 304

instance (k : Nat) : Decidable (QX k) := by unfold QX; infer_instance

/-- **The query's values at its start `X0`** (`A3F`'s): `QV`, the rows `words` at `wp`, the run `mW`'s, the first
    `j` queries batched to `b`, the words at or above `top` kept to `X`; and `mu` the variables `alphas` leaves. -/
def QIF (env : Env) (top : Word) (regs : Reg → Word) (lv j nw : Nat) (wp : Word) (X0 : MachineState)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E)
    (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
    (sub : Model.SubspaceRust) (nb : Nat) (nr : List (BitVec 8)) (high op : List E) (ov : E)
    (qs : List (BitVec 64)) (lam : E) (words : List (List (BitVec 64))) (b : E) (X : MachineState) : Prop :=
  (QV env top regs cfg lv s rate rest c al rs sub nb nr high op ov qs lam X0 ∧
      nw = words.length ∧ ArrayAt 16 Merkle.SliceWordsAt X0 wp words ∧
      RunAt env X0 (regs .x10) G (mW (lvd regs cfg basis lv rate rest s c al rs sub) nr high op ov qs lam words) ∧
      bOf regs lv al rs sub high qs lam words j = some b ∧ HiKept top X0 X) ∧
    LOf regs - al.length = muOf regs lv

/-- **The query's locals**: `b`'s limbs at `sp + 0x128`, `0x118`, the claim's first limb in `x24`, the query's word
    in `x21`, its weight's limbs at `sp + 0x110`, `0x108`. -/
def QLF (top : Word) (c b : E) (qs : List (BitVec 64)) (lam : E) (j : Nat) (R : Reg → Word) (X : MachineState) :
    Prop :=
  X.getMem (top + 18446744073709551208#64) = (Model.limbs b).1 ∧
    X.getMem (top + 18446744073709551192#64) = (Model.limbs b).2 ∧
    R .x24 = (Model.limbs c).1 ∧ R .x21 = qs.getD j 0 ∧
    X.getMem (top + 18446744073709551184#64) = (Model.limbs ((qwOf lam qs).getD j 0)).1 ∧
    X.getMem (top + 18446744073709551176#64) = (Model.limbs ((qwOf lam qs).getD j 0)).2

/-- **Before `Subspace::at` with values** (pc 782): `B0B`; `QIF`; `QLF`; the query's word in `x12` too. -/
def B0F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv j nw : Nat)
    (wp : Word) (X0 : MachineState) (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust)
    (basis : List E → Option E) (R : Reg → Word) (X : MachineState) : Prop :=
  B0B env ret top regs m fp N0 lv j nw wp X0 R X ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (nb : Nat) (nr : List (BitVec 8)) (high op : List E) (ov : E)
      (qs : List (BitVec 64)) (lam : E) (words : List (List (BitVec 64))) (b : E),
    QIF env top regs lv j nw wp X0 G cfg basis s rate rest c al rs sub nb nr high op ov qs lam words b X ∧
      QLF top c b qs lam j R X ∧ R .x12 = qs.getD j 0

/-- **After `Subspace::at` with values** (pc 786): `A1B`; `QIF`; `QLF`; the slot `sp + 0x210` holds the point
    `whatOf sub qs j`. -/
def A1F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv j nw : Nat)
    (wp : Word) (X0 : MachineState) (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust)
    (basis : List E → Option E) (R : Reg → Word) (X : MachineState) : Prop :=
  A1B env ret top regs m fp N0 lv j nw wp X0 R X ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (nb : Nat) (nr : List (BitVec 8)) (high op : List E) (ov : E)
      (qs : List (BitVec 64)) (lam : E) (words : List (List (BitVec 64))) (b : E),
    QIF env top regs lv j nw wp X0 G cfg basis s rate rest c al rs sub nb nr high op ov qs lam words b X ∧
      QLF top c b qs lam j R X ∧
      ∃ ptr cap, VecAt WordsAt X (top + 18446744073709551440#64) ptr cap (kWords (whatOf sub qs j))

/-- **After `novel_eval` with values** (pc 802): `A2B`; `QIF`; `QLF`; the point at `sp + 0x210`; `novel_eval(high,
    what)` is `nev`, its limbs in `x10`/`x11`. -/
def A2F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv j nw : Nat)
    (wp : Word) (X0 : MachineState) (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust)
    (basis : List E → Option E) (R : Reg → Word) (X : MachineState) : Prop :=
  A2B env ret top regs m fp N0 lv j nw wp X0 R X ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (nb : Nat) (nr : List (BitVec 8)) (high op : List E) (ov : E)
      (qs : List (BitVec 64)) (lam : E) (words : List (List (BitVec 64))) (b nev : E),
    QIF env top regs lv j nw wp X0 G cfg basis s rate rest c al rs sub nb nr high op ov qs lam words b X ∧
      QLF top c b qs lam j R X ∧
      (∃ ptr cap, VecAt WordsAt X (top + 18446744073709551440#64) ptr cap (kWords (whatOf sub qs j))) ∧
      Model.novelEvalRust high (whatOf sub qs j) = some nev ∧
      R .x10 = (Model.limbs nev).1 ∧ R .x11 = (Model.limbs nev).2

/-! ## The level's values kept -/

/-- A frame word `a` as `top + (a - top)`. -/
theorem fr_a {top a : Word} (ht : 704 ≤ top.toNat) (h1 : top.toNat - 704 ≤ a.toNat) (h2 : a.toNat < top.toNat) :
    top + (a - top) = a ∧ 18446744073709550912 ≤ (a - top).toNat ∧
      (a - top).toNat - 18446744073709550912 = a.toNat + 704 - top.toNat := by
  have e : (a - top).toNat = a.toNat + 18446744073709551616 - top.toNat := by
    rw [BitVec.toNat_sub]; have := top.isLt; simp only [Nat.reducePow] at this ⊢; omega
  exact ⟨by rw [BitVec.add_comm, BitVec.sub_add_cancel], by omega, by omega⟩

/-- **A frame word kept**, from the frame words `top + c` kept outside `P`. -/
theorem fr_get {top : Word} {M X : MachineState} {P : Nat → Prop} (ht : 704 ≤ top.toNat)
    (hF : ∀ c : Word, 18446744073709550912 ≤ c.toNat → ¬ P (c.toNat - 18446744073709550912) →
      X.getMem (top + c) = M.getMem (top + c)) {a : Word} (h1 : top.toNat - 704 ≤ a.toNat) (h2 : a.toNat < top.toNat)
    (hp : ¬ P (a.toNat + 704 - top.toNat)) : X.getMem a = M.getMem a := by
  obtain ⟨e, c1, c2⟩ := fr_a ht h1 h2
  rw [← e]; exact hF _ c1 (by rw [c2]; exact hp)

/-- A vector's header read alike from its three words. -/
theorem hdr3 {M X : MachineState} {top c : Word} (e0 : X.getMem (top + c) = M.getMem (top + c))
    (e8 : X.getMem (top + (c + 8#64)) = M.getMem (top + (c + 8#64)))
    (e16 : X.getMem (top + (c + 16#64)) = M.getMem (top + (c + 16#64))) :
    vecCap X (top + c) = vecCap M (top + c) ∧ vecPtr X (top + c) = vecPtr M (top + c) ∧
      vecLen X (top + c) = vecLen M (top + c) := by
  obtain ⟨-, -, cM, pM, lM⟩ := Runtime.SavedT.hdr_at top c M
  obtain ⟨-, -, cX, pX, lX⟩ := Runtime.SavedT.hdr_at top c X
  rw [cM, cX, pM, pX, lM, lX]; exact ⟨e0, e8, e16⟩

/-- **A frame range kept** where no word of it is in `QX`. -/
theorem keeps_fr {top : Word} {M X : MachineState}
    (g : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat < top.toNat → ¬ QX (a.toNat + 704 - top.toNat) →
      X.getMem a = M.getMem a) {a : Word} {n : Nat} (h1 : top.toNat - 704 ≤ a.toNat) (h2 : a.toNat + n ≤ top.toNat)
    (hp : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + n → ¬ QX (b.toNat + 704 - top.toNat)) :
    Keeps M X a n :=
  fun b hb => g b (by have := hb.1; omega) (by have := hb.2; omega) (hp b hb.1 hb.2)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **A frame word kept** in `[top - lo, top - hi)`, a range outside `QX`. -/
theorem g_rng {top a : Word} {M X : MachineState} {lo hi : Nat}
    (g : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat < top.toNat → ¬ QX (a.toNat + 704 - top.toNat) →
      X.getMem a = M.getMem a) (ht : 704 ≤ top.toNat) (hl : lo ≤ 704) (h1 : top.toNat - lo ≤ a.toNat)
    (h2 : a.toNat < top.toNat - hi) (hq : ∀ k, 704 - lo ≤ k → k < 704 - hi → ¬ QX k) : X.getMem a = M.getMem a :=
  g a (by omega) (by omega) (hq _ (by omega) (by omega))

/-- **A `Vec<u64>` of `ws` kept**: its header at `top - lo` in the frame outside `QX`, its elements live. -/
theorem wvec_keep {env : Env} {top a : Word} {M X : MachineState} {ws : List Word} {lo : Nat}
    (g : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat < top.toNat → ¬ QX (a.toNat + 704 - top.toNat) →
      X.getMem a = M.getMem a) (hH : HeapKept env M X) (h : WVecAt env M a ws) (ht : 704 ≤ top.toNat)
    (ha : a.toNat = top.toNat - lo) (hl : 24 ≤ lo) (hl' : lo ≤ 704)
    (hq : ∀ k, 704 - lo ≤ k → k < 704 - lo + 24 → ¬ QX k) : WVecAt env X a ws := by
  obtain ⟨ptr, cap, hv, hlv⟩ := h
  exact ⟨ptr, cap, hv.keep (by simp only [Layouts.Vec.byteSize]; omega)
    (keeps_fr (n := 24) g (by omega) (by omega) fun b h1 h2 => hq _ (by omega) (by omega))
    (fun he => he.keep (hH.keeps hlv)), hH.live hlv⟩

/-- **A digest kept** at `top - lo` in the frame outside `QX`. -/
theorem digest_fr {top a : Word} {M X : MachineState} {d : List (BitVec 8)} {lo : Nat}
    (g : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat < top.toNat → ¬ QX (a.toNat + 704 - top.toNat) →
      X.getMem a = M.getMem a) (hd : DigestAt M a d) (ht : 704 ≤ top.toNat) (ha : a.toNat = top.toNat - lo)
    (hl : 32 ≤ lo) (hl' : lo + 8 ≤ 704) (hq : ∀ k, 697 - lo ≤ k → k < 736 - lo → ¬ QX k) : DigestAt X a d :=
  Transcript.digest_keep hd fun y h1 h2 => by
    rw [toNat_alignToDword] at h1
    have := Nat.mod_lt a.toNat (show 0 < 8 by decide)
    exact g y (by omega) (by omega) (hq _ (by omega) (by omega))

/-- The three headers (`sp + 0x180` to `0x1c8`) lie outside `QX`. -/
theorem qx_hdr : ∀ k, 384 ≤ k → k < 456 → ¬ QX k := by intro k h1 h2; unfold QX QW; omega
/-- The subspace's two headers (`sp + 0x140`, `0x158`) lie outside `QX`. -/
theorem qx_sub (lo : Nat) (h1 : 360 ≤ lo) (h2 : lo ≤ 384) : ∀ k, 704 - lo ≤ k → k < 704 - lo + 24 → ¬ QX k := by
  intro k h1 h2; unfold QX QW; omega
/-- The next root's doublewords (`sp + 0x1c8`) lie outside `QX`. -/
theorem qx_dg : ∀ k, 449 ≤ k → k < 488 → ¬ QX k := by intro k h1 h2; unfold QX QW; omega

/-- **The level's values kept** by a memory agreeing on the heap (`NEXT` no lower), at or above `top` and on the
    frame words outside `QX`, the queries (`QsF`) given at it: `QV`. -/
theorem qv_keep {env : Env} {top : Word} {regs : Reg → Word} {cfg : Model.WhirConfigRust} {lv : Nat}
    {s : Model.WhirLocals} {rate : Nat} {rest : List (ℕ × ℕ)} {c : E} {al : List E} {rs : List FoldRound}
    {sub : Model.SubspaceRust} {nb : Nat} {nr : List (BitVec 8)} {high op : List E} {ov : E}
    {qs : List (BitVec 64)} {lam : E} {M X : MachineState}
    (hL : LvC env top regs cfg lv s rate rest c al rs nb M) (hSu : SubF env top regs al sub M)
    (hdg : DigestAt M (top + 18446744073709551368#64) nr) (hHi : HighF M top high) (hOo : OodF env M top nb op ov)
    (hLa : LamF M top lam) (hwt : WtF env M top nb (qwOf lam qs))
    (hVA : VecT env M (hA top) 16) (hVR : VecT env M (hR top) 32) (hVG : VecT env M (hG top) 80)
    (hhl : (M.getMem (top + 18446744073709551064#64)).toNat = 0 ∨
      (M.getMem (top + 18446744073709551072#64)).toNat + 16 * (M.getMem (top + 18446744073709551064#64)).toNat ≤
        (env.next M).toNat)
    (hH : HeapKept env M X) (ht : 704 ≤ top.toNat) (hro : top.toNat ≤ (regs .x15).toNat)
    (h8 : (regs .x15).toNat % 8 = 0)
    (hF : ∀ c : Word, 18446744073709550912 ≤ c.toNat → ¬ QX (c.toNat - 18446744073709550912) →
      X.getMem (top + c) = M.getMem (top + c))
    (hhi : ∀ a : Word, top.toNat ≤ a.toNat → X.getMem a = M.getMem a) (hQs : QsF env X top nb qs) :
    QV env top regs cfg lv s rate rest c al rs sub nb nr high op ov qs lam X := by
  obtain ⟨hRd, hc2, hbb⟩ := hL
  obtain ⟨hsn, hsa⟩ := hSu
  obtain ⟨hhn, hhe⟩ := hHi
  obtain ⟨hov, ho1, ho2⟩ := hOo
  obtain ⟨hl1, hl2⟩ := hLa
  have g : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat < top.toNat → ¬ QX (a.toNat + 704 - top.toNat) →
      X.getMem a = M.getMem a := fun a h1 h2 hp => fr_get ht hF h1 h2 hp
  obtain ⟨ca, pa, -⟩ := hdr3 (M := M) (X := X) (top := top) (c := 18446744073709551296#64)
    (hF _ (by decide) (by decide)) (hF _ (by decide) (by decide)) (hF _ (by decide) (by decide))
  obtain ⟨cr, pr, -⟩ := hdr3 (M := M) (X := X) (top := top) (c := 18446744073709551344#64)
    (hF _ (by decide) (by decide)) (hF _ (by decide) (by decide)) (hF _ (by decide) (by decide))
  obtain ⟨cg, pg, -⟩ := hdr3 (M := M) (X := X) (top := top) (c := 18446744073709551320#64)
    (hF _ (by decide) (by decide)) (hF _ (by decide) (by decide)) (hF _ (by decide) (by decide))
  have e1232 : (top + 18446744073709551232#64).toNat = top.toNat - 384 := by tn
  have e1256 : (top + 18446744073709551232#64 + BitVec.ofNat 64 Layouts.Subspace.inverses).toNat =
      top.toNat - 360 := by
    simp only [Layouts.Subspace.inverses, BitVec.add_assoc, BitVec.reduceAdd]; tn
  have e1368 : (top + 18446744073709551368#64).toNat = top.toNat - 248 := by tn
  refine ⟨⟨rdF_keep hRd hVA hVR hVG hH ht (fun a h1 h2 => g_rng g ht (by decide) h1 h2 qx_hdr)
      (fun y h1 _ => hhi y (le_trans hro h1)) h8 (hF 18446744073709551024#64 (by decide) (by decide)), by
      rw [c2Slot, hF 18446744073709551224#64 (by decide) (by decide)]; exact hc2, ?_⟩,
    ⟨hsn, ?_, ?_⟩, ?_, ?_, ?_, hQs, ?_, ?_⟩
  · unfold BufBelow at hbb ⊢
    rw [ca, pa, cr, pr, cg, pg]; exact hbb
  · unfold Subspace.SubspaceAt at hsa
    have e0 : top + 18446744073709551232#64 + BitVec.ofNat 64 Layouts.Subspace.roots =
        top + 18446744073709551232#64 := BitVec.add_zero _
    rw [e0] at hsa ⊢
    exact wvec_keep g hH hsa.1 ht e1232 (by decide) (by decide) (qx_sub 384 (by decide) (by decide))
  · unfold Subspace.SubspaceAt at hsa
    exact wvec_keep g hH hsa.2 ht e1256 (by decide) (by decide) (qx_sub 360 (by decide) (by decide))
  · exact digest_fr g hdg ht e1368 (by decide) (by decide) qx_dg
  · unfold HighF
    rw [hF 18446744073709551064#64 (by decide) (by decide), hF 18446744073709551072#64 (by decide) (by decide)]
    refine ⟨hhn, hhe.keep ?_⟩
    simp only [Layouts.E.byteSize, List.length_map, ← hhn]
    rcases hhl with h0 | h0
    · intro b hb; unfold InRange at hb; omega
    · exact hH.keeps h0
  · unfold OodF; unfold SV at hov ⊢
    rw [hF 18446744073709550968#64 (by decide) (by decide), hF 18446744073709550992#64 (by decide) (by decide),
      hF 18446744073709551000#64 (by decide) (by decide), hF 18446744073709550984#64 (by decide) (by decide),
      hF 18446744073709550976#64 (by decide) (by decide)]
    obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hov
    exact ⟨⟨v1, v2, v3, v4.keep (hH.keeps v5), hH.live v5, v6⟩, ho1, ho2⟩
  · unfold LamF
    rw [hF 18446744073709550952#64 (by decide) (by decide), hF 18446744073709550944#64 (by decide) (by decide)]
    exact ⟨hl1, hl2⟩
  · unfold WtF at hwt ⊢; unfold SV at hwt ⊢
    rw [hF 18446744073709551488#64 (by decide) (by decide), hF 18446744073709551496#64 (by decide) (by decide),
      hF 18446744073709551504#64 (by decide) (by decide)]
    obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hwt
    exact ⟨v1, v2, v3, v4.keep (hH.keeps v5), hH.live v5, v6⟩

/-- **`X` agrees with `M`** below `M`'s `NEXT`, at or above `top` and on the frame words outside `QX`, `NEXT` the
    same: what the setup's spills keep. -/
def KR (env : Env) (top : Word) (M X : MachineState) : Prop :=
  env.next X = env.next M ∧ (∀ a : Word, a.toNat < (env.next M).toNat → X.getMem a = M.getMem a) ∧
    (∀ a : Word, top.toNat ≤ a.toNat → X.getMem a = M.getMem a) ∧
    ∀ c : Word, 18446744073709550912 ≤ c.toNat → ¬ QX (c.toNat - 18446744073709550912) →
      X.getMem (top + c) = M.getMem (top + c)

theorem kr_refl {env : Env} {top : Word} {M : MachineState} : KR env top M M :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- **`KR` across a store into a frame word in `QX`.** -/
theorem kr_st {env : Env} {top : Word} {M X : MachineState} (h : KR env top M X)
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (hnM : (env.next M).toNat ≤ env.heapEnd.toNat) {d v : Word}
    (hd : 18446744073709550912 ≤ d.toNat) (hq : QX (d.toNat - 18446744073709550912)) :
    KR env top M (X.setMem (top + d) v) := by
  obtain ⟨hn, hl, hh, hf⟩ := h
  have hlay := env.layout
  have e := VerifyWhirT.fr_toNat' (top := top) hd (by omega)
  have hdl := d.isLt
  refine ⟨(VerifyWhirB.next_st hd hlim).trans hn, fun a ha => ?_, fun a ha => ?_, fun c h1 h2 => ?_⟩
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]; exact hl a ha
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]; exact hh a ha
  · rw [MachineState.getMem_setMem_ne fun e' => h2 (by
      have : c = d := by simpa using e'
      rw [this]; exact hq)]
    exact hf c h1 h2

theorem KR.heap {env : Env} {top : Word} {M X : MachineState} (h : KR env top M X) : HeapKept env M X :=
  ⟨le_of_eq (congrArg BitVec.toNat h.1).symm, h.2.1⟩

/-- **The rows kept** by a memory agreeing below `NEXT`: their slices live, each a `SliceKT`. -/
theorem arr_keep {env : Env} {M X : MachineState} {wp : Word} {words : List (List (BitVec 64))}
    (h : ArrayAt 16 Merkle.SliceWordsAt M wp words)
    (hl : ∀ a : Word, a.toNat < (env.next M).toNat → X.getMem a = M.getMem a)
    (hw : words.length = 0 ∨ wp.toNat + 16 * words.length ≤ (env.next M).toNat)
    (hk : ∀ k < words.length, Transcript.MerkleT.SliceKT env M (wp + BitVec.ofNat 64 (16 * k))) :
    ArrayAt 16 Merkle.SliceWordsAt X wp words := by
  intro k hk'
  have hs := h k hk'
  have hK := hk k hk'
  rcases hw with h0 | hw
  · omega
  have hnl := (env.next M).isLt
  have e : (wp + BitVec.ofNat 64 (16 * k)).toNat = wp.toNat + 16 * k := toNat_add_ofNat (by omega)
  have e8 : (wp + BitVec.ofNat 64 (16 * k) + 8#64).toNat = wp.toNat + 16 * k + 8 := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega), e]
  simp only [Merkle.SliceWordsAt, Layouts.SliceE.ptr, Layouts.SliceE.len, BitVec.add_zero] at hs ⊢
  obtain ⟨hws, hlen⟩ := hs
  have g0 : X.getMem (wp + BitVec.ofNat 64 (16 * k)) = M.getMem (wp + BitVec.ofNat 64 (16 * k)) :=
    hl _ (by rw [e]; omega)
  have g8 : X.getMem (wp + BitVec.ofNat 64 (16 * k) + 8#64) = M.getMem (wp + BitVec.ofNat 64 (16 * k) + 8#64) :=
    hl _ (by rw [e8]; omega)
  rw [show (BitVec.ofNat 64 8 : Word) = 8#64 from rfl] at hlen ⊢
  rw [g0, g8]
  refine ⟨hws.keep fun b hb => hl b ?_, hlen⟩
  unfold Transcript.MerkleT.SliceKT at hK
  rw [hlen] at hK
  have hw1 := hws.1
  have hlt : (BitVec.ofNat 64 words[k].length).toNat = words[k].length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hlt] at hK
  unfold InRange at hb
  rcases hK with h0 | ⟨hlv, -⟩
  · omega
  · unfold Env.Live at hlv; omega

/-- **No query**: the batched value of no queries is `0`, the run after `merkle` the level's end at `0`. -/
theorem mW_nil (d : LvD) (nr : List (BitVec 8)) (high op : List E) (ov lam : E) (words : List (List (BitVec 64))) :
    mW d nr high op ov [] lam words = mE d nr op ov [] lam 0 := by
  simp [mW, Model.batchedRust, Model.TM.ofOption]

/-- The batched value of the first `0` queries. -/
theorem bOf_zero (regs : Reg → Word) (lv : Nat) (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust)
    (high : List E) (qs : List (BitVec 64)) (lam : E) (words : List (List (BitVec 64))) :
    bOf regs lv al rs sub high qs lam words 0 = some 0 := by
  simp [bOf]

set_option hygiene false in
/-- A frame word of the spilled memory, read through the stores. -/
local macro "rd" : tactic =>
  `(tactic| simp (disch := decide) only [BitVec.reduceAdd, getMem_setMem_off, MachineState.getMem_setMem_eq])

set_option rv_sym.heap true in
/-- **The query loop's setup with values** (steps 352 to 373): `qs_okB` with the run: `merkle`'s `Err` to the exit
    with its payload, no query past the loop with the batched value `0`, else the loop's head at query `0`. -/
theorem qs_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {t0 : Model.TState}
    (ht0 : TranscriptAt env m (regs .x10) t0) {fp : Word} {N0 lv : Nat} {G : Option (Unit × Model.TState)}
    {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hql : ∀ nw wp R X, QHF env ret top regs m fp N0 lv 0 nw wp G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 748, ret, top⟩ :: rest, R, X⟩)
    (hqe : ∀ R X, QEF env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1036, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, N8F env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 704, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨⟨⟨h2, h19, h26, h22, h27⟩, hq, hRd, hN, hS, hOP, hWS, hT30, hV⟩, hRB, hgr, hF, hmu, hx23,
    hwq, hrows, hsub, hlv, hqv, hwl, hgl⟩, hm12, hR4⟩, s, rate, rest', c, al, rs, sub, nb, nr, high, op, ov, qs,
    lam, hLvC, hSub, h25, hnr, hHi, hOod, hQs, hLam, hWt, hErr, hOk⟩
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hR8 : (regs .x15).toNat % 8 = 0 := hpre.2.2.2.2.2.1
  have h704' : 704 ≤ top.toNat := by have := env.layout; omega
  -- the values at any memory the spills leave
  have hQVf : ∀ X, KR env top M X → QsF env X top nb qs →
      QV env top regs cfg lv s rate rest' c al rs sub nb nr high op ov qs lam X := fun X hk hq =>
    qv_keep hLvC hSub hnr hHi hOod hLam hWt hN.lv.aV hN.lv.rV hN.lv.g.1 hlv hk.heap h704' hro hR8 hk.2.2.2
      hk.2.2.1 hq
  have hQsf : ∀ X, KR env top M X → X.getMem (top + 18446744073709550936#64) = R .x20 →
      X.getMem (top + 18446744073709550928#64) = R .x23 → QsF env X top nb qs := fun X hk e1 e2 => by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hQs
    unfold QsF SV
    rw [e1, e2, hk.2.2.2 18446744073709550960#64 (by decide) (by decide)]
    exact ⟨q1, q2, q3, q4.keep (hk.heap.keeps q5), hk.heap.live q5, q6⟩
  have hRunf : ∀ X, KR env top M X → M.getMem (slTag top) ≠ 18446744073709551615#64 →
      ∃ words : List (List (BitVec 64)), (M.getMem (slLen top)).toNat = words.length ∧
        ArrayAt 16 Merkle.SliceWordsAt M (M.getMem (slPtr top)) words ∧
        RunAt env X (regs .x10) G (mW (lvd regs cfg basis lv rate rest' s c al rs sub) nr high op ov qs lam words) :=
      fun X hk hz => by
    obtain ⟨words, hl, ha, hr⟩ := hOk hz
    refine ⟨words, hl, ha, runAt_keep hr hB hpre hre ht0 (by omega) (fun b hb => ?_) hk.1⟩
    rcases hb with hb | hb
    · exact hk.2.1 b (by omega)
    · exact hk.2.2.1 b hb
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
  have hVv := PLift.up (And.intro hQVf (And.intro hQsf (And.intro hRunf (And.intro hErr (And.intro h25 hQs)))))
  clear hN hRd h26 h22 h27 hS hOP hWS hT30 hq hV hB hRB hgr hF hmu hx23 hwq hrows hsub hlv hqv hwl hm12 hR4 hgl
  clear hQVf hQsf hRunf hErr hOk h25 hQs hLvC hSub hnr hHi hOod hLam hWt
  rv_symT hp stop [1250, 748, 1036] with [hlim]
  all_goals
    obtain ⟨hN, hRd, h26, h22, h27, hS, hOP, hWS, hT30, hq, hV, hRB, hgr, hF, hmu, hx23, hwq, hrows, hsub, hlv,
      hqv, hwl, hm12, hR4, hgl⟩ := hX.down
    obtain ⟨hQVf, hQsf, hRunf, hErr, h25, hQs⟩ := hVv.down
    have hlay := env.layout
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
    have h704 : 704 ≤ top.toNat := by omega
  · -- `merkle`'s `Err`: its payload to the exit
    obtain ⟨hGn, hpay⟩ := hErr hc
    subst hGn
    have hp' := hpay hc
    simp only [slTag, BitVec.add_assoc, BitVec.reduceAdd] at hp'
    exact hexit _ _ ⟨rfl, hN.lv.base, hp'⟩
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
  · -- no query: the batched value `0`, the run the level's end at `0`
    have hK : KR env top M (((M.setMem (top + 18446744073709551216#64) (R Reg.x27)).setMem
        (top + 18446744073709550936#64) (R Reg.x20)).setMem (top + 18446744073709550928#64) (R Reg.x23)) :=
      kr_st (kr_st (kr_st kr_refl hlim hnM (by decide) (by decide)) hlim hnM (by decide) (by decide)) hlim hnM
        (by decide) (by decide)
    obtain ⟨words, -, -, hrun⟩ := hRunf _ hK hc_1
    have hq0 : qs = [] := List.eq_nil_of_length_eq_zero (by rw [← hQs.1, hc]; rfl)
    subst hq0
    rw [mW_nil] at hrun
    have hQsX := hQsf _ hK (by rd) (by rd)
    obtain ⟨q1, -, q3, -, q5, -, q7, q8⟩ := hQVf _ hK hQsX
    have hRB' : RB env top regs fp N0 lv (FOf (LOf regs) lv) (kE regs m lv)
        (((M.setMem (top + 18446744073709551216#64) (R Reg.x27)).setMem (top + 18446744073709550936#64)
          (R Reg.x20)).setMem (top + 18446744073709550928#64) (R Reg.x23)) := by
      refine rb_mono (rb_fst hRB hN.lv.g.1 ?_ ?_ fun c c1 c2 c3 => ?_) (by unfold kQ kE; omega)
      · repeat' (first | exact Env.Frame.refl hnM | refine fr_store ?_ ?_ ?_)
        all_goals tn
      · simp (disch := first | decide | assumption) only [VerifyWhirB.next_st]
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
    refine hqe _ _ ⟨⟨⟨rfl, rfl, n3, ?_, ?_, ?_, ?_, ?_, ?_⟩, hRB', hgr', hVF, glen_eq hgl (by rd)⟩, s, rate, rest', c,
      al, rs, sub, nb, nr, op, ov, [], lam, 0, q1, h25, q3, q5, hQsX, q7, q8, ?x13, ?x21, hrun⟩
    case x13 => rw [Model.limbs_zero]; rfl
    case x21 => rw [Model.limbs_zero]; rfl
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
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
      ← Runtime.VecHdrT.vecPtr_eq] at hb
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
  -- the values at the head
  have hK : KR env top M X := by
    rw [← hXe]
    exact kr_st (kr_st (kr_st (kr_st (kr_st (kr_st kr_refl hlim hnM (by decide) (by decide)) hlim hnM (by decide)
      (by decide)) hlim hnM (by decide) (by decide)) hlim hnM (by decide) (by decide)) hlim hnM (by decide)
      (by decide)) hlim hnM (by decide) (by decide)
  obtain ⟨words, hlw, harr, hrun⟩ := hRunf _ hK hc_1
  simp only [slLen, slPtr] at hlw harr
  have hQsX := hQsf _ hK (by rw [← hXe]; rd) (by rw [← hXe]; rd)
  have harrX := arr_keep harr hK.2.1 (by rw [← hlw]; exact hlv') (fun k hk' => hk k (by rw [hlw]; exact hk'))
  refine hql (M.getMem (top + 18446744073709551416#64)).toNat (M.getMem (top + 18446744073709551408#64)) _ _
    ⟨?_, s, rate, rest', c, al, rs, sub, nb, nr, high, op, ov, qs, lam, words, 0, hQVf _ hK hQsX, ?x25, hlw, harrX,
      hrun, bOf_zero _ _ _ _ _ _ _ _ _, ?x13, ?x21⟩
  case x25 => exact h25
  case x13 => rw [Model.limbs_zero]; rfl
  case x21 => rw [Model.limbs_zero]; rfl
  refine ⟨⟨rfl, rfl, h26.trans (by rw [pR', pR, ← hXe]; rd), h22.trans (by rw [lR', lR, ← hXe]; rd),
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

/-! ## The loop's head -/

/-- **A cursor at its end is dead at the head**: the cursor at element `j` equals the end of `n` elements only at
    `j = n`, which is the queries' count `j` is below. -/
theorem cur_end {w : Word} {j n q sz : Nat} (hs : 0 < sz)
    (h : w + BitVec.ofNat 64 (sz * j) = w + BitVec.ofNat 64 (sz * n))
    (hj : j ≤ n) (hn : n = 0 ∨ w.toNat + sz * n < 2 ^ 64) (hq : j < q) (hnq : n = q) : False := by
  have e : BitVec.ofNat 64 (sz * j) = BitVec.ofNat 64 (sz * n) := by simpa using h
  have e' := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat] at e'
  rcases hn with h0 | hn
  · omega
  · have : sz * j ≤ sz * n := Nat.mul_le_mul_left _ hj
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e'
    have := Nat.eq_of_mul_eq_mul_left hs e'; omega

/-- A word below `NEXT` lies below the frame. -/
theorem lo_of_next {env : Env} {M : MachineState} {top a : Word} {k : Nat} (h : a.toNat + k ≤ (env.next M).toNat)
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) :
    a.toNat < top.toNat - 704 := by
  have := env.layout; omega

/-- A word below the frame read through a store into it. -/
theorem get_lo {M : MachineState} {top d a v : Word} (hd : 18446744073709550912 ≤ d.toNat) (ht : 704 ≤ top.toNat)
    (ha : a.toNat < top.toNat - 704) : (M.setMem (top + d) v).getMem a = M.getMem a :=
  MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
    have := VerifyWhirT.fr_toNat' (top := top) hd ht; have := d.isLt; omega))

/-- **Query `j`'s word** at the queries' cursor. -/
theorem qs_get {env : Env} {M : MachineState} {top : Word} {nb j : Nat} {qs : List (BitVec 64)}
    (hQ : QsF env M top nb qs) (hj : j < (M.getMem (top + 18446744073709550928#64)).toNat) :
    M.getMem (M.getMem (top + 18446744073709550936#64) + BitVec.ofNat 64 (8 * j)) = qs.getD j 0 ∧
      (M.getMem (top + 18446744073709550936#64) + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ (env.next M).toNat := by
  obtain ⟨hl, -, -, hw, hlv, -⟩ := hQ
  rw [hl] at hj
  have hw1 := hw.1
  unfold Env.Live at hlv
  refine ⟨by rw [List.getD_eq_getElem _ _ hj]; exact hw.2 j hj, ?_⟩
  rw [toNat_add_ofNat (by omega)]; omega

/-- **Query `j`'s weight** at the weights' cursor. -/
theorem wt_get {env : Env} {M : MachineState} {top : Word} {nb j : Nat} {qw : List E}
    (hW : WtF env M top nb qw) (hj : j < (M.getMem (top + 18446744073709551504#64)).toNat) :
    M.getMem (M.getMem (top + 18446744073709551496#64) + BitVec.ofNat 64 (16 * j)) = (Model.limbs (qw.getD j 0)).1 ∧
      M.getMem (M.getMem (top + 18446744073709551496#64) + BitVec.ofNat 64 (16 * j) + 8#64) =
        (Model.limbs (qw.getD j 0)).2 ∧
      (M.getMem (top + 18446744073709551496#64) + BitVec.ofNat 64 (16 * j)).toNat + 16 ≤ (env.next M).toNat := by
  obtain ⟨hl, -, -, hw, hlv, -⟩ := hW
  simp only [List.length_map] at hl hlv hw
  rw [hl] at hj
  have hw1 := hw.1
  have e := hw.2 j (by simpa using hj)
  simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, List.getElem_map, BitVec.add_assoc,
    BitVec.ofNat_add_ofNat, Nat.add_zero] at e
  simp only [Layouts.E.byteSize, List.length_map] at hw1
  unfold Env.Live at hlv
  rw [List.getD_eq_getElem _ _ hj]
  have e0 : M.getMem (top + 18446744073709551496#64) + BitVec.ofNat 64 (16 * j) + 8#64 =
      M.getMem (top + 18446744073709551496#64) + BitVec.ofNat 64 (16 * j + 8) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  refine ⟨e.1, by rw [e0]; exact e.2, ?_⟩
  rw [toNat_add_ofNat (by omega)]; omega

set_option rv_sym.heap true in
/-- **The query loop's head with values** (steps 374 to 390): `hd_okB` with the values: the exits at a cursor's end
    are dead (`cur_end`), the spills of `b`, the claim's first limb, the query's word and its weight loaded. -/
theorem hd_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv j nw : Nat} {wp : Word}
    {X0 : MachineState} {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hok : ∀ R X, B0F env ret top regs m fp N0 lv j nw wp X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 782, ret, top⟩ :: rest, R, X⟩) :
    ∀ R, QHF env ret top regs m fp N0 lv j nw wp G cfg basis R X0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 748, ret, top⟩ :: rest, R, X0⟩ := by
  rintro R ⟨⟨⟨h2, h19, h26, h22, h9, h18, h27, hD⟩, hRB, hgr, hVF, hRW, hgl⟩, s, rate, rest', c, al, rs, sub, nb,
    nr, high, op, ov, qs, lam, words, b, hQV, h25, hnw, harr, hrun, hbj, h13, h21⟩
  have hB := hD.2.2.2.2.2.2.2.1.lv.base
  have hG := hD.2.2.2.2.2.2.2.1.lv.g.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hlay := env.layout
  have h704' : 704 ≤ top.toNat := by omega
  -- `mu`, and query `j`'s word and weight at the head
  have hmuq : LOf regs - al.length = muOf regs lv := by
    have e1 := hQV.1.1.2.1.1
    have e2 := hRB.2.1
    simp only [hA] at e1
    unfold muOf; omega
  obtain ⟨d1, d2, d3, -, -, -, -, -⟩ := id hD
  have hqj := qs_get hQV.2.2.2.2.2.1 d1
  have hwj := wt_get hQV.2.2.2.2.2.2.2 (by
    refine Nat.lt_of_le_of_ne d3 fun h => ?_
    have := hVF.2.2.2.1; have := hVF.2.2.2.2.2.1; have := hRW.1; omega)
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h19 (And.intro h9 (And.intro h18 h27)))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := hstk
  have hX := PLift.up (And.intro hD (And.intro h26 (And.intro h22 (And.intro hRB (And.intro hgr
    (And.intro hVF (And.intro hRW (And.intro hG hgl))))))))
  have hVv := PLift.up (And.intro hQV (And.intro h25 (And.intro hnw (And.intro harr (And.intro hrun
    (And.intro hbj (And.intro h13 (And.intro h21 (And.intro hmuq (And.intro hqj hwj))))))))))
  clear hD h26 h22 hRB hgr hVF hRW hG hgl hQV h25 hnw harr hrun hbj h13 h21 hmuq hqj hwj
  rv_symT hp stop [1036, 782] with [hlim]
  all_goals
    obtain ⟨⟨d1, d2, d3, d4, d5, d6, ⟨w1, w2⟩, hQ⟩, h26, h22, hRB, hgr, hVF, hRW, hG, hgl⟩ := hX.down
    have hlay := env.layout
    have h704 : 704 ≤ top.toNat := by omega
  -- the exits at a cursor's end are dead: `j` is below the queries' count, the rows' and the weights'
  · exact (cur_end (by decide) (hc.trans d5) d2 (w1.imp id (fun h => h.1.lt)) d1
      (hRW.1.trans hVF.2.2.2.1.symm)).elim
  · exact (cur_end (by decide) (hc.trans d6) d3 (hQ.2.2.2.1.imp id (fun h => h.1.lt)) d1
      (hVF.2.2.2.2.2.1.trans hVF.2.2.2.1.symm)).elim
  all_goals
    have hjw : j < nw := by rw [hRW.1, ← hVF.2.2.2.1]; exact d1
    have hjg : j < (X0.getMem (top + 18446744073709551504#64)).toNat := by
      rw [hVF.2.2.2.2.2.1, ← hVF.2.2.2.1]; exact d1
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
    have L1 := VerifyWhirT.win16 hwr.1 hwr.2 hjw hW
    have L2 := VerifyWhirT.win16 hww.1 hww.2 hjg hW
    have L3 := VerifyWhirT.win8 hwq.1 hwq.2 d1 hW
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
  obtain ⟨hQV, h25, hnw, harr, hrun, hbj, h13, h21, hmuq, hqj, hwj⟩ := hVv.down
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
  have aq := lo_of_next hqj.2 hnM hlim
  have aw := lo_of_next hwj.2.2 hnM hlim
  have aw8 : (X0.getMem (top + 18446744073709551496#64) + BitVec.ofNat 64 (16 * j) + 8#64).toNat <
      top.toNat - 704 := by
    have := hwj.2.2
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  refine hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, k2 _ _ _ (by omega), k2 _ _ _ (by omega), rfl, rfl, h26, h22, hjw, hjg,
    ⟨d1, d2, d3, d4, d5, d6, ⟨w1, w2⟩, hQ⟩, ?_⟩, ?_, ?_, hVF, hRW, glen_eq hgl (by rd)⟩, s, rate, rest', c, al, rs, sub,
    nb, nr, high, op, ov, qs, lam, words, b, ⟨⟨hQV, hnw, harr, hrun, hbj, ?hi⟩, hmuq⟩,
    ⟨?l1, ?l2, h25, ?l4, ?l5, ?l6⟩, ?x12⟩
  case hi => exact fun a ha => by simp (disch := first | decide | assumption) only [get_slot_hi]
  case l1 => rd; exact h13
  case l2 => rd; exact h21
  case l4 => exact (get_lo (by decide) h704 aq).trans ((get_lo (by decide) h704 aq).trans hqj.1)
  case x12 => exact (get_lo (by decide) h704 aq).trans ((get_lo (by decide) h704 aq).trans hqj.1)
  case l5 => rd; exact (get_lo (by decide) h704 aw).trans ((get_lo (by decide) h704 aw).trans hwj.1)
  case l6 =>
    rd
    exact (get_lo (by decide) h704 aw8).trans ((get_lo (by decide) h704 aw8).trans
      ((get_lo (by decide) h704 aw8).trans hwj.2.1))
  · exact VerifyWhirT.it_st (VerifyWhirT.it_st (VerifyWhirT.it_st (VerifyWhirT.it_st (VerifyWhirT.it_refl hB)
      hO0 hlim (by decide) (by decide)) hO0 hlim (by decide) (by decide)) hO0 hlim (by decide) (by decide)) hO0 hlim
      (by decide) (by decide)
  · refine rb_fst hRB hG ?_ ?_ fun c c1 c2 c3 => ?_
    · repeat' (first | exact Env.Frame.refl hnM | refine fr_store ?_ ?_ ?_)
      all_goals tn
    · simp (disch := first | decide | assumption) only [VerifyWhirB.next_st]
    · simp (disch := first | decide | assumption) only [get_ne]
  · unfold Ground at hgr ⊢
    simp (disch := first | decide | assumption) only [get_slot_hi]
    exact hgr
