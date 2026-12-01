/-
  Rv64mc.Proof.Whir.VerifyWhirW.MidO

  What the parts of `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof from a query's
  correction to its end (template steps 418 to 515, the twins of `VerifyWhirB.MidO`) share: the callees' functional
  forms, the query's values, the invariants between `A3F` and the next query's head, and the values moved from the
  query's start `X0` to the iteration's end.

  **The forms.** `ext_row` (`ErF`: `ErW` with `ExtRowW.FnT`) and `fold_row` (`FrF`: `FrW` with `fold_row`'s
  functional total contract, `FoldRowW.FnT`'s statement) by `HoldsT.and_both`, their functional halves sealed.

  **The query's values** (`QZ`): `QV`, the rows, the run and the first `j` queries batched to `b`, all at `X0`, the
  words at or above `top` kept since (`HiKept`), the row `ws`, the query's word `q`, its weight `w`, its correction
  `cr`. The invariants of the lanes (`L1F`, `L1bF`, `L2F`, `LLF`, `LEF`, `A5F`) are their B twins with `QZ`, the
  spilled `b`, `w` and correction, the claim's first limb in `x24`, and at the copy loop the lanes copied so far.

  **Moved to the iteration's end** by `IT` (the heap below `X0`'s `NEXT`, the frame words outside `QW`) and
  `HiKept`: `QV` (`qvF_it`), the rows (`rowsF_it`), the run (`runF_it`).

  ## Main definitions

  * `ErS`, `ErQ`, `ErF`, `FrS`, `FrQ`, `FrF`, `lw`, `QZ`, `SpB`, `A5F`, `LZ`, `L1F`, `L1bF`, `L2F`, `LLF`, `LEF`

  ## Main results

  * `erF_of`, `frF_of`, `lw_succ`, `length_lw`, `lanes_lw`
  * `fw_it`, `fr_keeps`, `keeps_or`, `hi_trans`, `sv_keepO`, `wvec_keepO`, `qvF_it`, `rowsF_it`, `runF_it`, `lz_keep`
  * `qwOf_length`, `bOf_succ`, `foldWords_get`, `roundsAt_of`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.MidDefs
import Rv64mc.Proof.Whir.VerifyWhirW.RoundN
import Rv64mc.Proof.Whir.VerifyWhirW.RoundM
import Rv64mc.Proof.Whir.VerifyWhirW.TrKeep
import Rv64mc.Proof.Whir.VerifyWhirB.MidO
import Rv64mc.Proof.Whir.ExtRowW
import Rv64mc.Spec.Whir.FoldRowR
import Rv64mc.Core.HoldsTComb

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Whir.VerifyWhirB (A5B L1B L1bB L2B LLB LEB LOf FOf)
open Rv64mc.Proof.Whir.VerifyWhirT (QW IT QD)

/-! ## The callees' functional forms -/

/-- `ext_row`'s words, sealed for the executor. -/
@[irreducible] def ErS (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  ExtRow.Pre env ws regs m

/-- `ext_row`'s value, sealed for the executor. -/
@[irreducible] def ErQ (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  ExtRow.Post env ws regs m r' m'

/-- **`ext_row` with no abort and its value**: `ErW` with `ExtRowW.FnT`. -/
def ErF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, HoldsT env p i need (fun regs m => ExtRowB.PreB env regs m ∧ ErS env ws regs m)
    (fun regs m r' m' => (ExtRowT.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + ExtRowB.erBudget regs m) ∧ ErQ env ws regs m r' m')
    (Spec.Whir.SretOut Layouts.Vec.byteSize)

theorem erF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (hB : VerifyWhirB.ErW env p i need)
    (hF : ExtRowW.FnT env p i need) : ErF env p i need := fun ws => by
  unfold ErS ErQ
  exact (hB.and_both (hF ws)).mono
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, hP'⟩, hal⟩, hw⟩ =>
      ⟨⟨he, hs, hst, hn, ⟨hP, hP.1, hP'⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, ⟨hq, hq'⟩⟩, hc⟩ => ⟨⟨ha, hf, hs, ⟨hq, hq'.2⟩⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- `fold_row`'s row and rounds, sealed for the executor. -/
@[irreducible] def FrS (env : Env) (values : List E) (rs : List FoldRound) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  Spec.Whir.FoldRow.PreR env values rs regs m

/-- `fold_row`'s value, sealed for the executor. -/
@[irreducible] def FrQ (values : List E) (rs : List FoldRound) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  Spec.Whir.FoldRow.Post values rs regs m r' m'

/-- **`fold_row` with no abort and its value**: `FrW` with `fold_row`'s functional total contract. -/
def FrF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ values rs, HoldsT env p i need (fun regs m => FoldRowB.PreB env regs m ∧ FrS env values rs regs m)
    (fun regs m r' m' => (True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) ∧ FrQ values rs regs m r' m')
    Spec.Whir.FoldRow.Out

/-- From `FrW` and `fold_row`'s functional total contract (`FoldRowW.FnT`'s statement). -/
theorem frF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (hB : VerifyWhirB.FrW env p i need)
    (hF : ∀ values rs, HoldsT env p i need
      (fun regs m => FoldRowT.PreT env regs m ∧ Spec.Whir.FoldRow.PreR env values rs regs m)
      (Spec.Whir.FoldRow.Post values rs) Spec.Whir.FoldRow.Out (Stop := AbortStop)) : FrF env p i need :=
  fun values rs => by
    unfold FrS FrQ
    exact (hB.and_both (hF values rs)).mono
      (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, hP'⟩, hal⟩, hw⟩ =>
        ⟨⟨he, hs, hst, hn, ⟨hP, hP.1, hP'⟩, hal⟩, hw⟩)
      (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

/-! ## The query's values and the invariants -/

/-- The first `t` words from the last, each an `E`'s limbs with high word `0`. -/
def lw (ws : List Word) (t : Nat) : List (Word × Word) := (ws.reverse.take t).map fun w => (w, 0#64)

theorem lw_succ {ws : List Word} {t : Nat} (h : t < ws.length) :
    lw ws (t + 1) = lw ws t ++ [(ws[ws.length - 1 - t], 0#64)] := by
  rw [lw, lw, List.take_succ_eq_append_getElem (by simpa using h), List.map_append, List.getElem_reverse]; rfl

theorem length_lw {ws : List Word} {t : Nat} (h : t ≤ ws.length) : (lw ws t).length = t := by
  simp [lw, List.length_take, Nat.min_eq_left h]

/-- Level `0`'s lanes on limbs: every word, from the last, with high word `0`. -/
theorem lanes_lw (ws : List Word) : (Model.lanesOfRust 0 ws).map Model.limbs = lw ws ws.length := by
  simp only [Model.lanesOfRust, ↓reduceIte]
  rw [lw, List.take_of_length_le (by simp), List.map_map]
  refine List.map_congr_left fun w _ => ?_
  simp only [Function.comp_apply, Model.limbs_ofK, BF64.toBitVec_ofBitVec]

/-- **Query `j`'s values from its start `X0`**, at `M`: `QV`, the rows, the run and the first `j` queries batched
    to `b` at `X0`, the words at or above `top` kept since; the row `ws`, the query's word `q`, its weight `w` and
    its correction `cr` (`novel_eval(high, what) * what[mu]`). -/
def QZ (env : Env) (top : Word) (regs : Reg → Word) (lv j nw : Nat) (wp : Word) (X0 : MachineState)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (ws : List Word)
    (c b w cr : E) (q : Word) (M : MachineState) : Prop :=
  ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (al : List E) (rs : List FoldRound)
    (sub : Model.SubspaceRust) (nb : Nat) (nr : List (BitVec 8)) (high op : List E) (ov : E)
    (qs : List (BitVec 64)) (lam : E) (words : List (List (BitVec 64))) (nev : E),
    QV env top regs cfg lv s rate rest c al rs sub nb nr high op ov qs lam X0 ∧
    nw = words.length ∧ ArrayAt 16 Merkle.SliceWordsAt X0 wp words ∧
    RunAt env X0 (regs .x10) G (mW (lvd regs cfg basis lv rate rest s c al rs sub) nr high op ov qs lam words) ∧
    bOf regs lv al rs sub high qs lam words j = some b ∧ HiKept top X0 M ∧
    words.getD j [] = ws ∧ q = qs.getD j 0 ∧ w = (qwOf lam qs).getD j 0 ∧
    Model.novelEvalRust high (whatOf sub qs j) = some nev ∧
    cr = Model.mulKE nev ((whatOf sub qs j).getD (LOf regs - al.length) 0)

/-- **The spilled values** at `M`: `b` at `sp + 0x128`, `0x118`, the weight `w` at `sp + 0x110`, `0x108`. -/
def SpB (top : Word) (b w : E) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551208#64) = (Model.limbs b).1 ∧
    M.getMem (top + 18446744073709551192#64) = (Model.limbs b).2 ∧
    M.getMem (top + 18446744073709551184#64) = (Model.limbs w).1 ∧
    M.getMem (top + 18446744073709551176#64) = (Model.limbs w).2

/-- **Before `fold_row` with values** (pc 990): `A5B`; `QZ`; `SpB`; the claim's first limb in `x24`, `x25`; the
    query's word in `x11`; the weight in `x8`, `x20`; the correction in `x21`, `sp + 0xb0`; the lanes at
    `sp + 0x228`. -/
def A5F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv j nw : Nat)
    (wp : Word) (X0 : MachineState) (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust)
    (basis : List E → Option E) (R : Reg → Word) (M : MachineState) : Prop :=
  A5B env ret top regs m fp N0 lv j nw wp X0 R M ∧ ∃ (ws : List Word) (c b w cr : E) (q : Word),
    QZ env top regs lv j nw wp X0 G cfg basis ws c b w cr q M ∧ SpB top b w M ∧
    R .x24 = (Model.limbs c).1 ∧ R .x25 = (Model.limbs c).1 ∧ R .x11 = q ∧
    R .x8 = (Model.limbs w).1 ∧ R .x20 = (Model.limbs w).2 ∧
    R .x21 = (Model.limbs cr).1 ∧ M.getMem (top + 18446744073709551088#64) = (Model.limbs cr).2 ∧
    RingWeight.EVecAt env M (top + 18446744073709551464#64) (Model.lanesOfRust lv ws)

/-- What level `0`'s lanes carry: `QZ`, `SpB`, the correction's first limb at `sp + 0xe8`, the claim's first limb
    in `x24`, the query's word in `x21`, the correction's second limb in `x8`. -/
def LZ (env : Env) (top : Word) (regs : Reg → Word) (lv j nw : Nat) (wp : Word) (X0 : MachineState)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (ws : List Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ (c b w cr : E) (q : Word), QZ env top regs lv j nw wp X0 G cfg basis ws c b w cr q M ∧ SpB top b w M ∧
    M.getMem (top + 18446744073709551144#64) = (Model.limbs cr).1 ∧ R .x24 = (Model.limbs c).1 ∧ R .x21 = q ∧
    R .x8 = (Model.limbs cr).2

/-- **After `alloc` with values** (pc 896). -/
def L1F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv j nw : Nat)
    (wp : Word) (X0 : MachineState) (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust)
    (basis : List E → Option E) (R : Reg → Word) (M : MachineState) : Prop :=
  L1B env ret top regs m fp N0 lv j nw wp X0 R M ∧ ∃ ws, LZ env top regs lv j nw wp X0 G cfg basis ws R M

/-- **Before `reserve` with values** (pc 908). -/
def L1bF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv j nw : Nat)
    (wp : Word) (X0 : MachineState) (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust)
    (basis : List E → Option E) (R : Reg → Word) (M : MachineState) : Prop :=
  L1bB env ret top regs m fp N0 lv j nw wp X0 R M ∧ ∃ ws, LZ env top regs lv j nw wp X0 G cfg basis ws R M

/-- **After `reserve` with values** (pc 912). -/
def L2F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv j nw : Nat)
    (wp : Word) (X0 : MachineState) (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust)
    (basis : List E → Option E) (R : Reg → Word) (M : MachineState) : Prop :=
  L2B env ret top regs m fp N0 lv j nw wp X0 R M ∧ ∃ ws, LZ env top regs lv j nw wp X0 G cfg basis ws R M

/-- **The copy loop's head with values** (pc 944), `k` words left: `LZ`, the correction's second limb also at
    `sp + 0xb0`, the query's word also in `x11`, the row's words at its slice, the buffer at `sp + 0x1e8` holding
    the `n - k` words from the last. -/
def LLF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv j nw : Nat)
    (wp : Word) (X0 : MachineState) (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust)
    (basis : List E → Option E) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  LLB env ret top regs m fp N0 lv j nw wp X0 k R M ∧ ∃ ws, LZ env top regs lv j nw wp X0 G cfg basis ws R M ∧
    M.getMem (top + 18446744073709551088#64) = R .x8 ∧ R .x11 = R .x21 ∧
    WordsAt X0 (X0.getMem (wp + BitVec.ofNat 64 (16 * j))) ws ∧
    ws.length = (R .x23).toNat ∧
    EListAt M (vecPtr M (top + 18446744073709551400#64)) (lw ws ((R .x23).toNat - k))

/-- **Past the copy loop with values** (pc 956): the buffer holding the row's words from the last. -/
def LEF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv j nw : Nat)
    (wp : Word) (X0 : MachineState) (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust)
    (basis : List E → Option E) (R : Reg → Word) (M : MachineState) : Prop :=
  LEB env ret top regs m fp N0 lv j nw wp X0 R M ∧ ∃ ws, LZ env top regs lv j nw wp X0 G cfg basis ws R M ∧
    M.getMem (top + 18446744073709551088#64) = R .x8 ∧ R .x11 = R .x21 ∧ ws.length = (R .x23).toNat ∧
    EListAt M (vecPtr M (top + 18446744073709551400#64)) (lw ws ws.length)

/-! ## Moved to the iteration's end -/

section Move

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m X0 X : MachineState}

/-- **A frame word outside `QW` kept** through an iteration. -/
theorem fw_it (hI : IT env ret top regs m X0 X) {a : Word} (h1 : top.toNat ≤ a.toNat + 704)
    (h2 : a.toNat < top.toNat) (hq : ¬ QW (a.toNat + 704 - top.toNat)) : X.getMem a = X0.getMem a := by
  have e : top + (a - top) = a := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hc : (a - top).toNat = a.toNat + 18446744073709551616 - top.toNat := by
    rw [BitVec.toNat_sub]; have := a.isLt; have := top.isLt; omega
  rw [← e]
  refine hI.2.2.2.2 _ (by rw [hc]; omega) ?_
  rw [hc, show a.toNat + 18446744073709551616 - top.toNat - 18446744073709550912 = a.toNat + 704 - top.toNat by
    omega]
  exact hq

/-- **A frame range outside `QW` kept** through an iteration. -/
theorem fr_keeps (hI : IT env ret top regs m X0 X) {a : Word} {n : Nat} (h1 : top.toNat ≤ a.toNat + 704)
    (h2 : a.toNat + n ≤ top.toNat)
    (hq : ∀ k, a.toNat + 704 - top.toNat ≤ k → k < a.toNat + n + 704 - top.toNat → ¬ QW k) : Keeps X0 X a n :=
  fun b hb => by
    unfold InRange at hb
    exact fw_it hI (by omega) (by omega) (hq _ (by omega) (by omega))

/-- A region of `n` bytes, none or below `N`, kept by a memory agreeing below `N`. -/
theorem keeps_or {N : Nat} (hz : ∀ b : Word, b.toNat < N → X.getMem b = X0.getMem b) {a : Word} {n : Nat}
    (h : n = 0 ∨ a.toNat + n ≤ N) : Keeps X0 X a n := by
  rcases h with h | h
  · intro b hb; unfold InRange at hb; omega
  · exact kb hz h

/-- `HiKept` composed. -/
theorem hi_trans {Y : MachineState} (h1 : HiKept top X0 X) (h2 : ∀ a : Word, top.toNat ≤ a.toNat →
    Y.getMem a = X.getMem a) : HiKept top X0 Y := fun a ha => (h2 a ha).trans (h1 a ha)

/-- **A vector of three words kept**: its buffer live below `X0`'s `NEXT`. -/
theorem sv_keepO {α : Type} {El : MachineState → Word → List α → Prop} {sz : Nat} {cap ptr len : Word} {nb : Nat}
    {xs : List α} (h : SV env El sz X0 cap ptr len nb xs)
    (hz : ∀ b : Word, b.toNat < (env.next X0).toNat → X.getMem b = X0.getMem b)
    (hn : (env.next X0).toNat ≤ (env.next X).toNat)
    (he : Keeps X0 X ptr (sz * xs.length) → El X0 ptr xs → El X ptr xs) : SV env El sz X cap ptr len nb xs := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, he (kb hz h5) h4, by unfold Env.Live at *; omega, h6⟩

/-- A `Vec` of words kept: its header kept, its buffer live below `X0`'s `NEXT`. -/
theorem wvec_keepO {a : Word} {ws : List Word} (h : WVecAt env X0 a ws) (ha : a.toNat + Layouts.Vec.byteSize < 2 ^ 64)
    (hk : Keeps X0 X a Layouts.Vec.byteSize)
    (hz : ∀ b : Word, b.toNat < (env.next X0).toNat → X.getMem b = X0.getMem b)
    (hn : (env.next X0).toNat ≤ (env.next X).toNat) : WVecAt env X a ws := by
  obtain ⟨ptr, cap, hv, hl⟩ := h
  exact ⟨ptr, cap, hv.keep ha hk fun hw => hw.keep (kb hz hl), by unfold Env.Live at *; omega⟩

set_option hygiene false in
/-- A frame word of `X` read as `X0`'s. -/
local macro "fw " c:term : tactic => `(tactic| rw [hI.2.2.2.2 $c (by decide) (by decide)])

/-- **`QV` moved** from the query's start to any memory `IT` relates to it and keeping the words at or above
    `top`. -/
theorem qvF_it {cfg : Model.WhirConfigRust} {lv : Nat} {s : Model.WhirLocals} {rate : Nat} {rest : List (ℕ × ℕ)}
    {c : E} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {nb : Nat} {nr : List (BitVec 8)}
    {high op : List E} {ov : E} {qs : List (BitVec 64)} {lam : E} {j nw : Nat} {wp : Word}
    (h : QV env top regs cfg lv s rate rest c al rs sub nb nr high op ov qs lam X0)
    (hD : QD env ret top regs m lv j nw wp X0) (hVF : VerifyWhirB.VF env top regs lv X0)
    (hI : IT env ret top regs m X0 X) (hH : HiKept top X0 X) (hpre : VerifyWhirT.PreT env regs m)
    (hre : regs .x2 = top) (ht : 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0) :
    QV env top regs cfg lv s rate rest c al rs sub nb nr high op ov qs lam X := by
  obtain ⟨⟨hRd, hc2, hBB⟩, ⟨hsn, hsa⟩, hdg, ⟨hhl, hhe⟩, ⟨hov, hv1, hv2⟩, hqs, ⟨hl1, hl2⟩, hwt⟩ := h
  have hz := hI.2.2.2.1
  have hn := hI.2.2.1
  have hLv := hD.2.2.2.2.2.2.2.1.lv
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hr8 : (regs .x15).toNat % 8 = 0 := hpre.2.2.2.2.2.1
  have hdr : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat + 24 < 18446744073709551616 →
      (∀ k, c.toNat - 18446744073709550912 ≤ k → k < c.toNat - 18446744073709550912 + 24 → ¬ QW k) →
      vecCap X (top + c) = vecCap X0 (top + c) ∧ vecPtr X (top + c) = vecPtr X0 (top + c) ∧
        vecLen X (top + c) = vecLen X0 (top + c) := by
    intro c h1 h2 hq
    have t8 : (c + 8#64).toNat = c.toNat + 8 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have t16 : (c + 16#64).toNat = c.toNat + 16 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    refine hdr_eq (hI.2.2.2.2 c h1 (hq _ (by omega) (by omega))) ?_ ?_
    · rw [BitVec.add_assoc]; exact hI.2.2.2.2 _ (by rw [t8]; omega) (hq _ (by rw [t8]; omega) (by rw [t8]; omega))
    · rw [BitVec.add_assoc]
      exact hI.2.2.2.2 _ (by rw [t16]; omega) (hq _ (by rw [t16]; omega) (by rw [t16]; omega))
  have nq : ∀ k, 312 ≤ k → k < 488 → ¬ QW k := fun k h1 h2 => by unfold QW; omega
  have nq2 : ∀ k, 0 ≤ k → k < 232 → k ≠ 8 → k ≠ 176 → ¬ QW k := fun k _ h2 h3 h4 => by unfold QW; omega
  obtain ⟨ca, pa, la⟩ := hdr (18446744073709551296#64) (by decide) (by decide) fun k h1 h2 =>
    nq k (by simp only [BitVec.toNat_ofNat] at h1; omega) (by simp only [BitVec.toNat_ofNat] at h2; omega)
  obtain ⟨cr, pr, lr⟩ := hdr (18446744073709551344#64) (by decide) (by decide) fun k h1 h2 =>
    nq k (by simp only [BitVec.toNat_ofNat] at h1; omega) (by simp only [BitVec.toNat_ofNat] at h2; omega)
  obtain ⟨cg, pg, lg⟩ := hdr (18446744073709551320#64) (by decide) (by decide) fun k h1 h2 =>
    nq k (by simp only [BitVec.toNat_ofNat] at h1; omega) (by simp only [BitVec.toNat_ofNat] at h2; omega)
  have hHK : HeapKept env X0 X := ⟨hn, hz⟩
  have ett : ∀ c : Nat, c < 704 → (top + BitVec.ofNat 64 (18446744073709551616 - c)).toNat = top.toNat - c :=
    fun c hc => by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨⟨rdF_keep hRd hLv.aV hLv.rV hLv.g.1 hHK ht (fun a h1 h2 => fw_it hI (by omega) (by omega)
      (nq _ (by omega) (by omega))) (fun y h1 _ => hH y (by omega)) hr8
      (by have e : (rpSlot top).toNat = top.toNat - 592 := ett 592 (by decide)
          exact fw_it hI (by omega) (by omega) (nq2 _ (by omega) (by omega) (by omega) (by omega))),
      by fw 18446744073709551224#64; exact hc2, ?_⟩,
    ⟨hsn, ?_⟩, ?_, ⟨by fw 18446744073709551064#64; exact hhl, ?_⟩,
    ⟨?_, by fw 18446744073709550984#64; exact hv1, by fw 18446744073709550976#64; exact hv2⟩, ?_,
    ⟨by fw 18446744073709550952#64; exact hl1, by fw 18446744073709550944#64; exact hl2⟩, ?_⟩
  · unfold BufBelow at hBB ⊢
    simp only [VerifyWhirW.hA, VerifyWhirW.hR, VerifyWhirW.hG] at hBB ⊢
    rw [ca, pa, cr, pr, cg, pg]
    exact hBB
  · obtain ⟨h1, h2⟩ := hsa
    have e0 := ett 384 (by decide)
    have e0' : (top + 18446744073709551232#64).toNat = top.toNat - 384 := e0
    refine ⟨wvec_keepO h1 ?_ ?_ hz hn, wvec_keepO h2 ?_ ?_ hz hn⟩
    · simp only [Layouts.Subspace.roots, Layouts.Vec.byteSize, BitVec.add_zero]; omega
    · simp only [Layouts.Subspace.roots, Layouts.Vec.byteSize, BitVec.add_zero]
      exact fr_keeps hI (by omega) (by omega) fun k h1 h2 => nq k (by omega) (by omega)
    · simp only [Layouts.Subspace.inverses, Layouts.Vec.byteSize]
      rw [toNat_add_ofNat (by omega)]; omega
    · simp only [Layouts.Subspace.inverses, Layouts.Vec.byteSize]
      exact fr_keeps hI (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
        fun k h1 h2 => nq k (by rw [toNat_add_ofNat (by omega)] at h1; omega)
          (by rw [toNat_add_ofNat (by omega)] at h2; omega)
  · have e : (top + 18446744073709551368#64).toNat = top.toNat - 248 := ett 248 (by decide)
    refine Transcript.digest_keep hdg fun y h1 h2 => fw_it hI ?_ ?_ (nq _ ?_ ?_)
    all_goals rw [toNat_alignToDword, e] at h1; rw [e] at h2; omega
  · have hv := hVF.2.1
    rw [hhl] at hv
    have e := hI.2.2.2.2 18446744073709551072#64 (by decide) (by decide)
    rw [e]
    exact hhe.keep (keeps_or hz (by simp only [List.length_map, Layouts.E.byteSize]; omega))
  · have e1 := hI.2.2.2.2 18446744073709550968#64 (by decide) (by decide)
    have e2 := hI.2.2.2.2 18446744073709550992#64 (by decide) (by decide)
    have e3 := hI.2.2.2.2 18446744073709551000#64 (by decide) (by decide)
    rw [e1, e2, e3]
    exact sv_keepO hov hz hn fun hk he => he.keep hk
  · have e1 := hI.2.2.2.2 18446744073709550960#64 (by decide) (by decide)
    have e2 := hI.2.2.2.2 18446744073709550936#64 (by decide) (by decide)
    have e3 := hI.2.2.2.2 18446744073709550928#64 (by decide) (by decide)
    unfold QsF at hqs ⊢
    rw [e1, e2, e3]
    exact sv_keepO hqs hz hn fun hk hw => hw.keep hk
  · have e1 := hI.2.2.2.2 18446744073709551488#64 (by decide) (by decide)
    have e2 := hI.2.2.2.2 18446744073709551496#64 (by decide) (by decide)
    have e3 := hI.2.2.2.2 18446744073709551504#64 (by decide) (by decide)
    unfold WtF at hwt ⊢
    rw [e1, e2, e3]
    exact sv_keepO hwt hz hn fun hk he => he.keep hk

/-- **The rows moved** from the query's start: their slices and words live below its `NEXT` (`WK`). -/
theorem rowsF_it {wp : Word} {nw : Nat} {words : List (List (BitVec 64))}
    (h : ArrayAt 16 Merkle.SliceWordsAt X0 wp words) (hw : VerifyWhirT.WK env X0 wp nw) (hnw : nw = words.length)
    (hz : ∀ b : Word, b.toNat < (env.next X0).toNat → X.getMem b = X0.getMem b) :
    ArrayAt 16 Merkle.SliceWordsAt X wp words := fun k hk => by
  have hs := h k hk
  have hk' : k < nw := hnw ▸ hk
  have hsk := hw.2 k hk'
  rcases hw.1 with h0 | ⟨-, -, hlv⟩
  · omega
  unfold Env.Live at hlv
  have e : (wp + BitVec.ofNat 64 (16 * k)).toNat = wp.toNat + 16 * k := toNat_add_ofNat (by omega)
  have e8 : (wp + BitVec.ofNat 64 (16 * k) + 8#64).toNat = wp.toNat + 16 * k + 8 := by
    rw [toNat_add_ofNat (by rw [e]; omega), e]
  unfold Merkle.SliceWordsAt at hs ⊢
  simp only [Layouts.SliceE.ptr, Layouts.SliceE.len, BitVec.add_zero] at hs ⊢
  obtain ⟨hws, hl⟩ := hs
  rw [hz _ (by rw [e]; omega), hz _ (by rw [e8]; omega)]
  refine ⟨hws.keep (keeps_or hz ?_), hl⟩
  unfold Transcript.MerkleT.SliceKT at hsk
  rw [hl] at hsk
  have := hws.1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hsk
  rcases hsk with h0 | ⟨hl', -⟩
  · exact .inl (by omega)
  · unfold Env.Live at hl'; exact .inr hl'

/-- **The run moved** from the query's start: the transcript at or above `top`, its proof's 48 bytes below the
    entry's `NEXT` or at or above `top`. -/
theorem runF_it {G : Option (Unit × Model.TState)} {k : Model.TM Unit}
    (h : RunAt env X0 (regs .x10) G k) (hB : VerifyWhirT.BaseM env ret top regs m X)
    (hpre : VerifyWhirT.PreT env regs m) (hre : regs .x2 = top) (hm0 : (env.next m).toNat ≤ (env.next X0).toNat)
    (hHK : HeapKept env X0 X) (hH : HiKept top X0 X) : RunAt env X (regs .x10) G k := by
  obtain ⟨tk, hG, ht⟩ := h
  obtain ⟨-, ⟨⟨-, haw⟩, ⟨hql, -⟩⟩, h2a, -⟩ := hpre
  rw [hre] at h2a hql
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at haw hql
  have e328 : (regs .x10 + 328#64).toNat = (regs .x10).toNat + 328 := toNat_add_ofNat (by omega)
  have hq : X0.getMem (regs .x10 + 328#64) = m.getMem (regs .x10 + 328#64) :=
    (hH _ (by rw [e328]; omega)).symm.trans hB.2.2.2
  refine ⟨tk, hG, ht.keep (by simpa using haw) (fun b hb => hH b (by unfold InRange at hb; omega)) ?_ hHK⟩
  simp only [Layouts.Transcript.proof, Layouts.Proof.byteSize]
  rw [show BitVec.ofNat 64 328 = 328#64 from rfl, hq]
  intro b hb
  unfold InRange at hb
  rcases hql with hql | hql
  · exact hHK.2 b (by omega)
  · exact hH b (by omega)

end Move

/-- **`LZ` kept** by a memory agreeing at or above `top` and on the five spilled words, the three registers kept. -/
theorem lz_keep {env : Env} {top : Word} {regs : Reg → Word} {lv j nw : Nat} {wp : Word} {X0 : MachineState}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E} {ws : List Word}
    {R R' : Reg → Word} {M M' : MachineState} (h : LZ env top regs lv j nw wp X0 G cfg basis ws R M)
    (hhi : ∀ a : Word, top.toNat ≤ a.toNat → M'.getMem a = M.getMem a)
    (hk : ∀ c : Word, (c = 18446744073709551208#64 ∨ c = 18446744073709551192#64 ∨ c = 18446744073709551184#64 ∨
      c = 18446744073709551176#64 ∨ c = 18446744073709551144#64) → M'.getMem (top + c) = M.getMem (top + c))
    (r24 : R' .x24 = R .x24) (r21 : R' .x21 = R .x21) (r8 : R' .x8 = R .x8) :
    LZ env top regs lv j nw wp X0 G cfg basis ws R' M' := by
  obtain ⟨c, b, w, cr, q, ⟨s, rate, rest, al, rs, sub, nb, nr, high, op, ov, qs, lam, words, nev, h1, h2, h3, h4,
    h5, hH, h6⟩, ⟨s1, s2, s3, s4⟩, se, h24, h21, h8⟩ := h
  exact ⟨c, b, w, cr, q, ⟨s, rate, rest, al, rs, sub, nb, nr, high, op, ov, qs, lam, words, nev, h1, h2, h3, h4, h5,
    hi_trans hH hhi, h6⟩, ⟨(hk _ (.inl rfl)).trans s1, (hk _ (.inr (.inl rfl))).trans s2,
    (hk _ (.inr (.inr (.inl rfl)))).trans s3, (hk _ (.inr (.inr (.inr (.inl rfl))))).trans s4⟩,
    (hk _ (.inr (.inr (.inr (.inr rfl))))).trans se, r24.trans h24, r21.trans h21, r8.trans h8⟩

/-! ## The batched value and the rounds -/

/-- `q` weights. -/
theorem qwOf_length (lam : E) (qs : List (BitVec 64)) : (qwOf lam qs).length = qs.length := by
  have h : ∀ (n : ℕ) (acc : E), (LeanVM.Protocol.Verifier.powersFrom acc lam n).length = n := by
    intro n
    induction n with
    | zero => intro acc; simp [LeanVM.Protocol.Verifier.powersFrom]
    | succ n ih => intro acc; simp [LeanVM.Protocol.Verifier.powersFrom, ih]
  simp [qwOf, Model.powersM_eq, LeanVM.Protocol.Verifier.powers, h]

/-- **The batched value of `j + 1` queries**: query `j`'s step, `b + qw[j] * (folded + correction)`. -/
theorem bOf_succ {regs : Reg → Word} {lv : Nat} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust}
    {high : List E} {qs : List (BitVec 64)} {lam : E} {words : List (List (BitVec 64))} {j : Nat} {b nev folded : E}
    (hb : bOf regs lv al rs sub high qs lam words j = some b) (hj : j < qs.length) (hjw : j < words.length)
    (hn : Model.novelEvalRust high (whatOf sub qs j) = some nev)
    (hf : Model.foldRowRust (Model.lanesOfRust lv (words.getD j [])) (BF64.ofBitVec (qs.getD j 0)) rs =
      some folded) :
    bOf regs lv al rs sub high qs lam words (j + 1) = some (b + (qwOf lam qs).getD j 0 *
      (folded + Model.mulKE nev ((whatOf sub qs j).getD (LOf regs - al.length) 0))) := by
  have hl : j < ((qs.zip words).zip (qwOf lam qs)).length := by
    rw [List.length_zip, List.length_zip, qwOf_length]; omega
  unfold bOf
  rw [batched_take_succ _ _ _ _ _ _ hl]
  unfold bOf at hb
  rw [hb]
  simp only [Option.bind_some, List.getElem_zip, Model.batchedStep]
  unfold whatOf at hn
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hjw] at hf
  rw [List.getD_eq_getElem _ _ hj] at hn
  simp only [hn, hf, Option.map_some]
  rw [List.getD_eq_getElem _ _ (show j < (qwOf lam qs).length by rw [qwOf_length]; exact hj)]
  unfold whatOf
  rw [List.getD_eq_getElem _ _ hj]
  rfl

/-- `FoldRound` `k`'s two elements in `foldWords`. -/
theorem foldWords_get : ∀ (rs : List FoldRound) (k : Nat) (hk : k < rs.length),
    (foldWords rs)[2 * k]'(by rw [foldWords_length]; omega) = Model.limbs rs[k].alpha ∧
      (foldWords rs)[2 * k + 1]'(by rw [foldWords_length]; omega) = Model.limbs rs[k].beta
  | [], _, hk => absurd hk (by simp)
  | r :: rs, 0, _ => by simp [foldWords]
  | r :: rs, k + 1, hk => by
    have := foldWords_get rs k (by simpa using hk)
    simp only [foldWords, List.flatMap_cons, List.cons_append, List.nil_append] at this ⊢
    simpa [show 2 * (k + 1) = 2 * k + 1 + 1 by omega] using this

/-- **The rounds as `fold_row` reads them**, from `RVecF`. -/
theorem roundsAt_of {M : MachineState} {h : Word} {rs : List FoldRound} (hr : RVecF M h rs) :
    FoldRow.RoundsAt M (vecPtr M h) rs := by
  obtain ⟨-, he⟩ := hr
  have h1 := he.1
  rw [foldWords_length] at h1
  simp only [Layouts.E.byteSize] at h1
  refine ⟨by simp only [Layouts.FoldRound.byteSize]; omega, fun k hk => ?_⟩
  obtain ⟨ea, eb⟩ := foldWords_get rs k hk
  have h2 := he.2 (2 * k) (by rw [foldWords_length]; omega)
  have h3 := he.2 (2 * k + 1) (by rw [foldWords_length]; omega)
  rw [ea] at h2
  rw [eb] at h3
  refine ⟨?_, ?_⟩
  · rw [show Layouts.FoldRound.byteSize * k + Layouts.FoldRound.alpha = Layouts.E.byteSize * (2 * k) by
      simp only [Layouts.FoldRound.byteSize, Layouts.FoldRound.alpha, Layouts.E.byteSize]; omega]
    exact h2
  · rw [show Layouts.FoldRound.byteSize * k + Layouts.FoldRound.beta = Layouts.E.byteSize * (2 * k + 1) by
      simp only [Layouts.FoldRound.byteSize, Layouts.FoldRound.beta, Layouts.E.byteSize]; omega]
    exact h3

end Rv64mc.Proof.Whir.VerifyWhirW
