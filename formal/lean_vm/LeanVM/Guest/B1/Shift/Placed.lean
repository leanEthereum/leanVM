/-
  LeanVM.Guest.B1.Shift.Placed

  `verify_shift` complete, placed, within its words, by a tree exact at every node
  (`VshCompleteAtBKE`).
-/

module

public import LeanVM.Guest.B1.Shift.Complete
public import LeanVM.Guest.B1.Tables.FlatAtT
public import LeanVM.Guest.Count.Words
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Exact.Free
import LeanVM.Guest.Memory.Restrict
import LeanVM.Guest.Memory.LoopPre
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.B1.Fwd.PureIn
import LeanVM.Guest.B1.Common.Find
import LeanVM.KernelRfl
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.Ring
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_shift»

/-!
# `verify_shift`, placed

`verify_shift`'s body is flat (`vshPre`, then its `ret`): two `HeapBuf`s (`r_w`, the round records
of `6(τ + 1)` words), one conditional call of its loop, and loads through its buffers, the cursor
at round `τ`, `words` and `weights` (`vsh_loads`).

`verify_shift_completeAtBE`: on an accepting run of `verifyShift`, `verify_shift` is complete,
placed, within `3069` words at `B2C.fs`, by a tree exact at every node (`completeAt_flatDTBR`): its
valuation one satisfying `vshSeed` at its buffers' bases (`verify_shift_condAt`), its buffers
`vshLay`'s words (any token words `tr`), its loop complete within its words
(`completeAtDTB_of_relIn`: pure, its relation on the memory restricted to its layout,
`vsh_loop_rel`), every node exact for free (`vsh_exactFree`). `VshCompleteAtBKE` states it for
every run.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Tables (MemLay)

@[expose] public section

/-! ## The body -/

/-- `verify_shift`'s statements before its `ret`. -/
noncomputable def vshPre : List Stmt := (fn% «verify_shift»).body.dropLast

theorem vsh_find : coreProgram.find? fn_idx% «verify_shift» = some fn% «verify_shift» :=
  coreProgram_find?_at (j := idx% «verify_shift») rfl

theorem vsh_body : (fn% «verify_shift»).body =
    vshPre ⧺ [.ret [.n (val% «verify_shift» "s33#0"), .n (val% «verify_shift» "s33#0[1]"),
      .n (val% «verify_shift» "s33#0[2]"), .n (val% «verify_shift» "s33#0[3]")]] := by
  kernel_rfl

theorem vsh_params : (fn% «verify_shift»).params =
    [.n (val% «verify_shift» "fs0"), .n (val% «verify_shift» "cursor"),
      .n (val% «verify_shift» "tau_g"), .n (val% «verify_shift» "chi"), .n (val% «verify_shift» "words"),
      .n (val% «verify_shift» "rho"), .n (val% «verify_shift» "weights"), .n (val% «verify_shift» "tabs")] := by
  kernel_rfl

theorem vsh_flat : vshPre.all Stmt.flat = true := by decide +kernel

theorem vsh_addrs : vshPre.filterMap Main.Stmt.addrS = [] := by decide +kernel

theorem vsh_not_loop : coreProgram.loop fn_idx% «verify_shift» = false := by decide +kernel

theorem vsh_noLoadIte : vshPre.all noLoadIte = true := by decide +kernel

theorem vsh_allocs : vshPre.filterMap Main.Stmt.allocSz =
    [(.n (val% «verify_shift» "r_w"), .inl 7),
      (.n (val% «verify_shift» "rounds"), .inr (.n (val% «verify_shift» "rounds~4")))] := by decide +kernel

/-- Not a dispatch. -/
def noDispatch : Stmt → Bool
  | .dispatch .. => false
  | _ => true

theorem vsh_noDispatch : vshPre.all noDispatch = true := by decide +kernel

theorem vsh_dispOk (σ : Val) : ∀ s ∈ vshPre, DispOk σ s := fun s hs ↦ by
  have := List.all_eq_true.mp vsh_noDispatch s hs
  cases s <;> simp_all [DispOk, noDispatch]

theorem vsh_flatCalls (σ : Val) : flatCalls vshPre σ =
    [⟨fn_idx% «verify_shift_loop0», [.n (val% «verify_shift» "s22#2"), .n (val% «verify_shift» "tau_g"),
      .n (val% «verify_shift» "rounds"), .n (val% «verify_shift» "chi"), .n (val% «verify_shift» "rho"),
      .n (val% «verify_shift» "tabs")], [], decide (σ (.n (val% «verify_shift» "s22#1")) ≠ 0)⟩] := by
  unfold flatCalls
  kernel_rfl

/-- The pointers `verify_shift` loads through and a bound on their offsets: `r_w`, the first and the
last round records, the last record's cursor, `words`, `weights`. -/
def vshLoadPtrs : List (V × ℕ) :=
  [(.n (val% «verify_shift» "r_w"), 7), (.n (val% «verify_shift» "rounds"), 6),
    (.n (val% «verify_shift» "last"), 6), (.n (val% «verify_shift» "s25#0"), 1),
    (.n (val% «verify_shift» "words"), 103), (.n (val% «verify_shift» "weights"), 74)]

theorem vsh_loads : ∀ q ∈ vshPre.filterMap Stmt.loadS, ∃ b ∈ vshLoadPtrs, q.1 = b.1 ∧ q.2 < b.2 := by
  decide +kernel

/-- A statement's atom. -/
def atomOf : Stmt → Option Atom
  | .atom a => some a
  | _ => none

/-- The atoms fixing the records' size, the loop's call and the last record. -/
def vshKeyAtoms : List Atom :=
  [.const (.n (val% «verify_shift» "rounds~0")) (word 2 0),
    .mul (.n (val% «verify_shift» "rounds~1"))
      (.n (val% «verify_shift» "tau_g")) (.n (val% «verify_shift» "rounds~0")),
    .mul (.n (val% «verify_shift» "rounds~2"))
      (.n (val% «verify_shift» "rounds~1")) (.n (val% «verify_shift» "rounds~1")),
    .mul (.n (val% «verify_shift» "rounds~3"))
      (.n (val% «verify_shift» "rounds~2")) (.n (val% «verify_shift» "rounds~1")),
    .mul (.n (val% «verify_shift» "rounds~4"))
      (.n (val% «verify_shift» "rounds~3")) (.n (val% «verify_shift» "rounds~3")),
    .const (.n (val% «verify_shift» "s22#0")) (word 1 0),
    .add (.n (val% «verify_shift» "s22#1")) (.n (val% «verify_shift» "s22#0")) (.n (val% «verify_shift» "tau_g")),
    .const (.n (val% «verify_shift» "s22#2")) (word 1 0),
    .mul (.n (val% «verify_shift» "last~0"))
      (.n (val% «verify_shift» "tau_g")) (.n (val% «verify_shift» "tau_g")),
    .mul (.n (val% «verify_shift» "last~1"))
      (.n (val% «verify_shift» "last~0")) (.n (val% «verify_shift» "tau_g")),
    .mul (.n (val% «verify_shift» "last~2"))
      (.n (val% «verify_shift» "last~1")) (.n (val% «verify_shift» "last~1")),
    .mul (.n (val% «verify_shift» "last"))
      (.n (val% «verify_shift» "rounds")) (.n (val% «verify_shift» "last~2")),
    .load (.n (val% «verify_shift» "s25#0")) (.n (val% «verify_shift» "last")) 1]

theorem vsh_keyAtoms : ∀ a ∈ vshKeyAtoms, a ∈ vshPre.filterMap atomOf := by decide +kernel

/-- **An atom of the body holds** on a valuation the body holds on. -/
theorem vsh_atom_holds {fn : Fn} (hf : coreProgram.find? fn_idx% «verify_shift» = some fn)
    (hb : fn.body = vshPre ⧺ [.ret [.n (val% «verify_shift» "s33#0"), .n (val% «verify_shift» "s33#0[1]"),
      .n (val% «verify_shift» "s33#0[2]"), .n (val% «verify_shift» "s33#0[3]")]])
    {C : CallRel} {rd : Reader} {σ : Val} {rets : List E}
    (hh : Stmt.HoldsList C rd σ fn.body False (fun r => r = rets)) {a : Atom}
    (ha : a ∈ vshKeyAtoms) : a.Holds rd σ := by
  obtain ⟨s, hs, e⟩ := List.mem_filterMap.mp (vsh_keyAtoms a ha)
  obtain rfl : s = .atom a := by
    cases s with
    | atom b => simp only [atomOf, Option.some.injEq] at e; rw [e]
    | _ => simp [atomOf] at e
  have hsat := walk_sat (P := coreProgram) fn.body (coreProgram_wf fn (List.mem_of_find?_eq_some hf)) hh
  rw [hb, walk_flat σ _ vshPre vsh_flat (vsh_dispOk σ)] at hsat
  exact (hsat.1 (.atom a) (List.mem_flatMap.mpr ⟨_, hs, by simp [flEvs, Main.slEvs]⟩)).1

theorem vsh_exactFree : ExactFreeG fn_idx% «verify_shift» :=
  exactFreeG_of (j := idx% «verify_shift») (by decide +kernel)

/-- `verify_shift`'s loop and its callees place nothing. -/
theorem vsh_loop_pure :
    coreProgram.PureIn [fn_idx% «verify_shift_loop0», fn_idx% «shift_round», fn_idx% «opening_tail_round»] :=
  Tables.pureIn_of_pureInB (by decide +kernel)

/-- `verify_shift`'s frame, its first buffer, its first round record and its loop's frame fit in `633`
words, an iteration of its loop in `81`. -/
theorem vsh_words : B2C.fs fn_idx% «verify_shift» + 13 + B2C.fs fn_idx% «verify_shift_loop0» ≤ 633 ∧
    Count.wSKt fn_idx% «verify_shift_loop0» ≤ 81 := by
  decide +kernel

/-! ## A pure relation on a restricted memory -/

/-- **A pure function's relation on the memory restricted to `R` loads from `R`**, on the memory. -/
theorem relIn_of_restrict {S : List FnId} (hS : coreProgram.PureIn S) {g : FnId} (hg : g ∈ S)
    {rd : Reader} {R : ℕ → Prop} {args rets : List E}
    (h : coreProgram.Rel (restrict rd R) g args rets) : coreProgram.RelIn rd R g args rets := by
  obtain ⟨t, hn, hv, hb, hl⟩ := relIn_of_rel_supp coreProgram_wf (restrict_supp' rd R) h
  have hT : rd.rows = (restrict rd R).rows ∧ rd.out = (restrict rd R).out ∧ rd.free = (restrict rd R).free :=
    ⟨rfl, rfl, rfl⟩
  refine ⟨t, hn, Tree.Valid.transfer hT t hv fun q hq ↦ ?_, hb, hl⟩
  have e := eqns_read_pure hS t hv (hn ▸ hg) q hq
  unfold restrict at e
  dsimp only at e
  split at e
  · exact e
  · exact absurd e (by simp)


/-! ## `verify_shift`, placed -/

/-- `verify_shift`'s buffers' sizes on a table of height `2^τ`. -/
def vshSizes (τ : ℕ) : List ℕ := [7, 6 * (τ + 1)]

/-- `verify_shift`'s buffers' honest words (`vshLay`). -/
def vshOwn (S : KeccakState) (xs chis out input prev : List E) (τ : ℕ) (cur : E) (tr : ℕ → E) :
    List (List E) :=
  [vshRs S, vshRecs S xs chis out input prev τ cur tr]

/-- The caller's words `verify_shift` reads or writes: the stream at the cursor, the point, the
claims' words, the run's point and the weights. -/
def vshLin (xs chis out input prev point wts : List E) (curE chiE wdE rhoE owE : ℕ) : Main.Layout :=
  [(curE, xs), (chiE, chis), (wdE, out ++ prev ++ input), (rhoE, point), (owE, wts)]

/-- `verify_shift`'s loop's call, its buffers from `g^b`, reading `L`. -/
def vshKid (τ b chiE rhoE tbE : ℕ) (L : Main.Layout) : Kid :=
  ⟨fn_idx% «verify_shift_loop0», true, [1, gen ^ τ, ofK (addressOfIndex (b + 7)),
    ofK (addressOfIndex chiE), ofK (addressOfIndex rhoE), ofK (addressOfIndex tbE)], L, Returns []⟩

/-- `verify_shift`'s loop's words on a table of height `2^τ`. -/
noncomputable def vshLoopB (τ : ℕ) : ℕ :=
  τ * Count.wSKt fn_idx% «verify_shift_loop0» + B2C.fs fn_idx% «verify_shift_loop0»

theorem vsh_bufL (S : KeccakState) (xs chis out input prev : List E) (τ : ℕ) (cur : E) (tr : ℕ → E) (b : ℕ) :
    bufL b (vshSizes τ) (vshOwn S xs chis out input prev τ cur tr) =
      vshLay S xs chis out input prev τ cur tr b (b + 7) := rfl

theorem vsh_own_fit (S : KeccakState) (xs chis out input prev : List E) (τ : ℕ) (cur : E) (tr : ℕ → E) :
    List.Forall₂ (fun c s => c.length ≤ s) (vshOwn S xs chis out input prev τ cur tr) (vshSizes τ) := by
  simp only [vshOwn, vshSizes, List.forall₂_cons, vshRs_length, vshRecs_length]
  exact ⟨by decide, le_rfl, .nil⟩

/-- **`verify_shift`'s bounded completeness, exact at every node**: on an accepting run of
`verifyShift (chis.take τ) out input prev` from `⟨S, []⟩` reading `xs` (point `point`, the output
words' claim `oc`, the input words' `ic`), `0 < τ ≤ 28`, with its words at the cursor `g^curE`,
`chis` at `g^chiE`, `out ++ prev ++ input` at `g^wdE`, the point at `g^rhoE` and the weights
(`vshWts`) at `g^owE`, any sponge token `tok` and returned token `t'`; it returns `t'`, the cursor
past `xs`, `I` and the output words' value. -/
def VshCompleteAtBKE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ Bsh : ℕ) : Prop :=
  ∀ (τ : ℕ) (S : KeccakState) (chis out input prev xs point : List E) (oc ic : List E × E) (s' : Fs)
    (tok t' : E) (curE chiE wdE rhoE owE tbE : ℕ), 0 < τ → τ ≤ 28 → τ ≤ chis.length →
    out.length = keccakOutputWords → input.length = keccakInputWords → prev.length = keccakPrevWords.length →
    RunsTo (verifyShift (chis.take τ) out input prev) ⟨S, []⟩ xs (point, oc, ic) s' →
    CompleteAtDTBR fs cert κ fn_idx% «verify_shift»
      [(curE, xs), (chiE, chis), (wdE, out ++ prev ++ input), (rhoE, point), (owE, vshWts S (chis.take τ) point)]
      [tok, ofK (addressOfIndex curE), gen ^ τ, ofK (addressOfIndex chiE), ofK (addressOfIndex wdE),
        ofK (addressOfIndex rhoE), ofK (addressOfIndex owE), ofK (addressOfIndex tbE)]
      (Returns [t', ofK (addressOfIndex curE) * gen ^ xs.length, ic.2, oc.2])
      (fun rd t ↦ t.Every (ExactAt coreProgram rd)) Bsh

private theorem regionL_of {L : Main.Layout} {q : ℕ × List E} (hq : q ∈ L) {i : ℕ} (h1 : q.1 ≤ i)
    (h2 : i < q.1 + q.2.length) : RegionL L i := ⟨q, hq, h1, h2⟩

section Placed

variable {cert : FnId → V → ℕ} {τ : ℕ} {S : KeccakState} {chis out input prev xs point : List E}
  {oc ic : List E × E} {s' : Fs} {tr : ℕ → E} {curE chiE wdE rhoE owE tbE : ℕ}

/-- What a memory holding the caller's words and the buffers from `g^b` reads. -/
theorem vsh_reads {rd : Reader} {b : ℕ} {wts : List E}
    (hL : MemL rd (vshLin xs chis out input prev point wts curE chiE wdE rhoE owE))
    (hB : MemL rd (bufL b (vshSizes τ) (vshOwn S xs chis out input prev τ (ofK (addressOfIndex curE)) tr))) :
    ReadsAt rd (ofK (addressOfIndex curE)) xs ∧ ReadsAt rd (ofK (addressOfIndex chiE)) chis ∧
      ReadsAt rd (ofK (addressOfIndex wdE)) (out ++ prev ++ input) ∧ ReadsAt rd (ofK (addressOfIndex rhoE)) point ∧
      ReadsAt rd (ofK (addressOfIndex owE)) wts ∧
      MemLay rd (vshLay S xs chis out input prev τ (ofK (addressOfIndex curE)) tr b (b + 7)) :=
  ⟨hL (curE, xs) (by simp [vshLin]), hL (chiE, chis) (by simp [vshLin]),
    hL (wdE, out ++ prev ++ input) (by simp [vshLin]), hL (rhoE, point) (by simp [vshLin]),
    hL (owE, wts) (by simp [vshLin]), fun q hq ↦ hB q (by rw [vsh_bufL]; exact hq)⟩

/-- **`verify_shift`'s loop, complete, placed, within its words**, reading the caller's words and
`verify_shift`'s buffers from `g^b`. -/
theorem vsh_loop_completeB (κ : ℕ) (h0 : 0 < τ) (h28 : τ ≤ 28)
    (hrun : RunsTo (verifyShift (chis.take τ) out input prev) ⟨S, []⟩ xs (point, oc, ic) s')
    (hchl : τ ≤ chis.length) (wts : List E) (b : ℕ) :
    CompleteAtDTB B2C.fs cert κ fn_idx% «verify_shift_loop0»
      (vshLin xs chis out input prev point wts curE chiE wdE rhoE owE ++
        bufL b (vshSizes τ) (vshOwn S xs chis out input prev τ (ofK (addressOfIndex curE)) tr))
      [1, gen ^ τ, ofK (addressOfIndex (b + 7)), ofK (addressOfIndex chiE), ofK (addressOfIndex rhoE),
        ofK (addressOfIndex tbE)] (Returns []) (fun _ ↦ True) (vshLoopB τ) := by
  refine completeAtDTB_of_relIn vsh_loop_pure (by simp) (fun rd t r hn hv hb ↦ ?_) fun rd hlow hk ↦ ?_
  · have h := Count.wSKt_totalLeOn (j := idx% «verify_shift_loop0») (by decide +kernel) rd t _ r hn
      (loopPre_gen h0 (by omega) _) hv hb
    simpa only [vshLoopB, List.getD_cons_succ, List.getD_cons_zero, gen_pow_eq_ofK,
      logG_spec (show τ < 2 ^ 64 - 1 by omega)] using h
  refine relIn_of_restrict vsh_loop_pure (by simp) ?_
  obtain ⟨hL, hB⟩ := Main.memL_append.mp (Main.memL_restrict hk fun _ h ↦ h)
  obtain ⟨hx, hchi, -, hrho, -, hm⟩ := vsh_reads hL hB
  exact vsh_loop_rel (tabs := ofK (addressOfIndex tbE)) (show (restrict rd _).free = true from hlow.free_eq)
    h0 hrun hchl hx hchi hrho hm

/-- **`verify_shift`'s valuation at its frame `fp`**: on each memory holding the caller's words and
its buffers, one satisfying its body at its buffers' bases, its calls the loop's, its loads in
those words. -/
theorem vsh_valuation (h0 : 0 < τ) (h28 : τ ≤ 28)
    (hrun : RunsTo (verifyShift (chis.take τ) out input prev) ⟨S, []⟩ xs (point, oc, ic) s') (hchl : τ ≤ chis.length)
    (hol : out.length = keccakOutputWords) (hil : input.length = keccakInputWords)
    (hpl : prev.length = keccakPrevWords.length) (κ : ℕ) (tok : E) (b : ℕ)
    (outs : List (List E × Main.Layout))
    (ho : OutsOk [vshKid τ b chiE rhoE tbE
      (vshLin xs chis out input prev point (vshWts S (chis.take τ) point) curE chiE wdE rhoE owE ++
        bufL b (vshSizes τ) (vshOwn S xs chis out input prev τ (ofK (addressOfIndex curE)) tr))] outs)
    (rd : Reader) (hlow : LowDef κ rd)
    (hB : MemL rd (bufL b (vshSizes τ) (vshOwn S xs chis out input prev τ (ofK (addressOfIndex curE)) tr)))
    (hL : MemL rd (vshLin xs chis out input prev point (vshWts S (chis.take τ) point) curE chiE wdE rhoE owE)) :
    ∃ σ : Val, (fn% «verify_shift»).params.map σ =
        [tok, ofK (addressOfIndex curE), gen ^ τ, ofK (addressOfIndex chiE), ofK (addressOfIndex wdE),
          ofK (addressOfIndex rhoE), ofK (addressOfIndex owE), ofK (addressOfIndex tbE)] ∧
      (∀ s ∈ vshPre, DispOk σ s) ∧
      Stmt.HoldsList (coreProgram.Rel rd) rd σ (fn% «verify_shift»).body False
        (fun r => r = [tr τ, ofK (addressOfIndex curE) * gen ^ xs.length, ic.2, oc.2]) ∧
      (vshPre.filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG (σ s)) = vshSizes τ ∧
      ((vshPre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
        (bases b (vshSizes τ)).map (fun b => ofK (addressOfIndex b)) ∧
      CallsMatch σ (flatCalls vshPre σ) [vshKid τ b chiE rhoE tbE
        (vshLin xs chis out input prev point (vshWts S (chis.take τ) point) curE chiE wdE rhoE owE ++
          bufL b (vshSizes τ) (vshOwn S xs chis out input prev τ (ofK (addressOfIndex curE)) tr))] outs ∧
      (∀ q ∈ vshPre.flatMap (loadsEv σ), ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
        (RegionL (vshLin xs chis out input prev point (vshWts S (chis.take τ) point) curE chiE wdE rhoE owE) i ∨
          RegionL (bufL b (vshSizes τ) (vshOwn S xs chis out input prev τ (ofK (addressOfIndex curE)) tr)) i)) ∧
      True := by
  obtain ⟨hxl, -⟩ := vsh_lengths hrun hchl
  have hopl : (out ++ prev ++ input).length = 103 := by rw [List.length_append, List.length_append, hol, hpl, hil]; rfl
  have hwl : (vshWts S (chis.take τ) point).length = 74 := vshWts_length _ _ _
  obtain ⟨hx, hchi, hwd, hrho, how, hm⟩ := vsh_reads hL hB
  obtain ⟨σ, hp, hrw, hrc, hh⟩ := vsh_seed_sem
    (args := [tok, ofK (addressOfIndex curE), gen ^ τ, ofK (addressOfIndex chiE), ofK (addressOfIndex wdE),
      ofK (addressOfIndex rhoE), ofK (addressOfIndex owE), ofK (addressOfIndex tbE)]) rfl
    ((vsh_seed_cond ..).mpr (verify_shift_condAt (tabs := ofK (addressOfIndex tbE)) hlow.free_eq h0 hrun hchl
      hol hil hpl hx hchi hwd hrho how hm))
  have hp' := hp
  rw [vsh_params] at hp'
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp'
  obtain ⟨-, -, e2, e3, e4, e5, e6, e7⟩ := hp'
  have hk : ∀ a ∈ vshKeyAtoms, a.Holds rd σ := fun a ha ↦ vsh_atom_holds vsh_find vsh_body hh ha
  simp only [vshKeyAtoms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Atom.Holds] at hk
  obtain ⟨hgen, hr1, hr2, hr3, hsz, hone, htk, hone', hl1, hl2, hl3, hlast, hcur⟩ := hk
  have esz : σ (.n (val% «verify_shift» "rounds~4")) = gen ^ (6 * (τ + 1)) := by
    rw [hsz, hr3, hr2, hr1, e2, hgen, word_gen]; ring
  have elast : σ (.n (val% «verify_shift» "last")) = ofK (addressOfIndex (b + 7 + 6 * τ)) := by
    rw [hlast, hl3, hl2, hl1, e2, hrc, ← ofK_addr_mul_gen_pow (b + 7) (6 * τ)]; ring
  have ecur : σ (.n (val% «verify_shift» "s25#0")) = ofK (addressOfIndex (curE + 2 * τ)) := by
    have h1 := vshLay_rec hm (j := τ) le_rfl 1 (by simp [vshRecW])
    rw [ofK_addr_mul_gen_pow, elast.symm] at h1
    rw [← ofK_addr_mul_gen_pow curE (2 * τ)]
    exact loadHolds_unique hcur (by simpa [vshRecW] using h1)
  have etk : σ (.n (val% «verify_shift» "s22#1")) ≠ 0 := by
    rw [htk, hone, word_one, e2]
    intro h
    have h' : gen ^ τ = 1 := (e_add_eq_zero_iff.mp h).symm
    exact absurd ((gen_pow_eq_one_iff (by omega)).mp h') (by omega)
  refine ⟨σ, hp, vsh_dispOk σ, hh, ?_, ?_, ?_, ?_, trivial⟩
  · -- the buffers' sizes
    rw [vsh_allocs]
    simp only [List.map_cons, List.map_nil, Sum.elim_inl, Sum.elim_inr, id, vshSizes, esz,
      gen_pow_eq_ofK, logG_spec (show 6 * (τ + 1) < 2 ^ 64 - 1 by omega)]
  · -- their bases
    rw [vsh_allocs]
    simp only [List.map_cons, List.map_nil, hrw, hrc, vshSizes, bases]
  · -- the loop's call
    rw [vsh_flatCalls]
    match outs, ho with
    | [o], ⟨hko, _⟩ =>
      obtain ⟨ho1, -⟩ := hko rfl
      refine ⟨rfl, by simp [vshKid, etk], fun _ ↦ ⟨?_, by simpa using ho1.symm⟩, trivial⟩
      simp only [List.map_cons, List.map_nil, hone', word_one, e2, hrc, e3, e5, e7, vshKid]
  · -- the loads
    intro q hq
    rw [flatMap_loadsEv σ vshPre vsh_noLoadIte] at hq
    obtain ⟨c, hc, e1, e2'⟩ := vsh_loads q hq
    obtain ⟨p, off⟩ := q
    simp only at e1 e2'
    subst e1
    have hbuf : ∀ i,
        RegionL (vshLay S xs chis out input prev τ (ofK (addressOfIndex curE)) tr b (b + 7)) i →
        RegionL (vshLin xs chis out input prev point (vshWts S (chis.take τ) point) curE chiE wdE rhoE owE) i ∨
          RegionL (bufL b (vshSizes τ) (vshOwn S xs chis out input prev τ (ofK (addressOfIndex curE)) tr)) i :=
      fun i h ↦ Or.inr h
    simp only [vshLoadPtrs, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at e2' ⊢
    · rw [hrw]
      exact ⟨_, Main.addr_ofK _ _, hbuf _ (regionL_of (q := (b, vshRs S)) (by simp [vshLay]) (by dsimp only; omega)
        (by simp [vshRs_length, shiftWordBits]; omega))⟩
    · rw [hrc]
      exact ⟨_, Main.addr_ofK _ _, hbuf _ (regionL_of
        (q := (b + 7, vshRecs S xs chis out input prev τ (ofK (addressOfIndex curE)) tr))
        (by simp [vshLay]) (by dsimp only; omega) (by simp [vshRecs_length]; omega))⟩
    · rw [elast]
      exact ⟨_, Main.addr_ofK _ _, hbuf _ (regionL_of
        (q := (b + 7, vshRecs S xs chis out input prev τ (ofK (addressOfIndex curE)) tr))
        (by simp [vshLay]) (by dsimp only; omega) (by simp [vshRecs_length]; omega))⟩
    · rw [ecur]
      exact ⟨_, Main.addr_ofK _ _, Or.inl (regionL_of (q := (curE, xs)) (by simp [vshLin]) (by dsimp only; omega)
        (by simp [hxl]; omega))⟩
    · rw [e4]
      exact ⟨_, Main.addr_ofK _ _, Or.inl (regionL_of (q := (wdE, out ++ prev ++ input)) (by simp [vshLin])
        (by dsimp only; omega) (by rw [hopl]; omega))⟩
    · rw [e6]
      exact ⟨_, Main.addr_ofK _ _, Or.inl (regionL_of (q := (owE, vshWts S (chis.take τ) point)) (by simp [vshLin])
        (by dsimp only; omega) (by rw [hwl]; omega))⟩

/-- **`verify_shift` is complete, placed, within `3069` words at `B2C.fs`, by a tree exact at every
node**, its round records' token cells holding the words `tr`. -/
theorem verify_shift_completeAtBE_tr (κ : ℕ) (tr : ℕ → E) (h0 : 0 < τ) (h28 : τ ≤ 28)
    (hchl : τ ≤ chis.length) (hol : out.length = keccakOutputWords) (hil : input.length = keccakInputWords)
    (hpl : prev.length = keccakPrevWords.length)
    (hrun : RunsTo (verifyShift (chis.take τ) out input prev) ⟨S, []⟩ xs (point, oc, ic) s') (tok : E) :
    CompleteAtDTBR B2C.fs cert κ fn_idx% «verify_shift»
      (vshLin xs chis out input prev point (vshWts S (chis.take τ) point) curE chiE wdE rhoE owE)
      [tok, ofK (addressOfIndex curE), gen ^ τ, ofK (addressOfIndex chiE), ofK (addressOfIndex wdE),
        ofK (addressOfIndex rhoE), ofK (addressOfIndex owE), ofK (addressOfIndex tbE)]
      (Returns [tr τ, ofK (addressOfIndex curE) * gen ^ xs.length, ic.2, oc.2])
      (fun rd t ↦ t.Every (ExactAt coreProgram rd)) 3069 := by
  refine (completeAt_flatDTBR (fs := B2C.fs) (cert := cert) vsh_find vsh_not_loop κ _ _ _ vsh_body vsh_flat
    vsh_addrs (vshSizes τ) (fun _ ↦ vshOwn S xs chis out input prev τ (ofK (addressOfIndex curE)) tr)
    (fun _ ↦ vsh_own_fit ..)
    (fun fp ↦ [vshKid τ (fp + B2C.fs fn_idx% «verify_shift») chiE rhoE tbE
      (vshLin xs chis out input prev point (vshWts S (chis.take τ) point) curE chiE wdE rhoE owE ++
        bufL (fp + B2C.fs fn_idx% «verify_shift») (vshSizes τ)
          (vshOwn S xs chis out input prev τ (ofK (addressOfIndex curE)) tr))])
    (fun _ _ ↦ True) [fun _ ↦ True] [vshLoopB τ] (vshLoopB τ)
    (fun fp ↦ ⟨fun _ ↦ vsh_loop_completeB κ h0 h28 hrun hchl _ _, trivial⟩)
    (fun fp ↦ by simp [kidsBoundL, vshKid]) (fun _ ↦ le_rfl)
    (fun fp k hk _ i ⟨q, hq, h1, h2⟩ ↦ by
      simp only [List.mem_singleton] at hk
      subst hk
      exact (List.mem_append.mp hq).imp (fun hq ↦ ⟨q, hq, h1, h2⟩) (fun hq ↦ ⟨q, hq, h1, h2⟩))
    (fun fp rd hB hL k hk ↦ by
      simp only [List.mem_singleton] at hk
      subst hk
      exact Main.memL_append.mpr ⟨hL, hB⟩)
    (fun fp outs ho rd hlow hB hL ↦ vsh_valuation h0 h28 hrun hchl hol hil hpl κ tok _ outs ho rd hlow hB hL)).monoV
    ?_ ?_
  · obtain ⟨h1, h2⟩ := vsh_words
    have : τ * Count.wSKt fn_idx% «verify_shift_loop0» ≤ τ * 81 := Nat.mul_le_mul_left τ h2
    simp only [vshSizes, vshLoopB, List.sum_cons, List.sum_nil]
    generalize τ * Count.wSKt fn_idx% «verify_shift_loop0» = m at this ⊢
    omega
  · rintro rd t r hv ⟨σ, ks, rfl, -⟩
    exact every_exact_of_free vsh_exactFree hv rfl rd

/-- **`verify_shift`'s bounded completeness, exact at every node**, at `B2C.fs` within `3069`
words (`verify_shift_completeAtBE_tr`, every token cell holding the returned token). -/
theorem verify_shift_completeAtBE (κ : ℕ) : VshCompleteAtBKE B2C.fs cert κ 3069 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ t' _ _ _ _ _ _ h0 h28 hchl hol hil hpl hrun
  exact verify_shift_completeAtBE_tr κ (fun _ ↦ t') h0 h28 hchl hol hil hpl hrun _

end Placed

end
end LeanVM.Guest.B1
