/-
  LeanVM.Guest.B1.VerifySub.C.Sponge

  `verify_sub`'s sponge on its honest valuation: the runs and challenges its permutations compute
  are an honest child's.
-/

module

public import LeanVM.Guest.B1.VerifySub.C.Body
public import LeanVM.Guest.B1.VerifySub.H.Runs
public import LeanVM.Guest.B1.Gkr.SpecInv
public import LeanVM.Guest.B1.VerifySub.Bus
public import LeanVM.Guest.B1.VerifySub.Ctab
public import LeanVM.Guest.B1.VerifySub.Front
public import LeanVM.Guest.B1.Tables.Perms
import LeanVM.Protocol.KeccakHash
import LeanVM.Protocol.Verifier.Phases
import LeanVM.Guest.B1.Fs.Message
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD
import LeanVM.Guest.B1.Digest.PairComplete
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# The honest sponge

An honest child's segments (`ChildSegs`) fix each end sponge up to `Fs.Sim` (its capacity and its
queue): `sp_s1` and `H/Runs`' `ood_inv`, `bus_inv`, `ring_inv` read them back.
`ChildSegs.busEnd`: the state the bus challenges' last squeeze
writes, which `S.s3` carries (`sp_s3`); `ChildSegs.canon`: the same segments with `S.s3` that state
(`canon_hs3`).

On the honest valuation `ς = vsσ rd w args` the body computes its `KECCAK`s' outputs, each permutation
reading `KECCAK` cells (`sp_base`). `vs_chain`: from the arguments (the statement's and the IV's
digests), the stream's first eleven words, the states `squeeze_point_from` and `verify_keccak`
return and the latter's challenge (`VsSpongeIn`), the runs of the out-of-domain permutation (`ood_run`),
of `β` (`beta_run`) and of `λ` (`lambda_run`) hold `S.oodSt`, `S.s3.state` and `S.s7.perm`, the slot point
is `S.wb.1`, the ring map's challenges `S.rchs`, `c_table` their Frobenius coefficients
(`VsChain`).
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_sub"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Core.Value.Keccak (cellsOfState)
open LeanVM.Guest.B1.Fwd LeanVM.Guest.B1.Tables
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

@[expose] public section

/-! ## The Spec's runs, read back -/

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **The announced sizes' run absorbs their words**, up to `Fs.Sim`. -/
theorem sp_s1 : S.s1.Sim ((seedFs iv (statementDigest iv c.statement)).absorbAll
    (sizeWords S.logMem S.rowsN S.rate) dsObserve) := by
  obtain ⟨s'', hs, h⟩ := RunsTo.toT S.runS []
  rw [List.append_nil, readAnnouncedSizes_eq] at h
  obtain ⟨xs, st1, h1, h2⟩ := runT_bind_some h
  obtain ⟨rest, hl, hz, rfl⟩ := runT_readN_some _ _ _ _ _ _ _ h1
  have hsl : (sizeWords S.logMem S.rowsN S.rate).length = 2 + tables.length := by
    simp [sizeWords, S.hrowsL]; rfl
  obtain rfl : rest = [] := by
    have := congrArg List.length hz
    simp only [List.length_append, hsl, hl] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  rw [List.append_nil] at hz
  subst hz
  cases ho : sizesOf bytecode (sizeWords S.logMem S.rowsN S.rate) with
  | none => rw [ho] at h2; exact absurd h2 (by rintro ⟨⟩)
  | some x =>
    rw [ho] at h2
    obtain ⟨-, e⟩ := runT_pure_some (a := x) h2
    simp only [TSt.mk.injEq] at e
    rw [← e.1]
    exact hs.symm

/-- The state the bus challenges' last squeeze (`β`'s) writes: the run `verify_bus_gkr` starts from. -/
def busEnd : KeccakState := ((⟨S.busSt, []⟩ : Fs).squeezeN busBits).2.state

/-- **`S.s3` carries `busEnd`.** -/
theorem sp_s3 : S.s3.Sim ⟨S.busEnd, []⟩ := by
  have h := S.bus_inv.2.2
  refine h.trans ?_
  show Fs.Sim _ ⟨((⟨S.busSt, []⟩ : Fs).squeezeN (busBits - 1 + 1)).2.state, []⟩
  rw [squeezeN_succ']
  exact Fs.Sim.refl _

/-- **The segments with `busEnd` as the bus challenges' end sponge**: `S.s3` is fixed only up to
`Fs.Sim`, the guest computes `busEnd`. -/
def canon : ChildSegs bytecode iv c :=
  { S with
    s3 := ⟨S.busEnd, []⟩
    runB := S.runB.congr_end (t0 := ⟨S.busEnd, []⟩) S.sp_s3.1 S.sp_s3.2
    runG := S.runG.congr_start (s0 := ⟨S.busEnd, []⟩) S.sp_s3.1.symm S.sp_s3.2.symm }

theorem canon_s3 : S.canon.s3 = ⟨S.busEnd, []⟩ := rfl

theorem canon_busEnd : S.canon.busEnd = S.busEnd := by
  simp only [busEnd, busSt, spfFs, oodSt, sR, oodV, μs, canon]

/-- **`canon`'s bus end sponge is its `busEnd`** (`VsSpongeIn.hs3`). -/
theorem canon_hs3 : S.canon.s3.state = S.canon.busEnd := by
  rw [canon_s3, canon_busEnd]

end ChildSegs

/-! ## Squeezes -/

theorem sp_sqGet : ∀ (n : ℕ) (s : Fs) (i : ℕ), i < n →
    (s.squeezeN n).1.getD i 0 = challengeOf (s.squeezeN (i + 1)).2.state
  | 0, _, _, h => absurd h (by omega)
  | n + 1, s, i, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [squeezeN_succ' n s, List.getD_append _ _ _ _ (by rw [vs_squeezeN_length]; exact h)]
      exact sp_sqGet n s i h
    · rw [squeezeN_succ' i s, List.getD_append_right _ _ _ _ (by rw [vs_squeezeN_length]),
        vs_squeezeN_length, Nat.sub_self]
      rfl

/-- **Squeezes from loaded words**: the permutations from the cells `c i` (the capacity of `N`, then
cells `8 .. 11` of the run before) write the runs `o i` of the squeezes' states. -/
theorem sp_sqLoop {σ : Val} (hz : vsZeroRate.map σ = rateOf []) {N : KeccakState} {c o : ℕ → ℕ}
    (hc0 : (vRun (c 0) 4).map σ = capOf N) (hco : ∀ i, c (i + 1) = o i + 8) (n : ℕ)
    (hp : ∀ i < n, PermHolds σ (vsZeroRate ++ vRun (c i) 4) (o i)) :
    ∀ i < n, RunOf σ (vRun (o i) 12) ((⟨N, []⟩ : Fs).squeezeN (i + 1)).2.state := by
  intro i
  induction i with
  | zero => intro h; exact permA_carried (by simp) (by rw [List.map_append, hz, hc0]) (hp 0 h)
  | succ i ih =>
    intro h
    have hr := ih (by omega)
    have hTp : ((⟨N, []⟩ : Fs).squeezeN (i + 1)).2 =
        ⟨((⟨N, []⟩ : Fs).squeezeN (i + 1)).2.state, []⟩ := vs_fs_eta (vs_squeezeN_pend _ _ rfl)
    have e : ((⟨N, []⟩ : Fs).squeezeN (i + 1 + 1)).2.state =
        (⟨((⟨N, []⟩ : Fs).squeezeN (i + 1)).2.state, []⟩ : Fs).perm := by
      rw [squeezeN_succ' (i + 1), ← hTp]
      rfl
    rw [e]
    refine permA_carried (by simp) ?_ (hp (i + 1) h)
    rw [List.map_append, hz, hco, ← vRun_drop8, hr.cap_eq (by simp)]

/-- A run's cells as `cellsList`. -/
theorem sp_runCells {σ : Val} {b : ℕ} {T : KeccakState} (h : RunOf σ (vRun b 12) T) :
    (List.range 12).map (fun k ↦ σ (.n (b + k))) = cellsList T := by
  apply List.ext_getElem (by simp [cellsList])
  intro k h1 h2
  have hk : k < 12 := by simpa using h1
  have e := h k hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk), Option.getD_some,
    getElem_vRun] at e
  simp only [List.getElem_map, List.getElem_range, e]
  interval_cases k <;> rfl

/-! ## Statements that hold by their equations -/

/-- An atom whose side condition is automatic, a `KECCAK`, or a packed word's limb assertion. -/
def spAutoB : Stmt → Bool
  | .atom a => !needsSide a || isKeccakA a || vsSPpk.any (atomEqb a)
  | _ => false

/-- A digest's halves are `KECCAK` cells. -/
theorem sp_halvesLimb (d : Digest256) : (digestHalves d).1.limb 2 = 0 ∧ (digestHalves d).2.limb 2 = 0 := by
  simp [digestHalves]

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "ς" => vsσ rd w args

/-- **A list of the body's statements holds** by their equations, its `KECCAK`s by their chain. -/
theorem sp_holdsAuto {C : CallRel} (hl : args.length = 6) (hb : VsKecOk ς)
    {kret : List E → Prop} :
    ∀ (l : List Stmt), (∀ s ∈ l, s ∈ vsCPre) → l.all spAutoB = true → ∀ {next : Prop}, next →
      Stmt.HoldsList C rd ς l next kret
  | [], _, _, _, hn => hn
  | s :: l, hm, ha, _, hn => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    rw [holds_cons1]
    cases s with
    | atom a =>
      refine holds_atom1.2 ⟨?_, sp_holdsAuto hl hb l (fun s hs ↦ hm s (List.mem_cons_of_mem _ hs)) ha.2 hn⟩
      have hs0 := hm _ List.mem_cons_self
      cases hk : needsSide a
      · exact holds_of_good (S := vsSL) (w := w) (vs_goodS hl hs0) (vs_side_of_not_needs hk)
      · have ha1 := ha.1
        cases hkk : isKeccakA a
        · simp only [spAutoB, hk, hkk, Bool.not_true, Bool.false_or] at ha1
          obtain ⟨b, hb', he⟩ := List.any_eq_true.mp ha1
          exact vsSPpk_holds hl a (atomEqb_sound he ▸ hb') hs0
        · cases a with
          | keccak ins outs f => exact vs_keccakHolds hl hb hs0
          | _ => simp [isKeccakA] at hkk
    | _ => simp [spAutoB] at ha

/-- **A permutation of the body holds**, its rate words `KECCAK` cells. -/
theorem sp_perm (hl : args.length = 6) (hb : VsKecOk ς) {rate cap : List V} {o : ℕ} (hr : rate.length = 8)
    (hc : cap.length = 4) (hm : permA (rate ++ cap) (vRun o 12) ∈ vsCPre) :
    PermHolds ς (rate ++ cap) o ∧ ∀ v ∈ rate, (ς v).limb 2 = 0 := by
  have h := sp_holdsAuto (C := fun _ _ _ ↦ True) (kret := fun _ ↦ True) hl hb [permA (rate ++ cap) (vRun o 12)]
    (fun s hs ↦ by rw [List.mem_singleton.1 hs]; exact hm) (by simp [spAutoB, permA, isKeccakA]) trivial
  exact ⟨(permHolds_of (by simp [hr, hc]) h).1, permLimbs_of hr hc h⟩

/-- **Four loads through a pointer to a state's cells** read its capacity. -/
theorem sp_stLoad {sec : List Stmt} (hg : ∀ s ∈ sec, GoodS rd vsSL w ς s) {p b : ℕ}
    (hsub : ∀ s ∈ stLoadT (.n p) b, s ∈ sec) (hS : ∀ j < 4, Atom.load (.n (b + j)) (.n p) (8 + j) ∉ vsSL)
    {T : KeccakState} (hT : PtrAt rd (ς (.n p)) T) : (vRun b 4).map ς = capOf T := by
  refine stLoadT_capOf (p := .n p) (b := b) (fun j hj ↦ ?_) hT.ptrOf
  have hm : Stmt.atom (.load (.n (b + j)) (.n p) (8 + j)) ∈ stLoadT (.n p) b := by
    interval_cases j <;> simp [stLoadT]
  rw [vsg_rdAt (hg _ (hsub _ hm)) (hS j hj), Digest.rdAt_of_load (hT j hj)]
  exact hT j hj

/-- The stream's first eleven words, honest. -/
def spHead {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c) : List E :=
  sizeWords S.logMem S.rowsN S.rate ++ [S.x0, S.x1, S.oodV]

/-- **The stream's first eleven words** are `spHead S`. -/
theorem sp_streamHead {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c) {k : ℕ}
    (hk : k < 11) : (Coverage.childStream bytecode iv c).getD k 0 = (spHead S).getD k 0 := by
  have hl : (spHead S).length = 11 := by simp [spHead, sizeWords, S.hrowsL]
  have e : Coverage.childStream bytecode iv c = spHead S ++
      (S.xsB ++ S.xsG ++ S.xsT ++ S.xsK ++ S.xsR ++ S.xsW) := by
    rw [S.hstream, S.ood_inv.1]
    simp [spHead]
  rw [e, List.getD_append _ _ _ _ (by rw [hl]; exact hk)]

/-- **What the honest sponge takes** of the memory and the oracle: the arguments' digests, the
stream's first eleven words, the states `squeeze_point_from` and `verify_keccak` return and the
latter's challenge; of the Spec, the bus challenges' end state (`ChildSegs.canon`). -/
structure VsSpongeIn {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (rd : Reader) (w : ℕ → E) (args : List E) : Prop where
  hl : args.length = 6
  hpi : (args.getD 0 0, args.getD 1 0) = digestHalves (statementDigest iv c.statement)
  hiv : (args.getD 2 0, args.getD 3 0) = digestHalves iv
  hws : ∀ k < 11, LoadHolds rd (w v% "stream") k ((spHead S).getD k 0)
  h364 : PtrAt rd (w v% "fs0@1") S.spfFs.state
  h584 : ∃ T, capOf T = capOf S.s6.perm ∧ PtrAt rd (w v% "sp") T
  h586 : w v% "map_first" = S.s6.squeeze.1
  hs3 : S.s3.state = S.busEnd

/-- **The honest sponge's runs and challenges** on a valuation `σ`. -/
structure VsChain {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (σ : Val) : Prop where
  ood : (List.range 12).map (fun k ↦ σ (.n (v% "ood_run" + k))) = cellsList S.oodSt
  oodCh : σ (.n v% "ood_r") = challengeOf S.oodSt
  bus : (List.range 12).map (fun k ↦ σ (.n (v% "beta_run" + k))) = cellsList S.s3.state
  beta : σ (.n v% "beta") = S.wb.2
  lam : (List.range 12).map (fun k ↦ σ (.n (v% "lambda_run" + k))) = cellsList S.s7.perm
  lamCh : σ (.n v% "lambda") = S.s7.squeeze.1
  bcp : vsBcpL σ = S.wb.1
  maps : (List.range 16).map (fun i ↦ σ (.n (vsCh i))) = S.rchs
  ctab : (List.range 64).map (fun j ↦ σ (.n (vsCtabV j))) =
    ringCoefficients (S.rchs.take ringMapWidth) (S.rchs.drop ringMapWidth)

variable {bytecode : List K} {iv : Digest256} {c : Child} {S : ChildSegs bytecode iv c}

/-- `sizeWords` has eight words. -/
theorem sp_sizeWords_length : (sizeWords S.logMem S.rowsN S.rate).length = 8 := by
  simp [sizeWords, S.hrowsL, Tables.nTables]

theorem sp_head8 : ∀ j < 3, (spHead S).getD (8 + j) 0 = [S.x0, S.x1, S.oodV].getD j 0 := by
  intro j hj
  rw [spHead, List.getD_append_right _ _ _ _ (by rw [sp_sizeWords_length]; omega), sp_sizeWords_length,
    show 8 + j - 8 = j by omega]

/-- The digests' halves are `KECCAK` cells. -/
theorem vs_argsLimb {args : List E} {iv pi : Digest256} (hpi : (args.getD 0 0, args.getD 1 0) = digestHalves pi)
    (hiv : (args.getD 2 0, args.getD 3 0) = digestHalves iv) : ∀ i < 4, (args.getD i 0).limb 2 = 0 := by
  intro i hi
  have h1 := congrArg Prod.fst hpi
  have h2 := congrArg Prod.snd hpi
  have h3 := congrArg Prod.fst hiv
  have h4 := congrArg Prod.snd hiv
  simp only at h1 h2 h3 h4
  interval_cases i
  · rw [h1]; exact (sp_halvesLimb _).1
  · rw [h2]; exact (sp_halvesLimb _).2
  · rw [h3]; exact (sp_halvesLimb _).1
  · rw [h4]; exact (sp_halvesLimb _).2

/-- **The words the permutations read first are cells**: the digests' halves, the root's, the loaded
states'. -/
theorem sp_base (H : VsSpongeIn S rd w args) : VsKecOk ς := by
  refine vs_baseOf H.hl (vs_argsLimb H.hpi H.hiv) ⟨_, H.hws 8 (by omega), ?_⟩ ⟨_, H.hws 9 (by omega), ?_⟩
    ⟨_, H.h364⟩ (H.h584.imp fun _ h ↦ h.2)
  · rw [show (8 : ℕ) = 8 + 0 from rfl, sp_head8 0 (by omega)]; exact S.hx01.1
  · rw [show (9 : ℕ) = 8 + 1 from rfl, sp_head8 1 (by omega)]; exact S.hx01.2

theorem sp_padRun (H : VsSpongeIn S rd w args) : PadRunOk ς 7 :=
  (vsHeadT_holds (C := fun _ _ _ ↦ True) (kret := fun _ ↦ True) (sp_holdsAuto H.hl (sp_base H) vsHeadT
    vsHeadT_mem (by decide +kernel) trivial)).1

/-- The stream's word `k < 11`. -/
theorem sp_word (H : VsSpongeIn S rd w args) {k : ℕ} (hk : k < 11) :
    ς (.n (vsWv k)) = (spHead S).getD k 0 := by
  rw [vs_ws H.hl hk, Digest.rdAt_of_load (H.hws k hk)]

theorem sp_packAuto : ∀ k < 8, (fsPackT (.n (vsWv k)) (vsWv k + 1) dsObserve).all spAutoB = true := by
  decide +kernel

theorem sp_oodPackAuto : (fsPackT (.n v% "x@11") v% "x@11~0" dsObserve).all spAutoB = true := by decide +kernel

/-- An announced word read through `fsNextT` from the stream, its cells packed. -/
theorem sp_wordAt (H : VsSpongeIn S rd w args) {k : ℕ} (hk : k < 8)
    (hsub : ∀ s ∈ fsNextT (.n v% "stream") k (vsWv k), s ∈ vsCPre) : WordAt rd ς k (vsWv k) := by
  refine ⟨?_, ?_⟩
  · rw [vs_w H.hl (by decide), sp_word H (by omega)]; exact H.hws k (by omega)
  · exact ((holds_fsPackT (C := fun _ _ _ ↦ True) _ _ _ True (fun _ ↦ True)).1
      (sp_holdsAuto H.hl (sp_base H) _ (fun s hs ↦ hsub s (List.mem_cons_of_mem _ hs))
        (sp_packAuto k hk) trivial)).1

theorem sp_readMem {k : ℕ} (hk : k < 8) : ∀ s ∈ fsNextT (.n v% "stream") k (vsWv k), s ∈ vsCPre := by
  intro s hs
  have hv : vsWv k = vsRB k := by simp [vsWv, hk]
  rw [hv] at hs
  have hr : s ∈ vsRead k := List.mem_append_left _ hs
  refine vsReadsT_mem s ?_
  rcases Nat.lt_or_ge k 4 with h4 | h4
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 h4, hr⟩))
  · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨k - 4, List.mem_range.2 (by omega), ?_⟩)
    rwa [show 4 + (k - 4) = k by omega]

theorem sp_vsWords (H : VsSpongeIn S rd w args) : vsWords ς = sizeWords S.logMem S.rowsN S.rate := by
  apply List.ext_getElem (by simp [vsWords, sp_sizeWords_length])
  intro k h1 h2
  have hk : k < 8 := by simpa [vsWords] using h1
  have e := sp_word H (k := k) (by omega)
  rw [show vsWv k = vsRB k by simp [vsWv, hk], spHead,
    List.getD_append _ _ _ _ (by rw [sp_sizeWords_length]; exact hk)] at e
  simp only [vsWords, List.getElem_map, List.getElem_range, e, List.getD_eq_getElem _ _ h2]

/-- **The announced words' sponge**: the run `reads_run[1]` is `S.s1`'s permutation, and `S.s1` waits on four
words. -/
theorem sp_front (H : VsSpongeIn S rd w args) :
    RunOf ς (vRun v% "reads_run[1]" 12) S.s1.perm ∧ S.s1.pend.length = 4 := by
  have hl := H.hl
  have hb := sp_base H
  obtain ⟨-, hk, hkl, -⟩ := vsHeadT_holds (C := fun _ _ _ ↦ True) (kret := fun _ ↦ True)
    (sp_holdsAuto hl hb vsHeadT vsHeadT_mem (by decide +kernel) trivial)
  obtain ⟨iv', pi', hiv', hpi', hseed⟩ := vs_seed (sp_padRun H) hk hkl
  rw [vsC_param hl (by omega), vsC_param hl (by omega)] at hiv' hpi'
  have e1 : iv' = iv := by
    rw [← digestOfScalars_digestScalars iv', ← hiv', H.hiv, digestOfScalars_digestScalars]
  have e2 : pi' = statementDigest iv c.statement := by
    rw [← digestOfScalars_digestScalars pi', ← hpi', H.hpi, digestOfScalars_digestScalars]
  subst iv' pi'
  have hw : ∀ k < 8, WordAt rd ς k (vsRB k) := fun k hk ↦ by
    have := sp_wordAt H (k := k) hk (sp_readMem hk)
    rwa [show vsWv k = vsRB k by simp [vsWv, hk]] at this
  obtain ⟨p0, z0⟩ := sp_perm hl hb (rate := vsRateOf 0) (cap := vRun 19 4) (o := v% "reads_run[0]")
    (by simp [vsRateOf]) (by simp) (vsReadsT_mem _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_singleton_self _))))
  obtain ⟨hr, hp⟩ := vs_reads hw p0 z0 (S := keccakF1600 (seedInput iv (statementDigest iv c.statement))) hseed
  rw [sp_vsWords H] at hr hp
  have hs1 : S.s1.Sim ((⟨keccakF1600 (seedInput iv (statementDigest iv c.statement)), []⟩ : Fs).absorbAll
      (sizeWords S.logMem S.rowsN S.rate) dsObserve) := S.sp_s1
  obtain ⟨p1, z1⟩ := sp_perm hl hb (rate := vsRateOf 1) (cap := vRun v% "reads_cap" 4) (o := v% "reads_run[1]")
      (by simp [vsRateOf]) (by simp) (vsRootsT_mem _ List.mem_cons_self)
  have r := perm_next_of (b := v% "reads_run[0]") (vsRateOf_eq hw (i := 1) (by omega) z1) hr p1
  rw [← hp, ← sp_vsWords H] at r
  refine ⟨?_, ?_⟩
  · rw [hs1.perm]
    rw [sp_vsWords H] at r
    exact r
  · rw [hs1.2, hp]
    simp [vsChunk, vsWords]

/-- A root half read through `fsNextCellT`, its cells copied. -/
theorem sp_halfAt (H : VsSpongeIn S rd w args) {k b : ℕ} (hk : k = 8 ∧ b = v% "x@9" ∨ k = 9 ∧ b = v% "x@10") :
    HalfAt rd ς k b := by
  have hl := H.hl
  have hm : ∀ s ∈ fsNextCellT (.n v% "stream") k b, s ∈ vsCPre := fun s hs ↦ vsRootsT_mem s (by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ hs)
    · exact List.mem_append_right _ hs)
  have hb' : vsWv k = b := by rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hk11 : k < 11 := by omega
  refine ⟨?_, ((holds_fsPackCellT (C := fun _ _ _ ↦ True) _ _ _ True (fun _ ↦ True)).1
      (sp_holdsAuto hl (sp_base H) _ (fun s hs ↦ hm s (List.mem_cons_of_mem _ hs))
        (by simp [fsPackCellT, spAutoB, needsSide]) trivial)).1⟩
  rw [vs_w hl (by decide), ← hb', sp_word H hk11]; exact H.hws k hk11

/-- **The out-of-domain permutation's run** is `S.oodSt`'s. -/
theorem sp_oodRun (H : VsSpongeIn S rd w args) : RunOf ς (vRun v% "ood_run" 12) S.oodSt := by
  have hl := H.hl
  have hb := sp_base H
  obtain ⟨ht, h4⟩ := sp_front H
  have h1 := sp_halfAt H (k := 8) (b := v% "x@9") (Or.inl ⟨rfl, rfl⟩)
  have h2 := sp_halfAt H (k := 9) (b := v% "x@10") (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨p, z⟩ := sp_perm hl hb (rate := rateIns 2 [.n v% "rate[0]@3", .n v% "rate[1]@3", .n v% "rate[2]@3",
      .n v% "rate[3]@3"] 8) (cap := vRun v% "root_cap" 4) (o := v% "ood_run") (by simp [rateIns]) (by simp)
    (vsOodT_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_singleton_self _)))))))))
  have r := perm_next_of (b := v% "reads_run[1]") (vs_rootRate (sp_padRun H) h1 h2 z S.s1.perm) ht p
  have e331 : ς (.n v% "x@9") = S.x0 := by
    rw [show (v% "x@9" : ℕ) = vsWv 8 from rfl, sp_word H (by omega), show (8 : ℕ) = 8 + 0 from rfl,
        sp_head8 0 (by omega)]
    rfl
  have e334 : ς (.n v% "x@10") = S.x1 := by
    rw [show (v% "x@10" : ℕ) = vsWv 9 from rfl, sp_word H (by omega), show (9 : ℕ) = 8 + 1 from rfl,
        sp_head8 1 (by omega)]
    rfl
  have hsR : S.sR = vsOodFs S.s1.perm ς := by
    have h4' : S.s1.pend.length = rateScalars := h4
    simp [ChildSegs.sR, Fs.absorb, h4', rateScalars, e331, e334]
  show RunOf ς (vRun v% "ood_run" 12) S.sR.perm
  rw [hsR]
  exact r

/-- **The bus challenges' runs**: the out-of-domain value's permutation, then squeeze `i` from it (`vsBusO`). -/
theorem sp_busRun0 (H : VsSpongeIn S rd w args) : RunOf ς (vRun v% "slot_run[0]" 12) S.busSt := by
  have hl := H.hl
  have hb := sp_base H
  have hO := vsOodT_good (rd := rd) (w := w) hl
  have hc : (vRun v% "value_cap" 4).map ς = capOf S.spfFs.state :=
    sp_stLoad hO (p := v% "fs0@1") (b := v% "value_cap")
      (fun s hs ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs)))
      (by decide +kernel) (by rw [vs_w hl (by decide)]; exact H.h364)
  have hn : FsPackOk ς (.n v% "x@11") v% "x@11~0" dsObserve :=
    ((holds_fsPackT (C := fun _ _ _ ↦ True) _ _ _ True (fun _ ↦ True)).1
      (sp_holdsAuto hl hb _ (fun s hs ↦ vsOodT_mem s (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hs))))))
        sp_oodPackAuto trivial)).1
  obtain ⟨p, z⟩ := sp_perm hl hb (rate := rateIns 1 [.n v% "rate[0]@4", .n v% "rate[1]@4"] 8)
    (cap := vRun v% "value_cap" 4) (o := v% "slot_run[0]") (by simp [rateIns]) (by simp)
    (vsOodT_mem _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_singleton_self _))))
  have e365 : ς (.n v% "x@11") = S.oodV := by
    rw [show (v% "x@11" : ℕ) = vsWv 10 from rfl, sp_word H (by omega), show (10 : ℕ) = 8 + 2 from rfl,
      sp_head8 2 (by omega)]
    rfl
  have hcells := fsPackT_cells hn (z _ (by simp [rateIns]))
  have hz : ς (.n v% "zero") = 0 := PadRunOk.zero (z := 8) (sp_padRun H) (by decide)
  have hrate : (rateIns 1 [.n v% "rate[0]@4", .n v% "rate[1]@4"] 8).map ς = rateOf [(S.oodV, dsObserve)] := by
    refine rateIns_words (ps := [(S.oodV, dsObserve)]) (by simp) hz ?_
    simp only [pendCells, List.take, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_cons, List.length_nil]
    rw [← e365, show Keccak.scalarCells (ς (.n v% "x@11")) dsObserve = (ς (.n v% "rate[0]@4"), ς (.n v% "rate[1]@4"))
        from hcells.symm]
  exact permA_carried (by simp) (by rw [List.map_append, hrate, hc]) p

/-- The output run of the bus challenges' squeeze `i`: the slot point's three, then `β`'s. -/
def vsBusO (i : ℕ) : ℕ := if i < busBits - 1 then v% "slot_run[1]" + 15 * i else v% "beta_run"

theorem sp_busRuns (H : VsSpongeIn S rd w args) :
    ∀ i < busBits, RunOf ς (vRun (vsBusO i) 12) ((⟨S.busSt, []⟩ : Fs).squeezeN (i + 1)).2.state := by
  have hl := H.hl
  have hb := sp_base H
  have hc0 : (vRun v% "slot_cap[0]" 4).map ς = capOf S.busSt := by
    rw [show (v% "slot_cap[0]" : ℕ) = v% "slot_run[0]" + 8 from rfl, ← vRun_drop8, (sp_busRun0 H).cap_eq (by simp)]
  refine sp_sqLoop (vsZeroRate_map (sp_padRun H)) (c := fun i ↦ if i = 0 then v% "slot_cap[0]" else vsBusO (i - 1) + 8)
    (o := vsBusO) hc0 (fun i ↦ by simp) busBits fun i hi ↦ ?_
  refine (sp_perm hl hb (by simp [vsZeroRate, rateIns]) (by simp) (vsFpwT_mem _ ?_)).1
  rcases Nat.lt_or_ge i (busBits - 1) with h | h
  · have hc : (if i = 0 then v% "slot_cap[0]" else vsBusO (i - 1) + 8) = vsFpPrev i + 8 := by
      unfold vsBusO vsFpPrev; split_ifs <;> omega
    have ho : vsBusO i = v% "slot_run[1]" + 15 * i := by unfold vsBusO; split_ifs; rfl
    rw [hc, ho]
    simp only [vsFpwT, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_range.2 h,
      List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))⟩))))))
  · obtain rfl : i = busBits - 1 := by omega
    simp only [vsFpwT, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (List.mem_singleton_self _)))

theorem sp_bcp (H : VsSpongeIn S rd w args) : vsBcpL ς = S.wb.1 := by
  have hl := H.hl
  have hb := sp_base H
  rw [S.bus_inv.2.1]
  -- the first challenge: the out-of-domain value's permutation's
  have h394 : ς (.n v% "slot_ch[0]") = challengeOf S.busSt := by
    have hc := ((holds_challengeT (C := fun _ _ _ ↦ True) _ _ _ True (fun _ ↦ True)).1
      (sp_holdsAuto hl hb _ (fun s hs ↦ vsOodT_mem s (List.mem_append_right _ hs))
        (by simp [challengeT, spAutoB, needsSide]) trivial)).1
    exact runOf_challenge (sp_busRun0 H) hc
  apply List.ext_getElem (by simp [vsBcpL, vs_squeezeN_length, busBits])
  intro i h1 h2
  simp only [vsBcpL, List.length_map, List.length_range] at h1
  simp only [vsBcpL, List.getElem_map, List.getElem_range]
  rcases i with _ | j
  · rw [List.getElem_cons_zero, show vsBcpV 0 = v% "slot_ch[0]" from rfl, h394]
  · have hj : j < busBits - 1 := by simp only [busBits] at h1 ⊢; omega
    rw [List.getElem_cons_succ, ← List.getD_eq_getElem _ 0, sp_sqGet (busBits - 1) _ j hj,
      show vsBcpV (j + 1) = v% "slot_ch[1]" + 15 * j by simp [vsBcpV]]
    have hc := ((holds_challengeT (C := fun _ _ _ ↦ True) _ _ _ True (fun _ ↦ True)).1
      (sp_holdsAuto hl hb _ (fun s hs ↦ vsFpwT_mem s (by
          simp only [vsFpwT, List.mem_append]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj,
            List.mem_append_left _ (List.mem_append_right _ hs)⟩))))))))
        (by simp [challengeT, spAutoB, needsSide]) trivial)).1
    rw [show v% "slot_run[1][1]" + 15 * j = v% "slot_run[1]" + 15 * j + 1 by ring] at hc
    have hr := sp_busRuns H j (by simp only [busBits] at hj ⊢; omega)
    rw [show vsBusO j = v% "slot_run[1]" + 15 * j by unfold vsBusO; split_ifs; rfl] at hr
    have := runOf_challenge hr hc
    rwa [show v% "slot_ch[1]~0" + 15 * j + 2 = v% "slot_ch[1]" + 15 * j by ring] at this

/-- **The ring map's challenges and `λ`'s run.** -/
theorem sp_maps (H : VsSpongeIn S rd w args) :
    (List.range 16).map (fun i ↦ ς (.n (vsCh i))) = S.rchs ∧ RunOf ς (vRun v% "lambda_run" 12) S.s7.perm ∧
      (vRun v% "lambda_cap" 4).map ς = capOf ((⟨S.ringSt, []⟩ : Fs).squeezeN 15).2.state := by
  have hl := H.hl
  have hb := sp_base H
  have hM := vsMapsT_good (rd := rd) (w := w) hl
  obtain ⟨T, hT, hP⟩ := H.h584
  have hc : (vRun v% "map_cap" 4).map ς = capOf S.ringSt := by
    rw [show S.ringSt = S.s6.perm from rfl, ← hT]
    exact sp_stLoad hM (p := v% "sp") (b := v% "map_cap")
        (fun s hs ↦ List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ hs))) (by decide +kernel) (by rw [vs_w hl (by decide)]; exact hP)
  obtain ⟨hr15, hv15, -⟩ := maps_loop (C := fun _ _ _ ↦ True) (rd := rd) (kret := fun _ ↦ True)
    (sp_padRun H) hc 15 (nx := True) (sp_holdsAuto hl hb _
      (fun s hs ↦ vsMapsT_mem s (List.mem_append_left _ (List.mem_append_right _ hs))) (by decide +kernel) trivial)
  rw [show vsMapPrev 15 = v% "lambda_cap" from rfl] at hr15
  have e587 : ς (.n (vsCh 0)) = challengeOf S.ringSt := by
    rw [show vsCh 0 = v% "map_ch[0]" from rfl, vsg_copy (hM _ (List.mem_append_left _ (List.mem_append_left _
      List.mem_cons_self))), vs_w hl (by decide), H.h586]
    rfl
  refine ⟨?_, ?_, hr15⟩
  · apply List.ext_getElem (by simp [ChildSegs.rchs, vs_squeezeN_length])
    intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, ChildSegs.rchs]
    rcases i with _ | j
    · rw [List.getElem_cons_zero, e587]
    · rw [List.getElem_cons_succ, ← List.getD_eq_getElem _ 0, hv15 j (by omega)]
  · obtain ⟨p, -⟩ := sp_perm hl hb (rate := vsZeroRate) (cap := vRun v% "lambda_cap" 4) (o := v% "lambda_run")
        (by simp [vsZeroRate, rateIns]) (by simp)
      (vsLamT_mem _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))
    have r := permA_carried (by simp) (by rw [List.map_append, vsZeroRate_map (sp_padRun H), hr15]) p
    have e : S.s7.perm = (⟨((⟨S.ringSt, []⟩ : Fs).squeezeN 15).2.state, []⟩ : Fs).perm := by
      rw [S.ring_inv.2.2.1.perm, ← vs_fs_eta (vs_squeezeN_pend 15 _ rfl)]
    rw [e]
    exact r

/-- **`c_table`'s word `8 p + b`**: `f_p · g_b^(2^(8p))`. -/
theorem sp_ctabV (hl : args.length = 6) : ∀ p < 8, ∀ b < 8,
    ς (.n (vsCtabV (8 * p + b))) = ς (.n (vsCh p)) * ς (.n (vsCh (8 + b))) ^ 2 ^ (8 * p) := by
  intro p hp b hb
  have hC := vsCtabT_good (rd := rd) (w := w) hl
  have hB : ∀ s ∈ vsCtabBlock b, GoodS rd vsSL w ς s := fun s hs ↦
    hC s (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨b, List.mem_range.2 hb, hs⟩)))
  let X : ℕ → ℕ → ℕ := fun q k ↦ if k = 0 then (if q = 0 then vsCh (8 + b) else v% "c_term[0]" + 64 * b + 1 + 9 * q - 2)
    else v% "c_term[0]" + 64 * b + 1 + 9 * q + k - 1
  have hmk : ∀ q < 7, ∀ k < 8, vsMul (v% "c_term[0]" + 64 * b + 1 + 9 * q + k) (X q k) (X q k) ∈ vsCtabBlock b :=
    fun q hq k hk ↦ List.mem_append_right _ (List.mem_flatMap.2 ⟨q, List.mem_range.2 hq,
      List.mem_append_left _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)⟩)
  have hsq : ∀ q < 7, ∀ k < 8, ς (.n (v% "c_term[0]" + 64 * b + 1 + 9 * q + k)) = ς (.n (X q 0)) ^ 2 ^ (k + 1) := by
    intro q hq k
    induction k with
    | zero =>
      intro hk
      have hlt : X q 0 < v% "c_term[0]" + 64 * b + 1 + 9 * q + 0 := by
        simp only [X, ite_true]
        split_ifs
        · simp only [vsCh]; split_ifs <;> omega
        · omega
      rw [vsg_mul hlt hlt (hB _ (hmk q hq 0 hk))]
      ring
    | succ k ih =>
      intro hk
      have e : X q (k + 1) = v% "c_term[0]" + 64 * b + 1 + 9 * q + k := by
        simp only [X, Nat.add_one_ne_zero, ↓reduceIte]; omega
      have hlt : X q (k + 1) < v% "c_term[0]" + 64 * b + 1 + 9 * q + (k + 1) := by rw [e]; omega
      rw [vsg_mul hlt hlt (hB _ (hmk q hq (k + 1) hk)), e, ih (by omega)]
      ring
  have hch : ∀ q ≤ 7, ς (.n (X q 0)) = ς (.n (vsCh (8 + b))) ^ 2 ^ (8 * q) := by
    intro q
    induction q with
    | zero => intro _; simp [X]
    | succ q ih =>
      intro hq
      have e : X (q + 1) 0 = v% "c_term[0]" + 64 * b + 1 + 9 * q + 7 := by
        simp only [X, Nat.add_one_ne_zero, ↓reduceIte]; omega
      rw [e, hsq q (by omega) 7 (by omega), ih (by omega), ← pow_mul]
      congr 1
      ring
  rcases p with _ | q
  · have e : vsCtabV (8 * 0 + b) = v% "c_term[0]" + 64 * b := by unfold vsCtabV; split_ifs <;> omega
    have hlt1 : vsCh 0 < v% "c_term[0]" + 64 * b := by simp only [vsCh]; split_ifs <;> omega
    have hlt2 : vsCh (8 + b) < v% "c_term[0]" + 64 * b := by simp only [vsCh]; split_ifs <;> omega
    rw [e, vsg_mul hlt1 hlt2 (hB _ (List.mem_append_left _ List.mem_cons_self))]
    simp
  · have e : vsCtabV (8 * (q + 1) + b) = v% "c_term[0]" + 64 * b + 1 + 9 * q + 8 := by
      unfold vsCtabV; split_ifs <;> omega
    have hlt1 : vsCh (q + 1) < v% "c_term[0]" + 64 * b + 1 + 9 * q + 8 := by simp only [vsCh]; split_ifs <;> omega
    have hm : vsMul (v% "c_term[0]" + 64 * b + 1 + 9 * q + 8) (vsCh (q + 1)) (v% "c_term[0]" + 64 * b + 1 + 9 * q + 7) ∈
        vsCtabBlock b := List.mem_append_right _ (List.mem_flatMap.2 ⟨q, List.mem_range.2 (by omega),
          List.mem_append_right _ List.mem_cons_self⟩)
    rw [e, vsg_mul hlt1 (by omega) (hB _ hm), hsq q (by omega) 7 (by omega), hch q (by omega), ← pow_mul]
    congr 2
    ring

theorem sp_range8 (F : ℕ → E) : ∀ n, (List.range (8 * n)).map F =
    (List.range n).flatMap fun p ↦ (List.range 8).map fun b ↦ F (8 * p + b)
  | 0 => rfl
  | n + 1 => by
    rw [show 8 * (n + 1) = 8 * n + 8 by ring, List.range_add, List.map_append, sp_range8 F n,
      List.range_succ (n := n), List.flatMap_append, List.flatMap_singleton, List.map_map]
    rfl

theorem sp_getD_range {α : Type} (f : ℕ → α) (d : α) {n p : ℕ} (hp : p < n) :
    ((List.range n).map f).getD p d = f p := by
  simp [List.getD_eq_getElem?_getD, hp]

theorem sp_split16 (f : ℕ → E) :
    (List.range 16).map f = (List.range 8).map f ++ (List.range 8).map fun b ↦ f (8 + b) := by
  rw [show (16 : ℕ) = 8 + 8 from rfl, List.range_add, List.map_append, List.map_map]
  rfl

theorem sp_ctab (hl : args.length = 6) :
    (List.range 64).map (fun j ↦ ς (.n (vsCtabV j))) =
      ringCoefficients (((List.range 16).map fun i ↦ ς (.n (vsCh i))).take ringMapWidth)
        (((List.range 16).map fun i ↦ ς (.n (vsCh i))).drop ringMapWidth) := by
  have h8 : ((List.range 8).map fun i ↦ ς (.n (vsCh i))).length = ringMapWidth := by
    simp [ringMapWidth]
  rw [sp_split16, List.take_left' h8, List.drop_left' h8, ringCoefficients_eq (by rw [h8]; rfl),
    show (64 : ℕ) = 8 * 8 from rfl, sp_range8]
  refine List.flatMap_congr fun p hp ↦ ?_
  rw [List.map_map]
  refine List.map_congr_left fun b hb ↦ ?_
  rw [List.mem_range] at hp hb
  have hf : ((List.range 8).map fun i ↦ ς (.n (vsCh i))).getD p 0 = ς (.n (vsCh p)) := sp_getD_range _ _ hp
  simp only [Function.comp, hf, zero_add]
  exact sp_ctabV hl p hp b hb

/-- The out-of-domain point's first coordinate is its permutation's challenge. -/
theorem sp_oodCh (H : VsSpongeIn S rd w args) : ς (.n v% "ood_r") = challengeOf S.oodSt := by
  have hc := ((holds_challengeT (C := fun _ _ _ ↦ True) (.n v% "ood_run") (.n v% "ood_run[1]") v% "ood_r~0" True
      (fun _ ↦ True)).1
    (sp_holdsAuto H.hl (sp_base H) _ (fun s hs ↦ vs_mem_slice (n := pos% «verify_sub» "ood_r~0") (by decide +kernel) hs)
      (by simp [challengeT, spAutoB, needsSide]) trivial)).1
  exact runOf_challenge (sp_oodRun H) hc

/-- The bus challenges' last is their last permutation's challenge. -/
theorem sp_beta (H : VsSpongeIn S rd w args) : ς (.n v% "beta") = S.wb.2 := by
  have hc := ((holds_challengeT (C := fun _ _ _ ↦ True) (.n v% "beta_run") (.n v% "beta_run[1]") v% "beta~0" True
      (fun _ ↦ True)).1
    (sp_holdsAuto H.hl (sp_base H) _ (fun s hs ↦ vs_mem_slice (n := pos% «verify_sub» "beta~0") (by decide +kernel) hs)
      (by simp [challengeT, spAutoB, needsSide]) trivial)).1
  rw [runOf_challenge (sp_busRuns H (busBits - 1) (by decide)) hc, S.bus_inv.2.1, squeezeN_succ']
  rfl

/-- The batching challenge is the batching permutation's challenge. -/
theorem sp_lamCh (H : VsSpongeIn S rd w args) : ς (.n v% "lambda") = S.s7.squeeze.1 := by
  have hc := ((holds_challengeT (C := fun _ _ _ ↦ True) (.n v% "lambda_run") (.n v% "lambda_run[1]") v% "lambda~0" True
      (fun _ ↦ True)).1
    (sp_holdsAuto H.hl (sp_base H) _ (fun s hs ↦ vs_mem_slice (n := pos% «verify_sub» "lambda~0") (by decide +kernel)
        hs)
      (by simp [challengeT, spAutoB, needsSide]) trivial)).1
  exact runOf_challenge (sp_maps H).2.1 hc

/-- **The honest sponge**: on the honest valuation, its runs and challenges are the child's. -/
theorem vs_chain (H : VsSpongeIn S rd w args) : VsChain S ς := by
  have hm := sp_maps H
  refine ⟨sp_runCells (sp_oodRun H), sp_oodCh H, ?_, sp_beta H, sp_runCells hm.2.1, sp_lamCh H, sp_bcp H, hm.1, ?_⟩
  · rw [H.hs3]
    exact sp_runCells (b := v% "beta_run") (sp_busRuns H (busBits - 1) (by decide))
  · rw [← hm.1]; exact sp_ctab H.hl

end
end
end LeanVM.Guest.B1.VerifySub
