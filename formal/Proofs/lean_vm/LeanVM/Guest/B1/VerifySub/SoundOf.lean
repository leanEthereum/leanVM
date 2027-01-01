/-
  LeanVM.Guest.B1.VerifySub.SoundOf

  `verify_sub`'s run accepts what it read: the front, the Keccak phase, the ring switch, the
  batching, the stacked opening and its terminal, given its callees' soundness.
-/

module

public import LeanVM.Protocol.KeccakHash
public import LeanVM.Guest.B1.VerifySub.SoundFront
public import LeanVM.Guest.B1.VerifySub.Proof
public import LeanVM.Guest.B1.VerifySub.Interface
public import LeanVM.Guest.B1.Main.Interface
public import LeanVM.Guest.B1.Main.Frames
public import LeanVM.Guest.B1.Whir.InterfaceAt
public import LeanVM.Guest.B1.KeccakGkr.Interface
public import LeanVM.Guest.B1.KeccakClaims.InterfaceP
public import LeanVM.Guest.B1.VerifySub.RhoLoop
public import LeanVM.Guest.B1.Ring.Interface
public import LeanVM.Guest.B1.Terminal.InterfaceP
import LeanVM.Guest.B1.VerifySub.Ctab
import LeanVM.Guest.B1.VerifySub.Lam
import LeanVM.Guest.B1.VerifySub.Lanes
import LeanVM.Guest.B1.VerifySub.TermGlue
import LeanVM.Guest.B1.VerifySub.Body
import LeanVM.Guest.B1.Whir.Run
import LeanVM.Guest.B1.Bits.Tables
import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Guest.DecodeR.Bytes
import LeanVM.Guest.ValRef
import LeanVM.Protocol.Compile.Prog
import LeanVM.Guest.Data.ValNames.verify_sub
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import LeanVM.Guest.LitRef
import LeanVM.Guest.B1.KeccakClaims.Sound
import LeanVM.Guest.B1.KeccakClaims.Weights

/-!
# The call of `open_stacked`, the Keccak phase, the stream

* `vs_dispatch`: given `open_stacked`'s soundness with its witness (`open_stacked_sound_w_Spec`),
  a call of the specialization of the stack log `m` and the rate `lir` on `verify_sub`'s argument
  words (`vsOsArgs`) returns `OpenOutW` at the words and openings `vsOsW` reads off the frame map,
  the stack's root committed with the lanes the `placed` words of `g_total` fill.
* `cfg_cons`: every admissible stack log and rate has a WHIR ladder of at least one level.
* `keccakPhase_runs`: `keccakPhaseClaims` from `keccakClaims`' and `verifyKeccak`'s runs.
* `rho_reads`: the point-copy loop leaves the table's point, cut to the `KECCAK` table's height, at
  `rho`.
* `readsAt_cursor`: the words a run read at `p`, the cursor having moved to `p·g^n` past them,
  are `wordsAt p (cursorLen p q)`.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_sub"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

theorem vsWords_length (σ : Val) : (vsWords σ).length = 8 := by simp [vsWords]

theorem vsOsArgs_eq (σ : Val) : vsOsArgs σ = [σ (.n v% "rate_sel"), σ (.n v% "sumcheck_target~1"),
    σ (.n v% "batch_target"), σ (.n v% "x@9"),
    σ (.n v% "x@10"), σ (.n v% "g_total"), σ (.n v% "cursor@3"), σ (.n v% "sumcheck_target~3"),
        σ (.n v% "g_squares")] := rfl

theorem vsOsRets_eq (σ : Val) :
    vsOsRets σ = [σ (.n v% "sumcheck_target"), σ (.n v% "point"), σ (.n v% "point1"), σ (.n v% "inner_total"),
        σ (.n v% "yr_at_tail")] := rfl

/-- **The call of `open_stacked`**: the stack log's arm on the rate's selector; its returns are
`OpenOutW` at the witness of the frame map `V`. -/
theorem vs_dispatch (hos : Whir.open_stacked_sound_w_Spec Whir.open_stacked_osW) {κ : ℕ}
    (hκ : κ ≤ 32) (hκw : winTabBits ≤ κ) (L : MemoryImage κ) {rd : Reader}
    (hrd : rd = L.read) {C : CallRel}
    {V : FrameMap} {σ : Val} (hU : UnfoldsV rd C V) (hC : CallRel.Le C (coreProgram.Rel rd))
    {m lir : ℕ} (hm20 : Whir.minOpenLog ≤ m) (hm32 : m ≤ 32) (hl1 : 1 ≤ lir) (hl4 : lir ≤ 4)
    {placed : ℕ} (hplaced : placed ≤ 2 ^ m) {S : KeccakState}
    (ht : PtrOf rd (σ (.n v% "sumcheck_target~1")) S) (h114 : σ (.n v% "rate_sel") = Whir.rateSel lir)
    (h337 : σ (.n v% "g_total") = gen ^ placed) (hz331 : (σ (.n v% "x@9")).limb 2 = 0)
    (hz334 : (σ (.n v% "x@10")).limb 2 = 0) (hwin : WinTabs rd (σ (.n v% "sumcheck_target~3")))
    (hsp : SplitTabs rd (σ (.n v% "sumcheck_target~3"))) (hexp : ExpTables rd (σ (.n v% "g_squares")))
    (hc : C (Whir.openName m) (vsOsArgs σ) (vsOsRets σ)) :
    Whir.OpenOutW rd m lir (committedLanes placed m) (digestFromHalves (σ (.n v% "x@9"), σ (.n v% "x@10"))) S
      (σ (.n v% "batch_target")) (σ (.n v% "cursor@3")) (vsOsRets σ)
      (vsOsW rd V (m - Whir.minOpenLog) lir (vsOsArgs σ) (vsOsRets σ)).1
      (vsOsW rd V (m - Whir.minOpenLog) lir (vsOsArgs σ) (vsOsRets σ)).2 := by
  have hn : Whir.openNames.getD (m - Whir.minOpenLog) 0 = Whir.openName m := by
    have hA : Whir.openArms = 13 := rfl
    have hM : Whir.minOpenLog = 20 := rfl
    rw [Whir.openNames, List.getD_eq_getElem _ _ (by
      simp only [List.length_map, List.length_range]; omega)]
    simp only [List.getElem_map, List.getElem_range]
    rfl
  rw [← hn] at hc
  obtain ⟨fn, hfind, hpar, hbody⟩ := hU _ _ _ hc
  refine hos hκ hκw L rd hrd C V hU hC m lir placed hm20 hm32 hl1 hl4 hplaced _
    (σ (.n v% "sumcheck_target~1")) S (σ (.n v% "batch_target")) (σ (.n v% "x@9")) (σ (.n v% "x@10"))
        (σ (.n v% "cursor@3")) (σ (.n v% "sumcheck_target~3")) (σ (.n v% "g_squares"))
    _ fn _ ht (digestScalars_digestOfScalars _ hz331 hz334).symm hwin hsp hexp (hn ▸ hfind) ?_ hbody
  rw [hpar, vsOsArgs_eq, h114, h337]

/-- Every admissible ladder has a level. -/
theorem ladder_cons_all : ∀ μ < 33, ∀ r < 5, 20 ≤ μ → 1 ≤ r →
    ((Whir.ladder μ r).map List.isEmpty) = some false := by
  decide +kernel

theorem cfg_cons {μ r : ℕ} (h1 : 20 ≤ μ) (h2 : μ ≤ 32) (h3 : 1 ≤ r) (h4 : r ≤ 4) :
    ∃ level rest, Whir.ladder μ r = some (level :: rest) := by
  have h := ladder_cons_all μ (by omega) r (by omega) h1 h3
  rcases e : Whir.ladder μ r with _ | _ | ⟨level, rest⟩
  · rw [e] at h; simp at h
  · rw [e] at h; simp at h
  · exact ⟨level, rest, rfl⟩

/-! ## The Keccak phase -/

/-- The virtual columns' claims. -/
abbrev vsVirt (claims : List ColumnClaim) : List ColumnClaim :=
  claims.filter fun c ↦ c.column ∈ keccakVirtualColumns

/-- The output words' values `keccakClaims` takes. -/
abbrev vsOuts (claims : List ColumnClaim) : List E :=
  (List.range keccakOutputWords).map fun w ↦ ((vsVirt claims).map (·.value)).getD w 0

/-- The input words' values `keccakClaims` takes. -/
abbrev vsIns (claims : List ColumnClaim) : List E :=
  (List.range keccakInputWords).map fun v ↦
    ((vsVirt claims).map (·.value)).getD (keccakInw - keccakOut + v) 0

/-- **`keccakPhaseClaims` runs**: the virtual columns' check, `keccakClaims` on their output and
input words, then the Keccak reduction on its two claims. -/
theorem keccakPhase_runs {layout : Layout} {claims : List ColumnClaim}
    (hreq : (vsVirt claims).map (·.column) = keccakVirtualColumns ∧
      ∀ c ∈ vsVirt claims, c.point = ((vsVirt claims).headD default).point)
    {s s1 s2 : Fs} {xs : List E} {output input : List E × E} {point slices : List E}
    (h1 : RunsTo (keccakClaims (vsOuts claims) (vsIns claims)) s [] (output, input) s1)
    (h2 : RunsTo (verifyKeccak (layout.tableLogHeights.getD opKeccak 0)
      ((vsVirt claims).headD default).point output input) s1 xs (point, slices) s2) :
    RunsTo (keccakPhaseClaims layout claims) s xs
      (claims.filter (fun c ↦ c.column ∉ keccakVirtualColumns), point, slices) s2 := by
  refine RunsTo.of_eq (xs := [] ++ (xs ++ [])) ?_ rfl (by simp) rfl rfl
  unfold keccakPhaseClaims
  refine sz_runsTo_require_bind hreq ?_
  refine RunsTo.bind h1 ?_
  refine RunsTo.bind h2 ?_
  exact runsTo_ret _ _

/-- **The point-copy loop's buffer**: the table's point `chis` at `chi`, every coordinate `j < τ`
copied to `rho`, gives its first `τ` coordinates at `rho`. -/
theorem rho_reads {rd : Reader} {rho chi : E} {chis : List E} {τ : ℕ} (hτ : τ ≤ chis.length)
    (hchi : ReadsAt rd chi chis) (hloop : ∀ j < τ, RhoB rd rho chi (gen ^ j)) :
    ReadsAt rd rho (chis.take τ) := by
  intro k hk
  rw [List.length_take] at hk
  obtain ⟨w, hc, hr⟩ := hloop k (by omega)
  rw [loadHolds_mul_gen_pow, Nat.add_zero] at hc hr
  rw [List.getElem_take, ← loadHolds_unique hc (hchi k (by omega))]
  exact hr

/-- `claimLowDim` of the first virtual column's claim is the `KECCAK` table's log-height. -/
theorem claimLowDim_lane (logMem : ℕ) (taus : List ℕ) :
    Tables.claimLowDim logMem taus lit% Tables.virtAt = taus.getD opKeccak 0 := by
  have h1 : Tables.claimKappaSrc.getD lit% Tables.virtAt 0 = 7 := claimKappaSrc_lanes 0 (by decide)
  have h2 : Tables.claimKappaAdj lit% Tables.virtAt = 0 := by decide +kernel
  simp only [Tables.claimLowDim, h1, h2, Nat.add_zero, List.getD_cons_succ]
  rfl

/-! ## The stream before the opening -/

/-- **The words up to the cursor**: a run of words read at `p`, the cursor `q = p·g^n` past
them. -/
theorem readsAt_cursor {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {rd : Reader}
    (hrd : rd = L.read) {p q : E} {xs : List E} (hr : ReadsAt rd p xs)
    (hq : q = p * gen ^ xs.length) (hne : xs ≠ []) :
    wordsAt rd p (cursorLen p q) = xs := by
  have hr' : ReadsAt L.read p xs := hrd ▸ hr
  have hp : p ≠ 0 := by
    obtain ⟨x, xs', rfl⟩ := List.exists_cons_of_ne_nil hne
    exact ne_zero_of_load (by omega) L (hr' 0 (by simp))
  rw [cursorLen_eq hp hq (mem_size_le hκ L hr'), wordsAt_eq hr]

end
end LeanVM.Guest.B1.VerifySub

/-!
# Acceptance from the phases' runs

`deferred_accepts`: from the IV's sponge, if the announced sizes, the commitment, the
out-of-domain sample, the bus's challenges, `gkrPhase`, `tablesSeg`, `keccakPhaseClaims`, the ring
switch and the stacked opening run one after the other on the stream words
`xs₀, [x₀, x₁], xs_O, xs_B, xs_G, xs_T, xs_K, xs_R, xs_W` and the openings `os`, the stack's root
committed being `digestFromHalves (x₀, x₁)`, then the deferring verifier's typed run on those words
and openings accepts, with no word left.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_sub"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Whir

@[expose] public section

theorem require_true {c : Prop} [Decidable c] (h : c) : VerifierProgram.require c =
    VerifierProgram.ret () := by
  simp [VerifierProgram.require, h]

/-- **The deferring verifier accepts**, given its phases' runs. -/
theorem deferred_accepts {bytecode : List K} {iv pi : Digest256} {c : BytecodeClaim} {s0 : Fs}
    (hs0 : s0.Carries ⟨keccakF1600 (seedInput iv pi), [], none⟩)
    {L : Layout} {lir : ℕ} {xs0 : List E} {s1 : Fs}
    (h1 : RunsTo (readAnnouncedSizes bytecode) s0 xs0 (L, lir) s1)
    {level : Whir.Level} {rest : List Whir.Level}
    (hcfg : Whir.ladder L.stackLog lir = some (level :: rest)) (x0 x1 : E) (hx0 : x0.limb 2 = 0)
    (hx1 : x1.limb 2 = 0) {xsO : List E} {ood : StackClaim} {s2 : Fs}
    (h2 : RunsTo (readOod L.stackLog) ((s1.absorb x0 dsObserve).absorb x1 dsObserve) xsO ood s2)
    {xsB : List E} {wb : List E × E} {s3 : Fs}
    (h3 : RunsTo busChallenges s2 xsB wb s3)
    {xsG : List E} {r : E × List E × List E} {s4 : Fs}
    (h4 : RunsTo (Tables.gkrPhase (busDepth L)) s3 xsG r s4)
    {xsT : List E} {bc : BusResult × List ColumnClaim} {s5 : Fs}
    (h5 : RunsTo (Tables.tablesSeg (claimedBytecodeValue c) L pi wb.1 wb.2 r.2.1 r.2.2) s4 xsT bc s5)
    {xsK : List E} {kc : List ColumnClaim × List E × List E} {s6 : Fs}
    (h6 : RunsTo (keccakPhaseClaims L bc.2) s5 xsK kc s6)
    {xsR : List E} {rs : E × (List E → E)} {s7 : Fs}
    (h7 : RunsTo (ringSwitch kc.2.1 kc.2.2) s6 xsR rs s7)
    {xsW : List E} {os : List (List Opening)} {s8 : Fs} {roots' : List (Digest256 × ℕ × ℕ)}
    (h8 : RunsWith (verifyStackedOpening L.stackLog lir (stackClaims L kc.1 rs.1 rs.2 ood)) s7 xsW os
      [(digestFromHalves (x0, x1), stackShape L.stackLog lir L.stackLanes)] () s8 roots') :
    ∃ st', runId (deferringVerifierProgram c bytecode pi)
      ⟨⟨keccakF1600 (seedInput iv pi), [], none⟩,
        xs0 ++ [x0, x1] ++ xsO ++ xsB ++ xsG ++ xsT ++ xsK ++ xsR ++ xsW, os, []⟩ =
        some (true, st') ∧ st'.stream = [] := by
  have hrun0 : RunsWith (deferredFlat c bytecode pi) s0
      (xs0 ++ ([x0, x1] ++ (xsO ++ (xsB ++ (xsG ++ (xsT ++ (xsK ++ (xsR ++
        (xsW ++ ([] ++ []))))))))))
      ([] ++ ([] ++ ([] ++ ([] ++ ([] ++ ([] ++ ([] ++ ([] ++ (os ++ ([] ++ []))))))))))
      [] true s8 roots' := by
    -- the claim holds: the tables' carried run from the IV's sponge returns it
    have hcl : bc.1.bytecodePoint = c.bytecodePoint ∧ bc.1.bytecodeValue = c.bytecodeValue := by
      obtain ⟨sp1, hs1, -⟩ := h1 _ hs0 [] [] []
      obtain ⟨sp2, hs2, -⟩ := h2 _ (carries_absorb (carries_absorb hs1 x0 dsObserve) x1 dsObserve)
        [] [] []
      obtain ⟨sp3, hs3, -⟩ := h3 _ hs2 [] [] []
      obtain ⟨sp4, hs4, -⟩ := h4 _ hs3 [] [] []
      exact RunsTo.tablesSeg_claim h5 hs4
    have hc : RunsWith (commitStack L.stackLog lir L.stackLanes) s1 [x0, x1] [] []
        () ((s1.absorb x0 dsObserve).absorb x1 dsObserve)
        [(digestFromHalves (x0, x1), stackShape L.stackLog lir L.stackLanes)] := by
      rw [commitStack_eq _ hcfg]
      exact runsWith_commitP s1 x0 x1 hx0 hx1 _ _ []
    refine RunsWith.bind' (RunsTo.withRoots h1 []) ?_
    refine RunsWith.bind' hc ?_
    refine RunsWith.bind' (RunsTo.withRoots h2 _) ?_
    refine RunsWith.bind' (RunsTo.withRoots h3 _) ?_
    refine RunsWith.bind' (RunsTo.withRoots h4 _) ?_
    refine RunsWith.bind' (RunsTo.withRoots (RunsTo.tablesSeg_noCheck h5) _) ?_
    refine RunsWith.bind' (RunsTo.withRoots h6 _) ?_
    refine RunsWith.bind' (RunsTo.withRoots h7 _) ?_
    refine RunsWith.bind' h8 ?_
    refine RunsWith.bind' (a := ()) (s1 := s8) (xs := []) (os1 := []) (r1 := roots') ?_ ?_
    · rw [claimedBytecodeValue, require_true hcl]
      exact runsWith_ret () s8 roots'
    exact runsWith_ret true s8 roots'
  have hrun : RunsWith (deferredFlat c bytecode pi) s0
      (xs0 ++ [x0, x1] ++ xsO ++ xsB ++ xsG ++ xsT ++ xsK ++ xsR ++ xsW) os [] true s8 roots' :=
    RunsWith.of_eq hrun0 rfl (by simp) (by simp) rfl rfl rfl rfl
  obtain ⟨sp, -, hsp⟩ := hrun ⟨keccakF1600 (seedInput iv pi), [], none⟩ hs0 [] []
  simp only [List.append_nil] at hsp
  rw [← deferred_eq] at hsp
  exact ⟨_, hsp, rfl⟩

theorem runsTo_require_true {c : Prop} [Decidable c] (h : c) (s : Fs) :
    RunsTo (VerifierProgram.require c) s [] () s := by
  rw [require_true h]; exact runsTo_ret () s

/-- **The stacked opening runs**, given its batching challenge's squeeze, `open_stacked`'s run of
`whirOpen` on the batched target and the terminal's check. -/
theorem runsWith_stacked {m lir : ℕ} {claims : List StackClaim} (hlen : claims.length ≤ v% "fs0@2~4")
    {s s1 s2 : Fs} {lam : E} (hs : s.squeeze = (lam, s1)) {xs : List E}
    {os : List (List Opening)} {roots roots' : List (Digest256 × ℕ × ℕ)} {w : Whir.WhirEnd}
    (hW : Whir.RunsWith (Whir.whirOpen m lir (dot (powers lam claims.length) (claims.map (·.2))))
      s1 xs os roots w s2 roots')
    (hacc : w.Accepts fun x ↦ dot (powers lam claims.length) (claims.map fun c ↦ c.1 x)) :
    Whir.RunsWith (verifyStackedOpening m lir claims) s xs os roots () s2 roots' := by
  have e : verifyStackedOpening m lir claims =
      (VerifierProgram.require (StackedOk claims)).bind fun _ ↦
        VerifierProgram.sampleChallenge.bind fun lam ↦
          (Whir.whirOpen m lir (dot (powers lam claims.length) (claims.map (·.2)))).bind fun w ↦
            VerifierProgram.require (w.Accepts fun x ↦ dot (powers lam claims.length)
              (claims.map fun c ↦ c.1 x)) := by
    rw [verifyStackedOpening_nf]
    simp only [Whir.verifyWhir_split, VerifierProgram.bind_eq]
  rw [e]
  have hsam : RunsTo VerifierProgram.sampleChallenge s [] lam s1 := by
    have := runsTo_sampleE s
    rw [hs] at this
    exact this
  have h3 : Whir.RunsWith ((Whir.whirOpen m lir (dot (powers lam claims.length)
      (claims.map (·.2)))).bind fun w ↦ VerifierProgram.require (w.Accepts fun x ↦
        dot (powers lam claims.length) (claims.map fun c ↦ c.1 x))) s1 (xs ++ []) (os ++ []) roots
      () s2 roots' :=
    Whir.RunsWith.bind' hW (Whir.RunsTo.withRoots (runsTo_require_true hacc s2) roots')
  have h2 : Whir.RunsWith (VerifierProgram.sampleChallenge.bind fun lam' ↦
      (Whir.whirOpen m lir (dot (powers lam' claims.length) (claims.map (·.2)))).bind fun w ↦
        VerifierProgram.require (w.Accepts fun x ↦ dot (powers lam' claims.length)
          (claims.map fun c ↦ c.1 x))) s ([] ++ (xs ++ [])) ([] ++ (os ++ [])) roots () s2 roots' :=
    Whir.RunsWith.bind' (Whir.RunsTo.withRoots hsam roots) h3
  have h := Whir.RunsWith.bind' (f := fun _ ↦ VerifierProgram.sampleChallenge.bind fun lam' ↦
      (Whir.whirOpen m lir (dot (powers lam' claims.length) (claims.map (·.2)))).bind fun w ↦
        VerifierProgram.require (w.Accepts fun x ↦ dot (powers lam' claims.length)
          (claims.map fun c ↦ c.1 x)))
    (Whir.RunsTo.withRoots (runsTo_require_true (c := StackedOk claims)
      (stackedOk_of (by unfold maxStackedClaims; omega)) s) roots) h2
  exact Whir.RunsWith.of_eq h rfl (by simp) (by simp) rfl rfl rfl rfl

end
end LeanVM.Guest.B1.VerifySub

/-!
# `verify_sub` is sound

`VsCallees bytecode rd`: the soundness of `verify_sub`'s callees on the reader `rd`
(`certify_placement`, `verify_bus_gkr`, `verify_tables`, `keccak_claims`, `verify_keccak`,
`ring_switch_target`, `check_opening_terminal`).

`VerifySubRun`: what a call establishes of what it read (`vsPiOf`): the deferring verifier's typed
run on it accepts with no scalar left, and each phase of openings agrees (`PhaseAgrees`).
`verify_sub_run_of` proves it, and `VerifySubRun.out` gives `Main.VerifySubOut` at the bytes.

The front (`vs_front`) gives the phases up to `tablesSeg` and the Keccak phase's calls. Here the
virtual columns' claims (`Lanes.lanes_facts`) give `keccak_claims` its words; the point-copy loop
(`rho_loop`) gives `verify_keccak` the table's point, cut to the `KECCAK` table's height, at
`rho`; `keccak_claims`' sponge, named by its pointer, is the one `verify_keccak` starts from; the
two make `keccakPhaseClaims`' run. The ring map's challenges give `ringSwitch`'s run,
`λ` and the target the batched claim of the ring claim, the kept claims and the out-of-domain
claim, the dispatch `open_stacked`'s run, and the terminal its check, which together are
`verifyStackedOpening`'s run (`deferred_accepts`). The decoded scalars are the stream's up to the
cursor handed to `open_stacked`, then `open_stacked`'s, whose openings agree, and
`DecodeR.verifyDeferred_decoderBytes` gives their bytes' acceptance.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_sub"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **`verify_sub`'s callees are sound** on the reader `rd`. -/
structure VsCallees (bytecode : List K) (rd : Reader) : Prop where
  cp : Tables.certify_placement_Spec rd
  bg : Tables.verify_bus_gkr_SpecP coreProgram rd
  vt : Tables.verify_tables_SpecP coreProgram bytecode rd
  kc : keccak_claims_SpecP coreProgram rd
  vk : verify_keccak_SpecP coreProgram rd
  rt : ring_switch_target_Spec
  term : check_opening_terminal_SpecP coreProgram rd

/-- **What a `verify_sub` call establishes of what it read**: its first four cells hold a public
input and an IV, its sixth argument the child proof's claim on the bytecode, and the deferring
verifier's typed run on the scalars and openings `r` accepts, with no scalar left, each phase of
openings agreeing. -/
def VerifySubRun (bytecode : List K) (rd : Reader) (args : List E) (r : Read) : Prop :=
  ∃ pi0 pi1 s0 s1 gsq out, args = [pi0, pi1, s0, s1, gsq, out] ∧
    ∃ (iv pi : Digest256) (fresh : BytecodeClaim) (st' : TypedState), (s0, s1) = digestHalves iv ∧
      (pi0, pi1) = digestHalves pi ∧ fresh.bytecodePoint.length = bytecodeVars ∧
      ReadsAt rd out (BytecodeClaim.toWords fresh) ∧
      runTyped (m := Id) keccak256 keccakF1600 (deferringVerifierProgram fresh bytecode pi)
        ⟨⟨keccakF1600 (seedInput iv pi), [], none⟩, r.scalars, r.openings, []⟩ = some (true, st') ∧
      st'.stream = [] ∧ ∀ phase ∈ r.openings, PhaseAgrees keccak256 phase

/-- **The bytes of what was read are accepted.** -/
theorem VerifySubRun.out {bytecode : List K} {rd : Reader} {args : List E} {r : Read}
    (h : VerifySubRun bytecode rd args r) :
    Main.VerifySubOut bytecode rd args (DecodeR.decoderBytes bytecode r.scalars r.openings) := by
  obtain ⟨pi0, pi1, s0, s1, gsq, out, hargs, iv, pi, fresh, st', hiv, hpi, hfl, hfr, hrun, -,
    hag⟩ := h
  exact ⟨pi0, pi1, s0, s1, gsq, out, hargs, iv, pi, fresh, hiv, hpi, hfl, hfr,
    DecodeR.verifyDeferred_decoderBytes hrun hag⟩

/-- **`verify_sub`'s run accepts what it read**, given its callees' soundness and
`open_stacked`'s with its witness. -/
theorem verify_sub_run_of (hos : Whir.open_stacked_sound_w_Spec Whir.open_stacked_osW)
    (bytecode : List K) (hbl : bytecode.length = 2 ^ bytecodeVars) {κ : ℕ} (L : MemoryImage κ)
    (hκ : κ ≤ 32) (rd : Reader) (hrd : rd = L.read) (hcs : VsCallees bytecode rd) (C : CallRel)
    (V : FrameMap) (hU : UnfoldsV rd C V) (hLe : CallRel.Le C (coreProgram.Rel rd)) (σ : Val)
    (rets : List E)
    (hb : Stmt.HoldsList C rd σ (Fn.body fn% «verify_sub») False (fun rs ↦ rs = rets))
    (hpre : VerifySubPre rd ((fn% «verify_sub»).params.map σ)) :
    rets = [] ∧ VerifySubRun bytecode rd ((fn% «verify_sub»).params.map σ) (vsPiOf rd σ V) := by
  obtain ⟨hexp, hwin, hsplit⟩ : ExpTables rd (σ (.n v% "g_squares")) ∧ ExpWinTab rd (σ (.n v% "g_squares")) ∧
      ExpSplitTab rd (σ (.n v% "g_squares")) := by
    simpa [VerifySubPre, vs_params] using hpre
  have hκw : winTabBits ≤ κ := winTab_kappa hκ L (by rw [← hrd]; exact hwin)
  have hbl' : bytecode.length = 2 ^ 23 := hbl
  rw [show Fn.body fn% «verify_sub» = vsT from vs_body] at hb
  obtain ⟨⟨F⟩, hb⟩ := vs_front hκ L hrd hLe hbl' hcs.cp hcs.bg hcs.vt hexp hwin hb
  set lay := Tables.layoutOf bytecode F.logMem F.rowsN with hlay
  have hdep34 : busDepth lay < 34 := F.hdep34
  set τ := (Tables.tableHeightsOf F.rowsN).getD opKeccak 0 with hτdef
  have hHL := tableHeights_length F.hrowsL
  -- the tables' context
  obtain ⟨chis, hbpR, hgmu, hchi, -, -, -, hcol, hpts⟩ := F.hctx
  -- the virtual columns' claims
  have hall := allRet_tablesSeg (claimedBytecodeValue ⟨F.bus.bytecodePoint, σ (.n v% "bc_value")⟩)
    (layoutOf_ok bytecode F.logMem F.hrowsL) F.pi F.slots (σ (.n v% "beta")) F.r.2.1 F.r.2.2
  obtain ⟨row, hvirt⟩ := RunsTo.allRet F.hT (sp := ⟨F.S3, [], none⟩) ⟨rfl, rfl, rfl⟩ hall
  have hpts' : ∀ j (p : List E), (F.claims.map (·.point))[j]? = some p →
      (j < Tables.nPooled →
        p.length = Tables.claimLowDim F.logMem (Tables.tableHeightsOf F.rowsN) j) ∧
      (Tables.nBusClaims ≤ j → j < Tables.nPooled → p = chis.take p.length) :=
    fun j p hp ↦ ⟨(hpts j p hp).1, (hpts j p hp).2.2⟩
  obtain ⟨hreq, hhead, hwords⟩ := lanes_facts hvirt F.hcl hcol hpts' F.hcew
  -- the `KECCAK` table's height is at most the table point's length
  have hτc : τ ≤ chis.length := by
    have hlane : lit% Tables.virtAt < (F.claims.map (·.point)).length := by
      rw [List.length_map, F.hcl]; decide
    obtain ⟨hl, -, ht⟩ := hpts lit% Tables.virtAt _ (List.getElem?_eq_getElem hlane)
    have e1 := hl (by decide)
    rw [show lay.logMemory = F.logMem from rfl,
      show lay.tableLogHeights = Tables.tableHeightsOf F.rowsN from rfl, claimLowDim_lane] at e1
    have e2 := congrArg List.length (ht (by decide) (by decide))
    rw [List.length_take] at e2
    omega
  have hτ9 : 9 ≤ τ := tau_ge F.hrowsL
  have hτ28 : τ ≤ 28 := by have := F.hτ25; omega
  -- the point-copy loop: the table's point, cut to `τ`, at `rho`
  have hrho : ReadsAt rd (σ (.n v% "rho")) (chis.take τ) := by
    have hne : σ (.n v% "s63#1") ≠ 0 := by
      rw [F.h576, F.h571]; exact vs_one_add_gpow_ne (by omega) (by omega)
    have hc := hLe _ _ _ (F.hloop hne)
    simp only [List.map_cons, List.map_nil, F.h577, F.h571] at hc
    exact rho_reads hτc hchi (rho_loop (by omega) (by omega) hc)
  -- `keccak_claims`, under the challenge `verify_tables` draws
  have hK := hcs.kc _ _ (hLe _ _ _ F.hkcc)
  simp only [List.map_cons, List.map_nil] at hK
  obtain ⟨cs, es, hcs', hes', hwts, hretC⟩ :=
    hK (vsOuts F.claims) (vsIns F.claims) (by simp) (by simp) (by rw [F.h580]; exact hwords)
  simp only [List.cons.injEq, and_true] at hretC
  obtain ⟨e582, e583⟩ := hretC
  have hcsL : cs.length = keccakOutputWords := by
    rw [hcs', List.length_take, kcPowers_length]; decide +kernel
  have hesL : es.length = keccakInputWords := by
    rw [hes', List.length_drop, kcPowers_length]; decide +kernel
  have hrunC : RunsTo (keccakClaims (vsOuts F.claims) (vsIns F.claims)) F.sT []
      ((keccakOutputWeights cs, dot cs (vsOuts F.claims)), (es, dot es (vsIns F.claims))) ⟨F.S4, []⟩ := by
    have h := runsTo_keccakClaims F.sT (vsOuts F.claims) (vsIns F.claims)
    rw [F.hsq] at h
    subst hcs' hes'
    exact h
  -- `verify_keccak`, from the state `verify_tables` leaves
  obtain ⟨hcsR, hesR⟩ := readsAt_append.1 hwts
  have hV := hcs.vk _ _ (hLe _ _ _ F.hvkc)
  simp only [List.map_cons, List.map_nil] at hV
  obtain ⟨xsK, point, slices, t6, s6, hxsK, hrunK, -, hzv, hslR, hptL', hslL, ht6, hretK⟩ :=
    hV F.S4 F.ht565.ptrOf
      τ (chis.take τ) cs es hτ9 hτ28 F.h571 (by rw [List.length_take]; omega) hrho hcsL hcsR hesL
      (by rw [← hcsL]; exact hesR)
  simp only [List.cons.injEq, and_true] at hretK
  obtain ⟨e584, e585, e586⟩ := hretK
  rw [List.take_take, Nat.min_self, e582, e583] at hrunK
  have hhead' : ((vsVirt F.claims).headD default).point = chis.take τ := hhead
  rw [← hhead'] at hrunK
  have h6 := keccakPhase_runs (layout := lay) hreq hrunC hrunK
  -- the ring map
  rw [holdsList_append] at hb
  obtain ⟨chs, S7, hchL, hchV, h848, hRS, hc839, hb⟩ :=
    vsMapsT_holds F.hpad (s := s6) (by rw [e584]; exact ht6) e586 hb
  rw [holdsList_append] at hb
  obtain ⟨hct, hrst, hb⟩ := vsCtabT_holds hchL hchV hb
  obtain ⟨sl', ch', hsl'L, hch'L, hsl'R, hch'R, hrt⟩ := hcs.rt rd _ _ (hLe _ _ _ hrst)
  have esl : sl' = slices := readsAt_ext (by rw [hsl'L, hslL]; rfl) hsl'R hslR
  have ech : ch' = chs := readsAt_ext (by rw [hch'L, hchL]; rfl) hch'R h848
  rw [esl, ech] at hrt
  simp only [List.cons.injEq, and_true] at hrt
  have hcoL : (ringCoefficients (chs.take ringMapWidth) (chs.drop ringMapWidth)).length = kBits := by
    rw [ringCoefficients_eq (by simp [hchL, ringMapWidth])]
    simp [List.length_flatMap, hchL, ringMapWidth, kBits]
  -- the batching
  rw [holdsList_append] at hb
  obtain ⟨hlam, hr1363, htarget, hb⟩ :=
    vsLamT_holds F.hpad hc839 F.hcl F.hpool F.hcew F.hv hb
  -- the tail
  obtain ⟨hrets, ha1977, h1979, hopen, hterm, hd1, hd2, hd3⟩ :=
    vsTailT_holds F.hst20 F.hst32 F.h341 hb
  -- the opening
  have hplaced : Tables.stackTotal (columnKappas F.logMem 19 (Tables.tableHeightsOf F.rowsN)) ≤
      2 ^ lay.stackLog := by
    rw [stackLog_eq hbl']
    exact le_pow_of_log2Ceil (le_max_right _ _)
  obtain ⟨w, s8, roots', hxsW, hW, hwL, hagW, pt, pt1, hretW, hptR, hpt1R⟩ :=
    vs_dispatch hos hκ hκw L hrd hU hLe F.hst20 F.hst32 F.hl1 F.hl4 hplaced
      (addrT_stateAt (by simp) ha1977 hr1363).ptrOf
      (by rw [F.h114, Whir.rateSel, gen_pow_eq_ofK]) F.h337 F.hz331 F.hz334
      (by rw [h1979]; exact winTabs_of_expWinTab hwin)
      (by rw [h1979]; exact splitTabs_of_expSplitTab hsplit) hexp hopen
  rw [← stackLanes_eq hbl'] at hW
  rw [vsOsRets_eq] at hretW
  simp only [List.cons.injEq, and_true] at hretW
  obtain ⟨e1980, e1981, e1982, e1983, e1984⟩ := hretW
  -- the terminal
  simp only [List.map_cons, List.map_nil] at hterm
  obtain ⟨-, hTacc⟩ := hcs.term _ _ (hLe _ _ _ hterm)
  have hbusL : F.bus.point.length = busDepth lay := by
    have hbpR' : ReadsAt L.read (σ (.n v% "zeta")) F.bus.point := hrd ▸ hbpR
    exact gen_pow_inj (by have := mem_size_le hκ L hbpR'; omega) (by omega)
      (hgmu.symm.trans F.h316)
  have hacc := hTacc lay F.bus F.claims (σ (.n v% "lambda")) point
    (ringCoefficients (chs.take ringMapWidth) (chs.drop ringMapWidth)) F.z w.point (by
      refine ⟨F.hctx, F.hP, F.hKB, layoutOf_placements hbl' _ _,
        layoutOf_stackLog hbl' _ _, F.hst32,
        by rw [hbusL]; omega, hHL, fun x hx ↦ by have := F.hh31 x hx; omega,
        F.h571, F.hkb, gTabs_of_exp hexp, rfl, hptL', hzv, hcoL, hct, hwL,
        ?_, ?_, F.hzL, F.hz, F.h339⟩
      · rw [e1981, padPoint, hwL]; exact hptR
      · rw [e1982, padPoint, hwL, List.map_append, List.map_replicate, add_zero]; exact hpt1R)
  simp only [List.getD_cons_succ, List.getD_cons_zero] at hacc
  -- the stacked opening's claims: the ring claim, the kept claims, the sample's
  have hnl := filter_notLanes_eq hcol
  set kc1 := F.claims.filter (fun c ↦ c.column ∉ keccakVirtualColumns) with hkc1
  set rs : E × (List E → E) := (ringTarget slices (chs.take ringMapWidth) (chs.drop ringMapWidth),
    fun r ↦ ringWeight point r (ringCoefficients (chs.take ringMapWidth) (chs.drop ringMapWidth)))
    with hrs
  set ood : StackClaim := (fun x ↦ eqEval F.z x, F.v) with hood
  have hcl8 : (stackClaims lay kc1 rs.1 rs.2 ood).length = lit% (vsBatched + 2) := by
    rw [hnl]
    simp [stackClaims, F.hcl, Tables.nClaims]
  have hvals : (stackClaims lay kc1 rs.1 rs.2 ood).map (·.2) =
      σ (.n v% "target@1") :: ((F.claims.take lit% Tables.virtAt ++ F.claims.drop lit% Tables.virtEnd).map (·.value) ++
          [F.v]) := by
    rw [hrs, hood, hnl, hrt]
    simp only [stackClaims, ringSwitchClaim, ColumnClaim.stackClaim, List.map_cons,
      List.map_append, List.map_map, Function.comp_def, List.map_nil, List.cons_append,
      List.append_assoc]
  have hW' : Whir.RunsWith (Whir.whirOpen lay.stackLog F.lir
      (dot (powers (σ (.n v% "lambda")) (stackClaims lay kc1 rs.1 rs.2 ood).length)
        ((stackClaims lay kc1 rs.1 rs.2 ood).map (·.2))))
      ⟨(⟨S7, []⟩ : Fs).squeeze.2.state, []⟩
      (vsOsW rd V (lay.stackLog - Whir.minOpenLog) F.lir (vsOsArgs σ) (vsOsRets σ)).1
      (vsOsW rd V (lay.stackLog - Whir.minOpenLog) F.lir (vsOsArgs σ) (vsOsRets σ)).2
      [(digestFromHalves (σ (.n v% "x@9"), σ (.n v% "x@10")), Whir.stackShape lay.stackLog F.lir lay.stackLanes)]
      w s8 roots' := by
    rw [hvals, hcl8, ← htarget]; exact hW
  have hAcc : w.Accepts fun x ↦ dot (powers (σ (.n v% "lambda")) (stackClaims lay kc1 rs.1 rs.2 ood).length)
      ((stackClaims lay kc1 rs.1 rs.2 ood).map fun c ↦ c.1 x) := by
    unfold Whir.WhirEnd.Accepts
    have e : (fun x ↦ dot (powers (σ (.n v% "lambda")) (stackClaims lay kc1 rs.1 rs.2 ood).length)
        ((stackClaims lay kc1 rs.1 rs.2 ood).map fun c ↦ c.1 x)) =
        stackWeight lay (openedClaims F.claims) point
          (ringCoefficients (chs.take ringMapWidth) (chs.drop ringMapWidth)) F.z (σ (.n v% "lambda")) := by
      funext x
      rw [openedClaims]
      simp [stackWeight, stackClaims, kc1, rs, ood, ringSwitchClaim]
    rw [e, ← e1983, ← e1984, ← e1980]
    exact hacc
  have hsq : (⟨S7, []⟩ : Fs).squeeze = (σ (.n v% "lambda"), ⟨(⟨S7, []⟩ : Fs).squeeze.2.state, []⟩) := by
    rw [hlam]; rfl
  have h8 := runsWith_stacked (m := lay.stackLog) (lir := F.lir) (by rw [hcl8]; decide) hsq hW' hAcc
  -- the runs
  obtain ⟨level, rest, hcfg⟩ := cfg_cons F.hst20 F.hst32 F.hl1 F.hl4
  have h1 := readSizes_runsTo hbl' F.hm1 F.hm30 F.hrowsL F.hh31 F.hl1 F.hl4 F.hst32
    (⟨keccakF1600 (seedInput F.iv F.pi), []⟩ : Fs)
  rw [← F.hwords] at h1
  obtain ⟨st', hacc', hst'⟩ := deferred_accepts (c := ⟨F.bus.bytecodePoint, σ (.n v% "bc_value")⟩)
    (s0 := ⟨keccakF1600 (seedInput F.iv F.pi), []⟩) ⟨rfl, rfl, rfl⟩ h1 hcfg (σ (.n v% "x@9"))
    (σ (.n v% "x@10")) F.hz331 F.hz334 F.hO F.hB F.hG F.hT h6 (hRS point slices) h8
  -- the decoded proof
  have hidx : dispatchIdx (σ (.n v% "size_sel")) = lay.stackLog - Whir.minOpenLog :=
    dispatchIdx_eq (by
      have h32 : lay.stackLog ≤ 32 := F.hst32
      have : Whir.minOpenLog = 20 := rfl
      have : Whir.ligNSizes = 13 := rfl
      omega)
      (by rw [F.h341, gen_pow_eq_ofK])
  have hrate : rateOf (σ (.n v% "rate_sel")) = F.lir := by
    rw [show σ (.n v% "rate_sel") = Whir.rateSel F.lir by rw [F.h114, Whir.rateSel, gen_pow_eq_ofK],
      rateOf_eq F.hl1 F.hl4]
  -- the stream before the opening
  have r11 : ReadsAt rd (σ (.n v% "stream")) (vsWords σ ++ [σ (.n v% "x@9"), σ (.n v% "x@10")] ++ [F.v]) := by
    intro k hk
    simp only [vsWords, List.length_append, List.length_map, List.length_range, List.length_cons,
      List.length_nil] at hk
    interval_cases k
    · exact (F.hw 0 (by decide)).1
    · exact (F.hw 1 (by decide)).1
    · exact (F.hw 2 (by decide)).1
    · exact (F.hw 3 (by decide)).1
    · exact (F.hw 4 (by decide)).1
    · exact (F.hw 5 (by decide)).1
    · exact (F.hw 6 (by decide)).1
    · exact (F.hw 7 (by decide)).1
    · exact F.h331.1
    · exact F.h334.1
    · exact F.hvL
  have hl11 : (vsWords σ ++ [σ (.n v% "x@9"), σ (.n v% "x@10")] ++ [F.v]).length = 11 := rfl
  have rG := (readsAt_append (ys := F.xsG)).2 ⟨r11, by convert F.hxsG using 2; rw [hl11, F.h523]⟩
  have rT := (readsAt_append (ys := F.xsT)).2 ⟨rG, by
    convert F.hxsT using 2
    rw [F.h525, F.h523]; simp only [List.length_append, List.length_cons, List.length_nil, vsWords_length]; ring⟩
  have rK := (readsAt_append (ys := xsK)).2 ⟨rT, by
    convert hxsK using 2
    rw [F.h566, F.h525, F.h523]
    simp only [List.length_append, List.length_cons, List.length_nil, vsWords_length]; ring⟩
  have hstream := readsAt_cursor hκ L hrd (q := σ (.n v% "cursor@3")) rK (by
    rw [e585, F.h566, F.h525, F.h523]
    simp only [List.length_append, List.length_cons, List.length_nil, vsWords_length]
    ring) (by simp)
  -- the deferred claim
  have hdep := F.hdep20
  have hrL := F.hrL
  have htake : (F.r.2.1.take 19).length = 19 := by rw [List.length_take]; omega
  have hcells : ReadsAt rd (σ (.n v% "defer_out"))
      (BytecodeClaim.toWords (⟨F.bus.bytecodePoint, σ (.n v% "bc_value")⟩ : BytecodeClaim)) := by
    show ReadsAt rd (σ (.n v% "defer_out")) (F.bus.bytecodePoint ++ [σ (.n v% "bc_value")])
    rw [F.hbp]
    refine readsAt_append.2 ⟨readsAt_append.2 ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩, fun k hk ↦ ?_⟩
    · rw [htake] at hk
      obtain ⟨w', h317, h5⟩ := hd1 k hk
      rw [List.getElem_take]
      rwa [loadHolds_unique h317 (F.hzeta k (by omega))] at h5
    · rw [htake, loadHolds_mul_gen_pow]
      have hk4 : k < 4 := by rw [F.hslL] at hk; exact hk
      obtain ⟨w', h401, h5⟩ := hd2 k hk4
      rwa [loadHolds_unique h401 (F.hsl k hk)] at h5
    · simp only [List.length_cons, List.length_nil] at hk
      obtain rfl : k = 0 := by omega
      rw [List.length_append, htake, F.hslL, loadHolds_mul_gen_pow]
      exact hd3
  -- the statement
  refine ⟨hrets, σ (.n v% "pi_0"), σ (.n v% "pi_1"), σ (.n v% "iv_0"), σ (.n v% "iv_1"), σ (.n v% "g_squares"),
      σ (.n v% "defer_out"), by rw [vs_params]; rfl,
    F.iv, F.pi, ⟨F.bus.bytecodePoint, σ (.n v% "bc_value")⟩, st', F.hiv, F.hpi, ?_, hcells, ?_, hst', ?_⟩
  · show F.bus.bytecodePoint.length = 23
    rw [F.hbp, List.length_append, htake, F.hslL]; rfl
  · have hπ : vsPiOf rd σ V = ⟨vsWords σ ++ [σ (.n v% "x@9"), σ (.n v% "x@10")] ++ [F.v] ++ F.xsG ++ F.xsT ++
        xsK ++ (vsOsW rd V (lay.stackLog - Whir.minOpenLog) F.lir (vsOsArgs σ) (vsOsRets σ)).1,
        (vsOsW rd V (lay.stackLog - Whir.minOpenLog) F.lir (vsOsArgs σ) (vsOsRets σ)).2⟩ := by
      have hs := hstream
      simp only [vsPiOf, piOfW]
      rw [show σ (.n v% "size_sel") = σ (.n v% "size_sel") from rfl,
        show σ (.n v% "rate_sel") = σ (.n v% "rate_sel") from rfl,
        show σ (.n v% "stream") = σ (.n v% "stream") from rfl,
        show σ (.n v% "cursor@3") = σ (.n v% "cursor@3") from rfl, hidx, hrate, hs]
    rw [hπ]
    simpa only [List.append_assoc, List.nil_append] using hacc'
  · show ∀ phase ∈ (vsPiOf rd σ V).openings, PhaseAgrees keccak256 phase
    simpa only [vsPiOf, piOfW, show σ (.n v% "size_sel") = σ (.n v% "size_sel") from rfl,
      show σ (.n v% "rate_sel") = σ (.n v% "rate_sel") from rfl, hidx, hrate] using hagW

/-- **`verify_sub` is sound**, given its callees' soundness and `open_stacked`'s with its witness:
its child proof is the bytes of what it read off its valuation, the memory and the frame map. -/
theorem verify_sub_sound_of (hos : Whir.open_stacked_sound_w_Spec Whir.open_stacked_osW)
    (bytecode : List K) (hbl : bytecode.length = 2 ^ bytecodeVars) {κ : ℕ} (L : MemoryImage κ)
    (hκ : κ ≤ 32) (rd : Reader) (hrd : rd = L.read) (hcs : VsCallees bytecode rd) (C : CallRel)
    (V : FrameMap) (hU : UnfoldsV rd C V) (hLe : CallRel.Le C (coreProgram.Rel rd)) (σ : Val)
    (rets : List E)
    (hb : Stmt.HoldsList C rd σ (Fn.body fn% «verify_sub») False (fun rs ↦ rs = rets))
    (hpre : VerifySubPre rd ((fn% «verify_sub»).params.map σ)) :
    rets = [] ∧ Main.VerifySubOut bytecode rd ((fn% «verify_sub»).params.map σ)
      (vsBytesOf bytecode rd σ V) :=
  let ⟨h1, h2⟩ := verify_sub_run_of hos bytecode hbl L hκ rd hrd hcs C V hU hLe σ rets hb hpre
  ⟨h1, h2.out⟩

end
end LeanVM.Guest.B1.VerifySub
