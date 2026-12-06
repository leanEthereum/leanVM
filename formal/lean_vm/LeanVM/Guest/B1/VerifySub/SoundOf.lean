/-
  LeanVM.Guest.B1.VerifySub.SoundOf

  **`verify_sub` is sound**, given `open_stacked`'s soundness with its witness: a run of its body
  gives a child proof, read off its valuation, the memory and the frame map, that the deferring
  verifier accepts. Its call of `open_stacked` first: its returns, at the witness the frame map
  gives.
-/

module

public import LeanVM.Guest.B1.VerifySub.SoundFront
public import LeanVM.Guest.B1.VerifySub.Ctab
public import LeanVM.Guest.B1.VerifySub.Lam
public import LeanVM.Guest.B1.VerifySub.Lanes
public import LeanVM.Guest.B1.VerifySub.TermGlue
public import LeanVM.Guest.B1.VerifySub.Body
public import LeanVM.Guest.B1.Terminal.Holds
public import LeanVM.Guest.B1.Ring.Target
public import LeanVM.Guest.B1.Selectors.ColumnSelector
public import LeanVM.Guest.B1.Selectors.SelectorTables
public import LeanVM.Guest.B1.KeccakGkr.VkHolds
public import LeanVM.Guest.B1.Bits.Grind
public import LeanVM.Guest.B1.Main.Interface
public import LeanVM.Guest.B1.Main.Frames
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»
public import LeanVM.Guest.B1.VerifySub.Split
public import LeanVM.Guest.B1.Whir.Run
public import LeanVM.Protocol.WithHash
public import LeanVM.Protocol.WithHashBridge
public import LeanVM.Guest.B1.VerifySub.Front
public import LeanVM.Guest.B1.VerifySub.Proof
public import LeanVM.Guest.B1.Whir.InterfaceAt

/-!
# The call of `open_stacked`

* `vs_dispatch`: given `open_stacked`'s soundness with its witness (`open_stacked_sound_w_Spec`),
  a call of the specialization of the stack log `m` and the rate `lir` on `verify_sub`'s argument
  words (`vsOsArgs`) returns `OpenOutW` at the words and openings `vsOsW` reads off the frame map,
  the stack's root committed with the lanes the `placed` words of `g_total` fill.
* `cfg_cons`: every admissible stack log and rate has a WHIR ladder of at least one level.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {σ : Val}

/-- **The call of `open_stacked`**: the stack log's arm on the rate's selector; its
returns are `OpenOutW` at the witness of the frame map `V`. -/
theorem vs_dispatch (hos : Whir.open_stacked_sound_w_Spec Whir.open_stacked_osW) {κ : ℕ}
    (hκ : κ ≤ 32) (hκw : winTabBits ≤ κ) (L : MemoryImage κ) {V : FrameMap}
    (hU : UnfoldsV L.read C V) (hC : CallRel.Le C (coreProgram.Rel L.read)) {m lir : ℕ}
    (hm20 : Whir.minOpenLog ≤ m) (hm30 : m ≤ 30) (hl1 : 1 ≤ lir) (hl4 : lir ≤ 4) {root : Digest256}
    {placed : ℕ} (hplaced : placed ≤ 2 ^ m)
    (h66 : σ (.n (val% «verify_sub» "rate_sel")) = Whir.rateSel lir)
    (hroot : (σ (.n (val% «verify_sub» "x@9")), σ (.n (val% «verify_sub» "x@10"))) = digestHalves root)
    (htotal : σ (.n (val% «verify_sub» "g_total")) = gen ^ placed)
    (hwin : WinTabs L.read (σ (.n (val% «verify_sub» "sumcheck_target~4"))))
    (hsp : SplitTabs L.read (σ (.n (val% «verify_sub» "sumcheck_target~4"))))
    (hexp : ExpTables L.read (σ (.n (val% «verify_sub» "g_squares"))))
    (hc : C (Whir.openName m) (vsOsArgs σ) (vsOsRets σ)) :
    Whir.OpenOutW L.read m lir (committedLanes placed m) root
      [σ (.n (val% «verify_sub» "nxt[8]@36")), σ (.n (val% «verify_sub» "nxt[9]@36")), σ (.n (val% «verify_sub» "nxt[10]@36")), σ (.n (val% «verify_sub» "nxt[11]@36")), σ (.n (val% «verify_sub» "nxt[12]@36"))] (σ (.n (val% «verify_sub» "target@136")))
      (σ (.n (val% «verify_sub» "sumcheck_target~2"))) (vsOsRets σ) (vsOsW L.read V (m - Whir.minOpenLog) lir (vsOsArgs σ) (vsOsRets σ)).1
      (vsOsW L.read V (m - Whir.minOpenLog) lir (vsOsArgs σ) (vsOsRets σ)).2 := by
  have hA : Whir.openArms = 11 := rfl
  have hM : Whir.minOpenLog = 20 := rfl
  have hn : Whir.openNames.getD (m - Whir.minOpenLog) 0 = Whir.openName m := by
    rw [Whir.openNames, List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; omega)]
    simp only [List.getElem_map, List.getElem_range]
    rfl
  rw [← hn] at hc
  obtain ⟨fn, hfind, hpar, hbody⟩ := hU _ _ _ hc
  refine hos hκ hκw L C V hU hC m lir placed hm20 hm30 hl1 hl4 hplaced root _ (σ (.n (val% «verify_sub» "target@136"))) (σ (.n (val% «verify_sub» "x@9")))
    (σ (.n (val% «verify_sub» "x@10"))) (σ (.n (val% «verify_sub» "sumcheck_target~2"))) (σ (.n (val% «verify_sub» "sumcheck_target~4")))
    (σ (.n (val% «verify_sub» "g_squares"))) _ fn _ rfl hroot hwin hsp hexp (hn ▸ hfind) ?_ hbody
  rw [hpar, vsOsArgs, h66, htotal]
  rfl

/-- Every admissible ladder has a level. -/
theorem ladder_cons_all : ∀ μ < 31, ∀ r < 5, 20 ≤ μ → 1 ≤ r →
    ((Whir.ladder μ r).map List.isEmpty) = some false := by
  decide +kernel

theorem cfg_cons {μ r : ℕ} (h1 : B1.Whir.minOpenLog ≤ μ) (h2 : μ ≤ 30) (h3 : 1 ≤ r) (h4 : r ≤ 4) :
    ∃ level rest, Whir.ladder μ r = some (level :: rest) := by
  have h := ladder_cons_all μ (by omega) r (by omega) h1 h3
  rcases e : Whir.ladder μ r with _ | _ | ⟨level, rest⟩
  · rw [e] at h; simp at h
  · rw [e] at h; simp at h
  · exact ⟨level, rest, rfl⟩

end
end LeanVM.Guest.B1.VerifySub

/-!
# The stream before the opening

`readsAt_cursor`: the words a run read at `p`, the cursor having moved to `p·g^n` past them, are
`wordsAt p (cursorLen p q)`: the memory bounds their count by `2^κ ≤ 2^32` (`mem_size_le`), so
`cursorLen` finds it. `readsAt_append` (KeccakGkr's) puts consecutive runs together.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **The words up to the cursor**: a run of words read at `p`, the cursor `q = p·g^n` past
them. -/
theorem readsAt_cursor {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {p q : E} {xs : List E}
    (hr : ReadsAt L.read p xs) (hq : q = p * gen ^ xs.length) (hne : xs ≠ []) :
    wordsAt L.read p (cursorLen p q) = xs := by
  have hp : p ≠ 0 := by
    obtain ⟨x, xs', rfl⟩ := List.exists_cons_of_ne_nil hne
    exact ne_zero_of_load (by omega) L (hr 0 (by simp))
  rw [cursorLen_eq hp hq (mem_size_le hκ L hr), wordsAt_eq hr]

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

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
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
    (hcfg : Whir.ladder L.stackLog lir = some (level :: rest)) (x0 x1 : E)
    {xsO : List E} {ood : StackClaim} {s2 : Fs}
    (h2 : RunsTo (readOod L.stackLog) ((s1.absorb x0 dsObserve).absorb x1 dsObserve) xsO ood s2)
    (hd : busDepth L < 64)
    {xsB : List E} {wb : List E × E} {s3 : Fs}
    (h3 : RunsTo (busChallenges (busDepth L)) s2 xsB wb s3)
    {xsG : List E} {r : E × List E × List E} {s4 : Fs}
    (h4 : RunsTo (Tables.gkrPhase (busDepth L)) s3 xsG r s4)
    {xsT : List E} {bc : BusResult × List ColumnClaim} {s5 : Fs}
    (h5 : RunsTo (Tables.tablesSeg (claimedBytecodeValue c) L pi wb.1 wb.2 r.2.1 r.2.2) s4 xsT bc s5)
    {xsK : List E} {kc : List ColumnClaim × List E × List E} {s6 : Fs}
    (h6 : RunsTo (keccakPhaseClaims L bc.2) s5 xsK kc s6)
    {xsR : List E} {rs : E × (List E → E)} {s7 : Fs}
    (h7 : RunsTo (ringSwitch kc.2.1 kc.2.2) s6 xsR rs s7)
    {xsW : List E} {os : List (List Opening)} {s8 : Fs} {roots' : List (Digest256 × ℕ × ℕ × ℕ)}
    (h8 : RunsWith (verifyStackedOpening L.stackLog lir (stackClaims L kc.1 rs.1 rs.2 ood)) s7 xsW os
      [(digestFromHalves (x0, x1), stackRow L.stackLog lir L.stackLanes)] () s8 roots') :
    ∃ st', runId (deferringVerifierProgram c bytecode pi)
      ⟨⟨keccakF1600 (seedInput iv pi), [], none⟩,
        xs0 ++ [x0, x1] ++ xsO ++ xsB ++ xsG ++ xsT ++ xsK ++ xsR ++ xsW, os, []⟩ =
        some (true, st') ∧ st'.stream = [] := by
  have hrun0 : RunsWith (deferredFlat c bytecode pi) s0
      (xs0 ++ ([x0, x1] ++ (xsO ++ ([] ++ (xsB ++ (xsG ++ (xsT ++ (xsK ++ (xsR ++
        (xsW ++ ([] ++ [])))))))))))
      ([] ++ ([] ++ ([] ++ ([] ++ ([] ++ ([] ++ ([] ++ ([] ++ ([] ++ (os ++ ([] ++ [])))))))))))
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
        [(digestFromHalves (x0, x1), stackRow L.stackLog lir L.stackLanes)] := by
      rw [commitStack_eq _ hcfg]
      exact runsWith_commitP s1 x0 x1 _ _ _ []
    refine RunsWith.bind' (RunsTo.withRoots h1 []) ?_
    refine RunsWith.bind' hc ?_
    refine RunsWith.bind' (RunsTo.withRoots h2 _) ?_
    refine RunsWith.bind' (a := ()) (s1 := s2) (xs := []) (os1 := [])
      (r1 := [(digestFromHalves (x0, x1), stackRow L.stackLog lir L.stackLanes)]) ?_ ?_
    · rw [require_true hd]
      exact RunsTo.withRoots (runsTo_ret () s2) _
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

end
end LeanVM.Guest.B1.VerifySub

/-!
# `verify_sub` is sound

`VerifySubRun`: what a call establishes of what it read (`vsPiOf`): the deferring verifier's typed
run on it accepts with no scalar left, and each phase of openings agrees (`PhaseAgrees`).
`verify_sub_run_of` proves it, and `VerifySubRun.out` gives `Main.VerifySubOut` at the bytes.

`verify_sub_sound_of`: given `open_stacked`'s soundness with its witness
(`Whir.open_stacked_sound_w_Spec Whir.open_stacked_osW`, S1a's), for a bytecode of `2^23` words,
on a memory image of at most `2^32` words, under any call relation below `coreProgram.Rel` that
unfolds at the frame map `V`, a run of `verify_sub`'s body under `VerifySubPre` returns nothing,
and the deferring verifier accepts the child proof `vsBytesOf bytecode L.read σ V` for the statement
at its arguments (`Main.SubSoundW`, unfolded).

The front (`vs_front`) gives the phases up to `tablesSeg`; here `verify_keccak`'s meaning and the
output lanes give `keccakPhaseClaims`' run, the ring map's grind and challenges `ringSwitch`'s,
`λ` and the target, the dispatch `open_stacked`'s, and the terminal its check, which together are
`verifyStackedOpening`'s run (`deferred_accepts`). The decoded scalars are the stream's up to
the cursor handed to `open_stacked`, then `open_stacked`'s, whose openings agree, and
`DecodeR.verifyDeferred_decoderBytes` gives their bytes' acceptance.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

theorem runsTo_require_true {c : Prop} [Decidable c] (h : c) (s : Fs) :
    RunsTo (VerifierProgram.require c) s [] () s := by
  rw [require_true h]; exact runsTo_ret () s

/-- **The stacked opening runs**, given its batching challenge's squeeze, `open_stacked`'s run of
`whirOpen` on the batched target and the terminal's check. -/
theorem runsWith_stacked {m lir : ℕ} {claims : List StackClaim} (hlen : claims.length ≤ 512)
    {s s1 s2 : Fs} {lam : E} (hs : s.squeeze = (lam, s1)) {xs : List E}
    {os : List (List Opening)} {roots roots' : List (Digest256 × ℕ × ℕ × ℕ)} {w : Whir.WhirEnd}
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

/-- **`keccakPhaseClaims` runs**: the output lanes' check, then the Keccak reduction's run. -/
theorem keccakPhase_runs {layout : Layout} {claims : List ColumnClaim} {τ : ℕ} {pt : List E}
    (hτL : layout.tableLogHeights.getD opKeccak 0 = τ)
    (hcol : (claims.filter fun c ↦ c.column ∈ keccakOutputColumns).map (·.column) =
      keccakOutputColumns)
    (hpt : ∀ c ∈ claims.filter (fun c ↦ c.column ∈ keccakOutputColumns), c.point = pt)
    (hhead : ((claims.filter fun c ↦ c.column ∈ keccakOutputColumns).headD default).point = pt)
    {s s' : Fs} {xs : List E} {outs : List ColumnClaim} {point slices : List E}
    (h : RunsTo (verifyKeccak τ pt
      ((claims.filter fun c ↦ c.column ∈ keccakOutputColumns).map (·.value))) s xs
      (outs, point, slices) s') :
    RunsTo (keccakPhaseClaims layout claims) s xs
      (claims.filter (fun c ↦ c.column ∉ keccakOutputColumns) ++ outs, point, slices) s' := by
  unfold keccakPhaseClaims
  refine sz_runsTo_require_bind ⟨hcol, fun c hc ↦ (hpt c hc).trans hhead.symm⟩ ?_
  dsimp only
  rw [hτL, hhead]
  have hb := RunsTo.bind (f := fun x ↦ (pure (claims.filter (fun c ↦ c.column ∉
    keccakOutputColumns) ++ x.1, x.2.1, x.2.2) : VerifierProgram _)) h (runsTo_ret _ _)
  rw [List.append_nil] at hb
  exact hb

/-- The pooled claims the opening batches: all but the `25` output lanes'. -/
theorem filter_lanes_length {claims : List ColumnClaim}
    (hcol : claims.map (·.column) = Tables.claimColumns) :
    (claims.filter fun c ↦ c.column ∉ keccakOutputColumns).length = 134 := by
  have h : (claims.filter fun c ↦ c.column ∉ keccakOutputColumns).length =
      (Tables.claimColumns.filter fun x ↦ x ∉ keccakOutputColumns).length := by
    rw [← hcol, List.filter_map, List.length_map]
    rfl
  rw [h]
  decide +kernel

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

/-- **`verify_sub`'s run accepts what it read**, given `open_stacked`'s soundness with its
witness. -/
theorem verify_sub_run_of (hos : Whir.open_stacked_sound_w_Spec Whir.open_stacked_osW)
    (bytecode : List K) (hbl : bytecode.length = 2 ^ bytecodeVars) {κ : ℕ} (L : MemoryImage κ)
    (hκ : κ ≤ 32) (C : CallRel) (V : FrameMap) (hU : UnfoldsV L.read C V)
    (hLe : CallRel.Le C (coreProgram.Rel L.read)) (σ : Val) (rets : List E)
    (hb : Stmt.HoldsList C L.read σ (Fn.body fn% «verify_sub») False (fun rs ↦ rs = rets))
    (hpre : VerifySubPre L.read ((fn% «verify_sub»).params.map σ)) :
    rets = [] ∧ VerifySubRun bytecode L.read ((fn% «verify_sub»).params.map σ)
      (vsPiOf L.read σ V) := by
  obtain ⟨hexp, hwin, hsplit⟩ : ExpTables L.read (σ (.n (val% «verify_sub» "g_squares"))) ∧
      ExpWinTab L.read (σ (.n (val% «verify_sub» "g_squares"))) ∧
      ExpSplitTab L.read (σ (.n (val% «verify_sub» "g_squares"))) := by
    simpa [VerifySubPre, vs_params] using hpre
  have hκw := winTab_kappa hκ L hwin
  have hbl' : bytecode.length = 2 ^ 23 := hbl
  rw [show Fn.body fn% «verify_sub» = vsT from vs_body] at hb
  obtain ⟨⟨F⟩, hb⟩ := vs_front hκ L hLe hbl' hexp hwin hb
  simp only [vsBackT, holdsList_append] at hb
  have hHL := tableHeights_length F.rowsN F.hrowsL
  -- the tables' context
  have hctx := F.hctx
  obtain ⟨chis, hbpR, hgmu, hchi, -, -, -, hcol, hpts⟩ := hctx
  have hpts' : ∀ j (p : List E), (F.claims.map (·.point))[j]? = some p →
      (j < Tables.nPooled → p.length = Tables.claimLowDim F.logMem (Tables.tableHeightsOf F.rowsN) j) ∧
      (Tables.nBusClaims ≤ j → j < Tables.nPooled → p = chis.take p.length) :=
    fun j p hp ↦ ⟨(hpts j p hp).1, (hpts j p hp).2.2.1⟩
  obtain ⟨hlcol, hlpt, hhead, hl25, hlR⟩ := lanes_facts F.hcl hcol hpts' F.hcew
  -- `((Tables.tableHeightsOf F.rowsN).getD 5 0) ≤ |chis|`, from the first output lane's claim
  have hτc : ((Tables.tableHeightsOf F.rowsN).getD 5 0) ≤ chis.length := by
    have h105 : 105 < (F.claims.map (·.point)).length := by simp [F.hcl]
    obtain ⟨hl, -, ht, -⟩ := hpts 105 _ (List.getElem?_eq_getElem h105)
    have hsrc : Tables.claimKappaSrc.getD 105 0 = 7 := by decide +kernel
    have hcd : Tables.claimLowDim (Tables.layoutOf bytecode F.logMem F.rowsN).logMemory
        (Tables.layoutOf bytecode F.logMem F.rowsN).tableLogHeights 105 = ((Tables.tableHeightsOf F.rowsN).getD 5 0) := by
      rw [layoutOf_heights]
      unfold Tables.claimLowDim
      rw [hsrc]
      simp [Tables.claimKappaAdj]
    have e1 := hl (by decide)
    have e2 := congrArg List.length (ht (by decide) (by decide))
    rw [hcd] at e1
    rw [List.length_take] at e2
    omega
  -- `verify_keccak`
  have hK := verify_keccak_holds hκ hκw L _ _ (hLe _ _ _ F.hkc)
  have hτ9 := tau_ge F.hrowsL
  have hτ28 : (Tables.tableHeightsOf F.rowsN).getD 5 0 ≤ 28 := by
    have := tau_le_of_kappasBelow (tableHeights_length _ F.hrowsL) F.hKB
    omega
  obtain ⟨xsK, op, point, slices, word, s', hxsK, hrunK, hpend, hzv, hpt, hslR, hopL, hptL, hslL,
      hretK⟩ :=
    hK (by rw [F.h589]; exact winTabs_of hwin) ((Tables.tableHeightsOf F.rowsN).getD 5 0) chis _ hτ9 (by omega) F.h583 hτc hchi hl25
      (by rw [F.h587]; exact hlR)
  obtain ⟨hcapK, hK2⟩ := List.append_inj' (show [σ (.n (val% «verify_sub» "fs0@5")), σ (.n (val% «verify_sub» "fs1@5")), σ (.n (val% «verify_sub» "fs2@5")), σ (.n (val% «verify_sub» "fs3@5")),
    σ (.n (val% «verify_sub» "fs4@5"))] ++ [σ (.n (val% «verify_sub» "cursor@4")), σ (.n (val% «verify_sub» "keccak_word"))] = _ from hretK) rfl
  simp only [List.cons.injEq, and_true] at hK2
  obtain ⟨e595, e596⟩ := hK2
  -- `keccakPhaseClaims`
  have h6 : RunsTo (keccakPhaseClaims (Tables.layoutOf bytecode F.logMem F.rowsN) F.claims)
      ⟨[σ (.n (val% «verify_sub» "fs0@4")), σ (.n (val% «verify_sub» "fs1@4")), σ (.n (val% «verify_sub» "fs2@4")), σ (.n (val% «verify_sub» "fs3@4")), σ (.n (val% «verify_sub» "fs4@4"))], []⟩ xsK
      (F.claims.filter (fun c ↦ c.column ∉ keccakOutputColumns) ++ [⟨qkeccak, op, word⟩],
        point, slices) s' := by
    have hτL : (Tables.layoutOf bytecode F.logMem F.rowsN).tableLogHeights.getD opKeccak 0 = ((Tables.tableHeightsOf F.rowsN).getD 5 0) := by
      rw [layoutOf_heights]; rfl
    exact keccakPhase_runs hτL hlcol hlpt hhead hrunK
  -- the ring map
  obtain ⟨chs, hchL, hchV, h847, h602, hRS, hb⟩ :=
    vsMapsT_holds hκ hκw L hwin F.h8 F.h9 F.h10 F.h11 (s := s') (by rw [hpend]; rfl) hcapK hb
  obtain ⟨hct, hrst, hb⟩ := vsCtabT_holds hchL hchV hb
  obtain ⟨sl', ch', hsl'L, hch'L, hsl'R, hch'R, hrt⟩ := ring_switch_target_holds L.read _ _ (hLe _ _ _ hrst)
  have esl : sl' = slices := readsAt_ext (by rw [hsl'L, hslL]; rfl) hsl'R hslR
  have ech : ch' = chs := readsAt_ext (by rw [hch'L, hchL]; rfl) hch'R h847
  rw [esl, ech] at hrt
  simp only [List.cons.injEq, and_true] at hrt
  have hcoL : (ringCoefficients (chs.take ringMapWidth) (chs.drop ringMapWidth)).length = kBits := by
    rw [ringCoefficients_eq (by simp [hchL, ringMapWidth])]
    simp [List.length_flatMap, hchL, ringMapWidth, kBits]
  -- the batching
  obtain ⟨hlam, htarget, hb⟩ := vsLamT_holds F.h8 F.h9 F.h10 F.h11 F.hcl hcol F.hpool F.hcew F.hpiv F.hv hb
  -- the tail
  obtain ⟨hrets, h1928, h1930, hopen, hterm, hd1, hd2, hd3⟩ :=
    vsTailT_holds F.hst20 F.hst30 F.h278 hb
  -- the opening
  have hroot : (σ (.n (val% «verify_sub» "x@9")), σ (.n (val% «verify_sub» "x@10"))) = digestHalves (digestFromHalves (σ (.n (val% «verify_sub» "x@9")), σ (.n (val% «verify_sub» "x@10")))) :=
    (digestScalars_digestOfScalars _).symm
  have hplaced : Tables.stackTotal (columnKappas F.logMem 19 (Tables.tableHeightsOf F.rowsN)) ≤
      2 ^ (Tables.layoutOf bytecode F.logMem F.rowsN).stackLog := by
    rw [stackLog_eq hbl']
    exact le_pow_of_log2Ceil (le_max_right _ _)
  obtain ⟨w, s'', roots', hxsW, hW, hwL, hagW, pt, pt1, hretW, hptR, hpt1R⟩ :=
    vs_dispatch hos hκ hκw L hU hLe F.hst20 F.hst30 F.hl1 F.hl4 hplaced
      (by rw [F.h66, Whir.rateSel, gen_pow_eq_ofK]) hroot F.htot
      (by rw [h1930]; exact winTabs_of hwin)
      (by rw [h1930]; exact splitTabs_of_expSplitTab hsplit) hexp hopen
  rw [← stackLanes_eq hbl'] at hW
  simp only [vsOsRets, List.cons.injEq, and_true] at hretW
  obtain ⟨e1931, e1932, e1933, e1934, e1935⟩ := hretW
  -- the terminal
  obtain ⟨-, hTacc⟩ := check_opening_terminal_holds Tables.column_selector_holds
    Tables.selector_tables_holds hκ L _ _ (hLe _ _ _ hterm)
  have hbusL : F.bus.point.length = busDepth (Tables.layoutOf bytecode F.logMem F.rowsN) := by
    have := hgmu.symm.trans F.h253
    exact gen_pow_inj (by have := mem_size_le hκ L hbpR; omega) (by have := F.hdep34; omega) this
  have hacc := hTacc (Tables.layoutOf bytecode F.logMem F.rowsN) F.bus F.claims ⟨qkeccak, op, word⟩ (σ (.n (val% «verify_sub» "nxt[0]@36"))) point
    (ringCoefficients (chs.take ringMapWidth) (chs.drop ringMapWidth)) F.z w.point (by
      refine ⟨termCtx_of_tctx F.hctx, F.hP, F.hKB, layoutOf_placements hbl' _ _,
        layoutOf_stackLog hbl' _ _, F.hst30, F.hm1,
        by have := F.hm30; have e : (Tables.layoutOf bytecode F.logMem F.rowsN).logMemory = F.logMem := rfl
           omega,
        by rw [hbusL]; have := F.hdep34; omega, hHL, fun x hx ↦ by have := F.hh31 x hx; omega, F.h72, F.h583, F.hkb, gTabs_of_exp hexp, rfl,
        rfl, hopL, hzv, hptL, hpt, hcoL, hct, hwL, ?_, ?_, F.hzL, F.hz,
        F.h276⟩
      · rw [e1932, padPoint, hwL]; exact hptR
      · rw [e1933, padPoint, hwL, List.map_append, List.map_replicate, add_zero]; exact hpt1R)
  simp only [List.getD_cons_succ, List.getD_cons_zero] at hacc
  -- the stacked opening's claims
  set kc1 := F.claims.filter (fun c ↦ c.column ∉ keccakOutputColumns) ++ [⟨qkeccak, op, word⟩]
    with hkc1
  set rs : E × (List E → E) := (ringTarget slices (chs.take ringMapWidth) (chs.drop ringMapWidth),
    fun r ↦ ringWeight point r (ringCoefficients (chs.take ringMapWidth) (chs.drop ringMapWidth)))
    with hrs
  set ood : StackClaim := (fun x ↦ eqEval F.z x, F.v) with hood
  have hcl8 : (stackClaims (Tables.layoutOf bytecode F.logMem F.rowsN) kc1 rs.1 rs.2 ood).length = 137 := by
    have := filter_lanes_length hcol
    simp only [decide_not] at this
    rw [hkc1]
    simp [stackClaims, this]
  have hW' : Whir.RunsWith (Whir.whirOpen (Tables.layoutOf bytecode F.logMem F.rowsN).stackLog F.lir (dot (powers (σ (.n (val% «verify_sub» "nxt[0]@36")))
      (stackClaims (Tables.layoutOf bytecode F.logMem F.rowsN) kc1 rs.1 rs.2 ood).length) ((stackClaims (Tables.layoutOf bytecode F.logMem F.rowsN) kc1 rs.1 rs.2 ood).map (·.2))))
      ⟨[σ (.n (val% «verify_sub» "nxt[8]@36")), σ (.n (val% «verify_sub» "nxt[9]@36")), σ (.n (val% «verify_sub» "nxt[10]@36")), σ (.n (val% «verify_sub» "nxt[11]@36")), σ (.n (val% «verify_sub» "nxt[12]@36"))], []⟩
      (vsOsW L.read V ((Tables.layoutOf bytecode F.logMem F.rowsN).stackLog - Whir.minOpenLog) F.lir (vsOsArgs σ) (vsOsRets σ)).1
      (vsOsW L.read V ((Tables.layoutOf bytecode F.logMem F.rowsN).stackLog - Whir.minOpenLog) F.lir (vsOsArgs σ) (vsOsRets σ)).2
      [(digestFromHalves (σ (.n (val% «verify_sub» "x@9")), σ (.n (val% «verify_sub» "x@10"))), Whir.stackRow (Tables.layoutOf bytecode F.logMem F.rowsN).stackLog F.lir
        (Tables.layoutOf bytecode F.logMem F.rowsN).stackLanes)] w s''
      roots' := by
    have hvals : (stackClaims (Tables.layoutOf bytecode F.logMem F.rowsN) kc1 rs.1 rs.2 ood).map
        (·.2) = σ (.n (val% «verify_sub» "target_in")) :: ((F.claims.filter (fun c ↦ c.column ∉ keccakOutputColumns)).map
          (·.value) ++ [σ (.n (val% «verify_sub» "keccak_word")), F.v]) := by
      rw [hkc1, hrs, hood, hrt, e596]
      simp only [stackClaims, ringSwitchClaim, ColumnClaim.stackClaim, List.map_cons,
        List.map_append, List.map_map, Function.comp_def, List.map_nil, List.cons_append,
        List.append_assoc, List.nil_append]
    have ht : dot (powers (σ (.n (val% «verify_sub» "nxt[0]@36"))) (stackClaims (Tables.layoutOf bytecode F.logMem F.rowsN)
        kc1 rs.1 rs.2 ood).length) ((stackClaims (Tables.layoutOf bytecode F.logMem F.rowsN) kc1
        rs.1 rs.2 ood).map (·.2)) = σ (.n (val% «verify_sub» "target@136")) := by
      rw [hvals, hcl8, htarget]
    rw [ht]; exact hW
  have hAcc : w.Accepts fun x ↦ dot (powers (σ (.n (val% «verify_sub» "nxt[0]@36"))) (stackClaims (Tables.layoutOf bytecode F.logMem F.rowsN) kc1 rs.1 rs.2 ood).length)
      ((stackClaims (Tables.layoutOf bytecode F.logMem F.rowsN) kc1 rs.1 rs.2 ood).map fun c ↦ c.1 x) := by
    unfold Whir.WhirEnd.Accepts
    have e : (fun x ↦ dot (powers (σ (.n (val% «verify_sub» "nxt[0]@36"))) (stackClaims (Tables.layoutOf bytecode F.logMem F.rowsN) kc1 rs.1 rs.2 ood).length)
        ((stackClaims (Tables.layoutOf bytecode F.logMem F.rowsN) kc1 rs.1 rs.2 ood).map fun c ↦ c.1 x)) =
        stackWeight (Tables.layoutOf bytecode F.logMem F.rowsN) (openedClaims F.claims [⟨qkeccak, op, word⟩]) point
          (ringCoefficients (chs.take ringMapWidth) (chs.drop ringMapWidth)) F.z (σ (.n (val% «verify_sub» "nxt[0]@36"))) := by
      funext x
      simp [stackWeight, stackClaims, openedClaims, kc1, rs, ood, ringSwitchClaim]
    rw [e, ← e1934, ← e1935, ← e1931]
    exact hacc
  have h8 := runsWith_stacked (m := (Tables.layoutOf bytecode F.logMem F.rowsN).stackLog) (lir := F.lir) (by omega) hlam hW' hAcc
  -- the runs
  obtain ⟨level, rest, hcfg⟩ := cfg_cons F.hst20 F.hst30 F.hl1 F.hl4
  have h1 := readSizes_runsTo hbl' F.hm1 F.hm30 F.hrowsL F.hh31 F.hl1 F.hl4 F.hst30
    (⟨[σ (.n (val% «verify_sub» "sp[8]")), σ (.n (val% «verify_sub» "sp[9]")), σ (.n (val% «verify_sub» "sp[10]")), σ (.n (val% «verify_sub» "sp[11]")), σ (.n (val% «verify_sub» "sp[12]"))], []⟩ : Fs)
  rw [← F.hwords, F.habs1] at h1
  have hacc' := deferred_accepts (c := ⟨F.bus.bytecodePoint, σ (.n (val% «verify_sub» "bc_value"))⟩)
    (s0 := ⟨[σ (.n (val% «verify_sub» "sp[8]")), σ (.n (val% «verify_sub» "sp[9]")), σ (.n (val% «verify_sub» "sp[10]")), σ (.n (val% «verify_sub» "sp[11]")), σ (.n (val% «verify_sub» "sp[12]"))], []⟩) ⟨F.hcap0.symm, rfl, rfl⟩
    h1 hcfg (σ (.n (val% «verify_sub» "x@9"))) (σ (.n (val% «verify_sub» "x@10"))) (by rw [F.habs2]; exact F.hO) (by have := F.hdep34; omega)
    F.hB F.hG F.hT h6 (hRS point slices) h8
  -- the decoded proof
  have hcand : (Tables.layoutOf bytecode F.logMem F.rowsN).stackLog - Whir.minOpenLog < 11 := by
    have := F.hst30; have : Whir.minOpenLog = 20 := rfl; omega
  have hidx : dispatchIdx (σ (.n (val% «verify_sub» "size_sel"))) = (Tables.layoutOf bytecode F.logMem F.rowsN).stackLog - Whir.minOpenLog :=
    dispatchIdx_eq hcand (by rw [F.h278, gen_pow_eq_ofK])
  -- the stream before the opening
  have e320 : σ (.n (val% «verify_sub» "cursor@1")) = σ (.n (val% «verify_sub» "stream")) * gen ^ 13 := by rw [F.h320, F.h312]; ring
  have e567 : σ (.n (val% «verify_sub» "cursor@2")) = σ (.n (val% «verify_sub» "stream")) * gen ^ (13 + F.xsG.length) := by rw [F.h567, e320]; ring
  have e578 : σ (.n (val% «verify_sub» "cursor@3")) = σ (.n (val% «verify_sub» "stream")) * gen ^ (13 + F.xsG.length + F.xsT.length) := by
    rw [F.h578, e567]; ring
  have e595' : σ (.n (val% «verify_sub» "cursor@4")) = σ (.n (val% «verify_sub» "stream")) * gen ^ (13 + F.xsG.length + F.xsT.length + xsK.length) := by
    rw [e595, e578]; ring
  have r11 : ReadsAt L.read (σ (.n (val% «verify_sub» "stream"))) (vsWords σ ++ [σ (.n (val% «verify_sub» "x@9")), σ (.n (val% «verify_sub» "x@10"))] ++ [σ (.n (val% «verify_sub» "s38.i0:fs_grind_squeeze.s0.e.s0.e.s0#0"))]) := by
    intro k hk
    simp only [vsWords, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hk
    interval_cases k
    · exact (F.hw 0 (by decide)).1
    · exact (F.hw 1 (by decide)).1
    · exact (F.hw 2 (by decide)).1
    · exact (F.hw 3 (by decide)).1
    · exact (F.hw 4 (by decide)).1
    · exact (F.hw 5 (by decide)).1
    · exact (F.hw 6 (by decide)).1
    · exact (F.hw 7 (by decide)).1
    · exact F.w268.1
    · exact F.w271.1
    · exact F.hn283
  have r13 : ReadsAt L.read (σ (.n (val% «verify_sub» "stream")))
      (vsWords σ ++ [σ (.n (val% «verify_sub» "x@9")), σ (.n (val% «verify_sub» "x@10"))] ++ [σ (.n (val% «verify_sub» "s38.i0:fs_grind_squeeze.s0.e.s0.e.s0#0"))] ++ [F.v, F.nn]) := by
    refine readsAt_append.2 ⟨r11, fun k hk ↦ ?_⟩
    rw [show (vsWords σ ++ [σ (.n (val% «verify_sub» "x@9")), σ (.n (val% «verify_sub» "x@10"))] ++ [σ (.n (val% «verify_sub» "s38.i0:fs_grind_squeeze.s0.e.s0.e.s0#0"))]).length = 11 from rfl,
      ← F.h312]
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k
    · exact F.hv312
    · exact F.hnn
  have rG := readsAt_append.2 ⟨r13, by
    rw [show (vsWords σ ++ [σ (.n (val% «verify_sub» "x@9")), σ (.n (val% «verify_sub» "x@10"))] ++ [σ (.n (val% «verify_sub» "s38.i0:fs_grind_squeeze.s0.e.s0.e.s0#0"))] ++ [F.v, F.nn]).length = 13
      from rfl, ← e320]; exact F.hxsG⟩
  have rT := readsAt_append.2 ⟨rG, by
    rw [List.length_append, show (vsWords σ ++ [σ (.n (val% «verify_sub» "x@9")), σ (.n (val% «verify_sub» "x@10"))] ++ [σ (.n (val% «verify_sub» "s38.i0:fs_grind_squeeze.s0.e.s0.e.s0#0"))] ++
      [F.v, F.nn]).length = 13 from rfl, ← e567]; exact F.hxsT⟩
  have rK := readsAt_append.2 ⟨rT, by
    rw [List.length_append, List.length_append, show (vsWords σ ++ [σ (.n (val% «verify_sub» "x@9")), σ (.n (val% «verify_sub» "x@10"))] ++
      [σ (.n (val% «verify_sub» "s38.i0:fs_grind_squeeze.s0.e.s0.e.s0#0"))] ++ [F.v, F.nn]).length = 13 from rfl, ← e578]; exact hxsK⟩
  have rR := (readsAt_append (ys := [σ (.n (val% «verify_sub» "s63.i0:fs_grind_squeeze.s0.e.s0.e.s0#0"))])).2 ⟨rK, by
    rw [List.length_append, List.length_append, List.length_append, show (vsWords σ ++
      [σ (.n (val% «verify_sub» "x@9")), σ (.n (val% «verify_sub» "x@10"))] ++ [σ (.n (val% «verify_sub» "s38.i0:fs_grind_squeeze.s0.e.s0.e.s0#0"))] ++ [F.v, F.nn]).length = 13 from rfl, ← e595']
    intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k
    exact h602⟩
  have hstream := readsAt_cursor (q := σ (.n (val% «verify_sub» "sumcheck_target~2"))) hκ L rR (by
    rw [h1928, e595']
    simp only [List.length_append, List.length_cons, List.length_nil,
      show (vsWords σ).length = 8 from rfl]
    ring_nf) (by simp)
  -- the deferred claim
  have hdep := F.hdep19
  have hrL := F.hrL
  have htake : (F.r.2.1.take 19).length = 19 := by rw [List.length_take]; omega
  have hcells : ReadsAt L.read (σ (.n (val% «verify_sub» "defer_out")))
      (Protocol.Verifier.BytecodeClaim.toWords (⟨F.bus.bytecodePoint, σ (.n (val% «verify_sub» "bc_value"))⟩ : BytecodeClaim)) := by
    show ReadsAt L.read (σ (.n (val% «verify_sub» "defer_out"))) (F.bus.bytecodePoint ++ [σ (.n (val% «verify_sub» "bc_value"))])
    rw [F.hbp]
    refine readsAt_append.2 ⟨readsAt_append.2 ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩, fun k hk ↦ ?_⟩
    · rw [htake] at hk
      obtain ⟨w', h254, h5⟩ := hd1 k hk
      rw [List.getElem_take]
      rwa [loadHolds_unique h254 (F.hzeta k (by omega))] at h5
    · rw [htake, loadHolds_mul_gen_pow]
      have hk4 : k < 4 := by rw [F.hslL] at hk; exact hk
      obtain ⟨w', h570, h5⟩ := hd2 k hk4
      rwa [loadHolds_unique h570 (F.hsl k hk)] at h5
    · simp only [List.length_cons, List.length_nil] at hk
      obtain rfl : k = 0 := by omega
      rw [List.length_append, htake, F.hslL, loadHolds_mul_gen_pow]
      exact hd3
  -- the statement
  obtain ⟨st', hacc', hst'⟩ := hacc'
  refine ⟨hrets, σ (.n (val% «verify_sub» "pi_0")), σ (.n (val% «verify_sub» "pi_1")), σ (.n (val% «verify_sub» "iv_0")), σ (.n (val% «verify_sub» "iv_1")), σ (.n (val% «verify_sub» "g_squares")), σ (.n (val% «verify_sub» "defer_out")), rfl, F.iv, F.pi,
    ⟨F.bus.bytecodePoint, σ (.n (val% «verify_sub» "bc_value"))⟩, st', F.hiv, F.hpi, ?_, hcells, ?_,
    hst', ?_⟩
  · show (F.bus.bytecodePoint).length = 23
    rw [F.hbp, List.length_append, htake, F.hslL]; rfl
  · have hπ : vsPiOf L.read σ V = ⟨vsWords σ ++ [σ (.n (val% «verify_sub» "x@9")), σ (.n (val% «verify_sub» "x@10"))] ++ [σ (.n (val% «verify_sub» "s38.i0:fs_grind_squeeze.s0.e.s0.e.s0#0")), F.v] ++
        [F.nn] ++ F.xsG ++ F.xsT ++ xsK ++ [σ (.n (val% «verify_sub» "s63.i0:fs_grind_squeeze.s0.e.s0.e.s0#0"))] ++
        (vsOsW L.read V ((Tables.layoutOf bytecode F.logMem F.rowsN).stackLog - Whir.minOpenLog) F.lir (vsOsArgs σ) (vsOsRets σ)).1,
        (vsOsW L.read V ((Tables.layoutOf bytecode F.logMem F.rowsN).stackLog - Whir.minOpenLog) F.lir (vsOsArgs σ) (vsOsRets σ)).2⟩ := by
      have hrate : rateOf (σ (.n (val% «verify_sub» "rate_sel"))) = F.lir := by
        rw [show σ (.n (val% «verify_sub» "rate_sel")) = Whir.rateSel F.lir by rw [F.h66, Whir.rateSel, gen_pow_eq_ofK],
          rateOf_eq F.hl1 F.hl4]
      simp only [vsPiOf, piOfW, hidx, hrate, hstream, List.append_assoc, List.cons_append,
        List.nil_append]
    rw [hπ]
    exact hacc'
  · have hrate : rateOf (σ (.n (val% «verify_sub» "rate_sel"))) = F.lir := by
      rw [show σ (.n (val% «verify_sub» "rate_sel")) = Whir.rateSel F.lir by rw [F.h66, Whir.rateSel, gen_pow_eq_ofK],
        rateOf_eq F.hl1 F.hl4]
    simpa only [vsPiOf, piOfW, hidx, hrate] using hagW

/-- **`verify_sub` is sound**, given `open_stacked`'s soundness with its witness, its child proof
the bytes of what it read off its valuation, the memory and the frame map. -/
theorem verify_sub_sound_of (hos : Whir.open_stacked_sound_w_Spec Whir.open_stacked_osW)
    (bytecode : List K) (hbl : bytecode.length = 2 ^ bytecodeVars) {κ : ℕ} (L : MemoryImage κ)
    (hκ : κ ≤ 32) (C : CallRel) (V : FrameMap) (hU : UnfoldsV L.read C V)
    (hLe : CallRel.Le C (coreProgram.Rel L.read)) (σ : Val) (rets : List E)
    (hb : Stmt.HoldsList C L.read σ (Fn.body fn% «verify_sub») False (fun rs ↦ rs = rets))
    (hpre : VerifySubPre L.read ((fn% «verify_sub»).params.map σ)) :
    rets = [] ∧ Main.VerifySubOut bytecode L.read ((fn% «verify_sub»).params.map σ)
      (vsBytesOf bytecode L.read σ V) :=
  let ⟨h1, h2⟩ := verify_sub_run_of hos bytecode hbl L hκ C V hU hLe σ rets hb hpre
  ⟨h1, h2.out⟩

end
end LeanVM.Guest.B1.VerifySub
