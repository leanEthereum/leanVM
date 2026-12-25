/-
  LeanVM.Guest.B1.Digest.MonoLoopPlaced

  `child_claim_list_mono`'s frame loops complete, placed, within their frames, on a child's claim list held by the
  caller's memory and the records of its chain, by trees popping their claims' gaps.
-/

module

public import LeanVM.Guest.B1.Digest.MonoLoop
public import LeanVM.Guest.B1.Digest.MonoLastPlaced
public import LeanVM.Guest.B1.Digest.LoopAtP
public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.Data
import LeanVM.Guest.B1.Digest.Chain
import LeanVM.Guest.B1.Digest.Loops
import LeanVM.Guest.B1.Digest.ChainKids
import LeanVM.Core.Value.FieldBits
import LeanVM.Guest.B1.Common.Find
import LeanVM.Core.Value.Bits
import LeanVM.Core.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A gap walk's frame loops, placed

* `MonoRecs nc rd c rg eP o cells S B R`: record `q ≤ R` of the chain at `g^c` holds the slot and entry after the
  claims before frame `q` (`S q` of them) and the state after them (`B q` blocks);
* `monoFrameAt_honest`: on the honest memory frame `j` (`G` claims from `S j`, `S (j + 1) = S j + G`) is the walk's,
  at the gaps `gapsW o (S j) G`;
* `mlpOk nc`: the checks of a frame loop's core function against its map (shape, loads `mlpLoads nc G`, gap hints at
  `mlpGapPos G`); `monoLoop_completeAtBP`: the loop from the counter `g^k` to `g^M` is complete, placed, within
  `M` frames and the tail, by a tree popping the gaps of claims `S 0 ..< S M`; `mlp_oks` for the two loops.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Ref
open LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (LowDef CompleteAtDTBR Returns)
open LeanVM.Guest.B1.Main (Layout MemL RegionL spliceS)
open LeanVM.Guest.CoreMode.Own.child_claim_list_mono (cmGap cmStride)

@[expose] public section

variable {nc : ℕ} {W : ListFns}

variable {rd : Reader}

/-! ## The honest memory -/

/-- **The records of a gap walk's chain at `g^c`**: record `q ≤ R` holds the slot and entry after the claims before
frame `q` (`S q`), and the state after them (`B q` blocks). -/
def MonoRecs (nc : ℕ) (rd : Reader) (c rg eP : ℕ) (o : ℕ → ℕ) (cells : List E) (S B : ℕ → ℕ) (R : ℕ) : Prop :=
  ∀ q ≤ R, LoadHolds rd (gen ^ (c + monoRec * q)) keccakState (gen ^ (rg + mStart o (S q))) ∧
    LoadHolds rd (gen ^ (c + monoRec * q)) (keccakState + 1) (gen ^ (eP + nc * mStart o (S q))) ∧
    RecState rd (gen ^ (c + monoRec * q)) (absorbChunks (B q) zeroState (cellsBytes (cells.take (nc * S q))))

theorem rec_pow (c j : ℕ) : gen ^ c * (gen ^ j) ^ monoRec = gen ^ (c + monoRec * j) := by
  rw [← pow_mul, ← pow_add, Nat.mul_comm j]

/-- **Frame `j` of a gap walk on the honest memory**: `G` claims from the slot and entry after claim `S j - 1`, at
the gaps `gapsW o (S j) G`, from the state after the first `S j` claims. -/
theorem monoFrameAt_honest {κ G nb c rg eP L n R j : ℕ} {cG cE base : E} {o S B : ℕ → ℕ} {cells : List E}
    (hB : 16 * (nc * G) = rate * nb) (hnb : 0 < nb)
    (hcG : cG = gen ^ G) (hcE : cE = gen ^ (nc * G)) (hlow : LowDef κ rd) (hκ : 23 ≤ κ) (hL : L < 2 ^ 23)
    (hm : ChildMem nc rd rg eP L n o cells (fun _ => base)) (hrec : MonoRecs nc rd c rg eP o cells S B R) (hj : j < R)
    (hS : S (j + 1) = S j + G) (hBs : B (j + 1) = B j + nb) (hSB : 16 * (nc * S j) = rate * B j)
    (hinc : ∀ i < n, mStart o i ≤ o i) (hsk : S j + G ≤ n) (hx : nc * (S j + G) ≤ cells.length) (hcs : ∀ x ∈ cells, x.limb 2 = 0) :
    MonoFrameAt nc G nb cG cE rd (gen ^ c) base (gen ^ j) (gen ^ (rg + mStart o (S j)))
      (gen ^ (eP + nc * mStart o (S j)))
      (stateCells (absorbChunks (B j) zeroState (cellsBytes (cells.take (nc * S j))))) (gapsW o (S j) G) := by
  have hinc' : ∀ i < G, mStart o (S j + i) ≤ o (S j + i) := fun i hi => hinc _ (by omega)
  obtain ⟨h1, h2, h3⟩ := hrec j hj.le
  obtain ⟨h1', h2', h3'⟩ := hrec (j + 1) hj
  obtain ⟨x, hx', hxe⟩ := covW_gapsW hinc' rg G le_rfl
  obtain ⟨y, hy, hye⟩ := entW_gapsW hinc' eP G le_rfl
  rw [hS] at h1' h2'
  rw [hS, hBs, show c + monoRec * (j + 1) = c + monoRec * j + monoRec by ring, pow_add] at h3'
  obtain ⟨out, hc, ho⟩ := frame_honest hB hnb hSB h3' hx hcs
  unfold MonoFrameAt
  rw [rec_pow]
  refine ⟨h1, h2, cellsFrom nc cells (S j) G, gapsW_length, by simp [cellsFrom],
    monoClaims_honest hlow hκ hL hm hinc' hsk, hm.pad_from hsk, ?_, ?_, h3, out, hc, ho⟩
  · rw [hx', hcG, ← pow_add, hxe]
    exact (loadHolds_gpow (by simp only [monoRec, keccakState]; omega)).mp h1'
  · rw [hy, hcE, ← pow_add, hye]
    exact (loadHolds_gpow (by simp only [monoRec, keccakState]; omega)).mp h2'

/-! ## The loops -/

/-- A frame loop's loads, in order: its record's slot and entry, its claims' slots and cells, the next record's
slot and entry, its record's state, the next record's state. -/
def mlpLoads (nc G : ℕ) : List (Tm MlName × ℕ) :=
  [(mlRec, keccakState), (mlRec, keccakState + 1)] ++
    (List.range G).flatMap (fun j => (mlCov (j + 1), j) ::
      (List.range nc).map fun c => (mlEnt nc (j + 1), nc * j + c)) ++
    [(mlRec, monoRec + keccakState), (mlRec, monoRec + keccakState + 1)] ++
    (List.range keccakState).map (fun c => (mlRec, c)) ++ (List.range keccakState).map (fun c => (mlRec, monoRec + c))

/-- A frame loop's gap hints: claim `j`'s at value `cmGap + cmStride j`. -/
def mlpGapPos (nc G : ℕ) : List (ℕ × MlName) := (List.range G).map fun j => (cmGap + cmStride nc * j, .gap j)

/-- The checks of a frame loop's core function `fn` (`G` claims a frame) against its map `m`: a `mul_range`
helper of unplaced atoms, its loads `mlpLoads G`, its hints the gaps at `mlpGapPos G`. -/
def mlpOk (nc G : ℕ) (fn : Fn) (f : FnId) (m : Map MlName) : Bool :=
  loopShapeF fn f && (loopPre fn).all isAtomS && (atomsIn (loopPre fn)).all atomUnplaced &&
    ownersAt m (mlpGapPos nc G) &&
    mapLoadsOk m ((loopPre fn).filterMap B1.Stmt.loadS) (mlpLoads nc G) &&
    decide ((loopPre fn).filterMap Main.Stmt.popS =
      (mlpGapPos nc G).map fun p => some ("child_claim_gap", .stack [.n p.1]))

theorem holdsList_atoms_of {C : CallRel} {σ : Val} {next : Prop} {kret : List E → Prop} :
    ∀ {l : List Stmt}, l.all isAtomS = true → Stmt.HoldsList C rd σ l next kret → ∀ a ∈ atomsIn l, a.Holds rd σ
  | [], _, _, a, ha => by simp [atomsIn] at ha
  | s :: l, hA, h, a, ha => by
    simp only [List.all_cons, Bool.and_eq_true] at hA
    match s, hA.1 with
    | .atom b, _ =>
      simp only [Stmt.HoldsList, Stmt.Holds] at h
      simp only [atomsIn, List.filterMap_cons, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact h.1
      · exact holdsList_atoms_of hA.2 h.2 a ha

theorem spliceS_gaps {σ : Val} : ∀ (P : List (ℕ × MlName)),
    spliceS rd σ (P.map fun p => some ("child_claim_gap", .stack [.n p.1])) [] =
      P.map fun p => ("child_claim_gap", [σ (.n p.1)])
  | [] => rfl
  | p :: P => by simp only [List.map_cons, List.map_nil, spliceS, Dest.words, spliceS_gaps P]

theorem gapPops_range' (o : ℕ → ℕ) (s0 G : ℕ) : ∀ k t : ℕ,
    (List.range' k t).flatMap (fun j => gapPops o (s0 + G * j) G) = gapPops o (s0 + G * k) (G * t)
  | k, 0 => by simp [gapPops]
  | k, t + 1 => by
    rw [List.range'_succ, List.flatMap_cons, gapPops_range' o s0 G (k + 1) t,
      show s0 + G * (k + 1) = s0 + G * k + G by ring, gapPops_append, show G + G * t = G * (t + 1) by ring]

/-- **A gap walk's frame loop is complete, placed, within its frames, popping its claims' gaps**: from the counter
`g^k` to `g^M`, frame `j` walking `G` claims from `S j = s0 + G j` of a child's list held by the caller's words
(`ChildMem`), the chain's records `k ..< M + 1` among them. -/
theorem monoLoop_completeAtBP (hnc : 1 ≤ nc) (fs : FnId → ℕ) (cert : FnId → V → ℕ) {f : FnId} {fn : Fn} {m : Map MlName}
    {G nb : ℕ} {cG cE : E} (hfind : coreProgram.find? f = some fn)
    (hlink : m.checkC fn (mlpRef nc G nb cG cE f fun rd => coreProgram.Rel rd f) = true) (hok : mlpOk nc G fn f m = true)
    (hcG : cG = gen ^ G) (hcE : cE = gen ^ (nc * G))
    (hiff : ∀ rd k n c mk, coreProgram.Rel rd f [gen ^ k, n, c, mk] [] ↔ ∃ M, k < M ∧ n = gen ^ M ∧
      (∀ j, k < j → j < M → gen ^ j ≠ n) ∧ ∀ j, k ≤ j → j < M → MonoFrameM nc G nb cG cE rd c mk (gen ^ j))
    (hB : 16 * (nc * G) = rate * nb) (hnb : 0 < nb)
    {κ : ℕ} (hκ : 23 ≤ κ) {Lin : Layout} {base : E} {c rg eP L n s0 b0 M : ℕ} {o : ℕ → ℕ} {cells : List E}
    (hL : L < 2 ^ 23) (hkM : 0 < M) (hM : M < 2 ^ 23) (hSB : 16 * (nc * s0) = rate * b0)
    (hmem : ∀ rd, MemL rd Lin → ChildMem nc rd rg eP L n o cells (fun _ => base) ∧
      MonoRecs nc rd c rg eP o cells (fun j => s0 + G * j) (fun j => b0 + nb * j) M)
    (hinc : ∀ i < n, mStart o i ≤ o i) (hn : s0 + G * M ≤ n) (hx : nc * (s0 + G * M) ≤ cells.length) (hcs : ∀ x ∈ cells, x.limb 2 = 0)
    (hR1 : ∀ q ≤ M, ∀ i < monoRec, RegionL Lin (c + monoRec * q + i))
    (hR2 : ∀ j < n, RegionL Lin (rg + o j)) (hR3 : ∀ j < n, ∀ c < nc, RegionL Lin (eP + nc * o j + c)) :
    CompleteAtDTBR fs cert κ f Lin [gen ^ 0, gen ^ M, gen ^ c, base] (Returns [])
      (fun rd t => t.pops coreProgram rd = gapPops o s0 (G * M)) (M * fs f + fs (tailKey f)) := by
  simp only [mlpOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hshape, hA⟩, hU⟩, hown⟩, hld⟩, hpop⟩ := hok
  have hbody : ∃ rest, fn.body = loopPre fn ++ rest := by
    unfold loopShapeF at hshape
    unfold loopPre
    cases hs : splitLoopF fn.body with
    | none => rw [hs] at hshape; simp at hshape
    | some p =>
      obtain ⟨pre, c', g', args⟩ := p
      exact ⟨_, (splitLoopF_eq hs).1⟩
  obtain ⟨rest, hb⟩ := hbody
  -- frame `j` on the honest memory
  have hfr : ∀ rd, LowDef κ rd → MemL rd Lin → ∀ j < M, ∃ init, MonoFrameAt nc G nb cG cE rd (gen ^ c) base (gen ^ j)
      (gen ^ (rg + mStart o (s0 + G * j))) (gen ^ (eP + nc * mStart o (s0 + G * j))) init
      (gapsW o (s0 + G * j) G) := fun rd hlow hm j hj =>
    ⟨_, monoFrameAt_honest (S := fun j => s0 + G * j) (B := fun j => b0 + nb * j) hB hnb hcG hcE hlow hκ hL
      (hmem rd hm).1 (hmem rd hm).2 hj (by simp only [Nat.mul_succ]; omega) (by simp only [Nat.mul_succ]; omega)
      (frameBlocks_eq hB hSB j) hinc (by nlinarith)
      (le_trans (Nat.mul_le_mul_left _ (by nlinarith)) hx) hcs⟩
  have hblk : ∀ j < M, LoopBlockInP κ fn Lin j (gen ^ M) [gen ^ c, base] (gapPops o (s0 + G * j) G) := by
    intro j hj rd hlow hm
    obtain ⟨tok, hF⟩ := hfr rd hlow hm j hj
    obtain ⟨ρ, hx, hn', hc, hmk, hc0, he0, -, hg, hsat⟩ := mlFrame_bwdAt hnc hF (gen ^ M)
    -- the self-call, the loop from `g^(j + 1)` on the honest memory
    have hcall : gen ^ (j + 1) + gen ^ M ≠ 0 →
        coreProgram.Rel rd f [gen ^ (j + 1), gen ^ M, gen ^ c, base] [] := by
      intro hne
      have hj1 : j + 1 < M := by
        rcases Nat.lt_or_ge (j + 1) M with h | h
        · exact h
        · exfalso; apply hne; rw [show j + 1 = M by omega]; exact e_add_eq_zero_iff.mpr rfl
      refine (hiff rd (j + 1) _ _ _).mpr ⟨M, hj1, rfl, fun i _ hi h => ?_, fun i hi1 hi2 => ?_⟩
      · exact absurd (gen_pow_inj (by omega) (by omega) h) (by omega)
      · obtain ⟨tok', hF'⟩ := hfr rd hlow hm i hi2
        exact hF'.frameM
    have hsat' : Cmd.SatList rd ρ (mlpRef nc G nb cG cE f fun rd => coreProgram.Rel rd f).body := by
      rw [mlpRef, Cmd.satList_append]
      refine ⟨hsat, ?_⟩
      simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, mlNext_eval, Tm.eval, hx, hn', hc, hmk,
        List.map_cons, List.map_nil]
      exact ⟨by simpa only [pow_succ] using isInK_gen_add (j + 1) M, fun _ => trivial,
        by simpa only [pow_succ] using hcall⟩
    have hC : Cmd.CallsOk (coreProgram.Rel rd) rd (mlpRef nc G nb cG cE f fun rd => coreProgram.Rel rd f).body := by
      rw [mlpRef, Cmd.callsOk_append]
      exact ⟨mlFrame_callsOk G nb cG cE, ⟨trivial, ⟨fun _ _ => Iff.rfl, trivial⟩⟩, trivial⟩
    obtain ⟨hp, hpos, hh⟩ := Map.checkC_bwd_at (kret := fun r => r = []) hlink hown hsat' rfl hC
    rw [hb, holdsList_append] at hh
    refine ⟨Map.sig m ρ, by rw [hp]; simp [mlpRef, hx, hn', hc, hmk], holdsList_atoms_of hA hh, fun q hq => ?_, ?_⟩
    · obtain ⟨e, he, hq1, hq2⟩ := mapLoadsOk_mem hld ρ q hq
      rw [hq1, hq2]
      have hrec : mlRec.eval ρ = gen ^ (c + monoRec * j) := by rw [mlRec_eval, hc, hx, rec_pow]
      have hrecR : ∀ q' ≤ M, ∀ i < monoRec, ∃ a, (gen ^ (c + monoRec * q')).limb 0 * addressOfIndex i =
          addressOfIndex a ∧ RegionL Lin a := fun q' hq' i hi =>
        ⟨_, Da.limb0_gen_pow_mul _ _, hR1 q' hq' i hi⟩
      simp only [mlpLoads, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map,
        List.not_mem_nil, or_false] at he
      rcases he with ((((rfl | rfl) | ⟨i, hi, rfl | ⟨cc, hcc, rfl⟩⟩) | (rfl | rfl)) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
      · rw [hrec]; exact hrecR j hj.le _ (by simp only [monoRec, keccakState]; omega)
      · rw [hrec]; exact hrecR j hj.le _ (by simp only [monoRec, keccakState]; omega)
      · have hinc' : ∀ i < G, mStart o (s0 + G * j + i) ≤ o (s0 + G * j + i) := fun i hi => hinc _ (by nlinarith)
        obtain ⟨x, hx', hxe⟩ := covW_gapsW hinc' rg (i + 1) hi
        rw [show s0 + G * j + (i + 1) = s0 + G * j + i + 1 by omega, mStart_succ] at hxe
        refine ⟨x + i, ?_, ?_⟩
        · rw [mlCov_eval ρ _ hg, hc0, hx', Da.limb0_gen_pow_mul]
        · rw [show x + i = rg + o (s0 + G * j + i) by omega]; exact hR2 _ (by nlinarith)
      · have hinc' : ∀ i < G, mStart o (s0 + G * j + i) ≤ o (s0 + G * j + i) := fun i hi => hinc _ (by nlinarith)
        obtain ⟨y, hy, hye⟩ := entW_gapsW hinc' eP (i + 1) hi
        rw [show s0 + G * j + (i + 1) = s0 + G * j + i + 1 by omega, mStart_succ] at hye
        refine ⟨y + (nc * i + cc), ?_, ?_⟩
        · rw [mlEnt_eval hnc ρ _ hg, he0, hy, Da.limb0_gen_pow_mul]
        · rw [show y + (nc * i + cc) = eP + nc * o (s0 + G * j + i) + cc by
            rw [Nat.mul_add nc i 1, Nat.mul_add nc (o (s0 + G * j + i)) 1] at hye; omega]
          exact hR3 _ (by nlinarith) cc hcc
      · rw [hrec]
        refine ⟨_, Da.limb0_gen_pow_mul _ _, ?_⟩
        rw [show c + monoRec * j + (monoRec + keccakState) = c + monoRec * (j + 1) + keccakState by ring]
        exact hR1 _ hj _ (by decide)
      · rw [hrec]
        refine ⟨_, Da.limb0_gen_pow_mul _ _, ?_⟩
        rw [show c + monoRec * j + (monoRec + keccakState + 1) = c + monoRec * (j + 1) + (keccakState + 1) by ring]
        exact hR1 _ hj _ (by decide)
      · rw [hrec]; exact hrecR j hj.le _ (by simp only [monoRec, keccakState] at hi ⊢; omega)
      · rw [hrec]
        refine ⟨_, Da.limb0_gen_pow_mul _ _, ?_⟩
        rw [show c + monoRec * j + (monoRec + i) = c + monoRec * (j + 1) + i by ring]
        exact hR1 _ hj _ (by simp only [monoRec, keccakState] at hi ⊢; omega)
    · rw [blockPops, hpop, spliceS_gaps, gapPops, mlpGapPos, List.map_map]
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      have := hpos (cmGap + cmStride nc * i, .gap i) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      simp only [Function.comp_apply, this, hg, gapsW_getD hi]
  have h := loopA_completeAtBP fs cert hfind hshape hA hU (κ := κ) (Lin := Lin) (N := gen ^ M)
    (rest := [gen ^ c, base]) (m := M) rfl (by omega) hblk 0 hkM
  exact h.mono (by rw [Nat.sub_zero]) fun rd t ht => by rw [ht, Nat.sub_zero, gapPops_range', Nat.mul_zero, Nat.add_zero]

/-- `child_claim_list_mono_loop0`'s core function at a compiled size. -/
noncomputable def mlpFn0 (W : ListFns) : Fn :=
  W.pick (fn% «child_claim_list_mono__L5_loop0») (fn% «child_claim_list_mono__L3_loop0»)

/-- Its link map at a compiled size. -/
noncomputable def mlpMap0 (W : ListFns) : Map MlName := W.pick mlpMap5_0 mlpMap3_0

/-- **The loop's core function is linked to `mlpBig`**, calls included, at a compiled size. -/
theorem mlp_linked0 (hW : W ∈ listFnsAll) : (mlpMap0 W).checkC (mlpFn0 W)
    (mlpBig W.cells W.monoLoop0 fun rd => coreProgram.Rel rd W.monoLoop0) = true := by
  rcases W.eq_of_mem hW with rfl | rfl
  · exact mlp_linked5_0
  · exact mlp_linked3_0

/-- `child_claim_list_mono_loop1`'s core function at a compiled size. -/
noncomputable def mlpFn1 (W : ListFns) : Fn :=
  W.pick (fn% «child_claim_list_mono__L5_loop1») (fn% «child_claim_list_mono__L3_loop1»)

/-- Its link map at a compiled size. -/
noncomputable def mlpMap1 (W : ListFns) : Map MlName := W.pick mlpMap5_1 mlpMap3_1

/-- **The loop's core function is linked to `mlpGroup`**, calls included, at a compiled size. -/
theorem mlp_linked1 (hW : W ∈ listFnsAll) : (mlpMap1 W).checkC (mlpFn1 W)
    (mlpGroup W.cells W.monoLoop1 fun rd => coreProgram.Rel rd W.monoLoop1) = true := by
  rcases W.eq_of_mem hW with rfl | rfl
  · exact mlp_linked5_1
  · exact mlp_linked3_1

/-- **The two frame loops pass their checks.** -/
theorem mlp_oks (hW : W ∈ listFnsAll) :
    mlpOk W.cells claimBig (mlpFn0 W) W.monoLoop0 (mlpMap0 W) = true ∧
    mlpOk W.cells claimGroup (mlpFn1 W) W.monoLoop1 (mlpMap1 W) = true := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

theorem mlp_find0 (hW : W ∈ listFnsAll) :
    coreProgram.find? W.monoLoop0 = some (mlpFn0 W) := by
  rcases W.eq_of_mem hW with rfl | rfl
  · exact find% «child_claim_list_mono__L5_loop0»
  · exact find% «child_claim_list_mono__L3_loop0»

theorem mlp_find1 (hW : W ∈ listFnsAll) :
    coreProgram.find? W.monoLoop1 = some (mlpFn1 W) := by
  rcases W.eq_of_mem hW with rfl | rfl
  · exact find% «child_claim_list_mono__L5_loop1»
  · exact find% «child_claim_list_mono__L3_loop1»

end
end LeanVM.Guest.B1.Digest
