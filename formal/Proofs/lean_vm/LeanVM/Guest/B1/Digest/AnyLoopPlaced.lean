/-
  LeanVM.Guest.B1.Digest.AnyLoopPlaced

  `child_claim_list_any_loop{0,1}` complete, placed, a frame per iteration, by trees popping their
  claims' indices.
-/

module

public import LeanVM.Guest.B1.Digest.CaLoop
public import LeanVM.Guest.B1.Digest.ChildLastPlaced
public import LeanVM.Guest.B1.Digest.LoopAtP
public import LeanVM.Guest.B1.Digest.ChainKids
import LeanVM.Guest.B1.Digest.Loops
import LeanVM.Guest.B1.Digest.Steps
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.B1.Common.Find
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits
import LeanVM.KernelRfl
import Mathlib.Tactic.Ring

/-!
# The walk by hinted indices' frame loops, placed

A loop's block is atoms placing nothing (`loopA_completeAtBP`); at the counter `g^q` its valuation is
the map's of the loop body's names (`caFrame_bwdAt`, the offsets `g^(o j)` of claims `I0 + G q ..<
I0 + G (q + 1)`), its loads the claims' coverage slots and cells and the frame's two records
(`caShapeOk nc`, by the kernel). `anyLoop_completeAtBP`: from the counter `g^k0` to `g^M`, by a tree
popping the claims' indices in order.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Ref
open LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (LowDef CompleteAtDTBR Returns)
open LeanVM.Guest.B1.Main (Layout MemL RegionL spliceS)

@[expose] public section

variable {nc : ℕ} {W : ListFns}

theorem eq_map_atoms : ∀ {l : List Stmt}, l.all isAtomS = true → l = (atomsIn l).map Stmt.atom
  | [], _ => rfl
  | s :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    match s, h.1 with
    | .atom a, _ =>
      simp only [atomsIn, List.filterMap_cons, List.map_cons]
      exact congrArg _ (eq_map_atoms h.2)

/-- **A loop body's frame**: its loads are its `G` claims' and its two records', its witness hints its
claims' indices. -/
noncomputable def caShapeOk (nc : ℕ) (m : Map CaName) (fn : Fn) (G : ℕ) : Bool :=
  loadsB nc m .reg .ent CaName.off G ((List.range (2 * keccakState)).map fun i => (caSt, i))
      ((loopPre fn).filterMap B1.Stmt.loadS) &&
    idxSkelB m CaName.off G 0 ((loopPre fn).filterMap Main.Stmt.popS)

theorem flatMap_idxPops (o : ℕ → ℕ) (I0 G : ℕ) : ∀ d k0,
    (List.range' k0 d).flatMap (fun q => idxPops o (I0 + G * q) G) = idxPops o (I0 + G * k0) (G * d)
  | 0, _ => by simp [idxPops]
  | d + 1, k0 => by
    rw [List.range'_succ, List.flatMap_cons, flatMap_idxPops o I0 G d (k0 + 1), Nat.mul_succ G d,
      Nat.add_comm (G * d) G, ← idxPops_append]
    congr 2
    ring

variable {rd : Reader}

/-- **Frame `q` on the honest memory**: claims `I0 + G q ..< I0 + G (q + 1)` at their offsets, records `q` and
`q + 1` at `g^c0` the states after the claims before them. -/
theorem caFrameAt_of {κ : ℕ} (hlow : LowDef κ rd) {G nb : ℕ} (hB : 16 * (nc * G) = rate * nb)
    (hnb : 0 < nb) {c0 eP rg L N I0 B0 q : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E}
    (hSB : 16 * (nc * I0) = rate * B0) (hmem : ChildMem nc rd rg eP L N o cells (fun j => base * gen ^ j))
    (hN : I0 + G * (q + 1) ≤ N) (hx : nc * (I0 + G * (q + 1)) ≤ cells.length) (hL : L ≤ 2 ^ κ) (hcs : ∀ x ∈ cells, x.limb 2 = 0)
    (hrec : LoopRecs nc rd G nb c0 I0 B0 q (q + 1) cells) :
    CaFrameAt nc G nb rd (gen ^ c0) (gen ^ eP) (gen ^ rg) (base * gen ^ I0) (gen ^ (L - 1)) (gen ^ q)
      ((List.range G).map fun j => gen ^ o (I0 + G * q + j))
      ((List.range (nc * G)).map fun i => cells.getD (nc * (I0 + G * q) + i) 0) := by
  have hm : base * gen ^ I0 * (gen ^ q) ^ G = base * gen ^ (I0 + G * q) := by
    rw [← pow_mul, mul_assoc, ← pow_add, Nat.mul_comm q G]
  have hst : gen ^ c0 * (gen ^ q) ^ keccakState = gen ^ (c0 + keccakState * q) := by
    rw [← pow_mul, ← pow_add, Nat.mul_comm q]
  have hout := hrec (q + 1) (by omega) le_rfl
  rw [show c0 + keccakState * (q + 1) = c0 + keccakState * q + keccakState by ring, pow_add,
    show B0 + nb * (q + 1) = B0 + nb * q + nb by ring, show I0 + G * (q + 1) = I0 + G * q + G by ring] at hout
  obtain ⟨out, hc, ho⟩ := frame_honest hB hnb (frameBlocks_eq hB hSB q) hout
    (by rw [← show I0 + G * (q + 1) = I0 + G * q + G by ring]; exact hx) hcs
  refine ⟨by simp, by simp, ?_, _,
    by rw [hst]; exact hrec q le_rfl (by omega), out, hc, by rw [hst]; exact ho⟩
  rw [hm]; exact childClaimAt_of hlow hmem (by rw [Nat.mul_succ] at hN; omega) hL

/-- **A frame loop of child claims is complete, placed, a frame per iteration, popping its claims'
indices**: from the counter `g^k0` to `g^M`, frame `q` the claims `I0 + G q ..< I0 + G (q + 1)` of a
child's list held by the memory (`ChildMem`, marks `base · g^j`), the records at `g^c0` defined. -/
theorem anyLoop_completeAtBP (hnc : 1 ≤ nc) (fs : FnId → ℕ) (cert : FnId → V → ℕ) {f : FnId} {fn : Fn}
    {m : Map CaName} {G nb : ℕ} (hf : coreProgram.find? f = some fn) (hok : loopShapeF fn f = true)
    (hA : (loopPre fn).all isAtomS = true) (hU : (atomsIn (loopPre fn)).all atomUnplaced = true)
    (hG : 1 ≤ G) (hlink : m.checkC fn (caRef nc G nb f fun rd => coreProgram.Rel rd f) = true)
    (hsh : caShapeOk nc m fn G = true)
    (hiff : ∀ rd k n e r b l c, coreProgram.Rel rd f [gen ^ k, n, e, r, b, l, c] [] ↔
      ∃ M, k < M ∧ n = gen ^ M ∧ (∀ j, k < j → j < M → gen ^ j ≠ n) ∧
        ∀ j, k ≤ j → j < M → CaFrameM nc G nb rd c e r b l (gen ^ j))
    (hB : 16 * (nc * G) = rate * nb) (hnb : 0 < nb)
    {κ : ℕ} {Lin : Layout} {c0 eP rg L N I0 B0 M : ℕ} {base : E} {o : ℕ → ℕ} {cells : List E}
    (hSB : 16 * (nc * I0) = rate * B0)
    (hM : M < 2 ^ 34) (hk0 : 0 < M) (hN : I0 + G * M ≤ N) (hx : nc * (I0 + G * M) ≤ cells.length)
    (hL : L ≤ 2 ^ κ) (hcs : ∀ x ∈ cells, x.limb 2 = 0)
    (hmem : ∀ rd, MemL rd Lin → LoopRecs nc rd G nb c0 I0 B0 0 M cells ∧
      ChildMem nc rd rg eP L N o cells (fun j => base * gen ^ j))
    (hRc : ∀ i < keccakState * (M + 1), RegionL Lin (c0 + i))
    (hR2 : ∀ j < N, RegionL Lin (rg + o j))
    (hR3 : ∀ j < N, ∀ c < nc, RegionL Lin (eP + nc * o j + c)) :
    CompleteAtDTBR fs cert κ f Lin [gen ^ 0, gen ^ M, gen ^ eP, gen ^ rg, base * gen ^ I0, gen ^ (L - 1),
        gen ^ c0] (Returns [])
      (fun rd t => t.pops coreProgram rd = idxPops o I0 (G * M)) (M * fs f + fs (tailKey f)) := by
  simp only [caShapeOk, Bool.and_eq_true] at hsh
  obtain ⟨hld, hsk⟩ := hsh
  obtain ⟨cc, gg, aa, hbody⟩ : ∃ c g args, fn.body = loopPre fn ++ [Stmt.callIf c g args, Stmt.ret []] := by
    simp only [loopShapeF, Bool.and_eq_true] at hok
    obtain ⟨-, hok⟩ := hok
    split at hok
    · rename_i pre c g args hsl
      exact ⟨c, g, args, by rw [(splitLoopF_eq hsl).1]; simp [loopPre, hsl]⟩
    · exact absurd hok (by simp)
  have hblk : ∀ q < M, LoopBlockInP κ fn Lin q (gen ^ M)
      [gen ^ eP, gen ^ rg, base * gen ^ I0, gen ^ (L - 1), gen ^ c0] (idxPops o (I0 + G * q) G) := by
    intro q hq rd hlow hLin
    obtain ⟨hrec, hcm⟩ := hmem rd hLin
    have hfr : ∀ j, j < M → CaFrameAt nc G nb rd (gen ^ c0) (gen ^ eP) (gen ^ rg) (base * gen ^ I0)
        (gen ^ (L - 1)) (gen ^ j) ((List.range G).map fun i => gen ^ o (I0 + G * j + i))
        ((List.range (nc * G)).map fun i => cells.getD (nc * (I0 + G * j) + i) 0) :=
      fun j hj => caFrameAt_of hlow hB hnb hSB hcm
        (by have := Nat.mul_le_mul_left G (show j + 1 ≤ M by omega); omega)
        (le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)) hx) hL hcs
        fun i h1 h2 => hrec i (by omega) (by omega)
    obtain ⟨ρ, h1, h2, h3, h4, h5, h6, h7, hoff, hs⟩ := caFrame_bwdAt hnc hG (hfr q hq) (gen ^ M)
    have hsat : Cmd.SatList rd ρ (caRef nc G nb f fun rd => coreProgram.Rel rd f).body := by
      rw [caRef, Cmd.satList_append]
      refine ⟨hs, ?_⟩
      simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat]
      have hnx : Tm.eval ρ caNext = gen ^ (q + 1) := by rw [caNext_eval, h1, pow_succ]
      refine ⟨by rw [Tm.eval, hnx, Tm.eval, h2]; exact isInK_gen_add _ _, fun _ => trivial, fun hne => ?_⟩
      rw [Tm.eval, hnx, Tm.eval, h2] at hne
      have hq1 : q + 1 < M := by
        by_contra hc
        exact hne (e_add_eq_zero_iff.mpr (by rw [show q + 1 = M by omega]))
      simp only [List.map_cons, List.map_nil, Tm.eval, hnx, h2, h3, h4, h5, h6, h7]
      refine (hiff rd (q + 1) _ _ _ _ _ _).mpr ⟨M, hq1, rfl, fun j hj hj' h => ?_,
        fun j _ hj => ⟨_, _, hfr j hj⟩⟩
      exact absurd (gen_pow_inj' (by omega) hM h) (by omega)
    have hC : Cmd.CallsOk (coreProgram.Rel rd) rd (caRef nc G nb f fun rd => coreProgram.Rel rd f).body := by
      rw [caRef, Cmd.callsOk_append]
      exact ⟨caFrame_callsOk G nb, ⟨⟨trivial, ⟨fun _ _ => Iff.rfl, trivial⟩⟩, trivial⟩⟩
    obtain ⟨hp, -, hh⟩ := Map.checkC_bwd_at (pos := []) (kret := fun r => r = []) hlink rfl hsat rfl hC
    rw [hbody, eq_map_atoms hA, holds_loopBody] at hh
    refine ⟨m.sig ρ, ?_, hh.1, fun q' hq' => ?_, ?_⟩
    · rw [hp]
      simp only [caRef, List.map_cons, List.map_nil, h1, h2, h3, h4, h5, h6, h7]
    · have hρoff : ∀ j < G, ρ (.off j) = gen ^ o (I0 + G * q + j) := fun j hj => by
        rw [hoff]; simp [List.getD_eq_getElem?_getD, hj]
      rcases loadsB_sound hnc hld (by rw [h5]) (by rw [h4]) hρoff hq' with ⟨j, hj, h⟩ | ⟨j, hj, c, hc, h⟩ |
        ⟨b, hb, h, h2'⟩
      · exact ⟨_, h, hR2 _ (by have := Nat.mul_le_mul_left G (show q + 1 ≤ M by omega); rw [Nat.mul_succ] at this; omega)⟩
      · exact ⟨_, h, hR3 _ (by have := Nat.mul_le_mul_left G (show q + 1 ≤ M by omega); rw [Nat.mul_succ] at this; omega) c hc⟩
      · have hb' : Tm.eval ρ caSt = gen ^ (c0 + keccakState * q) := by
          rw [caSt_eval, h3, h1, ← pow_mul, ← pow_add, Nat.mul_comm q]
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
        rw [List.mem_range] at hi
        refine ⟨c0 + (keccakState * q + i), ?_, hRc _ ?_⟩
        · rw [h, h2', hb', Da.limb0_gen_pow_mul, Nat.add_assoc]
        · have := Nat.mul_le_mul_left keccakState (show q + 2 ≤ M + 1 by omega)
          simp only [keccakState] at hi this ⊢; omega
    · rw [blockPops, idxSkelB_spliceS hsk, idxPops]
      simp only [List.range_zero, List.map_nil, List.flatten_nil, List.append_nil]
      exact List.map_congr_left fun j hj => by
        rw [hoff]; simp [List.getD_eq_getElem?_getD, List.mem_range.mp hj]
  have h := loopA_completeAtBP fs cert hf hok hA hU (κ := κ) (Lin := Lin) (N := gen ^ M)
    (rest := [gen ^ eP, gen ^ rg, base * gen ^ I0, gen ^ (L - 1), gen ^ c0]) rfl hM hblk 0 hk0
  exact h.mono (by rw [Nat.sub_zero]) fun rd t ht => by
    rw [ht, Nat.sub_zero, flatMap_idxPops, Nat.mul_zero, Nat.add_zero]

/-- `child_claim_list_any_loop0`'s core function at a compiled size. -/
noncomputable def caFn0 (W : ListFns) : Fn :=
  W.pick (fn% «child_claim_list_any__L5_loop0») (fn% «child_claim_list_any__L3_loop0»)

theorem ca_find0 (hW : W ∈ listFnsAll) : coreProgram.find? W.anyLoop0 = some (caFn0 W) := by
  rcases W.eq_of_mem hW with rfl | rfl
  · exact find% «child_claim_list_any__L5_loop0»
  · exact find% «child_claim_list_any__L3_loop0»

/-- Its link map at a compiled size. -/
noncomputable def caMap0 (W : ListFns) : Map CaName := W.pick caMap5_0 caMap3_0

/-- **The loop's core function is linked to `caBig`**, calls included, at a compiled size. -/
theorem ca_linked0 (hW : W ∈ listFnsAll) : (caMap0 W).checkC (caFn0 W)
    (caBig W.cells W.anyLoop0 fun rd => coreProgram.Rel rd W.anyLoop0) = true := by
  rcases W.eq_of_mem hW with rfl | rfl
  · exact ca_linked5_0
  · exact ca_linked3_0

theorem anyLoop0_ok (hW : W ∈ listFnsAll) : loopShapeF (caFn0 W) W.anyLoop0 = true ∧
    (loopPre (caFn0 W)).all isAtomS = true ∧
    (atomsIn (loopPre (caFn0 W))).all atomUnplaced = true ∧
    caShapeOk W.cells (caMap0 W) (caFn0 W) claimBig = true := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

/-- **`child_claim_list_any_loop0` is complete, placed, popping its claims' indices**: the big frames
(`anyLoop_completeAtBP`). -/
theorem anyLoop0_completeAtBP (hW : W ∈ listFnsAll) (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ : ℕ} {Lin : Layout}
    {c0 eP rg L N M : ℕ} {base : E} {o : ℕ → ℕ} {cells : List E}
    (hM : M < 2 ^ 34) (hk0 : 0 < M) (hN : claimBig * M ≤ N) (hx : W.cells * (claimBig * M) ≤ cells.length)
    (hL : L ≤ 2 ^ κ) (hcs : ∀ x ∈ cells, x.limb 2 = 0)
    (hmem : ∀ rd, MemL rd Lin → LoopRecs W.cells rd claimBig (bigBlocks W.cells) c0 0 0 0 M cells ∧
      ChildMem W.cells rd rg eP L N o cells (fun j => base * gen ^ j))
    (hRc : ∀ i < keccakState * (M + 1), RegionL Lin (c0 + i))
    (hR2 : ∀ j < N, RegionL Lin (rg + o j))
    (hR3 : ∀ j < N, ∀ c < W.cells, RegionL Lin (eP + W.cells * o j + c)) :
    CompleteAtDTBR fs cert κ W.anyLoop0 Lin [gen ^ 0, gen ^ M, gen ^ eP, gen ^ rg,
        base * gen ^ 0, gen ^ (L - 1), gen ^ c0] (Returns [])
      (fun rd t => t.pops coreProgram rd = idxPops o 0 (claimBig * M))
      (M * fs W.anyLoop0 + fs (tailKey W.anyLoop0)) :=
  anyLoop_completeAtBP (ListFns.cells_pos W hW) fs cert (ca_find0 hW)
    (anyLoop0_ok hW).1 (anyLoop0_ok hW).2.1 (anyLoop0_ok hW).2.2.1 (by decide) (ca_linked0 hW) (anyLoop0_ok hW).2.2.2
    (child_claim_list_any_loop0_iff hW) (rate_bigBlocks _) (bigBlocks_pos (ListFns.cells_pos W hW)) (by simp) hM hk0 (by omega) (by rw [Nat.zero_add]; exact hx)
    hL hcs hmem hRc hR2 hR3

/-- `child_claim_list_any_loop1`'s core function at a compiled size. -/
noncomputable def caFn1 (W : ListFns) : Fn :=
  W.pick (fn% «child_claim_list_any__L5_loop1») (fn% «child_claim_list_any__L3_loop1»)

theorem ca_find1 (hW : W ∈ listFnsAll) : coreProgram.find? W.anyLoop1 = some (caFn1 W) := by
  rcases W.eq_of_mem hW with rfl | rfl
  · exact find% «child_claim_list_any__L5_loop1»
  · exact find% «child_claim_list_any__L3_loop1»

/-- Its link map at a compiled size. -/
noncomputable def caMap1 (W : ListFns) : Map CaName := W.pick caMap5_1 caMap3_1

/-- **The loop's core function is linked to `caGroup`**, calls included, at a compiled size. -/
theorem ca_linked1 (hW : W ∈ listFnsAll) : (caMap1 W).checkC (caFn1 W)
    (caGroup W.cells W.anyLoop1 fun rd => coreProgram.Rel rd W.anyLoop1) = true := by
  rcases W.eq_of_mem hW with rfl | rfl
  · exact ca_linked5_1
  · exact ca_linked3_1

theorem anyLoop1_ok (hW : W ∈ listFnsAll) : loopShapeF (caFn1 W) W.anyLoop1 = true ∧
    (loopPre (caFn1 W)).all isAtomS = true ∧
    (atomsIn (loopPre (caFn1 W))).all atomUnplaced = true ∧
    caShapeOk W.cells (caMap1 W) (caFn1 W) claimGroup = true := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

/-- **`child_claim_list_any_loop1` is complete, placed, popping its claims' indices**: the groups after `a`
big frames (`anyLoop_completeAtBP`). -/
theorem anyLoop1_completeAtBP (hW : W ∈ listFnsAll) (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ : ℕ} {Lin : Layout}
    {c0 eP rg L N a M : ℕ} {base : E} {o : ℕ → ℕ} {cells : List E}
    (hM : M < 2 ^ 34) (hk0 : 0 < M) (hN : claimBig * a + claimGroup * M ≤ N)
    (hx : W.cells * (claimBig * a + claimGroup * M) ≤ cells.length) (hL : L ≤ 2 ^ κ) (hcs : ∀ x ∈ cells, x.limb 2 = 0)
    (hmem : ∀ rd, MemL rd Lin → LoopRecs W.cells rd claimGroup (groupBlocks W.cells) c0 (claimBig * a) ((bigBlocks W.cells) * a) 0 M cells ∧
      ChildMem W.cells rd rg eP L N o cells (fun j => base * gen ^ j))
    (hRc : ∀ i < keccakState * (M + 1), RegionL Lin (c0 + i))
    (hR2 : ∀ j < N, RegionL Lin (rg + o j))
    (hR3 : ∀ j < N, ∀ c < W.cells, RegionL Lin (eP + W.cells * o j + c)) :
    CompleteAtDTBR fs cert κ W.anyLoop1 Lin [gen ^ 0, gen ^ M, gen ^ eP, gen ^ rg,
        base * gen ^ (claimBig * a), gen ^ (L - 1), gen ^ c0] (Returns [])
      (fun rd t => t.pops coreProgram rd = idxPops o (claimBig * a) (claimGroup * M))
      (M * fs W.anyLoop1 + fs (tailKey W.anyLoop1)) :=
  anyLoop_completeAtBP (ListFns.cells_pos W hW) fs cert (ca_find1 hW)
    (anyLoop1_ok hW).1 (anyLoop1_ok hW).2.1 (anyLoop1_ok hW).2.2.1 (by decide) (ca_linked1 hW) (anyLoop1_ok hW).2.2.2
    (child_claim_list_any_loop1_iff hW) (rate_groupBlocks _)
    (groupBlocks_pos (ListFns.cells_pos W hW)) (by rw [bigBlocks_eq]; simp only [claimBig, rate]; ring) hM hk0
    hN hx hL hcs hmem hRc hR2 hR3

end
end LeanVM.Guest.B1.Digest
