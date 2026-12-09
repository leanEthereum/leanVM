/-
  LeanVM.Guest.B1.Sig.SpLayerKeccak

  `sp_layer`'s `KECCAK` atoms are exact: its node obligation of `KeccakChainExact`.
-/

module

public import LeanVM.Guest.B1.Sig.WotsKeccak
public import LeanVM.Guest.B1.Sig.SpLayerMeaning
public import LeanVM.Guest.B1.Sig.SphincsAt
public import LeanVM.Guest.B1.Sig.SpLayerLinksAll
import LeanVM.Guest.B1.Sig.SpLayerLinks4
import LeanVM.Guest.B1.Common.Find
import Mathlib.Tactic.IntervalCases

/-!
# `sp_layer`'s chain

`sp_layer` is linked to `spLayerRef` (`SpLayerLinks*.lean`); its `KECCAK` atoms are its commands'
at the names' words `ρ = slMap.rho σ` (`LinkKeccak.lean`). On a layer's cells `SpCells ρ P L T lf w`,
each command is exact when the token words name the states the layer's hashes go through:

* the encoding (`spEnc_ok`): the row continues the state `Sin` the token `.dt 2` names and hashes its
  value and the counter (`spEncState`), its two cells the encoding's;
* the chains (`lxChain_ok` over `spChainPre`), from the hinted values `vals i`, their ends the
  stream's windows;
* the key's ten rows over the stream (`xLeaf_ok` over the key's prefix);
* the window's eight nodes (`spNode_ok`): node `r + 1` the parent of node `r` (the leaf's state for
  `r = 0`) and the hinted sibling `sib r` (`spNodeState`).

`sp_layer_keccakExact`: a node of `sp_layer` whose path holds on a reader of the memory is exact on
`rd` under those hypotheses.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

variable {rd : Reader} {ρ : XName → E} {P : Sphincs.PublicParameter} {L : Sphincs.Layer}
  {T : Sphincs.TreeIndex} {lf : Sphincs.TreeLeafIndex} {w : ℕ}

/-! ## The encoding -/

/-- The encoding row's state: the hash of the value of `Sin` and the counter, `ctr`'s first four
bytes, at the key's encoding address. -/
def spEncState (P : Sphincs.PublicParameter) (L : Sphincs.Layer) (T : Sphincs.TreeIndex)
    (lf : Sphincs.TreeLeafIndex) (Sin : KeccakState) (ctr : Vector UInt8 18) : KeccakState :=
  kstate (spPrefix P (Sphincs.makeAddress L.val T.val .wotsEncoding lf.val 0 0)) (outputValue Sin ++ ctr.toList.take 4)

/-- **The encoding row is exact with the counter `ctr`.** -/
theorem spEnc_okV (hc : SpCells ρ P L T lf w) {Sin : KeccakState} (hin : rd.TokenOf (ρ (.dt 2)) Sin)
    (ctr : Vector UInt8 18)
    (hdig : ρ (.dig 0) = firstOutputCell (spEncState P L T lf Sin ctr) ∧
      ρ (.dig 1) = secondOutputCell true (spEncState P L T lf Sin ctr)) :
    KOkV rd ρ ctr spEncCmd := by
  obtain ⟨-, -, hch, he, -, hsw, -, -, htr, hsk⟩ := spEncFlags_facts
  have ht : OddTail (cellsOf spEncFlags (spEncWords.map (Tm.eval ρ))) (2 ^ 48) 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [cellsOf, hsk, cells9, spEncWords, Tm.eval] <;> rfl
  rw [spEncCmd_eq]
  exact kwv_enc hch he hc.encPrefix ht Sin hin ctr
    (kOutOk_cells hsw (fun _ => hdig.1) (fun _ => by rw [htr]; exact hdig.2) fun h => absurd h (by decide))

/-- **The encoding row is exact** (`spEnc_okV`). -/
theorem spEnc_ok (hc : SpCells ρ P L T lf w) {Sin : KeccakState} (hin : rd.TokenOf (ρ (.dt 2)) Sin)
    (ctr : Vector UInt8 18)
    (hdig : ρ (.dig 0) = firstOutputCell (spEncState P L T lf Sin ctr) ∧
      ρ (.dig 1) = secondOutputCell true (spEncState P L T lf Sin ctr)) :
    KOk rd ρ spEncCmd :=
  (spEnc_okV hc hin ctr hdig).kOk

/-! ## The window's nodes -/

/-- **The window's states**: node `0` the leaf's state, node `r + 1` the parent of node `r` and the
sibling `sib r`, in the order of arm `b`'s bit `r`, at the node's address. -/
noncomputable def spNodeState (P : Sphincs.PublicParameter) (L : Sphincs.Layer) (T : Sphincs.TreeIndex)
    (lf : Sphincs.TreeLeafIndex) (b : ℕ) (leaf : KeccakState) (sib : ℕ → Vector UInt8 18) : ℕ → KeccakState
  | 0 => leaf
  | r + 1 => kstate (spPrefix P (Sphincs.makeAddress L.val T.val .tree 0 (r + 1) (lf.val / 2 ^ (r + 1))))
      (if b / 2 ^ r % 2 == 0 then outputValue (spNodeState P L T lf b leaf sib r) ++ (sib r).toList
        else (sib r).toList ++ outputValue (spNodeState P L T lf b leaf sib r))

local macro "flg" : tactic =>
  `(tactic| simp [spNodeBits, KeccakFlags.ofBits, KeccakFlagBits.valid])

/-- **Node `r + 1`'s row is exact with the sibling `sib r`**: it continues node `r`'s state and its token names
its own. -/
theorem spNode_okV (hc : SpCells ρ P L T lf w) {b r : ℕ} (hb : b < 256) (hr : r < 8) (hlf : lf.val = 256 * w + b)
    {leaf : KeccakState} (sib : ℕ → Vector UInt8 18)
    (hprev : rd.TokenOf (ρ (.tk (r + 11))) (spNodeState P L T lf b leaf sib r))
    (htok : rd.TokenOf (ρ (.tk (r + 12))) (spNodeState P L T lf b leaf sib (r + 1))) :
    KOkV rd ρ (sib r) (spNode b (r + 1)) := by
  rw [spNode_eq b r]
  have hw4 : w < 4 := by have := leaf_lt lf; omega
  have hy : b / 2 ^ (r + 1) < 2 ^ (7 - r) := by interval_cases r <;> omega
  have hpre : ∀ l : Bool, RowPrefix (spNodeBits l r) (cellsOf (spNodeBits l r) (spNodeMsgsW.map (Tm.eval ρ)))
      (K.ofBits (nodeImm 0 b r))
      (spPrefix P (Sphincs.makeAddress L.val T.val .tree 0 (r + 1) (lf.val / 2 ^ (r + 1)))) := by
    intro l
    obtain ⟨hk, hsh, -, -, -, -, hd⟩ := spNodeBits_facts l r
    obtain ⟨e0, e1, e2, -⟩ := spNode_cells (ρ := ρ) (spNodeBits l r) hd
    have h := rowPrefix_shift (f := spNodeBits l r)
      (cells := cellsOf (spNodeBits l r) (spNodeMsgsW.map (Tm.eval ρ))) (imm := K.ofBits (nodeImm 0 b r))
      (t := .tree) (e := 0) (τ := T.val) (w := w) (l := L.val) (P := P) (y := b / 2 ^ (r + 1)) (z := r + 1)
      hk hsh (layer_lt L) hc.tree (by norm_num) (by rw [e0, e1]; exact hc.qp) (by rw [e2, hc.win0, Nat.add_zero])
      (by rw [e2, hc.win1]) (by rw [nodeImm_zero hr]; rfl) hy
      (by show 2 ^ (7 - r) * w + b / 2 ^ (r + 1) < 2 ^ 32; interval_cases r <;> omega) (by omega)
    have hidx : 2 ^ (nodeShift r).val * w + b / 2 ^ (r + 1) = lf.val / 2 ^ (r + 1) := by
      rw [hlf, node_index hr]; rfl
    rwa [hidx] at h
  have hO := htok
  simp only [spNodeState] at hO
  cases hl : (b / 2 ^ r % 2 == 0)
  · obtain ⟨-, -, -, hnr, -, -, hd⟩ := spNodeBits_facts false r
    rw [hl] at hO
    exact kwv_nodeR (by rw [hnr]; rfl) (hpre false) (spNode_cells (ρ := ρ) _ hd).2.2.2 _ hprev (sib r)
      (kOutOk_more (by flg) (by flg) (by flg) hO)
  · obtain ⟨-, -, hnl, -, -, -, hd⟩ := spNodeBits_facts true r
    rw [hl] at hO
    exact kwv_nodeL hnl (hpre true) (spNode_cells (ρ := ρ) _ hd).2.2.2 _ hprev (sib r)
      (kOutOk_more (by flg) (by flg) (by flg) hO)

/-- **Node `r + 1`'s row is exact** (`spNode_okV`). -/
theorem spNode_ok (hc : SpCells ρ P L T lf w) {b r : ℕ} (hb : b < 256) (hr : r < 8) (hlf : lf.val = 256 * w + b)
    {leaf : KeccakState} (sib : ℕ → Vector UInt8 18)
    (hprev : rd.TokenOf (ρ (.tk (r + 11))) (spNodeState P L T lf b leaf sib r))
    (htok : rd.TokenOf (ρ (.tk (r + 12))) (spNodeState P L T lf b leaf sib (r + 1))) :
    KOk rd ρ (spNode b (r + 1)) :=
  (spNode_okV hc hb hr hlf sib hprev htok).kOk

/-! ## The commands -/

/-- The layer's key: its leaf's prefix. -/
def spLeafPre (P : Sphincs.PublicParameter) (L : Sphincs.Layer) (T : Sphincs.TreeIndex)
    (lf : Sphincs.TreeLeafIndex) : List UInt8 :=
  spPrefix P (Sphincs.makeAddress L.val T.val .wotsPublicKey lf.val 0 0)

/-- The key's state after block `b`: the sponge over the leaf's prefix and the stream. -/
noncomputable def spLeafState (P : Sphincs.PublicParameter) (L : Sphincs.Layer) (T : Sphincs.TreeIndex)
    (lf : Sphincs.TreeLeafIndex) (ρ : XName → E) (b : ℕ) : KeccakState :=
  absorbChunks (b + 1) zeroState (leafMsg (spLeafPre P L T lf) ρ)

/-- **What `sp_layer`'s commands need** at the names' words `ρ`: the layer's cells, `c[0]` without a low limb
(the chains' stream writes read it), the token `.dt 2` naming `Sin`, the encoding's cells, each chain's tokens and
end from its hinted value, the key's tokens, the window's tokens from the hinted siblings. -/
structure SpLayerK (rd : Reader) (ρ : XName → E) (P : Sphincs.PublicParameter) (L : Sphincs.Layer)
    (T : Sphincs.TreeIndex) (lf : Sphincs.TreeLeafIndex) (w : ℕ) (Sin : KeccakState) (ctr : Vector UInt8 18)
    (vals sib : ℕ → Vector UInt8 18) : Prop where
  cells : SpCells ρ P L T lf w
  c0 : (ρ (.c 0)).limb 0 = 0
  leaf : lf.val = 256 * w + xWin ρ 0
  tokIn : rd.TokenOf (ρ (.dt 2)) Sin
  dig : ρ (.dig 0) = firstOutputCell (spEncState P L T lf Sin ctr) ∧
    ρ (.dig 1) = secondOutputCell true (spEncState P L T lf Sin ctr)
  chainTok : ∀ i < 72, ∀ k, xDigit ρ i + k < 2 →
    rd.TokenOf (ρ (.ctk (i / 4) (xArm ρ (i / 4)) (tokStart (xArm ρ (i / 4)) (i % 4) + 2 + k)))
      (kstate (spChainPre P L T lf i (xDigit ρ i + k)) (cval (spChainPre P L T lf i) (xDigit ρ i) (vals i).toList k))
  chainEnd : ∀ i < 72, xDigit ρ i < 3 → xEnd ρ i = kWalk (spChainPre P L T lf i) (xDigit ρ i) (vals i).toList
  leafTok : ∀ b < 10, rd.TokenOf (ρ (.tk (b + 2))) (spLeafState P L T lf ρ b)
  nodeTok : ∀ r < 8, rd.TokenOf (ρ (.tk (r + 12)))
    (spNodeState P L T lf (xWin ρ 0) (spLeafState P L T lf ρ 9) sib (r + 1))

variable {Sin : KeccakState} {ctr : Vector UInt8 18} {vals sib : ℕ → Vector UInt8 18}

/-- Node `r`'s state, which node `r + 1` continues: the key's last row's for `r = 0`. -/
theorem SpLayerK.prev (h : SpLayerK rd ρ P L T lf w Sin ctr vals sib) {r : ℕ} (hr : r < 8) :
    rd.TokenOf (ρ (.tk (r + 11))) (spNodeState P L T lf (xWin ρ 0) (spLeafState P L T lf ρ 9) sib r) := by
  rcases r with _ | r
  · exact h.leafTok 9 (by decide)
  · simpa [Nat.add_right_comm] using h.nodeTok r (by omega)

/-- **A digit group's `match` is exact.** -/
theorem spGroup_ok (h : SpLayerK rd ρ P L T lf w Sin ctr vals sib) {g : ℕ} (hg : g < 18) :
    COk rd ρ (.match_ (.v (.grp g)) ((List.range 256).map (lxGroup g))) :=
  lxGroup_ok (fun _ hi => h.cells.chainPre hi) h.c0 h.chainTok h.chainEnd hg

/-- **The window's `match` is exact.** -/
theorem spWindow_ok (h : SpLayerK rd ρ P L T lf w Sin ctr vals sib) :
    COk rd ρ (.match_ (.v (.win 0)) ((List.range 256).map spNodesArm)) := by
  simp only [COk]
  intro j hj hx c hc
  have hj' : j < 256 := by simpa using hj
  rw [getElem_map_range] at hc
  have hwin : xWin ρ 0 = j := logG_eq hj' (by norm_num) hx
  simp only [spNodesArm, unroll_def, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with ⟨z, hz, rfl⟩ | rfl
  · obtain ⟨hz1, hz9⟩ : 1 ≤ z ∧ z < 9 := by simpa using List.mem_range'_1.mp hz
    obtain ⟨r, rfl⟩ : ∃ r, z = r + 1 := ⟨z - 1, by omega⟩
    have hlf : lf.val = 256 * w + j := hwin ▸ h.leaf
    exact spNode_ok h.cells hj' (by omega) hlf sib (hwin ▸ h.prev (by omega)) (hwin ▸ h.nodeTok r (by omega))
  · trivial

/-- **`sp_layer`'s key commands are exact.** -/
theorem spLayer_cmds_ok (h : SpLayerK rd ρ P L T lf w Sin ctr vals sib) :
    ∀ c ∈ spLayerRef.body.filter cmdKey, COk rd ρ c := by
  rw [spLayerRef_key]
  intro c hc
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range'_1, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | ((⟨g, hg, rfl⟩ | hc) | rfl)
  · exact spEnc_ok h.cells h.tokIn ctr h.dig
  · exact spGroup_ok h (by omega)
  · have hm : ∀ tc arms, c ≠ .match_ tc arms := by
      intro tc arms he
      subst he
      simp [xLeaf_eq] at hc
    exact cOk_of_kOk hm (xLeaf_ok (length_spPrefix _ _) h.cells.leafPrefix h.leafTok c hc)
  · exact spWindow_ok h

theorem find_sp_layer_k : coreProgram.find? fn_idx% «sp_layer» = some fn% «sp_layer» :=
  coreProgram_find?_at (j := idx% «sp_layer») rfl

/-- `sp_layer`'s body is flat, with exactly its reference's thirty key statements. -/
theorem sl_flat : Fn.«sp_layer».core.body.all flatS = true ∧
    (Fn.«sp_layer».core.body.filter stmtKey).length = 30 := by
  decide +kernel

theorem spLayerRef_key_length : (spLayerRef.body.filter cmdKey).length = 30 := by
  rw [spLayerRef_key]; simp [xLeaf_length]

/-- **`sp_layer`'s `KECCAK`s are exact**: on a node whose path holds on a reader `rdm` of the memory,
whose names' words `slMap.rho σ` satisfy `SpLayerK` on the table of `rd`. -/
theorem sp_layer_keccakExact {rdm : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «sp_layer»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (h : SpLayerK rd (slMap.rho σ) P L T lf w Sin ctr vals sib) :
    KeccakExactAt coreProgram rd fn_idx% «sp_layer» σ := by
  refine keccakExactAt_of_walk find_sp_layer_k fun es' vs' hw' a ha => ?_
  rw [hw] at hw'
  cases hw'
  have hb := holdsList_of_ret hw hes False
  have hK0 : slMap.Known σ 0 :=
    ⟨fun _ _ => Map.rho_owner (m := slMap) sl_distinct σ, fun k hk => by simp at hk⟩
  obtain ⟨hK, -⟩ := Map.uses_fwd (m := slMap) sl_params.1 hK0
  have hb' : Stmt.HoldsList (fun _ _ _ => True) rdm σ (cutAt slCuts Fn.«sp_layer».core.body).flatten False
      fun _ => True := by
    rw [flatten_cutAt]; exact hb
  obtain ⟨a1, a2, hab, f⟩ := pieces_link slK0 _ _ sl_pieces hK hb'
  rw [flatten_cutAt] at hab f
  have h2 : a2.filter stmtKey = [] := by
    have hl := f.length_eq
    have e := congrArg (fun l => (l.filter stmtKey).length) hab
    simp only [List.filter_append, List.length_append] at e
    rw [sl_flat.2, hl, spLayerRef_key_length] at e
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hfl : (a1 ++ a2).all flatS = true := by rw [← hab]; exact sl_flat.1
  have hev : Ev.atom a ∈ outEvs (walk σ (a1 ++ a2)) := by
    rw [← hab, show Fn.«sp_layer».core.body = (fn% «sp_layer»).body from rfl, hw]
    exact ha
  exact keccakExact_of_walk_link f h2 hfl (spLayer_cmds_ok h) hev

end
end LeanVM.Guest.B1.Sig
