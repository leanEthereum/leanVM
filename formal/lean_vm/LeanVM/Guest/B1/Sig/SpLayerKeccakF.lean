/-
  LeanVM.Guest.B1.Sig.SpLayerKeccakF

  `sp_layer`'s free `KECCAK`s take, in order, the encoding counter's entry, each chain's value's whose digit is
  below `3`, and the window's siblings' (`KeccakExactAtF`).
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerKeccak
public import LeanVM.Guest.B1.Sig.XmssKeccakF
import LeanVM.Guest.B1.Sig.SpLayerLinks4
import LeanVM.Guest.B1.Common.Find

/-!
# `sp_layer`'s hinted values

`sp_layer`'s free `KECCAK`s are the encoding row (its counter, four bytes), the `start` row of each chain whose
digit is below `3` (its value), and the window's eight nodes (the siblings). Its key commands give them their
entries (`spLayer_cmds_okF`, `slEss`), flattened `slFe` (`slEss_flatten`): the entries its free atoms take in
event order (`sp_layer_keccakExactF`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak
open LeanVM.Prover.Exec (hintedValue)

@[expose] public section

variable {rd : Reader} {ρ : XName → E} {P : Sphincs.PublicParameter} {L : Sphincs.Layer}
  {T : Sphincs.TreeIndex} {lf : Sphincs.TreeLeafIndex} {w : ℕ} {Sin : KeccakState} {ctr : Vector UInt8 18}
  {vals sib : ℕ → Vector UInt8 18}

theorem spNodeBits_free (l : Bool) (r : ℕ) : (spNodeBits l r).free = true := by
  cases l <;> simp [spNodeBits, KeccakFlags.ofBits, KeccakFlagBits.valid, KeccakFlagBits.free]

theorem spNodeBits_enc (l : Bool) (r : ℕ) : (spNodeBits l r).enc = false := by
  cases l <;> simp [spNodeBits, KeccakFlags.ofBits, KeccakFlagBits.valid]

/-- **The window's `match` gives its eight nodes' siblings' entries**, at the arm its byte takes. -/
theorem spWindow_okF (h : SpLayerK rd ρ P L T lf w Sin ctr vals sib) {eS : ℕ → List E}
    (hsib : ∀ r < 8, hintedValue ((eS r).getD 0 0) ((eS r).getD 1 0) 18 = some (sib r)) :
    COkF rd ρ (.match_ (.v (.win 0)) ((List.range 256).map spNodesArm)) ((List.range 8).map eS) := by
  simp only [COkF]
  intro j hj hx
  have hj' : j < 256 := by simpa using hj
  have hwin : xWin ρ 0 = j := logG_eq hj' (by norm_num) hx
  rw [getElem_map_range]
  refine ⟨(List.range 8).map fun r => [eS r], ?_, (flatten_map_single eS _).symm⟩
  have hk : ∀ r, [spNode j (r + 1)].filter cmdKey = [spNode j (r + 1)] := fun r => by rw [spNode_eq]; rfl
  rw [spNodesArm, unroll_def, List.filter_append, List.filter_flatMap,
    show [Cmd.eq (.v (XName.his 2)) (kc j)].filter cmdKey = [] from rfl, List.append_nil,
    show 9 - 1 = 8 from rfl, List.range'_eq_map_range, List.flatMap_map]
  simp only [Nat.add_comm 1, hk, flatMap_single]
  refine forall₂_map fun r hr => ?_
  have hr8 := List.mem_range.mp hr
  have hlf : lf.val = 256 * w + j := hwin ▸ h.leaf
  have hn := spNode_okV h.cells hj' hr8 hlf sib (hwin ▸ h.prev hr8) (hwin ▸ h.nodeTok r hr8)
  rw [spNode_eq] at hn ⊢
  exact kOkF_of_v18 (spNodeBits_free _ _) (spNodeBits_enc _ _) (hsib r hr8) hn

/-- **The entries of `sp_layer`'s key commands**: the counter's `eC` for the encoding row, each group's chains',
none for the key's rows, the window's siblings'. -/
noncomputable def slEss (ρ : XName → E) (eC : List E) (eV eS : ℕ → List E) : List (List (List E)) :=
  [[eC]] ++ ((List.range' 0 18).map (gEnts ρ eV) ++ xLeaf.map (fun _ => []) ++ [(List.range 8).map eS])

/-- **The entries `sp_layer`'s free `KECCAK`s take**, in event order: the counter's `eC`, each chain's value's
whose digit is below `3`, the window's siblings'. -/
noncomputable def slFe (ρ : XName → E) (eC : List E) (eV eS : ℕ → List E) : List (List E) :=
  [eC] ++ (List.range 72).flatMap (fun i => if xDigit ρ i < 3 then [eV i] else []) ++ (List.range 8).map eS

theorem slEss_flatten (ρ : XName → E) (eC : List E) (eV eS : ℕ → List E) :
    (slEss ρ eC eV eS).flatten = slFe ρ eC eV eS := by
  have hg := flatMap_range_mul 4 (fun i => if xDigit ρ i < 3 then [eV i] else []) 18
  simp only [show (4 : ℕ) * 18 = 72 from rfl] at hg
  have hA : ((List.range' 0 18).map (gEnts ρ eV)).flatten =
      (List.range 72).flatMap fun i => if xDigit ρ i < 3 then [eV i] else [] := by
    rw [flatten_map_eq, ← List.range_eq_range', ← hg]
    rfl
  rw [slEss, slFe, List.flatten_append, List.flatten_append, List.flatten_append, flatten_map_nil, List.append_nil,
    hA]
  simp

/-- **`sp_layer`'s key commands give their entries**, at names satisfying `SpLayerK`, the entries' values its
counter, chain values and siblings. -/
theorem spLayer_cmds_okF (h : SpLayerK rd ρ P L T lf w Sin ctr vals sib) {eC : List E} {eV eS : ℕ → List E}
    (hC : hintedValue (eC.getD 0 0) (eC.getD 1 0) 4 = some ctr)
    (hV : ∀ i < 72, hintedValue ((eV i).getD 0 0) ((eV i).getD 1 0) 18 = some (vals i))
    (hsib : ∀ r < 8, hintedValue ((eS r).getD 0 0) ((eS r).getD 1 0) 18 = some (sib r)) :
    List.Forall₂ (COkF rd ρ) (spLayerRef.body.filter cmdKey) (slEss ρ eC eV eS) := by
  rw [spLayerRef_key, slEss, List.singleton_append]
  obtain ⟨-, -, -, he, -⟩ := spEncFlags_facts
  have hE : KOkF rd ρ spEncCmd [eC] := by
    rw [spEncCmd_eq]
    exact kOkF_of_v (by simp [KeccakFlagBits.free, he]) (by simp only [he, ↓reduceIte]; exact hC)
      (by rw [← spEncCmd_eq]; exact spEnc_okV h.cells h.tokIn ctr h.dig)
  refine .cons hE (List.rel_append (List.rel_append ?_ ?_) (.cons (spWindow_okF h hsib) .nil))
  · exact forall₂_map fun g hg => lxGroup_okF (fun _ hi => h.cells.chainPre hi) h.c0 h.chainTok h.chainEnd hV
      (by simpa using (List.mem_range'_1.mp hg).2)
  · refine List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun c hc => ?_)
    rw [xLeaf_eq] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact kOkF_nonfree (by decide)
    · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc
      exact kOkF_nonfree ((leafFlagsB_field b KeccakFlagBits.free).trans rfl)

/-- `sp_layer`'s body: its last statement its only `ret`, no `dispatch`. -/
theorem sl_shapeF : (Stmt.noRetList (Fn.«sp_layer».core.body.dropLast) &&
    Fn.«sp_layer».core.body.dropLast.all notDispatch &&
    ((Fn.«sp_layer».core.body.drop (Fn.«sp_layer».core.body.length - 1)).filter stmtKey).isEmpty) = true := by
  decide +kernel

/-- **`sp_layer`'s `KECCAK`s are exact, its free ones with the entries `slFe`**: on a node whose path holds on a
reader `rdm` of the memory, whose names' words satisfy `SpLayerK` on the table of `rd`, the entries' values its
counter, chain values and siblings. -/
theorem sp_layer_keccakExactF {rdm : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «sp_layer»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (h : SpLayerK rd (slMap.rho σ) P L T lf w Sin ctr vals sib) {eC : List E} {eV eS : ℕ → List E}
    (hC : hintedValue (eC.getD 0 0) (eC.getD 1 0) 4 = some ctr)
    (hV : ∀ i < 72, hintedValue ((eV i).getD 0 0) ((eV i).getD 1 0) 18 = some (vals i))
    (hsib : ∀ r < 8, hintedValue ((eS r).getD 0 0) ((eS r).getD 1 0) 18 = some (sib r)) :
    KeccakExactAtF coreProgram rd fn_idx% «sp_layer» σ (slFe (slMap.rho σ) eC eV eS) := by
  refine ⟨sp_layer_keccakExact hw hes h, ?_⟩
  have hev : (Memory.Tree.node fn_idx% «sp_layer» σ [] []).events coreProgram = es := by
    unfold Tree.events
    simp only [Tree.name, Tree.val, find_sp_layer_k, hw]
  rw [hev, ← slEss_flatten]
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
  have hkeys : Fn.«sp_layer».core.body.filter stmtKey = a1.filter stmtKey := by
    rw [hab, List.filter_append, h2, List.append_nil]
  have hS := sl_shapeF
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hS
  obtain ⟨⟨hnr, hnd⟩, hlast⟩ := hS
  have hsplit : Fn.«sp_layer».core.body = Fn.«sp_layer».core.body.dropLast ++
      Fn.«sp_layer».core.body.drop (Fn.«sp_layer».core.body.length - 1) := by
    rw [List.dropLast_eq_take, List.take_append_drop]
  have hfl := sl_flat.1
  rw [hsplit, List.all_append, Bool.and_eq_true] at hfl
  have hk1 : Fn.«sp_layer».core.body.dropLast.filter stmtKey = a1.filter stmtKey := by
    rw [← hkeys]
    conv_rhs => rw [hsplit]
    rw [List.filter_append, hlast, List.append_nil]
  rw [show (fn% «sp_layer»).body = Fn.«sp_layer».core.body from rfl, hsplit] at hw
  exact freeOk_of_walk hfl.1 hnd hnr hfl.2 hlast hw (hk1 ▸ f) (spLayer_cmds_okF h hC hV hsib)

end
end LeanVM.Guest.B1.Sig
