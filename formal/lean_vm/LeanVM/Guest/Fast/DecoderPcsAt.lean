/-
  LeanVM.Guest.Fast.DecoderPcsAt

  The decoders' positions are the `pcAt` of their tables' paths.
-/

module

public import LeanVM.Guest.Fast.DecoderPcs
public import LeanVM.Guest.Data.DecoderPcsW.All

/-!
# The decoders' positions, checked

`Data.xmssPaths` and `Data.sphincsPaths` name, entry by entry, the `KECCAK` atom of each position
(`scripts/decoder-pcs`). The generated windows (`Data/DecoderPcsW`) check each entry against its
function's body and code, and cover the tables (`Located.table_at`): each position is its path's
`pcAt` (`xmssPcs_at`, `sphincsPcs_at`). `xmssPathsA`, `sphincsPathsA`: the paths as
`Located.AtomPath`s.
-/

namespace LeanVM.Guest.Fast

open LeanVM.Guest.Located LeanVM.Guest.Data.DecoderPcsW

@[expose] public section

/-- A table's path as a `Located.AtomPath`. -/
def pathOf (q : Path4) : AtomPath := ⟨q.2.1, q.2.2.1, q.2.2.2⟩

/-- **leanXMSS's paths**, entry by entry, as `Located.AtomPath`s of `main_loop2`. -/
noncomputable def xmssPathsA : List (Option AtomPath) := Data.xmssPaths.map (Option.map pathOf)

/-- **leanSPHINCS's paths**, entry by entry, with their functions. -/
noncomputable def sphincsPathsA : List (Option (FnId × AtomPath)) :=
  Data.sphincsPaths.map (Option.map fun q ↦ (q.1, pathOf q))

/-- leanXMSS's paths in parts of  entries. -/
noncomputable def xmssPathsAParts : List (List (Option AtomPath)) := xmssPathsParts.map (List.map (Option.map pathOf))

/-- leanSPHINCS's paths in parts of  entries. -/
noncomputable def sphincsPathsAParts : List (List (Option (FnId × AtomPath))) :=
  sphincsPathsParts.map (List.map (Option.map fun q ↦ (q.1, pathOf q)))

theorem xmssPathsA_parts : xmssPathsA = xmssPathsAParts.flatten := by
  rw [xmssPathsA, xmssPathsAParts, xmssPaths_parts, List.map_flatten]

theorem sphincsPathsA_parts : sphincsPathsA = sphincsPathsAParts.flatten := by
  rw [sphincsPathsA, sphincsPathsAParts, sphincsPaths_parts, List.map_flatten]

theorem partsOk_map {α β : Type} (f : α → β) (C : ℕ) :
    ∀ L : List (List α), partsOk C (L.map (List.map f)) = partsOk C L
  | [] => rfl
  | [c] => by simp only [List.map_cons, List.map_nil, partsOk, CoreMode.lenK_eq, List.length_map]
  | c :: d :: L => by
    have ih := partsOk_map f C (d :: L)
    simp only [List.map_cons] at ih ⊢
    simp only [partsOk, CoreMode.lenK_eq, List.length_map, ih]

theorem xmssPathsA_partsOk : partsOk 512 xmssPathsAParts = true := by
  rw [xmssPathsAParts, partsOk_map]
  exact (partsOk_of_cover xmss_cover).2

theorem sphincsPathsA_partsOk : partsOk 512 sphincsPathsAParts = true := by
  rw [sphincsPathsAParts, partsOk_map]
  exact (partsOk_of_cover sphincs_cover).2

theorem getD_toArray (l : List ℕ) (i : ℕ) : l.toArray.getD i 0 = l.getD i 0 := by
  simp only [Array.getD, List.size_toArray, List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_eq_getElem ‹_›]; rfl
  · rw [List.getElem?_eq_none (by omega)]; rfl

/-- **Each leanXMSS position is its path's `pcAt`**, a `KECCAK` atom of `main_loop2`. -/
theorem xmssPcs_at {i f t a j : ℕ} (hi : Data.xmssPaths[i]? = some (some (f, t, a, j))) :
    f = fn_idx% «main_loop2» ∧
      (∃ msgs tok outs imm flags, atomAt f ⟨t, a, j⟩ = some (.keccak msgs tok outs imm flags)) ∧
      xmssPcs.getD i 0 = pcAt f ⟨t, a, j⟩ := by
  rw [xmssPaths_parts] at hi
  obtain ⟨⟨F, hF, hf⟩, hat, hpc⟩ :=
    table_at xmss_wins xmss_cover (fun F hF ↦ fns_link F (List.mem_append_left _ hF)) hi
  simp only [xmssFns, List.mem_singleton] at hF
  subst hF
  refine ⟨by rw [← hf]; rfl, hat, ?_⟩
  rw [xmssPcs, Data.xmssPcs, getD_toArray, xmssPcs_parts]
  exact hpc

/-- **Each leanSPHINCS position is its path's `pcAt`**, a `KECCAK` atom of `main_loop3` or `sp_layer`. -/
theorem sphincsPcs_at {i f t a j : ℕ} (hi : Data.sphincsPaths[i]? = some (some (f, t, a, j))) :
    (f = fn_idx% «main_loop3» ∨ f = fn_idx% «sp_layer») ∧
      (∃ msgs tok outs imm flags, atomAt f ⟨t, a, j⟩ = some (.keccak msgs tok outs imm flags)) ∧
      sphincsPcs.getD i 0 = pcAt f ⟨t, a, j⟩ := by
  rw [sphincsPaths_parts] at hi
  obtain ⟨⟨F, hF, hf⟩, hat, hpc⟩ :=
    table_at sphincs_wins sphincs_cover (fun F hF ↦ fns_link F (List.mem_append_right _ hF)) hi
  simp only [sphincsFns, List.mem_cons, List.not_mem_nil, or_false] at hF
  refine ⟨?_, hat, ?_⟩
  · rcases hF with rfl | rfl
    · exact Or.inl (by rw [← hf]; rfl)
    · exact Or.inr (by rw [← hf]; rfl)
  · rw [sphincsPcs, Data.sphincsPcs, getD_toArray, sphincsPcs_parts]
    exact hpc

/-- **Each leanXMSS position is its path's `pcAt` in `main_loop2`.** -/
theorem xmssPcs_atA (i : ℕ) (p : AtomPath) (h : xmssPathsA[i]? = some (some p)) :
    xmssPcs.getD i 0 = pcAt fn_idx% «main_loop2» p := by
  simp only [xmssPathsA, List.getElem?_map] at h
  rcases hq : Data.xmssPaths[i]? with _ | (_ | ⟨f, t, a, j⟩)
  · rw [hq] at h; cases h
  · rw [hq] at h; cases h
  · rw [hq] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨hf, -, hpc⟩ := xmssPcs_at hq
    rw [hpc, hf]
    rfl

/-- **Each leanSPHINCS position is its path's `pcAt`.** -/
theorem sphincsPcs_atA (i : ℕ) (f : FnId) (p : AtomPath) (h : sphincsPathsA[i]? = some (some (f, p))) :
    sphincsPcs.getD i 0 = pcAt f p := by
  simp only [sphincsPathsA, List.getElem?_map] at h
  rcases hq : Data.sphincsPaths[i]? with _ | (_ | ⟨f', t, a, j⟩)
  · rw [hq] at h; cases h
  · rw [hq] at h; cases h
  · rw [hq] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact (sphincsPcs_at hq).2.2

end

end LeanVM.Guest.Fast
