/-
  LeanVM.Guest.B1.Opening.Level0KNode

  `level0_row`'s and `level0_rows`' nodes at every re-choice of their tokens and temporaries (`KNode`).
-/

module

public import LeanVM.Guest.B1.Opening.Level0Keccak
public import LeanVM.Guest.CoreMode.Fam.RefKSpecFree

/-!
# The level-0 rows, `KNode`

A row's leaf hash chains its blocks by tokens: the decoration (`l0Sp`) gives the chain's token `kL + k + 2` the state
after `k + 1` blocks of the row's cells. Its `KECCAK`s read, besides the tokens, the row's hinted words and the leaf
digest (`L0D`), data values a re-choice keeps (`L0Keep`): `level0_row_knode`, `level0_rows_knode`. Each token is
named by an atom of the body's leading run (`l0_toks`), so on every path.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-- A row's leaf chain's states, the row `R`'s chain from `kL`: token `kL + k + 2` the state after `k + 1` blocks. -/
noncomputable def l0ChainSt (R : List K) (kL : ℕ) (v : V) : KeccakState :=
  leafState 32 (l0Cells R) (v.idx - kL - 1)

/-- A row's data: its hinted words the row `R`, its leaf digest's cells `R`'s digest. -/
def L0D (z b kL : ℕ) (R : List K) (σ : Val) : Prop :=
  l0Row z b σ = R ∧ (σ (.n (l0Dig kL)), σ (.n (l0Dig kL + 1))) = digestHalves (merkleLeafDigest R)

/-- The values a row's data read: its hinted words and its digest's cells, neither tokens nor temporaries. -/
def L0Keep (tk : FnId → V → Bool) (f : FnId) (z b kL : ℕ) : Prop :=
  ∀ v, ((∃ j < l0N z, v = .n (b + j)) ∨ v = .n (l0Dig kL) ∨ v = .n (l0Dig kL + 1)) →
    tk f v = false ∧ v ∉ coreProgram.temps f

/-- A row's chain's tokens are tokens. -/
def L0Toks (tk : FnId → V → Bool) (f : FnId) (kL : ℕ) : Prop :=
  ∀ k, k + 1 < l0Oq.B → tk f (.n (kL + k + 2)) = true

/-- Each chain token of the rows is named by an atom of the body's leading run. -/
theorem l0_toks : (List.range 32).all (fun z ↦ (List.range (l0Oq.B - 1)).all fun k ↦
    (leadAtoms (l0RowT z)).any (fun a ↦ (atomUses a).contains (.n (l0K1 z 2 + k + 2))) &&
    (leadAtoms (l0RowsT z)).any (fun a ↦ (atomUses a).contains (.n (l0K1 z 3 + k + 2))) &&
    (leadAtoms (l0RowsT z)).any (fun a ↦ (atomUses a).contains (.n (l0K1 z (l0B1 z) + k + 2)))) = true := by
  decide +kernel

theorem l0_not_free : ∀ z < 32, level0RowFns.getD z 1 ∉ freeFns ∧ level0RowsFns.getD z 1 ∉ freeFns := by
  decide +kernel

theorem l0Row_congr {z b : ℕ} {σ σ' : Val} (h : ∀ j < l0N z, σ' (.n (b + j)) = σ (.n (b + j))) :
    l0Row z b σ' = l0Row z b σ := by
  simp only [l0Row]
  congr 1
  exact List.map_congr_left fun j hj => by rw [h j (List.mem_range.mp hj)]

theorem l0D_congr {tk : FnId → V → Bool} {f : FnId} {z b kL : ℕ} {R : List K} {σ σ' : Val}
    (hK : L0Keep tk f z b kL) (hσ : ∀ v, tk f v = false → v ∉ coreProgram.temps f → σ' v = σ v) :
    L0D z b kL R σ → L0D z b kL R σ' := by
  have hr := l0Row_congr fun j hj => hσ _ (hK _ (.inl ⟨j, hj, rfl⟩)).1 (hK _ (.inl ⟨j, hj, rfl⟩)).2
  rintro ⟨h1, h2⟩
  refine ⟨hr.trans h1, ?_⟩
  rw [hσ _ (hK _ (.inr (.inl rfl))).1 (hK _ (.inr (.inl rfl))).2,
    hσ _ (hK _ (.inr (.inr rfl))).1 (hK _ (.inr (.inr rfl))).2]
  exact h2

theorem l0ChainSt_tok (R : List K) (kL k : ℕ) :
    l0ChainSt R kL (.n (kL + k + 2)) = leafState 32 (l0Cells R) (k + 1) := by
  have e : (V.n (kL + k + 2)).idx = kL + k + 2 := rfl
  rw [l0ChainSt, e]
  congr 1
  omega

/-- A chain token of a body's leading run, named on a path that returns. -/
theorem l0_named {f : FnId} {fn : Fn} {body : List Stmt} (hb : fn.body = body) {tk : FnId → V → Bool}
    {sp : V → KeccakState} {rd : Reader} {σ' : Val} {es : List Ev} {vs : List V}
    (hw : walk σ' fn.body = .ret es vs)
    (hnm : ∀ p, tk f p = true → (p ∈ fn.params ∨ ∃ e ∈ es, p ∈ e.uses) → rd.TokenOf (σ' p) (sp p))
    {v : V}
    (hv : tk f v = true) (hl : (leadAtoms body).any (fun a ↦ (atomUses a).contains v) = true) :
    rd.TokenOf (σ' v) (sp v) := by
  obtain ⟨a, ha, hu⟩ := List.any_eq_true.mp hl
  have hm := leadAtoms_mem (σ := σ') (ss := fn.body) (by rw [hw]; simp) a (hb ▸ ha)
  rw [hw] at hm
  exact hnm v hv (Or.inr ⟨_, hm, List.contains_iff_mem.mp hu⟩)

/-- **`level0_row` is `KNode`** on its row `R`'s chain's states, its hinted words `R`, its leaf digest `R`'s. -/
theorem level0_row_knode {z : ℕ} (hz : z < 32) {tk : FnId → V → Bool} {σ : Val} {R : List K}
    (hK : L0Keep tk (level0RowFns.getD z 1) z 2 (l0K1 z 2)) (ht : L0Toks tk (level0RowFns.getD z 1) (l0K1 z 2))
    (hD : L0D z 2 (l0K1 z 2) R σ) :
    KNode coreProgram tk (level0RowFns.getD z 1) σ (l0ChainSt R (l0K1 z 2)) [] := by
  obtain ⟨fr, -, hfr, -, hb, -⟩ := l0Fns_all z hz
  refine KNode.of_exactAt (l0_not_free z hz).1 (L0D z 2 (l0K1 z 2) R) hD (fun σ' hσ hd => l0D_congr hK hσ hd)
    fun σ' rdm rd fn es vs hf hw hes hd hnm => ?_
  rw [hfr] at hf
  cases hf
  obtain ⟨hR, hdig⟩ := hd
  refine level0_row_keccakExact hz hfr hw hes (fun k hk => ?_) (by rw [hR]; exact hdig)
  have hl := List.all_eq_true.mp (List.all_eq_true.mp l0_toks z (List.mem_range.mpr hz)) k
    (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true] at hl
  have h := l0_named hb hw hnm (ht k hk) hl.1.1
  rwa [l0ChainSt_tok, ← hR] at h

/-- `level0_rows`' decoration: its first row `R0`'s chain below the second's, the second row `R1`'s from it. -/
noncomputable def l0RowsSt (z : ℕ) (R0 R1 : List K) (v : V) : KeccakState :=
  if v.idx < l0K1 z (l0B1 z) then l0ChainSt R0 (l0K1 z 3) v else l0ChainSt R1 (l0K1 z (l0B1 z)) v

/-- **`level0_rows` is `KNode`** on its rows' chains' states, its hinted words `R0`, `R1`, its leaf digests
theirs. -/
theorem level0_rows_knode {z : ℕ} (hz : z < 32) {tk : FnId → V → Bool} {σ : Val} {R0 R1 : List K}
    (hK0 : L0Keep tk (level0RowsFns.getD z 1) z 3 (l0K1 z 3))
    (hK1 : L0Keep tk (level0RowsFns.getD z 1) z (l0B1 z) (l0K1 z (l0B1 z)))
    (ht0 : L0Toks tk (level0RowsFns.getD z 1) (l0K1 z 3))
    (ht1 : L0Toks tk (level0RowsFns.getD z 1) (l0K1 z (l0B1 z)))
    (hD0 : L0D z 3 (l0K1 z 3) R0 σ) (hD1 : L0D z (l0B1 z) (l0K1 z (l0B1 z)) R1 σ) :
    KNode coreProgram tk (level0RowsFns.getD z 1) σ (l0RowsSt z R0 R1) [] := by
  obtain ⟨-, frs, -, -, -, hfr, -, hb⟩ := l0Fns_all z hz
  refine KNode.of_exactAt (l0_not_free z hz).2 (fun σ => L0D z 3 (l0K1 z 3) R0 σ ∧
      L0D z (l0B1 z) (l0K1 z (l0B1 z)) R1 σ) ⟨hD0, hD1⟩
    (fun σ' hσ hd => ⟨l0D_congr hK0 hσ hd.1, l0D_congr hK1 hσ hd.2⟩)
    fun σ' rdm rd fn es vs hf hw hes hd hnm => ?_
  rw [hfr] at hf
  cases hf
  obtain ⟨⟨hR0, hdig0⟩, hR1, hdig1⟩ := hd
  have hl : ∀ k, k + 1 < l0Oq.B → _ := fun k hk => by
    have := List.all_eq_true.mp (List.all_eq_true.mp l0_toks z (List.mem_range.mpr hz)) k
      (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true] at this
    exact this
  have hlt : ∀ k, k + 1 < l0Oq.B → l0K1 z 3 + k + 2 < l0K1 z (l0B1 z) := fun k hk => by
    have h1 : l0B1 z ≤ l0K1 z (l0B1 z) := by unfold l0K1 l0Q l0P; omega
    have h2 : l0B1 z = l0K1 z 3 + l0Oq.chainLen := rfl
    have h3 : l0Oq.chainLen = l0Oq.B + 1 + l0Oq.lastN + 2 := rfl
    omega
  refine level0_rows_keccakExact hz hfr hw hes (fun k hk => ?_) (by rw [hR0]; exact hdig0) (fun k hk => ?_)
    (by rw [hR1]; exact hdig1)
  · have h := l0_named hb hw hnm (ht0 k hk) (hl k hk).1.2
    have e : (V.n (l0K1 z 3 + k + 2)).idx = l0K1 z 3 + k + 2 := rfl
    rwa [l0RowsSt, e, ite_eq_left (hlt k hk), l0ChainSt_tok, ← hR0] at h
  · have h := l0_named hb hw hnm (ht1 k hk) (hl k hk).2
    have e : (V.n (l0K1 z (l0B1 z) + k + 2)).idx = l0K1 z (l0B1 z) + k + 2 := rfl
    rwa [l0RowsSt, e, ite_eq_right (by omega), l0ChainSt_tok, ← hR1] at h

end
end LeanVM.Guest.B1
