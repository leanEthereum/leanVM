/-
  LeanVM.Guest.Memory.RetokPlainApart

  A placed node's own data and its callees' data off their token cells are off the node's token cells.
-/

module

public import LeanVM.Guest.Memory.RetokPlainWin

/-!
# Data off a node's token cells

On a node placed within a window shorter than the order of `g`, loading no token itself, its callees covered:
`node_tok_win`: each token cell of the node is a callee's, in its region; `ownData_not_tok_win`: no own data cell of
the node is a token cell of it; `kidData_not_tok_win`: no data cell of a callee off the callee's token cells is one.
`Tree.PlainIn.reindex`: reads in `Q` are reads in `Q'` when each word of `Q` has the address of one of `Q'`.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

variable {P : Core.Program} {tk : FnId → V → Bool} {fs : FnId → ℕ} {cert : FnId → V → ℕ} {rd : Reader}

/-- **Reads in `Q` are reads in `Q'`** when each word of `Q` has the address of one of `Q'`. -/
theorem Tree.PlainIn.reindex {t : Tree} {Q Q' : ℕ → Prop} (h : t.PlainIn P tk Q)
    (hQ : ∀ i, Q i → ∃ j, addressOfIndex i = addressOfIndex j ∧ Q' j) : t.PlainIn P tk Q' := by
  intro A hA
  rcases h A hA with ⟨i, rfl, hi⟩ | hd
  · obtain ⟨j, hj, hj'⟩ := hQ i hi
    exact Or.inl ⟨j, hj, hj'⟩
  · exact Or.inr hd

section Node

variable {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {p : ℕ × ℕ} {args rets : List E} {a : ℕ}
  (hv : (Tree.node f σ bufs kids).Valid P rd args rets) (hb : (Tree.node f σ bufs kids).BufsOk P)
  (hp : (Tree.node f σ bufs kids).Placed P fs cert p)
  (hpb : p.1 + (Tree.node f σ bufs kids).block fs P.loop ≤ p.2)
  (htot : (Tree.node f σ bufs kids).total fs ≤ 2 ^ 64 - 1 + (Tree.node f σ bufs kids).block fs P.loop)
  (hW : ∀ i, InReg ((Tree.node f σ bufs kids).sz fs P.loop) p i → a ≤ i ∧ i < a + (2 ^ 64 - 1))
  (hfit : (Tree.node f σ bufs kids).Every (RunsFitAt P fs cert))
  (hn : ∀ e ∈ (Tree.node f σ bufs kids).events P, NoTokLoad (tk f) e)
  (hkc : ∀ k ∈ kids, k.TokCover P tk)
include hv hb hp hpb htot hW hfit hn hkc

/-- **A placed node's own data and its callees' data off their token cells are off its token cells.** -/
theorem node_tok_win :
    (∀ i, ownData cert p.1 p.2 f bufs ((Tree.node f σ bufs kids).events P) i →
      (true, addressOfIndex i) ∉ (Tree.node f σ bufs kids).accs P tk) ∧
    ∀ k ∈ kids, ∀ A, k.DataAddrs P A → (true, A) ∉ k.accs P tk → (true, A) ∉ (Tree.node f σ bufs kids).accs P tk := by
  have hacc := accs_noLoad hv hn
  have hkv : Tree.KidsValid P rd σ (calls ((Tree.node f σ bufs kids).events P)) kids := by
    obtain ⟨fn, hf, -, es, vs, hw, -, -, hk⟩ := hv
    rw [events_node hf hw]; exact hk
  have hp' := hp
  rw [placed_node] at hp'
  have hb' := hb
  rw [Tree.BufsOk] at hb'
  have hfit' := hfit
  rw [Tree.every_node] at hfit'
  set ps := kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop)) with hps
  have hlen : ps.length = kids.length := by rw [hps, length_kidPos, List.length_map]
  have hpb' : p.1 + nodeBlock fs P.loop f (kids.map (Tree.sz fs P.loop)) ≤ p.2 := by
    rw [← block_node]; exact hpb
  have hplace : ∀ x ∈ kids.zip ps, x.1.Placed P fs cert x.2 ∧ x.1.BufsOk P ∧
      x.2.1 + x.1.block fs P.loop ≤ x.2.2 ∧ x.1.total fs ≤ 2 ^ 64 - 1 + x.1.block fs P.loop ∧
      ∀ i, InReg (x.1.sz fs P.loop) x.2 i → InReg ((Tree.node f σ bufs kids).sz fs P.loop) p i ∧
        ¬ (p.1 ≤ i ∧ i < p.1 + fs f) ∧ ¬ (p.2 ≤ i ∧ i < p.2 + bufs.sum) := by
    intro x hx
    have hxz : (x.1.sz fs P.loop, x.2) ∈ (kids.map (Tree.sz fs P.loop)).zip ps := by
      rw [List.zip_map_left]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨h1, hreg⟩ := kidPos_regions (bufs := bufs) (p := p) (sz_le (fs := fs) (lp := P.loop) kids) hpb' _ hxz
    refine ⟨placedKids_zip hp'.2 x hx, bufsOkKids_mem hb'.2 x.1 (List.of_mem_zip hx).1, h1,
      (kid_win_of hpb htot (k := x.1) (q := x.2) hx).2, fun i hi => ?_⟩
    rw [sz_node]
    exact hreg i hi
  let S : Tree × (ℕ × ℕ) → K → Prop := fun x A => ∃ i, A = addressOfIndex i ∧ InReg (x.1.sz fs P.loop) x.2 i
  have hwin : ∀ x ∈ kids.zip ps, ∀ i, InReg (x.1.sz fs P.loop) x.2 i → a ≤ i ∧ i < a + (2 ^ 64 - 1) :=
    fun x hx i hi => hW i ((hplace x hx).2.2.2.2 i hi).1
  have hapart : (kids.zip ps).Pairwise fun x y => ∀ A, S x A → S y A → False := by
    have hpw := kidPos_pairwise (bufs := bufs) (p := p) (sz_le (fs := fs) (lp := P.loop) kids) hpb'
    rw [← hps, List.zip_map_left, List.pairwise_map] at hpw
    refine hpw.imp_of_mem fun {x y} hx hy hd A ⟨i, hi, hix⟩ ⟨j, hj, hjy⟩ => ?_
    have : i = j := gpow_eq_win (hi.symm.trans hj) (hwin x hx i hix) (hwin y hy j hjy)
    subst this
    exact hd i hix hjy
  have hpos : ∀ k ∈ kids, ∃ q, (k, q) ∈ kids.zip ps := fun k hk => exists_zip_of_mem (by omega) hk
  -- a token cell of the node is a callee's, in its cells
  have htok : ∀ A, (true, A) ∈ (Tree.node f σ bufs kids).accs P tk →
      ∃ x ∈ kids.zip ps, (true, A) ∈ x.1.accs P tk ∧ S x A := by
    intro A hA
    rw [hacc] at hA
    obtain ⟨l, hl, hAl⟩ := List.mem_flatten.mp hA
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
    obtain ⟨q, hx⟩ := hpos k hk
    obtain ⟨hkp, hkb, hkpb, hktot, -⟩ := hplace _ hx
    rcases kidsValid_mem hkv hk with ⟨a', r, hkv'⟩ | ⟨g, σ', rfl⟩
    · have hown' := (tokOwn_of_cover_win k q hkv' hkb hkp hkpb hktot (hkc _ hk)).1 _ hAl
      obtain ⟨i, hi, h1, h2⟩ := bufAddrs_reg k q hkp hkb _ hown'
      exact ⟨(k, q), hx, hAl, i, hi, Or.inr ⟨h1, by simpa only [Tree.sz] using h2⟩⟩
    · rw [accs_phantom] at hAl; exact (List.not_mem_nil hAl).elim
  refine ⟨fun i hi hT => ?_, fun k hk A hd hnt hT => ?_⟩
  · obtain ⟨x, hx, -, j, hj, hjx⟩ := htok _ hT
    have hown' := ownData_own (fs := fs) (fun p' r rs he => hfit'.1 p' r rs he) hi
    have hlb := lastBlock_le_sum _ (sz_le (fs := fs) (lp := P.loop) kids)
    rw [sum_map_sz] at hlb
    have hin : InReg ((Tree.node f σ bufs kids).sz fs P.loop) p i := by
      rw [sz_node]
      unfold InReg nodeBlock
      have hX : (if P.loop f = true then lastBlock (kids.map (Tree.sz fs P.loop)) else 0) ≤
          Tree.totalKids fs kids := by
        split <;> omega
      generalize (if P.loop f = true then lastBlock (kids.map (Tree.sz fs P.loop)) else 0) = X at hX ⊢
      rw [sum_map_sz]
      omega
    have : i = j := gpow_eq_win hj (hW i hin) (hwin x hx j hjx)
    subst this
    obtain ⟨-, hf1, hf2⟩ := (hplace x hx).2.2.2.2 i hjx
    rcases hown' with h | h
    · exact hf1 h
    · exact hf2 h
  · obtain ⟨q, hx⟩ := hpos k hk
    obtain ⟨hkp, hkb, hkpb, -, -⟩ := hplace _ hx
    obtain ⟨i, rfl, hi⟩ := dataAddrs_reg hkp hkb hkpb (Tree.everyKids_mem hfit'.2 k hk) hd
    obtain ⟨y, hy, hyT, hyS⟩ := htok _ hT
    have hxy := eq_of_pairwise_apart hapart hx hy _ ⟨i, rfl, hi⟩ hyS
    subst hxy
    exact hnt hyT

end Node

end
end LeanVM.Guest.Memory
