/-
  LeanVM.Guest.Memory.RetokPlainWin

  `plainIn_node` at any frame pointer: the node's region within a window shorter than the order of `g`.
-/

module

public import LeanVM.Guest.Memory.RetokPlain
public import LeanVM.Guest.Memory.RetokWin
import LeanVM.Guest.Memory.Alloc
import LeanVM.Parameters.Generator

/-!
# Plain reads at any frame pointer

`plainIn_node` asks the node's words to lie below the order of `g` (`p.2 + total ≤ 2^64 - 1 + block`).
`plainIn_node_win` asks instead every word of the node's region to lie in a window `[a, a + 2^64 - 1)` and its words
past its block to be at most that order: powers of `g` in the window are distinct (`gpow_eq_win`), and the callees'
regions are within the node's. `inReg_win`: a tree placed at `(fp, fp + block)` with at most `2^64 - 1` words has its
region in the window from `fp`. `kid_win_of`: a callee's words past its block are at most the order of `g` when its
caller's are.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

variable {P : Core.Program} {tk : FnId → V → Bool} {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **A callee's words past its block are at most the order of `g`** when its caller's are. -/
theorem kid_win_of {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {p : ℕ × ℕ}
    (hpb : p.1 + (Tree.node f σ bufs kids).block fs P.loop ≤ p.2)
    (htot : (Tree.node f σ bufs kids).total fs ≤ 2 ^ 64 - 1 + (Tree.node f σ bufs kids).block fs P.loop)
    {k : Tree} {q : ℕ × ℕ} (hx : (k, q) ∈ kids.zip (kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop)))) :
    q.1 + k.block fs P.loop ≤ q.2 ∧ k.total fs ≤ 2 ^ 64 - 1 + k.block fs P.loop := by
  rw [block_node] at hpb
  have hxz : (k.sz fs P.loop, q) ∈ (kids.map (Tree.sz fs P.loop)).zip
      (kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop))) := by
    rw [List.zip_map_left]; exact List.mem_map.mpr ⟨_, hx, rfl⟩
  have h1 : q.1 + k.block fs P.loop ≤ q.2 :=
    (kidPos_regions (bufs := bufs) (p := p) (sz_le (fs := fs) (lp := P.loop) kids) hpb _ hxz).1
  obtain ⟨c1, c2⟩ := kidPos_cursor (sz_le (fs := fs) (lp := P.loop) kids) _ hxz
  have c2' : q.2 + k.total fs + (if P.loop f = true then lastBlock (kids.map (Tree.sz fs P.loop)) else 0) ≤
      p.2 + bufs.sum + Tree.totalKids fs kids + k.block fs P.loop := by
    have := c2; rw [sum_map_sz] at this; exact this
  have htot' : fs f + Tree.totalKids fs kids + bufs.sum ≤ 2 ^ 64 - 1 +
      (fs f + if P.loop f = true then lastBlock (kids.map (Tree.sz fs P.loop)) else 0) := by
    rw [total_node, block_node, nodeBlock] at htot; exact htot
  have c1' : p.2 + bufs.sum ≤ q.2 := c1
  refine ⟨h1, ?_⟩
  clear htot c1 c2
  generalize (2 : ℕ) ^ 64 - 1 = B at htot' ⊢
  omega

/-- **A tree placed at `(fp, fp + block)` with at most `2^64 - 1` words** has its region in the window from `fp`. -/
theorem inReg_win {t : Tree} {fp : ℕ} (htot : t.total fs ≤ 2 ^ 64 - 1) {i : ℕ}
    (h : InReg (t.sz fs P.loop) (fp, fp + t.block fs P.loop) i) : fp ≤ i ∧ i < fp + (2 ^ 64 - 1) := by
  have := block_le_total (fs := fs) (lp := P.loop) t
  simp only [InReg, Tree.sz] at h
  generalize (2 : ℕ) ^ 64 - 1 = B at htot ⊢
  omega

/-- **A callee of a placed node**, its words past its block at most the order of `g`: placed, its region within the
node's, its own words past its block at most that order. -/
theorem kid_place_win {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {p : ℕ × ℕ}
    (hp : (Tree.node f σ bufs kids).Placed P fs cert p) (hb : (Tree.node f σ bufs kids).BufsOk P)
    (hpb : p.1 + (Tree.node f σ bufs kids).block fs P.loop ≤ p.2)
    (htot : (Tree.node f σ bufs kids).total fs ≤ 2 ^ 64 - 1 + (Tree.node f σ bufs kids).block fs P.loop)
    {k : Tree} (hk : k ∈ kids) :
    ∃ q, (k, q) ∈ kids.zip (kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop))) ∧ k.Placed P fs cert q ∧
      k.BufsOk P ∧ q.1 + k.block fs P.loop ≤ q.2 ∧ k.total fs ≤ 2 ^ 64 - 1 + k.block fs P.loop ∧
      ∀ i, InReg (k.sz fs P.loop) q i → InReg ((Tree.node f σ bufs kids).sz fs P.loop) p i := by
  have hl : (kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop))).length = kids.length := by
    rw [length_kidPos, List.length_map]
  obtain ⟨q, hx⟩ := exists_zip_of_mem (l2 := kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop))) (by omega) hk
  have hp' := placed_node.mp hp
  have hb' := hb
  rw [Tree.BufsOk] at hb'
  have hxz : (k.sz fs P.loop, q) ∈ (kids.map (Tree.sz fs P.loop)).zip
      (kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop))) := by
    rw [List.zip_map_left]; exact List.mem_map.mpr ⟨_, hx, rfl⟩
  have hpb' : p.1 + nodeBlock fs P.loop f (kids.map (Tree.sz fs P.loop)) ≤ p.2 := by
    rw [← block_node]; exact hpb
  obtain ⟨-, hreg⟩ := kidPos_regions (bufs := bufs) (p := p) (sz_le (fs := fs) (lp := P.loop) kids) hpb' _ hxz
  obtain ⟨h1, h2⟩ := kid_win_of hpb htot hx
  refine ⟨q, hx, placedKids_zip hp'.2 _ hx, bufsOkKids_mem hb'.2 k hk, h1, h2, fun i hi => ?_⟩
  rw [sz_node]
  exact (hreg i hi).1

/-- **Reads at a node loading no token, at any frame pointer**: `plainIn_node` with the node's region in a window
`[a, a + 2^64 - 1)` and its words past its block at most the order of `g`. -/
theorem plainIn_node_win {rd : Reader} {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {p : ℕ × ℕ}
    {args rets : List E} {R C : ℕ → Prop} {a : ℕ}
    (hv : (Tree.node f σ bufs kids).Valid P rd args rets) (hb : (Tree.node f σ bufs kids).BufsOk P)
    (hp : (Tree.node f σ bufs kids).Placed P fs cert p)
    (hpb : p.1 + (Tree.node f σ bufs kids).block fs P.loop ≤ p.2)
    (htot : (Tree.node f σ bufs kids).total fs ≤ 2 ^ 64 - 1 + (Tree.node f σ bufs kids).block fs P.loop)
    (hW : ∀ i, InReg ((Tree.node f σ bufs kids).sz fs P.loop) p i → a ≤ i ∧ i < a + (2 ^ 64 - 1))
    (hfit : (Tree.node f σ bufs kids).Every (RunsFitAt P fs cert))
    (hn : ∀ e ∈ (Tree.node f σ bufs kids).events P, NoTokLoad (tk f) e)
    (hkc : ∀ k ∈ kids, k.TokCover P tk)
    (hC : ∀ i, C i → (Tree.node f σ bufs kids).DataAddrs P (addressOfIndex i) ∧
      (true, addressOfIndex i) ∉ (Tree.node f σ bufs kids).accs P tk)
    (hown : ∀ e ∈ (Tree.node f σ bufs kids).events P, ∀ A ∈ e.plainAddrs (tk f) σ, ∃ i, A = addressOfIndex i ∧
      (R i ∨ C i ∨ ownData cert p.1 p.2 f bufs ((Tree.node f σ bufs kids).events P) i))
    (hkids : ∀ k q, (k, q) ∈ kids.zip (kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop))) →
      k.Placed P fs cert q → k.BufsOk P → q.1 + k.block fs P.loop ≤ q.2 →
      k.total fs ≤ 2 ^ 64 - 1 + k.block fs P.loop → (∀ i, InReg (k.sz fs P.loop) q i → a ≤ i ∧ i < a + (2 ^ 64 - 1)) →
      ∃ Q : ℕ → Prop, k.PlainIn P tk Q ∧
        ∀ i, Q i → R i ∨ C i ∨ ownData cert p.1 p.2 f bufs ((Tree.node f σ bufs kids).events P) i) :
    (Tree.node f σ bufs kids).PlainIn P tk R := by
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
  -- each callee: placed, its region within the node's and apart from the node's frame and `HeapBuf`s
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
  -- a callee's cells: words of its region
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
  -- the node's own data: data cells off its token cells
  have hownD : ∀ i, ownData cert p.1 p.2 f bufs ((Tree.node f σ bufs kids).events P) i →
      (Tree.node f σ bufs kids).DataAddrs P (addressOfIndex i) ∧
        (true, addressOfIndex i) ∉ (Tree.node f σ bufs kids).accs P tk := by
    intro i hi
    refine ⟨?_, fun hT => ?_⟩
    · rcases ownData_addrs hp'.1 hi with h | h
      · exact Or.inl (bufAddrs_node.mpr (Or.inl h))
      · exact Or.inr (runAddrs_node.mpr (Or.inl h))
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
  have hloc : ∀ i, R i ∨ C i ∨ ownData cert p.1 p.2 f bufs ((Tree.node f σ bufs kids).events P) i →
      (∃ j, addressOfIndex i = addressOfIndex j ∧ R j) ∨
        ((Tree.node f σ bufs kids).DataAddrs P (addressOfIndex i) ∧
          (true, addressOfIndex i) ∉ (Tree.node f σ bufs kids).accs P tk) := by
    intro i hi
    rcases hi with hi | hi | hi
    · exact Or.inl ⟨i, rfl, hi⟩
    · exact Or.inr (hC i hi)
    · exact Or.inr (hownD i hi)
  intro A hA
  rcases mem_plainAddrs_node.mp hA with ⟨e, he, hAe⟩ | ⟨k, hk, hAk⟩
  · obtain ⟨i, rfl, hi⟩ := hown e he A hAe
    exact hloc i hi
  · obtain ⟨q, hx⟩ := hpos k hk
    obtain ⟨hkp, hkb, hkpb, hktot, -⟩ := hplace _ hx
    obtain ⟨Q, hQ, hQR⟩ := hkids k q hx hkp hkb hkpb hktot (hwin _ hx)
    rcases hQ A hAk with ⟨i, rfl, hi⟩ | ⟨hd, hnt⟩
    · exact hloc i (hQR i hi)
    · refine Or.inr ⟨dataAddrs_kid hk hd, fun hT => ?_⟩
      obtain ⟨i, rfl, hi⟩ := dataAddrs_reg hkp hkb hkpb (Tree.everyKids_mem hfit'.2 k hk) hd
      obtain ⟨y, hy, hyT, hyS⟩ := htok _ hT
      have hxy := eq_of_pairwise_apart hapart hx hy _ ⟨i, rfl, hi⟩ hyS
      subst hxy
      exact hnt hyT

end
end LeanVM.Guest.Memory
