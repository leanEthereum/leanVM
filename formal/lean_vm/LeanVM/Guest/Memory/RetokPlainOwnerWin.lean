/-
  LeanVM.Guest.Memory.RetokPlainOwnerWin

  `plainIn_node_win` at an owner: a node whose own token stores lie in its `HeapBuf`s, at any frame pointer.
-/

module

public import LeanVM.Guest.Memory.RetokPlainWin
import LeanVM.Guest.Memory.Alloc
import LeanVM.Parameters.Generator

/-!
# Plain reads at an owner, at any frame pointer

`plainIn_node_win` composes a node loading no token. `plainIn_owner_win` composes an owner: each of the node's token
stores is a callee's or a cell `Own i` of its `HeapBuf`s. Its own reads, its callees' regions and the cells they hand
back lie in `R`, in a callee's data off that callee's token stores, or in its own data off `Own`; then no read of the
subtree but in `R` meets a token store of the subtree: the callees' regions are apart from each other and from the
node's frame and `HeapBuf`s, in a window shorter than the order of `g`.

`plainIn_owner_winA`: the same where a token store of the node may be a callee's only if that callee is covered (a
callee storing into the node's `HeapBuf`s has its stores among `Own`), and a read of the node's own data is located
by its address (`OwnerLocA`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

variable {P : Core.Program} {tk : FnId → V → Bool} {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **Where an owner's reads may lie**: in `R`, in a callee's data off its token stores, or in the node's own data
off its own token cells `Own`. -/
def OwnerLoc (P : Core.Program) (tk : FnId → V → Bool) (cert : FnId → V → ℕ) (f : FnId) (bufs : List ℕ)
    (kids : List Tree) (es : List Ev) (p : ℕ × ℕ) (R Own : ℕ → Prop) (i : ℕ) : Prop :=
  R i ∨ (∃ k ∈ kids, k.DataAddrs P (addressOfIndex i) ∧ (true, addressOfIndex i) ∉ k.accs P tk) ∨
    (ownData cert p.1 p.2 f bufs es i ∧ ¬ Own i)

/-- **`OwnerLoc` with the node's own data by address**: in `R`, in a callee's data off its token stores, or at the
address of a word of the node's own data off `Own`. -/
def OwnerLocA (P : Core.Program) (tk : FnId → V → Bool) (cert : FnId → V → ℕ) (f : FnId) (bufs : List ℕ)
    (kids : List Tree) (es : List Ev) (p : ℕ × ℕ) (R Own : ℕ → Prop) (i : ℕ) : Prop :=
  R i ∨ (∃ k ∈ kids, k.DataAddrs P (addressOfIndex i) ∧ (true, addressOfIndex i) ∉ k.accs P tk) ∨
    ∃ j, addressOfIndex i = addressOfIndex j ∧ ownData cert p.1 p.2 f bufs es j ∧ ¬ Own j

theorem OwnerLoc.toA {f : FnId} {bufs : List ℕ} {kids : List Tree} {es : List Ev} {p : ℕ × ℕ} {R Own : ℕ → Prop}
    {i : ℕ} (h : OwnerLoc P tk cert f bufs kids es p R Own i) : OwnerLocA P tk cert f bufs kids es p R Own i := by
  rcases h with h | h | ⟨h1, h2⟩
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨i, rfl, h1, h2⟩)]

/-- **Reads at an owner, at any frame pointer, its own data by address**: its token stores a covered callee's or
cells `Own` of its `HeapBuf`s; its own reads and its callees' regions where `OwnerLocA` puts them, each callee
`PlainIn` on its region, the node's region in a window `[a, a + 2^64 - 1)` and its words past its block at most the
order of `g`. -/
theorem plainIn_owner_winA {rd : Reader} {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {p : ℕ × ℕ}
    {args rets : List E} {R : ℕ → Prop} {a : ℕ} (Own : ℕ → Prop)
    (hv : (Tree.node f σ bufs kids).Valid P rd args rets) (hb : (Tree.node f σ bufs kids).BufsOk P)
    (hp : (Tree.node f σ bufs kids).Placed P fs cert p)
    (hpb : p.1 + (Tree.node f σ bufs kids).block fs P.loop ≤ p.2)
    (htot : (Tree.node f σ bufs kids).total fs ≤ 2 ^ 64 - 1 + (Tree.node f σ bufs kids).block fs P.loop)
    (hW : ∀ i, InReg ((Tree.node f σ bufs kids).sz fs P.loop) p i → a ≤ i ∧ i < a + (2 ^ 64 - 1))
    (hfit : (Tree.node f σ bufs kids).Every (RunsFitAt P fs cert))
    (hacc : ∀ A, (true, A) ∈ (Tree.node f σ bufs kids).accs P tk →
      (∃ k ∈ kids, k.TokCover P tk ∧ (true, A) ∈ k.accs P tk) ∨ ∃ i, A = addressOfIndex i ∧ Own i)
    (hOwn : ∀ i, Own i → p.2 ≤ i ∧ i < p.2 + bufs.sum)
    (hown : ∀ e ∈ (Tree.node f σ bufs kids).events P, ∀ A ∈ e.plainAddrs (tk f) σ, ∃ i, A = addressOfIndex i ∧
      OwnerLocA P tk cert f bufs kids ((Tree.node f σ bufs kids).events P) p R Own i)
    (hkids : ∀ k q, (k, q) ∈ kids.zip (kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop))) →
      k.Placed P fs cert q → k.BufsOk P → q.1 + k.block fs P.loop ≤ q.2 →
      k.total fs ≤ 2 ^ 64 - 1 + k.block fs P.loop → (∀ i, InReg (k.sz fs P.loop) q i → a ≤ i ∧ i < a + (2 ^ 64 - 1)) →
      ∃ Q : ℕ → Prop, k.PlainIn P tk Q ∧
        ∀ i, Q i → OwnerLocA P tk cert f bufs kids ((Tree.node f σ bufs kids).events P) p R Own i) :
    (Tree.node f σ bufs kids).PlainIn P tk R := by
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
  -- the node's frame and `HeapBuf`s lie in its region
  have hregN : ∀ i, ((p.1 ≤ i ∧ i < p.1 + fs f) ∨ (p.2 ≤ i ∧ i < p.2 + bufs.sum)) →
      InReg ((Tree.node f σ bufs kids).sz fs P.loop) p i := by
    intro i hi
    have hlb := lastBlock_le_sum _ (sz_le (fs := fs) (lp := P.loop) kids)
    rw [sum_map_sz] at hlb
    rw [sz_node]
    unfold InReg nodeBlock
    have hX : (if P.loop f = true then lastBlock (kids.map (Tree.sz fs P.loop)) else 0) ≤
        Tree.totalKids fs kids := by
      split <;> omega
    generalize (if P.loop f = true then lastBlock (kids.map (Tree.sz fs P.loop)) else 0) = X at hX ⊢
    rw [sum_map_sz]
    omega
  -- a token store of the node: a callee's, in its cells, or an own cell
  have htok : ∀ A, (true, A) ∈ (Tree.node f σ bufs kids).accs P tk →
      (∃ x ∈ kids.zip ps, (true, A) ∈ x.1.accs P tk ∧ S x A) ∨ ∃ i, A = addressOfIndex i ∧ Own i := by
    intro A hA
    rcases hacc A hA with ⟨k, hk, hkc, hAl⟩ | h
    · obtain ⟨q, hx⟩ := hpos k hk
      obtain ⟨hkp, hkb, hkpb, hktot, -⟩ := hplace _ hx
      rcases kidsValid_mem hkv hk with ⟨a', r, hkv'⟩ | ⟨g, σ', rfl⟩
      · have hown' := (tokOwn_of_cover_win k q hkv' hkb hkp hkpb hktot hkc).1 _ hAl
        obtain ⟨i, hi, h1, h2⟩ := bufAddrs_reg k q hkp hkb _ hown'
        exact Or.inl ⟨(k, q), hx, hAl, i, hi, Or.inr ⟨h1, by simpa only [Tree.sz] using h2⟩⟩
      · rw [accs_phantom] at hAl; exact (List.not_mem_nil hAl).elim
    · exact Or.inr h
  -- a callee's data cell off its token stores is the node's, off the node's token stores
  have hkd : ∀ k ∈ kids, ∀ A, k.DataAddrs P A → (true, A) ∉ k.accs P tk →
      (Tree.node f σ bufs kids).DataAddrs P A ∧ (true, A) ∉ (Tree.node f σ bufs kids).accs P tk := by
    intro k hk A hd hnt
    refine ⟨dataAddrs_kid hk hd, fun hT => ?_⟩
    obtain ⟨q, hx⟩ := hpos k hk
    obtain ⟨hkp, hkb, hkpb, -, hreg⟩ := hplace _ hx
    obtain ⟨i, rfl, hi⟩ := dataAddrs_reg hkp hkb hkpb (Tree.everyKids_mem hfit'.2 k hk) hd
    rcases htok _ hT with ⟨y, hy, hyT, hyS⟩ | ⟨j, hj, hOj⟩
    · have hxy := eq_of_pairwise_apart hapart hx hy _ ⟨i, rfl, hi⟩ hyS
      subst hxy
      exact hnt hyT
    · have hjo := hOwn j hOj
      have : i = j := gpow_eq_win hj (hwin _ hx i hi) (hW j (hregN j (Or.inr hjo)))
      subst this
      exact (hreg i hi).2.2 hjo
  -- the node's own data off `Own`: data cells off its token stores
  have hownD : ∀ i, ownData cert p.1 p.2 f bufs ((Tree.node f σ bufs kids).events P) i → ¬ Own i →
      (Tree.node f σ bufs kids).DataAddrs P (addressOfIndex i) ∧
        (true, addressOfIndex i) ∉ (Tree.node f σ bufs kids).accs P tk := by
    intro i hi hno
    have hown' := ownData_own (fs := fs) (fun p' r rs he => hfit'.1 p' r rs he) hi
    refine ⟨?_, fun hT => ?_⟩
    · rcases ownData_addrs hp'.1 hi with h | h
      · exact Or.inl (bufAddrs_node.mpr (Or.inl h))
      · exact Or.inr (runAddrs_node.mpr (Or.inl h))
    · rcases htok _ hT with ⟨x, hx, -, j, hj, hjx⟩ | ⟨j, hj, hOj⟩
      · have : i = j := gpow_eq_win hj (hW i (hregN i hown')) (hwin x hx j hjx)
        subst this
        obtain ⟨-, hf1, hf2⟩ := (hplace x hx).2.2.2.2 i hjx
        rcases hown' with h | h
        · exact hf1 h
        · exact hf2 h
      · have : i = j := gpow_eq_win hj (hW i (hregN i hown')) (hW j (hregN j (Or.inr (hOwn j hOj))))
        subst this
        exact hno hOj
  have hloc : ∀ i, OwnerLocA P tk cert f bufs kids ((Tree.node f σ bufs kids).events P) p R Own i →
      (∃ j, addressOfIndex i = addressOfIndex j ∧ R j) ∨
        ((Tree.node f σ bufs kids).DataAddrs P (addressOfIndex i) ∧
          (true, addressOfIndex i) ∉ (Tree.node f σ bufs kids).accs P tk) := by
    rintro i (hi | ⟨k, hk, hd, hnt⟩ | ⟨j, hij, hj, hno⟩)
    · exact Or.inl ⟨i, rfl, hi⟩
    · exact Or.inr (hkd k hk _ hd hnt)
    · rw [hij]; exact Or.inr (hownD j hj hno)
  intro A hA
  rcases mem_plainAddrs_node.mp hA with ⟨e, he, hAe⟩ | ⟨k, hk, hAk⟩
  · obtain ⟨i, rfl, hi⟩ := hown e he A hAe
    exact hloc i hi
  · obtain ⟨q, hx⟩ := hpos k hk
    obtain ⟨hkp, hkb, hkpb, hktot, -⟩ := hplace _ hx
    obtain ⟨Q, hQ, hQR⟩ := hkids k q hx hkp hkb hkpb hktot (hwin _ hx)
    rcases hQ A hAk with ⟨i, rfl, hi⟩ | ⟨hd, hnt⟩
    · exact hloc i (hQR i hi)
    · exact Or.inr (hkd k hk A hd hnt)

/-- **Reads at an owner, at any frame pointer**: its token stores its callees' or cells `Own` of its `HeapBuf`s; its
own reads and its callees' regions where `OwnerLoc` puts them, each callee `PlainIn` on its region, every callee
covered, the node's region in a window `[a, a + 2^64 - 1)` and its words past its block at most the order of `g`. -/
theorem plainIn_owner_win {rd : Reader} {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {p : ℕ × ℕ}
    {args rets : List E} {R : ℕ → Prop} {a : ℕ} (Own : ℕ → Prop)
    (hv : (Tree.node f σ bufs kids).Valid P rd args rets) (hb : (Tree.node f σ bufs kids).BufsOk P)
    (hp : (Tree.node f σ bufs kids).Placed P fs cert p)
    (hpb : p.1 + (Tree.node f σ bufs kids).block fs P.loop ≤ p.2)
    (htot : (Tree.node f σ bufs kids).total fs ≤ 2 ^ 64 - 1 + (Tree.node f σ bufs kids).block fs P.loop)
    (hW : ∀ i, InReg ((Tree.node f σ bufs kids).sz fs P.loop) p i → a ≤ i ∧ i < a + (2 ^ 64 - 1))
    (hfit : (Tree.node f σ bufs kids).Every (RunsFitAt P fs cert))
    (hkc : ∀ k ∈ kids, k.TokCover P tk)
    (hacc : ∀ A, (true, A) ∈ (Tree.node f σ bufs kids).accs P tk →
      (∃ k ∈ kids, (true, A) ∈ k.accs P tk) ∨ ∃ i, A = addressOfIndex i ∧ Own i)
    (hOwn : ∀ i, Own i → p.2 ≤ i ∧ i < p.2 + bufs.sum)
    (hown : ∀ e ∈ (Tree.node f σ bufs kids).events P, ∀ A ∈ e.plainAddrs (tk f) σ, ∃ i, A = addressOfIndex i ∧
      OwnerLoc P tk cert f bufs kids ((Tree.node f σ bufs kids).events P) p R Own i)
    (hkids : ∀ k q, (k, q) ∈ kids.zip (kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop))) →
      k.Placed P fs cert q → k.BufsOk P → q.1 + k.block fs P.loop ≤ q.2 →
      k.total fs ≤ 2 ^ 64 - 1 + k.block fs P.loop → (∀ i, InReg (k.sz fs P.loop) q i → a ≤ i ∧ i < a + (2 ^ 64 - 1)) →
      ∃ Q : ℕ → Prop, k.PlainIn P tk Q ∧
        ∀ i, Q i → OwnerLoc P tk cert f bufs kids ((Tree.node f σ bufs kids).events P) p R Own i) :
    (Tree.node f σ bufs kids).PlainIn P tk R :=
  plainIn_owner_winA Own hv hb hp hpb htot hW hfit
    (fun A hA => (hacc A hA).imp (fun ⟨k, hk, h⟩ => ⟨k, hk, hkc k hk, h⟩) id) hOwn
    (fun e he A hA => (hown e he A hA).imp fun _ h => ⟨h.1, h.2.toA⟩)
    (fun k q hx hkp hkb hkpb hktot hw => (hkids k q hx hkp hkb hkpb hktot hw).imp fun _ h =>
      ⟨h.1, fun i hi => (h.2 i hi).toA⟩)

end
end LeanVM.Guest.Memory
