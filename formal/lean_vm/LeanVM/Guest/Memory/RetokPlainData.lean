/-
  LeanVM.Guest.Memory.RetokPlainData

  A callee's data cell off its own token cells is a data cell of its caller off the caller's token cells, at a node
  loading no token placed at any frame pointer; `Tree.PlainIn` in a larger region.
-/

module

public import LeanVM.Guest.Memory.RetokPlainWin

/-!
# A callee's data off the token cells

`dataOff_kid_win`: at a placed node loading no token, its callees covered, its region in a window shorter than the
order of `g`, a data cell of a callee that is no token cell of that callee is a data cell of the node and no token
cell of the node: the other callees' token cells lie in their own regions, apart from this callee's. It is the cell a
caller hands a callee's returned buffer to its other callees by. `Tree.PlainIn.mono`: reads in a region are reads in a
larger one.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

variable {P : Core.Program} {tk : FnId → V → Bool} {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **Reads in a region are reads in a larger region.** -/
theorem Tree.PlainIn.mono {t : Tree} {R R' : ℕ → Prop} (h : t.PlainIn P tk R) (hR : ∀ i, R i → R' i) :
    t.PlainIn P tk R' :=
  fun A hA => (h A hA).imp_left fun ⟨i, e, hi⟩ => ⟨i, e, hR i hi⟩

/-- **A callee's data cell off its own token cells is the node's, off the node's token cells**, at a placed node
loading no token, its callees covered, its region in a window `[a, a + 2^64 - 1)`, its words past its block at most
the order of `g`. -/
theorem dataOff_kid_win {rd : Reader} {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {p : ℕ × ℕ}
    {args rets : List E} {a : ℕ}
    (hv : (Tree.node f σ bufs kids).Valid P rd args rets) (hb : (Tree.node f σ bufs kids).BufsOk P)
    (hp : (Tree.node f σ bufs kids).Placed P fs cert p)
    (hpb : p.1 + (Tree.node f σ bufs kids).block fs P.loop ≤ p.2)
    (htot : (Tree.node f σ bufs kids).total fs ≤ 2 ^ 64 - 1 + (Tree.node f σ bufs kids).block fs P.loop)
    (hW : ∀ i, InReg ((Tree.node f σ bufs kids).sz fs P.loop) p i → a ≤ i ∧ i < a + (2 ^ 64 - 1))
    (hfit : (Tree.node f σ bufs kids).Every (RunsFitAt P fs cert))
    (hn : ∀ e ∈ (Tree.node f σ bufs kids).events P, NoTokLoad (tk f) e)
    (hkc : ∀ k ∈ kids, k.TokCover P tk) {k : Tree} (hk : k ∈ kids) {A : K} (hA : k.DataAddrs P A)
    (hnt : (true, A) ∉ k.accs P tk) :
    (Tree.node f σ bufs kids).DataAddrs P A ∧ (true, A) ∉ (Tree.node f σ bufs kids).accs P tk := by
  refine ⟨dataAddrs_kid hk hA, fun hT => ?_⟩
  have hacc := accs_noLoad hv hn
  have hkv : Tree.KidsValid P rd σ (calls ((Tree.node f σ bufs kids).events P)) kids := by
    obtain ⟨fn, hf, -, es, vs, hw, -, -, hk⟩ := hv
    rw [events_node hf hw]; exact hk
  have hfit' := hfit
  rw [Tree.every_node] at hfit'
  set ps := kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop)) with hps
  have hpb' : p.1 + nodeBlock fs P.loop f (kids.map (Tree.sz fs P.loop)) ≤ p.2 := by
    rw [← block_node]; exact hpb
  -- a callee's cells: words of its region, all in the window
  let S : Tree × (ℕ × ℕ) → K → Prop := fun x A => ∃ i, A = addressOfIndex i ∧ InReg (x.1.sz fs P.loop) x.2 i
  have hreg : ∀ x ∈ kids.zip ps, ∀ i, InReg (x.1.sz fs P.loop) x.2 i → a ≤ i ∧ i < a + (2 ^ 64 - 1) := by
    intro x hx i hi
    have hxz : (x.1.sz fs P.loop, x.2) ∈ (kids.map (Tree.sz fs P.loop)).zip ps := by
      rw [List.zip_map_left]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨-, hr⟩ := kidPos_regions (bufs := bufs) (p := p) (sz_le (fs := fs) (lp := P.loop) kids) hpb' _ hxz
    exact hW i (by rw [sz_node]; exact (hr i hi).1)
  have hapart : (kids.zip ps).Pairwise fun x y => ∀ A, S x A → S y A → False := by
    have hpw := kidPos_pairwise (bufs := bufs) (p := p) (sz_le (fs := fs) (lp := P.loop) kids) hpb'
    rw [← hps, List.zip_map_left, List.pairwise_map] at hpw
    refine hpw.imp_of_mem fun {x y} hx hy hd A ⟨i, hi, hix⟩ ⟨j, hj, hjy⟩ => ?_
    have : i = j := gpow_eq_win (hi.symm.trans hj) (hreg x hx i hix) (hreg y hy j hjy)
    subst this
    exact hd i hix hjy
  rw [hacc] at hT
  obtain ⟨l, hl, hAl⟩ := List.mem_flatten.mp hT
  obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hl
  obtain ⟨q', hx', hkp', hkb', hkpb', hktot', -⟩ := kid_place_win hp hb hpb htot hk'
  obtain ⟨q, hx, hkp, hkb, hkpb, -, -⟩ := kid_place_win hp hb hpb htot hk
  rcases kidsValid_mem hkv hk' with ⟨a', r, hkv'⟩ | ⟨g, σ', rfl⟩
  · have hown' := (tokOwn_of_cover_win k' q' hkv' hkb' hkp' hkpb' hktot' (hkc _ hk')).1 _ hAl
    obtain ⟨i, hi, h1, h2⟩ := bufAddrs_reg k' q' hkp' hkb' _ hown'
    have hin : InReg (k'.sz fs P.loop) q' i := Or.inr ⟨h1, by simpa only [Tree.sz] using h2⟩
    obtain ⟨j, hj, hjn⟩ := dataAddrs_reg hkp hkb hkpb (Tree.everyKids_mem hfit'.2 k hk) hA
    have hxy := eq_of_pairwise_apart hapart hx hx' _ ⟨j, hj, hjn⟩ ⟨i, hi, hin⟩
    simp only [Prod.mk.injEq] at hxy
    rw [← hxy.1] at hAl
    exact hnt hAl
  · rw [accs_phantom] at hAl; exact List.not_mem_nil hAl

end
end LeanVM.Guest.Memory
