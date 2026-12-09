/-
  LeanVM.Guest.Memory.RetokWin

  The owner facts of a placed tree at any frame pointer, its words fewer than the order of `g`.
-/

module

public import LeanVM.Guest.Memory.RetokScope
import LeanVM.Guest.Memory.Alloc
import LeanVM.Parameters.Generator

/-!
# Owners at any frame pointer

`kids_bufAddrs_pairwise`, `tokOwn_of_cover` and `accs_kids_pairwise` ask a placed node's words to lie below the
order of `g` (`p.2 + total ≤ 2^64 - 1 + block`). A subtree's `HeapBuf` cells are words of the window from its cursor
`p.2` to `p.2 + total - block` (`bufAddrs_reg`), and powers of `g` at exponents of a window shorter than its order are
distinct (`gpow_eq_win`): so the same facts hold at any placement whose words past its block are at most that order
(`total ≤ 2^64 - 1 + block`), a bound of the tree alone, whatever its frame pointer: `kids_bufAddrs_pairwise_win`,
`tokOwn_of_cover_win`, `kids_tokOwn_win`, `accs_kids_pairwise_win`.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

/-- **Powers of `g` in a window shorter than its order are distinct.** -/
theorem gpow_eq_win {a i j : ℕ} (h : addressOfIndex i = addressOfIndex j) (hi : a ≤ i ∧ i < a + (2 ^ 64 - 1))
    (hj : a ≤ j ∧ j < a + (2 ^ 64 - 1)) : i = j := by
  have h' : addressOfIndex (i % (2 ^ 64 - 1)) = addressOfIndex (j % (2 ^ 64 - 1)) := by
    show g ^ _ = g ^ _
    rw [show (2 : ℕ) ^ 64 - 1 = orderOf g from orderOf_g.symm, pow_mod_orderOf, pow_mod_orderOf]
    exact h
  have hm := gpow_injOn (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega) h'
  omega

variable {P : Core.Program} {tk : FnId → V → Bool} {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **Distinct callees' `HeapBuf`s are apart**, on a placed node whose words past its block are at most the order
of `g`. -/
theorem kids_bufAddrs_pairwise_win {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {p : ℕ × ℕ}
    (hp : (Tree.node f σ bufs kids).Placed P fs cert p) (hb : (Tree.node f σ bufs kids).BufsOk P)
    (hpb : p.1 + (Tree.node f σ bufs kids).block fs P.loop ≤ p.2)
    (htot : (Tree.node f σ bufs kids).total fs ≤ 2 ^ 64 - 1 + (Tree.node f σ bufs kids).block fs P.loop) :
    kids.Pairwise fun k k' => ∀ A, k.BufAddrs P A → k'.BufAddrs P A → False := by
  rw [placed_node] at hp
  rw [Tree.BufsOk] at hb
  rw [block_node] at hpb
  set ps := kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop)) with hps
  have hl : ps.length = kids.length := by rw [hps, length_kidPos, List.length_map]
  have hpw := kidPos_pairwise (bufs := bufs) (p := p) (sz_le (fs := fs) (lp := P.loop) kids) hpb
  rw [← hps, List.zip_map_left, List.pairwise_map] at hpw
  -- each callee's cells are words of the window past the node's cursor
  have hreg : ∀ x ∈ kids.zip ps, ∀ A, x.1.BufAddrs P A →
      ∃ i, A = addressOfIndex i ∧ InReg (x.1.sz fs P.loop) x.2 i ∧ p.2 ≤ i ∧ i < p.2 + (2 ^ 64 - 1) := by
    intro x hx A hA
    obtain ⟨i, rfl, hi1, hi2⟩ := bufAddrs_reg x.1 x.2 (placedKids_zip hp.2 x hx)
      (bufsOkKids_mem hb.2 x.1 (List.of_mem_zip hx).1) A hA
    have hxz : (x.1.sz fs P.loop, x.2) ∈ (kids.map (Tree.sz fs P.loop)).zip ps := by
      rw [List.zip_map_left]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
    have hin : InReg (x.1.sz fs P.loop) x.2 i := Or.inr ⟨hi1, by simpa [Tree.sz] using hi2⟩
    have hout := ((kidPos_regions (sz_le (fs := fs) (lp := P.loop) kids) hpb _ hxz).2 i hin).1
    have hcur : p.2 + bufs.sum ≤ x.2.2 := (kidPos_cursor (sz_le (fs := fs) (lp := P.loop) kids) _ hxz).1
    have hbt := block_le_total (fs := fs) (lp := P.loop) (Tree.node f σ bufs kids)
    rw [total_node, block_node, ← sum_map_sz (lp := P.loop)] at hbt htot
    unfold InReg at hout
    refine ⟨i, rfl, hin, by omega, ?_⟩
    generalize (2 : ℕ) ^ 64 - 1 = B at htot ⊢
    omega
  have hz : (kids.zip ps).Pairwise fun x y => ∀ A, x.1.BufAddrs P A → y.1.BufAddrs P A → False := by
    refine hpw.imp_of_mem fun {x y} hx hy hd A hAx hAy => ?_
    obtain ⟨i, rfl, hix, hi1, hi2⟩ := hreg x hx A hAx
    obtain ⟨i', hii, hiy, hi1', hi2'⟩ := hreg y hy _ hAy
    have : i = i' := gpow_eq_win hii ⟨hi1, hi2⟩ ⟨hi1', hi2'⟩
    subst this
    exact hd i hix hiy
  have hm : (kids.zip ps).map Prod.fst = kids := List.map_fst_zip (by omega)
  rw [← hm, List.pairwise_map]
  exact hz

variable {rd : Reader}

/-- **A covered tree is an owner**, placed with its words past its block at most the order of `g`. -/
theorem tokOwn_of_cover_win : ∀ (t : Tree) (p : ℕ × ℕ) {args rets : List E}, t.Valid P rd args rets → t.BufsOk P →
    t.Placed P fs cert p → p.1 + t.block fs P.loop ≤ p.2 → t.total fs ≤ 2 ^ 64 - 1 + t.block fs P.loop →
    t.TokCover P tk → t.TokOwn P tk := by
  refine Tree.rec_mem (fun f σ bufs kids ih => ?_) (fun f σ => ?_)
  · intro p args rets hv hb hp hpb htot hc
    rw [tokCover_node] at hc
    rcases hc with hc | ⟨hn, hkc⟩
    · exact hc
    have hacc := accs_noLoad hv hn
    have hpw := kids_bufAddrs_pairwise_win hp hb hpb htot
    obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hv
    have hp' := hp
    rw [placed_node] at hp'
    have hb' := hb
    rw [Tree.BufsOk] at hb'
    rw [block_node] at hpb
    set ps := kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop)) with hps
    have hl : ps.length = kids.length := by rw [hps, length_kidPos, List.length_map]
    have hreg := kidPos_regions (bufs := bufs) (p := p) (sz_le (fs := fs) (lp := P.loop) kids) hpb
    -- every callee is an owner
    have hown : ∀ k ∈ kids, k.TokOwn P tk := by
      intro k hk
      obtain ⟨q, hx⟩ := exists_zip_of_mem (l2 := ps) (by omega) hk
      rcases kidsValid_mem hkv hk with ⟨a, r, hkv'⟩ | ⟨g, σ', he⟩
      · have hxz : (k.sz fs P.loop, q) ∈ (kids.map (Tree.sz fs P.loop)).zip ps := by
          rw [List.zip_map_left]; exact List.mem_map.mpr ⟨_, hx, rfl⟩
        have h1 : q.1 + k.block fs P.loop ≤ q.2 := (hreg _ hxz).1
        obtain ⟨c1, c2⟩ := kidPos_cursor (sz_le (fs := fs) (lp := P.loop) kids) _ hxz
        have c2' : q.2 + k.total fs + (if P.loop f = true then lastBlock (kids.map (Tree.sz fs P.loop)) else 0) ≤
            p.2 + bufs.sum + Tree.totalKids fs kids + k.block fs P.loop := by
          have := c2; rw [sum_map_sz] at this; exact this
        refine ih _ hk _ hkv' (bufsOkKids_mem hb'.2 _ hk) (placedKids_zip hp'.2 _ hx) h1 ?_
          (tokCoverKids_iff.mp hkc _ hk)
        have htot' : fs f + Tree.totalKids fs kids + bufs.sum ≤ 2 ^ 64 - 1 +
            (fs f + if P.loop f = true then lastBlock (kids.map (Tree.sz fs P.loop)) else 0) := by
          rw [total_node, block_node, nodeBlock] at htot; exact htot
        have c1' : p.2 + bufs.sum ≤ q.2 := c1
        clear htot c1
        generalize (2 : ℕ) ^ 64 - 1 = B at htot' ⊢
        omega
      · rw [he]; exact tokOwn_phantom
    refine ⟨fun a ha => ?_, ?_, ?_⟩
    · rw [hacc] at ha
      obtain ⟨l, hl', ha⟩ := List.mem_flatten.mp ha
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl'
      exact bufAddrs_node.mpr (Or.inr (bufAddrsKids_iff.mpr ⟨k, hk, (hown k hk).1 a ha⟩))
    · rw [hacc]
      exact accsOk_nil_iff.mpr fun A => accsAt_flatten (Q := AccsOk []) trivial hpw (fun k hk => (hown k hk).1)
        fun k hk => accsOk_nil_iff.mp (hown k hk).2.1 A
    · rw [hacc]
      exact readAddrs_flatten hpw (fun k hk => (hown k hk).1) fun k hk => (hown k hk).2.2
  · intro _ _ _ hv
    exact hv.elim

/-- **A placed node's covered callees are owners**, its words past its block at most the order of `g`. -/
theorem kids_tokOwn_win {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {p : ℕ × ℕ} {args rets : List E}
    (hv : (Tree.node f σ bufs kids).Valid P rd args rets) (hb : (Tree.node f σ bufs kids).BufsOk P)
    (hp : (Tree.node f σ bufs kids).Placed P fs cert p)
    (hpb : p.1 + (Tree.node f σ bufs kids).block fs P.loop ≤ p.2)
    (htot : (Tree.node f σ bufs kids).total fs ≤ 2 ^ 64 - 1 + (Tree.node f σ bufs kids).block fs P.loop)
    (hc : ∀ k ∈ kids, k.TokCover P tk) : ∀ k ∈ kids, k.TokOwn P tk := by
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hv
  rw [placed_node] at hp
  rw [Tree.BufsOk] at hb
  rw [block_node] at hpb
  set ps := kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop)) with hps
  have hl : ps.length = kids.length := by rw [hps, length_kidPos, List.length_map]
  have hreg := kidPos_regions (bufs := bufs) (p := p) (sz_le (fs := fs) (lp := P.loop) kids) hpb
  intro k hk
  obtain ⟨q, hx⟩ := exists_zip_of_mem (l2 := ps) (by omega) hk
  rcases kidsValid_mem hkv hk with ⟨a, r, hkv'⟩ | ⟨g, σ', he⟩
  · have hxz : (k.sz fs P.loop, q) ∈ (kids.map (Tree.sz fs P.loop)).zip ps := by
      rw [List.zip_map_left]; exact List.mem_map.mpr ⟨_, hx, rfl⟩
    have h1 : q.1 + k.block fs P.loop ≤ q.2 := (hreg _ hxz).1
    obtain ⟨c1, c2⟩ := kidPos_cursor (sz_le (fs := fs) (lp := P.loop) kids) _ hxz
    have c2' : q.2 + k.total fs + (if P.loop f = true then lastBlock (kids.map (Tree.sz fs P.loop)) else 0) ≤
        p.2 + bufs.sum + Tree.totalKids fs kids + k.block fs P.loop := by
      have := c2; rw [sum_map_sz] at this; exact this
    refine tokOwn_of_cover_win k q hkv' (bufsOkKids_mem hb.2 _ hk) (placedKids_zip hp.2 _ hx) h1 ?_ (hc k hk)
    have htot' : fs f + Tree.totalKids fs kids + bufs.sum ≤ 2 ^ 64 - 1 +
        (fs f + if P.loop f = true then lastBlock (kids.map (Tree.sz fs P.loop)) else 0) := by
      rw [total_node, block_node, nodeBlock] at htot; exact htot
    have c1' : p.2 + bufs.sum ≤ q.2 := c1
    clear htot c1
    generalize (2 : ℕ) ^ 64 - 1 = B at htot' ⊢
    omega
  · rw [he]; exact tokOwn_phantom

/-- **Covered callees' token cells are pairwise apart**, on a placed node whose words past its block are at most
the order of `g`. -/
theorem accs_kids_pairwise_win {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {p : ℕ × ℕ}
    (hp : (Tree.node f σ bufs kids).Placed P fs cert p) (hb : (Tree.node f σ bufs kids).BufsOk P)
    (hpb : p.1 + (Tree.node f σ bufs kids).block fs P.loop ≤ p.2)
    (htot : (Tree.node f σ bufs kids).total fs ≤ 2 ^ 64 - 1 + (Tree.node f σ bufs kids).block fs P.loop)
    (hl : ∀ k ∈ kids, ∀ a ∈ k.accs P tk, k.BufAddrs P a.2) :
    (kids.map fun k (A : K) => ∃ b, (b, A) ∈ k.accs P tk).Pairwise fun o o' => ∀ A, o A → o' A → False := by
  rw [List.pairwise_map]
  refine (kids_bufAddrs_pairwise_win hp hb hpb htot).imp_of_mem fun {k k'} hk hk' hd A ⟨b, hb⟩ ⟨b', hb'⟩ => ?_
  exact hd A (hl k hk _ hb) (hl k' hk' _ hb')

end

end LeanVM.Guest.Memory
