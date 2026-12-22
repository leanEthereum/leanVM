module

public import ProverAsm.Model.Ntt.Drivers.Plan

/-!
# A group of rows is a transform of its own

The passes of an encode run the layers on a few rows at a time, in a buffer of their own: the deep
pass on a contiguous sub-block of the domain, a gathered pass on a group of rows `2^s` apart in one
block (`gathered.rs`, "Row groups"). `view` is such a group: row `i` of the group of block `o` of
layer `L0`, at the residue `r` below the stride `2^s`, is row `o·2^(D-L0) + r + i·2^s` of the
domain. Each lane may take its own residue and lane of the domain (`r j`, `σ j`), as the stage of a
lane-major message does.

`view_layers`: the domain's layers from `L0` on, viewed on a group, are the group's own layers, on
`2^(D-L0-s)` rows, with the twiddles of its blocks in the domain (`groupTw`).

A layer's block holds the rows its butterflies read (`layerPass_congr`, `layers_congr`), and
`foldl_disjoint` says that tasks writing disjoint cells, each from cells only it writes, give each
cell its task's value, whatever their order.
-/

@[expose] public section

namespace ProverAsm.Model.Ntt

open LeanVM.Parameters LeanVM.Prover

/-- The group of block `o` of layer `L0` of a domain of `2^D` rows, its rows `2^s` apart: lane `j`
of row `i` is lane `σ j` of row `o·2^(D-L0) + r j + i·2^s`. -/
def view (D L0 s o : Nat) (r σ : Nat → Nat) (f : Buf) : Buf :=
  fun i j ↦ f (o * 2 ^ (D - L0) + r j + i * 2 ^ s) (σ j)

/-- The twiddles of the group's layer `c` and block `b`: the domain's layer `L0 + c`, block
`o·2^c + b`. -/
def groupTw (tw : Nat → Nat → K) (L0 o : Nat) : Nat → Nat → K := fun c b ↦ tw (L0 + c) (o * 2 ^ c + b)

theorem pow_pos' (n : Nat) : 0 < 2 ^ n := Nat.two_pow_pos n

/-- A row as its block and its offset in it. -/
theorem exists_block (i m : Nat) (hm : 0 < m) : ∃ b q, q < m ∧ i = b * m + q :=
  ⟨i / m, i % m, Nat.mod_lt _ hm, (Nat.div_add_mod' i m).symm⟩

theorem mul_add_lt {q m R S : Nat} (hq : q < m) (hR : R < S) : q * S + R < m * S := by
  have : (q + 1) * S ≤ m * S := Nat.mul_le_mul_right _ hq
  rw [Nat.succ_mul] at this; omega

/-- **Layer `L0 + c` of the domain, on a group, is the group's layer `c`.** -/
theorem view_layerPass (tw : Nat → Nat → K) (D L0 s o c : Nat) (r σ : Nat → Nat)
    (hr : ∀ j, r j < 2 ^ s) (hc : L0 + c + s < D) (f : Buf) :
    layerPass (groupTw tw L0 o c) (D - L0 - s) c (view D L0 s o r σ f) =
      view D L0 s o r σ (layerPass (tw (L0 + c)) D (L0 + c) f) := by
  funext i j
  have hR := hr j
  have hh : 2 ^ (D - L0 - s - c - 1) * 2 ^ s = 2 ^ (D - (L0 + c) - 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hblk : 2 ^ (D - L0) = 2 ^ c * (2 * 2 ^ (D - (L0 + c) - 1)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  have hh0 : 0 < 2 ^ (D - L0 - s - c - 1) := pow_pos' _
  simp only [layerPass, view, groupTw]
  rw [hblk, ← hh]
  generalize 2 ^ (D - L0 - s - c - 1) = h at hh0 ⊢
  generalize 2 ^ s = S at hR ⊢
  generalize r j = R at hR ⊢
  obtain ⟨b, q, hq, rfl⟩ := exists_block i (2 * h) (by omega)
  have hrow : o * (2 ^ c * (2 * (h * S))) + R + (b * (2 * h) + q) * S =
      (o * 2 ^ c + b) * (2 * (h * S)) + (q * S + R) := by ring
  have hqS : q * S + R < 2 * (h * S) := by rw [← Nat.mul_assoc]; exact mul_add_lt hq hR
  have d1 := div_mod_of_lt (a := b) hq
  have d2 := div_mod_of_lt (a := o * 2 ^ c + b) hqS
  rw [d1.1, d1.2, hrow, d2.1, d2.2]
  by_cases hlt : q < h
  · have hlt' : q * S + R < h * S := mul_add_lt hlt hR
    simp only [hlt, hlt', ↓reduceIte, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt']
    congr 3; ring
  · obtain ⟨u, rfl⟩ : ∃ u, q = h + u := ⟨q - h, by omega⟩
    have hu : u < h := by omega
    have hlt' : ¬ (h + u) * S + R < h * S := by rw [Nat.add_mul]; omega
    have m1 : (h + u) % h = u := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hu]
    have m2 : ((h + u) * S + R) % (h * S) = u * S + R := by
      rw [Nat.add_mul, Nat.add_assoc, Nat.add_mod_left, Nat.mod_eq_of_lt (mul_add_lt hu hR)]
    simp only [hlt, hlt', ↓reduceIte, m1, m2]
    congr 3 <;> ring

/-- **The domain's layers from `L0 + c`, on a group, are the group's layers from `c`.** -/
theorem view_layers (tw : Nat → Nat → K) (D L0 s o : Nat) (r σ : Nat → Nat)
    (hr : ∀ j, r j < 2 ^ s) :
    ∀ (count c : Nat) (f : Buf), L0 + c + count + s ≤ D →
      layers (groupTw tw L0 o) (D - L0 - s) c count (view D L0 s o r σ f) =
        view D L0 s o r σ (layers tw D (L0 + c) count f)
  | 0, _, _, _ => rfl
  | count + 1, c, f, h => by
    rw [layers, layers, view_layerPass tw D L0 s o c r σ hr (by omega),
      view_layers tw D L0 s o r σ hr count (c + 1) _ (by omega), Nat.add_assoc]

/-! ## A layer's block holds what its butterflies read -/

/-- Rows `p` and `q` are in one block of `2^k` rows. -/
def SameBlock (k p q : Nat) : Prop := q / 2 ^ k = p / 2 ^ k

theorem SameBlock.mono {k a p q : Nat} (h : SameBlock k p q) : SameBlock (k + a) p q := by
  unfold SameBlock at *
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

theorem sameBlock_add {k p q b x y : Nat} (hp : p = b * 2 ^ k + x) (hx : x < 2 ^ k) (hy : y < 2 ^ k)
    (hq : q = b * 2 ^ k + y) : SameBlock k p q := by
  unfold SameBlock; subst hp hq
  rw [(div_mod_of_lt hx).1, (div_mod_of_lt hy).1]

/-- **A layer at row `p` reads only `p`'s block.** -/
theorem layerPass_congr (tw : Nat → K) (D L : Nat) (hL : L < D) (f g : Buf) (p l : Nat)
    (h : ∀ q, SameBlock (D - L) p q → f q l = g q l) : layerPass tw D L f p l = layerPass tw D L g p l := by
  have hk : 2 ^ (D - L) = 2 * 2 ^ (D - L - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hH0 : 0 < 2 ^ (D - L - 1) := pow_pos' _
  simp only [layerPass]
  generalize 2 ^ (D - L - 1) = H at hH0 hk ⊢
  have hp : p = p / (2 * H) * (2 * H) + p % (2 * H) := (Nat.div_add_mod' p _).symm
  have hr := Nat.mod_lt p (show 0 < 2 * H by omega)
  have hm := Nat.mod_lt (p % (2 * H)) hH0
  have blk : ∀ y, y < 2 * H → f (p / (2 * H) * (2 * H) + y) l = g (p / (2 * H) * (2 * H) + y) l :=
    fun y hy ↦ h _ (by
      unfold SameBlock; rw [hk, (div_mod_of_lt hy).1])
  rw [blk _ (by omega), show p / (2 * H) * (2 * H) + p % (2 * H) % H + H =
    p / (2 * H) * (2 * H) + (p % (2 * H) % H + H) by omega, blk _ (by omega)]

/-- **The layers from `L` at row `p` read only `p`'s layer-`L` block.** -/
theorem layers_congr (tw : Nat → Nat → K) (D : Nat) :
    ∀ (count L : Nat) (f g : Buf) (p l : Nat), L + count ≤ D →
      (∀ q, SameBlock (D - L) p q → f q l = g q l) →
      layers tw D L count f p l = layers tw D L count g p l
  | 0, _, _, _, _, _, _, h => h _ rfl
  | count + 1, L, f, g, p, l, hc, h => by
    rw [layers, layers]
    refine layers_congr tw D count (L + 1) _ _ p l (by omega) fun q hq ↦ ?_
    refine layerPass_congr _ D L (by omega) f g q l fun q' hq' ↦ h q' ?_
    have h1 : SameBlock (D - (L + 1) + 1) p q := hq.mono
    rw [show D - (L + 1) + 1 = D - L by omega] at h1
    unfold SameBlock at *; omega

/-- A row in the block of a row below `2^n`, the blocks no larger, is below `2^n`. -/
theorem SameBlock.lt {k n i q : Nat} (h : SameBlock k i q) (hk : k ≤ n) (hi : i < 2 ^ n) : q < 2 ^ n := by
  unfold SameBlock at h
  have h1 : i / 2 ^ k < 2 ^ (n - k) := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos' _), ← Nat.pow_add, show n - k + k = n by omega]; exact hi
  rw [← h, Nat.div_lt_iff_lt_mul (pow_pos' _), ← Nat.pow_add, show n - k + k = n by omega] at h1
  exact h1

/-- **The layers from `L` on a domain of `2^N` rows, at a row below `2^N`, read only the rows below
`2^N`.** -/
theorem layers_congr_lt (tw : Nat → Nat → K) (N L count : Nat) (h : L + count ≤ N) (f g : Buf)
    (hfg : ∀ q < 2 ^ N, ∀ l, f q l = g q l) : ∀ i < 2 ^ N, ∀ l, layers tw N L count f i l = layers tw N L count g i l :=
  fun i hi l ↦ layers_congr tw N count L f g i l h fun q hq ↦ hfg q (hq.lt (by omega) hi) l

/-! ## Tasks on disjoint cells -/

/-- Tasks that each leave a cell outside their cells leave it, run after one another. -/
theorem foldl_out {σ ι : Type} (get : σ → Buf) (task : ι → σ → σ) (S : ι → Nat → Nat → Prop)
    (hout : ∀ k s p l, ¬ S k p l → get (task k s) p l = get s p l) :
    ∀ (ks : List ι) (s : σ) (p l : Nat), (∀ k ∈ ks, ¬ S k p l) →
      get (ks.foldl (fun s k ↦ task k s) s) p l = get s p l
  | [], _, _, _, _ => rfl
  | k :: ks, s, p, l, hn => by
    rw [List.foldl_cons, foldl_out get task S hout ks _ p l fun k' hk' ↦ hn k' (List.mem_cons_of_mem _ hk'),
      hout k s p l (hn k List.mem_cons_self)]

/-- **Tasks on disjoint cells, with a frame.** Task `k` changes only its cells `S k`, none of the
frame `U`, and there writes `T`'s values when its cells and the frame still hold `f0`'s. Then a run
of distinct tasks from a state holding `f0` on the frame and on their cells leaves each task's
cells with `T`. -/
theorem foldl_frame {σ ι : Type} (get : σ → Buf) (task : ι → σ → σ) (S : ι → Nat → Nat → Prop)
    (U : Nat → Nat → Prop) (f0 T : Buf) (hdisj : ∀ a b p l, S a p l → S b p l → a = b)
    (hU : ∀ k p l, S k p l → ¬ U p l)
    (hout : ∀ k s p l, ¬ S k p l → get (task k s) p l = get s p l) :
    ∀ (ks : List ι), (∀ k ∈ ks, ∀ s, (∀ p l, U p l ∨ S k p l → get s p l = f0 p l) →
      ∀ p l, S k p l → get (task k s) p l = T p l) → ∀ (s : σ), ks.Nodup →
      (∀ p l, U p l ∨ (∃ k ∈ ks, S k p l) → get s p l = f0 p l) →
      ∀ k ∈ ks, ∀ p l, S k p l → get (ks.foldl (fun s k ↦ task k s) s) p l = T p l
  | [], _, _, _, _, k, hk, _, _, _ => absurd hk List.not_mem_nil
  | k :: ks, hin, s, hnd, hs, k', hk', p, l, hp => by
    rw [List.foldl_cons]
    have hnd' := List.nodup_cons.1 hnd
    rcases List.mem_cons.1 hk' with rfl | hk'
    · rw [foldl_out get task S hout ks _ p l fun k'' hk'' hp'' ↦ hnd'.1 (hdisj _ _ _ _ hp hp'' ▸ hk'')]
      exact hin k' List.mem_cons_self s (fun p l h ↦ hs p l (h.imp_right fun h ↦ ⟨k', List.mem_cons_self, h⟩))
        p l hp
    · refine foldl_frame get task S U f0 T hdisj hU hout ks
        (fun k hk ↦ hin k (List.mem_cons_of_mem _ hk)) (task k s) hnd'.2 (fun p l h ↦ ?_) k' hk' p l hp
      rcases h with hu | ⟨k'', hk'', hp⟩
      · rw [hout k s p l fun hk ↦ hU k p l hk hu]; exact hs p l (Or.inl hu)
      · rw [hout k s p l fun hk ↦ hnd'.1 (hdisj _ _ _ _ hp hk ▸ hk'')]
        exact hs p l (Or.inr ⟨k'', List.mem_cons_of_mem _ hk'', hp⟩)

/-- **Tasks on disjoint cells.** Task `k` changes only its cells `S k`, and there writes `T`'s
values when its cells still hold `f0`'s. Then a run of distinct tasks from a state holding `f0` on
their cells leaves each task's cells with `T`. -/
theorem foldl_disjoint {σ ι : Type} (get : σ → Buf) (task : ι → σ → σ) (S : ι → Nat → Nat → Prop)
    (f0 T : Buf) (hdisj : ∀ a b p l, S a p l → S b p l → a = b)
    (hout : ∀ k s p l, ¬ S k p l → get (task k s) p l = get s p l) (ks : List ι)
    (hin : ∀ k ∈ ks, ∀ s, (∀ p l, S k p l → get s p l = f0 p l) →
      ∀ p l, S k p l → get (task k s) p l = T p l) (s : σ) (hnd : ks.Nodup)
    (hs : ∀ k ∈ ks, ∀ p l, S k p l → get s p l = f0 p l) :
    ∀ k ∈ ks, ∀ p l, S k p l → get (ks.foldl (fun s k ↦ task k s) s) p l = T p l :=
  foldl_frame get task S (fun _ _ ↦ False) f0 T hdisj (fun _ _ _ _ h ↦ h) hout ks
    (fun k hk s hs' ↦ hin k hk s fun p l h ↦ hs' p l (Or.inr h)) s hnd
    (fun p l h ↦ h.elim False.elim fun ⟨k, hk, hp⟩ ↦ hs k hk p l hp)

end ProverAsm.Model.Ntt

end
