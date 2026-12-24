module

public import ProverAsm.Bus.X64.Sort.Qs.Base
public import ProverAsm.Bus.X64.Sort.Move

/-!
# A turn of the cyclic partition, in memory

`partition_lomuto_branchless_cyclic`'s turn (`Model.Sort.cyc`) writes two elements of the slice: the gap `g` takes
the element at the left count `k`, then `k` takes the turn's element `x` (the slice's next, or the copy at the last
turn).

- `ElemsAt.cyc`: the slice `M` at `w` holds `cyc M k g x` after such writes, every other element kept.
- `copy_bytes`: a leaf's bytes of region `r` from `o` that its writes take from region `r'` from `o'`, word by word,
  are those bytes before the leaf.
- `usize_write`: a leaf's 8 bytes of region `r` from `o` that its writes take from one value are that value's
  `usize`.
-/

namespace ProverAsm.Bus.X64.Sort.Qs

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Statement.Commit ProverAsm.Contract.Sort ProverAsm.Model.Sort

set_option Elab.async false

@[expose] public section

/-- **A turn in memory**: the gap `g` holding the bytes `k` held (unless `g = k`), `k` holding `x`, every other
element kept: the slice holds `cyc M k g x`. -/
theorem ElemsAt.cyc {α : Type} [Inhabited α] {At : DataMem → BitVec 64 → α → Prop} {sz : Nat} (hm : Moves At sz)
    {d d' : DataMem} {w : BitVec 64} {M : List α} {k g : Nat} {x : α} (hk : k < M.length) (hg : g < M.length)
    (h : ElemsAt At sz d w M)
    (hgap : g ≠ k → ∀ t < sz, d'.get? (w + BitVec.ofNat 64 (sz * g + t)) = d.get? (w + BitVec.ofNat 64 (sz * k + t)))
    (hx : At d' (off w (sz * k)) x)
    (hrest : ∀ r < M.length, r ≠ g → r ≠ k → ∀ t < sz,
      d'.get? (w + BitVec.ofNat 64 (sz * r + t)) = d.get? (w + BitVec.ofNat 64 (sz * r + t))) :
    ElemsAt At sz d' w (cyc M k g x) := fun r hr => by
  have hr' : r < M.length := by rw [cyc_length] at hr; exact hr
  rw [← getD_eq hr, cyc_getD hk hg]
  by_cases hrk : r = k
  · subst hrk; rw [ite_eq_left rfl]; exact hx
  · rw [ite_eq_right hrk]
    by_cases hrg : r = g
    · subst hrg
      rw [ite_eq_left rfl, getD_eq hk]
      exact hm _ _ _ _ _ (h k hk) fun t ht => by simp only [off, addr_add]; exact hgap hrk t ht
    · rw [ite_eq_right hrg, getD_eq hr']
      exact hm _ _ _ _ _ (h r hr') fun t ht => by simp only [off, addr_add]; exact hrest r hr' hrg hrk t ht

section
variable [Kraken.Labels] {E : Env} {Sy : SState} {d' : DataMem}

/-- **Bytes copied by a leaf**: region `r`'s `sz` bytes from `o` that the writes take from region `r'` from `o'`, word
by word, hold region `r'`'s bytes before the leaf. -/
theorem copy_bytes
    (hmem : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) → ∀ i < n,
      d'.get? (b + BitVec.ofNat 64 i) = memByte E Sy.mem r b i)
    {r r' : Nat} {b b' : BitVec 64} {n n' o o' sz : Nat} (hr : E.regions[r]? = some (b, n))
    (hr' : E.regions[r']? = some (b', n')) (ho : o + sz ≤ n) (ho' : o' + sz ≤ n')
    (hmap : ∀ i < n', (E.mem0.get? (b' + BitVec.ofNat 64 i)).isSome)
    (hf : ∀ t < sz, findWrite r (o + t) Sy.mem = some (.load r' (o' + 8 * (t / 8)) 8, t % 8)) :
    ∀ t < sz, d'.get? (b + BitVec.ofNat 64 (o + t)) = E.mem0.get? (b' + BitVec.ofNat 64 (o' + t)) := fun t ht => by
  rw [hmem _ _ _ hr (o + t) (by omega)]
  unfold memByte
  rw [hf t ht]
  dsimp only
  rw [show (Sym.load r' (o' + 8 * (t / 8)) 8).eval E = E.load r' (o' + 8 * (t / 8)) 8 from rfl,
    byteOf_load (Nat.mod_lt _ (by decide)) (by decide), Env.base_eq hr',
    show o' + 8 * (t / 8) + t % 8 = o' + t by omega]
  have := hmap (o' + t) (by omega)
  revert this
  cases E.mem0.get? (b' + BitVec.ofNat 64 (o' + t)) <;> simp

/-- **A word written by a leaf**: region `r`'s 8 bytes from `o` that the writes take from the value `v` hold the
`usize` `v` evaluates to. -/
theorem usize_write
    (hmem : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) → ∀ i < n,
      d'.get? (b + BitVec.ofNat 64 i) = memByte E Sy.mem r b i)
    {r : Nat} {b : BitVec 64} {n o : Nat} (hr : E.regions[r]? = some (b, n)) (ho : o + 8 ≤ n) {v : Sym}
    (hf : ∀ t < 8, findWrite r (o + t) Sy.mem = some (v, t)) :
    UsizeAt d' (b + BitVec.ofNat 64 o) (v.eval E).toNat := by
  refine usizeAt_of_bytes fun t ht => ?_
  rw [addr_add, hmem _ _ _ hr (o + t) (by omega)]
  unfold memByte
  rw [hf t ht]

end

end

end ProverAsm.Bus.X64.Sort.Qs
