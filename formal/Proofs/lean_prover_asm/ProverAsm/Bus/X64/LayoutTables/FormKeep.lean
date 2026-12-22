module

public import ProverAsm.Bus.X64.LayoutTables.Contract
public import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# A `Form` kept across a call

A `Form`'s tree reads only its blocks (`Node.blocks`: each node's bytes, each key's buffer) and its 24 bytes
of header. So a form holds in a later memory that agrees with the earlier one on its blocks, with its header
moved anywhere the same 24 bytes are (`FormAt.move`, `FormsAt.move`): a form moved into a `Vec` keeps its
tree, and a call that writes none of its blocks keeps it (`NodeAt.of_same`).
-/

namespace ProverAsm.Bus.X64.LayoutTables

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Model.Layout.Verifier LeanVM.Parameters

@[expose] public section

/-- The `n` bytes from `a` are as in `d` in `d'`. -/
def Same (d d' : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

variable {d d' : DataMem}

/-- Part of a range that agrees. -/
theorem Same.sub {a : BitVec 64} {n : Nat} (h : Same d d' a n) {k m : Nat} (hk : k + m ≤ n) :
    Same d d' (off a k) m := fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h (k + i) (by omega)

/-- Bytes moved: the bytes at `a'` in `d'` are those at `a` in `d`. -/
theorem BytesAt.move {a a' : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hm : ∀ i < bs.length, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    BytesAt d' a' bs := fun i hi => (hm i hi).trans (h i hi)

theorem UsizeAt.move {a a' : BitVec 64} {n : Nat} (h : UsizeAt d a n)
    (hm : ∀ i < 8, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    UsizeAt d' a' n :=
  ⟨h.1, BytesAt.move h.2 fun i hi => hm i (by
    simp only [toUInt64_eq, NativeRustcX64.Hasher.wordBytes_ofBitVec, List.length_map,
      List.length_range] at hi
    exact hi)⟩

theorem UsizeAt.of_same {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) (he : Same d d' a 8) :
    UsizeAt d' a n :=
  UsizeAt.move h he

theorem WordAt.of_same {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) (he : Same d d' a n) :
    WordAt d' a n v := by
  refine ⟨fun i hi => by rw [he i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [he i (List.mem_range.mp hi)]

theorem EsAt.of_same {a : BitVec 64} {x : E} (h : EsAt d a [x]) (he : Same d d' a 24) : EsAt d' a [x] :=
  ⟨h.1, BytesAt.move h.2 fun i hi => he i (by simpa [E_toBytes_length] using hi)⟩

/-- A `Vec`'s header moved: its 24 bytes at `a'` in `d'` as at `a` in `d`. -/
theorem VecHdrAt.move {a a' : BitVec 64} {b : Buf} {n : Nat} (h : VecHdrAt d a b n)
    (hm : ∀ i < 24, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : VecHdrAt d' a' b n := by
  have hm' : ∀ k, k + 8 ≤ 24 → ∀ i < 8,
      d'.get? (off a' k + BitVec.ofNat 64 i) = d.get? (off a k + BitVec.ofNat 64 i) := fun k hk i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm (k + i) (by omega)
  exact ⟨UsizeAt.move h.1 fun i hi => by simpa using hm' 0 (by decide) i hi, UsizeAt.move h.2.1 (hm' 8 (by decide)),
    UsizeAt.move h.2.2.1 (hm' 16 (by decide)), h.2.2.2⟩

theorem VecHdrAt.of_same {a : BitVec 64} {b : Buf} {n : Nat} (h : VecHdrAt d a b n) (he : Same d d' a 24) :
    VecHdrAt d' a b n :=
  VecHdrAt.move h he

/-- A `Vec<usize>` whose header and buffer agree. -/
theorem UsizesAt.move {a a' : BitVec 64} {b : Buf} {xs : List Nat} (h : UsizesAt d a b xs)
    (hm : ∀ i < 24, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hb : ∀ p ∈ b.block 8, Same d d' p.1 p.2) : UsizesAt d' a' b xs := by
  obtain ⟨hv, hel⟩ := h
  refine ⟨VecHdrAt.move hv hm, fun i hi => ?_⟩
  have hle := hv.2.2.2.1
  have hc : b.cap ≠ 0 := by omega
  have hbk : Same d d' b.ptr (8 * b.cap) := hb (b.ptr, 8 * b.cap) (by simp [Buf.block, hc])
  exact UsizeAt.of_same (hel i hi) (hbk.sub (by omega))

namespace Node

theorem blocks_mk (a : BitVec 64) (keys : List (Buf × List Nat × E)) (edges : List Node) :
    (Node.mk a keys edges).blocks = (a, size edges) :: keys.flatMap (·.1.block 8) ++
      (edges.attach.map fun ⟨c, _⟩ ↦ c.blocks).flatten := by
  rw [Node.blocks]

theorem size_ge (edges : List Node) : 544 ≤ size edges := by
  unfold size; split <;> omega

end Node

/-- **A node kept**: a later memory that agrees on the subtree's blocks holds the same node. -/
theorem NodeAt.of_same : ∀ {h : Nat} {par : Option (BitVec 64 × Nat)} (n : Node), NodeAt d h par n →
    (∀ p ∈ n.blocks, Same d d' p.1 p.2) → NodeAt d' h par n
  | h, par, .mk a keys edges, hn, he => by
    have hnode : Same d d' a (Node.size edges) := he (a, Node.size edges) (by rw [Node.blocks_mk]; exact List.mem_cons_self ..)
    have hsz := Node.size_ge edges
    have hpart : ∀ k m, k + m ≤ 544 → Same d d' (off a k) m := fun k m hk => hnode.sub (by omega)
    unfold NodeAt at hn ⊢
    obtain ⟨hlen, hw, hpar, hkeys, hleaf, hint⟩ := hn
    refine ⟨hlen, WordAt.of_same hw (hpart 538 2 (by decide)), ?_, fun i hi => ?_, hleaf, fun h0 => ?_⟩
    · match par, hpar with
      | none, hpar => exact UsizeAt.of_same hpar (by simpa using hpart 0 8 (by decide))
      | some (p, j), hpar => exact ⟨UsizeAt.of_same hpar.1 (by simpa using hpart 0 8 (by decide)),
          WordAt.of_same hpar.2 (hpart 536 2 (by decide))⟩
    · obtain ⟨hk, hv⟩ := hkeys i hi
      refine ⟨UsizesAt.move hk (fun t ht => hpart (8 + 24 * i) 24 (by omega) t ht) fun p hp => he p ?_,
        EsAt.of_same hv (hpart (272 + 24 * i) 24 (by omega))⟩
      rw [Node.blocks_mk]
      exact List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨keys[i], List.getElem_mem hi, hp⟩))
    · obtain ⟨hel, hedges⟩ := hint h0
      have h640 : Node.size edges = 640 := by
        unfold Node.size
        split
        · rename_i he0; rw [he0] at hel; simp at hel
        · rfl
      refine ⟨hel, fun j hj => ⟨UsizeAt.of_same (hedges j hj).1 (hnode.sub (by omega)), ?_⟩⟩
      exact NodeAt.of_same edges[j] (hedges j hj).2 fun p hp => he p (by
        rw [Node.blocks_mk]
        refine List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatten.mpr ?_))
        exact ⟨edges[j].blocks, List.mem_map.mpr ⟨⟨edges[j], List.getElem_mem hj⟩, List.mem_attach _ _, rfl⟩,
          hp⟩)
termination_by _ _ n => n
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem hj)
  simp only [Node.mk.sizeOf_spec]
  omega

/-- **A form moved and kept**: its 24 bytes of header at `a'` in `d'` as at `a` in `d`, and its blocks
agreeing. -/
theorem FormAt.move {a a' : BitVec 64} {f : FormRs} {t : Option Node} (h : FormAt d a f t)
    (hm : ∀ i < 24, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (he : ∀ p ∈ formBlocks t, Same d d' p.1 p.2) : FormAt d' a' f t := by
  have hm' : ∀ k, k + 8 ≤ 24 → ∀ i < 8,
      d'.get? (off a' k + BitVec.ofNat 64 i) = d.get? (off a k + BitVec.ofNat 64 i) := fun k hk i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm (k + i) (by omega)
  match t, h with
  | none, ⟨h0, h16, hf⟩ => exact ⟨UsizeAt.move h0 fun i hi => by simpa using hm' 0 (by decide) i hi,
      UsizeAt.move h16 (hm' 16 (by decide)), hf⟩
  | some n, ⟨ht, h0, h8, h16, hn, hen⟩ => exact ⟨ht, UsizeAt.move h0 fun i hi => by simpa using hm' 0 (by decide) i hi,
      UsizeAt.move h8 (hm' 8 (by decide)), UsizeAt.move h16 (hm' 16 (by decide)), NodeAt.of_same n hn he, hen⟩

/-- **A `Vec<Form>`'s header moved** in one memory: its forms stay where its buffer is. -/
theorem FormsAt.move {a a' : BitVec 64} {fs : List FormRs} {s : FormsShape} (h : FormsAt d a fs s)
    (hm : ∀ i < 24, d.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : FormsAt d a' fs s :=
  ⟨VecHdrAt.move h.1 hm, h.2⟩

end

end ProverAsm.Bus.X64.LayoutTables
