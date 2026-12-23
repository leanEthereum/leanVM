module

public import ProverAsm.Commit.X64.Absorb.ABuilder

/-!
# The builder before its first absorb, across the fragment's calls

`new`'s builder (`builder0`, its flags not initialized) stays in place while the fragment calls `standard`,
`malloc` and the windows' code: a memory that keeps the old one's data memory and agrees with it on the
builder's regions (`builderRegions`) holds the same builder (`builderAt_agree`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Absorb
open ProverAsm.Commit.X64.Finish

@[expose] public section

/-- **The builder in a memory that agrees on its regions**: `st` at `p` with the flags `fp` in `d`; `d'` agrees
with it on the builder's regions, its flags' included; the nodes `st` holds are in place. -/
theorem builderAt_agree {d d' : DataMem} {p np up : BitVec 64} {ups : List (BitVec 64)} {lanes : Nat}
    {st : Builder} {fp : Option (BitVec 64 × Nat)} (hB : BuilderAt d p lanes st np up ups fp)
    (ha : ∀ a, InRegions (builderRegions p np up ups fp st) a → d'.get? a = d.get? a)
    (hn : ∀ j i v, st.cut ≤ j → j ≤ Nat.log2 st.numLeaves → i < st.width j → st.nodes j i = some v →
      BytesAt d' (off np (32 * (flatStart st.numLeaves j - flatStart st.numLeaves st.cut + i)))
        (LeanVM.Protocol.KeccakHash.digestBytes v)) :
    BuilderAt d' p lanes st np up ups fp := by
  have hp : ∀ i < 328, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) := fun i hi =>
    ha _ ⟨(p, builderBytes), List.mem_cons_self, Absorb.inRange_add hi (by omega)⟩
  have hb : ∀ i < 328, (i < 288 ∨ 312 ≤ i) →
      d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) := fun i hi _ => hp i hi
  obtain ⟨hlanes, ⟨K, hK, hK62⟩, hcut, hleaf, ⟨cap, v0, v8, v16, hcap⟩, u248, u256, u264, u312, u320, hnw, hmap, -,
    u272, u280, hlen, hcs, hw304⟩ := hB
  refine ⟨hlanes, ⟨K, hK, hK62⟩, hcut, leafHasherAt_tr hb hleaf, ?_, usize_tr hb (by omega) u248,
    usize_tr hb (by omega) u256, usize_tr hb (by omega) u264, usize_tr hb (by omega) u312,
    usize_tr hb (by omega) u320, hnw, fun i hi => ?_, hn,
    usize_tr hb (by omega) u272, usize_tr hb (by omega) u280, hlen, fun j hj => ?_, ?_⟩
  · refine ⟨cap, usize_tr hb (by omega) v0, ?_, ?_, hcap.1, hcap.2⟩
    · rw [off_off] at v8 ⊢; exact usize_tr hb (by omega) v8
    · rw [off_off] at v16 ⊢; exact usize_tr hb (by omega) v16
  · -- the nodes' buffer is a region
    have := hnw; unfold NoWrap at this
    rw [ha _ ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Absorb.inRange_add hi (by omega)⟩]
    exact hmap i hi
  · have hL : ups.length ≤ 63 := by
      have := Nat.log2_le_self st.numLeaves
      rw [hK, Nat.log2_two_pow] at hlen; omega
    obtain ⟨c0, c8, cu⟩ := hcs j hj
    have hR : ∀ {b : BitVec 64} {o w : Nat} {v : Nat}, (b, w) ∈ builderRegions p np up ups fp st →
        o + 8 ≤ w → w < 2 ^ 64 → UsizeAt d (off b o) v → UsizeAt d' (off b o) v := by
      intro b o w v hr hle h64 h
      exact ProverAsm.Bus.X64.UsizeAt.of_eq h fun i hi => by
        simp only [off]; rw [addr_add]
        exact ha _ ⟨(b, w), hr, Absorb.inRange_add (by omega) (by omega)⟩
    have hup : (up, 16 * ups.length) ∈ builderRegions p np up ups fp st := by
      simp [builderRegions]
    refine ⟨hR hup (by omega) (by omega) c0, hR hup (by omega) (by omega) c8, fun u hu' => ?_⟩
    have hupj : (ups[j], 8 * unitCount st j) ∈ builderRegions p np up ups fp st := by
      simp only [builderRegions]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]⟩))))
    have hucb : unitCount st j ≤ st.numLeaves / 1024 + 1 := by
      unfold unitCount Builder.width
      rw [show unitNodes = 1024 from rfl]
      have := Nat.shiftRight_le st.numLeaves j
      omega
    have : st.numLeaves ≤ 2 ^ 62 := hK ▸ Nat.pow_le_pow_right (by decide) hK62
    exact hR hupj (by omega) (by omega) (cu u hu')
  · have hw : ∀ {v : Nat}, ProverAsm.Runtime.WordAt d (off p 304) 4 v → ProverAsm.Runtime.WordAt d' (off p 304) 4 v :=
      fun h => h.of_agree fun i hi => by
        simp only [off]; rw [addr_add]
        exact hp _ (by omega)
    cases fp with
    | none => exact hw hw304
    | some f =>
      obtain ⟨f, n⟩ := f
      obtain ⟨w, u0, u8, hm⟩ := hw304
      have hu : ∀ {o v : Nat}, o + 8 ≤ 328 → UsizeAt d (off p o) v → UsizeAt d' (off p o) v := fun ho h =>
        ProverAsm.Bus.X64.UsizeAt.of_eq h fun i hi => by
          simp only [off]; rw [addr_add]; exact hp _ (by omega)
      refine ⟨hw w, hu (by decide) u0, hu (by decide) u8, fun i hi => ?_⟩
      rw [ha _ ⟨(f, n), by simp [builderRegions], Absorb.inRange_add hi (by have := u8.1; omega)⟩]
      exact hm i hi

end

end ProverAsm.Commit.X64.Keep
