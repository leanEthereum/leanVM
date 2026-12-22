module

public import ProverAsm.Bus.X64.Balance.Forms.Bytes

/-!
# `prove_balance`'s forms: the cuts' regions are `RegOk`

`c0`'s seven regions are the frame, the result and the GOT slots (`c0_reg`); a cut with them, then the spans
(region 7, base ghost 29) and regions within blocks, is `RegOk` with the entry regions `1` to `7` (`regOk_of`).
-/

namespace ProverAsm.Bus.X64.Balance.Forms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance

@[expose] public section

/-- The entry regions of the cuts: the result, the GOT slots, the spans. -/
def entryRs : List Nat := [1, 2, 3, 4, 5, 6, 7]

theorem c0_rs : c0.rs = [(17, fsz + 72), (5, 120), (18, 8), (19, 8), (20, 8), (21, 8), (22, 8)] := rfl

theorem c0_labels : c0.labels =
    [(gotLabel "malloc", 2), (gotLabel "free", 3), (gotLabel "memcpy", 4), (gotLabel "memset", 5),
      (gotLabel "syscall", 6)] := rfl

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- A GOT region's base is its slot's address. -/
theorem got_base (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st) {l : Label} {r : Nat} {b : BitVec 64} {n : Nat}
    (hl : A.labels.lookup (gotLabel l) = some r) (hb : (A.regions g)[r]? = some (b, n)) : b = gotAddr l := by
  have hb' : (A.envAt k g st.data).regions[r]? = some (b, n) := hb
  rw [← Env.base_eq hb']
  exact hA.m.labels _ _ hl

/-- **`c0`'s regions**, in a cut that starts with them: the frame, or the entry's bytes. -/
theorem c0_reg (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st)
    {ext : List (Nat × Nat)} (hrs : A.rs = c0.rs ++ ext) (hlab : A.labels = c0.labels) {r : Nat} (hr : r < 7)
    {b : BitVec 64} {n : Nat} (hb : (A.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 fsz ∧ n = fsz + 72) ∨
      (r ≠ 0 ∧ ∀ i < n, EntryByte σ0 S m0 (b + BitVec.ofNat 64 i)) := by
  have hget := hb
  rw [Cut.regions_get, hrs, List.getElem?_append_left (by rw [c0_rs]; exact hr), c0_rs] at hget
  have hl : ∀ {l : Label} {j : Nat}, c0.labels.lookup (gotLabel l) = some j →
      A.labels.lookup (gotLabel l) = some j := fun h => by rw [hlab]; exact h
  match r, hr, hget with
  | 0, _, hget =>
    simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hget
    obtain ⟨rfl, rfl⟩ := hget
    exact .inl ⟨rfl, base17 hA, rfl⟩
  | 1, _, hget =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hget
    obtain ⟨rfl, rfl⟩ := hget
    have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
    exact .inr ⟨by decide, fun i hi => h5 ▸ entry_res h hi⟩
  | 2, _, hget =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hget
    obtain ⟨-, rfl⟩ := hget
    rw [got_base hA (hl (l := "malloc") rfl) hb]
    exact .inr ⟨by decide, fun i hi => entry_got h (by decide) hi⟩
  | 3, _, hget =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hget
    obtain ⟨-, rfl⟩ := hget
    rw [got_base hA (hl (l := "free") rfl) hb]
    exact .inr ⟨by decide, fun i hi => entry_got h (by decide) hi⟩
  | 4, _, hget =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hget
    obtain ⟨-, rfl⟩ := hget
    rw [got_base hA (hl (l := "memcpy") rfl) hb]
    exact .inr ⟨by decide, fun i hi => entry_got h (by decide) hi⟩
  | 5, _, hget =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hget
    obtain ⟨-, rfl⟩ := hget
    rw [got_base hA (hl (l := "memset") rfl) hb]
    exact .inr ⟨by decide, fun i hi => entry_got h (by decide) hi⟩
  | 6, _, hget =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hget
    obtain ⟨-, rfl⟩ := hget
    rw [got_base hA (hl (l := "syscall") rfl) hb]
    exact .inr ⟨by decide, fun i hi => entry_got h (by decide) hi⟩

/-- **A cut's regions are `RegOk`**: `c0`'s, then (if any) the spans (base ghost 29, 96 bytes), then regions within
blocks of `L`. -/
theorem regOk_of (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st)
    {ext : List (Nat × Nat)} (hrs : A.rs = c0.rs ++ ext) (hlab : A.labels = c0.labels)
    (hsp : ∀ x, ext[0]? = some x → x = (29, 96) ∧ g 29 = spansAt m0) {L : List (BitVec 64 × Nat)}
    (hblk : ∀ r b n, 8 ≤ r → (A.regions g)[r]? = some (b, n) →
      ∃ x ∈ L, x.1.toNat ≤ b.toNat ∧ b.toNat + n ≤ x.1.toNat + x.2) :
    RegOk σ0 S m0 A entryRs g L := by
  intro r b n hb
  rcases Nat.lt_or_ge r 7 with h7 | h7
  · rcases c0_reg h hA hrs hlab h7 hb with h0 | ⟨h0, he⟩
    · exact .inl h0
    · exact .inr (.inl ⟨h0, by simp only [entryRs, List.mem_cons, List.not_mem_nil]; omega, he⟩)
  · rcases Nat.lt_or_ge r 8 with h8 | h8
    · obtain rfl : r = 7 := by omega
      have hget := hb
      rw [Cut.regions_get, hrs, List.getElem?_append_right (by rw [c0_rs]; rfl)] at hget
      obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp hget
      obtain ⟨rfl, h29⟩ := hsp x hx
      simp only [Prod.mk.injEq] at hxe
      obtain ⟨rfl, rfl⟩ := hxe
      exact .inr (.inl ⟨by decide, by decide, fun i hi => h29 ▸ entry_spans h hi⟩)
    · refine .inr (.inr ⟨by omega, fun hm => ?_, hblk r b n h8 hb⟩)
      simp only [entryRs, List.mem_cons, List.not_mem_nil, or_false] at hm
      omega

end

end

end ProverAsm.Bus.X64.Balance.Forms
