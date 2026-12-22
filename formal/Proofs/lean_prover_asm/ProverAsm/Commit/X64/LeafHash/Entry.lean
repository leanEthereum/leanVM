module

public import ProverAsm.Commit.X64.LeafHash.Basic

/-!
# `LeafHasher::hash`: the entry cut and the frame's geometry

`wf_entry`, `at_entry`: the entry cut (`entry`: the frame, the hasher, the GOT slots) is well formed
and the machine at the function's address is at it, from the precondition (`Pre`). `unchanged`:
a byte outside the stack and the digests is as at the entry while `Fr` holds; `bufAt_callee`,
`gotAt_callee`: a callee's view of a buffer and of the GOT slots, its stack inside the caller's.
-/

namespace ProverAsm.Commit.X64.LeafHash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Keccak

public section

/-! ## The stack -/

section
variable [Kraken.Labels] {c : Call}

/-- The stack's numbers: the entry RSP, the stack below it, the frame's base. -/
theorem Pre.rsp (hp : Pre c) :
    c.n = 16640 + max (hashManyStack c.S) c.S ∧ fsz = 16640 ∧ c.n ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 ∧
      (stackOf c.m0 c.n).toNat = (rspOf c.m0).toNat - c.n ∧
      (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat = (rspOf c.m0).toNat - fsz := by
  have hn : c.n = 16640 + max (hashManyStack c.S) c.S := rfl
  obtain ⟨h1, h2, -⟩ := hp.stack
  have hfs : fsz = 16640 := rfl
  have : fsz ≤ c.n := by rw [hn, hfs]; exact Nat.le_add_right _ _
  refine ⟨hn, hfs, h1, h2, ?_, ?_⟩
  · unfold stackOf
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (rspOf c.m0).isLt
    have : c.n < 2 ^ 64 := by omega
    omega
  · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (rspOf c.m0).isLt
    omega

/-- A buffer apart from the stack and the return address is apart from bytes within them. -/
theorem Pre.apart_in (hp : Pre c) {a : BitVec 64} {len : Nat} (h : BufAt c.m0 c.n a len)
    {b : BitVec 64} {m : Nat} (h1 : (rspOf c.m0).toNat - c.n ≤ b.toNat) (h2 : b.toNat + m ≤ (rspOf c.m0).toNat + 8) :
    Apart a len b m := by
  have := hp.rsp
  have hap := h.2.2
  unfold Apart at hap ⊢
  omega

/-- A byte of the stack below the entry RSP and the return address is mapped at the entry. -/
theorem Pre.stack_mapped (hp : Pre c) {p : BitVec 64} (h1 : (rspOf c.m0).toNat - c.n ≤ p.toNat)
    (h2 : p.toNat < (rspOf c.m0).toNat + 8) : (c.m0.dmem.get? p).isSome := by
  obtain ⟨hn, hfs, hle, hlt, hst, -⟩ := hp.rsp
  have := hp.stack.2.2 (p.toNat - ((rspOf c.m0).toNat - c.n)) (by omega)
  have hst' : (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat = (rspOf c.m0).toNat - c.n := hst
  rwa [show rspOf c.m0 - BitVec.ofNat 64 c.n + BitVec.ofNat 64 (p.toNat - ((rspOf c.m0).toNat - c.n)) = p from
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega), hst']; omega)] at this

end

/-! ## The entry -/

section
variable [Host] {k : Nat} {c : Call}

/-- The entry's ghosts: the frame's base, the hasher, the slots. -/
theorem entry_ghosts (m0 : MachineData) :
    entryG m0 fsz (gotLabs syms) 17 = rspOf m0 - BitVec.ofNat 64 fsz ∧
      entryG m0 fsz (gotLabs syms) Reg64.rdi.idx = reg m0 .rdi ∧
      entryG m0 fsz (gotLabs syms) 18 = gotAddr "memset" ∧
      entryG m0 fsz (gotLabs syms) 19 = gotAddr "memcpy" := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [entryG_low (by decide)]
    rfl
  · rw [entryG_low (by decide)]
    exact fixedG_reg m0 fsz .rdi
  · unfold entryG
    rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]
    rfl
  · unfold entryG
    rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]
    rfl

/-- The regions of the entry cut. -/
theorem entry_regions {g : Nat → BitVec 64} {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entry.envAt k g d).regions[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = fsz + 8) ∨ (r = 1 ∧ b = g Reg64.rdi.idx ∧ n = 224) ∨
      (r = 2 ∧ b = g 18 ∧ n = 8) ∨ (r = 3 ∧ b = g 19 ∧ n = 8) := by
  match r, h with
  | 0, h =>
    have : (some (g 17, fsz + 8) : Option (BitVec 64 × Nat)) = some (b, n) := h
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact .inl ⟨rfl, this.1.symm, this.2.symm⟩
  | 1, h =>
    have : (some (g Reg64.rdi.idx, 224) : Option (BitVec 64 × Nat)) = some (b, n) := h
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact .inr (.inl ⟨rfl, this.1.symm, this.2.symm⟩)
  | 2, h =>
    have : (some (g 18, 8) : Option (BitVec 64 × Nat)) = some (b, n) := h
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact .inr (.inr (.inl ⟨rfl, this.1.symm, this.2.symm⟩))
  | 3, h =>
    have : (some (g 19, 8) : Option (BitVec 64 × Nat)) = some (b, n) := h
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact .inr (.inr (.inr ⟨rfl, this.1.symm, this.2.symm⟩))
  | r + 4, h => exact absurd h (by simp [Cut.envAt, Cut.env, Cut.regions, entry, Cut2.entry,
      Cut.entry, gotLabs])

/-- The slots' facts. -/
theorem Pre.slot (hp : Pre c) {l : Label} (hl : l ∈ syms) :
    NoWrap (gotAddr l) 8 ∧ Mapped c.m0.dmem (gotAddr l) 8 ∧
      Apart (gotAddr l) 8 (stackOf c.m0 c.n) (c.n + 8) ∧ Apart (gotAddr l) 8 c.out (32 * c.count) := by
  obtain ⟨-, hnw, hap, har⟩ := hp.got.1 l hl
  exact ⟨hnw, GotAt.mapped hp.got hl, hap, har _ (List.mem_singleton_self _)⟩

/-- The frame's base and size. -/
theorem Pre.frame (hp : Pre c) :
    NoWrap (rspOf c.m0 - BitVec.ofNat 64 fsz) (fsz + 8) ∧
      Mapped c.m0.dmem (rspOf c.m0 - BitVec.ofNat 64 fsz) (fsz + 8) := by
  obtain ⟨hn, hfs, hle, hlt, hst, hfb⟩ := hp.rsp
  refine ⟨by unfold NoWrap; omega, fun i hi => hp.stack_mapped ?_ ?_⟩ <;>
    rw [toNat_add_ofNat _ _ (by omega), hfb] <;> omega

/-- **The entry's environment is well formed**: the frame, the hasher, the slots. -/
theorem wf_entry (hp : Pre c) : (entry.envAt k (entryG c.m0 fsz (gotLabs syms)) c.m0).WFRo := by
  obtain ⟨g17, g5, g18, g19⟩ := entry_ghosts c.m0
  obtain ⟨hn, hfs, hle, hlt, hst, hfb⟩ := hp.rsp
  obtain ⟨fnw, fmap⟩ := hp.frame
  obtain ⟨s1nw, s1map, s1ap, -⟩ := hp.slot (l := "memset") (by simp)
  obtain ⟨s2nw, s2map, s2ap, -⟩ := hp.slot (l := "memcpy") (by simp)
  obtain ⟨hmap, hnw, hhap⟩ := hp.bufH
  refine ⟨fun r b n h => ?_, fun r b n h i hi => ?_, fun r r' b b' n n' hr hne h h' => ?_⟩
  · rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [g17]; exact fnw
    · rw [g5]; exact hnw
    · rw [g18]; exact s1nw
    · rw [g19]; exact s2nw
  · rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [g17]; exact fmap i hi
    · rw [g5]; exact hmap i hi
    · rw [g18]; exact s1map i hi
    · rw [g19]; exact s2map i hi
  · have hr0 : r = 0 := by
      rcases entry_regions h with ⟨h0, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h0
      all_goals exact absurd (by subst h1; simp [entry, Cut2.entry, Cut.env, Cut.envAt, gotRo]; try exact ⟨1, by decide, rfl⟩) hr
    subst hr0
    rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [g17]
      have hap : ∀ {a : BitVec 64} {len : Nat}, Apart a len (stackOf c.m0 c.n) (c.n + 8) →
          (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat + (fsz + 8) ≤ a.toNat ∨
            a.toNat + len ≤ (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat := fun h => by
        unfold Apart at h
        rw [hst] at h
        rw [hfb]
        omega
      rcases entry_regions h' with ⟨h0, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · exact absurd h0.symm hne
      · rw [g5]; exact hap hhap
      · rw [g18]; exact hap s1ap
      · rw [g19]; exact hap s2ap
    all_goals omega

/-- The slots' words at the entry, from `GotAt`. -/
theorem entry_words (hp : Pre c) :
    ∀ w ∈ gotWords 1 syms, ∀ i < w.n,
      c.m0.dmem.get? ((entry.envAt k (entryG c.m0 fsz (gotLabs syms)) c.m0).base w.r +
        BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (entry.envAt k (entryG c.m0 fsz (gotLabs syms)) c.m0)) i) := by
  intro w hw i hi
  simp only [gotWords, List.mem_mapIdx] at hw
  obtain ⟨j, hj, rfl⟩ := hw
  have hj' : j < (gotLabs syms).length := by simpa [gotLabs] using hj
  have hb := entry_label_base (fsz := fsz) (rest := [(Reg64.rdi.idx, 224)]) (labs := gotLabs syms)
    (lw := gotWords 1 syms) (ret := 44) (ro := 1 :: gotRo 1 2) (m0 := c.m0) (k := k) hj'
  show c.m0.dmem.get? ((entry.envAt k (entryG c.m0 fsz (gotLabs syms)) c.m0).base
    (1 + 1 + j) + BitVec.ofNat 64 (0 + i)) = _
  rw [show (entry.envAt k (entryG c.m0 fsz (gotLabs syms)) c.m0).base (1 + 1 + j) =
    (Kraken.Labels.label! (gotLabs syms)[j].1).toBitVec from hb]
  simp only [Nat.zero_add, gotLabs, List.getElem_map]
  exact hp.got.byte (List.getElem_mem hj) (by simpa using hi)

/-- The entry's regions are apart from the outer memory. -/
theorem entry_out (hp : Pre c) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (entry.regions (entryG c.m0 fsz (gotLabs syms)))[r]? = some (b, n) →
      ∀ i < n, ¬c.Out (b + BitVec.ofNat 64 i) := by
  intro r b n h i hi hO
  obtain ⟨g17, g5, g18, g19⟩ := entry_ghosts c.m0
  obtain ⟨hn, hfs, hle, hlt, hst, hfb⟩ := hp.rsp
  obtain ⟨fnw, -⟩ := hp.frame
  obtain ⟨-, onw, oap⟩ := hp.bufOut
  have hout : ∀ {a : BitVec 64} {m : Nat}, NoWrap a m → Apart a m (stackOf c.m0 c.n) (c.n + 8) →
      Apart a m c.out (32 * c.count) → ∀ i < m, ¬c.Out (a + BitVec.ofNat 64 i) :=
    fun hnw hs ho i hi h => h.elim
      (fun h => not_inRange_of_apart (show Apart _ _ (stackOf c.m0 c.n) (c.n - fsz) by
        unfold Apart at hs ⊢; omega) hnw (by unfold NoWrap; rw [hst]; omega) hi h)
      (fun h => not_inRange_of_apart ho hnw onw hi h)
  rcases entry_regions (k := 0) (d := c.m0) h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
    ⟨-, rfl, rfl⟩
  · rw [g17] at hO
    rcases hO with h | h
    · unfold InRange at h
      rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by unfold NoWrap at fnw; omega), hfb, hst] at h
      omega
    · exact not_inRange_of_apart (Apart.sub (Apart.symm oap) (a' := rspOf c.m0 - BitVec.ofNat 64 fsz)
        (n' := fsz + 8) (by rw [hst, hfb]; omega) (by rw [hst, hfb]; omega)) fnw onw hi h
  · rw [g5] at hO
    exact hout hp.bufH.2.1 hp.bufH.2.2 (Apart.symm hp.apOH) i hi hO
  · rw [g18] at hO
    obtain ⟨s1nw, -, s1ap, s1o⟩ := hp.slot (l := "memset") (by simp)
    exact hout s1nw s1ap s1o i hi hO
  · rw [g19] at hO
    obtain ⟨s2nw, -, s2ap, s2o⟩ := hp.slot (l := "memcpy") (by simp)
    exact hout s2nw s2ap s2o i hi hO

/-- **The entry**: the machine at the function's address is at the entry cut. -/
theorem at_entry (hp : Pre c) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hP : P (entryG c.m0 fsz (gotLabs syms)) c.m0) :
    At2 k c.m0 fsz c.Out NoH entry P (entryG c.m0 fsz (gotLabs syms)) ⟨c.m0, Host.addrOf k⟩ :=
  At2.entry2 (wf_entry hp) (entry_words hp) (entry_out hp) hP

end

end

end ProverAsm.Commit.X64.LeafHash
