module

public import X86.Spec.Alloc

/-!
# `Reg0` through the allocator's contracts

`R0 d` (definitionally `SOCModel.Reg0`): no registry entry at a byte that is not data memory.

What the contracts give:
- `malloc`, `calloc`, `posix_memalign` keep `R0` when the requested size is nonzero (`r0_malloc`, `r0_calloc`,
  `r0_posixMemalign`). At size zero the new entry's address need not be data memory: `Fresh` says nothing of a block
  of no bytes.
- `free` of null keeps it (`r0_freeNull`); `free` of a live block keeps it only if no other entry lies inside the
  block (`r0_free`, hypothesis `hin`): the contract unmaps the block's bytes and keeps every other entry.
- `realloc` with a nonnull old block keeps it under the same hypothesis on the old block (`r0_realloc`); with a null
  old block it is `malloc` (`r0_reallocNull`: the null address is never live, `AllocModel.live_null`).

`Alloc.RegInv` (every live block's first byte and its bytes data memory, no other entry inside it; the end statement
assumes it at its entry) implies `R0` and holds the missing fact; it is kept by the three allocations at nonzero size,
by `free`, and by `realloc` (`regInv_malloc`, ..., `regInv_realloc'`).
-/

namespace X86.Pilot.Reg0Alloc

open X86 X86.Alloc X86.AllocModel

@[expose] public section

/-! ## Kit -/

theorem none_of_kept {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (hq : d'.get? q = none) : d.get? q = none := by
  cases e : d.get? q with
  | none => rfl
  | some v =>
    have := hk q (by rw [e]; rfl)
    rw [hq] at this
    exact absurd this (by decide)

theorem kept_of_out {d d' : DataMem} {R : BitVec 64 → Prop}
    (hk : ∀ q, ¬R q → (d.get? q).isSome → (d'.get? q).isSome)
    {q : BitVec 64} (hr : ¬R q) (hq : d'.get? q = none) : d.get? q = none := by
  cases e : d.get? q with
  | none => rfl
  | some v =>
    have := hk q hr (by rw [e]; rfl)
    rw [hq] at this
    exact absurd this (by decide)

theorem kept_of_false {d d' : DataMem} (hk : ∀ q, ¬False → (d.get? q).isSome → (d'.get? q).isSome) : Kept d d' :=
  fun q h => hk q id h

theorem ofNat_sub (p q : BitVec 64) : p + BitVec.ofNat 64 (q - p).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem mapped_at {d : DataMem} {p : BitVec 64} {n : Nat} (h : Mapped d p n) {q : BitVec 64} (hq : InRange p n q) :
    (d.get? q).isSome := by
  have := h _ hq
  rwa [ofNat_sub] at this

theorem start_of_mapped {d : DataMem} {p : BitVec 64} {n : Nat} (h : Mapped d p n) (hn : n ≠ 0) :
    (d.get? p).isSome := by
  have := h 0 (by omega)
  simpa using this

theorem inRange_self (p : BitVec 64) {n : Nat} (hn : n ≠ 0) : InRange p n p := by
  unfold InRange
  rw [BitVec.sub_self]
  simp only [BitVec.toNat_zero]
  omega

/-- Two ranges sharing a byte: one holds the other's first byte. -/
theorem inter {a b x : BitVec 64} {n k : Nat} (ha : InRange a n x) (hb : InRange b k x) :
    InRange a n b ∨ InRange b k a := by
  unfold InRange at *
  by_cases hle : (x - b).toNat ≤ (x - a).toNat
  · left
    have e : b - a = (x - a) - (x - b) := by bv_omega
    rw [e, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]
    omega
  · right
    have e : a - b = (x - b) - (x - a) := by bv_omega
    rw [e, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
    omega

variable [AllocModel]

/-- No registry entry at a byte that is not data memory. -/
def R0 (d : DataMem) : Prop := ∀ q, d.get? q = none → live d q = none

/-- Under `RegInv` (`Alloc.RegInv`), two distinct live blocks share no byte. -/
theorem _root_.X86.Alloc.RegInv.apart {d : DataMem} (h : RegInv d) {p p' : BitVec 64} {n n' : Nat}
    (hp : live d p = some n) (hp' : live d p' = some n') (hne : p ≠ p') {x : BitVec 64} (hx : InRange p n x)
    (hx' : InRange p' n' x) : False := by
  rcases inter hx hx' with h1 | h1
  · have := (h p n hp).2.2 p' (Ne.symm hne) h1
    rw [hp'] at this
    exact Option.some_ne_none _ this
  · have := (h p' n' hp').2.2 p hne h1
    rw [hp] at this
    exact Option.some_ne_none _ this

theorem _root_.X86.Alloc.RegInv.r0 {d : DataMem} (h : RegInv d) : R0 d := by
  intro q hq
  cases e : live d q with
  | none => rfl
  | some n =>
    have := (h q n e).1
    rw [hq] at this
    exact absurd this (by decide)

/-! ## `R0` -/

/-- The registry the same, data memory kept. -/
theorem r0_same {d d' : DataMem} (h : R0 d) (hs : Same d d') (hk : Kept d d') : R0 d' :=
  fun q hq => by rw [hs q]; exact h q (none_of_kept hk hq)

/-- An entry added at a data byte, data memory kept. -/
theorem r0_adds {d d' : DataMem} (h : R0 d) (hk : Kept d d') {p : BitVec 64} {n : Nat} (ha : Adds d d' p n)
    (hp : (d'.get? p).isSome) : R0 d' := by
  intro q hq
  by_cases e : q = p
  · subst e
    rw [hq] at hp
    exact absurd hp (by decide)
  · rw [ha.2 q e]
    exact h q (none_of_kept hk hq)

theorem r0_malloc {m m' : MachineData} (h : R0 m.dmem) (hp : MallocPost m m') (hn : (reg m .rdi).toNat ≠ 0) :
    R0 m'.dmem := by
  obtain ⟨h0, h1, hs⟩ := hp
  by_cases hr : reg m' .rax = 0
  · exact r0_same h (h0 hr).1 hs.2.1
  · obtain ⟨hf, -, ha, -⟩ := h1 hr
    exact r0_adds h hs.2.1 ha (start_of_mapped hf.2.2.1 hn)

theorem r0_calloc {m m' : MachineData} (h : R0 m.dmem) (hp : CallocPost m m')
    (hn : (reg m .rdi).toNat * (reg m .rsi).toNat ≠ 0) : R0 m'.dmem := by
  obtain ⟨h0, h1, hs⟩ := hp
  by_cases hr : reg m' .rax = 0
  · exact r0_same h (h0 hr).1 hs.2.1
  · obtain ⟨-, hf, -, -, ha, -⟩ := h1 hr
    exact r0_adds h hs.2.1 ha (start_of_mapped hf.2.2.1 hn)

theorem r0_posixMemalign {m m' : MachineData} (h : R0 m.dmem) (hp : PosixMemalignPost m m')
    (hn : (reg m .rdx).toNat ≠ 0) : R0 m'.dmem := by
  obtain ⟨h0, h1, hs⟩ := hp
  by_cases hr : (reg m' .rax).toNat % 2 ^ 32 = 0
  · obtain ⟨-, hf, -, ha, -⟩ := h0 hr
    exact r0_adds h hs.2.1 ha (start_of_mapped hf.2.2.1 hn)
  · exact r0_same h (h1 hr).1 hs.2.1

theorem r0_freeNull {m m' : MachineData} (h : R0 m.dmem) (hp : FreePost m m') (hz : reg m .rdi = 0) : R0 m'.dmem :=
  r0_same h (hp.1 hz).1 (kept_of_false (hp.1 hz).2.2.2.1)

/-- `free` keeps `R0` when no other entry lies inside the freed block (`hin`). -/
theorem r0_free {m m' : MachineData} (h : R0 m.dmem) (hpre : FreePre m) (hp : FreePost m m')
    (hin : ∀ n, live m.dmem (reg m .rdi) = some n → ∀ q, q ≠ reg m .rdi → InRange (reg m .rdi) n q →
      live m.dmem q = none) : R0 m'.dmem := by
  by_cases hz : reg m .rdi = 0
  · exact r0_freeNull h hp hz
  obtain ⟨n, hl, -⟩ := hpre.2.resolve_left hz
  obtain ⟨-, hg, hkp, -, hso⟩ := hp.2 n hl hz
  intro q hq
  by_cases e : q = reg m .rdi
  · rw [e]; exact hg
  · rw [hkp q e]
    by_cases hr : InRange (reg m .rdi) n q
    · exact hin n hl q e hr
    · exact h q (kept_of_out hso.2.1 hr hq)

/-- `realloc` of a nonnull block keeps `R0` when no other entry lies inside the old block (`hin`). -/
theorem r0_realloc {m m' : MachineData} (h : R0 m.dmem) (hpre : ReallocPre m) (hp : ReallocPost m m')
    (hnz : reg m .rdi ≠ 0)
    (hin : ∀ q, q ≠ reg m .rdi → InRange (reg m .rdi) (oldOf m) q → live m.dmem q = none) : R0 m'.dmem := by
  obtain ⟨-, hsz, -⟩ := hpre
  by_cases hr : reg m' .rax = 0
  · obtain ⟨hs, -, hso⟩ := hp.1 hr
    exact r0_same h hs (kept_of_false hso.2.1)
  obtain ⟨-, hM, -, -, -, -, -, hla, hgone, hkp, -, hso, -⟩ := hp.2 hr
  intro q hq
  by_cases ea : q = reg m' .rax
  · subst ea
    have := start_of_mapped hM (by
      intro h0
      exact hsz (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)))
    rw [hq] at this
    exact absurd this (by decide)
  by_cases ed : q = reg m .rdi
  · rw [ed]; exact hgone hnz (fun e => ea (ed.trans e))
  rw [hkp q ed ea]
  by_cases hrq : InRange (reg m .rdi) (oldOf m) q
  · exact hin q ed hrq
  · exact h q (kept_of_out hso.2.1 hrq hq)

/-- `realloc` of null keeps `R0`: it is `malloc` of a nonzero size, the null address never live. -/
theorem r0_reallocNull {m m' : MachineData} (h : R0 m.dmem) (hpre : ReallocPre m) (hp : ReallocPost m m')
    (hz : reg m .rdi = 0) : R0 m'.dmem := by
  obtain ⟨-, hsz, -⟩ := hpre
  by_cases hr : reg m' .rax = 0
  · obtain ⟨hs, -, hso⟩ := hp.1 hr
    exact r0_same h hs (kept_of_false hso.2.1)
  have hO : oldOf m = 0 := by unfold oldOf; rw [hz, live_null]; rfl
  obtain ⟨-, hM, -, -, -, -, -, -, -, hkp, -, hso, -⟩ := hp.2 hr
  rw [hO] at hso
  have hS : (reg m .rsi).toNat ≠ 0 := fun h0 => hsz (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
  intro q hq
  by_cases ea : q = reg m' .rax
  · subst ea
    have := start_of_mapped hM hS
    rw [hq] at this
    exact absurd this (by decide)
  by_cases ed : q = reg m .rdi
  · rw [ed, hz]; exact live_null _
  rw [hkp q ed ea]
  exact h q (kept_of_out hso.2.1 (fun h => Nat.not_lt_zero _ h) hq)

end

end X86.Pilot.Reg0Alloc
