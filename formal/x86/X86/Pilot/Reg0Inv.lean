module

public import X86.Pilot.Reg0Alloc

/-!
# `RegInv` through the allocator's contracts

`Alloc.RegInv` (every live block's first byte and its bytes data memory, no other entry inside it) is kept by
`malloc`, `calloc` and `posix_memalign` at a nonzero size, by `free`, and by `realloc` (`regInv_realloc'`: of a
nonnull block, `regInv_realloc`, or of null, `regInv_reallocNull`, which is `malloc`). It implies `R0`
(`RegInv.r0`).
-/

namespace X86.Pilot.Reg0Alloc

open X86 X86.Alloc X86.AllocModel

@[expose] public section

/-- A byte of a range whose bytes under `C` were not data memory, under `C`, was not. -/
theorem none_at {d : DataMem} {a : BitVec 64} {n : Nat} {C : BitVec 64 → Prop}
    (hf : ∀ i < n, C (a + BitVec.ofNat 64 i) → d.get? (a + BitVec.ofNat 64 i) = none) {q : BitVec 64}
    (hq : InRange a n q) (hc : C q) : d.get? q = none := by
  have := hf _ hq (by rw [ofNat_sub]; exact hc)
  rwa [ofNat_sub] at this

theorem inRange_add (p : BitVec 64) {n i : Nat} (hi : i < n) : InRange p n (p + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm p, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

variable [AllocModel]

/-- The registry the same, data memory kept. -/
theorem regInv_same {d d' : DataMem} (h : RegInv d) (hs : Same d d') (hk : Kept d d') : RegInv d' := by
  intro p n hp
  rw [hs p] at hp
  obtain ⟨a, b, c⟩ := h p n hp
  exact ⟨hk p a, fun i hi => hk _ (b i hi), fun q hq hr => by rw [hs q]; exact c q hq hr⟩

/-- A fresh block of `N ≠ 0` bytes registered, data memory kept. -/
theorem regInv_adds {d d' : DataMem} (h : RegInv d) (hk : Kept d d') {P : BitVec 64} {N : Nat} (hN : N ≠ 0)
    (hf : Fresh d d' P N) (ha : Adds d d' P N) : RegInv d' := by
  obtain ⟨-, hfr, hM, -⟩ := hf
  have hnone : ∀ q, InRange P N q → d.get? q = none := fun q hq =>
    none_at (C := fun _ => True) (fun i hi _ => hfr i hi) hq trivial
  intro p n hp
  by_cases e : p = P
  · subst e
    rw [ha.1] at hp
    cases hp
    refine ⟨start_of_mapped hM hN, hM, fun q hq hr => ?_⟩
    rw [ha.2 q hq]
    exact h.r0 q (hnone q hr)
  · rw [ha.2 p e] at hp
    obtain ⟨a, b, c⟩ := h p n hp
    refine ⟨hk p a, fun i hi => hk _ (b i hi), fun q hq hr => ?_⟩
    by_cases eq : q = P
    · subst eq
      have h1 := mapped_at b hr
      rw [hnone q (inRange_self q hN)] at h1
      exact absurd h1 (by decide)
    · rw [ha.2 q eq]
      exact c q hq hr

theorem regInv_malloc {m m' : MachineData} (h : RegInv m.dmem) (hp : MallocPost m m')
    (hn : (reg m .rdi).toNat ≠ 0) : RegInv m'.dmem := by
  obtain ⟨h0, h1, hs⟩ := hp
  by_cases hr : reg m' .rax = 0
  · exact regInv_same h (h0 hr).1 hs.2.1
  · obtain ⟨hf, -, ha, -⟩ := h1 hr
    exact regInv_adds h hs.2.1 hn hf ha

theorem regInv_calloc {m m' : MachineData} (h : RegInv m.dmem) (hp : CallocPost m m')
    (hn : (reg m .rdi).toNat * (reg m .rsi).toNat ≠ 0) : RegInv m'.dmem := by
  obtain ⟨h0, h1, hs⟩ := hp
  by_cases hr : reg m' .rax = 0
  · exact regInv_same h (h0 hr).1 hs.2.1
  · obtain ⟨-, hf, -, -, ha, -⟩ := h1 hr
    exact regInv_adds h hs.2.1 hn hf ha

theorem regInv_posixMemalign {m m' : MachineData} (h : RegInv m.dmem) (hp : PosixMemalignPost m m')
    (hn : (reg m .rdx).toNat ≠ 0) : RegInv m'.dmem := by
  obtain ⟨h0, h1, hs⟩ := hp
  by_cases hr : (reg m' .rax).toNat % 2 ^ 32 = 0
  · obtain ⟨-, hf, -, ha, -⟩ := h0 hr
    exact regInv_adds h hs.2.1 hn hf ha
  · exact regInv_same h (h1 hr).1 hs.2.1

theorem regInv_free {m m' : MachineData} (h : RegInv m.dmem) (hpre : FreePre m) (hp : FreePost m m') :
    RegInv m'.dmem := by
  by_cases hz : reg m .rdi = 0
  · exact regInv_same h (hp.1 hz).1 (kept_of_false (hp.1 hz).2.2.2.1)
  obtain ⟨N, hl, -⟩ := hpre.2.resolve_left hz
  obtain ⟨-, hg, hkp, -, hso⟩ := hp.2 N hl hz
  have kpt : ∀ q, ¬InRange (reg m .rdi) N q → (m.dmem.get? q).isSome → (m'.dmem.get? q).isSome := hso.2.1
  intro p n hp'
  have ep : p ≠ reg m .rdi := fun e => by rw [e, hg] at hp'; exact Option.some_ne_none _ hp'.symm
  rw [hkp p ep] at hp'
  obtain ⟨a, b, c⟩ := h p n hp'
  have out : ∀ x, InRange p n x → ¬InRange (reg m .rdi) N x := fun x hx hx' => h.apart hp' hl ep hx hx'
  have hns : ¬InRange (reg m .rdi) N p := fun h0 => by
    have := (h (reg m .rdi) N hl).2.2 p ep h0
    rw [hp'] at this
    exact Option.some_ne_none _ this
  refine ⟨kpt p hns a, fun i hi => kpt _ (out _ (inRange_add p hi)) (b i hi), fun q hq hr => ?_⟩
  by_cases eq : q = reg m .rdi
  · rw [eq]; exact hg
  · rw [hkp q eq]; exact c q hq hr

/-- `realloc` of a nonnull block. -/
theorem regInv_realloc {m m' : MachineData} (h : RegInv m.dmem) (hpre : ReallocPre m) (hp : ReallocPost m m')
    (hnz : reg m .rdi ≠ 0) : RegInv m'.dmem := by
  obtain ⟨-, hsz, ho⟩ := hpre
  by_cases hr : reg m' .rax = 0
  · obtain ⟨hs, -, hso⟩ := hp.1 hr
    exact regInv_same h hs (kept_of_false hso.2.1)
  obtain ⟨O, hl, -⟩ := ho.resolve_left hnz
  have hO : oldOf m = O := by unfold oldOf; rw [hl]; rfl
  obtain ⟨-, hM, -, -, -, hnew, -, hla, hgone, hkp, -, hso, -⟩ := hp.2 hr
  rw [hO] at hnew hso
  have kpt : ∀ q, ¬InRange (reg m .rdi) O q → (m.dmem.get? q).isSome → (m'.dmem.get? q).isSome := hso.2.1
  have hS : (reg m .rsi).toNat ≠ 0 := fun h0 => hsz (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
  have inner0 : ∀ q, q ≠ reg m .rdi → InRange (reg m .rdi) O q → live m.dmem q = none := (h _ O hl).2.2
  have hnone : ∀ q, InRange (reg m' .rax) (reg m .rsi).toNat q → ¬InRange (reg m .rdi) O q →
      m.dmem.get? q = none :=
    fun q hq hc => none_at (C := fun x => ¬InRange (reg m .rdi) O x) hnew hq hc
  intro p n hp'
  by_cases ea : p = reg m' .rax
  · subst ea
    rw [hla] at hp'
    cases hp'
    refine ⟨start_of_mapped hM hS, hM, fun q hq hr => ?_⟩
    by_cases ed : q = reg m .rdi
    · rw [ed]; exact hgone hnz (fun e => hq (ed.trans e))
    rw [hkp q ed hq]
    by_cases hro : InRange (reg m .rdi) O q
    · exact inner0 q ed hro
    · exact h.r0 q (hnone q hr hro)
  have ed : p ≠ reg m .rdi := fun e => by
    rw [e, hgone hnz (fun e' => ea (e.trans e'))] at hp'
    exact Option.some_ne_none _ hp'.symm
  rw [hkp p ed ea] at hp'
  obtain ⟨a, b, c⟩ := h p n hp'
  have out : ∀ x, InRange p n x → ¬InRange (reg m .rdi) O x := fun x hx hx' => h.apart hp' hl ed hx hx'
  have hns : ¬InRange (reg m .rdi) O p := fun h0 => by
    have := inner0 p ed h0
    rw [hp'] at this
    exact Option.some_ne_none _ this
  refine ⟨kpt p hns a, fun i hi => kpt _ (out _ (inRange_add p hi)) (b i hi), fun q hq hr => ?_⟩
  by_cases eqa : q = reg m' .rax
  · exfalso
    have h1 := mapped_at b hr
    rw [hnone q (eqa ▸ inRange_self _ hS) (out q hr)] at h1
    exact absurd h1 (by decide)
  by_cases eqd : q = reg m .rdi
  · rw [eqd]; exact hgone hnz (fun e => eqa (eqd.trans e))
  · rw [hkp q eqd eqa]; exact c q hq hr

/-- `realloc` of null: a fresh block registered, the null address never live. -/
theorem regInv_reallocNull {m m' : MachineData} (h : RegInv m.dmem) (hpre : ReallocPre m) (hp : ReallocPost m m')
    (hz : reg m .rdi = 0) : RegInv m'.dmem := by
  obtain ⟨-, hsz, -⟩ := hpre
  by_cases hr : reg m' .rax = 0
  · obtain ⟨hs, -, hso⟩ := hp.1 hr
    exact regInv_same h hs (kept_of_false hso.2.1)
  have hO : oldOf m = 0 := by unfold oldOf; rw [hz, live_null]; rfl
  obtain ⟨hnw, hM, hap, -, -, hnew, -, hla, -, hkp, -, hso, hwas⟩ := hp.2 hr
  rw [hO] at hnew hso
  have nr : ∀ q, ¬InRange (reg m .rdi) 0 q := fun q h => Nat.not_lt_zero _ h
  have hS : (reg m .rsi).toNat ≠ 0 := fun h0 => hsz (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
  have hne : reg m' .rax ≠ reg m .rdi := by rw [hz]; exact hr
  refine regInv_adds h (fun q hq => hso.2.1 q (nr q) hq) hS ⟨hnw, fun i hi => hnew i hi (nr _), hM, hap⟩
    ⟨hla, fun q hq => ?_, hwas hne⟩
  by_cases e : q = reg m .rdi
  · rw [e, hz, live_null, live_null]
  · exact hkp q e hq

/-- **`realloc`**, of null or of a live block. -/
theorem regInv_realloc' {m m' : MachineData} (h : RegInv m.dmem) (hpre : ReallocPre m) (hp : ReallocPost m m') :
    RegInv m'.dmem := by
  by_cases hz : reg m .rdi = 0
  · exact regInv_reallocNull h hpre hp hz
  · exact regInv_realloc h hpre hp hz

end

end X86.Pilot.Reg0Alloc
