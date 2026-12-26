module

public import ProverAsm.Bus.X64.Sort.Move
public import ProverAsm.Commit.X64.Finish.Kit
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# A sort's tail call into another sort of its slice

`ipnsort` tail-calls its `quicksort`, `quicksort` its `heapsort` or its small sort: with RSP and the return address
the caller's, the callee-saved registers the caller's, the slice at RDI and its length in RSI as they were, memory
changed only on the stack. The callee's state `d1` meets the caller's `SortPre` (`tail_pre`), and the callee's
`SortPost` from `d1` is the caller's from its entry (`tail_post`, by `RtPost.trans`): the caller's own run until the
jump wrote only its frame.
-/

namespace ProverAsm.Bus.X64.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Runtime.LibcWitness (LiveApart.kept GotSlots.frame)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {α : Type} {rt : Runtime} {S sz n0 : Nat} {σ : RtState}
  {At : DataMem → BitVec 64 → α → Prop} {xs : List α} {m0 d1 : MachineData}

/-- The bytes a sort's run may have changed before its tail call: its stack, the slice of `len` elements of `sz`
bytes, unmapped bytes. -/
def Before (S sz len : Nat) (m0 : MachineData) (p : BitVec 64) : Prop :=
  scratch m0 S p ∨ InRange (reg m0 .rdi) (sz * len) p ∨ (m0.dmem.get? p).isNone

/-- The GOT slots' bytes are kept. -/
theorem got_kept (hpre : SortPre rt S σ At sz n0 xs m0) (hso : SameOutside m0.dmem d1.dmem (Before S sz xs.length m0)) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, d1.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
      m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi => hso _ fun h => by
  have hw := (hpre.1.2.2.2.2.1.1 l hl).1
  rcases h with h | h | h
  · exact hpre.1.2.2.2.2.2 l hl i hi (ProverAsm.Runtime.LibcWitness.scratch_scratchRet h)
  · exact (hpre.2.2.2.2.2.2.1.1 _ List.mem_cons_self).2.2 l hl i hi h
  · have := hw.1 i hi
    revert h this
    cases m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) <;> simp

omit [Kraken.Labels] in
/-- **A tail call keeps RSP's alignment**: a `jmp`, not a `call`, enters the callee with the caller's RSP, so 8 past a
multiple of 16 as at the caller's entry. -/
theorem tail_align (hal : (rspOf m0).toNat % 16 = 8) (hrsp : rspOf d1 = rspOf m0) : (rspOf d1).toNat % 16 = 8 := by
  rw [hrsp]; exact hal

/-- **The callee's entry** meets the caller's precondition. -/
theorem tail_pre (hpre : SortPre rt S σ At sz n0 xs m0) (hrsp : rspOf d1 = rspOf m0) (hk : Kept m0.dmem d1.dmem)
    (hso : SameOutside m0.dmem d1.dmem (Before S sz xs.length m0)) (hinv : rt.Inv σ d1.dmem)
    (hv : ElemsAt At sz d1.dmem (reg m0 .rdi) xs) (hrdi : reg d1 .rdi = reg m0 .rdi)
    (hrsi : reg d1 .rsi = reg m0 .rsi) (hdf : d1.df = false) : SortPre rt S σ At sz n0 xs d1 := by
  obtain ⟨⟨⟨hs1, hs2, hs3⟩, -, hla, hsr, hg, hgo⟩, -, hn, hn0, hend, hisz, hrg, -, hal⟩ := hpre
  have hsr' : ∀ p, scratchRet d1 S p ↔ scratchRet m0 S p := fun p => by unfold scratchRet; rw [hrsp]
  have hsc' : ∀ p, scratch d1 S p ↔ scratch m0 S p := fun p => by unfold scratch; rw [hrsp]
  refine ⟨⟨⟨by rw [hrsp]; exact hs1, by rw [hrsp]; exact hs2, by rw [hrsp]; exact hs3.of_kept hk⟩, hinv,
    LiveApart.kept hla hk, fun p h => hsr p ((hsr' p).1 h), GotSlots.frame hg (fun l hl i hi => hso _ fun h => by
      rcases h with h | h | h
      · exact hgo l hl i hi (ProverAsm.Runtime.LibcWitness.scratch_scratchRet h)
      · exact (hrg.1 _ List.mem_cons_self).2.2 l hl i hi h
      · have := (hg.1 l hl).1.1 i hi
        revert h this
        cases m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) <;> simp),
    fun l hl i hi h => hgo l hl i hi ((hsr' _).1 h)⟩,
    by rw [hrdi]; exact hv, by rw [hrsi]; exact hn, hn0, by rw [hrdi]; exact hend, hisz, ?_, hdf, tail_align hal hrsp⟩
  obtain ⟨hall, hpw⟩ := hrg
  rw [hrdi]
  refine ⟨fun r hr => ?_, hpw⟩
  obtain ⟨⟨hnw, hap⟩, hown, hga⟩ := hall r hr
  exact ⟨⟨hnw, by unfold OffStack at *; rw [hrsp]; exact hap⟩, hown, hga⟩

omit [Kraken.Labels] in
/-- A slice's bytes, `v` to `v + sz n`, lie in the slice of `N ≥ n` elements at `v0` when `v` is `sz j` past `v0` and
`j + n ≤ N`. -/
theorem inRange_sub {v0 : BitVec 64} {sz N j n : Nat} (hend : v0.toNat + sz * N < 2 ^ 64) (hj : j + n ≤ N) {p : BitVec 64}
    (h : InRange (off v0 (sz * j)) (sz * n) p) : InRange v0 (sz * N) p := by
  have h1 : sz * (j + n) ≤ sz * N := Nat.mul_le_mul_left sz hj
  rw [Nat.mul_add] at h1
  have e : (off v0 (sz * j)).toNat = v0.toNat + sz * j := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [e]; omega), e] at h
  rw [inRange_iff (by omega)]
  omega

/-- **The callee's return on a part of the slice is the caller's**: the caller's slice holds `pre ++ ys ++ post` at the
callee's entry `d1`, where the runtime is at `σc` (`h1`, from the caller's entry); the callee's `SortPost` of `ys`, at
`sz |pre|` into the slice, leaves the slice `pre ++ ys' ++ post` and the runtime's state over the whole slice. -/
theorem tail_post_sub {Sorted : List α → Prop} (hloc : Local At sz) (hmap : ElemMapped At sz)
    (hpre : SortPre rt S σ At sz n0 xs m0) {σc : RtState} {pre ys post : List α}
    (hlen : (pre ++ ys ++ post).length = xs.length)
    (h1 : RtPost rt S σ σc (InRange (reg m0 .rdi) (sz * xs.length)) m0 d1)
    (hno : ∀ p, InRange (reg m0 .rdi) (sz * xs.length) p → ¬σc.own p)
    (hv : ElemsAt At sz d1.dmem (reg m0 .rdi) (pre ++ ys ++ post)) (hrsp : rspOf d1 = rspOf m0)
    (hrdi : reg d1 .rdi = off (reg m0 .rdi) (sz * pre.length)) {d2 : MachineData}
    (h : SortPost rt S σc At sz Sorted ys d1 d2) :
    ∃ σ' ys', RtPost rt S σ σ' (InRange (reg m0 .rdi) (sz * xs.length)) m0 d2 ∧ σ'.live = σc.live ∧
      (∀ p, InRange (reg m0 .rdi) (sz * xs.length) p → ¬σ'.own p) ∧
      ElemsAt At sz d2.dmem (reg m0 .rdi) (pre ++ ys' ++ post) ∧ ys'.Perm ys ∧ Sorted ys' ∧ d2.df = false := by
  unfold SortPost at h
  obtain ⟨σ', ys', h2, hlive, hno', hv', hp, hs, hdf⟩ := h
  simp only [hrdi] at h2 hno' hv'
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1
  have hend : (reg m0 .rdi).toNat + sz * xs.length < 2 ^ 64 := hpre.2.2.2.2.1
  have hl : pre.length + ys.length + post.length = xs.length := by simp only [List.length_append] at hlen; omega
  have hsub : ∀ p, InRange (off (reg m0 .rdi) (sz * pre.length)) (sz * ys.length) p →
      InRange (reg m0 .rdi) (sz * xs.length) p := fun p => inRange_sub hend (by omega)
  have hmapd := ElemsAt.mapped hmap hv
  rw [hlen] at hmapd
  have hoff : OffStack m0 S (reg m0 .rdi) (sz * xs.length) := (hpre.2.2.2.2.2.2.1.1 _ List.mem_cons_self).1
  have hsr : ∀ p, scratch d1 S p → scratch m0 S p := fun p h => by unfold scratch at h ⊢; rwa [hrsp] at h
  -- a slice byte outside `ys`'s is kept
  have hkeep : ∀ t < sz * xs.length, (t < sz * pre.length ∨ sz * (pre.length + ys.length) ≤ t) →
      d2.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 t) = d1.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 t) :=
    fun t ht hout => h2.2.2.2.1 _ fun hx => by
      have ha : (reg m0 .rdi + BitVec.ofNat 64 t).toNat = (reg m0 .rdi).toNat + t := toNat_add_ofNat _ _ (by omega)
      rcases hx with hx | hx | hx | hx
      · exact hno _ (by rw [inRange_iff (by omega), ha]; omega) hx
      · have hx := hsr _ hx
        unfold scratch at hx
        unfold OffStack NoWrap Apart at hoff
        rw [rsp_sub hS0] at hoff
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ha] at hx
        omega
      · have e : (off (reg m0 .rdi) (sz * pre.length)).toNat = (reg m0 .rdi).toNat + sz * pre.length :=
          toNat_add_ofNat _ _ (by have := Nat.mul_le_mul_left sz (show pre.length ≤ xs.length by omega); omega)
        have := Nat.mul_le_mul_left sz (show pre.length + ys.length ≤ xs.length by omega)
        rw [Nat.mul_add] at this hout
        rw [inRange_iff (by rw [e]; omega), e, ha] at hx
        omega
      · have := hmapd t ht
        revert this hx
        cases d1.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 t) <;> simp
  have hng : ∀ a, σc.own a → σ.own a ∨ (m0.dmem.get? a).isNone := fun a h =>
    (h1.owns a h).elim .inl fun h' => h'.elim .inr fun hg => absurd h (hno a hg)
  refine ⟨σ', ys', RtPost.trans_rt h1 h2 hrsp le_rfl hsub hS0 hng, hlive, fun p hp ho => ?_, ?_, hp, hs, hdf⟩
  · by_cases hy : InRange (off (reg m0 .rdi) (sz * pre.length)) (sz * ys.length) p
    · exact hno' p hy ho
    · rcases h2.2.2.2.2.1 p ho with h | h | h
      · exact hno p hp h
      · obtain ⟨t, ht, rfl⟩ := inRange_elim' hp
        have := hmapd t ht
        revert this h
        cases d1.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 t) <;> simp
      · exact hy h
  · have hvs := ElemsAt.append.mp hv
    have hvs1 := ElemsAt.append.mp hvs.1
    have hl' : ys'.length = ys.length := hp.length_eq
    refine ElemsAt.append.mpr ⟨ElemsAt.append.mpr ⟨ElemsAt.of_eq hloc hvs1.1 fun t ht =>
      hkeep t (by have := Nat.mul_le_mul_left sz (show pre.length ≤ xs.length by omega); omega) (.inl ht), hv'⟩, ?_⟩
    have hv2 := hvs.2
    rw [List.length_append] at hv2 ⊢
    rw [hl']
    refine ElemsAt.of_eq hloc hv2 fun t ht => ?_
    have hb := Nat.mul_le_mul_left sz (show pre.length + ys.length + post.length ≤ xs.length by omega)
    rw [Nat.mul_add, Nat.mul_add] at hb
    rw [off, addr_add]
    exact hkeep _ (by rw [Nat.mul_add]; omega) (.inr (by rw [Nat.mul_add]; omega))

/-- **The callee's return is the caller's**: `SortPost` from the callee's entry `d1`, with the caller's slice. -/
theorem tail_post {Sorted : List α → Prop} (hloc : Local At sz) (hmap : ElemMapped At sz)
    (hpre : SortPre rt S σ At sz n0 xs m0) (hrsp : rspOf d1 = rspOf m0)
    (hsv : Saved m0 d1) (hso : SameOutside m0.dmem d1.dmem (Before S sz xs.length m0)) (hinv : rt.Inv σ d1.dmem)
    (hrdi : reg d1 .rdi = reg m0 .rdi) (hv : ElemsAt At sz d1.dmem (reg m0 .rdi) xs) {d2 : MachineData}
    (h : SortPost rt S σ At sz Sorted xs d1 d2) :
    SortPost rt S σ At sz Sorted xs m0 d2 := by
  have hso' : SameOutside m0.dmem d1.dmem (fun p ↦ σ.own p ∨ scratch m0 S p ∨
      InRange (reg m0 .rdi) (sz * xs.length) p ∨ (m0.dmem.get? p).isNone) := fun p hp => hso p fun h => by
    rcases h with h | h | h
    · exact hp (.inr (.inl h))
    · exact hp (.inr (.inr (.inl h)))
    · exact hp (.inr (.inr (.inr h)))
  have h1 : RtPost rt S σ σ (InRange (reg m0 .rdi) (sz * xs.length)) m0 d1 :=
    ⟨rtPost_saved (R := σ.own) (Saved.toRel hsv) fun _ h => h, hinv,
      LiveApart.kept_rt hpre.1.2.2.1 (Kept.toRel hsv.2), hso', fun p h => .inl h,
      GotSlots.frame hpre.1.2.2.2.2.1 (got_kept hpre hso), rfl, rfl⟩
  have hno : ∀ p, InRange (reg m0 .rdi) (sz * xs.length) p → ¬σ.own p := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := inRange_elim' hp
    exact (hpre.2.2.2.2.2.2.1.1 _ List.mem_cons_self).2.1 i hi
  obtain ⟨σ', ys', hrt, hlive, hno', hv', hp, hs, hdf⟩ := tail_post_sub (pre := []) (post := []) hloc hmap hpre
    (by simp) h1 hno (by simpa using hv) hrsp (by rw [hrdi]; simp [off]) h
  exact ⟨σ', ys', hrt, hlive, hno', by simpa using hv', hp, hs, hdf⟩
end

end

end ProverAsm.Bus.X64.Sort
