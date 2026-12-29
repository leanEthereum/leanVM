module

public import ProverAsm.Runtime.ThereOf

/-!
# A function's precondition on the pool, at a call it makes

A function that dispatches asks `EntryOk` of its caller: the pool is ready, and the bytes that the pool's code uses
are
off the function's stack, the runtime's memory and the blocks the function may give back. When such a function calls
another one that dispatches, the callee asks the same of the memory of ITS call, for its own stack and its own blocks.

`EntryOk.later` takes the precondition from the first entry to that call, by `CallSince`. The callee's blocks may be
new
ones: it suffices that each of their bytes is one the runtime could hand out at the first entry, or one of the
caller's
blocks (`hrs`). That the pool is ready again at the call is `poolReady_of_since`.

`EntryOk.of_sub` drops blocks that a call does not give back.
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open ProverAsm.Statement.Commit.X64

public section

variable [Kraken.Labels] {rt : Runtime} {S S1 T : Nat} {σ0 σ : RtState} {pool wp cell vt vt1 : BitVec 64} {sc :
    Scratches}
  {rs rs1 : List (BitVec 64 × Nat)} {m m1 : MachineData} {lines : Nat → BitVec 64 × Nat}

/-- The bytes that the pool's code uses at the entry are mapped. -/
theorem EntryOk.poolBytes_mapped (hT2 : 2 ≤ T) (E : EntryOk rt S σ0 T pool wp cell sc rs vt m) {q : BitVec 64}
    (hq : PoolBytes σ0 T pool wp cell sc.tbs m.dmem q) : (m.dmem.get? q).isSome := by
  obtain ⟨⟨a, b, ht0, ht8, ht16, -⟩, hpp, hcw, htls, -, -, hlv, hst, hnp⟩ := E.ready.1
  have word : ∀ {a : BitVec 64} {n v : Nat}, WordAt m.dmem a n v → InRange a n q → (m.dmem.get? q).isSome :=
      fun hw hin ↦ by
    have := hw.1 _ hin
    rwa [BarFix.at_off] at this
  rcases hq with (hq | hq | hq | hq | hq) | ⟨i, hi, ⟨-, h0, ho, hq⟩ | hq⟩ | ⟨-, hq⟩
  · exact (hpp hT2).pool.2.2.2.2.2.2.2.2.2.2.2.1 q hq
  · have hin : (q - addrOf topologyLabel).toNat < 20 := hq
    by_cases h1 : (q - addrOf topologyLabel).toNat < 8
    · exact word ht0 h1
    by_cases h2 : (q - addrOf topologyLabel).toNat < 16
    · exact word ht8 (by unfold InRange; bv_omega)
    · exact word ht16 (by unfold InRange; bv_omega)
  · exact BarFix.mapped hst hq
  · exact word hcw hq
  · exact word hnp hq
  · have := (E.rt.2.2.1.2.2 _ ((hlv hT2).2.2.1 i hi ho).1).1 _ hq
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  · exact ((htls i hi).2.2.2.2.2.1 q (.inl hq)).1
  · exact (E.shared.2.2.2.2.2 hT2).1 q (.inl hq)

/-- `EntryOk` for fewer blocks. -/
theorem EntryOk.of_sub {rs' : List (BitVec 64 × Nat)} (E : EntryOk rt S σ T pool wp cell sc rs vt m) (hs : ∀ r ∈ rs',
    r ∈ rs) :
    EntryOk rt S σ T pool wp cell sc rs' vt m :=
  have h : ∀ {q : BitVec 64}, InRegions rs' q → InRegions rs q := fun ⟨r, hr, hq⟩ ↦ ⟨r, hs r hr, hq⟩
  { E with
    shared := SharedApart.of_sub E.shared hs fun _ _ ↦ List.not_mem_nil
    given := fun q hq ↦ E.given q (h hq)
    ro := fun h2 q hq hr ↦ E.ro h2 q hq (h hr)
    vt := fun q hq ↦
      have ⟨a, b, c, e⟩ := E.vt q hq
      ⟨a, b, c, fun ⟨r, hr, hin⟩ ↦ e ⟨r, (List.mem_append.1 hr).elim (List.mem_append_left _) fun hr ↦
        List.mem_append_right _ (hs r hr), hin⟩⟩ }

/-- **What the pool's code uses at a later call, it could use at the entry.** -/
theorem poolBytes_since (hT2 : 2 ≤ T) (E : EntryOk rt S σ0 T pool wp cell sc rs vt m) {d : DataMem}
    (L : CallSince T pool wp rs σ0 sc.lines m.dmem σ lines d)
    (hlive : ∀ b ∈ σ0.live, (∀ i < T, b ≠ lineBlock (sc.lines i)) → b ∉ rs → b ∈ σ.live) {q : BitVec 64}
    (hq : PoolBytes σ T pool wp cell sc.tbs d q) : PoolBytes σ0 T pool wp cell sc.tbs m.dmem q := by
  have F := since_facts hT2 E L hlive
  revert hq
  rintro ((hq | hq) | ⟨i, hi, ⟨-, h0, ho, hq⟩ | hq⟩ | ⟨-, hq⟩)
  · exact (F.poolB q hq).1
  · exact .inl (.inr hq)
  · rcases L.started i hi ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at hq
      exact .inr (.inl ⟨i, hi, .inl ⟨hT2, h0, h1, hq⟩⟩)
    · rw [h2] at hq
      exact (F.late q (.inl (.inl ⟨i, h1, hi, .inl hq⟩))).1
  · exact .inr (.inl ⟨i, hi, .inr hq⟩)
  · exact (F.late q (lateMem_same L.threads (.inl hq))).1

/-- **`EntryOk` at a later call**, for the callee's stack `S1`, blocks `rs1` and vtable `vt1`: the runtime's own
precondition (`hrt`) and the pool's readiness (`hrdy`) hold there, the callee's stack is part of the caller's (`hst`),
and the callee's blocks are the caller's or memory that the runtime could hand out (`hrs`). -/
theorem EntryOk.later (hT2 : 2 ≤ T) (E : EntryOk rt S σ0 T pool wp cell sc rs vt m)
    (L : CallSince T pool wp rs σ0 sc.lines m.dmem σ lines m1.dmem)
    (hlive : ∀ b ∈ σ0.live, (∀ i < T, b ≠ lineBlock (sc.lines i)) → b ∉ rs → b ∈ σ.live)
    (hro : ∀ q, ThreadRo q → m1.dmem.get? q = m.dmem.get? q)
    (hrt : RtPre rt S1 σ m1) (hrdy : PoolReady σ T pool wp cell { sc with lines := lines } m1.dmem)
    (hst : ∀ q, scratchRet m1 S1 q → scratchRet m S q)
    (hscr : ∀ q, InRegions (Scratches.regions { sc with lines := lines } T) q → ¬ scratchRet m1 S1 q)
    (hrs : ∀ q, InRegions rs1 q → Loose σ0 T sc.lines rs m.dmem q)
    (hgiven : ∀ q, InRegions rs1 q → ¬ scratchRet m1 S1 q ∧ GotApart q 1)
    (hvt : ∀ q, InRange (vt1 + BitVec.ofNat 64 vtableCall) 8 q → (m1.dmem.get? q).isSome ∧ ¬ σ.own q ∧
      ¬ scratchRet m1 S1 q ∧ ¬ InRegions (Scratches.regions { sc with lines := lines } T ++ rs1) q) :
    EntryOk rt S1 σ T pool wp cell { sc with lines := lines } rs1 vt1 m1 := by
  have F := since_facts hT2 E L hlive
  obtain ⟨-, hnt, hnp, hsh, hwi, hsr⟩ := E.shared
  -- A byte that the runtime could not hand out at the entry is in none of the callee's blocks, nor in a scratch.
  have firm : ∀ q, ¬ σ0.own q → (m.dmem.get? q).isSome → ¬ InRegions (sc.regions T ++ rs) q →
      ¬ Loose σ0 T sc.lines rs m.dmem q := by
    rintro q h2 h3 h4 ((h | h | ⟨w, hw, h⟩) | ⟨r, hr, h⟩)
    · exact h2 h
    · rw [← Option.not_isSome, h3] at h; cases h
    · exact h4 ⟨_, List.mem_append_left _ (List.mem_flatMap.2 ⟨w, List.mem_range.2 hw,
        List.mem_cons_of_mem _ List.mem_cons_self⟩), h⟩
    · exact h4 ⟨r, List.mem_append_right _ hr, h⟩
  have reg : ∀ q, ¬ Loose σ0 T sc.lines rs m.dmem q → OffRt σ T sc.tbs sc.off lines q →
      ¬ InRegions (Scratches.regions { sc with lines := lines } T ++ rs1) q := by
    rintro q hl ho ⟨r, hr, hin⟩
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact ho.2.2 i (List.mem_range.1 hi) (.inl hin)
      · rw [List.mem_singleton.1 hr] at hin
        exact ho.2.2 i (List.mem_range.1 hi) (.inr hin)
    · exact hl (hrs q ⟨r, hr, hin⟩)
  have back : ∀ q, PoolBytes σ T pool wp cell sc.tbs m1.dmem q → PoolBytes σ0 T pool wp cell sc.tbs m.dmem q :=
    fun q ↦ poolBytes_since hT2 E L hlive
  have ro : ∀ q, ThreadRo q → OffRt σ T sc.tbs sc.off lines q ∧ ¬ scratchRet m S q ∧
      ¬ InRegions (Scratches.regions { sc with lines := lines } T ++ rs1) q := fun q hq ↦ by
    have h := F.ro q hq
    have h' := hwi hT2 q hq
    refine ⟨h.1, h.2.1, reg q (firm q h'.2.1 ((hsr hT2).1 q (.inr hq)) ?_) h.1⟩
    rintro ⟨r, hr, hin⟩
    rcases List.mem_append.1 hr with hr | hr
    · exact h'.2.2.2.1 ⟨r, hr, hin⟩
    · exact E.ro hT2 q hq ⟨r, hr, hin⟩
  refine ⟨hrt, hrdy, ⟨fun q hq ↦ ?_, hnt, hnp, fun q hq ↦ ?_, fun _ q hq ↦ ?_, F.start hro⟩, hscr, hgiven,
      fun _ q hq hr ↦ ?_, hvt⟩
  · have h := (hrdy.1.2.1 hT2).statics q hq
    rintro (h' | h' | h' | h')
    · exact h.1 (.inl h')
    · exact h.1 (.inr (.inl h'))
    · exact h.1 (.inr (.inr h'))
    · exact h.2 h'
  · have hb := back q hq
    have hm := E.poolBytes_mapped hT2 hb
    have h := F.shared q hb hm
    have h' := hsh q hb
    exact ⟨fun hs ↦ h.2.1 (hst q hs), h.1.1, h.1.2.1, reg q (firm q h'.2.1 hm h'.2.2.2) h.1⟩
  · obtain ⟨h1, h2, h3⟩ := ro q hq
    exact ⟨fun hs ↦ h2 (hst q hs), h1.1, h1.2.1, fun ⟨r, hr, hin⟩ ↦ h3 ⟨r, List.mem_append_left _ hr, hin⟩,
      fun r hr hin ↦ absurd ⟨r, List.mem_append_right _ hr, hin⟩ h3⟩
  · obtain ⟨r, hr, hin⟩ := hr
    exact (ro q hq).2.2 ⟨r, List.mem_append_right _ hr, hin⟩

end

#guard_axioms EntryOk.poolBytes_mapped
#guard_axioms EntryOk.later

end ProverAsm.Runtime
