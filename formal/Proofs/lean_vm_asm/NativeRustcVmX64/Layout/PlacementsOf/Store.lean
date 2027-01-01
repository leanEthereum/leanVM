module

public import NativeRustcVmX64.Layout.PlacementsOf.Loop2

/-!
# `placements_of` on x86-64: a placement stored (`b23`, `b28`)

With RSI the placement's tag, RCX its variable count and RDX its index (`Ready3`), `b23` or `b28`
stores them at the placements' column `d` (`stored`).
-/
namespace NativeRustcVmX64.Layout.PlacementsOf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.PlacementsOf NativeRustcVmX64.Transcript
open NativeRustcVm.Transcript NativeRustcVmX64.Layout.BuildFrame
open NativeVm.Model NativeRustcVm.Layout LeanVM LeanVM.Protocol.Verifier NativeVm.Math.Layout
open NativeRustcVm (WordAt WordsAt wordOf)

public section

section
variable [Labels] {m0 : MachineData}

/-- The placement's words of column `d` in RSI, RCX, RDX. -/
structure Ready3 (m0 : MachineData) (d : Nat) (s : MachineData) : Prop where
  rsi : (reg s .rsi).toNat = if (plF (κ m0) d).isSome then 1 else 0
  rcx : ∀ p, plF (κ m0) d = some p → (reg s .rcx).toNat = p.variableCount
  rdx : ∀ p, plF (κ m0) d = some p → (reg s .rdx).toNat = p.index

theorem Kept3.of {n : Nat} {d d' : MachineData} (h : Kept3 m0 n d) (hb : B m0 8 d')
    (hd : d'.dmem = d.dmem) (he : ∀ r ∈ cs, reg d' r = reg d r) : Kept3 m0 n d' :=
  ⟨hb, (he .rbx (by simp [cs])).trans h.rbx, (he .rbp (by simp [cs])).trans h.rbp,
    (he .r12 (by simp [cs])).trans h.r12, by rw [he .r13 (by simp [cs])]; exact h.r13,
    by rw [he .r14 (by simp [cs])]; exact h.r14, by rw [hd]; exact h.sizes, by rw [hd]; exact h.offs,
    by rw [hd]; exact h.pl⟩

theorem I3.of {c n : Nat} {d d' : MachineData} (h : I3 m0 c n d) (hb : B m0 8 d')
    (hd : d'.dmem = d.dmem) (he : ∀ r ∈ Reg64.rax :: cs, reg d' r = reg d r) : I3 m0 c n d' :=
  ⟨h.toKept3.of hb hd fun r hr ↦ he r (List.mem_cons_of_mem _ hr), h.even,
    by rw [he .rax (by simp)]; exact h.rax, (he .r15 (by simp [cs])).trans h.r15⟩

end

variable [Host] {k : Nat} {m0 : MachineData}

/-- **A block storing column `c`'s placement** at the first region, the column's three words. -/
theorem stored (hF : Facts m0) {c : Nat} (hc : c < lit% columnCountW) {st : MachineState}
    (hI : Kept3 m0 c st.data) (hR : Ready3 m0 c st.data) {rest : List (BitVec 64 × Nat)}
    {S0 Sy1 : SState} {ds : List Directive} {kc : Nat} {x : Exit} {Q : MachineState → Prop}
    (hk : ds.IsInfixAt Host.prog kc) (hx : exec ds S0 = some (Sy1, x)) (hret : ∀ l, x ≠ .call l)
    (hpc : st.pc = Host.addrOf kc)
    (hwf : (Env.ofMachine st.data ((off (pp m0) (24 * c), 24) :: rest) (fun _ ↦ 0) 0).WF)
    (hm : Match (Env.ofMachine st.data ((off (pp m0) (24 * c), 24) :: rest) (fun _ ↦ 0) 0) S0
      st.data)
    (hok : AOk slots Sy1 = true) (hw0 : ∀ w ∈ Sy1.mem, w.r = 0)
    (hws : ∀ t < 8, findWrite 0 t Sy1.mem = some (.reg .rsi, t))
    (hwc : ∀ t < 8, findWrite 0 (8 + t) Sy1.mem = some (.reg .rcx, t))
    (hwd : ∀ t < 8, findWrite 0 (16 + t) Sy1.mem = some (.reg .rdx, t))
    (cont : ∀ st', Match (Env.ofMachine st.data ((off (pp m0) (24 * c), 24) :: rest) (fun _ ↦ 0) 0)
        Sy1 st'.data →
      PcOk (Env.ofMachine st.data ((off (pp m0) (24 * c), 24) :: rest) (fun _ ↦ 0) 0) x
        (Host.addrOf (kc + ds.length)) st' →
      B m0 8 st'.data → SizesAt m0 st'.data.dmem →
      (∀ c' ∈ blockList, WordAt st'.data.dmem (off (fb m0) (2320 + 8 * c'))
        (sumF (κ m0) (keyF (κ m0) c')).toUInt64) →
      (∀ c' < c + 1, PlacementWAt st'.data.dmem (off (pp m0) (24 * c')) (plF (κ m0) c')) →
      Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have hpb := hF.pr
  have hpn : (pp m0).toNat + lit% placementsBytes ≤ 2 ^ 64 := hpb.2
  set a := off (pp m0) (24 * c) with ha
  have han : a.toNat = (pp m0).toNat + 24 * c := toNat_off (by omega)
  have hna : NativeRustcVm.NoWrap a 24 := by unfold NativeRustcVm.NoWrap; omega
  refine exec_at hk hx hwf (fun l h ↦ absurd h (hret l)) hpc hm fun st1 hm1 hpc1 ↦ ?_
  have hok' := hok
  simp only [AOk, Bool.and_eq_true] at hok'
  have hin : ∀ q, Written (Env.ofMachine st.data ((a, 24) :: rest) (fun _ ↦ 0) 0) Sy1 q →
      NativeRustcVm.InRange a 24 q := fun q h ↦ by
    obtain ⟨w, hw, b, sz, hb', hq⟩ := written_in hwf hm1 hok'.2 h
    rw [hw0 w hw] at hb'
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact hq
  have hinR : ∀ q, NativeRustcVm.InRange a 24 q → R m0 q := fun q h ↦ by
    rw [inRange_iff' hna, han] at h
    refine Or.inl ?_
    show NativeRustcVm.InRange (pp m0) lit% placementsBytes q
    have hpb2 : NativeRustcVm.NoWrap (pp m0) lit% placementsBytes := hpb.2
    rw [inRange_iff' hpb2]
    omega
  have hb1 : B m0 8 st1.data := hI.b.of_written hF.stack (by decide) hwf hm1 hok (L := 4384)
    (by decide) slots_ge slots_le fun q h ↦ Or.inl ⟨hinR q (hin q h), hF.R_frame (hinR q (hin q h))⟩
  have hsame : NativeRustcVm.SameOutside st.data.dmem st1.data.dmem (NativeRustcVm.InRange a 24) :=
    fun q hq ↦ hm1.get?_mem0 hwf fun h ↦ hq (hin q h)
  -- the words kept: the frame's, the other columns'
  have kf : ∀ {o : Nat} {v : UInt64}, o + 8 ≤ 4432 →
      WordAt st.data.dmem (off (fb m0) o) v → WordAt st1.data.dmem (off (fb m0) o) v :=
    fun ho h ↦ word_keep h hsame fun i hi h' ↦ hF.R_frame (hinR _ h')
      (fb_in hF.stack (by decide) (by omega))
  have kp : ∀ {c' : Nat} {P : Option Placement}, c' < c →
      PlacementWAt st.data.dmem (off (pp m0) (24 * c')) P →
      PlacementWAt st1.data.dmem (off (pp m0) (24 * c')) P := by
    intro c' P hc' h
    have kw : ∀ {o : Nat} {v : UInt64}, o + 8 ≤ 24 →
        WordAt st.data.dmem (off (off (pp m0) (24 * c')) o) v →
        WordAt st1.data.dmem (off (off (pp m0) (24 * c')) o) v := fun ho hw ↦
      bytesAt_congr hw fun i hi ↦ by
        have hi8 : i < 8 := by simpa [NativeRustcVm.length_wordBytes] using hi
        rw [off_add, off_off]
        refine hsame _ fun h' ↦ ?_
        rw [inRange_iff' hna, han, toNat_off (by omega)] at h'
        omega
    cases P with
    | none =>
      have h0 : WordAt st.data.dmem (off (pp m0) (24 * c')) 0 := h
      have := kw (o := 0) (by omega) (by rw [off_zero]; exact h0)
      rw [off_zero] at this
      exact this
    | some p =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      have := kw (o := 0) (by omega) (by rw [off_zero]; exact h1)
      rw [off_zero] at this
      exact ⟨this, h2, h3, kw (by omega) h4, kw (by omega) h5⟩
  -- the new words
  have w0 := wordAt_write hm1 (r := 0) (o := 0) rfl (by decide) (fun t ht ↦ by simpa using hws t ht)
  have w8 := wordAt_write hm1 (r := 0) (o := 8) rfl (by decide) hwc
  have w16 := wordAt_write hm1 (r := 0) (o := 16) rfl (by decide) hwd
  rw [off_zero] at w0
  have hnew : PlacementWAt st1.data.dmem a (plF (κ m0) c) := by
    cases hP : plF (κ m0) c with
    | none =>
      have : (reg st.data .rsi).toNat = 0 := by rw [hR.rsi, hP]; rfl
      show WordAt _ _ 0
      rw [show (0 : UInt64) = (0 : Nat).toUInt64 from rfl, ← u64_of this]
      exact w0
    | some p =>
      have h1 : (reg st.data .rsi).toNat = 1 := by rw [hR.rsi, hP]; rfl
      have h2 := hR.rcx p hP
      have h3 := hR.rdx p hP
      refine ⟨?_, by rw [← h2]; exact (reg st.data .rcx).isLt,
        by rw [← h3]; exact (reg st.data .rdx).isLt, ?_, ?_⟩
      · rw [show (1 : UInt64) = (1 : Nat).toUInt64 from rfl, ← u64_of h1]; exact w0
      · rw [← u64_of h2]; exact w8
      · rw [← u64_of h3]; exact w16
  exact cont st1 hm1 hpc1 hb1 (fun q hq ↦ kf (by omega) (hI.sizes q hq))
    (fun c' hc' ↦ kf (by have := lt_of_mem_blockList hc'; omega) (hI.offs c' hc'))
    fun c' hc' ↦ by
      rcases Nat.lt_or_ge c' c with h | h
      · exact kp h (hI.pl c' h)
      · obtain rfl : c' = c := by omega
        exact hnew

end

end NativeRustcVmX64.Layout.PlacementsOf
