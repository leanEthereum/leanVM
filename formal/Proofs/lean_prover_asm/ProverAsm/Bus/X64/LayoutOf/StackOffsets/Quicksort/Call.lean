module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Exit

/-!
# `quicksort`: its calls

A callee is entered at the frame's base, 128 bytes below the entry's RSP, with `S'` bytes of stack:
its stack is below the frame (`callee_scratch`), its runtime precondition holds (`callee_rtPre`), and
a range of `v`, the scratch or a region the function only reads is off its stack (`sub_ok`).
`call_at` takes a call leaf from a cut with no born region, whose callee writes only `v` and the
scratch (`G`), to the cut after the call.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

set_option Elab.async false

@[expose] public section

/-- The range `x` lies in the range `y`. -/
def Within (x y : BitVec 64 × Nat) : Prop := y.1.toNat ≤ x.1.toNat ∧ x.1.toNat + x.2 ≤ y.1.toNat + y.2

/-- A range off the entry's stack, none of whose bytes the runtime's or a GOT slot's. -/
def RangeOk [Kraken.Labels] (σ : RtState) (S : Nat) (m0 : MachineData) (x : BitVec 64 × Nat) : Prop :=
  OffStack m0 S x.1 x.2 ∧ (∀ i < x.2, ¬σ.own (off x.1 i)) ∧ GotApart x.1 x.2

/-- The ranges of the precondition: `v`, the scratch, the regions the function only reads. -/
def rsAll (sizes xs : List Nat) (sp e c : BitVec 64) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  (reg m0 .rdi, 8 * xs.length) :: (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) ::
    (rsMine sizes sp e c m0 ++ ancRegion (reg m0 .r9))

/-- A sub-range of a range off the stack, none of whose bytes the runtime's. -/
theorem RangeOk.sub [Kraken.Labels] {σ : RtState} {S : Nat} {m0 : MachineData} {x y : BitVec 64 × Nat}
    (hy : RangeOk σ S m0 y) (h : Within x y) : RangeOk σ S m0 x := by
  obtain ⟨⟨hnw, hap⟩, hown, hg⟩ := hy
  have hnwy : NoWrap y.1 y.2 := hnw
  unfold NoWrap at hnw
  unfold Within at h
  refine ⟨⟨by unfold NoWrap; omega, by unfold Apart at hap ⊢; omega⟩, fun i hi => ?_,
    fun l hl j hj hin => hg l hl j hj ?_⟩
  swap
  · rw [inRange_iff (show NoWrap x.1 x.2 by unfold NoWrap; omega)] at hin
    rw [inRange_iff hnwy]
    omega
  have := hown (x.1.toNat - y.1.toNat + i) (by omega)
  rwa [show off y.1 (x.1.toNat - y.1.toNat + i) = off x.1 i by
    apply BitVec.eq_of_toNat_eq
    rw [off, off, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega] at this

/-- Sub-ranges of two apart ranges are apart. -/
theorem Within.apart {x y x' y' : BitVec 64 × Nat} (h : Within x y) (h' : Within x' y')
    (hap : Apart y.1 y.2 y'.1 y'.2) : Apart x.1 x.2 x'.1 x'.2 := by
  unfold Within at h h'; unfold Apart at hap ⊢; omega

section
variable [Host] {rt : Runtime} {S S' L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- The precondition's ranges: each off the stack, none of whose bytes the runtime's; pairwise
apart. -/
theorem rsAll_ok (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) :
    (∀ x ∈ rsAll sizes xs sp e c m0, RangeOk σ S m0 x) ∧
      (rsAll sizes xs sp e c m0).Pairwise fun x y => Apart x.1 x.2 y.1 y.2 :=
  (pre_parts hpre).2.2.2.2.2.2.2.2.2.2.2.2.1

/-- A callee's stack, entered at the frame's base with `S'` bytes, is the function's, below its
frame. -/
theorem callee_stack (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS' : S' + 128 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 128) {a : BitVec 64}
    (ha : scratchRet d S' a) : scratchRet m0 S a ∧ a.toNat < (rspOf m0).toNat - 120 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h128 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 128) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 128 - BitVec.ofNat 64 S').toNat =
      (rspOf m0).toNat - 128 - S' := by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), h128]
  rw [inRange_iff (by omega), h3] at ha
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
  omega

/-- A callee's scratch stack: below the frame, the function's outer memory. -/
theorem callee_scratch (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS' : S' + 128 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 128) {a : BitVec 64}
    (ha : scratch d S' a) :
    Out σ S m0 a ∧ a.toNat < (rspOf m0).toNat - 128 ∧ scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h128 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 128) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 128 - BitVec.ofNat 64 S').toNat =
      (rspOf m0).toNat - 128 - S' := by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), h128]
  rw [inRange_iff (by omega), h3] at ha
  refine ⟨.inr (.inl ?_), by omega, ?_⟩
  · rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
    omega
  · unfold scratchRet
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
    omega

/-- **A callee's runtime precondition**, entered at the frame's base. -/
theorem callee_rtPre (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS' : S' + 128 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 128) (hk : KeptRel (rtRel σ.own) m0.dmem d.dmem)
    (hkeep : Keeps σ S m0 d.dmem) (hinv : rt.Inv σ d.dmem) : RtPre rt S' σ d := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h128 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 128) (by omega)
  refine ⟨⟨by rw [hd, h128]; omega, by rw [hd, h128]; omega, fun i hi => ?_⟩, hinv,
    ProverAsm.Runtime.LiveApart.kept_rt hpre.1.2.2.1 hk,
    fun a ha => hpre.1.2.2.2.1 a (callee_stack hpre hS' hd ha).1,
    LibcWitness.GotSlots.frame hpre.1.2.2.2.2.1 fun l hl i hi => hkeep _ (got_mine hpre hl hi),
    fun l hl i hi h => hpre.1.2.2.2.2.2 l hl i hi (callee_stack hpre hS' hd h).1⟩
  have hsc : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 128 - S' + i)) := by
    unfold scratchRet InRange
    have hcan : ∀ x y : BitVec 64, x + y - x = y := fun x y => by bv_omega
    rw [hcan, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show S - 128 - S' + i < 2 ^ 64 by omega)]
    omega
  have := hk.getRt (hpre.1.2.2.2.1 _ hsc) (hpre.1.1.2.2 (S - 128 - S' + i) (by omega))
  have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 128 - S' + i) =
      rspOf d - BitVec.ofNat 64 S' + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [hd, toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0,
      toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), h128]; omega),
      ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), h128]
    omega
  rwa [he] at this

/-- **A callee's regions**: ranges off the entry's stack are off the callee's. -/
theorem callee_regions (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS' : S' + 128 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 128) {rs : List (BitVec 64 × Nat)}
    (hrs : ∀ x ∈ rs, RangeOk σ S m0 x) (hpw : rs.Pairwise fun x y => Apart x.1 x.2 y.1 y.2) :
    Regions σ d S' rs := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h128 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 128) (by omega)
  refine ⟨fun x hx => ⟨⟨(hrs x hx).1.1, ?_⟩, (hrs x hx).2⟩, hpw⟩
  have hap := (hrs x hx).1.2
  have hnw := (hrs x hx).1.1
  unfold Apart at hap ⊢
  unfold NoWrap at hnw
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at hap
  rw [hd, ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [h128]; omega), h128]
  omega

/-- A byte of a cut's region is not the runtime's, not on a callee's stack, and, when not born, not
`v`'s or the scratch's. -/
theorem RegionOk.not_callee (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S)
    (hS' : S' + 128 ≤ S) {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 128)
    {B : Cut2} {r : Nat} {b : BitVec 64} {n : Nat} (h : RegionOk σ S m0 B r b n) {i : Nat}
    (hi : i < n) :
    ¬σ.own (b + BitVec.ofNat 64 i) ∧ ¬scratch d S' (b + BitVec.ofNat 64 i) ∧
      (r ∉ B.born → ¬VS m0 (b + BitVec.ofNat 64 i)) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  rcases h with ⟨-, -, -, rfl, rfl⟩ | ⟨-, -, -, -, hm⟩ | ⟨-, hb, -, -, hv⟩
  · have ht : (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 i).toNat =
        (rspOf m0).toNat - 128 + i := by
      rw [toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
    have h1 : (rspOf m0).toNat - 128 ≤ (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 i).toNat := by
      rw [ht]; omega
    have h2 : (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat + 8 := by
      rw [ht]; omega
    have ho := frame_not_out hpre hS h1 h2
    refine ⟨fun h => ho (.inl h), fun h => ?_, fun _ h => ho (.inr (.inr h))⟩
    have := (callee_scratch hpre hS' hd h).2.1
    omega
  · exact ⟨(hm i hi).2.1, fun h => (hm i hi).2.2.1 (callee_scratch hpre hS' hd h).2.2,
      fun _ => (hm i hi).2.2.2⟩
  · exact ⟨(VS.ok hpre (hv i hi)).1,
      fun h => (VS.ok hpre (hv i hi)).2.1 (callee_scratch hpre hS' hd h).2.2, fun h => absurd hb h⟩

omit [Host] in
theorem ww_of_callOk2 {σ' : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState}
    {res : List (Reg64 × Nat)} {resM lim clim cp : List (Nat × Nat × Nat)}
    (h : callOk2 σ' res resM A B p Sy lim clim cp = true) :
    writesWithin Sy lim = true ∧ σ'.all (fun q => decide (18 ≤ q.1)) = true := by
  simp only [callOk2, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1⟩

theorem gC_nil {σ' : List (Nat × Sym)} {E : Env} {d : MachineData} :
    gC σ' [] [] E d = gOf σ' E := rfl

/-- **What a call does**, from a cut whose regions are `RegionOk`: the callee writes the runtime's
memory, its stack and `G`, bytes of `v` and the scratch; where `G` meets a born region of the cut, it
is in the call's written ranges `clim`. -/
theorem call_eff (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S)
    (hS' : S' + 128 ≤ S) {A B : Cut2} {g g' : Nat → BitVec 64} {d0 d1 d2 : MachineData}
    {p : Nat} {clim : List (Nat × Nat × Nat)} (hreg : RegsOk σ S m0 A g)
    (hk1 : Kept d0.dmem d1.dmem) (hk01 : KeptRel (rtRel σ.own) m0.dmem d1.dmem) (hwf : (A.envAt k g d0).WFRo)
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 128) {G : BitVec 64 → Prop}
    (hG : ∀ a, G a → VS m0 a) (hpost : RtPost rt S' σ σ G d1 d2)
    (hcl : ∀ r b n, (A.regions g)[r]? = some (b, n) → r ∈ A.born → ∀ i < n,
      G (b + BitVec.ofNat 64 i) → InLim (A.envAt k g d0) clim (b + BitVec.ofNat 64 i)) :
    CallEff (A.envAt k g d0) (Out σ S m0) m0 B g' p clim
      (fun a => (σ.own a ∨ scratch d1 S' a ∨ G a ∨ (d1.dmem.get? a).isNone) ∧
        ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ i < n,
          a ≠ b + BitVec.ofNat 64 i) d1 d2 (rtRel σ.own) where
  frame a ha := by
    refine hpost.2.2.2.1 a fun h => ?_
    by_cases hin : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
        ∀ i < n, a ≠ b + BitVec.ofNat 64 i
    · exact ha (.inr (.inl ⟨h, hin⟩))
    · push Not at hin
      obtain ⟨r, b, n, hr, i, hi, rfl⟩ := hin
      obtain ⟨h1, h2, h3⟩ := (hreg r b n hr).not_callee hpre hS hS' hd hi
      rcases h with h | h | h | h
      · exact h1 h
      · exact h2 h
      · by_cases hb : r ∈ A.born
        · exact ha (.inl (hcl r b n hr hb i hi h))
        · exact h3 hb (hG _ h)
      · have := hk1 _ (hwf.mapped r b n hr i hi)
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  rc a h := by
    rcases h.1 with h | h | h | h
    · exact .inl (.inl h)
    · exact .inl (callee_scratch hpre hS' hd h).1
    · exact .inl (.inr (.inr (hG a h)))
    · rcases hk01.isNoneRt h with h1 | h1
      · exact .inl (.inl h1)
      · exact .inr h1
  apart r b n hr i hi h := h.2 r b n hr i hi rfl
  kept := hpost.keep.map_rt (f := fun R a => ((σ.own a ∨ scratch d1 S' a ∨ G a ∨
      (d1.dmem.get? a).isNone) ∧ ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (A.regions g)[r]? = some (b, n) → ∀ i < n, a ≠ b + BitVec.ofNat 64 i) ∧ (R a ∨ Unm m0 a))
    fun a h => ⟨⟨.inl h, fun r b n hr i hi he =>
      ((hreg r b n hr).not_callee hpre hS hS' hd hi).1 (he ▸ h)⟩, .inl h⟩
  saved := hpost.regs

/-- **A call leaf** to the cut after the call: the callee returns with `RtPost` over `G`, bytes of
`v` and the scratch, the direction flag clear; or it stops. Where `G` meets a born region of the
cut, it is in the call's written ranges `clim`. -/
theorem call_at (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S)
    (hS' : S' + 128 ≤ S) {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hcA : FrameCut A) (hcB : FrameCut B) (hdB : (0, 0, 128) ∈ B.dirty)
    (hbd : B.bounds = []) (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 128)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i))
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : ∀ m, Pc m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ AtStop st)
      ⟨m, Kraken.Labels.label! l⟩) (hPc : Pc st1.data) (hi : B.i = i)
    {σ' : List (Nat × Sym)} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ' [] [] A B p Sy (writable A) clim [] = true)
    {G : BitVec 64 → Prop} (hG : ∀ a, G a → VS m0 a)
    (hcl : ∀ r b n, (A.regions g)[r]? = some (b, n) → r ∈ A.born → ∀ i < n,
      G (b + BitVec.ofNat 64 i) → InLim (A.envAt k g st.data) clim (b + BitVec.ofNat 64 i))
    (hclv : ∀ a, InLim (A.envAt k g st.data) clim a → VS m0 a)
    (hQc : ∀ d2, Qc st1.data d2 → RtPost rt S' σ σ G st1.data d2 ∧ d2.df = false)
    (hreg : RegsOk σ S m0 B (gOf σ' (A.envAt k g st.data)))
    (hba : BornApart B (gOf σ' (A.envAt k g st.data)))
    (hal : ∀ d2 : MachineData, Keeps σ S m0 d2.dmem → ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) d2) =
        (B.envAt k (gOf σ' (A.envAt k g st.data)) d2).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hQ' : ∀ d2, Qc st1.data d2 → Keeps σ S m0 d2.dmem →
      SameOutside st1.data.dmem d2.dmem
        (fun a => σ.own a ∨ scratch st1.data S' a ∨ G a ∨ (st1.data.dmem.get? a).isNone) →
      Q' (gOf σ' (A.envAt k g st.data)) d2) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g', At2 k m0 128 (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B Q') g' st2 (rtRel σ.own)) ∨ AtStop st2) st1 := by
  obtain ⟨-, -, hregA, -, -⟩ := hA.p
  obtain ⟨hww, hfx⟩ := ww_of_callOk2 hok
  set E := A.envAt k g st.data with hE
  set g' := gOf σ' E with hg'
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel σ.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hkeep1 := keeps_leaf hpre hS hA hcA hregA.bornVS hm hww
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 128 := by
    rw [← base17 hA]
    show (sv σ' 17).eval _ = _
    rw [fixed_sv hfx (by decide)]
    rfl
  refine Eventually.mono (At2.callS (Stp := AtStop) hA hm hpc hspec hPc hi hok
    (Rc := fun a => (σ.own a ∨ scratch st1.data S' a ∨ G a ∨ (st1.data.dmem.get? a).isNone) ∧
      ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ i < n,
        a ≠ b + BitVec.ofNat 64 i)
    (H' := Hv m0) (P' := Pq rt σ S m0 B Q') ?_) fun st2 h => h.imp (fun h => ⟨_, h⟩) fun h => h
  intro st2 hq
  obtain ⟨hpost, hdf2⟩ := hQc st2.data hq
  have hkeep2 : Keeps σ S m0 st2.data.dmem := fun a ha =>
    (hpost.2.2.2.1 a fun h => by
      rcases h with h | h | h | h
      · exact ha.2.1 h
      · exact ha.2.2.1 (callee_scratch hpre hS' hrsp h).2.2
      · exact ha.2.2.2 (hG a h)
      · have := hk01.getRt ha.2.1 ha.1
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this).trans (hkeep1 a ha)
  rw [gC_nil]
  refine ⟨call_eff hpre hS hS' hregA hk1 hk01 hA.wf hrsp hG hpost hcl,
    (fun cc hcc => by cases hcc), fresh_of hpre hS (hk01.trans_rt hpost.keep (fun _ h => h) fun _ h => .inl h) hreg hba,
    hal st2.data hkeep2, (fun q hq => by rw [hbd] at hq; cases hq), (fun a h => ?_),
    hdf2, hpost.2.1, hreg, hba, hQ' st2.data hq hkeep2 hpost.2.2.2.1⟩
  rcases h with h | h
  · rcases inLim_append.mp h with h | h
    · rcases inLim_append.mp h with h | h
      · obtain ⟨q, hq, rest⟩ := h
        obtain rfl := hcA.2 q hq
        exact .inl (frameByte_dirty hpre hS hcB hdB e17
          (dirty_frame hA hcA ⟨_, List.mem_singleton_self _, rest⟩))
      · rcases writable_cases hA hcA hregA.bornVS h with h | h
        · exact .inl (frameByte_dirty hpre hS hcB hdB e17 h)
        · exact .inr (.inl h)
    · exact .inr (.inl (hclv a h))
  · exact .inr (.inl h)

/-! ## The callees' preconditions -/

omit [Host] in
/-- **A window of `usize`s**: `m` words from the `o`th. -/
theorem UsizesAt.window {d : DataMem} {b : BitVec 64} {ys : List Nat} (h : UsizesAt d b ys) {o m : Nat}
    (hm : 0 < m) (ho : o + m ≤ ys.length) :
    UsizesAt d (b + BitVec.ofNat 64 (8 * o)) ((ys.drop o).take m) := by
  obtain ⟨hnw, hw⟩ := h
  unfold NoWrap at hnw
  have hl : ((ys.drop o).take m).length = m := by simp; omega
  refine ⟨by unfold NoWrap; rw [hl, toNat_add_ofNat _ _ (by omega)]; omega, fun i hi => ?_⟩
  rw [hl] at hi
  have := hw (o + i) (by omega)
  rw [off, addr_add, ← Nat.mul_add]
  simpa [List.getElem_take, List.getElem_drop] using this

omit [Host] in
/-- A word of a `keySort` of a window of `xs` is a word of `xs`. -/
theorem mem_keySort_window {ys : List Nat} {o m x : Nat}
    (h : x ∈ keySort sizes ((ys.drop o).take m)) : x ∈ ys :=
  List.mem_of_mem_drop (List.mem_of_mem_take ((keySort_perm sizes _).mem_iff.mp h))

/-- **`sort4_stable`'s precondition** on the four words of `xs` from the `o`th, its output at the
scratch's word `j`. -/
theorem sort4_pre (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS' : S' + 128 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 128) (hk : KeptRel (rtRel σ.own) m0.dmem d.dmem)
    (hinv : rt.Inv σ d.dmem) (hdf : d.df = false) (hkeep : Keeps σ S m0 d.dmem)
    (hv : UsizesAt d.dmem (reg m0 .rdi) xs) {o j : Nat} (ho : o + 4 ≤ xs.length)
    (hj : j + 4 ≤ (reg m0 .rcx).toNat)
    (hrdi : reg d .rdi = reg m0 .rdi + BitVec.ofNat 64 (8 * o))
    (hrsi : reg d .rsi = reg m0 .rdx + BitVec.ofNat 64 (8 * j)) (hrdx : reg d .rdx = sp)
    (hrcx : reg d .rcx = BitVec.ofNat 64 sizes.length) :
    Sort4Pre rt S' σ sizes ((xs.drop o).take 4) d := by
  obtain ⟨-, -, -, hlt, -, hms, -⟩ := pre_parts hpre
  obtain ⟨hall, hpw⟩ := rsAll_ok hpre
  have hvs : RangeOk σ S m0 (reg m0 .rdi, 8 * xs.length) := hall _ (by simp [rsAll])
  have hss : RangeOk σ S m0 (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) := hall _ (by simp [rsAll])
  have hsp : RangeOk σ S m0 (sp, 8 * sizes.length) := hall _ (by simp [rsAll, rsMine])
  have hnwv := hvs.1.1
  have hnws := hss.1.1
  unfold NoWrap at hnwv hnws
  simp only at hnwv hnws
  have wv : Within (reg m0 .rdi + BitVec.ofNat 64 (8 * o), 32) (reg m0 .rdi, 8 * xs.length) := by
    unfold Within; simp only; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have ws : Within (reg m0 .rdx + BitVec.ofNat 64 (8 * j), 32)
      (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) := by
    unfold Within; simp only; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have wsp : Within (sp, 8 * sizes.length) (sp, 8 * sizes.length) := ⟨le_rfl, le_rfl⟩
  have ap_vs : Apart (reg m0 .rdi) (8 * xs.length) (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) :=
    List.rel_of_pairwise_cons hpw (a' := (reg m0 .rdx, _)) (by simp)
  have ap_vsp : Apart (reg m0 .rdi) (8 * xs.length) sp (8 * sizes.length) :=
    List.rel_of_pairwise_cons hpw (a' := (sp, _)) (by simp [rsMine])
  have ap_ssp : Apart (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) sp (8 * sizes.length) :=
    List.rel_of_pairwise_cons (List.pairwise_cons.mp hpw).2 (a' := (sp, _)) (by simp [rsMine])
  refine ⟨callee_rtPre hpre hS' hd hk hkeep hinv, by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_, hdf⟩
  · rw [hrdi]; exact UsizesAt.window hv (by decide) ho
  · rw [hrsi]
    intro i hi
    have := hk.getRt (VS.ok hpre (Or.inr (inRange_lt (show 8 * j + i < 8 * (reg m0 .rcx).toNat by omega)))).1
      (hms (8 * j + i) (by omega))
    rwa [addr_add]
  · rw [hrdx]; exact sizes_of hpre hkeep
  · rw [hrcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hsp.1.1; unfold NoWrap at this; omega)]
  · exact fun x hx => hlt x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  · rw [hrdi, hrsi, hrdx]
    refine callee_regions hpre hS' hd (fun x hx => ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hss.sub ws
      · exact hvs.sub wv
      · exact hsp
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      exact ⟨⟨ws.apart wv (by unfold Apart at ap_vs ⊢; simp only at ap_vs ⊢; omega),
        ws.apart wsp ap_ssp⟩,
        wv.apart wsp ap_vsp⟩

/-- A range of `v` or of the scratch. -/
def InVS (m0 : MachineData) (xs : List Nat) (x : BitVec 64 × Nat) : Prop :=
  Within x (reg m0 .rdi, 8 * xs.length) ∨ Within x (reg m0 .rdx, 8 * (reg m0 .rcx).toNat)

/-- A range of `v` or of the scratch: off the stack, not the runtime's, apart from `sizes` and the
captured pointer and length, data memory at the entry. -/
theorem InVS.ok (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {x : BitVec 64 × Nat}
    (h : InVS m0 xs x) :
    RangeOk σ S m0 x ∧ Apart x.1 x.2 sp (8 * sizes.length) ∧ Apart x.1 x.2 c 16 ∧
      Mapped m0.dmem x.1 x.2 := by
  obtain ⟨-, hv, -, -, -, hms, -⟩ := pre_parts hpre
  obtain ⟨hall, hpw⟩ := rsAll_ok hpre
  have wsp : Within (sp, 8 * sizes.length) (sp, 8 * sizes.length) := ⟨le_rfl, le_rfl⟩
  have wc : Within (c, 16) (c, 16) := ⟨le_rfl, le_rfl⟩
  have hmv := StackOffsets.usizes_mapped hv
  rcases h with h | h
  · refine ⟨(hall _ (by simp [rsAll])).sub h,
      h.apart wsp (List.rel_of_pairwise_cons hpw (a' := (sp, _)) (by simp [rsMine])),
      h.apart wc (List.rel_of_pairwise_cons hpw (a' := (c, _)) (by simp [rsMine])),
      fun i hi => ?_⟩
    have := hmv (x.1.toNat - (reg m0 .rdi).toNat + i) (by unfold Within at h; simp only at h; omega)
    have hnw := (hall _ (List.mem_cons_self ..)).1.1
    unfold NoWrap Within at *; simp only at *
    rwa [show reg m0 .rdi + BitVec.ofNat 64 (x.1.toNat - (reg m0 .rdi).toNat + i) =
      x.1 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega] at this
  · have hpw' := (List.pairwise_cons.mp hpw).2
    refine ⟨(hall _ (by simp [rsAll])).sub h,
      h.apart wsp (List.rel_of_pairwise_cons hpw' (a' := (sp, _)) (by simp [rsMine])),
      h.apart wc (List.rel_of_pairwise_cons hpw' (a' := (c, _)) (by simp [rsMine])),
      fun i hi => ?_⟩
    have := hms (x.1.toNat - (reg m0 .rdx).toNat + i) (by unfold Within at h; simp only at h; omega)
    have hnw := (hall _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1.1
    unfold NoWrap Within at *; simp only at *
    rwa [show reg m0 .rdx + BitVec.ofNat 64 (x.1.toNat - (reg m0 .rdx).toNat + i) =
      x.1 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega] at this

/-- **`bidirectional_merge`'s precondition**: the runs `l` and `r` at RDI, the destination at RDX,
both ranges of `v` or the scratch and apart. -/
theorem merge_pre (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS' : S' + 128 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 128) (hk : KeptRel (rtRel σ.own) m0.dmem d.dmem)
    (hinv : rt.Inv σ d.dmem) (hdf : d.df = false) (hkeep : Keeps σ S m0 d.dmem) {l r : List Nat}
    (hsrc : UsizesAt d.dmem (reg d .rdi) (l ++ r)) (hrsi : (reg d .rsi).toNat = (l ++ r).length)
    (hl : l.length = (l ++ r).length / 2) (h2 : 2 ≤ (l ++ r).length) (hls : l.Pairwise (KeyLe sizes))
    (hrs : r.Pairwise (KeyLe sizes)) (hnd : (l ++ r).Nodup) (hlt : ∀ x ∈ l ++ r, x < sizes.length)
    (hrcx : reg d .rcx = c) (hs : InVS m0 xs (reg d .rdi, 8 * (l ++ r).length))
    (hds : InVS m0 xs (reg d .rdx, 8 * (l ++ r).length))
    (hap : Apart (reg d .rdx) (8 * (l ++ r).length) (reg d .rdi) (8 * (l ++ r).length)) :
    MergePre rt S' σ sizes l r sp d := by
  obtain ⟨hs1, hs2, hs3, -⟩ := hs.ok hpre
  obtain ⟨hd1, hd2, hd3, hd4⟩ := hds.ok hpre
  obtain ⟨hall, hpw⟩ := rsAll_ok hpre
  have hsp : RangeOk σ S m0 (sp, 8 * sizes.length) := hall _ (by simp [rsAll, rsMine])
  have hc : RangeOk σ S m0 (c, 16) := hall _ (by simp [rsAll, rsMine])
  have hspc : Apart sp (8 * sizes.length) c 16 := by
    have := List.rel_of_pairwise_cons
      (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2 (a' := (c, 16)) (by simp)
    exact this
  refine ⟨callee_rtPre hpre hS' hd hk hkeep hinv, hsrc, hrsi, hl, h2, hls, hrs, hnd, hlt,
    fun i hi => hk.getRt (hd1.2.1 i hi) (hd4 i hi), by rw [hrcx]; exact (clos_of hpre hkeep).2, ?_, hdf⟩
  rw [hrcx]
  refine callee_regions hpre hS' hd (fun x hx => ?_) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hd1
    · exact hs1
    · exact hsp
    · exact hc
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    exact ⟨⟨hap, hd2, hd3⟩, ⟨hs2, hs3⟩, hspc⟩

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
