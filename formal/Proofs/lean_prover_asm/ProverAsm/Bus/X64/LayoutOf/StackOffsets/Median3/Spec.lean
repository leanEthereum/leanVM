module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3.StepM

/-!
# `median3_rec`'s contract

`x_step`: from `ms`, the bounds check of `*c` passes and the function returns `a`, `b` or `c`
(`ret_post`). `median3_lt`: given the contract for runs shorter than `N` with `S'` bytes of stack,
the code meets it for runs shorter than `8 N` with `S' + 64`. `median3_spec`: by induction, the
contract (`Median3Spec`) with `1408` bytes of stack, for any run (`n < 2^64 ≤ 8^22`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure0

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-- Where a run of `median3_rec` ends: its return with `Median3Post`, or `Stp`. -/
def Done [Kraken.Labels] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (σ : RtState) (xs : List Nat)
    (v : BitVec 64)
    (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Median3Post rt S σ xs v m0 st.data) ∨
    Stp st

section
variable [Host] {rt : Runtime} {S S' N : Nat} {σ : RtState} {sizes xs : List Nat}
  {v c sp : BitVec 64} {m0 : MachineData} {k : Nat}

omit [Host] in
/-- The exit's `RtPost` with the data memory kept outside the runtime's entry memory: `rtPost_frame`
with `KeptRel` in place of `Kept`. -/
theorem rtPost_frame_rt [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m m' : MachineData}
    {G : BitVec 64 → Prop} (hpre : RtPre rt S σ m) (hs : SavedRel (rtRel σ.own) m m')
    (hk : KeptRel (rtRel σ.own) m.dmem m'.dmem) (hinv : rt.Inv σ m'.dmem)
    (hso : SameOutside m.dmem m'.dmem
      (fun p ↦ σ.own p ∨ scratch m S p ∨ G p ∨ (m.dmem.get? p).isNone))
    (hG : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ G (gotAddr l + BitVec.ofNat 64 i)) :
    RtPost rt S σ σ G m m' := by
  obtain ⟨-, -, hla, -, hg, hgo⟩ := hpre
  refine ⟨rtPost_saved hs fun _ h => h, hinv, hla.kept_rt hk, hso, fun _ h => .inl h,
    LibcWitness.GotSlots.frame hg fun l hl i hi => hso _ ?_, rfl, rfl⟩
  rintro (h | h | h | h)
  · exact (hg.1 l hl).2.2 i hi h
  · exact hgo l hl i hi (LibcWitness.scratch_scratchRet h)
  · exact hG l hl i hi h
  · have hm := (hg.1 l hl).1.1 i hi
    rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm

/-- **A return from `ms`** with a word of `xs` in RAX: `Median3Post`. -/
theorem ret_post (hpre : Median3Pre rt S σ sizes xs v c sp m0) (hS : 64 ≤ S)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 64 (Out σ S m0) NoH ms P g st (rtRel σ.own)) (hdf : st.data.df = false)
    (hinv : rt.Inv σ st.data.dmem) (hm : Match (ms.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (ms.envAt k g st.data)))
    (hok : exitOk 64 ms.toCut Sy (.var 16) [(0, 0, 64)] = true)
    (hw : writesWithin Sy [(0, 0, 64)] = true) (hrax : Elem v xs.length (reg st'.data .rax)) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ Median3Post rt S σ xs v m0 st'.data := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := [(0, 0, 64)]) hok
  obtain ⟨i, hi, hr⟩ := hrax
  have e17 : g 17 = rspOf m0 - BitVec.ofNat 64 64 := by rw [← hA.fixed.base]; simp
  refine ⟨e1, e2, rtPost_frame_rt hpre.1 e3 (hA.kept.trans (hm.kept_ro hA.wf))
    (inv_leaf hpre hS hA rfl hm hw hinv) (e4.mono fun a h => ?_) (fun _ _ _ _ h => h),
    ⟨i, by omega, hr⟩, (Coarsen.df_leaf hm).trans hdf⟩
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h | h | h
  · simp only [ms, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    have key : ∀ {b : BitVec 64} {sz : Nat}, (ms.envAt k g st.data).regions[0]? = some (b, sz) →
        b.toNat + 0 ≤ a.toNat → a.toNat < b.toNat + 64 → scratch m0 S a := fun hb h1 h2 => by
      have hb' : (ms.regions g)[0]? = some (g 17, 72) := rfl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans hb'))
      rw [e17, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)] at h1 h2
      unfold scratch
      rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
      omega
    rcases hq with rfl | rfl <;> exact .inr (.inl (key hb h1 h2))
  · exact h.elim
  · rcases h with h | h
    · exact .inl h
    · refine .inr (.inl ?_)
      unfold scratch
      rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega)] at h ⊢
      omega
  · exact .inr (.inr (.inr h))

/-- **From `ms` to the return.** -/
theorem x_step (hp : Placed code k) (hS : 64 ≤ S) (hpre : Median3Pre rt S σ sizes xs v c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 64 (Out σ S m0) NoH ms (PMs rt σ c v xs.length sizes.length) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (Done Stp rt S σ xs v m0) st := by
  obtain ⟨⟨hdf, hinv, -, e19, e20, e21⟩, e33⟩ := id hA.p
  obtain ⟨ic, hic, hcc⟩ := id e21
  have hkA := keeps_at hpre hS hA frameCut_ms
  let E := ms.envAt k g st.data
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  have Lc : E.load 5 0 8 = BitVec.ofNat 64 (xs.getD ic 0) :=
    Sort4.load_elem (show some (g 21, 8) = _ by rw [hcc]) (src_of hpre hkA) (by omega)
  obtain ⟨rax1, b, rax2⟩ := raxMs
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMs ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    trivial⟩
  · refine (panic_false hc.1 ?_).elim
    show (E.load 5 0 8).toNat < (g 33).toNat
    rw [Lc, e33]; exact elem_lt hpre (by omega)
  · refine .done _ (.inl (ret_post hpre hS hA hdf hinv hm hpc okX1 wwMs1 ?_))
    rw [show reg st'.data .rax = _ from hm.regs .rax _ rax1]
    show Elem v xs.length (E.base 3 + BitVec.ofInt 64 0)
    rw [z0, BitVec.add_zero]; exact e19
  · refine .done _ (.inl (ret_post hpre hS hA hdf hinv hm hpc okX2 wwMs2 ?_))
    rw [show reg st'.data .rax = _ from hm.regs .rax _ rax2]
    show Elem v xs.length (if b.eval E then E.base 5 + BitVec.ofInt 64 0 else E.base 4 + BitVec.ofInt 64 0)
    rw [z0, BitVec.add_zero, BitVec.add_zero]
    split
    · exact e21
    · exact e20

/-- **One level of the recursion**: the contract for runs shorter than `N` with `S'` bytes of stack
gives it for runs shorter than `8 N` with `S' + 64`. -/
theorem median3_lt (hp : Placed code k) (hrec : Median3LtS Stp rt S' N) (hS' : S' + 64 ≤ S) :
    Median3LtS Stp rt S (8 * N) := by
  intro σ sizes xs v c sp m0 ⟨hpre, hN⟩
  have hS : 64 ≤ S := by omega
  have hl : Kraken.label! median3Label = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  have tail : ∀ st, (∃ g, At2 k m0 64 (Out σ S m0) NoH md (PMd rt σ c v xs.length) g st (rtRel σ.own)) →
      Eventually (step1 Host.exe) (Done Stp rt S σ xs v m0) st := fun st ⟨_, hA⟩ =>
    Eventually.bind (md_step hp hS hpre hA) fun _ ⟨_, hA'⟩ => x_step hp hS hpre hA'
  refine Eventually.bind (e_step hp hrec hS' hpre hN) fun st h => ?_
  rcases h with h | ⟨_, hA⟩ | h
  · exact tail st h
  · refine Eventually.bind (k1_step hp hrec hS' hpre hN hA) fun st h => ?_
    rcases h with ⟨_, hA⟩ | h
    · refine Eventually.bind (k2_step hp hrec hS' hpre hN hA) fun st h => ?_
      rcases h with ⟨_, hA⟩ | h
      · exact Eventually.bind (k3_step hp hS hpre hA) tail
      · exact .done _ (.inr h)
    · exact .done _ (.inr h)
  · exact .done _ (.inr h)

/-- **The recursion's depth**: runs shorter than `8^d` with `64 d` bytes of stack. -/
theorem median3_pow (hp : Placed code k) : ∀ d S, 64 * d ≤ S → Median3LtS Stp rt S (8 ^ d)
  | 0, _, _ => fun _ _ _ _ _ _ _ ⟨hpre, hN⟩ => absurd (pre_parts hpre).2.2.2.1 (by
      rw [Nat.pow_zero] at hN; omega)
  | d + 1, S, hS => by
    rw [Nat.pow_succ, Nat.mul_comm]
    exact median3_lt hp (median3_pow hp d (S - 64) (by omega)) (by omega)

/-- **`median3_rec` meets its contract**, with `1408` bytes of stack. -/
theorem median3_to (hp : Placed code k) (hS : 1408 ≤ S) : Median3S Stp rt S :=
  fun σ sizes xs v c sp m hpre => median3_pow hp 22 S (by omega) σ sizes xs v c sp m
    ⟨hpre, Nat.lt_of_lt_of_le (reg m .rcx).isLt (by norm_num)⟩

/-- `median3_to` for a run that ends at its return or at a stop of the program. -/
theorem median3_spec (hp : Placed code k) (hS : 1408 ≤ S) : Median3Spec rt S :=
  median3_to (Stp := AtStop) hp hS

end

end

/-- info: 'ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3.median3_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms median3_spec

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3
