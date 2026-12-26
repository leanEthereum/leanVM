module

public import ProverAsm.Bus.X64.Sort.Median3K.Steps

/-!
# `median3_rec`'s contract, for every monomorph of the shape

`x_step`: from the median's block the function returns `a`, `b` or `c` (`pick_eval`, `ret_post`). `median3_lt`: given
the contract for runs shorter than `N` with `S'` bytes of stack, the code meets it for runs shorter than `8 N` with
`S' + 64`. `median3_spec`: by induction, the contract (`Median3Spec`) with `1408` bytes of stack, for any run
(`n < 2^64 ≤ 8^22`). The induction ends a run at the return or at `Stp`: a stop entry for `median3_spec`, nothing for
`median3_spec_nostop` (`Spec`), the code calling none.
-/

namespace ProverAsm.Bus.X64.Sort.Median3K

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Runtime.LibcWitness (GotSlots.frame)

set_option Elab.async false

@[expose] public section

/-- **A picked value** is the base of region 1, 2 or 3. -/
theorem pick_eval [Kraken.Labels] (E : Env) : ∀ x : Sym, pick x = true →
    x.eval E = E.base 1 ∨ x.eval E = E.base 2 ∨ x.eval E = E.base 3
  | .ptr r o, h => by
    simp only [pick, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [Sym.eval, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rcases h with (rfl | rfl) | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  | .ite c a b, h => by
    simp only [pick, Bool.and_eq_true] at h
    simp only [Sym.eval]
    split
    · exact pick_eval E a h.1
    · exact pick_eval E b h.2
  | .lit _, h | .reg _, h | .var _, h | .label _, h | .load .., h | .loadx .., h | .retAddr, h | .vreg .., h
  | .bin .., h | .un .., h | .tern .., h => by simp [pick] at h

/-- Where a run of `median3_rec` ends: its return with `Median3Post`, or `Stp`. -/
def Done [Kraken.Labels] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (σ : RtState) (sz len : Nat)
    (v : BitVec 64) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Median3Post rt S σ sz len v m0 st.data) ∨ Stp st

section
variable [Host] {Stp : MachineState → Prop} {α : Type} {rt : Runtime} {S S' N : Nat} {σ : RtState} {At : DataMem → BitVec 64 → α → Prop}
  {xs : List α} {v : BitVec 64} {m0 : MachineData} {k : Nat} {s : Shape}

/-- **A return from the median's block** with an element of the slice in RAX: `Median3Post`. -/
theorem ret_post (hpre : Median3Pre rt S σ At s.sz xs v m0) (hS : 64 ≤ S)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 64 (Out σ S m0) NoH (md s) P g st (rtRel σ.own)) (hdf : st.data.df = false)
    (hinv : rt.Inv σ st.data.dmem) (hm : Match ((md s).envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval ((md s).envAt k g st.data)))
    (hok : exitOk 64 (md s).toCut Sy (.var 16) frW = true)
    (hw : writesWithin Sy frW = true) (hrax : Elem s.sz v xs.length (reg st'.data .rax)) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ Median3Post rt S σ s.sz xs.length v m0 st'.data := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := frW) hok
  have e17 : g 17 = rspOf m0 - BitVec.ofNat 64 64 := by rw [← hA.fixed.base]; simp
  have hk : KeptRel (rtRel σ.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hkeep := keeps_leaf hpre hS hA (frameCut_md s) hm hw
  obtain ⟨i, hi, hr⟩ := hrax
  refine ⟨e1, e2, ⟨rtPost_saved e3 fun _ h => h, inv_leaf hpre hS hA rfl hm hw hinv, liveApart_rt hpre.1.2.2.1 hk,
    e4.mono fun a h => ?_, fun a h => .inl h,
    GotSlots.frame hpre.1.2.2.2.2.1 fun l hl i hi => hkeep _ ⟨(hpre.1.2.2.2.2.1.1 l hl).1.1 i hi,
      (hpre.1.2.2.2.2.1.1 l hl).2.2 i hi, hpre.1.2.2.2.2.2 l hl i hi⟩, rfl, rfl⟩, ⟨i, by omega, hr⟩,
    (Coarsen.df_leaf hm).trans hdf⟩
  rcases h with ⟨q, hq, b, n, hb, h1, h2⟩ | h | h | h
  · simp only [md, frW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    have key : ∀ {b : BitVec 64} {n : Nat}, ((md s).envAt k g st.data).regions[0]? = some (b, n) →
        b.toNat + 0 ≤ a.toNat → a.toNat < b.toNat + 64 → scratch m0 S a := fun hb h1 h2 => by
      have hb' : ((md s).regions g)[0]? = some (g 17, 72) := rfl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans hb'))
      rw [e17, rsp_sub (by omega)] at h1 h2
      unfold scratch
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
      omega
    rcases hq with rfl | rfl <;> exact .inr (.inl (key hb h1 h2))
  · exact h.elim
  · rcases h with h | h
    · exact .inl h
    · refine .inr (.inl ?_)
      unfold scratch
      rw [inRange_iff (by rw [rsp_sub hS0]; omega)] at h ⊢
      omega
  · exact .inr (.inr (.inr h))

variable (C : Code s) (hloc : Local At s.sz) (hmap : ElemMapped At s.sz)

/-- **From the median's block to the return.** -/
theorem x_step (hp : Placed C.code k) (hS : 64 ≤ S) (hpre : Median3Pre rt S σ At s.sz xs v m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 64 (Out σ S m0) NoH (md s) (PMd rt σ s.sz v xs.length) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (Done Stp rt S σ s.sz xs.length v m0) st := by
  obtain ⟨hdf, hinv, e19, e20, e21⟩ := id hA.p
  obtain ⟨lv, hw, hall⟩ := C.wMd
  have hok : ∀ lf ∈ lv, retOk s lf = true := List.all_eq_true.mp hall
  have hstop : ∀ lf ∈ lv, lf.stop = .ret (.var 16) := fun lf h => by
    have := hok lf h
    simp only [retOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1
  let E := (md s).envAt k g st.data
  refine At2.walk hp hA (cuts := cuts s) (jt := C.jt) hw
    (allOf_of_forall fun lf h => by rw [hstop lf h]; trivial) (allOf_of_forall fun lf h => ?_)
  rintro st' ⟨hm, -, hpc⟩
  have h := hok lf h
  simp only [retOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hst, hx⟩, hww⟩, hrax⟩ := h
  rw [hst] at hpc
  refine .done _ (.inl (ret_post hpre hS hA hdf hinv hm hpc hx hww ?_))
  unfold pickR at hrax
  split at hrax
  · rename_i x hx'
    rw [show reg st'.data .rax = _ from hm.regs .rax x hx']
    rcases pick_eval E x hrax with h | h | h <;> rw [h]
    · rw [Env.base_eq (show E.regions[1]? = some (g 19, s.sz) from rfl)]; exact e19
    · rw [Env.base_eq (show E.regions[2]? = some (g 20, s.sz) from rfl)]; exact e20
    · rw [Env.base_eq (show E.regions[3]? = some (g 21, s.sz) from rfl)]; exact e21
  · cases hrax

include hloc hmap in
/-- **One level of the recursion**: the contract for runs shorter than `N` with `S'` bytes of stack gives it for runs
shorter than `8 N` with `S' + 64`. -/
theorem median3_lt (hp : Placed C.code k) (hl : Kraken.label! C.l = Host.addrOf (k + 0))
    (hrec : SpecLtS Stp C.l rt S' At s.sz N) (hS' : S' + 64 ≤ S) : SpecLtS Stp C.l rt S At s.sz (8 * N) := by
  intro σ xs v m0 ⟨hpre, hN⟩
  have hS : 64 ≤ S := by omega
  rw [hl, Nat.add_zero]
  have tail : ∀ st, (∃ g, At2 k m0 64 (Out σ S m0) NoH (md s) (PMd rt σ s.sz v xs.length) g st (rtRel σ.own)) →
      Eventually (step1 Host.exe) (Done Stp rt S σ s.sz xs.length v m0) st := fun st ⟨_, hA⟩ =>
    x_step C hp hS hpre hA
  refine Eventually.bind (e_step C hloc hmap hp hrec hS' hpre hN) fun st h => ?_
  rcases h with h | ⟨_, hA⟩ | h
  · exact tail st h
  · refine Eventually.bind (k1_step C hloc hmap hp hrec hS' hpre hN hA) fun st h => ?_
    rcases h with ⟨_, hA⟩ | h
    · refine Eventually.bind (k2_step C hloc hmap hp hrec hS' hpre hN hA) fun st h => ?_
      rcases h with ⟨_, hA⟩ | h
      · exact Eventually.bind (k3_step C hmap hp hS hpre hA) tail
      · exact .done _ (.inr h)
    · exact .done _ (.inr h)
  · exact .done _ (.inr h)

include hloc hmap in
/-- **The recursion's depth**: runs shorter than `8^d` with `64 d` bytes of stack. -/
theorem median3_pow (hp : Placed C.code k) (hl : Kraken.label! C.l = Host.addrOf (k + 0)) :
    ∀ d S, 64 * d ≤ S → SpecLtS Stp C.l rt S At s.sz (8 ^ d)
  | 0, _, _ => fun _ _ _ _ ⟨hpre, hN⟩ => absurd hpre.2.2.1 (by rw [Nat.pow_zero] at hN; omega)
  | d + 1, S, hS => by
    rw [Nat.pow_succ, Nat.mul_comm]
    exact median3_lt C hloc hmap hp hl (median3_pow hp hl d (S - 64) (by omega)) (by omega)

include hloc hmap in
/-- **A `median3_rec` of the shape meets its contract**, with `1408` bytes of stack. -/
theorem median3_spec (hp : Placed C.code k) (hl : Kraken.label! C.l = Host.addrOf (k + 0)) (hS : 1408 ≤ S) :
    Median3Spec C.l rt S At s.sz :=
  fun σ xs v m hpre => median3_pow C hloc hmap hp hl 22 S (by omega) σ xs v m
    ⟨hpre, Nat.lt_of_lt_of_le (reg m .rcx).isLt (by norm_num)⟩

include hloc hmap in
/-- **A `median3_rec` of the shape meets its contract without a stop**: its code calls no stop entry, so the
induction holds with none (`Stp := False`). -/
theorem median3_spec_nostop (hp : Placed C.code k) (hl : Kraken.label! C.l = Host.addrOf (k + 0))
    (hS : 1408 ≤ S) : ∀ σ xs v, Spec (Kraken.label! C.l) (Median3Pre rt S σ At s.sz xs v)
      (Median3Post rt S σ s.sz xs.length v) :=
  fun σ xs v m hpre => (median3_pow (Stp := fun _ => False) C hloc hmap hp hl 22 S (by omega) σ xs v m
    ⟨hpre, Nat.lt_of_lt_of_le (reg m .rcx).isLt (by norm_num)⟩).mono fun _ h => h.resolve_right id

end

end

end ProverAsm.Bus.X64.Sort.Median3K
