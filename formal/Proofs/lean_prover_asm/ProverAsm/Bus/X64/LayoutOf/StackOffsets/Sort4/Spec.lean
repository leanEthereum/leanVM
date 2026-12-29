module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.StepF

/-!
# `sort4_stable`'s contract

`x_step`: from `f`, the fifth comparison `c5 = is_less(unknown_right, unknown_left)`, the four words
written at RSI, and the return: they are `sort4M` of the four (`out_eq`), so `keySort` of them
(`sort4M_eq_keySort`). `sort4_spec`: the ingested code placed on the host meets `Sort4Spec` with
`56` bytes of stack.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure02

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-- `c5 = is_less(unknown_right, unknown_left)`. -/
def c5B (sizes xs : List Nat) : Bool :=
  isLess sizes (xs.getD (iUR sizes xs) 0) (xs.getD (iUL sizes xs) 0)

/-- The four words written, by the comparisons. -/
def outM (sizes xs : List Nat) : List Nat :=
  [xs.getD (if c3B sizes xs then iC sizes xs else iA sizes xs) 0,
    xs.getD (if c5B sizes xs then iUR sizes xs else iUL sizes xs) 0,
    xs.getD (if c5B sizes xs then iUL sizes xs else iUR sizes xs) 0,
    xs.getD (if c4B sizes xs then iB sizes xs else iD sizes xs) 0]

/-- **The words written are `sort4_stable`'s.** -/
theorem out_eq (sizes : List Nat) (x0 x1 x2 x3 : Nat) :
    outM sizes [x0, x1, x2, x3] = sort4M (isLess sizes) x0 x1 x2 x3 := by
  unfold outM c5B c3B c4B iUL iUR iA iB iC iD c1B c2B sort4M sort4Sel
  simp only [apply_ite (fun i => List.getD [x0, x1, x2, x3] i 0), List.getD_cons_zero,
    List.getD_cons_succ, c3B, c4B, iA, iB, iC, iD, c1B, c2B]

/-- **The words written are `keySort` of the four.** -/
theorem outM_eq_keySort (sizes xs : List Nat) (hlen : xs.length = 4) :
    outM sizes xs = keySort sizes xs := by
  match xs, hlen with
  | [x0, x1, x2, x3], _ => rw [out_eq, sort4M_eq_keySort]

theorem toNat_ite_ofNat (c : Bool) (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if c then BitVec.ofNat 64 x else BitVec.ofNat 64 y).toNat = if c then x else y := by
  cases c
  · exact Nat.mod_eq_of_lt hy
  · exact Nat.mod_eq_of_lt hx

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {sizes xs : List Nat} {m0 : MachineData}
  {k : Nat}

/-- Where `sort4_stable` ends: its return with `Sort4Post`, or `Stp`. -/
def Done [Kraken.Labels] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (σ : RtState) (sizes xs : List Nat)
    (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Sort4Post rt S σ sizes xs m0 st.data) ∨
    Stp st

/-- **From `f` to the return.** -/
theorem x_step (hp : Placed code k) (hpre : Sort4Pre rt S σ sizes xs m0) (hS : 56 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 56 NoOut NoH f (PF rt σ sizes xs) g st) :
    Eventually (step1 Host.exe) (Done Stp rt S σ sizes xs m0) st := by
  obtain ⟨⟨⟨⟨hdf, hinv, hbase⟩, -, -⟩, h32, h33, h34, -, -, -, -⟩, h39, h40, h41, h42, h43, h44,
    h45⟩ := hA.p
  have hfrA := at_fr hA frameCut_f
  obtain ⟨-, -, hx, h2⟩ := reads_b (k := k) (c := f) hpre hS hfrA hA.fixed rfl
    (fun i hi => by interval_cases i <;> rfl) hbase
  have hlen : xs.length = 4 := hpre.2.1
  have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have hsz := sizes_of hpre hS hfrA
  have hsrc := src_of hpre hS hfrA
  let E := f.envAt k g st.data
  have LE : ∀ (r j i : Nat), i < 4 → E.regions[r]? = some (g j, 8) →
      g j = g 5 + BitVec.ofNat 64 (8 * i) → E.load r 0 8 = BitVec.ofNat 64 (xs.getD i 0) :=
    fun r j i hi hr hj => load_elem (by rw [hr, hj, h5]) hsrc (by rw [hlen]; exact hi)
  have LS : ∀ (r j i : Nat), i < 4 → E.regions[r]? = some (g j, 8) →
      g j = g 3 + BitVec.ofNat 64 (xs.getD i 0) * BitVec.ofNat 64 8 →
      E.load r 0 8 = BitVec.ofNat 64 (sizes.getD (xs.getD i 0) 0) := fun r j i hi hr hj =>
    load_size (by rw [hr, hj, h3]) hsz (hx i hi)
  have L7 := LE 7 34 (iD sizes xs) (iD_lt sizes xs) rfl h34
  have L8 := LE 8 39 (iUR sizes xs) (iUR_lt sizes xs) rfl h39
  have L9 := LE 9 40 (iUL sizes xs) (iUL_lt sizes xs) rfl h40
  have L10 := LE 10 41 (iB sizes xs) (iB_lt sizes xs) rfl h41
  have L11 := LS 11 44 (iUL sizes xs) (iUL_lt sizes xs) rfl h44
  have L12 := LS 12 45 (iUR sizes xs) (iUR_lt sizes xs) rfl h45
  have hxb : ∀ i < 4, xs.getD i 0 < 2 ^ 64 := fun i hi => by
    have := hx i hi; have := (g 2).isLt; omega
  have hsb : ∀ j, sizes.getD j 0 < 2 ^ 64 := sizes_lt hpre
  have hlt : ∀ i < 4, (BitVec.ofNat 64 (xs.getD i 0)).toNat < sizes.length := fun i hi => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hxb i hi)]; exact hx i hi
  have E5 : c5Sym.eval E = bitv (c5B sizes xs) := by
    unfold c5Sym
    rw [eval_lessBit]
    show bitv (isLessV (E.load 11 0 8) (E.load 12 0 8) (E.load 8 0 8) (E.load 9 0 8)) = _
    rw [L8, L9, L11, L12, isLessV_eq sizes (hxb _ (iUR_lt sizes xs)) (hxb _ (iUL_lt sizes xs))
      (hsb _) (hsb _)]
    rfl
  have T3 : (tst (.var 43)).eval E = c3B sizes xs := eval_tst h43
  have T4 : (tst (.var 42)).eval E = c4B sizes xs := eval_tst h42
  have T5 := eval_tst E5
  -- the four words written, by the comparisons
  have hW : ∀ j < 4, ((outW.getD j (.lit 0)).eval E).toNat = (outM sizes xs).getD j 0 := by
    intro j hj
    have hb := hxb _ (iB_lt sizes xs)
    have hd := hxb _ (iD_lt sizes xs)
    have hul := hxb _ (iUL_lt sizes xs)
    have hur := hxb _ (iUR_lt sizes xs)
    interval_cases j
    · show (if (tst (.var 43)).eval E then g 32 else g 33).toNat = _
      rw [T3, h32, h33, toNat_ite_ofNat _ _ _ (hxb _ (iC_lt sizes xs)) (hxb _ (iA_lt sizes xs))]
      unfold outM; cases c3B sizes xs <;> rfl
    · show (if (tst c5Sym).eval E then E.load 8 0 8 else E.load 9 0 8).toNat = _
      rw [T5, L8, L9, toNat_ite_ofNat _ _ _ hur hul]
      unfold outM; cases c5B sizes xs <;> rfl
    · show (if (tst c5Sym).eval E then E.load 9 0 8 else E.load 8 0 8).toNat = _
      rw [T5, L8, L9, toNat_ite_ofNat _ _ _ hul hur]
      unfold outM; cases c5B sizes xs <;> rfl
    · show (if (tst (.var 42)).eval E then E.load 10 0 8 else E.load 7 0 8).toNat = _
      rw [T4, L7, L10, toNat_ite_ofNat _ _ _ hb hd]
      unfold outM; cases c4B sizes xs <;> rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wF ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    trivial⟩
  · refine (panic_false hc.1 ?_ h2).elim
    show (E.load 8 0 8).toNat < _
    rw [L8]; exact hlt _ (iUR_lt sizes xs)
  · refine (panic_false hc.1 ?_ h2).elim
    show (E.load 9 0 8).toNat < _
    rw [L9]; exact hlt _ (iUL_lt sizes xs)
  · obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := [(0, 0, 56), (2, 0, 32)]) okX
    obtain ⟨hrt, -, -, -, -, -, -, ⟨hoff, -⟩, -⟩ := id hpre
    have hoffD : OffStack m0 S (reg m0 .rsi) 32 := (hoff (reg m0 .rsi, 32) (by simp)).1
    have hownD : ∀ i < 32, ¬σ.own (off (reg m0 .rsi) i) := (hoff (reg m0 .rsi, 32) (by simp)).2.1
    obtain ⟨hS0, hS1⟩ := stack_facts hpre
    have hb2 : E.regions[2]? = some (reg m0 .rsi, 32) := by show some (g 4, 32) = _; rw [h4]
    -- a byte of the frame's region or of the destination's
    have hlim : ∀ a, InLim E (f.dirty ++ [(0, 0, 56), (2, 0, 32)]) a →
        ((rspOf m0).toNat - 56 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat) ∨
          InRange (reg m0 .rsi) 32 a := by
      rintro a ⟨q, hq, bb, sz, hbb, ha1, ha2⟩
      simp only [f, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact .inl (frame_region hA rfl hbb (le_refl 56) ha1 ha2)
      · exact .inl (frame_region hA rfl hbb (le_refl 56) ha1 ha2)
      · rw [hb2] at hbb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbb).symm
        exact .inr ((inRange_iff hoffD.1).mpr ⟨by omega, by omega⟩)
    have hnown : ∀ a, InLim E (f.dirty ++ [(0, 0, 56), (2, 0, 32)]) a → ¬σ.own a := fun a h => by
      rcases hlim a h with ⟨h1, h2⟩ | h
      · exact (frame_ok hpre hS h1 (by omega)).2.2
      · rw [inRange_iff hoffD.1] at h
        obtain ⟨i, hi, rfl⟩ := addr_of_range h.1 h.2
        exact hownD i hi
    have hW' : ∀ j < 4, UsizeAt st'.data.dmem (off (reg m0 .rsi) (8 * j)) ((outM sizes xs).getD j 0) :=
      fun j hj => by
        rw [← hW j hj]
        exact Coarsen.usize_leaf hm hb2 (by omega) (outWrites j hj)
    refine .done _ (.inl ⟨e1, e2, LibcWitness.rtPost_frame hrt e3 (hA.kept.trans (hm.kept_ro hA.wf)) ?_
      (e4.mono fun a h => ?_) (fun l hl i hi h =>
        (hpre.2.2.2.2.2.2.2.1.1 _ (List.mem_cons_self ..)).2.2 l hl i hi h), ?_,
      (Coarsen.df_leaf hm).trans hdf⟩)
    · exact inv_leaf hA.wf hm wwF (fun a h => hnown a (by
        obtain ⟨q, hq, h⟩ := h
        exact ⟨q, List.mem_append_right _ hq, h⟩)) hinv
    · rcases h with h | h | h | h
      · rcases hlim a h with ⟨h1, h2⟩ | h
        · refine .inr (.inl ?_)
          unfold scratch
          rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
          omega
        · exact .inr (.inr (.inl h))
      · exact h.elim
      · exact h.elim
      · exact .inr (.inr (.inr h))
    · rw [← outM_eq_keySort sizes xs hlen]
      refine ⟨by have := hoffD.1; unfold NoWrap at this ⊢; simp only [outM, List.length_cons,
        List.length_nil]; omega, fun i hi => ?_⟩
      have hi4 : i < 4 := by simpa [outM] using hi
      rw [List.getElem_eq_getD 0]
      exact hW' i hi4

/-- **`sort4_stable` meets its contract**, with `56` bytes of stack. -/
theorem sort4_to (hp : Placed code k) (hS : 56 ≤ S) : Sort4S Stp rt S := by
  intro σ sizes xs m0 hpre
  have hl : Kraken.label! sort4Label = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (b_step hp hpre hS) fun _ ⟨_, hB⟩ => ?_
  refine Eventually.bind (c_step hp hpre hS hB) fun _ ⟨_, hC⟩ => ?_
  refine Eventually.bind (d_step hp hpre hS hC) fun _ ⟨_, hD⟩ => ?_
  refine Eventually.bind (f_step hp hpre hS hD) fun _ ⟨_, hF⟩ => ?_
  exact x_step hp hpre hS hF

/-- `sort4_to` for a run that ends at its return or at a stop of the program. -/
theorem sort4_spec (hp : Placed code k) (hS : 56 ≤ S) : Sort4Spec rt S :=
  sort4_to (Stp := AtStop) hp hS

end

end

/-- info: 'ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.sort4_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sort4_spec

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4
