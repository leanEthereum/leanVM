module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.StepD

/-!
# `sort4_stable`: from `d` to `f`

`f_step`: the third and fourth comparisons, `c3 = is_less(c, a)` (ghost 43) and
`c4 = is_less(d, b)` (ghost 42), and the addresses they choose: `unknown_right` (ghost 39),
`unknown_left` (ghost 40), `b`'s (ghost 41), and the addresses of the two unknowns' sizes (ghosts 44
and 45).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure02

set_option Elab.async false

@[expose] public section

/-- `c3 = is_less(c, a)`. -/
def c3B (sizes xs : List Nat) : Bool := isLess sizes (xs.getD (iC sizes xs) 0) (xs.getD (iA sizes xs) 0)

/-- `c4 = is_less(d, b)`. -/
def c4B (sizes xs : List Nat) : Bool := isLess sizes (xs.getD (iD sizes xs) 0) (xs.getD (iB sizes xs) 0)

/-- The indices of `unknown_left` and `unknown_right` in `v`. -/
def iUL (sizes xs : List Nat) : Nat :=
  if c3B sizes xs then iA sizes xs else if c4B sizes xs then iC sizes xs else iB sizes xs
def iUR (sizes xs : List Nat) : Nat :=
  if c4B sizes xs then iD sizes xs else if c3B sizes xs then iB sizes xs else iC sizes xs

theorem iUL_lt (sizes xs : List Nat) : iUL sizes xs < 4 := by
  unfold iUL; split
  · exact iA_lt sizes xs
  · split
    · exact iC_lt sizes xs
    · exact iB_lt sizes xs

theorem iUR_lt (sizes xs : List Nat) : iUR sizes xs < 4 := by
  unfold iUR; split
  · exact iD_lt sizes xs
  · split
    · exact iB_lt sizes xs
    · exact iC_lt sizes xs

/-- The facts at `f`: `d`'s, the two unknowns' addresses, `b`'s, `c4`, `c3`, the unknowns' sizes'
addresses. -/
def PF [Kraken.Labels] (rt : Runtime) (σ : RtState) (sizes xs : List Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  PD rt σ sizes xs g d ∧ g 39 = g 5 + BitVec.ofNat 64 (8 * iUR sizes xs) ∧
    g 40 = g 5 + BitVec.ofNat 64 (8 * iUL sizes xs) ∧ g 41 = g 5 + BitVec.ofNat 64 (8 * iB sizes xs) ∧
    g 42 = bitv (c4B sizes xs) ∧ g 43 = bitv (c3B sizes xs) ∧
    g 44 = g 3 + BitVec.ofNat 64 (xs.getD (iUL sizes xs) 0) * BitVec.ofNat 64 8 ∧
    g 45 = g 3 + BitVec.ofNat 64 (xs.getD (iUR sizes xs) 0) * BitVec.ofNat 64 8

theorem eval_tst [Kraken.Labels] {env : Env} {x : Sym} {c : Bool} (h : x.eval env = bitv c) :
    (tst x).eval env = c := by
  unfold tst
  simp only [SBool.eval, Sym.eval, h]
  cases c <;> decide

theorem pC_bitv (v : BitVec 64) (c : Bool) :
    BinOp.apply .add .W64 (BinOp.apply .add .W64 v (BinOp.apply .mul .W64 (bitv c) (BitVec.ofNat 64 8)))
      (BitVec.ofNat 64 16) = v + BitVec.ofNat 64 (8 * (if c then 3 else 2)) := by
  cases c <;> simp [BinOp.apply, low, ext, bitv, BitVec.add_assoc]

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {sizes xs : List Nat} {m0 : MachineData}
  {k : Nat}

omit [Host] in
theorem frameCut_f : FrameCut f := ⟨rfl, fun q hq => by simpa [f] using hq⟩

/-- **From `d` to `f`.** -/
theorem f_step (hp : Placed code k) (hpre : Sort4Pre rt S σ sizes xs m0) (hS : 56 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 56 NoOut NoH d (PD rt σ sizes xs) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 56 NoOut NoH f (PF rt σ sizes xs) g' st') st := by
  obtain ⟨⟨⟨hdf, hinv, hbase⟩, h30, h31⟩, h32, h33, h34, h35, h36, h37, h38⟩ := hA.p
  replace h30 : g 30 = bitv (c1B sizes xs) := h30
  replace h31 : g 31 = bitv (c2B sizes xs) := h31
  have hfrA := at_fr hA frameCut_d
  obtain ⟨hL, -, hx, h2⟩ := reads_b (k := k) (c := d) hpre hS hfrA hA.fixed rfl
    (fun i hi => by interval_cases i <;> rfl) hbase
  obtain ⟨-, -, VB, -⟩ := chosen (sizes := sizes) hL h30 h31
  have hlen : xs.length = 4 := hpre.2.1
  have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have hsz := sizes_of hpre hS hfrA
  have hsrc := src_of hpre hS hfrA
  let E := d.envAt k g st.data
  have L7 : E.load 7 0 8 = BitVec.ofNat 64 (xs.getD (iD sizes xs) 0) :=
    load_elem (show some (g 34, 8) = _ by rw [h34, h5]) hsrc (by rw [hlen]; exact iD_lt sizes xs)
  have LS : ∀ (r j i : Nat), i < 4 → E.regions[r]? = some (g j, 8) →
      g j = g 3 + BitVec.ofNat 64 (xs.getD i 0) * BitVec.ofNat 64 8 →
      E.load r 0 8 = BitVec.ofNat 64 (sizes.getD (xs.getD i 0) 0) := fun r j i hi hr hj =>
    load_size (by rw [hr, hj, h3]) hsz (hx i hi)
  have L8 := LS 8 35 (iA sizes xs) (iA_lt sizes xs) rfl (by rw [h35, h33])
  have L9 := LS 9 36 (iC sizes xs) (iC_lt sizes xs) rfl (by rw [h36, h32])
  have L10 := LS 10 37 (iB sizes xs) (iB_lt sizes xs) rfl h37
  have L11 := LS 11 38 (iD sizes xs) (iD_lt sizes xs) rfl h38
  have hxb : ∀ i < 4, xs.getD i 0 < 2 ^ 64 := fun i hi => by
    have := hx i hi; have := (g 2).isLt; omega
  have hsb : ∀ j, sizes.getD j 0 < 2 ^ 64 := sizes_lt hpre
  have E3 : c3Sym.eval E = bitv (c3B sizes xs) := by
    unfold c3Sym
    rw [eval_lessBit]
    show bitv (isLessV (E.load 8 0 8) (E.load 9 0 8) (g 32) (g 33)) = _
    rw [L8, L9, h32, h33, isLessV_eq sizes (hxb _ (iC_lt sizes xs)) (hxb _ (iA_lt sizes xs)) (hsb _)
      (hsb _)]
    rfl
  have E4 : c4Sym.eval E = bitv (c4B sizes xs) := by
    unfold c4Sym
    rw [eval_lessBit]
    show bitv (isLessV (E.load 10 0 8) (E.load 11 0 8) (E.load 7 0 8) (bVal.eval E)) = _
    rw [L10, L11, L7, VB, isLessV_eq sizes (hxb _ (iD_lt sizes xs)) (hxb _ (iB_lt sizes xs)) (hsb _)
      (hsb _)]
    rfl
  have T3 := eval_tst E3
  have T4 := eval_tst E4
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  have PA : pA.eval E = g 5 + BitVec.ofNat 64 (8 * iA sizes xs) := by
    show BinOp.apply .add .W64 (E.base 1 + BitVec.ofInt 64 0)
      (BinOp.apply .mul .W64 (UnOp.apply (.zext .W8) .W32 (g 30)) (BitVec.ofNat 64 8)) = _
    rw [h30, zext_bitv, z0, BitVec.add_zero, show E.base 1 = g 5 from rfl]
    unfold iA
    cases c1B sizes xs
    · exact ptr_idx8 _ 0 (by decide)
    · exact ptr_idx8 _ 1 (by decide)
  have PB' : pB.eval E = g 5 + BitVec.ofNat 64 (8 * iB sizes xs) := by
    show BinOp.apply .add .W64 (E.base 1 + BitVec.ofInt 64 0)
      (BinOp.apply .mul .W64 (UnOp.apply (.zext .W8) .W32 (BinOp.apply .merge .W8 (g 30)
        (BinOp.apply .xor .W8 (g 30) (BitVec.ofNat 64 1)))) (BitVec.ofNat 64 8)) = _
    rw [h30, not_bitv, z0, BitVec.add_zero, show E.base 1 = g 5 from rfl]
    unfold iB
    cases c1B sizes xs
    · exact ptr_idx8 _ 1 (by decide)
    · exact ptr_idx8 _ 0 (by decide)
  have PC' : pC.eval E = g 5 + BitVec.ofNat 64 (8 * iC sizes xs) := by
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (E.base 1 + BitVec.ofInt 64 0)
      (BinOp.apply .mul .W64 (g 31) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 16) = _
    rw [h31, z0, BitVec.add_zero, show E.base 1 = g 5 from rfl, pC_bitv]
    rfl
  have UR : urP.eval E = g 5 + BitVec.ofNat 64 (8 * iUR sizes xs) := by
    show (if (tst c4Sym).eval E then E.base 7 + BitVec.ofInt 64 0 else
      if (tst c3Sym).eval E then pB.eval E else pC.eval E) = _
    rw [T4, T3, PB', PC', z0, BitVec.add_zero, show E.base 7 = g 34 from rfl, h34]
    unfold iUR
    cases c4B sizes xs <;> cases c3B sizes xs <;> rfl
  have UL : ulP.eval E = g 5 + BitVec.ofNat 64 (8 * iUL sizes xs) := by
    show (if (tst c3Sym).eval E then pA.eval E else
      if (tst c4Sym).eval E then pC.eval E else pB.eval E) = _
    rw [T4, T3, PA, PB', PC']
    unfold iUL
    cases c4B sizes xs <;> cases c3B sizes xs <;> rfl
  have VUL : ulV.eval E = BitVec.ofNat 64 (xs.getD (iUL sizes xs) 0) := by
    show (if (tst c3Sym).eval E then g 33 else if (tst c4Sym).eval E then g 32 else bVal.eval E) = _
    rw [T4, T3, VB, h32, h33]
    unfold iUL
    cases c4B sizes xs <;> cases c3B sizes xs <;> rfl
  have VUR : urV.eval E = BitVec.ofNat 64 (xs.getD (iUR sizes xs) 0) := by
    show (if (tst c4Sym).eval E then E.load 7 0 8 else if (tst c3Sym).eval E then bVal.eval E
      else g 32) = _
    rw [T4, T3, VB, h32, L7]
    unfold iUR
    cases c4B sizes xs <;> cases c3B sizes xs <;> rfl
  have hlt : ∀ i < 4, (BitVec.ofNat 64 (xs.getD i 0)).toNat < sizes.length := fun i hi => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hxb i hi)]; exact hx i hi
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wD ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    trivial⟩
  · refine (panic_false hc.1 ?_ h2).elim
    show (E.load 7 0 8).toNat < _
    rw [L7]; exact hlt _ (iD_lt sizes xs)
  · refine (panic_false hc.1 ?_ h2).elim
    show (bVal.eval E).toNat < _
    rw [VB]; exact hlt _ (iB_lt sizes xs)
  · have hfr' := leaf_fr hA frameCut_d hm wwD
    let g' := gOf σF E
    have hfix' : Fixed m0 56 g' := hA.fixed.of_low fun j hj => by
      show (sv σF j).eval _ = _; rw [fixed_sv (by decide) hj]; rfl
    have hbase' : ∀ i < 4, g' (24 + i) = g' 3 + BitVec.ofNat 64 (xs.getD i 0) * BitVec.ofNat 64 8 :=
      fun i hi => by interval_cases i <;> exact hbase _ (by decide)
    have e39 : g' 39 = g 5 + BitVec.ofNat 64 (8 * iUR sizes xs) := UR
    have e40 : g' 40 = g 5 + BitVec.ofNat 64 (8 * iUL sizes xs) := UL
    have e41 : g' 41 = g 5 + BitVec.ofNat 64 (8 * iB sizes xs) := PB'
    have e44 : g' 44 = g 3 + BitVec.ofNat 64 (xs.getD (iUL sizes xs) 0) * BitVec.ofNat 64 8 := by
      show (sizeOf ulV).eval E = _; rw [eval_sizeOf, VUL]; rfl
    have e45 : g' 45 = g 3 + BitVec.ofNat 64 (xs.getD (iUR sizes xs) 0) * BitVec.ofNat 64 8 := by
      show (sizeOf urV).eval E = _; rw [eval_sizeOf, VUR]; rfl
    have hsrc' := src_of hpre hS hfr'
    have hel : ∀ i < 4, Elem m0 sizes (g 5 + BitVec.ofNat 64 (8 * i)) := fun i hi =>
      .inr ⟨i, hi, by rw [h5]⟩
    have hes : ∀ i < 4, Elem m0 sizes (g 3 + BitVec.ofNat 64 (xs.getD i 0) * BitVec.ofNat 64 8) :=
      fun i hi => .inl ⟨_, hx i hi, by rw [h3, ofNat_mul8]⟩
    refine .done _ ⟨_, hA.nextF (B := f) hm hpc (k0 := 18) (σ := σF) (p := 8) (lim := [(0, 0, 56)])
      okDF ?_ ?_ (fun q hq => by cases hq)
      (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel)
        (h.elim id False.elim)))
      ⟨⟨⟨⟨(Coarsen.df_leaf hm).trans hdf, ?_, hbase'⟩, h30, h31⟩, h32, h33, h34, h35, h36, h37, h38⟩,
        e39, e40, e41, E4, E3, e44, e45⟩⟩
    · refine fresh_elems hpre hS (hA.kept.trans (hm.kept_ro hA.wf)) rfl
        (fun r hr bb n hbb => ?_) (fun r b2 n2 hb2 hro => ?_)
      · rw [Cut.regions_get] at hbb
        match r, hr, hbb with
        | 8, _, hbb =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbb).symm
          exact ⟨by decide, rfl, by show Elem m0 sizes (g' 39); rw [e39]; exact hel _ (iUR_lt sizes xs)⟩
        | 9, _, hbb =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbb).symm
          exact ⟨by decide, rfl, by show Elem m0 sizes (g' 40); rw [e40]; exact hel _ (iUL_lt sizes xs)⟩
        | 10, _, hbb =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbb).symm
          exact ⟨by decide, rfl, by show Elem m0 sizes (g' 41); rw [e41]; exact hel _ (iB_lt sizes xs)⟩
        | 11, _, hbb =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbb).symm
          exact ⟨by decide, rfl, by show Elem m0 sizes (g' 44); rw [e44]; exact hes _ (iUL_lt sizes xs)⟩
        | 12, _, hbb =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbb).symm
          exact ⟨by decide, rfl, by show Elem m0 sizes (g' 45); rw [e45]; exact hes _ (iUR_lt sizes xs)⟩
        | r + 13, _, hbb => cases hbb
      · rw [Cut.regions_get] at hb2
        match r, hb2, hro with
        | 0, hb2, _ =>
          refine .inl ?_
          rw [← Option.some.inj hb2]
          exact congrArg (·, 64) (by show g 17 = _; rw [← hA.fixed.base]; simp)
        | 2, hb2, _ =>
          refine .inr ?_
          rw [← Option.some.inj hb2]
          exact congrArg (·, 32) (hA.fixed.regs .rsi)
        | 1, _, hro => exact absurd (by decide) hro
        | 3, _, hro => exact absurd (by decide) hro
        | 4, _, hro => exact absurd (by decide) hro
        | 5, _, hro => exact absurd (by decide) hro
        | 6, _, hro => exact absurd (by decide) hro
        | 7, _, hro => exact absurd (by decide) hro
        | 8, _, hro => exact absurd (by decide) hro
        | 9, _, hro => exact absurd (by decide) hro
        | 10, _, hro => exact absurd (by decide) hro
        | 11, _, hro => exact absurd (by decide) hro
        | 12, _, hro => exact absurd (by decide) hro
        | r + 13, hb2, _ => cases hb2
    · intro q hq
      simp only [f, sizeAt, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show (sizeOf (.load 9 0 8)).eval (f.envAt k g' st'.data) = g' 44 + BitVec.ofInt 64 0
        have h9 : (f.envAt k g' st'.data).regions[9]? =
            some (reg m0 .rdi + BitVec.ofNat 64 (8 * iUL sizes xs), 8) := by
          show some (g' 40, 8) = _; rw [e40, h5]
        rw [eval_sizeOf, show (Sym.load 9 0 8).eval (f.envAt k g' st'.data) =
          (f.envAt k g' st'.data).load 9 0 8 from rfl,
          load_elem h9 hsrc' (by rw [hlen]; exact iUL_lt sizes xs), e44, z0, BitVec.add_zero]; rfl
      · show (sizeOf (.load 8 0 8)).eval (f.envAt k g' st'.data) = g' 45 + BitVec.ofInt 64 0
        have h8 : (f.envAt k g' st'.data).regions[8]? =
            some (reg m0 .rdi + BitVec.ofNat 64 (8 * iUR sizes xs), 8) := by
          show some (g' 39, 8) = _; rw [e39, h5]
        rw [eval_sizeOf, show (Sym.load 8 0 8).eval (f.envAt k g' st'.data) =
          (f.envAt k g' st'.data).load 8 0 8 from rfl,
          load_elem h8 hsrc' (by rw [hlen]; exact iUR_lt sizes xs), e45, z0, BitVec.add_zero]; rfl
    · exact inv_leaf hA.wf hm wwD
        (fun a ⟨q, hq, h⟩ => by
          simp only [List.mem_singleton] at hq; subst hq
          exact frame_not_own hpre hS hA (c := d) rfl (lo := 0) (hi := 56) (le_refl _) h)
        hinv

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4
