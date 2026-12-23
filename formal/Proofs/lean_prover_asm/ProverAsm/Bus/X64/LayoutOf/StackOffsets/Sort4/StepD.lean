module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.StepC

/-!
# `sort4_stable`: from `c` to `d`

`d_step`: the words the first two comparisons choose: `c = v[2 + c2]` (ghost 32), `a = v[c1]`
(ghost 33), `d`'s address `v + 8 (3 - c2)` (ghost 34), and the addresses of the sizes of `a`, `c`,
`b = v[!c1]`, `d` (ghosts 35 to 38).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure02

set_option Elab.async false

@[expose] public section

/-- `c1 = is_less(v[1], v[0])`. -/
def c1B (sizes xs : List Nat) : Bool := isLess sizes (xs.getD 1 0) (xs.getD 0 0)

/-- `c2 = is_less(v[3], v[2])`. -/
def c2B (sizes xs : List Nat) : Bool := isLess sizes (xs.getD 3 0) (xs.getD 2 0)

/-- The indices of `a`, `b`, `c`, `d` in `v`. -/
def iA (sizes xs : List Nat) : Nat := if c1B sizes xs then 1 else 0
def iB (sizes xs : List Nat) : Nat := if c1B sizes xs then 0 else 1
def iC (sizes xs : List Nat) : Nat := if c2B sizes xs then 3 else 2
def iD (sizes xs : List Nat) : Nat := if c2B sizes xs then 2 else 3

/-- The facts at `d`: `c`'s, the words `c` and `a`, `d`'s address, the sizes' addresses. -/
def PD [Kraken.Labels] (rt : Runtime) (σ : RtState) (sizes xs : List Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  PC rt σ sizes xs g d ∧ g 32 = BitVec.ofNat 64 (xs.getD (iC sizes xs) 0) ∧
    g 33 = BitVec.ofNat 64 (xs.getD (iA sizes xs) 0) ∧
    g 34 = g 5 + BitVec.ofNat 64 (8 * iD sizes xs) ∧
    g 35 = g 3 + g 33 * BitVec.ofNat 64 8 ∧ g 36 = g 3 + g 32 * BitVec.ofNat 64 8 ∧
    g 37 = g 3 + BitVec.ofNat 64 (xs.getD (iB sizes xs) 0) * BitVec.ofNat 64 8 ∧
    g 38 = g 3 + BitVec.ofNat 64 (xs.getD (iD sizes xs) 0) * BitVec.ofNat 64 8

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {sizes xs : List Nat} {m0 : MachineData}
  {k : Nat}

omit [Host] in
theorem frameCut_c : FrameCut c := ⟨rfl, fun q hq => by simpa [c] using hq⟩

omit [Host] in
theorem frameCut_d : FrameCut d := ⟨rfl, fun q hq => by simpa [d] using hq⟩

/-- **The words chosen by `c1`, `c2`**, read at a cut with `c`'s facts. -/
theorem chosen {A : Cut2} {g : Nat → BitVec 64} {dm : MachineData}
    (hL : ∀ i < 4, (A.envAt k g dm).load 1 (8 * i) 8 = BitVec.ofNat 64 (xs.getD i 0))
    (h30 : g 30 = bitv (c1B sizes xs)) (h31 : g 31 = bitv (c2B sizes xs)) :
    (Sym.loadx 1 16 (.bin .mul .W64 (.var 31) (.lit 8)) 8).eval (A.envAt k g dm) =
        BitVec.ofNat 64 (xs.getD (iC sizes xs) 0) ∧
      (Sym.loadx 1 0 (.bin .mul .W64 c1x (.lit 8)) 8).eval (A.envAt k g dm) =
        BitVec.ofNat 64 (xs.getD (iA sizes xs) 0) ∧
      bVal.eval (A.envAt k g dm) = BitVec.ofNat 64 (xs.getD (iB sizes xs) 0) ∧
      (Sym.loadx 1 0 (.bin .mul .W64 dIdx (.lit 8)) 8).eval (A.envAt k g dm) =
        BitVec.ofNat 64 (xs.getD (iD sizes xs) 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (A.envAt k g dm).load 1 (16 + (BinOp.apply .mul .W64 (g 31) (BitVec.ofNat 64 8)).toNat) 8 = _
    rw [h31, idx8]
    unfold iC
    cases c2B sizes xs
    · exact hL 2 (by decide)
    · exact hL 3 (by decide)
  · show (A.envAt k g dm).load 1 (0 + (BinOp.apply .mul .W64 (UnOp.apply (.zext .W8) .W32 (g 30))
      (BitVec.ofNat 64 8)).toNat) 8 = _
    rw [h30, zext_bitv, idx8]
    unfold iA
    cases c1B sizes xs
    · exact hL 0 (by decide)
    · exact hL 1 (by decide)
  · show (A.envAt k g dm).load 1 (0 + (BinOp.apply .mul .W64 (UnOp.apply (.zext .W8) .W32
      (BinOp.apply .merge .W8 (g 30) (BinOp.apply .xor .W8 (g 30) (BitVec.ofNat 64 1))))
      (BitVec.ofNat 64 8)).toNat) 8 = _
    rw [h30, not_bitv, idx8]
    unfold iB
    cases c1B sizes xs
    · exact hL 1 (by decide)
    · exact hL 0 (by decide)
  · show (A.envAt k g dm).load 1 (0 + (BinOp.apply .mul .W64 (BinOp.apply .xor .W32
      (UnOp.apply .trunc .W32 (g 31)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 8)).toNat) 8 = _
    rw [h31, dIdx_bitv]
    unfold iD
    cases c2B sizes xs
    · exact (congrArg (fun o => (A.envAt k g dm).load 1 (0 + o) 8) (ofNat_idx8 3 (by decide))).trans
        (hL 3 (by decide))
    · exact (congrArg (fun o => (A.envAt k g dm).load 1 (0 + o) 8) (ofNat_idx8 2 (by decide))).trans
        (hL 2 (by decide))

omit [Host] in
theorem iA_lt (sizes xs : List Nat) : iA sizes xs < 4 := by unfold iA; split <;> decide
omit [Host] in
theorem iB_lt (sizes xs : List Nat) : iB sizes xs < 4 := by unfold iB; split <;> decide
omit [Host] in
theorem iC_lt (sizes xs : List Nat) : iC sizes xs < 4 := by unfold iC; split <;> decide
omit [Host] in
theorem iD_lt (sizes xs : List Nat) : iD sizes xs < 4 := by unfold iD; split <;> decide

/-- **From `c` to `d`.** -/
theorem d_step (hp : Placed code k) (hpre : Sort4Pre rt S σ sizes xs m0) (hS : 56 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 56 NoOut NoH c (PC rt σ sizes xs) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 56 NoOut NoH d (PD rt σ sizes xs) g' st') st := by
  obtain ⟨⟨hdf, hinv, hbase⟩, h30, h31⟩ := hA.p
  replace h30 : g 30 = bitv (c1B sizes xs) := h30
  replace h31 : g 31 = bitv (c2B sizes xs) := h31
  obtain ⟨hL, -, hx, h2⟩ := reads_b (k := k) (c := c) hpre hS (at_fr hA frameCut_c) hA.fixed rfl
    (fun i hi => by interval_cases i <;> rfl) hbase
  obtain ⟨V32, V33, VB, VD⟩ := chosen (sizes := sizes) hL h30 h31
  have hxb : ∀ i < 4, xs.getD i 0 < 2 ^ 64 := fun i hi => by
    have := hx i hi; have := (g 2).isLt; omega
  have hlt : ∀ i < 4, (BitVec.ofNat 64 (xs.getD i 0)).toNat < sizes.length := fun i hi => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hxb i hi)]; exact hx i hi
  have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    trivial⟩
  · refine (panic_false hc.1 ?_ h2).elim
    show ((Sym.loadx 1 16 (.bin .mul .W64 (.var 31) (.lit 8)) 8).eval (c.envAt k g st.data)).toNat < _
    rw [V32]; exact hlt _ (iC_lt sizes xs)
  · refine (panic_false hc.1 ?_ h2).elim
    show ((Sym.loadx 1 0 (.bin .mul .W64 c1x (.lit 8)) 8).eval (c.envAt k g st.data)).toNat < _
    rw [V33]; exact hlt _ (iA_lt sizes xs)
  · have hfr' := leaf_fr hA frameCut_c hm wwC
    let g' := gOf σD (c.envAt k g st.data)
    have hfix' : Fixed m0 56 g' := hA.fixed.of_low fun j hj => by
      show (sv σD j).eval _ = _; rw [fixed_sv (by decide) hj]; rfl
    have hbase' : ∀ i < 4, g' (24 + i) = g' 3 + BitVec.ofNat 64 (xs.getD i 0) * BitVec.ofNat 64 8 :=
      fun i hi => by interval_cases i <;> exact hbase _ (by decide)
    have e34 : g' 34 = g 5 + BitVec.ofNat 64 (8 * iD sizes xs) := by
      show BinOp.apply .add .W64 ((c.envAt k g st.data).base 1 + BitVec.ofInt 64 0)
        (BinOp.apply .mul .W64 (BinOp.apply .xor .W32 (UnOp.apply .trunc .W32 (g 31))
          (BitVec.ofNat 64 3)) (BitVec.ofNat 64 8)) = _
      rw [h31, dIdx_bitv, show (c.envAt k g st.data).base 1 = g 5 from rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      unfold iD
      cases c2B sizes xs
      · exact ptr_idx8 _ 3 (by decide)
      · exact ptr_idx8 _ 2 (by decide)
    have eS : ∀ (x : Sym) (j : Nat), sv σD j = sizeOf x → g' j = g 3 + x.eval (c.envAt k g st.data) *
        BitVec.ofNat 64 8 := fun x j h => by
      show (sv σD j).eval _ = _; rw [h, eval_sizeOf]; rfl
    have e35 := eS _ 35 rfl
    have e36 := eS _ 36 rfl
    have e37 := eS _ 37 rfl
    have e38 := eS _ 38 rfl
    rw [V33] at e35
    rw [V32] at e36
    rw [VB] at e37
    rw [VD] at e38
    have hR := reads_b (k := k) (c := d) (g := g') hpre hS hfr' hfix' rfl
      (fun i hi => by interval_cases i <;> rfl) hbase'
    have hxs : ∀ i < 4, Elem m0 sizes (g 3 + BitVec.ofNat 64 (xs.getD i 0) * BitVec.ofNat 64 8) :=
      fun i hi => .inl ⟨_, hx i hi, by rw [h3, ofNat_mul8]⟩
    refine .done _ ⟨_, hA.nextF (B := d) hm hpc (k0 := 18) (σ := σD) (p := 7) (lim := [(0, 0, 56)])
      okCD ?_ ?_ ?_
      (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel)
        (h.elim id False.elim)))
      ⟨⟨⟨(Coarsen.df_leaf hm).trans hdf, ?_, hbase'⟩, h30, h31⟩, V32, V33, e34, ?_, ?_, e37, e38⟩⟩
    · refine fresh_elems hpre hS (hA.kept.trans (hm.kept_ro hA.wf)) rfl
        (fun r hr bb n hbb => ?_) (fun r b2 n2 hb2 hro => ?_)
      · rw [Cut.regions_get] at hbb
        match r, hr, hbb with
        | 7, _, hbb =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbb).symm
          exact ⟨by decide, rfl, .inr ⟨_, iD_lt sizes xs, by show g' 34 = _; rw [e34, h5]⟩⟩
        | 8, _, hbb =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbb).symm
          exact ⟨by decide, rfl, by show Elem m0 sizes (g' 35); rw [e35]; exact hxs _ (iA_lt sizes xs)⟩
        | 9, _, hbb =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbb).symm
          exact ⟨by decide, rfl, by show Elem m0 sizes (g' 36); rw [e36]; exact hxs _ (iC_lt sizes xs)⟩
        | 10, _, hbb =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbb).symm
          exact ⟨by decide, rfl, by show Elem m0 sizes (g' 37); rw [e37]; exact hxs _ (iB_lt sizes xs)⟩
        | 11, _, hbb =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbb).symm
          exact ⟨by decide, rfl, by show Elem m0 sizes (g' 38); rw [e38]; exact hxs _ (iD_lt sizes xs)⟩
        | r + 12, _, hbb => cases hbb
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
        | r + 12, hb2, _ => cases hb2
    · intro q hq
      simp only [d, sizeAlias, sizeAt, List.mem_cons, List.not_mem_nil, or_false] at hq
      have hlen : xs.length = 4 := hpre.2.1
      have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
      have key : ∀ i < 4, (sizeOf (wordSym i)).eval (d.envAt k g' st'.data) =
          (d.envAt k g' st'.data).base (3 + i) + BitVec.ofInt 64 0 := fun i hi => by
        rw [eval_sizeOf, z0, BitVec.add_zero,
          show (wordSym i).eval (d.envAt k g' st'.data) = (d.envAt k g' st'.data).load 1 (8 * i) 8 from rfl,
          hR.1 i hi]
        have hb : (d.envAt k g' st'.data).base (3 + i) = g' (24 + i) := by
          interval_cases i <;> rfl
        rw [hb, hbase' i hi]
        rfl
      obtain ⟨-, -, VB', -⟩ := chosen (sizes := sizes) (A := d) (g := g') hR.1 h30 h31
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact key 0 (by decide)
      · exact key 1 (by decide)
      · exact key 2 (by decide)
      · exact key 3 (by decide)
      · show BinOp.apply .add .W64 (g' 3) (BinOp.apply .mul .W64 (g' 33) (BitVec.ofNat 64 8)) =
          g' 35 + BitVec.ofInt 64 0
        rw [z0, BitVec.add_zero]; rfl
      · show BinOp.apply .add .W64 (g' 3) (BinOp.apply .mul .W64 (g' 32) (BitVec.ofNat 64 8)) =
          g' 36 + BitVec.ofInt 64 0
        rw [z0, BitVec.add_zero]; rfl
      · show (sizeOf bVal).eval (d.envAt k g' st'.data) = g' 37 + BitVec.ofInt 64 0
        rw [eval_sizeOf, VB', e37, z0, BitVec.add_zero]; rfl
      · show (sizeOf (.load 7 0 8)).eval (d.envAt k g' st'.data) = g' 38 + BitVec.ofInt 64 0
        have h7 : (d.envAt k g' st'.data).regions[7]? =
            some (reg m0 .rdi + BitVec.ofNat 64 (8 * iD sizes xs), 8) := by
          show some (g' 34, 8) = _; rw [e34, h5]
        rw [eval_sizeOf, show (Sym.load 7 0 8).eval (d.envAt k g' st'.data) =
          (d.envAt k g' st'.data).load 7 0 8 from rfl,
          load_elem h7 (src_of hpre hS hfr') (by rw [hlen]; exact iD_lt sizes xs), e38, z0,
          BitVec.add_zero]; rfl
    · intro q hq
      simp only [d, c1x, nc1x, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · show (g 30).toNat < 2; rw [h30]; exact bitv_lt _
      · show (g 31).toNat < 2; rw [h31]; exact bitv_lt _
      · show (UnOp.apply (.zext .W8) .W32 (g 30)).toNat < 2; rw [h30, zext_bitv]; exact bitv_lt _
      · show (UnOp.apply (.zext .W8) .W32 (BinOp.apply .merge .W8 (g 30) (BinOp.apply .xor .W8 (g 30)
          (BitVec.ofNat 64 1)))).toNat < 2
        rw [h30, not_bitv]; exact bitv_lt _
    · exact inv_leaf hA.wf hm wwC
        (fun a ⟨q, hq, h⟩ => by
          simp only [List.mem_singleton] at hq; subst hq
          exact frame_not_own hpre hS hA (c := c) rfl (lo := 0) (hi := 56) (le_refl _) h)
        hinv
    · show g' 35 = g' 3 + g' 33 * BitVec.ofNat 64 8
      rw [e35, show g' 33 = _ from V33]; rfl
    · show g' 36 = g' 3 + g' 32 * BitVec.ofNat 64 8
      rw [e36, show g' 32 = _ from V32]; rfl

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4
