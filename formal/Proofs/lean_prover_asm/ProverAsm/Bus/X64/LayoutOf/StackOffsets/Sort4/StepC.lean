module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.Sem

/-!
# `sort4_stable`: from `b` to `c`

`c_step`: the bounds checks of the four words pass, and the first two comparisons are made:
`c1 = is_less(v[1], v[0])` (ghost 30), `c2 = is_less(v[3], v[2])` (ghost 31).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure02

set_option Elab.async false

@[expose] public section

/-- The facts at `c` and after: `b`'s, and the first two comparisons. -/
def PC [Kraken.Labels] (rt : Runtime) (σ : RtState) (sizes xs : List Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  PB rt σ xs g d ∧ g 30 = bitv (isLess sizes (xs.getD 1 0) (xs.getD 0 0)) ∧
    g 31 = bitv (isLess sizes (xs.getD 3 0) (xs.getD 2 0))

theorem zext_bitv (c : Bool) : UnOp.apply (.zext .W8) .W32 (bitv c) = bitv c := by
  cases c <;> decide

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {sizes xs : List Nat} {m0 : MachineData}
  {k : Nat}

/-- **What a cut after `b` reads**: `v[i]` from region 1, `sizes[v[i]]` from region `3 + i`, each
word an index of `sizes`, RCX `sizes`' length. -/
theorem reads_b (hpre : Sort4Pre rt S σ sizes xs m0) (hS : 56 ≤ S) {c : Cut2} {g : Nat → BitVec 64}
    {d : MachineData} (hfr : SameOutside m0.dmem d.dmem (Fr m0)) (hfix : Fixed m0 56 g)
    (h1 : (c.envAt k g d).regions[1]? = some (g 5, 32))
    (hs : ∀ i < 4, (c.envAt k g d).regions[3 + i]? = some (g (24 + i), 8))
    (hb : ∀ i < 4, g (24 + i) = g 3 + BitVec.ofNat 64 (xs.getD i 0) * BitVec.ofNat 64 8) :
    (∀ i < 4, (c.envAt k g d).load 1 (8 * i) 8 = BitVec.ofNat 64 (xs.getD i 0)) ∧
      (∀ i < 4, (c.envAt k g d).load (3 + i) 0 8 = BitVec.ofNat 64 (sizes.getD (xs.getD i 0) 0)) ∧
      (∀ i < 4, xs.getD i 0 < sizes.length) ∧ (g 2).toNat = sizes.length := by
  obtain ⟨-, hlen, -, -, -, hrcx, hxs, -, -⟩ := id hpre
  have h5 : g 5 = reg m0 .rdi := hfix.regs .rdi
  have h3 : g 3 = reg m0 .rdx := hfix.regs .rdx
  have hx : ∀ i < 4, xs.getD i 0 < sizes.length := fun i hi => by
    have e : xs.getD i 0 = xs[i]'(by omega) := (List.getElem_eq_getD 0).symm
    exact hxs _ (by rw [e]; exact List.getElem_mem _)
  refine ⟨fun i hi => load_word rfl (by rw [h1, h5]) (src_of hpre hS hfr) (by omega),
    fun i hi => load_size (by rw [hs i hi, hb i hi, h3]) (sizes_of hpre hS hfr) (hx i hi), hx,
    by rw [show (2 : Nat) = Reg64.rcx.idx from rfl, hfix.regs .rcx]; exact hrcx⟩

omit [Host] in
/-- Each size is a word. -/
theorem sizes_lt [Kraken.Labels] (hpre : Sort4Pre rt S σ sizes xs m0) (j : Nat) : sizes.getD j 0 < 2 ^ 64 := by
  by_cases hj : j < sizes.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact (hpre.2.2.2.2.1.2 j hj).1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    decide

/-- **From `b` to `c`.** -/
theorem c_step (hp : Placed code k) (hpre : Sort4Pre rt S σ sizes xs m0) (hS : 56 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 56 NoOut NoH b (PB rt σ xs) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 56 NoOut NoH c (PC rt σ sizes xs) g' st') st := by
  obtain ⟨hdf, hinv, hbase⟩ := hA.p
  obtain ⟨hL, hZ, hx, h2⟩ := reads_b (k := k) (c := b) hpre hS (at_fr hA frameCut_b) hA.fixed rfl
    (fun i hi => by interval_cases i <;> rfl) hbase
  have hlt : ∀ i < 4, ((b.envAt k g st.data).load 1 (8 * i) 8).toNat < sizes.length := fun i hi => by
    rw [hL i hi, BitVec.toNat_ofNat]; have := hx i hi; omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wB
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (panic_false hc.1 (hlt 1 (by decide)) h2).elim
  · exact (panic_false hc.1 (hlt 0 (by decide)) h2).elim
  · exact (panic_false hc.1 (hlt 3 (by decide)) h2).elim
  · exact (panic_false hc.1 (hlt 2 (by decide)) h2).elim
  · have hfr' := leaf_fr hA frameCut_b hm wwB
    let g' := gOf σC (b.envAt k g st.data)
    have hxb : ∀ i < 4, xs.getD i 0 < 2 ^ 64 := fun i hi => by
      have := hx i hi; have := (g 2).isLt; omega
    have hsb : ∀ j, sizes.getD j 0 < 2 ^ 64 := sizes_lt hpre
    have e30 : g' 30 = bitv (isLess sizes (xs.getD 1 0) (xs.getD 0 0)) := by
      show (lessBit _ _ _ _).eval _ = _
      rw [eval_lessBit]
      show bitv (isLessV ((b.envAt k g st.data).load (3 + 0) 0 8) ((b.envAt k g st.data).load (3 + 1) 0 8)
        ((b.envAt k g st.data).load 1 (8 * 1) 8) ((b.envAt k g st.data).load 1 (8 * 0) 8)) = _
      rw [hZ 0 (by decide), hZ 1 (by decide), hL 1 (by decide), hL 0 (by decide)]
      exact congrArg bitv (isLessV_eq sizes (hxb 1 (by decide)) (hxb 0 (by decide)) (hsb _) (hsb _))
    have e31 : g' 31 = bitv (isLess sizes (xs.getD 3 0) (xs.getD 2 0)) := by
      show UnOp.apply (.zext .W8) .W32 ((lessBit _ _ _ _).eval _) = _
      rw [eval_lessBit, zext_bitv]
      show bitv (isLessV ((b.envAt k g st.data).load (3 + 2) 0 8) ((b.envAt k g st.data).load (3 + 3) 0 8)
        ((b.envAt k g st.data).load 1 (8 * 3) 8) ((b.envAt k g st.data).load 1 (8 * 2) 8)) = _
      rw [hZ 2 (by decide), hZ 3 (by decide), hL 3 (by decide), hL 2 (by decide)]
      exact congrArg bitv (isLessV_eq sizes (hxb 3 (by decide)) (hxb 2 (by decide)) (hsb _) (hsb _))
    have hfix' : Fixed m0 56 g' := hA.fixed.of_low fun j hj => by
      show (sv σC j).eval _ = _; rw [fixed_sv (by decide) hj]; rfl
    have hbase' : ∀ i < 4, g' (24 + i) = g' 3 + BitVec.ofNat 64 (xs.getD i 0) * BitVec.ofNat 64 8 :=
      fun i hi => by interval_cases i <;> exact hbase _ (by decide)
    have hL' := (reads_b (k := k) (c := c) (g := g') hpre hS hfr' hfix' rfl
      (fun i hi => by interval_cases i <;> rfl) hbase').1
    refine .done _ ⟨_, hA.nextF (B := c) hm hpc (k0 := 18) (σ := σC) (p := 7) (lim := [(0, 0, 56)])
      okBC (fresh2_none (by decide)) ?_ ?_
      (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel)
        (h.elim id False.elim)))
      ⟨⟨(Coarsen.df_leaf hm).trans hdf, ?_, hbase'⟩, e30, e31⟩⟩
    · intro q hq
      simp only [c, sizeAlias, List.mem_cons, List.not_mem_nil, or_false] at hq
      have key : ∀ i < 4, (sizeOf (wordSym i)).eval (c.envAt k g' st'.data) =
          (c.envAt k g' st'.data).base (3 + i) + BitVec.ofInt 64 0 := fun i hi => by
        rw [eval_sizeOf, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
          show (wordSym i).eval (c.envAt k g' st'.data) = (c.envAt k g' st'.data).load 1 (8 * i) 8 from rfl,
          hL' i hi]
        have hb : (c.envAt k g' st'.data).base (3 + i) = g (24 + i) := by
          interval_cases i <;> rfl
        rw [hb, hbase i hi]
        rfl
      rcases hq with rfl | rfl | rfl | rfl
      · exact key 0 (by decide)
      · exact key 1 (by decide)
      · exact key 2 (by decide)
      · exact key 3 (by decide)
    · intro q hq
      simp only [c, c1x, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · show (g' 30).toNat < 2; rw [e30]; exact bitv_lt _
      · show (g' 31).toNat < 2; rw [e31]; exact bitv_lt _
      · show (UnOp.apply (.zext .W8) .W32 (g' 30)).toNat < 2; rw [e30, zext_bitv]; exact bitv_lt _
    · exact inv_leaf hA.wf hm wwB
        (fun a ⟨q, hq, h⟩ => by
          simp only [List.mem_singleton] at hq; subst hq
          exact frame_not_own hpre hS hA (c := b) rfl (lo := 0) (hi := 56) (le_refl _) h)
        hinv

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4
