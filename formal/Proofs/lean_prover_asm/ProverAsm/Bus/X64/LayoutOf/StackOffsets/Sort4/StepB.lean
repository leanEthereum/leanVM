module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.Facts
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.Walks

/-!
# `sort4_stable`: from the entry to `b`

`b_step`: after the pushes, the sizes of the four words `v[i]` are the regions 3 to 6, at
`sizes.ptr + 8 v[i]` (ghosts 24 to 27).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure02

set_option Elab.async false

@[expose] public section

/-- The facts at `b` and after: the direction flag clear, the runtime's invariant, the addresses of
the words' sizes (ghosts 24 to 27). -/
def PB [Kraken.Labels] (rt : Runtime) (σ : RtState) (xs : List Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ rt.Inv σ d.dmem ∧
    ∀ i < 4, g (24 + i) = g 3 + BitVec.ofNat 64 (xs.getD i 0) * BitVec.ofNat 64 8

theorem eval_sizeOf [Kraken.Labels] (env : Env) (x : Sym) :
    (sizeOf x).eval env = env.vars 3 + x.eval env * BitVec.ofNat 64 8 := by
  simp [sizeOf, Sym.eval, BinOp.apply, low, ext]

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {sizes xs : List Nat} {m0 : MachineData}
  {k : Nat}

omit [Host] in
theorem frameCut_b : FrameCut b := ⟨rfl, fun q hq => by simpa [b] using hq⟩

omit [Host] in
/-- `v[i]` read from region 1 at `v`, where the words are `xs`. -/
theorem load_word {env : Env} {d : DataMem} (hd : env.mem0 = d)
    (hr : env.regions[1]? = some (reg m0 .rdi, 32)) (hv : UsizesAt d (reg m0 .rdi) xs)
    {i : Nat} (hi : i < xs.length) : env.load 1 (8 * i) 8 = BitVec.ofNat 64 (xs.getD i 0) := by
  have hu := hv.2 i hi
  rw [List.getElem_eq_getD 0, ← hd] at hu
  exact Coarsen.load_usize hr hu

/-- **From the entry to `b`.** -/
theorem b_step (hp : Placed code k) (hpre : Sort4Pre rt S σ sizes xs m0) (hS : 56 ≤ S) :
    Eventually (step1 Host.exe)
      (fun st => ∃ g, At2 k m0 56 NoOut NoH b (PB rt σ xs) g st) ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hpre hS
  obtain ⟨-, hlen, hv, -, -, -, hxs, -, -⟩ := id hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hfr := leaf_fr hA ⟨rfl, fun q hq => by cases hq⟩ hm wwE
  have hv1 := src_of hpre hS hfr
  let g' := gOf σB (entry.envAt k (g0 m0) m0)
  have h3 : g' 3 = reg m0 .rdx := g0_reg .rdx
  -- the words, at the entry and after the leaf
  have hw0 : ∀ i < 4, (entry.envAt k (g0 m0) m0).load 1 (8 * i) 8 =
      BitVec.ofNat 64 (xs.getD i 0) := fun i hi =>
    load_word rfl (by rw [entry_regions]; rfl) hv (by omega)
  have hw1 : ∀ i < 4, (b.envAt k g' st1.data).load 1 (8 * i) 8 = BitVec.ofNat 64 (xs.getD i 0) :=
    fun i hi => load_word rfl (by show some (g0 m0 5, 32) = _; rw [show (5 : Nat) = Reg64.rdi.idx from rfl,
      g0_reg]) hv1 (by omega)
  have hg : ∀ i < 4, g' (24 + i) = g' 3 + BitVec.ofNat 64 (xs.getD i 0) * BitVec.ofNat 64 8 :=
    fun i hi => by
      have e : g' (24 + i) = (sizeOf (wordSym i)).eval (entry.envAt k (g0 m0) m0) := by
        interval_cases i <;> rfl
      rw [e, eval_sizeOf]
      exact congrArg (_ + · * _) (hw0 i hi)
  have hreg : ∀ r bb n, (b.regions g')[r]? = some (bb, n) →
      (r = 0 ∧ (bb, n) = (rspOf m0 - BitVec.ofNat 64 56, 64)) ∨ (r = 1 ∧ (bb, n) = (reg m0 .rdi, 32)) ∨
        (r = 2 ∧ (bb, n) = (reg m0 .rsi, 32)) ∨ ∃ i < 4, r = 3 + i ∧ (bb, n) = (g' (24 + i), 8) :=
    fun r bb n h => by
      rw [Cut.regions_get] at h
      match r, h with
      | 0, h => exact .inl ⟨rfl, by rw [← Option.some.inj h]; exact congrArg (·, 64) g0_17⟩
      | 1, h => exact .inr (.inl ⟨rfl, by
          rw [← Option.some.inj h]; exact congrArg (·, 32) (g0_reg .rdi)⟩)
      | 2, h => exact .inr (.inr (.inl ⟨rfl, by
          rw [← Option.some.inj h]; exact congrArg (·, 32) (g0_reg .rsi)⟩))
      | 3, h => exact .inr (.inr (.inr ⟨0, by decide, rfl, (Option.some.inj h).symm⟩))
      | 4, h => exact .inr (.inr (.inr ⟨1, by decide, rfl, (Option.some.inj h).symm⟩))
      | 5, h => exact .inr (.inr (.inr ⟨2, by decide, rfl, (Option.some.inj h).symm⟩))
      | 6, h => exact .inr (.inr (.inr ⟨3, by decide, rfl, (Option.some.inj h).symm⟩))
      | _ + 7, h => cases h
  refine .done _ ⟨_, hA.nextF (B := b) hm hpc (k0 := 18) (σ := σB) (p := 3) (lim := [(0, 0, 56)])
    okEB ?_ ?_ (fun q hq => by cases hq)
    (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel)
      (h.elim id False.elim))) ⟨(Coarsen.df_leaf hm).trans hA.p.1, ?_, hg⟩⟩
  · refine fresh_elems hpre hS hk rfl (fun r hr bb n hbb => ?_) (fun r b2 n2 hb2 hro => ?_)
    · rcases hreg r bb n hbb with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨i, hi, rfl, he⟩
      · omega
      · omega
      · omega
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨by interval_cases i <;> decide, rfl, .inl ⟨xs.getD i 0, ?_, ?_⟩⟩
        · have e : xs.getD i 0 = xs[i]'(by omega) := (List.getElem_eq_getD 0).symm
          exact hxs _ (by rw [e]; exact List.getElem_mem _)
        · rw [hg i hi, h3, ofNat_mul8]
    · rcases hreg r b2 n2 hb2 with ⟨rfl, he⟩ | ⟨rfl, -⟩ | ⟨rfl, he⟩ | ⟨i, hi, rfl, -⟩
      · exact .inl he
      · exact absurd (by decide) hro
      · exact .inr he
      · exact absurd (by interval_cases i <;> decide) hro
  · intro q hq
    simp only [b, sizeAlias, List.mem_cons, List.not_mem_nil, or_false] at hq
    have key : ∀ i < 4, (sizeOf (wordSym i)).eval (b.envAt k g' st1.data) =
        (b.envAt k g' st1.data).base (3 + i) + BitVec.ofInt 64 0 := fun i hi => by
      rw [eval_sizeOf, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
        show (wordSym i).eval (b.envAt k g' st1.data) = (b.envAt k g' st1.data).load 1 (8 * i) 8 from rfl,
        hw1 i hi]
      have hb : (b.envAt k g' st1.data).base (3 + i) = g' (24 + i) := by
        interval_cases i <;> rfl
      rw [hb, hg i hi]
      rfl
    rcases hq with rfl | rfl | rfl | rfl
    · exact key 0 (by decide)
    · exact key 1 (by decide)
    · exact key 2 (by decide)
    · exact key 3 (by decide)
  · exact inv_leaf hA.wf hm wwE
      (fun a ⟨q, hq, h⟩ => by
        simp only [List.mem_singleton] at hq; subst hq
        exact frame_not_own hpre hS hA (c := entry) rfl (lo := 0) (hi := 56) (le_refl _) h)
      hA.p.2

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4
