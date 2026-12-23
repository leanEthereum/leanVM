module

public import ProverAsm.Bus.X64.Products.BL.Facts
public import ProverAsm.Bus.X64.Products.BL.Walks.Tail2
public import ProverAsm.Bus.X64.Products.R.Step

/-!
# `gkr::prove_products_with`: `BL`'s steps

- `cB_std`: `BL`'s cuts are standard; `gOf_out`: a ghost an edge does not set;
- `X297 t`: at `c297`, tree `t`'s layers' `Vec` (`D + 1`, ghost 44, `D + 1`: the words at 1808)
  stored as `build_layers` leaves them (`LayersOf`);
- `c297_rt`: from tree 2's `c297` to `R`'s `rt` (`R.PRt`), the three trees' layers' `Vec`s at 672.
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open LeanVM.Prover

set_option Elab.async false

@[expose] public section

theorem cB_std {t i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {rs : List (Nat × Nat)}
    {al : List (Sym × Nat × Int)} {ro born : List Nat} {vr : List (RegMm × List Sym)} {full : Bool}
    {ret : Nat} {dirty : List (Nat × Nat × Nat)} {task : Sym} :
    Std (cB t i regs words rs al ro born vr full ret dirty task) :=
  ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, ⟨[], (List.append_nil _).symm⟩, ⟨_, rfl⟩⟩

/-- A ghost `σ` does not set. -/
theorem gOf_out [Kraken.Labels] {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) (env : Env) :
    gOf σ env j = env.vars j := by
  have : σ.lookup j = none := by
    induction σ with
    | nil => rfl
    | cons q σ ih =>
      obtain ⟨a, s⟩ := q
      have ha : (j == a) = false := beq_eq_false_iff_ne.mpr (h _ (List.mem_cons_self ..)).symm
      simp only [List.lookup, ha]
      exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)
  simp [gOf, sv, this, Sym.eval]

theorem d1_eval [Kraken.Labels] (env : Env) : d1.eval env = env.vars 26 + 1 := by
  simp [d1, Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- **At `c297`**, tree `t`'s layers' `Vec` (the words at 1808: `D + 1`, ghost 44, `D + 1`). -/
def X297 (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat) (a : ProductsArgs) (t : Fin 3) :
    RtState → (Nat → BitVec 64) → MachineData → Prop :=
  fun σ g d => ∃ ls, LayersAt σ0 m0 T lines a σ d (g 26 + 1) (g 44) (g 26 + 1) ls ∧ LayersOf a.D (a.P t) ls

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **`c297 2 → rt`**: the three trees' layers' `Vec`s at 672 (ghosts 120 to 128), `R`'s entry
`R.PRt`. -/
theorem c297_rt (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c297 2)
      (fun g d => Base m0 g d ∧ PB rt S σ0 m0 T pool wp cell dtpoff sc a 2 (X297 σ0 m0 T sc.lines a 2) g d) g st)
    (hm : Match ((c297 2).envAt k g st.data) w297_2.S0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + Products.rt.i)) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) Products.rt
      (fun g d => Base m0 g d ∧ R.PRt rt S σ0 m0 T pool wp cell dtpoff sc a g d)
      (gOf σ297 ((c297 2).envAt k g st.data)) st' := by
  have hb := hA.p.1
  have hpb := hA.p.2
  have hfx := hA.fixed
  have hAs : Std (c297 2) := cB_std
  have hBs : Std Products.rt := cut2_std
  let env := (c297 2).envAt k g st.data
  have hok : edgeOk2 σ297 (c297 2) Products.rt 25 w297_2.S0 [(8, 128, 1496)] = true := by
    have h := ok297Rt
    rw [w297_2] at h
    exact List.all_eq_true.mp h ⟨[], w297_2.S0, .at 1207⟩ (List.mem_singleton_self _)
  have hg : ∀ j, (j < 120 ∨ 128 < j) → gOf σ297 env j = g j := fun j hj =>
    gOf_out (fun q hq => by
      simp only [σ297, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)) env
  have hso := hm.sameOutside_within hA.wf (E.writes_of_edge hok)
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hR : ∀ x, InLim env [(8, 128, 1496)] x → scratchRet m0 S x := fun x h =>
    E.stackLim_scratch hpre hS hAs hfx hb (fun q hq => by obtain rfl := List.mem_singleton.mp hq; rfl) h
  have hN : ∀ y, RtMem σ0 T sc.lines m0.dmem y → ¬InLim env [(8, 128, 1496)] y := fun y hy hr =>
    rtMem_not_stack hpre hy (hR y hr)
  have hAr : ∀ y, InRegions (a.regions m0) y → ¬InLim env [(8, 128, 1496)] y := fun y hy hr =>
    regions_not_stack hpre hy (hR y hr)
  have hb' : Base m0 (gOf σ297 env) st'.data :=
    Base.next (fun j hj => gOf_base (by decide) hj) hb (hm.df.trans hb.df)
  -- `PB` at the next state, the layers' `Vec` of tree 2 over the old ghosts
  have hpb' : PB rt S σ0 m0 T pool wp cell dtpoff sc a 2
      (fun σ _ d => ∃ ls, LayersAt σ0 m0 T sc.lines a σ d (g 26 + 1) (g 44) (g 26 + 1) ls ∧ LayersOf a.D (a.P 2) ls)
      (gOf σ297 env) st'.data :=
    PB.stack hpre (X := fun σ _ d => ∃ ls, LayersAt σ0 m0 T sc.lines a σ d (g 26 + 1) (g 44) (g 26 + 1) ls ∧ LayersOf a.D (a.P 2) ls)
      ⟨hpb.base, hpb.ones, hpb.D, hpb.D64, hpb.task, hpb.rt⟩ hb'
      (fun j hj => hg j (by
        rcases hj with rfl | rfl | ⟨t, rfl⟩ | hj | hj
        · decide
        · decide
        · fin_cases t <;> decide
        · omega
        · omega))
      hso hk hR fun σ ⟨ls, h, hlo⟩ =>
        ⟨ls, R.LayersAt.keep h hso hk hN (fun y ⟨b, hb, hy⟩ => hAr y (R.taken_regions hb hy)), hlo⟩
  refine pstep hpre hS hAs hBs hA hm hpc hok (by decide) (fun q hq => ?_)
    (fresh2_none (by decide)) (fun q hq => ?_) (fun q hq => ?_)
    (PB.toPRt hpb' hb' (fun _ _ => rfl)
      (fun j h1 h2 => by
        obtain rfl | rfl | rfl | rfl | rfl | rfl : j = 120 ∨ j = 121 ∨ j = 122 ∨ j = 123 ∨ j = 124 ∨ j = 125 := by
          omega
        all_goals exact (hg _ (by omega)).symm)
      (d1_eval env) rfl (d1_eval env))
  · simp only [show (c297 2).dirty.tail = [(24, 0, 1)] from rfl, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inr fun x h => .inl (R.task_dirty (R.cut3_task g) (R.cut3_task _) (by decide)
        (hg taskG (by decide)) h)
    · exact .inl rfl
  · simp [Products.rt, cut3, cut2] at hq
  · exact absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [Products.rt, cut3, cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil)

end

end

end ProverAsm.Bus.X64.Products.BL
