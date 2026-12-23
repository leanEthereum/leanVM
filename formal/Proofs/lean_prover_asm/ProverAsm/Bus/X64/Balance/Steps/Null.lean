module

public import ProverAsm.Bus.X64.Balance.Steps.First
public import ProverAsm.Bus.X64.Balance.Forms.Keep

/-!
# `prove_balance`'s shapes: the shapes' block, nonnull

After `malloc(64)` (`c1596`) the code tests RAX: null stops at `handle_alloc_error` (1768); else the block is region
7 of `c1598` (`Q1598`), the newest of the blocks (`step_c1596`).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Bus.X64.LayoutOf.DyingNext (cmp_eq and_self)

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **The shapes' block, nonnull** (1596 to 1598): region 7, the newest of the blocks. -/
theorem e1596_1598 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1596 (BaseB rt S σ0 m0 a c1596 Q1596) g st)
    {lf : Leaf} {wo : Option (List Write)}
    (hok : leafOk c1596 (.edge c1598 7 (some [(101, .var 31), (31, .var 32), (32, .var 33), (33, .var 34),
      (34, .var 35)]) wo) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1596.envAt k g st.data) k st') (hnz : g 31 ≠ 0)
    (h0 : (limOf lf.S).all (·.1 == 0) = true) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1598 (BaseB rt S σ0 m0 a c1598 Q1598)
      (gOf (sigmaOf c1596 c1598 lf.S) (c1596.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1596.rs = rsF ++ [] := (List.append_nil _).symm
  have hlabA : c1596.labels = labsF := rfl
  have hrs : c1598.rs = rsF ++ [(101, 64)] := rfl
  have hpos : c1598.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1598.rs.length - 7)).all c1598.born.contains = true := by decide
  have hbd : c1598.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨L0, p, ks, i, hL, hsc, hi, hk4, h32, h35, h33, h34, hbg⟩ := hq
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim h0
  have hgot : got (g 31) 64 = [(g 31, 64)] := by unfold got; split <;> simp_all
  rw [hgot] at hL
  have hgv : ∀ j v, (j, v) ∈ [(101, Sym.var 31), (31, .var 32), (32, .var 33), (33, .var 34), (34, .var 35)] →
      gOf (sigmaOf c1596 c1598 lf.S) (c1596.envAt k g st.data) j = v.eval (c1596.envAt k g st.data) := by
    intro j v hj
    rw [hσ]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hj
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have h101 := hgv 101 (.var 31) (by simp)
  refine ⟨fun r b n h7 hb => ?_, fun r r2 _ _ _ _ h7 h72 hne hb hb2 _ =>
      absurd ((only7 rfl h7 hb).trans (only7 rfl h72 hb2).symm) hne,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), L0, p, ks, i, ?_,
    hsc.keep fun q hq => hk q (by rw [hL]; exact InBlk.of_append_right hq), hi, hk4, ?_, ?_, ?_, ?_,
    hbg.keep (by rw [hσ]; rfl) (by rw [hσ]; rfl)⟩
  · obtain rfl := only7 rfl h7 hb
    rw [region7 hrs, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨(g 31, 64), by rw [hL]; exact List.mem_cons_self, by rw [h101]; exact Nat.le_refl _,
      by rw [h101]; exact Nat.le_refl _⟩
  · rw [hL, h101]; rfl
  · exact (hgv 31 (.var 32) (by simp)).trans h32
  · exact (hgv 34 (.var 35) (by simp)).trans h35
  · exact (hgv 32 (.var 33) (by simp)).trans h33
  · exact (hgv 33 (.var 34) (by simp)).trans h34

/-- **After `malloc(64)`** (`c1596`): a stop, or the shapes' block at `c1598`. -/
theorem step_c1596 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1596 (BaseB rt S σ0 m0 a c1596 Q1596) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1598 (BaseB rt S σ0 m0 a c1598 Q1598) g st) st := by
  have hw := w1596_ok
  rw [w1596] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  have h1' := h1
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at h1'
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1596 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => (stop_leaf hp hA (by rfl) hl.1 h1'.2 (by decide) hl.2.2).mono fun _ h => .inl h,
     fun st' hl => .done _ (.inr ⟨_, e1596_1598 h hS hA h2 hl ?_
      (by unfold limOf; rw [leafOk_edge_ws h2]; rfl)⟩), trivial⟩
  have hc := hl.2.1.1
  simp only [SBool.eval, Sym.eval, cmp_eq, LayoutOf.DyingNext.and_self, beq_eq_false_iff_ne] at hc
  exact hc

end

end

end ProverAsm.Bus.X64.Balance.Steps
