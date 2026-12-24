module

public import ProverAsm.Layout.FillJob.Tramp.Entry

/-!
# The fills' trampolines: an edge between two cuts

`Ok.next`: a walk's leaf at a cut whose regions are the frame and the environment's (`RegOk`), its writes and the
source's dirty ranges in the frame: `At2.next` with the new regions, the frame's growth and the environment's
aliases discharged. What is left to the caller: the edge's check, the target's regions and the facts.

`envAliases_ok`, `colAliases_ok`: the environment's pointers and the column's entry are their regions' bases.
-/

namespace ProverAsm.Contract.Layout.FillTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Contract.Layout

public section

section
variable [Host] {O : Offs} {x : Ctx} {k : Nat}

/-- A region's base, from the cut's regions. -/
theorem base_of {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} {L : List (BitVec 64 × Nat)}
    (hreg : c.regions g = L) {r : Nat} {b : BitVec 64} {n : Nat} (h : L[r]? = some (b, n)) :
    (c.envAt k g d).base r = b := by
  show ((c.regions g)[r]?.map (·.1)).getD 0 = b
  rw [hreg, h]; rfl

/-- **The environment's pointers are their regions' bases.** -/
theorem envAliases_ok {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} {E : List (BitVec 64 × Nat)}
    (hreg : c.regions g = (x.fr O, O.fsz + 8) :: (envRegs O x ++ E)) (hg : RegG O x g) :
    ∀ q ∈ envAliases, q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨-, -, -, g20, g21, g22, -, g24, -⟩ := hg
  intro q hq
  simp only [envAliases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · rw [base_of hreg (r := 3) (b := x.y.hp) (n := 8) rfl]; exact g20
  · rw [base_of hreg (r := 4) (b := x.y.np) (n := 8) rfl]; exact g22
  · rw [base_of hreg (r := 5) (b := x.y.pad) (n := 256 * O.nCols) rfl]; exact g21
  · rw [base_of hreg (r := 6) (b := x.y.wo) (n := 16 * O.nCols) rfl]; exact g24

/-- **The column's entry of the windows' array is its region's base**, both ways the code adds it. -/
theorem colAliases_ok {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} {col : Nat}
    (hreg : c.regions g = (x.fr O, O.fsz + 8) :: (envRegs O x ++ [colReg x col])) (hg : RegG O x g)
    (h35 : g 35 = BitVec.ofNat 64 col) (h36 : g 36 = x.y.wo + BitVec.ofNat 64 (16 * col)) :
    ∀ q ∈ colAliases, q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨-, -, -, -, -, -, -, g24, -⟩ := hg
  have hb : (c.envAt k g d).base 7 = x.y.wo + BitVec.ofNat 64 (16 * col) :=
    base_of hreg (r := 7) (b := colReg x col |>.1) (n := 16) rfl
  have hs : (Sym.bin .shl .W64 (.var 35) (.lit 4)).eval (c.envAt k g d) = BitVec.ofNat 64 (16 * col) := by
    rw [eval_shl _ (by decide)]
    show BitVec.ofNat 64 (2 ^ 4 * (g 35).toNat) = _
    apply BitVec.eq_of_toNat_eq
    rw [h35, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [show (2 : Nat) ^ 4 = 16 from rfl]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  intro q hq
  simp only [colAliases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hb]
  · exact h36
  · show BinOp.apply .add .W64 (g 24) ((Sym.bin .shl .W64 (.var 35) (.lit 4)).eval (c.envAt k g d)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hs, g24]
  · show BinOp.apply .add .W64 ((Sym.bin .shl .W64 (.var 35) (.lit 4)).eval (c.envAt k g d)) (g 24) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hs, g24, BitVec.add_comm]

/-- **An edge between two cuts of the frame and the environment's regions.** -/
theorem Ok.next (hx : Ok O x) {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}
    (hA : At2 k x.m0 O.fsz (x.Out O) NoH A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat} (hp1 : 1 ≤ p)
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B p S lim = true)
    (hlim : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ O.fsz)
    (hA0 : (A.regions g)[0]? = some (x.fr O, O.fsz + 8))
    (hAd : ∀ q ∈ A.dirty, q = (0, 0, O.fsz)) (hBd : B.dirty = [(0, 0, O.fsz)]) (hborn : B.born = [])
    {E : List (BitVec 64 × Nat)} (hreg : B.regions (gOf σ (A.envAt k g st.data)) = (x.fr O, O.fsz + 8) :: E)
    (hE : ∀ q ∈ E, RegOk O x q) (hro : ∀ r, 0 < r → r ≤ E.length → r ∈ B.ro)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : B.bounds = []) (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k x.m0 O.fsz (x.Out O) NoH B P' (gOf σ (A.envAt k g st.data)) st' := by
  have hk : Kept x.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have h0A : (A.envAt k g st.data).regions[0]? = some (x.fr O, O.fsz + 8) := by
    exact hA0
  have h0B : (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).regions[0]? = some (x.fr O, O.fsz + 8) := by
    show (B.regions _)[0]? = _
    rw [hreg]; rfl
  refine hA.next hm hpc hok (fresh_of_regs hx hreg hE hro hborn hk hp1) hal
    (fun q hq ↦ by rw [hbd] at hq; cases hq) (fun a ha ↦ ?_) hP
  rcases ha with ha | ha
  · refine .inl ?_
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
    have hq0 : q.1 = 0 ∧ q.2.2 ≤ O.fsz := by
      rcases List.mem_append.mp hq with h | h
      · rw [hAd q h]; exact ⟨rfl, le_refl _⟩
      · exact hlim q h
    rw [hq0.1, h0A, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hBd]
    exact ⟨_, List.mem_singleton_self _, _, _, h0B, by simp only; omega, by simp only; omega⟩
  · exact ha.elim

end

end

end ProverAsm.Contract.Layout.FillTramp
