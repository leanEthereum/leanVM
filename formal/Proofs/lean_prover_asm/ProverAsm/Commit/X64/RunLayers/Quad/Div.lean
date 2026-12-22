module

public import ProverAsm.Commit.X64.RunLayers.Quad.Calls
public import ProverAsm.Whir.X64.FoldRows.Vars
public import Elf.X64.Sym.Div

/-!
# The radix-4 closure: a `div`

`chunks_exact_mut` divides twice (the block's length by a slab's, a slab's by a row's), each by a
64-bit or, both below `2^32`, a 32-bit `div` (`step_div`, beside the walks). `div_step`: at a `div`
cut `A`, whose template mentions neither ghost `i` nor `j`, those ghosts take the quotient and the
remainder (`At2.vars`), the step leaves them in RAX and RDX, and an edge that keeps the ghosts
reaches the cut `B` after it.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {m0 : MachineData}

/-- A directive of placed code, alone. -/
theorem dir_at {code : List Directive} (hp : Placed code k) {i : Nat} {d : Directive}
    (h : code[i]? = some d) : [d].IsInfixAt Host.prog (k + i) := by
  rw [List.isInfixAt_iff_getElem?]
  intro j hj
  simp only [List.length_singleton, Nat.lt_one_iff] at hj
  subst hj
  obtain ⟨hi, hd⟩ := List.getElem?_eq_some_iff.mp h
  have := (List.isInfixAt_iff_getElem?.mp hp.1) i hi
  rw [Nat.add_zero, this, hd]
  rfl

/-- The ghosts with `q` at `i` and `rm` at `j`. -/
def gDiv (g : Nat → BitVec 64) (i j : Nat) (q rm : BitVec 64) : Nat → BitVec 64 :=
  fun x => if x = i then q else if x = j then rm else g x

/-- The ghosts that change. -/
def pij (i j : Nat) (x : Nat) : Bool := x == i || x == j

omit [Host] in
theorem gDiv_eq {g : Nat → BitVec 64} {i j : Nat} {q rm : BitVec 64} (x : Nat) (hx : pij i j x = false) :
    gDiv g i j q rm x = g x := by
  simp only [pij, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hx
  simp [gDiv, hx.1, hx.2]

/-- **A `div` step**, at a `div` cut `A` (64- or 32-bit, by `r`) to the cut `B` after it: the
quotient and the remainder in ghosts `i` and `j`, the others kept. -/
theorem div_step {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
    {wd : Width} (hwd : wd = .W32 ∨ wd = .W64) {r : Reg64}
    {P Q : (Nat → BitVec 64) → MachineData → Prop}
    (hp : Placed RunLayersClosure3.code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 Out H A P g st) (hdir : RunLayersClosure3.code[A.i]? = some (divDir wd r)) {i j : Nat}
    (hij : 18 ≤ i ∧ 18 ≤ j ∧ i ≠ j) (hfree : A.S.freeOf (pij i j) = true)
    (hbase : A.rs.all (fun q => !pij i j q.1) = true) (hH : ∀ g', H g' = H g)
    (hPv : ∀ g', (∀ x, pij i j x = false → g' x = g x) → P g' st.data)
    (hBi : B.i = A.i + 1) {p : Nat}
    (hedge : edgeOkF 18 [] A B p (((A.S.setReg .rax (some (.var i))).setReg .rdx (some (.var j))).setFlags
      unknownFlags) [] = true)
    (hrdx : low wd (NativeRustcX64.reg st.data .rdx) = 0) (hr : low wd (NativeRustcX64.reg st.data r) ≠ 0)
    (hfr : ∀ g' d', Fresh2 m0 d' Out B g' p)
    (hal : ∀ g' : Nat → BitVec 64, (∀ x, pij i j x = false → g' x = g x) → ∀ d' : MachineData,
      Kept st.data.dmem d'.dmem → (∀ x, d'.dmem.get? x = st.data.dmem.get? x) →
      ∀ q ∈ B.aliases, q.1.eval (B.envAt k g' d') = (B.envAt k g' d').base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ g' : Nat → BitVec 64, (∀ x, pij i j x = false → g' x = g x) → ∀ d' : MachineData,
      ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d')).toNat < q.2)
    (hcov : A.dirty.all (covered [] [] A B) = true) (hHB : ∀ g' x, H g x → H g' x)
    (hQ : ∀ d' : MachineData, (∀ x, d'.dmem.get? x = st.data.dmem.get? x) → d'.df = st.data.df →
      Q (gDiv g i j (udivW wd (NativeRustcX64.reg st.data .rax) (NativeRustcX64.reg st.data r))
        (umodW wd (NativeRustcX64.reg st.data .rax) (NativeRustcX64.reg st.data r))) d') :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 48 Out H B Q g' st') st := by
  rcases st with ⟨d, pc⟩
  set g' := gDiv g i j (udivW wd (NativeRustcX64.reg d .rax) (NativeRustcX64.reg d r))
    (umodW wd (NativeRustcX64.reg d .rax) (NativeRustcX64.reg d r)) with hg'
  have hlow : ∀ x, pij i j x = false → g' x = g x := fun x hx => gDiv_eq x hx
  have hA' : At2 k m0 48 Out H A P g' ⟨d, pc⟩ :=
    hA.vars hfree (fun x hx => by simp only [pij]; simp [show x ≠ i by omega, show x ≠ j by omega])
      hlow hbase (hH g') (hPv _ hlow)
  have hpc : pc = Host.addrOf (k + A.i) := hA'.pc
  subst hpc
  refine Eventually.bind (step_div hwd (r := r) (k := k + A.i) (i := i) (j := j)
    (dir_at hp hdir) hA'.m hrdx hr ?_ ?_) fun st' ⟨hpc', hm'⟩ => ?_
  · show g' i = _; simp [hg', gDiv]
  · show g' j = _; simp [hg', gDiv, Ne.symm hij.2.2]
  have hsame : ∀ x, st'.data.dmem.get? x = d.dmem.get? x := fun x =>
    (hm'.sameOutside_within hA'.wf (lim := []) rfl) x fun h => (not_inLim_nil h).elim
  have hk : Kept d.dmem st'.data.dmem := fun x hx => by rw [hsame]; exact hx
  refine .done _ ⟨_, hA'.nextF (B := B) hm' (by rw [hpc', hBi, Nat.add_assoc]) (σ := []) (p := p)
    (lim := []) hedge (hfr _ _) (hal _ (fun x hx => hlow x hx) _ hk hsame)
    (hbd _ (fun x hx => hlow x hx) _)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl)
      (by rw [List.append_nil]; exact hcov) h)) fun h => .inr (hHB _ _ ((hH g') ▸ h)))
    (hQ _ hsame (hm'.df.trans rfl))⟩

end

end

end ProverAsm.Commit.X64.RunLayers.Quad
