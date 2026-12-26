module

public import ProverAsm.Whir.X64.FoldRows.Entry
public import Elf.X64.Sym.Div

/-!
# `fold_rows`: the `div`

`n / 2w` by a 64-bit or, both below `2^32`, a 32-bit `div` (`step_div`, beside the walks): at the
`div` cut the ghosts 20 and 21, which it does not mention, take the quotient and the remainder
(`At2.vars`), the step leaves them in RAX and RDX, and the edge to the cut after it (`q64`, `q32`)
keeps the ghosts.
-/

namespace ProverAsm.Whir.X64.FoldRows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverX64V3Clmul.Whir.WhirLanesFoldRows

set_option Elab.async false

@[expose] public section

/-- After the `div`: RAX and RDX (ghosts 20, 21) the quotient and the remainder of `n` by `2w`. -/
def PQ [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (n w : Nat) (c32 : Bool) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ RtAt rt σ0 m0 σ0 d ∧ (g 20).toNat = n / (2 * w) ∧
    (g 21).toNat = n % (2 * w) ∧ (c32 = true → n < 2 ^ 32)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {rows : List E} {w : Nat} {r : E}
  {m0 : MachineData}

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

/-- The ghosts with the quotient and the remainder. -/
def gDiv (g : Nat → BitVec 64) (q rm : Nat) : Nat → BitVec 64 :=
  fun j => if j = 20 then BitVec.ofNat 64 q else if j = 21 then BitVec.ofNat 64 rm else g j

/-- The ghosts that change. -/
def p2021 (j : Nat) : Bool := j == 20 || j == 21

omit [Host] in
theorem gDiv_eq {g : Nat → BitVec 64} {q rm : Nat} (i : Nat) (hi : p2021 i = false) :
    gDiv g q rm i = g i := by
  simp only [p2021, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hi
  simp [gDiv, hi.1, hi.2]

/-- **The `div` step**, at a `div` cut `A` (64- or 32-bit) to the cut `B` after it. -/
theorem div_step {A B : Cut2} {wd : Width} (hwd : wd = .W32 ∨ wd = .W64)
    (hp : Placed ProverX64V3Clmul.Whir.WhirLanesFoldRows.code k) (hpre : FoldRowsPre rt S σ0 rows w r m0) {c32 : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) A (PD rt σ0 m0 rows.length w c32) g st (rtRel σ0.own))
    (hdir : ProverX64V3Clmul.Whir.WhirLanesFoldRows.code[A.i]? = some (divDir wd .rbp)) (hfree : A.S.freeOf p2021 = true)
    (hbase : A.rs.all (fun q => !p2021 q.1) = true) (hBi : B.i = A.i + 1)
    (hedge : edgeOk2 [] A B 5 (((A.S.setReg .rax (some (.var 20))).setReg .rdx (some (.var 21))).setFlags
      unknownFlags) [] = true) (hlen : B.rs.length ≤ 5)
    (hcov : (A.dirty).all (covered [] [] A B) = true) (hbd : B.bounds = []) (hal : B.aliases = [])
    (hrdx : low wd (reg st.data .rdx) = 0) (hrbp : low wd (reg st.data .rbp) ≠ 0)
    (hq : udivW wd (reg st.data .rax) (reg st.data .rbp) = BitVec.ofNat 64 (rows.length / (2 * w)))
    (hrm : umodW wd (reg st.data .rax) (reg st.data .rbp) = BitVec.ofNat 64 (rows.length % (2 * w))) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) B (PQ rt σ0 m0 rows.length w c32) g' st' (rtRel σ0.own)) st := by
  obtain ⟨-, -, -, -, -, -, hlen', -, hw0, hw2, -⟩ := pre_parts hpre
  have hnlt : rows.length < 2 ^ 64 := by rw [← hlen']; exact (reg m0 .rdx).isLt
  rcases st with ⟨d, pc⟩
  have hdf := hA.p.1
  have hrt := hA.p.2.1
  set g' := gDiv g (rows.length / (2 * w)) (rows.length % (2 * w)) with hg'
  have hA' : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) A (PD rt σ0 m0 rows.length w c32) g' ⟨d, pc⟩ (rtRel σ0.own) :=
    hA.vars hfree (fun i hi => by simp [p2021]; omega) (fun i hi => gDiv_eq i hi) hbase rfl hA.p
  have hpc : pc = Host.addrOf (k + A.i) := hA'.pc
  subst hpc
  refine Eventually.bind (step_div hwd (r := .rbp) (k := k + A.i) (i := 20) (j := 21)
    (dir_at hp hdir) hA'.m hrdx hrbp ?_ ?_) fun st' ⟨hpc', hm'⟩ => ?_
  · show g' 20 = _; rw [hq]; simp [hg', gDiv]
  · show g' 21 = _; rw [hrm]; simp [hg', gDiv]
  refine .done _ ⟨_, hA'.next (B := B) (S := ((A.S.setReg .rax (some (.var 20))).setReg .rdx
      (some (.var 21))).setFlags unknownFlags) hm' (by rw [hpc', hBi, Nat.add_assoc]) (σ := []) (p := 5)
    (lim := []) hedge (fresh2_none hlen) (fun q hq => by rw [hal] at hq; cases hq)
    (fun q hq => by rw [hbd] at hq; cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl)
      (by rw [List.append_nil]; exact hcov) h)) .inr) ⟨hm'.df.trans hdf, ?_, ?_, ?_,
        fun h => (hA.p.2.2 h).1⟩⟩
  · exact hrt.frame (hm'.sameOutside_within hA'.wf (lim := []) rfl) (hm'.kept_ro hA'.wf)
      (fun a ha => (not_inLim_nil ha).elim) fun _ _ _ _ ha => (not_inLim_nil ha).elim
  · show (g' 20).toNat = _
    rw [show g' 20 = BitVec.ofNat 64 (rows.length / (2 * w)) from rfl, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hnlt)
  · show (g' 21).toNat = _
    rw [show g' 21 = BitVec.ofNat 64 (rows.length % (2 * w)) from rfl, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega))

end

end

end ProverAsm.Whir.X64.FoldRows
