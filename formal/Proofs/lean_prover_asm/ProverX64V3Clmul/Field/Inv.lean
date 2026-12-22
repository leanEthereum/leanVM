module

public import ProverX64V3Clmul.Field.Inv.Call
public meta import ProverX64V3Clmul.Field.Inv.Call

/-!
# `F64::inv` on x86-64

**`inv_spec`**: rustc's `<F64>::inv`, placed anywhere in the program with `frobenius` placed too,
meets its contract (`InvPre`, `InvPost`): RAX is `inv64` of RDI, `K`'s inverse.

The proof follows the cuts of `Inv.Exec`, each step a walk to the next cut (`op_next`) or through
a call of `frobenius` (`call_next`), the facts the powers of the argument `x` in `K`: Itoh and
Tsujii's `t_k = x^(2^k - 1)` and the squares between them (the lists `l…`, ghost and exponent).
The last walk squares `t_63` and returns: `x^(2^64 - 2)`, which is `inv64 x` (`kOf_inv64_pow`).
-/

namespace ProverX64V3Clmul.Field.Inv

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Field.F64Inv ProverX64V3Clmul.Field.Frobenius
open ProverAsm.Runtime (addrOf)

set_option Elab.async false

@[expose] public section

/-- The facts at each cut: ghost and exponent. -/
def l1 : List (Nat × Nat) := [(20, 2)]
def l2 : List (Nat × Nat) := [(21, 3)]
def l3 : List (Nat × Nat) := [(22, 6)]
def l4 : List (Nat × Nat) := [(23, 7)]
def l5 : List (Nat × Nat) := [(23, 7), (25, 14)]
def l6 : List (Nat × Nat) := [(23, 7), (26, 28)]
def l7 : List (Nat × Nat) := [(23, 7), (27, 56)]
def lp1 : List (Nat × Nat) := [(23, 7), (29, 63), (28, 63 * 2 ^ 6)]
def lp2 : List (Nat × Nat) := [(23, 7), (31, 2 ^ 12 - 1), (30, (2 ^ 12 - 1) * 2 ^ 12)]
def lp3 : List (Nat × Nat) :=
  [(23, 7), (31, 2 ^ 12 - 1), (33, 2 ^ 24 - 1), (32, (2 ^ 24 - 1) * 2 ^ 24)]
def lp4 : List (Nat × Nat) := [(23, 7), (31, 2 ^ 12 - 1), (34, (2 ^ 48 - 1) * 2 ^ 12)]
def l8 : List (Nat × Nat) := [(23, 7), (35, 2 ^ 60 - 1)]
def l9 : List (Nat × Nat) := [(23, 7), (36, (2 ^ 60 - 1) * 2)]
def l10 : List (Nat × Nat) := [(23, 7), (37, (2 ^ 60 - 1) * 4)]
def l11 : List (Nat × Nat) := [(23, 7), (38, (2 ^ 60 - 1) * 8)]
def l12 : List (Nat × Nat) := [(39, 2 ^ 63 - 1)]

end

public section

variable [Host] {k kf : Nat} {m0 : MachineData}

/-- At `A` with ghosts `g`, `B` with some ghosts is reached. -/
abbrev Reach (k : Nat) (m0 : MachineData) (B : Cut2) (lb : List (Nat × Nat)) (st : MachineState) :
    Prop :=
  Eventually (step1 Host.exe)
    (fun st' ↦ ∃ g', At2 k m0 96 (Out m0) NoH B (Facts (reg m0 .rdi) lb) g' st') st

/-- A fact of the source cut, on its ghost. -/
theorem fact_of {A : Cut2} {la : List (Nat × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out m0) NoH A (Facts (reg m0 .rdi) la) g st) {j e : Nat} (h : (j, e) ∈ la)
    {d : MachineData} : kOf ((Sym.var j).eval (A.envAt k g d)) = kOf (reg m0 .rdi) ^ e :=
  hA.p.2.2 (j, e) h

/-- The argument, ghost 5. -/
theorem fact_x0 {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 96 (Out m0) NoH A P g st) {d : MachineData} :
    kOf (x0.eval (A.envAt k g d)) = kOf (reg m0 .rdi) ^ 1 := by
  rw [pow_one]
  exact congrArg kOf (hA.fixed.regs .rdi)

omit [Host] in
/-- A ghost a call gives in RAX. -/
theorem gC_rax [Kraken.Labels] {σ : List (Nat × Sym)} {r : Nat} {env : Env} {d2 : MachineData} :
    gC σ [(.rax, r)] [] env d2 r = d2.regs.get64 .rax := by
  simp [gC]

omit [Host] in
/-- A ghost a call's edge gives or keeps. -/
theorem gC_sv [Kraken.Labels] {σ : List (Nat × Sym)} {r j : Nat} (h : j ≠ r) {env : Env}
    {d2 : MachineData} : gC σ [(.rax, r)] [] env d2 j = gOf σ env j := by
  simp [gC, beq_false_of_ne (Ne.symm h), gOf]

/-- The edge `entryC` to `c1`. -/
theorem edge0 (hp : Placed code k) (hL : Layout m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out m0) NoH entryC (Facts (reg m0 .rdi) []) g st) : Reach k m0 c1 l1 st :=
  At2.walk hp hA wEntry ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, op_next (σ := σ0) hL hA hm hpc
    (by heavy_decide) (by heavy_decide) (by decide) rfl rfl rfl (by
    intro p hp
    simp only [l1, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · rw [gOf_given (v := sqT x0) rfl]
      exact kOf_sqT (fact_x0 hA))⟩, trivial⟩

/-- The edge `c1` to `c2`. -/
theorem edge1 (hp : Placed code k) (hL : Layout m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out m0) NoH c1 (Facts (reg m0 .rdi) l1) g st) : Reach k m0 c2 l2 st :=
  At2.walk hp hA w1 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, op_next (σ := σ1) hL hA hm hpc
    (by heavy_decide) (by heavy_decide) (by decide) rfl rfl rfl (by
    intro p hp
    simp only [l2, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · rw [gOf_given (v := mulT (.var 20) x0) rfl]
      exact kOf_mulT (fact_of hA (j := 20) (e := 2) (by decide)) (fact_x0 hA))⟩, trivial⟩

/-- The edge `c2` to `c3`. -/
theorem edge2 (hp : Placed code k) (hL : Layout m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out m0) NoH c2 (Facts (reg m0 .rdi) l2) g st) : Reach k m0 c3 l3 st :=
  At2.walk hp hA w2 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, op_next (σ := σ2) hL hA hm hpc
    (by heavy_decide) (by heavy_decide) (by decide) rfl rfl rfl (by
    intro p hp
    simp only [l3, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · rw [gOf_given (v := sqT (.var 21)) rfl]
      exact kOf_sqT (fact_of hA (j := 21) (e := 3) (by decide)))⟩, trivial⟩

/-- The edge `c3` to `c4`. -/
theorem edge3 (hp : Placed code k) (hL : Layout m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out m0) NoH c3 (Facts (reg m0 .rdi) l3) g st) : Reach k m0 c4 l4 st :=
  At2.walk hp hA w3 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, op_next (σ := σ3) hL hA hm hpc
    (by heavy_decide) (by heavy_decide) (by decide) rfl rfl rfl (by
    intro p hp
    simp only [l4, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · rw [gOf_given (v := mulT (.var 22) x0) rfl]
      exact kOf_mulT (fact_of hA (j := 22) (e := 6) (by decide)) (fact_x0 hA))⟩, trivial⟩

/-- The edge `c4` to `c5`. -/
theorem edge4 (hp : Placed code k) (hL : Layout m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out m0) NoH c4 (Facts (reg m0 .rdi) l4) g st) : Reach k m0 c5 l5 st :=
  At2.walk hp hA w4 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, op_next (σ := σ4) hL hA hm hpc
    (by heavy_decide) (by heavy_decide) (by decide) rfl rfl rfl (by
    intro p hp
    simp only [l5, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [gOf_keep (by decide)]
      exact fact_of hA (by decide)
    · rw [gOf_given (v := sqT (.var 23)) rfl]
      exact kOf_sqT (fact_of hA (j := 23) (e := 7) (by decide)))⟩, trivial⟩

/-- The edge `c5` to `c6`. -/
theorem edge5 (hp : Placed code k) (hL : Layout m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out m0) NoH c5 (Facts (reg m0 .rdi) l5) g st) : Reach k m0 c6 l6 st :=
  At2.walk hp hA w5 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, op_next (σ := σ5) hL hA hm hpc
    (by heavy_decide) (by heavy_decide) (by decide) rfl rfl rfl (by
    intro p hp
    simp only [l6, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [gOf_keep (by decide)]
      exact fact_of hA (by decide)
    · rw [gOf_given (v := sqT (.var 25)) rfl]
      exact kOf_sqT (fact_of hA (j := 25) (e := 14) (by decide)))⟩, trivial⟩

/-- The edge `c6` to `c7`. -/
theorem edge6 (hp : Placed code k) (hL : Layout m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out m0) NoH c6 (Facts (reg m0 .rdi) l6) g st) : Reach k m0 c7 l7 st :=
  At2.walk hp hA w6 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, op_next (σ := σ6) hL hA hm hpc
    (by heavy_decide) (by heavy_decide) (by decide) rfl rfl rfl (by
    intro p hp
    simp only [l7, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [gOf_keep (by decide)]
      exact fact_of hA (by decide)
    · rw [gOf_given (v := sqT (.var 26)) rfl]
      exact kOf_sqT (fact_of hA (j := 26) (e := 28) (by decide)))⟩, trivial⟩

/-- The edge `p4` to `c8`. -/
theorem edgeP4 (hp : Placed code k) (hL : Layout m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out m0) NoH p4 (Facts (reg m0 .rdi) lp4) g st) : Reach k m0 c8 l8 st :=
  At2.walk hp hA wp4 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, op_next (σ := σp4) hL hA hm hpc
    (by heavy_decide) (by heavy_decide) (by decide) rfl rfl rfl (by
    intro p hp
    simp only [l8, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [gOf_keep (by decide)]
      exact fact_of hA (by decide)
    · rw [gOf_given (v := mulT (.var 34) (.var 31)) rfl]
      exact kOf_mulT (fact_of hA (j := 34) (e := (2 ^ 48 - 1) * 2 ^ 12) (by decide)) (fact_of hA (j := 31) (e := 2 ^ 12 - 1) (by decide)))⟩, trivial⟩

/-- The edge `c8` to `c9`. -/
theorem edge8 (hp : Placed code k) (hL : Layout m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out m0) NoH c8 (Facts (reg m0 .rdi) l8) g st) : Reach k m0 c9 l9 st :=
  At2.walk hp hA w8 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, op_next (σ := σ8) hL hA hm hpc
    (by heavy_decide) (by heavy_decide) (by decide) rfl rfl rfl (by
    intro p hp
    simp only [l9, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [gOf_keep (by decide)]
      exact fact_of hA (by decide)
    · rw [gOf_given (v := sqT (.var 35)) rfl]
      exact kOf_sqT (fact_of hA (j := 35) (e := 2 ^ 60 - 1) (by decide)))⟩, trivial⟩

/-- The edge `c9` to `c10`. -/
theorem edge9 (hp : Placed code k) (hL : Layout m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out m0) NoH c9 (Facts (reg m0 .rdi) l9) g st) : Reach k m0 c10 l10 st :=
  At2.walk hp hA w9 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, op_next (σ := σ9) hL hA hm hpc
    (by heavy_decide) (by heavy_decide) (by decide) rfl rfl rfl (by
    intro p hp
    simp only [l10, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [gOf_keep (by decide)]
      exact fact_of hA (by decide)
    · rw [gOf_given (v := sqT (.var 36)) rfl]
      exact kOf_sqT (fact_of hA (j := 36) (e := (2 ^ 60 - 1) * 2) (by decide)))⟩, trivial⟩

/-- The edge `c10` to `c11`. -/
theorem edge10 (hp : Placed code k) (hL : Layout m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out m0) NoH c10 (Facts (reg m0 .rdi) l10) g st) : Reach k m0 c11 l11 st :=
  At2.walk hp hA w10 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, op_next (σ := σ10) hL hA hm hpc
    (by heavy_decide) (by heavy_decide) (by decide) rfl rfl rfl (by
    intro p hp
    simp only [l11, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [gOf_keep (by decide)]
      exact fact_of hA (by decide)
    · rw [gOf_given (v := sqT (.var 37)) rfl]
      exact kOf_sqT (fact_of hA (j := 37) (e := (2 ^ 60 - 1) * 4) (by decide)))⟩, trivial⟩

/-- The edge `c11` to `c12`. -/
theorem edge11 (hp : Placed code k) (hL : Layout m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out m0) NoH c11 (Facts (reg m0 .rdi) l11) g st) : Reach k m0 c12 l12 st :=
  At2.walk hp hA w11 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, op_next (σ := σ11) hL hA hm hpc
    (by heavy_decide) (by heavy_decide) (by decide) rfl rfl rfl (by
    intro p hp
    simp only [l12, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · rw [gOf_given (v := mulT (.var 38) (.var 23)) rfl]
      exact kOf_mulT (fact_of hA (j := 38) (e := (2 ^ 60 - 1) * 8) (by decide)) (fact_of hA (j := 23) (e := 7) (by decide)))⟩, trivial⟩

/-- The edge `c7` to `p1`, through `frobenius` on table 0. -/
theorem callEdge1 (hpre : InvPre m0) (hp : Placed code k) (hpF : Placed Gf264Frobenius.code kf)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out m0) NoH c7 (Facts (reg m0 .rdi) l7) g st) : Reach k m0 p1 lp1 st := by
  refine At2.walk hp hA w7 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hrdi : st1.data.regs.get64 .rdi = (mulT (.var 27) (.var 23)).eval (c7.envAt k g st.data) :=
    hm.regs .rdi _ (by heavy_decide)
  refine Eventually.mono (call_next (σ := σ7) (j := 0) (r := 28) (e := 63) hpre hpF (by decide) hA hm hpc
    rfl rfl rfl rfl rfl rfl (by heavy_decide) (by heavy_decide) (by heavy_decide) (by decide)
    (by decide) (by heavy_decide) (by heavy_decide) (by rw [hrdi]; exact kOf_mulT (fact_of hA (j := 27) (e := 56) (by decide)) (fact_of hA (j := 23) (e := 7) (by decide))) ?_)
    fun st2 h ↦ ⟨_, h⟩
  intro d2 hrax p hp
  simp only [lp1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · rw [gC_sv (by decide), gOf_keep (by decide)]
    exact fact_of hA (by decide)
  · rw [gC_sv (by decide), gOf_given (v := mulT (.var 27) (.var 23)) rfl]
    exact kOf_mulT (fact_of hA (j := 27) (e := 56) (by decide)) (fact_of hA (j := 23) (e := 7) (by decide))
  · rw [gC_rax]
    exact hrax

/-- The edge `p1` to `p2`, through `frobenius` on table 1. -/
theorem callEdge2 (hpre : InvPre m0) (hp : Placed code k) (hpF : Placed Gf264Frobenius.code kf)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out m0) NoH p1 (Facts (reg m0 .rdi) lp1) g st) : Reach k m0 p2 lp2 st := by
  refine At2.walk hp hA wp1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hrdi : st1.data.regs.get64 .rdi = (mulT (.var 28) (.var 29)).eval (p1.envAt k g st.data) :=
    hm.regs .rdi _ (by heavy_decide)
  refine Eventually.mono (call_next (σ := σp1) (j := 1) (r := 30) (e := 2 ^ 12 - 1) hpre hpF (by decide) hA hm hpc
    rfl rfl rfl rfl rfl rfl (by heavy_decide) (by heavy_decide) (by heavy_decide) (by decide)
    (by decide) (by heavy_decide) (by heavy_decide) (by rw [hrdi]; exact kOf_mulT (fact_of hA (j := 28) (e := 63 * 2 ^ 6) (by decide)) (fact_of hA (j := 29) (e := 63) (by decide))) ?_)
    fun st2 h ↦ ⟨_, h⟩
  intro d2 hrax p hp
  simp only [lp2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · rw [gC_sv (by decide), gOf_keep (by decide)]
    exact fact_of hA (by decide)
  · rw [gC_sv (by decide), gOf_given (v := mulT (.var 28) (.var 29)) rfl]
    exact kOf_mulT (fact_of hA (j := 28) (e := 63 * 2 ^ 6) (by decide)) (fact_of hA (j := 29) (e := 63) (by decide))
  · rw [gC_rax]
    exact hrax

/-- The edge `p2` to `p3`, through `frobenius` on table 2. -/
theorem callEdge3 (hpre : InvPre m0) (hp : Placed code k) (hpF : Placed Gf264Frobenius.code kf)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out m0) NoH p2 (Facts (reg m0 .rdi) lp2) g st) : Reach k m0 p3 lp3 st := by
  refine At2.walk hp hA wp2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hrdi : st1.data.regs.get64 .rdi = (mulT (.var 30) (.var 31)).eval (p2.envAt k g st.data) :=
    hm.regs .rdi _ (by heavy_decide)
  refine Eventually.mono (call_next (σ := σp2) (j := 2) (r := 32) (e := 2 ^ 24 - 1) hpre hpF (by decide) hA hm hpc
    rfl rfl rfl rfl rfl rfl (by heavy_decide) (by heavy_decide) (by heavy_decide) (by decide)
    (by decide) (by heavy_decide) (by heavy_decide) (by rw [hrdi]; exact kOf_mulT (fact_of hA (j := 30) (e := (2 ^ 12 - 1) * 2 ^ 12) (by decide)) (fact_of hA (j := 31) (e := 2 ^ 12 - 1) (by decide))) ?_)
    fun st2 h ↦ ⟨_, h⟩
  intro d2 hrax p hp
  simp only [lp3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rw [gC_sv (by decide), gOf_keep (by decide)]
    exact fact_of hA (by decide)
  · rw [gC_sv (by decide), gOf_keep (by decide)]
    exact fact_of hA (by decide)
  · rw [gC_sv (by decide), gOf_given (v := mulT (.var 30) (.var 31)) rfl]
    exact kOf_mulT (fact_of hA (j := 30) (e := (2 ^ 12 - 1) * 2 ^ 12) (by decide)) (fact_of hA (j := 31) (e := 2 ^ 12 - 1) (by decide))
  · rw [gC_rax]
    exact hrax

/-- The edge `p3` to `p4`, through `frobenius` on table 1. -/
theorem callEdge4 (hpre : InvPre m0) (hp : Placed code k) (hpF : Placed Gf264Frobenius.code kf)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out m0) NoH p3 (Facts (reg m0 .rdi) lp3) g st) : Reach k m0 p4 lp4 st := by
  refine At2.walk hp hA wp3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hrdi : st1.data.regs.get64 .rdi = (mulT (.var 32) (.var 33)).eval (p3.envAt k g st.data) :=
    hm.regs .rdi _ (by heavy_decide)
  refine Eventually.mono (call_next (σ := ([] : List (Nat × Sym))) (j := 1) (r := 34) (e := 2 ^ 48 - 1) hpre hpF (by decide) hA hm hpc
    rfl rfl rfl rfl rfl rfl (by heavy_decide) (by heavy_decide) (by heavy_decide) (by decide)
    (by decide) (by heavy_decide) (by heavy_decide) (by rw [hrdi]; exact kOf_mulT (fact_of hA (j := 32) (e := (2 ^ 24 - 1) * 2 ^ 24) (by decide)) (fact_of hA (j := 33) (e := 2 ^ 24 - 1) (by decide))) ?_)
    fun st2 h ↦ ⟨_, h⟩
  intro d2 hrax p hp
  simp only [lp4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · rw [gC_sv (by decide), gOf_keep (by decide)]
    exact fact_of hA (by decide)
  · rw [gC_sv (by decide), gOf_keep (by decide)]
    exact fact_of hA (by decide)
  · rw [gC_rax]
    exact hrax

/-- The frame's dirty range lies `96` below the entry's RSP. -/
theorem dirty_frame (hpre : InvPre m0) {c : Cut} (hrs : c.rs = invRs) {g : Nat → BitVec 64}
    {d : MachineData} {ret : BitVec 64} (h17 : g 17 + BitVec.ofNat 64 96 = rspOf m0) {a : BitVec 64}
    (h : InLim (c.env g d ret) lim0 a) : InRange (stackBelow m0 invStack) invStack a := by
  have hb := inLim0 hrs h
  have h17' := base17 hpre h17
  have hs := stackBelow184 hpre
  have hge := hpre.1.1
  unfold invStack invFrame at hge hs
  unfold InRange invStack invFrame
  rw [BitVec.toNat_sub, hs]
  have := (rspOf m0).isLt
  omega

/-- **The last walk**: `t_63` squared, RAX `x^(2^64 - 2)`, and the return. -/
theorem exit_step (hpre : InvPre m0) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out m0) NoH c12 (Facts (reg m0 .rdi) l12) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ InvPost m0 st'.data) st := by
  refine At2.walk hp hA w12 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := lim0) (by heavy_decide)
  refine .done _ ⟨h1, h2, ?_, h4.mono fun q h ↦ ?_, h3⟩
  · have hr : reg st'.data .rax = (sqT (.var 39)).eval (c12.envAt k g st.data) :=
      hm.regs .rax _ (by heavy_decide)
    apply ProverX64V3Clmul.Pool.GPowers.kOf_injective
    rw [hr, kOf_sqT (fact_of hA (j := 39) (e := 2 ^ 63 - 1) (by decide)), kOf_inv64_pow]
    norm_num
  · rcases h with h | h | h | h
    · have hd : c12.dirty ++ lim0 = lim0 ++ lim0 := rfl
      rw [hd] at h
      rcases inLim_append.mp h with h | h <;> exact .inl (dirty_frame hpre rfl hA.fixed.base h)
    · exact h.elim
    · unfold Out at h
      refine .inl ?_
      have hs := stackBelow184 hpre
      have hge := hpre.1.1
      unfold invStack invFrame at hge hs
      unfold InRange at h ⊢
      unfold invStack invFrame
      rw [BitVec.toNat_sub] at h ⊢
      have hsub : (rspOf m0 - BitVec.ofNat 64 184).toNat = (rspOf m0).toNat - 184 := by bv_omega
      rw [hsub] at h
      rw [hs]
      have := (rspOf m0).isLt
      have := q.isLt
      omega
    · exact .inr h

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 :=
  entryG m0 96 [(frobLabel, 6144), (spillLabel, 16)]

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 96 := by
  show entryG _ _ _ 17 = _
  rw [entryG_low (by decide)]
  rfl

theorem g0_18 : g0 m0 18 = addrOf frobLabel := by
  show entryG _ _ _ 18 = _
  unfold entryG
  rw [dite_eq_left ⟨by decide, by decide⟩]
  rfl

theorem g0_19 : g0 m0 19 = addrOf spillLabel := by
  show entryG _ _ _ 19 = _
  unfold entryG
  rw [dite_eq_left ⟨by decide, by decide⟩]
  rfl

omit [Host] in
theorem entryC_rs : entryC.rs = invRs := rfl

/-- **The entry**: the caller's state at `F64::inv`'s address is at the entry cut. -/
theorem at_entry (hpre : InvPre m0) :
    At2 k m0 96 (Out m0) NoH entryC (Facts (reg m0 .rdi) []) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  have hreg : ((Cut2.entry 96 [] [(frobLabel, 6144), (spillLabel, 16)] spillWords 0 [1, 2]).envAt k
      (entryG m0 96 [(frobLabel, 6144), (spillLabel, 16)]) m0).regions =
      [(g0 m0 17, 104), (g0 m0 18, 6144), (g0 m0 19, 16)] := regions_inv entryC_rs
  have h17 := (g0_17 (m0 := m0))
  have hge := hpre.1.1
  have hst := hpre.1.2.1
  have hmap := hpre.1.2.2
  have hnw := hpre.2.2.2.1
  have hsnw := hpre.2.2.2.2.2.2.2.1
  have hsep := apart_stack hpre hpre.2.2.2.2.1
  have hssep := apart_stack hpre hpre.2.2.2.2.2.2.2.2
  have hsb := hpre.2.2.2.2.2.1
  unfold NoWrap at hnw hsnw
  unfold invStack invFrame at hge hmap
  have h17n : (g0 m0 17).toNat = (rspOf m0).toNat - 96 := by rw [h17]; bv_omega
  refine At2.entry2 ⟨fun r b n h ↦ ?_, fun r b n h i hi ↦ ?_, fun r r' b b' n n' hr hne h h' ↦ ?_⟩
    (fun w hw i hi ↦ ?_) (fun r b n h ↦ regions_apart hpre entryC_rs
      (by rw [h17]; exact BitVec.sub_add_cancel _ _) g0_18 g0_19 r b n h)
    ⟨g0_18, g0_19, fun _ h ↦ nomatch h⟩
  · rw [hreg] at h
    match r, h with
    | 0, h =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [h17n]
      omega
    | 1, h =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [g0_18]; exact hnw
    | 2, h =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [g0_19]; exact hsnw
    | _ + 3, h => simp at h
  · rw [hreg] at h
    match r, h with
    | 0, h =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := hmap (88 + i) (by omega)
      show (m0.dmem.get? (g0 m0 17 + BitVec.ofNat 64 i)).isSome
      rwa [show rspOf m0 - BitVec.ofNat 64 (88 + 8 + 88) + BitVec.ofNat 64 (88 + i) =
        g0 m0 17 + BitVec.ofNat 64 i by rw [h17]; bv_omega] at this
    | 1, h =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [g0_18]
      exact frob_mapped hpre.2.2.1 i hi
    | 2, h =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [g0_19]
      show (m0.dmem.get? (addrOf spillLabel + BitVec.ofNat 64 i)).isSome
      rw [hsb i (by simp [spillBytes]; omega)]
      rfl
    | _ + 3, h => simp at h
  · have hr0 : r = 0 := by
      have : r ∉ [1, 2] := hr
      rw [hreg] at h
      match r, h, this with
      | 0, _, _ => rfl
      | 1, _, h1 => simp at h1
      | 2, _, h1 => simp at h1
      | _ + 3, h, _ => simp at h
    subst hr0
    rw [hreg] at h h'
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    match r', h' with
    | 0, _ => exact absurd rfl hne
    | 1, h' =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rw [g0_18]; omega
    | 2, h' =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rw [g0_19]; omega
    | _ + 3, h' => simp at h'
  · have hb2 : ((Cut2.entry 96 [] [(frobLabel, 6144), (spillLabel, 16)] spillWords 0 [1, 2]).envAt
        k (entryG m0 96 [(frobLabel, 6144), (spillLabel, 16)]) m0).base 2 = addrOf spillLabel := by
      simp [Env.base, hreg, g0_19]
    simp only [spillWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · simp only at hi
      show m0.dmem.get? (_ + BitVec.ofNat 64 (0 + i)) = some (byteOf (BitVec.ofNat 64 spillLo) i)
      rw [hb2, hsb (0 + i) (by simp [spillBytes]; omega)]
      interval_cases i <;> rfl
    · simp only at hi
      show m0.dmem.get? (_ + BitVec.ofNat 64 (8 + i)) = some (byteOf (BitVec.ofNat 64 spillHi) i)
      rw [hb2, hsb (8 + i) (by simp [spillBytes]; omega)]
      interval_cases i <;> rfl

/-- From a cut, `Q` at each reached cut gives `Q`. -/
theorem Reach.then {B : Cut2} {lb : List (Nat × Nat)} {st : MachineState} {Q : MachineState → Prop}
    (h : Reach k m0 B lb st)
    (next : ∀ g st', At2 k m0 96 (Out m0) NoH B (Facts (reg m0 .rdi) lb) g st' →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st :=
  Eventually.bind h fun _ ⟨g, hA⟩ ↦ next g _ hA

/-- **`F64::inv` meets its contract**, `frobenius` placed too. -/
theorem inv_spec (hp : Placed code k) (hpF : Placed Gf264Frobenius.code kf) :
    Spec (Kraken.Labels.label! entryLabel) InvPre InvPost := by
  intro m0 hpre
  have hL := layout_of hpre
  rw [hp.label F64Inv.entry_at, show F64Inv.entryOffset = 0 from rfl, Nat.add_zero]
  exact (edge0 hp hL (at_entry hpre)).then fun _ _ h ↦
    (edge1 hp hL h).then fun _ _ h ↦ (edge2 hp hL h).then fun _ _ h ↦
    (edge3 hp hL h).then fun _ _ h ↦ (edge4 hp hL h).then fun _ _ h ↦
    (edge5 hp hL h).then fun _ _ h ↦ (edge6 hp hL h).then fun _ _ h ↦
    (callEdge1 hpre hp hpF h).then fun _ _ h ↦ (callEdge2 hpre hp hpF h).then fun _ _ h ↦
    (callEdge3 hpre hp hpF h).then fun _ _ h ↦ (callEdge4 hpre hp hpF h).then fun _ _ h ↦
    (edgeP4 hp hL h).then fun _ _ h ↦ (edge8 hp hL h).then fun _ _ h ↦
    (edge9 hp hL h).then fun _ _ h ↦ (edge10 hp hL h).then fun _ _ h ↦
    (edge11 hp hL h).then fun _ _ h ↦ exit_step hpre hp h

end

end ProverX64V3Clmul.Field.Inv
