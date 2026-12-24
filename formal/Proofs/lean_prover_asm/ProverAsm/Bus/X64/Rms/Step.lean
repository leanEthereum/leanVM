module

public import ProverAsm.Bus.X64.Rms.Facts
public import ProverAsm.Bus.X64.Rms.Ctl
public import ProverAsm.Bus.X64.Products.Closure.KitStep

/-!
# `round_message_scalar`'s window: a leaf at the next cut

Every cut keeps the frame (region 0, ghost 17) and the nibbles (region 3, their label's), and has the
nibbles' and the frame's alignment as its bounds (`alignB`). `rstep`: a walk's leaf at the next cut,
`BsF` carried (`KitStep.stepF`), the bounds from the label region and the frame (`bounds_ok`). What is
left is the target's new regions (`Fresh2`), its aliases and its own facts.
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.FoldWindow (lab)

@[expose] public section

/-- What every cut carries: `BsF` with the window's memory `W`, and `Q`. -/
abbrev PW [Kraken.Labels] (S : Nat) (m0 : MachineData) (Q : (Nat → BitVec 64) → MachineData → Prop) :
    (Nat → BitVec 64) → MachineData → Prop := fun g d => BsF m0 (W S m0) d ∧ Q g d

/-- At cut `c` with the facts `Q`. -/
abbrev AtR [Host] (k S : Nat) (m0 : MachineData) (c : Cut2) (Q : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 728 (Out S m0) (fun _ _ => False) c (PW S m0 Q) g st

end

public section
variable [Host] {k S R fullPairs index : Nat} {identity : List (Nat × Nat)} {eq : SplitEq}
  {values : Array E} {m0 : MachineData}

/-- **The nibbles' base at the next cut**: the label region's, which the edge carries. -/
theorem lab_next {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k m0 728 Out H A P g st) (hAl : A.labels = labs) (hBl : B.labels = labs)
    {σ : List (Nat × Sym)} {p : Nat} {Sy : SState} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (d : MachineData) :
    (B.envAt k (gOf σ (A.envAt k g st.data)) d).base 3 = lab nibL := by
  simp only [edgeOk2, Bool.and_eq_true] at hok
  have hl := hok.2
  simp only [labelsOk, hBl, labs, List.all_cons, List.all_nil, Bool.and_true] at hl
  split at hl
  · rename_i r' hr
    simp only [hAl, labs, List.lookup, beq_self_eq_true, beq_iff_eq, Option.some.injEq] at hl
    subst hl
    have hv : GOk σ [] (A.envAt k g st.data) (gOf σ (A.envAt k g st.data)) := fun _ _ => rfl
    obtain ⟨b, nB, nA, hB, hA'⟩ := rmap_spec hv hr
    have e1 : (B.envAt k (gOf σ (A.envAt k g st.data)) d).base 3 = b := Env.base_eq (n := nB) hB
    have e2 : (A.envAt k g st.data).base 3 = b := Env.base_eq (n := nA) hA'
    rw [e1, ← e2]
    exact hA.m.labels nibL 3 (by show A.labels.lookup nibL = some 3; rw [hAl]; rfl)
  · cases hl

/-- The nibbles' address is 32-aligned. -/
theorem nib_align (hI : Inp S R fullPairs identity eq values index m0) : (lab nibL).toNat % 32 = 0 :=
  (nib_table hI).1.1.2

/-- An alignment bound from a base. -/
theorem align_eval {env : Env} {r n : Nat} (hn : n ≤ 64) (hb : (env.base r).toNat % 2 ^ n = 0) :
    ((alignFact r (2 ^ n)).1.eval env).toNat < (alignFact r (2 ^ n)).2 := by
  show (BinOp.apply .and .W64 (env.base r + BitVec.ofInt 64 0) (BitVec.ofNat 64 (2 ^ n - 1))).toNat < 1
  simp only [BinOp.apply, low, ext, BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.setWidth_eq]
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    have : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hn; omega),
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **The bounds `alignB`** at a cut whose frame and nibbles are the entry's. -/
theorem bounds_ok (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S) {env : Env}
    (h0 : env.base 0 = rspOf m0 - BitVec.ofNat 64 728) (h3 : env.base 3 = lab nibL) :
    ∀ q ∈ alignB, (q.1.eval env).toNat < q.2 := by
  intro q hq
  simp only [alignB, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact align_eval (n := 5) (by decide) (by rw [h3]; exact nib_align hI)
  · refine align_eval (n := 4) (by decide) ?_
    rw [h0, rsp_sub hI hS]
    have := hI.rsp8
    have := (stack_facts hI).1
    omega

/-- **A leaf at the next cut**: `BsF` carried, the bounds checked. -/
theorem rstep (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S) {A B : Cut2}
    {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtR k S m0 A Q g st)
    (hA0 : A.rs[0]? = some (17, 736)) (hB0 : B.rs[0]? = some (17, 736))
    (hAd : ∀ q ∈ A.dirty, q = (0, 0, 728)) (hBd : (0, 0, 728) ∈ B.dirty)
    (hAl : A.labels = labs) (hBl : B.labels = labs) (hBb : B.bounds = alignB)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} (hok : edgeOk2 σ A B p Sy dirtyB = true)
    (hfr : Fresh2 m0 st'.data (Out S m0) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    AtR k S m0 B Q' (gOf σ (A.envAt k g st.data)) st' := by
  have h18 : σ.all (fun q => decide (18 ≤ q.1)) = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.1.1.1.1.1.1
  have g17 : gOf σ (A.envAt k g st.data) 17 = g 17 := by
    simp only [gOf, fixed_sv h18 (show 17 < 18 by decide)]; rfl
  have hb0 : (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base 0 = rspOf m0 - BitVec.ofNat 64 728 := by
    have : (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).regions[0]? =
        some (gOf σ (A.envAt k g st.data) 17, 736) := by
      show (B.regions _)[0]? = _
      rw [Cut.regions_get, hB0]; rfl
    rw [Env.base_eq this, g17]
    exact hA.fixed.base_eq
  exact stepF hA hA0 hB0 (fun q hq => by rw [hAd q hq]) hBd (fun a h1 h2 => frame_W hI hS a h1 h2) hm hpc hok hfr hal
    (by rw [hBb]; exact bounds_ok hI hS hb0 (lab_next hA hAl hBl hok _)) hQ

end

end ProverAsm.Bus.X64.Rms
