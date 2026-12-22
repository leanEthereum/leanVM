module

public import ProverX64V3Clmul.Field.Inv.Exec

/-!
# `F64::inv`'s frame and its edges between cuts (x86-64)

The facts at every cut (`Facts m0 x l`): ghosts 18 and 19 are the addresses of `FROBENIUS` and of
the lookup, each ghost `j` of `l` is `x^e` in `K` for its exponent `e` (`x` the argument), and
memory is the entry's outside the function's stack (`F64::inv`'s and `frobenius`'s), and the
direction flag is the entry's. The outer
memory (`Out`) is the callee's stack, the 88 bytes below the frame. `Layout` is what the bounds need of the entry: RSP is `8`
modulo `16`, the lookup 16-aligned.

`op_next`: a walk's leaf at the next cut, `At2.next` with the frame, the regions and the bounds
discharged once for all cuts (`bounds_ok`); what is left is the decision (`edgeOk2`, `covered`)
and the new ghosts' facts. `kOf_sqT`, `kOf_mulT`: those facts for a square and a product.
-/

namespace ProverX64V3Clmul.Field.Inv

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.FieldE LeanVM.Parameters
open ProverAsm.Runtime (addrOf)

@[expose] public section

/-- `F64::inv`'s outer memory: `frobenius`'s 88 bytes below the frame. -/
def Out (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 184) 88 a

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- The facts at a cut: ghosts 18 and 19 the addresses of `FROBENIUS` and of the lookup, ghost
`p.1` the power `x^p.2` in `K` for `p ∈ l`, memory the entry's outside the stack, the direction
flag the entry's. -/
def Facts [Kraken.Labels] (m0 : MachineData) (x : BitVec 64) (l : List (Nat × Nat)) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d ↦ g 18 = addrOf frobLabel ∧ g 19 = addrOf spillLabel ∧
    (∀ p ∈ l, kOf (g p.1) = kOf x ^ p.2) ∧
    SameOutside m0.dmem d.dmem (InRange (stackBelow m0 invStack) invStack) ∧ d.df = m0.df

/-- The entry's alignment and room. -/
structure Layout [Kraken.Labels] (m0 : MachineData) : Prop where
  rsp16 : (rspOf m0).toNat % 16 = 8
  rspGe : 184 ≤ (rspOf m0).toNat
  spill16 : (addrOf spillLabel).toNat % 16 = 0

end

public section

/-! ## Ghosts an edge keeps -/

theorem lookup_none {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) :
    σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    obtain ⟨a, v⟩ := q
    have ha : a ≠ j := h (a, v) List.mem_cons_self
    simp only [List.lookup, show (j == a) = false from beq_false_of_ne (Ne.symm ha)]
    exact ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)

section
variable [Kraken.Labels]

/-- A ghost the edge does not give keeps its value. -/
theorem gOf_keep {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) {env : Env} :
    gOf σ env j = (Sym.var j).eval env := by
  simp only [gOf, sv, lookup_none h, Option.getD_none]

theorem gOf_low {σ : List (Nat × Sym)} (hσ : σ.all (fun q ↦ decide (20 ≤ q.1)) = true) {j : Nat}
    (hj : j < 20) {c : Cut} {g : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64} :
    gOf σ (c.env g d ret) j = g j :=
  gOf_keep fun q hq h ↦ by
    have := of_decide_eq_true (List.all_eq_true.mp hσ q hq)
    omega

/-- A ghost the edge gives: its value under the source's environment. -/
theorem gOf_given {σ : List (Nat × Sym)} {j : Nat} {v : Sym} (h : σ.lookup j = some v)
    {env : Env} : gOf σ env j = v.eval env := by
  simp only [gOf, sv, h, Option.getD_some]

end

/-! ## The bounds -/

theorem and15 (v : BitVec 64) : (v &&& BitVec.ofNat 64 15).toNat = v.toNat % 16 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- A local at an offset `8` modulo `16` of a frame `96` below an RSP `8` modulo `16` is
16-aligned. -/
theorem frame_aligned {b rsp : BitVec 64} (h : b.toNat = rsp.toNat - 96)
    (hs : rsp.toNat % 16 = 8) (hge : 184 ≤ rsp.toNat) {o : Nat} (ho : o % 16 = 8) (hlt : o < 96) :
    ((b + BitVec.ofNat 64 o) &&& BitVec.ofNat 64 15).toNat < 1 := by
  have hr : rsp.toNat < 18446744073709551616 := rsp.isLt
  have h1 : o % 2 ^ 64 = o := Nat.mod_eq_of_lt (by omega)
  have h2 : (b.toNat + o) % 2 ^ 64 = b.toNat + o := Nat.mod_eq_of_lt (by omega)
  rw [and15, BitVec.toNat_add, BitVec.toNat_ofNat, h1, h2]
  omega

section
variable [Kraken.Labels]

/-- **The bounds of every cut** hold where the frame is below the entry's RSP and ghost 19 is the
lookup's address. -/
theorem bounds_ok {m0 : MachineData} (hL : Layout m0) {c : Cut} (hrs : c.rs = invRs)
    {g : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64}
    (h17 : g 17 + BitVec.ofNat 64 96 = rspOf m0) (h19 : g 19 = addrOf spillLabel) :
    ∀ q ∈ invBounds, (q.1.eval (c.env g d ret)).toNat < q.2 := by
  have hb : ∀ r, (c.env g d ret).base r = ((invRs[r]?).map fun p ↦ g p.1).getD 0 := by
    intro r
    simp only [Env.base, Cut.env, Env.ofMachine, Cut.regions, hrs, List.getElem?_map]
    cases invRs[r]? <;> rfl
  have h17' : (g 17).toNat = (rspOf m0).toNat - 96 := by
    have := hL.rspGe
    rw [← h17]
    bv_omega
  have hs := hL.rsp16
  have hl := hL.spill16
  intro q hq
  simp only [invBounds, alignFact, alignFactAt, List.mem_cons, List.not_mem_nil, or_false] at hq
  have hb0 : (c.env g d ret).base 0 = g 17 := hb 0
  have hb2 : (c.env g d ret).base 2 = g 19 := hb 2
  have hfr : ∀ o : Nat, o % 16 = 8 → o < 96 →
      ((Sym.bin .and .W64 (.ptr 0 (o : Int)) (.lit 15)).eval (c.env g d ret)).toNat < 1 := by
    intro o ho hlt
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hb0, BitVec.ofInt_natCast]
    exact frame_aligned h17' hs hL.rspGe ho hlt
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hb2, h19]
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, show (16 - 1 : Nat) = 15 from rfl,
      and15]
    omega
  · exact hfr 8 rfl (by decide)
  · exact hfr 24 rfl (by decide)
  · exact hfr 40 rfl (by decide)
  · exact hfr 56 rfl (by decide)

end

/-! ## An edge between cuts -/

variable [Host] {k : Nat} {m0 : MachineData} {x : BitVec 64}

/-- The frame's range `lim0` is in the function's stack. -/
theorem lim0_stack (hL : Layout m0) {c : Cut} (hrs : c.rs = invRs) {g : Nat → BitVec 64}
    {d : MachineData} {ret : BitVec 64} (h17 : g 17 + BitVec.ofNat 64 96 = rspOf m0)
    {a : BitVec 64} (h : InLim (c.env g d ret) lim0 a) :
    InRange (stackBelow m0 invStack) invStack a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [lim0, List.mem_singleton] at hq
  subst hq
  simp only [Cut.env, Env.ofMachine, Cut.regions, hrs, invRs, List.map_cons,
    List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  have hge := hL.rspGe
  have hlt := (rspOf m0).isLt
  have hgl := (g 17).isLt
  have h17n : (g 17).toNat = (rspOf m0).toNat - 96 := by
    rw [← h17, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← h17, BitVec.toNat_add, BitVec.toNat_ofNat] at hge
    omega
  simp only [Nat.add_zero] at h1 h2
  unfold InRange stackBelow invStack invFrame
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := a.isLt
  omega

omit [Host] in
/-- The outer memory is in the function's stack. -/
theorem out_stack {a : BitVec 64} (h : Out m0 a) : InRange (stackBelow m0 invStack) invStack a := by
  unfold Out InRange at h
  change (a - (rspOf m0 - BitVec.ofNat 64 184)).toNat < 184
  omega

/-- **A leaf at the next cut**: `At2.next`, given the decision, the frame's coverage, the new
ghosts (all from 20 on) and their facts. -/
theorem op_next (hL : Layout m0) {A B : Cut2} {la lb : List (Nat × Nat)} {g : Nat → BitVec 64}
    {st st' : MachineState} {S : SState} {σ : List (Nat × Sym)}
    (hA : At2 k m0 96 (Out m0) NoH A (Facts m0 x la) g st)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 σ A B 3 S lim0 = true)
    (hcv : (A.dirty ++ lim0).all (covered σ [] A B) = true)
    (hσ : σ.all (fun q ↦ decide (20 ≤ q.1)) = true)
    (hrs : B.rs = invRs) (hal : B.aliases = []) (hbd : B.bounds = invBounds)
    (hP : ∀ p ∈ lb, kOf (gOf σ (A.envAt k g st.data) p.1) = kOf x ^ p.2)
    (hrsA : A.rs = invRs := by rfl) :
    At2 k m0 96 (Out m0) NoH B (Facts m0 x lb) (gOf σ (A.envAt k g st.data)) st' := by
  have h17 : gOf σ (A.envAt k g st.data) 17 = g 17 := gOf_low hσ (by decide)
  have h18 : gOf σ (A.envAt k g st.data) 18 = g 18 := gOf_low hσ (by decide)
  have h19 : gOf σ (A.envAt k g st.data) 19 = g 19 := gOf_low hσ (by decide)
  have hb : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat <
      q.2 := by
    rw [hbd]
    exact bounds_ok hL hrs (by rw [h17]; exact hA.fixed.base) (by rw [h19]; exact hA.p.2.1)
  exact hA.next hm hpc hok (fresh2_none (by rw [hrs]; rfl)) (by rw [hal]; intro q hq; cases hq) hb
    (fun a h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcv (h.elim id False.elim)))
    ⟨by rw [h18]; exact hA.p.1, by rw [h19]; exact hA.p.2.1, hP,
      (hA.p.2.2.2.1.trans (hm.sameOutside_within hA.wf (by
        simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.2))).mono fun a h ↦
        h.elim id (lim0_stack hL hrsA hA.fixed.base), hm.df.trans hA.p.2.2.2.2⟩

/-! ## The values -/

theorem kOf_sqT {env : Env} {a : Sym} {e : Nat} (ha : kOf (a.eval env) = kOf x ^ e) :
    kOf ((sqT a).eval env) = kOf x ^ (2 * e) := by
  rw [eval_sqT, sqP_eq, kOf_square64, ha, ← pow_mul, Nat.mul_comm]

theorem kOf_mulT {env : Env} {a b : Sym} {ea eb : Nat} (ha : kOf (a.eval env) = kOf x ^ ea)
    (hb : kOf (b.eval env) = kOf x ^ eb) : kOf ((mulT a b).eval env) = kOf x ^ (ea + eb) := by
  rw [eval_mulT, kOf_mul64, ha, hb, pow_add]

end

end ProverX64V3Clmul.Field.Inv
