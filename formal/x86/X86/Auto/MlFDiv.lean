module

public import X86.Auto.MlFEntry
public meta import X86.Auto.MlFEntry
public meta import X86.Sym

/-!
# `multilinear::fold`: after `malloc`, the `DIV` cuts

`afterMalloc`: back from `malloc`, the null block refuted, into `c42` (64-bit `DIV`) or `c47` (32-bit, `n` and
`2 width` below `2 ^ 32`).
-/

namespace X86.Auto.MlF

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Multilinear_fold_85cb3a14 X86.Pilot
open X86.Pilot.MallocKit (Stk W)
open X86.Pilot.MlFold

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
theorem c42_hregs : c42.hregs = [] := by decide +kernel
omit [XHostV] [AllocModel] in
theorem c47_hregs : c47.hregs = [] := by decide +kernel

/-- The heap ranges `[table, block]` of a cut. -/
theorem H2_eval (hpre : Pre m) {c : Cut2H} (hc : c.heap = [tabH, blkH]) {g : Nat → BitVec 64} {d : MachineData}
    (h3 : g 3 = reg m .rdx) (h4 : g 4 = reg m .rsi) :
    c.H k g d = [(tabOf m, 16 * nOf m), (g 24, 16 * capOf m)] := by
  unfold Cut2H.H
  rw [hc]
  simp only [heapOf, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨tab_eval hpre h4 h3, ?_⟩
  simp only [blkH, ev_bin, ev_var, ev_lit, vars_envAt]
  rw [h3, blk_bytes (by have := hpre.nLt; unfold nOf reg at this; omega)]
  exact Prod.ext rfl rfl

/-- At a `DIV` cut or at `c48`. -/
abbrev Nj (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  (∃ g, At2H k m 176 (OF m) c42 (Bk m) g st) ∨ ∃ g, At2H k m 176 (OF m) c47 (I47 m) g st

theorem afterMalloc (hp : Placed code k) (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 176 (OF m) cA (InvA m) g st) : Eventually (stepX) (Nj k m) st := by
  have hH := H2_eval (k := k) hpre cA_heap (g := g) (d := st.data) (by rw [Fixed.rdx hA.fixed])
    (by rw [Fixed.rsi hA.fixed])
  have hw := hpre.wLt
  have hw1 := hpre.w1
  refine hA.walk hp wA (by walk_ret) ?_
  auto_leaves (fail "no return")
    (first
      | (refine leafToH hA (σ0 := []) (B := c42) (P' := Bk m) (by decide +kernel)
           fun st' hm hc => ⟨fun q hq => ?_, ?_, fun hB => ?_⟩
         · rw [c42_hregs] at hq; cases hq
         · refine bk_leaf hA hm (by decide +kernel) (by simp [OF, allocO])
             (fun q hq b n hb => regSep2 hA hH (by simp [cA_hregs]) hb) hpre.tNw hA.p.1 ?_ ?_
           · auto_vc
           · have hN := hA.p.1.1
             unfold Nm at hN ⊢
             obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hN
             auto_vc
         · exact .inl ⟨_, hB⟩)
      | (refine leafToH hA (σ0 := []) (B := c47) (P' := I47 m) (by decide +kernel)
           fun st' hm hc => ⟨fun q hq => ?_, ?_, fun hB => ?_⟩
         · rw [c47_hregs] at hq; cases hq
         · have hN := hA.p.1.1
           unfold Nm at hN
           obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hN
           refine ⟨bk_leaf hA hm (by decide +kernel) (by simp [OF, allocO])
             (fun q hq b n hb => regSep2 hA hH (by simp [cA_hregs]) hb) hpre.tNw hA.p.1 ?_ ?_, ?_⟩
           · auto_vc
           · unfold Nm
             auto_vc
           · auto_vc
             all_goals (rw [n2, n3] at hc; first | exact (n32_of hw hc.1).1 | exact (n32_of hw hc.1).2)
         · exact .inr ⟨_, hB⟩))
    (fail "no call")
    (auto_no [Nm]
     all_goals first
       | exact (hA.p.1.2.1.h1 hA.p.2).1 hc
       | (have h20 : g 20 = reg m .rcx := hA.p.1.1.2.2.1
          rw [h20] at hc
          have := hc.1
          unfold wOf reg at hw hw1 this
          bv_omega))

omit [XHostV] [AllocModel] in
theorem mul2_nat {m : MachineData} (hw : 32 * wOf m < 2 ^ 64) : (reg m .rcx * 2#64).toNat = 2 * wOf m := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 < 2 ^ 64), Nat.mul_comm]
  exact Nat.mod_eq_of_lt (by unfold wOf at hw; omega)

/-- `n % 2 width` in RDX. -/
def I48 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Bk m g d ∧ g 25 = BitVec.ofNat 64 (nOf m % (2 * wOf m))

omit [XHostV] [AllocModel] in
theorem c48_hregs : c48.hregs = [] := by decide +kernel

/-- The 64-bit `DIV`: RDX zero, the divisor `2 width`. -/
theorem div64 (hp : Placed code k) (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 176 (OF m) c42 (Bk m) g st) :
    Eventually (stepX) (fun st => ∃ g, At2H k m 176 (OF m) c48 (I48 m) g st) st := by
  have hH := H2_eval (k := k) hpre c42_heap (g := g) (d := st.data) (by rw [Fixed.rdx hA.fixed])
    (by rw [Fixed.rsi hA.fixed])
  have hw := hpre.wLt
  have hw1 := hpre.w1
  have hdx : (st.data.regs.get (.low .rdx .W64)).toNat = 0 := by
    have := hA.m.getR (r := .low .rdx .W64) (u := .lit 0) (by decide +kernel)
    rw [this]
    rfl
  have h15 : c42.toCut2.S.getR (.low .r15 .W64) = some (.bin .mul .W64 (.var 20) (.lit 2)) := by decide +kernel
  have n3 : g 20 = reg m .rcx := hA.p.1.2.2.1
  have hb : (st.data.regs.get (.low .r15 .W64)).toNat ≠ 0 := by
    have := hA.m.getR (r := .low .r15 .W64) h15
    have e : Sym.eval (c42.envAt k g st.data) (.bin .mul .W64 (.var 20) (.lit 2)) = reg m .rcx * 2#64 := by
      simp only [ev_bin, ev_var, ev_lit, vars_envAt, ap_mul, n3]
    rw [this, e, low_W64, mul2_nat hw]
    try omega
  refine At2H.div hp hA (w := .W64) rfl (r := .r15) (by decide +kernel) div42 hdx hb fun st' hl => ?_
  refine walk_then hp w43 hA.wf (by walk_ret) hl.2.2 hl.1 ?_
  auto_leaves (fail "no return")
    (refine leafToH hA (σ0 := []) (B := c48) (P' := I48 m) (by decide +kernel)
       fun st' hm hc => ⟨fun q hq => ?_, ?_, fun hB => ?_⟩
     · rw [c48_hregs] at hq; cases hq
     · have hN := hA.p.1
       unfold Nm at hN
       obtain ⟨n1, n2, n4, n5, n6, n7⟩ := hN
       refine ⟨bk_leaf hA hm (by decide +kernel) (by simp [OF, allocO])
         (fun q hq b n hb => regSep2 hA hH (by simp [c42_hregs]) hb) hpre.tNw hA.p ?_ ?_, ?_⟩
       · auto_vc
       · unfold Nm
         auto_vc
       · auto_vc
         rw [umod64_eval, n2, n4, mul2_nat hw]
         rfl
     · exact ⟨_, hB⟩)
    (fail "no call") (fail "no trap")

/-- The 32-bit `DIV`: `n` and `2 width` below `2 ^ 32`. -/
theorem div32 (hp : Placed code k) (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 176 (OF m) c47 (I47 m) g st) :
    Eventually (stepX) (fun st => ∃ g, At2H k m 176 (OF m) c48 (I48 m) g st) st := by
  have hH := H2_eval (k := k) hpre c47_heap (g := g) (d := st.data) (by rw [Fixed.rdx hA.fixed])
    (by rw [Fixed.rsi hA.fixed])
  have hw := hpre.wLt
  have hw1 := hpre.w1
  obtain ⟨hBk, hn32, hw32⟩ := hA.p
  have hdx : (st.data.regs.get (.low .rdx .W32)).toNat = 0 := by
    have := hA.m.getR (r := .low .rdx .W32) (u := .lit 0) (by decide +kernel)
    rw [this]
    rfl
  have h15 : c47.toCut2.S.getR (.low .r15 .W32) = some (.bin .mul .W64 (.var 20) (.lit 2)) := by decide +kernel
  have n3 : g 20 = reg m .rcx := hBk.1.2.2.1
  have hb : (st.data.regs.get (.low .r15 .W32)).toNat ≠ 0 := by
    have := hA.m.getR (r := .low .r15 .W32) h15
    have e : Sym.eval (c47.envAt k g st.data) (.bin .mul .W64 (.var 20) (.lit 2)) = reg m .rcx * 2#64 := by
      simp only [ev_bin, ev_var, ev_lit, vars_envAt, ap_mul, n3]
    rw [this, e, toNat_low, mul2_nat hw, show Width.W32.bits = 32 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  refine At2H.div hp hA (w := .W32) rfl (r := .r15) (by decide +kernel) div47 hdx hb fun st' hl => ?_
  refine (leafToH hA (σ0 := []) (B := c48) (P' := I48 m) (S := S48) (cs := []) j48 fun st' hm hc =>
    ⟨fun q hq => ?_, ?_, fun hB => ?_⟩) st' hl
  · rw [c48_hregs] at hq; cases hq
  · have hN := hBk.1
    unfold Nm at hN
    obtain ⟨n1, n2, n4, n5, n6, n7⟩ := hN
    refine ⟨bk_leaf hA hm (by decide +kernel) (by simp [OF, allocO])
      (fun q hq b n hb => regSep2 hA hH (by simp [c47_hregs]) hb) hpre.tNw hBk ?_ ?_, ?_⟩
    · auto_vc
    · unfold Nm
      auto_vc
    · auto_vc
      rw [umod32_eval _ _ (by rw [n2]; unfold nOf reg at hn32; exact hn32)
        (by rw [n4, mul2_nat hw]; exact hw32), n2, n4, mul2_nat hw]
      rfl
  · exact ⟨_, hB⟩

end

end

end X86.Auto.MlF
