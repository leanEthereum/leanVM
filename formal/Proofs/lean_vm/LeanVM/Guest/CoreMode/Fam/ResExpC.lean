/-
  LeanVM.Guest.CoreMode.Fam.ResExpC

  The exponents a body pins are so on its returning paths (`valExpB_sound`), and the parameters
  whose bounds every call site carries are so at every honest instance (`expCQ_all`).
-/

module

import LeanVM.Guest.EndExecADyn
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.CoreMode.Fam.ResExp
import LeanVM.Guest.CoreMode.Fam.ResF
public import LeanVM.Guest.CoreMode.Fam.ExpCDefs
import LeanVM.Guest.CoreMode.Gen.ExpCarry
public import LeanVM.Guest.EndExecCoreFn
public import LeanVM.Guest.Data.NameStrings
import Clean.Circuit.Basic
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Exponents a body pins, carried down

`valExpB_sound`: on a returning path whose events hold, a value `valExpB` names is `g^e`,
`lo ≤ e < hi`: a constant of the spine (`spineE_sub`), or a copy of one on the spine of the arm the
top-level `match` takes (`walkArms_arm`). `valExpRB_sound`: the same of `valExpRB`, on a memory of
at most `2^32` words, where a value the spine range checks against a constant is below it
(`rcExpS_sound`, `rcBound_sound`), its product with a constant `g^c` is `c` above it
(`mulRcExpS_sound`), and a product of two values the spine touches through is an address
(`mulTouchExpS_sound`). `expCQ_all`: where every function's call sites carry the listed bounds
(`carryExpB`) and no listed callee is `main`, every honest instance of a listed callee has its
parameter's word `g^e`, `lo ≤ e < hi` (`insts_all`: the caller's path returns, its argument is
pinned there or is a parameter whose bound the caller's instance has, and the callee's parameter is
that argument's word); at the registry of every function's carried bounds (`FnReg.expCarry`, its
whole-program check `Res.expCarry_all`), `expCarryQ_all`, and the exponent facts they give
(`expOk_of_carry`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory

public section

section

variable {rd : Reader} {σ : Val}

theorem constExpS_sound {v : V} {lo hi : ℕ} {sp : List Ev} (hh : ∀ e ∈ sp, e.Holds rd σ)
    (h : CoreMode.constExpS v lo hi sp = true) :
    ∃ e, lo ≤ e ∧ e < hi ∧ σ v = ofK (addressOfIndex e) := by
  unfold CoreMode.constExpS at h
  obtain ⟨y, hy, hc⟩ := List.any_eq_true.mp h
  rcases y with ⟨a⟩ | _ | _ | _
  all_goals try simp at hc
  cases a
  all_goals try (simp at hc; done)
  rename_i d w
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hd, he⟩ := hc
  have hdv : d = v := by simp only [Res.veq, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.2
  subst hdv
  cases hp : Res.powOf1 w with
  | none => rw [hp] at he; simp at he
  | some e =>
    rw [hp] at he
    simp only [Option.any_some, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at he
    have hw : σ d = w := hh _ hy
    exact ⟨e, he.1, he.2, by rw [hw, powOf1_sound hp]⟩

theorem copyExpS_sound {v : V} {lo hi : ℕ} {sp : List Ev} (hh : ∀ e ∈ sp, e.Holds rd σ)
    (h : CoreMode.copyExpS v lo hi sp = true) :
    ∃ e, lo ≤ e ∧ e < hi ∧ σ v = ofK (addressOfIndex e) := by
  unfold CoreMode.copyExpS at h
  obtain ⟨y, hy, hc⟩ := List.any_eq_true.mp h
  rcases y with ⟨a⟩ | _ | _ | _
  all_goals try simp at hc
  cases a
  all_goals try (simp at hc; done)
  rename_i d s
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hd, hs⟩ := hc
  have hdv : d = v := by simp only [Res.veq, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.2
  subst hdv
  have hw : σ d = σ s := hh _ hy
  obtain ⟨e, h1, h2, h3⟩ := constExpS_sound hh hs
  exact ⟨e, h1, h2, hw.trans h3⟩

/-- **A value every arm of a top-level `match` copies from a constant** is that arm's constant, on a
returning path whose events hold. -/
theorem armExpB_sound {v : V} {lo hi : ℕ} : ∀ {ss : List Stmt} {es : List Ev} {vs : List V},
    walk σ ss = .ret es vs → (∀ e ∈ es, e.Holds rd σ) → CoreMode.armExpB v lo hi ss = true →
      ∃ e, lo ≤ e ∧ e < hi ∧ σ v = ofK (addressOfIndex e)
  | [], _, _, _, _, hv => by simp [CoreMode.armExpB] at hv
  | s :: ss, es, vs, hw, hh, hv => by
    unfold CoreMode.armExpB at hv
    rw [walk] at hw
    rcases Bool.or_eq_true_iff.mp hv with hv | hv
    · rcases s with _ | _ | ⟨x, _ | ⟨a, as⟩⟩ | _ | _ | _ | _
      all_goals try (simp at hv; done)
      simp only at hv
      rw [List.all_eq_true] at hv
      have hst : walk1 σ (.match_ x (a :: as)) ≠ .stuck := by
        intro h0; rw [h0] at hw; simp [Out.seq] at hw
      simp only [walk1] at hst hw
      obtain ⟨i, hi, -, harm⟩ := walkArms_arm (a :: as) 0 hst
      have hsub := seq_ret_sub hw
      rw [harm] at hst hsub
      have hin : ∀ y ∈ spineE (a :: as)[i], y ∈ es := fun y hy ↦ hsub y (spineE_sub _ hst y hy)
      exact copyExpS_sound (fun e he ↦ hh e (hin e he)) (hv _ (List.getElem_mem hi))
    · rw [Bool.and_eq_true] at hv
      obtain ⟨es1, es2, -, hw2, rfl⟩ := seq_ret_next hv.1 hw
      exact armExpB_sound hw2 (fun e he ↦ hh e (List.mem_append_right _ he)) hv.2

/-- **A value a body pins** (`valExpB`) is `g^e`, `lo ≤ e < hi`, on a returning path whose events
hold. -/
theorem valExpB_sound {body : List Stmt} {v : V} {lo hi : ℕ} {es : List Ev} {vs : List V}
    (hw : walk σ body = .ret es vs) (hh : ∀ e ∈ es, e.Holds rd σ)
    (h : CoreMode.valExpB body v lo hi = true) :
    ∃ e, lo ≤ e ∧ e < hi ∧ σ v = ofK (addressOfIndex e) := by
  unfold CoreMode.valExpB at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have hst : walk σ body ≠ .stuck := by rw [hw]; simp
    refine constExpS_sound (fun e he ↦ hh e ?_) h
    have := spineE_sub body hst e he
    rwa [hw] at this
  · exact armExpB_sound hw hh h

/-- **A value a spine range checks against a constant** (`rcExpS`) is `g^e`, `e < hi`, on a memory
of at most `2^32` words. -/
theorem rcExpS_sound {μ : ℕ} (hμ : μ ≤ 32) (Lm : MemoryImage μ) {v : V} {lo hi : ℕ} {sp : List Ev}
    (hh : ∀ e ∈ sp, e.Holds Lm.read σ) (h : CoreMode.rcExpS v lo hi sp = true) :
    ∃ e, lo ≤ e ∧ e < hi ∧ σ v = ofK (addressOfIndex e) := by
  unfold CoreMode.rcExpS at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hlo, h⟩ := h
  have hlo : lo = 0 := Nat.eq_of_beq_eq_true hlo
  obtain ⟨y, hy, hc⟩ := List.any_eq_true.mp h
  rcases y with ⟨a⟩ | _ | _ | _
  all_goals simp at hc
  cases a
  all_goals try (simp at hc; done)
  rename_i x y t1 t2 k
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hx, hk⟩ := hc
  have hxv : x = v := by simp only [Res.veq, Bool.and_eq_true, decide_eq_true_eq] at hx; exact hx.2
  subst hxv
  obtain ⟨z, hz, hc⟩ := List.any_eq_true.mp hk
  rcases z with ⟨b⟩ | _ | _ | _
  all_goals try simp at hc
  cases b
  all_goals try (simp at hc; done)
  rename_i d w
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hd, he⟩ := hc
  have hdk : d = k := by simp only [Res.veq, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.2
  subst hdk
  cases hp : Res.powOf w with
  | none => rw [hp] at he; simp at he
  | some e =>
    rw [hp] at he
    simp only [Option.any_some, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at he
    -- the two atoms alone give `rcBound`
    have hN : Res.rcBound [.const d w, .rangeCheck x y t1 t2 d] x = some (e + 1) := by
      simp [Res.rcBound, Res.constOf, hp]; omega
    obtain ⟨e', he', hσ⟩ := rcBound_sound hμ Lm (σ := σ) (fun a ha ↦ by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hh _ hz
      · obtain rfl := List.mem_singleton.mp ha
        exact hh _ hy) hN
    exact ⟨e', by omega, by omega, by rw [hσ, Value.gen_pow_eq_ofK]⟩

/-- A constant `g^c`, `lo ≤ c`, times a value the spine range checks below `g^(hi - c)`. -/
theorem mulExp_of {μ : ℕ} (hμ : μ ≤ 32) (Lm : MemoryImage μ) {x k : V} {w : E} {lo hi : ℕ}
    {sp : List Ev}
    (hh : ∀ e ∈ sp, e.Holds Lm.read σ) (hk : σ k = w)
    (h : ((Res.powOf1 w).any fun c ↦
        Nat.ble lo c && CoreMode.rcExpS x 0 (Nat.sub hi c) sp) = true) :
    ∃ e, lo ≤ e ∧ e < hi ∧ σ x * σ k = ofK (addressOfIndex e) := by
  cases hp : Res.powOf1 w with
  | none => rw [hp] at h; simp at h
  | some c =>
    rw [hp] at h
    simp only [Option.any_some, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨e, -, he, hx⟩ := rcExpS_sound hμ Lm hh h.2
    have hc : w = ofK (addressOfIndex c) := powOf1_sound hp
    have he' : e < hi - c := he
    refine ⟨e + c, by omega, by omega, ?_⟩
    rw [hx, hk, hc, ← Value.gen_pow_eq_ofK, ← Value.gen_pow_eq_ofK, ← Value.gen_pow_eq_ofK, pow_add]

/-- **A product of a constant and a range-checked value** (`mulRcExpS`) is `g^e`, `lo ≤ e < hi`, on
a memory of at most `2^32` words. -/
theorem mulRcExpS_sound {μ : ℕ} (hμ : μ ≤ 32) (Lm : MemoryImage μ) {v : V} {lo hi : ℕ}
    {sp : List Ev} (hh : ∀ e ∈ sp, e.Holds Lm.read σ) (h : CoreMode.mulRcExpS v lo hi sp = true) :
    ∃ e, lo ≤ e ∧ e < hi ∧ σ v = ofK (addressOfIndex e) := by
  unfold CoreMode.mulRcExpS at h
  obtain ⟨y, hy, hc⟩ := List.any_eq_true.mp h
  rcases y with ⟨a⟩ | _ | _ | _
  all_goals simp at hc
  cases a
  all_goals try (simp at hc; done)
  rename_i d a b
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hd, hk⟩ := hc
  have hdv : d = v := by simp only [Res.veq, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.2
  subst hdv
  have hm : σ d = σ a * σ b := hh _ hy
  obtain ⟨z, hz, hc⟩ := List.any_eq_true.mp hk
  rcases z with ⟨c⟩ | _ | _ | _
  all_goals try simp at hc
  cases c
  all_goals try (simp at hc; done)
  rename_i k w
  have hkw : σ k = w := hh _ hz
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with ⟨hkb, hc⟩ | ⟨hka, hc⟩
  · have hkb : k = b := by
      simp only [Res.veq, Bool.and_eq_true, decide_eq_true_eq] at hkb; exact hkb.2
    subst hkb
    rw [hm]
    exact mulExp_of hμ Lm hh hkw hc
  · have hka : k = a := by
      simp only [Res.veq, Bool.and_eq_true, decide_eq_true_eq] at hka; exact hka.2
    subst hka
    rw [hm, mul_comm]
    exact mulExp_of hμ Lm hh hkw hc

theorem touchedS_sound {μ : ℕ} (hμ : μ ≤ 32) (Lm : MemoryImage μ) {v : V} {sp : List Ev}
    (hh : ∀ e ∈ sp, e.Holds Lm.read σ) (h : CoreMode.touchedS v sp = true) :
    ∃ e < 2 ^ 32, σ v = ofK (addressOfIndex e) := by
  unfold CoreMode.touchedS at h
  obtain ⟨y, hy, hc⟩ := List.any_eq_true.mp h
  rcases y with ⟨a⟩ | _ | _ | _
  all_goals try simp at hc
  cases a
  all_goals try (simp at hc; done)
  rename_i t p
  obtain rfl : p = v := by simp only [Res.veq, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
  obtain ⟨hx, hr⟩ : LoadHolds Lm.read (σ p) 0 (σ t) := hh _ hy
  rw [addressOfIndex, pow_zero, mul_one] at hr
  obtain ⟨i, hi, -⟩ := (read_some_iff (by omega) Lm _ _).mp hr
  exact ⟨i, lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by decide) hμ), by rw [eq_ofK_limb hx, hi]⟩

/-- **A product of two values a spine touches through** (`mulTouchExpS`) is `g^e`, `e < hi`, on a
memory of at most `2^32` words. -/
theorem mulTouchExpS_sound {μ : ℕ} (hμ : μ ≤ 32) (Lm : MemoryImage μ) {v : V} {lo hi : ℕ}
    {sp : List Ev} (hh : ∀ e ∈ sp, e.Holds Lm.read σ)
    (h : CoreMode.mulTouchExpS v lo hi sp = true) :
    ∃ e, lo ≤ e ∧ e < hi ∧ σ v = ofK (addressOfIndex e) := by
  unfold CoreMode.mulTouchExpS at h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨rfl, hhi⟩, h⟩ := h
  obtain ⟨y, hy, hc⟩ := List.any_eq_true.mp h
  rcases y with ⟨a⟩ | _ | _ | _
  all_goals try simp at hc
  cases a
  all_goals try (simp at hc; done)
  rename_i d a b
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hd, ha⟩, hb⟩ := hc
  obtain rfl : d = v := by simp only [Res.veq, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.2
  obtain ⟨x, hx, hxa⟩ := touchedS_sound hμ Lm hh ha
  obtain ⟨z, hz, hzb⟩ := touchedS_sound hμ Lm hh hb
  have hw : σ d = σ a * σ b := hh _ hy
  exact ⟨x + z, Nat.zero_le _, by omega, by
    rw [hw, hxa, hzb, ← Value.gen_pow_eq_ofK, ← Value.gen_pow_eq_ofK, ← Value.gen_pow_eq_ofK, pow_add]⟩

/-- **A product of a spine** (`mulExpS`) is `g^e`, `lo ≤ e < hi`, on a memory of at most `2^32`
words. -/
theorem mulExpS_sound {μ : ℕ} (hμ : μ ≤ 32) (Lm : MemoryImage μ) {v : V} {lo hi : ℕ} {sp : List Ev}
    (hh : ∀ e ∈ sp, e.Holds Lm.read σ) (h : CoreMode.mulExpS v lo hi sp = true) :
    ∃ e, lo ≤ e ∧ e < hi ∧ σ v = ofK (addressOfIndex e) := by
  unfold CoreMode.mulExpS at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact mulRcExpS_sound hμ Lm hh h
  · exact mulTouchExpS_sound hμ Lm hh h

/-- **A value a body pins** (`valExpRB`) is `g^e`, `lo ≤ e < hi`, on a returning path whose events
hold on a memory of at most `2^32` words. -/
theorem valExpRB_sound {μ : ℕ} (hμ : μ ≤ 32) (Lm : MemoryImage μ) {body : List Stmt} {v : V}
    {lo hi : ℕ} {es : List Ev} {vs : List V} (hw : walk σ body = .ret es vs)
    (hh : ∀ e ∈ es, e.Holds Lm.read σ) (h : CoreMode.valExpRB body v lo hi = true) :
    ∃ e, lo ≤ e ∧ e < hi ∧ σ v = ofK (addressOfIndex e) := by
  unfold CoreMode.valExpRB at h
  have hst : walk σ body ≠ .stuck := by rw [hw]; simp
  have hsp : ∀ e ∈ spineE body, e.Holds Lm.read σ := fun e he ↦ hh e (by
    have := spineE_sub body hst e he
    rwa [hw] at this)
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact valExpB_sound hw hh h
  · exact rcExpS_sound hμ Lm hsp h
  · exact mulExpS_sound hμ Lm hsp h

end

/-- **What a listed callee's honest instance gets**: each listed parameter's word `g^e`,
`lo ≤ e < hi`. -/
@[expose] def ExpCQ (L : List (FnId × ℕ × ℕ × ℕ)) (J : Inst) : Prop :=
  ∀ c ∈ L, ∀ σ bufs kids, J.t = .node c.1 σ bufs kids → ∀ fn, coreProgram.find? c.1 = some fn → ∀ v,
    fn.params[c.2.1]? = some v → ∃ e, c.2.2.1 ≤ e ∧ e < c.2.2.2 ∧ σ v = ofK (addressOfIndex e)

section

variable {r : PRef}

/-- **`ExpCQ` passes down a call**: the caller's call site carries the bound (`carryExpB`), its argument pinned on its
returning path (`valExpRB_sound`) or a parameter of the caller's, bounded by the caller's `ExpCQ`, the callee's parameter
that argument's word. -/
theorem expCQ_step (hr : r.Ok) {L : List (FnId × ℕ × ℕ × ℕ)} (hall : ∀ fn ∈ coreProgram, CoreMode.carryExpB L fn = true) :
    Res.KidStep coreProgram r.img.read r.H (honestInsts coreProgram r.fs r.H r.hdr r.T) (ExpCQ L) := by
  intro I hI fI σI bufsI kidsI hIt fnI hfI es vs hw hh i c J hci hJS hk _ _ hname hval hph hQ
    cc hcc σ bufs kids hJt fn hf v hv
  have hct : c.taken = true := by
    cases h : c.taken
    · obtain ⟨g', σ', h'⟩ := hph h
      rw [hJt] at h'; cases h'
    · rfl
  have hJv := hval hct
  rw [hJt] at hJv
  obtain ⟨fn', hfn', hpar, -⟩ := hJv
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hfn')
  have hcf : c.f = cc.1 := by rw [← hname, hJt]; rfl
  have hc : c ∈ calls es := List.mem_of_getElem? hci
  have h0 := hall fnI (List.mem_of_find?_eq_some hfI)
  unfold CoreMode.carryExpB at h0
  have hs := Res.calls_sites h0 hw c hc
  simp only [hcf] at hs
  have hs2 := List.all_eq_true.mp hs cc hcc
  simp only [bne_self_eq_false, Bool.false_or] at hs2
  have hpv := congrArg (·[cc.2.1]?) hpar
  simp only [List.getElem?_map, hv, Option.map_some] at hpv
  cases ha : c.args[cc.2.1]? with
  | none => rw [ha] at hpv; cases hpv
  | some a =>
    rw [ha] at hs2 hpv
    simp only [Option.map_some, Option.some.injEq] at hpv
    rcases Bool.or_eq_true_iff.mp hs2 with hs2 | hs2
    · have hκ : r.κ ≤ 28 := hr.log28
      obtain ⟨e, h1, h2, h3⟩ := valExpRB_sound (by omega) r.img hw hh hs2
      exact ⟨e, h1, h2, by rw [hpv, h3]⟩
    · -- the caller's own parameter, its bound carried to it
      obtain ⟨c', hc', hb⟩ := List.any_eq_true.mp hs2
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.ble_eq] at hb
      obtain ⟨⟨⟨hn, hp⟩, hlo⟩, hhi⟩ := hb
      have hnm : fnI.id = fI := by simpa using List.find?_some hfI
      obtain ⟨e, h1, h2, h3⟩ :=
          hQ c' hc' σI bufsI kidsI (by rw [hIt, hn, hnm]) fnI (by rw [hn, hnm]; exact hfI) a hp
      exact ⟨e, by omega, by omega, by rw [hpv, h3]⟩

/-- **`ExpCQ` at every honest instance**, every function's call sites carrying the listed bounds and
no listed callee `main`. -/
theorem expCQ_all (hr : r.Ok) {L : List (FnId × ℕ × ℕ × ℕ)}
    (hall : ∀ fn ∈ coreProgram, CoreMode.carryExpB L fn = true) (hmain : ∀ c ∈ L, c.1 ≠ fn_idx% «main») :
    ∀ J ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, ExpCQ L J := by
  refine insts_all hr (expCQ_step hr hall) fun J hm ↦ ?_
  intro cc hcc σ bufs kids hJt
  exact absurd (hm _ _ _ _ hJt) (hmain cc hcc)

set_option maxRecDepth 4000 in
/-- **The registry's carried bounds at every honest instance.** -/
theorem expCarryQ_all (hr : r.Ok) : ∀ J ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, ExpCQ CoreMode.FnReg.expCarry J :=
  expCQ_all hr Res.expCarry_all (by decide)

end

/-- **A carried bound's exponent fact**: its upper bound. -/
theorem expOk_of_carry {c : FnId × ℕ × ℕ × ℕ} (hc : c ∈ CoreMode.FnReg.expCarry) :
    ExpOk (c.1, c.2.1, none, c.2.2.2) := by
  intro r hr J hJ σ bufs kids hJt fn hf v hv
  obtain ⟨e, -, he, hσ⟩ := expCarryQ_all hr J hJ c hc σ bufs kids hJt fn hf v hv
  exact ⟨e, he, by rw [hσ, Value.gen_pow_eq_ofK]⟩

end

end LeanVM.Guest.EndExec
