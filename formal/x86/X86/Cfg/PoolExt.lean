module

public import X86.Cfg.PoolLocalCall
public import X86.Cfg.PoolGhost

/-!
# The pool's external calls on the disciplined machine

`dexec_ext`: at an external entry, `dexec` is the oracle's outcomes, each writing only the caller's bytes and bytes that
were not data memory, with a ghost `ownFrame` allows. `dexec_ext_clean`: the calls that move nothing (the futex and attr
calls), the caller made clean. `futex_frame`, `attr_frame`: those calls write only the caller's stack window and `errno`
(and attr), so only its bytes when they are its own.
-/

namespace X86.Conc

open Std

@[expose] public section

section
variable [Host]

/-- **An external call** on the disciplined machine. -/
theorem dexec_ext {O : Oracle} {σ : CState} {g : Ghost} {i : Nat} {t : Thread} {P : CState × Ghost → Prop}
    (ht : σ.threads i = some t) (hx : O.isExt t.pc) (hex : ∃ σ', O.call t.pc i σ σ')
    (hw : ∀ σ', O.call t.pc i σ σ' → (∀ p, σ'.mem[p]? ≠ σ.mem[p]? → g.own p = .thread i ∨ σ.mem[p]? = none) ∧
      ∃ g', ownFrame σ g g' i ∧ P (σ', g')) :
    dexec O σ g i P := by
  intro t' ht' _
  obtain rfl := Option.some.inj (ht.symm.trans ht')
  exact ⟨fun _ ↦ ⟨hex, hw⟩, fun hn ↦ absurd hx hn, fun hn ↦ absurd hx hn⟩

/-- **An external call that moves nothing**, the caller made clean. -/
theorem dexec_ext_clean {O : Oracle} {σ : CState} {g : Ghost} {i : Nat} {t : Thread} {P : CState × Ghost → Prop}
    (ht : σ.threads i = some t) (hx : O.isExt t.pc) (hex : ∃ σ', O.call t.pc i σ σ')
    (hw : ∀ σ', O.call t.pc i σ σ' → (∀ p, σ'.mem[p]? ≠ σ.mem[p]? → g.own p = .thread i ∨ σ.mem[p]? = none) ∧
      P (σ', moveG g i (fun _ ↦ False) .shared)) :
    dexec O σ g i P :=
  dexec_ext ht hx hex fun σ' hc ↦ ⟨(hw σ' hc).1, _, ownFrame_clean σ g i .shared, (hw σ' hc).2⟩

end

/-- A futex call writes only the caller's stack window and `errno`. -/
theorem futex_frame {stk : Nat} {img : List UInt8} {errno : BitVec 64 → BitVec 64 → Prop} {stack : Nat}
    {ext : Int64 → Option PoolFn} {a : Int64} (ha : ext a = some .syscall) {σ σ' : CState} {i : Nat} {t : Thread}
    (ht : σ.threads i = some t) (hc : (poolOracleR stk img errno stack ext).call a i σ σ') :
    ∀ p, σ'.mem[p]? ≠ σ.mem[p]? → rScratch errno stack t p := by
  obtain ⟨⟨f, t0, hf, ht0, heff⟩, -⟩ := hc
  rw [ha] at hf
  obtain rfl := Option.some.inj hf
  obtain rfl := Option.some.inj (ht0.symm.trans ht)
  intro p hne
  exact Classical.byContradiction fun hn ↦ hne (heff.2.1.2.1 p hn)

/-- An attr call writes only the attr and the caller's stack window and `errno`. -/
theorem attr_frame {stk : Nat} {img : List UInt8} {errno : BitVec 64 → BitVec 64 → Prop} {stack : Nat}
    {ext : Int64 → Option PoolFn} {a : Int64} {f : PoolFn} (ha : ext a = some f)
    (hf : f = .attrInit ∨ f = .attrDestroy ∨ f = .attrSetStack) {σ σ' : CState} {i : Nat} {t : Thread}
    (ht : σ.threads i = some t) (hc : (poolOracleR stk img errno stack ext).call a i σ σ') :
    ∀ p, σ'.mem[p]? ≠ σ.mem[p]? → attrFp errno stack t p := by
  obtain ⟨⟨f0, t0, hf0, ht0, heff⟩, -⟩ := hc
  rw [ha] at hf0
  obtain rfl := Option.some.inj hf0
  obtain rfl := Option.some.inj (ht0.symm.trans ht)
  intro p hne
  refine Classical.byContradiction fun hn ↦ hne ?_
  have hn' : ¬ poolFp (rScratch errno stack) f t0 p := by
    rcases hf with rfl | rfl | rfl <;> exact fun h ↦ hn (h.elim (fun h ↦ .inr (rScratch_sub h)) fun h ↦ .inl h)
  rcases hf with rfl | rfl | rfl
  · exact heff.2.1.2.1 p hn'
  · exact heff.2.1.2.1 p hn'
  · exact heff.2.2.1.2.1 p hn'

end

end X86.Conc
