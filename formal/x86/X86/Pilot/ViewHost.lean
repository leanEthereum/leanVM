module

public import X86.Pilot.Program
public import X86.Code.Placed
public import X86.Code.F.Stable_parallel_dispatch_b14088d6

/-!
# The view host from the placements

`viewHost`: an `XHost0` whose every contract is a trap (Kraken has no step at its address) or sits at `dispatch`'s
label (`ViewDom`) is a view host, from the placements alone (`viewOk`): only `dispatch`'s first instruction, a push
right after its label, shares that address. A program theorem, stated for every view host, applies there: `memcpyView`
is `X86.Pilot.memcpy` in a host where `ext` takes `dispatch`'s place.
-/

namespace X86.Pilot.ViewHost

open X86.Code

@[expose] public section

/-- Two directives are at different addresses when one of positive size lies between them. -/
theorem addr_ne_of_pos [Host] {j i k : Nat} (hji : j ≤ i) (hik : i < k) {d : Directive}
    (hd : Host.prog[i]? = some d) (hpos : 0 < Host.layout.size d i) : Host.addrOf j ≠ Host.addrOf k := by
  intro e
  have hs : Host.exe.sizeBefore j = Host.exe.sizeBefore k := Host.sizeBefore_eq_of_addrOf_eq e
  have h1 : Host.exe.sizeBefore j ≤ Host.exe.sizeBefore i := Host.exe.sizeBefore_mono hji
  have h2 : Host.exe.sizeBefore (i + 1) ≤ Host.exe.sizeBefore k := Host.exe.sizeBefore_mono hik
  have hc : Host.exe.program[i]? = some { directive := d, size := Host.layout.size d i } := by
    rw [Host.exe_getElem?, hd]
    rfl
  have h3 := Host.exe.sizeBefore_succ hc
  dsimp only at h3
  omega

/-- Every contract of `ext` is a trap (Kraken has no step at its address) or sits at `dispatch`'s label. -/
def ViewDom [XHost0] : Prop :=
  ∀ a c, XHost0.ext a = some c → a = Labels.label exemptL ∨ ∀ m post, ¬ step1 Host.exe ⟨m, a⟩ post

theorem dispatch_label : F.Stable_parallel_dispatch_b14088d6.code[0]? = some (.label exemptL) := by decide +kernel

/-- **A view host's field from the placements.** -/
theorem viewOk [XHost0] (h : Host.prog = X86.Code.prog) (hdom : ViewDom) (j : Nat) (d : Directive)
    (hd : Host.prog[j]? = some d) (hh : Host.prog[j - 1]? = some (.label exemptL) → isPush d = false)
    (hpos : 0 < Host.layout.size d j) : ExtOk (Host.addrOf j) := by
  intro c hc m post hs
  rcases hdom _ c hc with ha | ht
  · have hpl := F.Stable_parallel_dispatch_b14088d6.placed h
    let kd := F.Stable_parallel_dispatch_b14088d6.offset
    have hl : Labels.label exemptL = Host.addrOf (kd + 0) := hpl.label dispatch_label
    obtain ⟨i1, hi1, hpush⟩ : ∃ i1, F.Stable_parallel_dispatch_b14088d6.code[1]? = some (.instr i1) ∧
        isPush (.instr i1) = true := ⟨_, rfl, rfl⟩
    have hp0 : Host.prog[kd + 0]? = some (.label exemptL) := hpl.1.getElem? dispatch_label
    have hp1 : Host.prog[kd + 1]? = some (.instr i1) := hpl.1.getElem? hi1
    have hsucc : Host.addrOf (kd + 1) = Host.addrOf (kd + 0) := by
      rw [Host.addrOf_succ hp0]
      exact Int64.add_zero _
    rw [hl] at ha
    rcases Nat.lt_trichotomy j (kd + 1) with hlt | heq | hgt
    · exact addr_ne_of_pos (Nat.le_refl j) hlt hd hpos (ha.trans hsucc.symm)
    · subst heq
      rw [hp1] at hd
      cases hd
      exact absurd (hh hp0) (by rw [hpush]; decide)
    · exact addr_ne_of_pos (Nat.le_refl (kd + 1)) hgt hp1 (Host.layout.instrSize_pos _) (hsucc.trans ha.symm)
  · exact ht m post hs

/-- **The view host**: an `XHost0` whose contracts are traps but one at `dispatch`'s label. -/
@[instance_reducible]
def viewHost [I : XHost0] (h : Host.prog = X86.Code.prog) (hdom : ViewDom) : XHostV where
  toXHost0 := I
  ext_ok j d hd hh hpos := viewOk h hdom j d hd hh hpos

/-- **`memcpy`'s contract in the view host**: the walk-based program theorem where `ext` may take `dispatch`'s place
(Kraken's step at its label replaced by a contract). -/
theorem memcpyView [XHost0] (h : Host.prog = X86.Code.prog) (hdom : ViewDom) :
    Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post :=
  @X86.Pilot.memcpy (viewHost h hdom) h

end

end X86.Pilot.ViewHost
