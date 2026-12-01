module

public import X86.Auto.ProjNewRet2
public meta import X86.Auto.ProjNewRet2
public meta import X86.Sym

/-!
# `Projection::new` (`New_354f5ef1`): the contract

`spec`: `PreV`/`PostV` at the function's address, from `from_elem`'s contract (registry kept) and `memset`'s and
libc's allocator (`posix_memalign`). The loop is `Sym.loop` on the runs left (ghost 24).
-/

namespace X86.Auto.ProjNew

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot X86.Code.F.New_354f5ef1

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- One turn from the head: to the next head with one run less, or the return. -/
theorem turn (hpl : Placed code k) (hp : PreV m)
    (hmem : Spec (Labels.label "memset") X86.Pilot.Memset.Pre X86.Pilot.Memset.Post)
    {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 96 (allocO m 96 cW ++ J) c5 (InvH m) g st) :
    Eventually (stepX) (fun st2 => Ret m st2 ∨ ∃ g', (g' 24).toNat < (g 24).toNat ∧
      At2H k m 96 (allocO m 96 cW ++ J) c5 (InvH m) g' st2) st := by
  have hC := step5 hp hA
  have e24 : carveG c5 c6 26 runX (c5.envAt k g st.data) 24 = g 24 :=
    (At2H.g'_eq (v := .var 24) (by decide +kernel)).trans (by rw [ev_var]; rfl)
  have hpos := hA.p.2.1
  refine (step6 hpl hp hmem hC).bind fun st7 hA7 => ?_
  have e7 : gCH [] [] [] c6 c7 (relinE [] c6.toCut c7.toCut w6.S0)
      (c6.envAt k (carveG c5 c6 26 runX (c5.envAt k g st.data)) st.data) st7.data 24 =
      carveG c5 c6 26 runX (c5.envAt k g st.data) 24 :=
    (gCH_lin (t := .var 24) (by decide) (by decide) (by decide +kernel)).trans (by rw [ev_var]; rfl)
  refine (step7 hpl hp hA7).mono fun st8 h => h.elim (fun hh => .inr ⟨_, ?_, hh⟩) (fun hr => .inl (retL hp hr))
  rw [edge24, e7, e24]
  have : (g 24 - 1#64).toNat = (g 24).toNat - 1 :=
    BitVec.toNat_sub_of_le (x := g 24) (y := 1#64) (by rw [BitVec.le_def]; show 1 ≤ (g 24).toNat; omega_only [hpos])
  omega_only [this, hpos]

/-- **The contract.** -/
theorem spec (hpl : Placed code k) (hlibc : Alloc.Libc)
    (hfe : Spec (Labels.label X86.Code.F.From_elem_7ea7f35c.sym) FromElemF128.Pre FeRg)
    (hmem : Spec (Labels.label "memset") X86.Pilot.Memset.Pre X86.Pilot.Memset.Post) :
    Spec (Host.addrOf k) PreV PostV := fun m hp =>
  (step1 hpl hp hfe).bind fun _ ⟨_, _, hJ, hA1⟩ =>
  (step2 hpl hlibc hp hJ hA1).bind fun _ h2 =>
  h2.elim
    (fun ⟨_, _, hJ2, hA2⟩ => (step3 hpl hp hJ2 hA2).bind fun _ ⟨J3, _, _, hA3⟩ =>
      (step4 hpl hp hA3).bind fun _ hA4 =>
        Sym.loop (Q := Ret m) (fun n st => ∃ g, n = (g 24).toNat ∧
            At2H k m 96 (allocO m 96 cW ++ J3) c5 (InvH m) g st)
          (fun _ _ ⟨_, hn, hH⟩ => (turn hpl hp hmem hH).mono fun _ h => h.elim .inl fun ⟨g', hlt, hH'⟩ =>
            .inr ⟨_, hn ▸ hlt, g', rfl, hH'⟩) ⟨_, rfl, hA4⟩)
    (fun ⟨_, _, _, hA2⟩ => (step4b hpl hA2).mono fun _ h => ret0 hp h)

end

end

end X86.Auto.ProjNew
