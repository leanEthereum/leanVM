module

public import Elf.X64.Sym.Cfg.At2

/-!
# No new data memory: the entry's unmapped bytes stay unmapped

`At2`'s frame lets memory differ from the entry's where the entry had no data memory (`Unm`), for a
callee that may map memory (an allocator). A function whose contract keeps every byte outside what it
writes, unmapped bytes included, carries `NoNew m0 d`: every byte the entry did not map is still
unmapped. Its facts at each cut can hold it, and it removes `Unm` from the frame at the exit.

- `NoNew.of_match`: a walk keeps it (it writes only in its regions, which are data memory);
- `NoNew.of_sameOutside`: a callee keeps it when what it changes was data memory;
- `NoNew.of_regions`: so does a run that changes only bytes of an environment's regions;
- `SameOutside.drop_unm`: with it, `Unm` leaves a frame;
- `At2.of_and`, `At2.and_fact`: a cut's facts `P ∧ Q` split and joined, for a callee's step that
  proves `NoNew` with the facts and for a table of cuts whose facts carry it.
-/

namespace NativeRustcX64.Sym.Cfg

@[expose] public section

/-- Every byte the entry `m0` did not map is unmapped in `d`. -/
def NoNew (m0 d : MachineData) : Prop := ∀ a, Unm m0 a → d.dmem.get? a = none

theorem NoNew.refl (m0 : MachineData) : NoNew m0 m0 := fun _ h => Option.isNone_iff_eq_none.mp h

/-- A change of memory only where `d` had data memory keeps `NoNew`. -/
theorem NoNew.of_sameOutside {m0 d d' : MachineData} {R : BitVec 64 → Prop} (h : NoNew m0 d)
    (hs : SameOutside d.dmem d'.dmem R) (hR : ∀ a, R a → (d.dmem.get? a).isSome) : NoNew m0 d' :=
  fun a ha => by
    have h0 := h a ha
    have hno : ¬R a := fun hr => by
      have := hR a hr
      rw [h0] at this
      exact absurd this (by decide)
    rw [hs a hno, h0]

section
variable [Kraken.Labels]

/-- **A walk keeps `NoNew`**: outside its regions, which are data memory of `d`, memory is `d`'s. -/
theorem NoNew.of_match {m0 d m : MachineData} {env : Env} {S : SState} (h : NoNew m0 d)
    (hwf : env.WFRo) (hmem : env.mem0 = d.dmem) (hm : Match env S m) : NoNew m0 m := fun a ha => by
  have h0 := h a ha
  rw [hm.outside a fun r b n hr ⟨h1, h2⟩ => ?_, hmem, h0]
  have hmap := hwf.mapped r b n hr (a.toNat - b.toNat) (by omega)
  rw [← Env.addr_in_ro hwf hr h1, hmem, h0] at hmap
  exact absurd hmap (by decide)

omit [Kraken.Labels] in
/-- **A change inside `env`'s regions keeps `NoNew`**: they are data memory of `d`. -/
theorem NoNew.of_regions {m0 d d' : MachineData} {env : Env} (h : NoNew m0 d) (hwf : env.WFRo)
    (hmem : env.mem0 = d.dmem) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ a, R a → ∃ (r : Nat) (b : BitVec 64) (sz : Nat), env.regions[r]? = some (b, sz) ∧
      b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + sz) : NoNew m0 d' :=
  h.of_sameOutside hs fun a ha => by
    obtain ⟨r, b, sz, hr, h1, h2⟩ := hR a ha
    have hmap := hwf.mapped r b sz hr (a.toNat - b.toNat) (by omega)
    rwa [← Env.addr_in_ro hwf hr h1, hmem] at hmap

end

/-- A cut's facts that are a conjunction, split: a callee's step (`At2.call`) proves `NoNew` with the
cut's facts. -/
theorem At2.of_and [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {rel : Option (BitVec 64 → Prop)} (h : At2 k m0 fsz Out H A (fun g d => P g d ∧ Q g d) g st rel) :
    At2 k m0 fsz Out H A P g st rel ∧ Q g st.data :=
  ⟨⟨h.pc, h.fixed, h.wf, h.m, h.kept, h.frame, h.outer, h.born, h.p.1⟩, h.p.2⟩

/-- A fact joined to a cut's facts: the facts of a table of cuts (`Cfg.spec2`) with `NoNew`. -/
theorem At2.and_fact [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {rel : Option (BitVec 64 → Prop)} (h : At2 k m0 fsz Out H A P g st rel) (hq : Q g st.data) :
    At2 k m0 fsz Out H A (fun g d => P g d ∧ Q g d) g st rel :=
  ⟨h.pc, h.fixed, h.wf, h.m, h.kept, h.frame, h.outer, h.born, h.p, hq⟩

/-- **`Unm` leaves a frame** when the bytes the entry did not map are still unmapped: a frame `R`
within `R'` but for `Unm` is a frame `R'`. -/
theorem SameOutside.drop_unm {m0 d : MachineData} {R R' : BitVec 64 → Prop}
    (hs : SameOutside m0.dmem d.dmem R) (hR : ∀ a, R a → R' a ∨ Unm m0 a) (h : NoNew m0 d) :
    SameOutside m0.dmem d.dmem R' := fun a ha => by
  by_cases hu : Unm m0 a
  · rw [h a hu, Option.isNone_iff_eq_none.mp hu]
  · exact hs a fun h' => (hR a h').elim ha hu

end

end NativeRustcX64.Sym.Cfg
