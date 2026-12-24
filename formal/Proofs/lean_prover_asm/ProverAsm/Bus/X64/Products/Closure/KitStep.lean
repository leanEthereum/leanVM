module

public import Elf.X64.Sym.Cfg.At2

/-!
# The closures' kit: a leaf at the next cut, the frame one region

A closure whose cuts share their frame as region 0 (ghost 17: the `F` bytes below the return address
and the return address), dirty in its first `F` bytes (the target's other dirty ranges in regions new
at it, such as a callee's return slot), and whose memory may change
only in `W` (which holds the frame's bytes): `stepF` takes a walk's leaf at the next cut with `Q'`
there, carrying the direction flag and `SameOutside m0 · W`. What is left is the target's new
regions (`Fresh2`), its aliases, bounds and own facts.
-/

namespace ProverAsm.Bus.X64.Products.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- What every cut carries: the direction flag clear, memory as at the entry outside `W`. -/
def BsF (m0 : MachineData) (W : BitVec 64 → Prop) (d : MachineData) : Prop :=
  d.df = false ∧ SameOutside m0.dmem d.dmem W

end

public section
variable [Host] {k F : Nat} {m0 : MachineData} {Out W : BitVec 64 → Prop}

/-- **A leaf at the next cut**: `BsF` carried, given the frame's bytes in `W`. -/
theorem stepF {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : At2 k m0 F Out (fun _ _ => False) A (fun g d => BsF m0 W d ∧ Q g d) g st)
    (hA0 : A.rs[0]? = some (17, F + 8)) (hB0 : B.rs[0]? = some (17, F + 8))
    (hAd : ∀ q ∈ A.dirty, q = (0, 0, F)) (hBd : (0, 0, F) ∈ B.dirty)
    (hW : ∀ a, (rspOf m0 - BitVec.ofNat 64 F).toNat ≤ a.toNat →
      a.toNat < (rspOf m0 - BitVec.ofNat 64 F).toNat + F → W a)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} (hok : edgeOk2 σ A B p Sy [(0, 0, F)] = true)
    (hfr : Fresh2 m0 st'.data Out B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 F Out (fun _ _ => False) B (fun g d => BsF m0 W d ∧ Q' g d) (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨⟨hdf, hmem⟩, -⟩ := hA.p
  have hfix := hA.fixed
  have h18 : σ.all (fun q => decide (18 ≤ q.1)) = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.1.1.1.1.1.1
  have hw : writesWithin Sy [(0, 0, F)] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.2
  have g17 : gOf σ (A.envAt k g st.data) 17 = g 17 := by
    simp only [gOf, fixed_sv h18 (show 17 < 18 by decide)]; rfl
  have r0 : ∀ (c : Cut2) (g : Nat → BitVec 64) (d : MachineData), c.rs[0]? = some (17, F + 8) →
      (c.envAt k g d).regions[0]? = some (g 17, F + 8) := fun c g d h => by
    show (c.regions g)[0]? = _
    rw [Cut.regions_get, h]; rfl
  have fr : ∀ {a}, InLim (A.envAt k g st.data) [(0, 0, F)] a →
      (g 17).toNat ≤ a.toNat ∧ a.toNat < (g 17).toNat + F := fun {a} ⟨q, hq, b, sz, hb, h1, h2⟩ => by
    simp only [List.mem_singleton] at hq
    subst hq
    rw [r0 A g st.data hA0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact ⟨by simpa using h1, h2⟩
  have hmem' : SameOutside m0.dmem st'.data.dmem W := fun a ha => by
    rw [← hmem a ha]
    refine hm.sameOutside_within hA.wf hw a fun h => ha ?_
    obtain ⟨h1, h2⟩ := fr h
    rw [hfix.base_eq] at h1 h2
    exact hW a h1 h2
  refine hA.next_out hm hpc hok hfr hal hbd (fun a h => ?_) ⟨⟨hm.df.trans hdf, hmem'⟩, hQ⟩
  have hfr0 : ∀ {a}, InLim (A.envAt k g st.data) [(0, 0, F)] a →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty a := fun {a} h => by
    obtain ⟨h1, h2⟩ := fr h
    exact ⟨_, hBd, _, _, r0 B _ _ hB0, by rw [g17]; simpa using h1,
      by rw [g17]; exact h2⟩
  rcases h with h | h
  · rcases inLim_append.mp h with h | h
    · obtain ⟨q, hq, rest⟩ := h
      exact .inl (hfr0 ⟨q, by rw [hAd q hq]; exact List.mem_singleton_self _, rest⟩)
    · exact .inl (hfr0 h)
  · exact h.elim

end

end ProverAsm.Bus.X64.Products.Closure
