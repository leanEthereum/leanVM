module

public import ProverAsm.Bus.X64.LayoutOf.Fn.Contract
import ProverAsm.Heavy

/-!
# Ranges that a function only reads, at places that the memory gives

`AtO.openRo`: an edge to a cut with more fixed regions. They are read only: data memory that the runtime does not hand
out, off the function's stack and off the ranges that it writes. `AtO.start` has such regions only at the argument
registers and at labels.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Extend

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks all_append_iff)
open ProverAsm.Contract.Prove.EntryImage (inRange_base apart_of_disjoint)
open ProverX64V3Clmul.KeccakGkr (scratchRet_iff inRange_num toNat_sub_of_le)

@[expose] public section

/-- The check of an edge from `nb` to `nb'` fixed regions, the new ones read only. -/
def roCk (F nb nb' : Nat) (wr : List Nat) (A B : Cut2) (σs : List (Nat × Sym)) (lim : List (Nat × Nat × Nat)) : Bool :=
  rsOk F nb A && rsOk F nb' B && (A.dirty ++ lim).all (limOk F nb wr A) &&
    (fixOk F nb wr A B fun j ↦ (σs.lookup j).isNone) && decide (nb ≤ nb') && decide (B.rs.length = nb') &&
    (List.range nb').all fun r ↦ if r < nb then decide (r = 0 ∨ r ∈ wr ∨ r ∈ B.ro) else decide (r ∈ B.ro)

end

public section

variable [Host] {z : Pm} {k nb nb' : Nat} {wr : List Nat} {A B : Cut2} {bl bl' : (Nat → BitVec 64) → List Blk}
  {P P' : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
  {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}

/-- **An edge to a cut with more read-only regions.** -/
theorem AtO.openRo (C : z.Ok) (hA : AtO z k nb wr A bl P g st) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 σs A B nb Sy lim = true)
    (hck : roCk z.F nb nb' wr A B σs lim = true)
    (hnew : ∀ r, nb ≤ r → ∀ b n, (B.regions (gOf σs (A.envAt k g st.data)))[r]? = some (b, n) →
      0 < n ∧ NoWrap b n ∧ ∀ a, InRange b n a → (z.m0.dmem.get? a).isSome ∧ ¬ z.Src a ∧ ¬ scratchRet z.m0 z.S a ∧
        ¬ InRegions z.wl a)
    (hH : ∀ σ, HeldO z (bl g) (blks nb A g) (P g) σ st'.data →
      HeldO z (bl' (gOf σs (A.envAt k g st.data))) (blks nb' B (gOf σs (A.envAt k g st.data)))
        (P' (gOf σs (A.envAt k g st.data))) σ st'.data) :
    AtO z k nb' wr B bl' P' (gOf σs (A.envAt k g st.data)) st' := by
  simp only [roCk, Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨⟨⟨⟨⟨hr, hrB⟩, hl⟩, hf⟩, hnn⟩, hlen⟩, hros⟩ := hck
  obtain ⟨-, hll⟩ := all_append_iff.mp hl
  obtain ⟨-, σ, H⟩ := hA.p
  have hw := hok
  simp only [edgeOk2, Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, hw⟩, -⟩, -⟩ := hw
  have H1 := hA.leaf C hr hll hw hm H
  have H' := hH σ H1
  have hg : ∀ j, (σs.lookup j).isNone = true → gOf σs (A.envAt k g st.data) j = g j := fun j h ↦ by
    unfold gOf sv
    rw [Option.isNone_iff_eq_none.mp h]
    rfl
  have hal : B.aliases = [] := by
    simp only [fixOk, Bool.and_eq_true] at hf
    exact List.isEmpty_iff.mp hf.1.1.2
  have hwr := hA.wrOk hr hf hg
  obtain ⟨s1, s2, s3, s4⟩ := C.stack
  have hlt : ∀ {r b n}, (B.regions (gOf σs (A.envAt k g st.data)))[r]? = some (b, n) → r < nb' := fun h ↦
    hlen ▸ regions_lt h
  have hro : ∀ {r}, r < nb' → if r < nb then r = 0 ∨ r ∈ wr ∨ r ∈ B.ro else r ∈ B.ro := fun {r} h ↦ by
    have := List.all_eq_true.mp hros r (List.mem_range.mpr h)
    split at this <;> simp_all
  -- a region that is not read only is the frame or a range of the caller
  have hmine : ∀ {r b n}, r < nb → r ∉ B.ro → (B.regions (gOf σs (A.envAt k g st.data)))[r]? = some (b, n) →
      0 < n ∧ NoWrap b n ∧ ∀ a, InRange b n a → scratchRet z.m0 z.S a ∨ InRegions z.wl a := fun {r b n} h h0 hb ↦ by
    obtain ⟨e, hfx⟩ := hA.fixed_region hr hf hg h
    obtain ⟨p1, p2, -⟩ := hfx b n (e ▸ hb)
    have hx := hro (Nat.lt_of_lt_of_le h hnn)
    rw [ite_eq_left h] at hx
    refine ⟨p1, p2, fun a ha ↦ ?_⟩
    rcases hx with rfl | hx | hx
    · rw [e, hA.reg0 hr] at hb
      cases hb
      refine .inl ?_
      rw [inRange_num s4 (by omega)] at ha
      rw [scratchRet_iff s1 s2]
      omega
    · exact .inr ⟨_, (hwr r hx).2 _ hb, ha⟩
    · exact absurd hx h0
  refine hA.next_out hm hpc hok (fun r hr' b n hb ↦ ?_) (fun q hq ↦ ?_) (hA.fixed_bound hr hf hg)
    (fun a h ↦ ?_) ⟨fun r h ↦ ⟨Nat.lt_of_lt_of_le (hwr r h).1 hnn, (hwr r h).2⟩, σ, H'⟩
  · obtain ⟨p1, p2, p3⟩ := hnew r hr' b n hb
    have hrr : r ∈ B.ro := by
      have := hro (hlt hb)
      rwa [ite_eq_right (by omega)] at this
    refine ⟨fun i hi ↦ H1.kept (p3 _ (inRange_base hi)).2.1, p2, fun r2 b2 n2 hne hb2 h2 ↦ ?_, fun _ i hi h ↦ ?_,
      fun hbn ↦ ?_⟩
    · have h2' : r2 ∉ B.ro := h2.resolve_left fun h ↦ h hrr
      have hr2 : r2 < nb := by
        by_contra hc
        have := hro (hlt hb2)
        rw [ite_eq_right hc] at this
        exact h2' this
      obtain ⟨q1, q2, q3⟩ := hmine hr2 h2' hb2
      exact apart_of_disjoint p2 q2 p1 q1 fun a ha ha2 ↦ (q3 a ha2).elim (p3 a ha).2.2.1 (p3 a ha).2.2.2
    · obtain ⟨-, o2, o3, -⟩ := p3 _ (inRange_base hi)
      refine h.elim o2 fun h ↦ o3 ?_
      rw [inRange_num (toNat_sub_of_le s1) (by omega)] at h
      rw [scratchRet_iff s1 s2]
      omega
    · have := (mem_born hrB (regions_lt hb)).mp hbn
      have := hlt hb
      omega
  · rw [hal] at hq
    cases hq
  · refine h.elim (fun h ↦ ?_) False.elim
    exact (hA.lim_cov hr hl hf hg h).imp_right .inr

end

#guard_axioms AtO.openRo

end ProverAsm.Bus.X64.LayoutOf.Tail.Extend
