module

public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Exec
public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Run
public import ProverX64V3Clmul.Field.Powers

/-!
# `slot_weights`' entry

`at_entry`: the caller's state at `slot_weights`' address, with `SwPre`, is at the entry cut
`entryC`, its outer memory `Out` (the runtime's, the callees' stack, `D`).

- `Labs`: the label regions' bases, ghosts `18` to `20`.
- `Area.not_out`, `got_not_out`, `frame_not_out`: the precondition's ranges, the GOT slots and the
  frame are no outer memory.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverAsm.Model.KeccakGkr (Shape)
open ProverX64V3Clmul.Mle.FillTab (Disp)
open LeanVM.Protocol.Verifier
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi get?_of_wordAt apart_of_notIn)

set_option Elab.async false

@[expose] public section

/-- The label regions' bases: `malloc`'s and `free`'s GOT slots, the reduction table. -/
structure Labs [Kraken.Labels] (g : Nat → BitVec 64) : Prop where
  malloc : g 18 = gotAddr "malloc"
  free : g 19 = gotAddr "free"
  table : g 20 = addrOf tableLabel

/-- No heap before the allocation. -/
def NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- At the entry: the labels, the direction flag, memory as at the entry outside the frame. -/
def PE [Kraken.Labels] (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Labs g ∧ d.df = false ∧ SameOutside m0.dmem d.dmem (Fr m0)

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 frameBytes labs

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState}
  {Sc : Nat} {X : Disp} {lines : Nat → BitVec 64 × Nat} {D : BitVec 64 → Prop} {sh : Shape}
  {c : KeccakClaim} {pp wp : BitVec 64} {first count : Nat} {m0 : MachineData}

theorem g0_labs : Labs (g0 m0) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (show entryG _ _ _ _ = _; unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl)

/-- The stack the call gives, as numbers. -/
theorem stack_toNat (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0) :
    (rspOf m0 - BitVec.ofNat 64 (S + frameBytes)).toNat = (rspOf m0).toNat - (S + frameBytes) :=
  toNat_sub_of_le hpre.rt.1.1

/-- **A range of the precondition is no outer memory.** -/
theorem Area.not_out (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    {a : BitVec 64} {n : Nat}
    (h : Area S σ D m0 a n) {i : Nat} (hi : i < n) : ¬ Out S σ D m0 (a + BitVec.ofNat 64 i) := by
  rintro (h' | h' | h')
  · exact (h.2.2.2.2 i hi).1 h'
  · have hst := h.2.2.1
    have hnw := h.2.1
    have hT := hpre.rt.1.1
    have htop := hpre.rt.1.2.1
    unfold Apart at hst
    unfold NoWrap at hnw
    rw [stack_toNat hpre] at hst
    rw [inRange_num (stack_toNat hpre) (by omega), toNat_add_of_lt (by omega)] at h'
    omega
  · exact (h.2.2.2.2 i hi).2 h'

/-- **A GOT slot is no outer memory.** -/
theorem got_not_out (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0) {l : Label}
    (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) : ¬ Out S σ D m0 (gotAddr l + BitVec.ofNat 64 i) := by
  rintro (h' | h' | h')
  · exact (hpre.rt.2.2.2.2.1.1 l hl).2.2 i hi h'
  · refine hpre.rt.2.2.2.2.2 l hl i hi ?_
    have hT := hpre.rt.1.1
    have htop := hpre.rt.1.2.1
    rw [inRange_num (stack_toNat hpre) (by omega)] at h'
    rw [scratchRet_iff hT htop]
    omega
  · exact hpre.dNotGot l hl i hi h'

/-- **The frame is no outer memory.** -/
theorem frame_not_out (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0) {p : BitVec 64}
    (hp : InRange (rspOf m0 - BitVec.ofNat 64 frameBytes) (frameBytes + 8) p) :
    ¬ Out S σ D m0 p := by
  have hT := hpre.rt.1.1
  have htop := hpre.rt.1.2.1
  have hsr : scratchRet m0 (S + frameBytes) p := by
    rw [inRange_num (toNat_sub_of_le (by unfold frameBytes at *; omega)) (by unfold frameBytes at *; omega)] at hp
    rw [scratchRet_iff hT htop]
    unfold frameBytes at *
    omega
  rintro (h' | h' | h')
  · exact hpre.rt.2.2.2.1 p hsr h'
  · rw [inRange_num (stack_toNat hpre) (by omega)] at h'
    rw [inRange_num (toNat_sub_of_le (by unfold frameBytes at *; omega)) (by unfold frameBytes at *; omega)] at hp
    unfold frameBytes at *
    omega
  · exact hpre.dNotStack p h' hsr

omit [Kraken.Labels] in
/-- `G_SPILL`'s two words. -/
theorem spillWord_eq :
    ProverX64V3Clmul.Mle.EqEval.spillWord = gSpillLo + 2 ^ 64 * gSpillHi := by
  decide

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState}
  {Sc : Nat} {X : Disp} {lines : Nat → BitVec 64 × Nat} {D : BitVec 64 → Prop} {sh : Shape}
  {c : KeccakClaim} {pp wp : BitVec 64} {first count : Nat} {m0 : MachineData}

theorem g0_low {j : Nat} (hj : j < 18) : g0 m0 j = fixedG m0 frameBytes j := entryG_low hj

/-- **The entry**: the caller's state at `slot_weights`' address is at the entry cut. -/
theorem at_entry (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0) :
    At2 k m0 frameBytes (Out S σ D m0) NoH entryC (PE m0) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  have hlab : Labs (g0 m0) := g0_labs
  obtain ⟨F, hF⟩ : ∃ F, F = rspOf m0 - BitVec.ofNat 64 frameBytes := ⟨_, rfl⟩
  have hfb : g0 m0 17 = F := by rw [g0_low (by decide), hF]; rfl
  have hdi : g0 m0 Reg64.rdi.idx = reg m0 .rdi :=
    (g0_low (by decide)).trans (fixedG_reg m0 frameBytes .rdi)
  have hci : g0 m0 Reg64.rcx.idx = reg m0 .rcx :=
    (g0_low (by decide)).trans (fixedG_reg m0 frameBytes .rcx)
  have hreg : (entryC.envAt k (g0 m0) m0).regions = [(F, 136), (reg m0 .rdi, 24),
      (reg m0 .rcx, 48), (gotAddr "malloc", 8), (gotAddr "free", 8), (addrOf tableLabel, 16)] := by
    show (entryC.toCut.regions (g0 m0)) = _
    simp only [Cut.regions, entryC, Cut2.entry, Cut.entry, labs, gotLabs, List.map, List.mapIdx_cons,
      List.mapIdx_nil, List.cons_append, List.nil_append, List.map_cons]
    rw [hfb, hdi, hci, hlab.malloc, hlab.free, hlab.table]
  have hT := hpre.rt.1.1
  have htop := hpre.rt.1.2.1
  have hrl := (rspOf m0).isLt
  have hFN : F.toNat = (rspOf m0).toNat - frameBytes := by
    rw [hF]; exact toNat_sub_of_le (by unfold frameBytes at *; omega)
  have hW := stack_toNat hpre
  have hFnw : NoWrap F 136 := by unfold NoWrap frameBytes at *; omega
  have hm : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hf : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgs := hpre.rt.2.2.2.2.1
  -- A GOT slot is apart from the frame (off the stack) and from `out`.
  have hfg : ∀ l ∈ runtimeSyms, Apart F 136 (gotAddr l) 8 := fun l hl ↦
    apart_of_notIn (by decide) (by decide) hFnw fun i hi hin ↦
      hpre.rt.2.2.2.2.2 l hl i hi (by
        rw [Sym.inRange_iff hFnw] at hin
        rw [scratchRet_iff hT htop]
        unfold frameBytes at *
        omega)
  have hog : ∀ l ∈ runtimeSyms, Apart (reg m0 .rdi) 24 (gotAddr l) 8 := fun l hl ↦
    apart_of_notIn (by decide) (by decide) hpre.out.2.1 (hpre.out.2.2.2.1 l hl)
  have hb3 : (entryC.envAt k (g0 m0) m0).base 3 = gotAddr "malloc" := by simp [Env.base, hreg]
  have hb4 : (entryC.envAt k (g0 m0) m0).base 4 = gotAddr "free" := by simp [Env.base, hreg]
  have hb5 : (entryC.envAt k (g0 m0) m0).base 5 = addrOf tableLabel := by simp [Env.base, hreg]
  have hap := hpre.apart
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hap
  obtain ⟨⟨hoc, -, -, hot⟩, -⟩ := hap
  have hc0 := hpre.claimA.2.2.1
  have ho0 := hpre.out.2.2.1
  have ht0 := hpre.tableA.2.2.1
  refine At2.entry2 (Env.wf_of_ro ?_ fun r r' b b' n n' hro hne h h' ↦ ?_) (fun w hw i hi ↦ ?_)
    (fun r b n hb i hi ↦ ?_) ⟨hlab, hpre.df, SameOutside.refl _ _⟩
  · show AllOf _ (entryC.envAt k (g0 m0) m0).regions
    rw [hreg]
    refine ⟨⟨?_, hFnw⟩, ⟨hpre.out.1, hpre.out.2.1⟩, ⟨hpre.claimA.1, hpre.claimA.2.1⟩,
      ⟨fun i hi ↦ (hgs.1 "malloc" hm).1.1 i hi, (hgs.1 "malloc" hm).2.1⟩,
      ⟨fun i hi ↦ (hgs.1 "free" hf).1.1 i hi, (hgs.1 "free" hf).2.1⟩,
      ⟨hpre.tableA.1, hpre.tableA.2.1⟩, trivial⟩
    rw [hF]
    exact (StackOk.mono hpre.rt.1 (by unfold frameBytes; omega)).2.2
  · -- The writable regions, the frame and `out`, are apart from every other.
    change (entryC.envAt k (g0 m0) m0).regions[r]? = some (b, n) at h
    change (entryC.envAt k (g0 m0) m0).regions[r']? = some (b', n') at h'
    rw [hreg] at h h'
    have hro' : r ∉ [2, 3, 4, 5] := hro
    have hfg1 := hfg "malloc" hm
    have hfg2 := hfg "free" hf
    have hog1 := hog "malloc" hm
    have hog2 := hog "free" hf
    unfold Apart at hc0 ho0 ht0 hoc hot hfg1 hfg2 hog1 hog2 ⊢
    rw [hW] at hc0 ho0 ht0
    have hr : r < 2 := by
      have : r < 6 := by
        by_contra hc
        rw [List.getElem?_eq_none (by simp; omega)] at h
        cases h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hro'
      omega
    have hr' : r' < 6 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp; omega)] at h'
      cases h'
    unfold frameBytes at *
    interval_cases r <;> interval_cases r' <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at h h' <;>
      obtain ⟨rfl, rfl⟩ := h <;> obtain ⟨rfl, rfl⟩ := h' <;>
      first | exact absurd rfl hne | omega
  · -- The label regions' words: the GOT slots' functions, the table.
    simp only [labWords, gotWords, List.mapIdx_cons, List.mapIdx_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> simp only at hi
    · show m0.dmem.get? ((entryC.envAt k (g0 m0) m0).base 3 + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (Kraken.Labels.label! "malloc").toBitVec i)
      rw [hb3, Nat.zero_add, get?_of_wordAt (hgs.1 "malloc" hm).1 hi, Sym.byteOf, Nat.pow_mul]
    · show m0.dmem.get? ((entryC.envAt k (g0 m0) m0).base 4 + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (Kraken.Labels.label! "free").toBitVec i)
      rw [hb4, Nat.zero_add, get?_of_wordAt (hgs.1 "free" hf).1 hi, Sym.byteOf, Nat.pow_mul]
    · show m0.dmem.get? ((entryC.envAt k (g0 m0) m0).base 5 + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 gSpillLo) i)
      rw [hb5, Nat.zero_add, get?_of_wordAt hpre.table (by omega), spillWord_eq]
      interval_cases i <;> decide
    · show m0.dmem.get? ((entryC.envAt k (g0 m0) m0).base 5 + BitVec.ofNat 64 (8 + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 gSpillHi) i)
      rw [hb5, get?_of_wordAt hpre.table (by omega), spillWord_eq]
      interval_cases i <;> decide
  · -- The regions are no outer memory.
    change (entryC.toCut.regions (g0 m0))[r]? = some (b, n) at hb
    rw [show entryC.toCut.regions (g0 m0) = (entryC.envAt k (g0 m0) m0).regions from rfl, hreg] at hb
    have hr : r < 6 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp; omega)] at hb
      cases hb
    interval_cases r <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
    · refine frame_not_out hpre ?_
      rw [← hF, Sym.inRange_iff (by unfold NoWrap frameBytes at *; omega), toNat_add_of_lt
        (by unfold NoWrap at hFnw; omega)]
      unfold frameBytes at *
      omega
    · exact Area.not_out hpre hpre.out hi
    · exact Area.not_out hpre hpre.claimA hi
    · exact got_not_out hpre hm hi
    · exact got_not_out hpre hf hi
    · exact Area.not_out hpre hpre.tableA hi

end

end ProverX64V3Clmul.KeccakGkr.SlotWeights
