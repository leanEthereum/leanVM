module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.Model
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.Cuts
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Calloc
public import ProverAsm.Bus.X64.Coarsen.Exit

/-!
# `sort4_stable`: the entry and the memory it reads

`sort4_stable` writes only its frame (the 56 bytes below the return address) before its last
block, so the four words at RDI and `sizes` are at every cut as at the entry (`src_at`,
`sizes_at`). No memory is outer (`NoOut`) and no heap memory is dirty (`NoH`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

set_option Elab.async false

@[expose] public section

/-- No outer memory. -/
abbrev NoOut : BitVec 64 → Prop := fun _ => False

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 56 []

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {sizes xs : List Nat} {m0 : MachineData}
  {k : Nat}

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 56 r

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 56 := by
  rw [g0, entryG_low (by decide)]; rfl

omit [Host] in
/-- The stack's bounds at the entry. -/
theorem stack_facts [Kraken.Labels] (hpre : Sort4Pre rt S σ sizes xs m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨hpre.1.1.1, hpre.1.1.2.1⟩

omit [Host] in
/-- A byte of the frame, the 64 bytes from 56 below the entry's RSP: on the stack, data memory, not
the runtime's. -/
theorem frame_ok [Kraken.Labels] (hpre : Sort4Pre rt S σ sizes xs m0) (hS : 56 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 56 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    scratchRet m0 S a ∧ (m0.dmem.get? a).isSome ∧ ¬σ.own a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hsr : scratchRet m0 S a := by
    unfold scratchRet
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
    omega
  refine ⟨hsr, ?_, hpre.1.2.2.2.1 a hsr⟩
  unfold scratchRet at hsr
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at hsr
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega) (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega)
  exact hpre.1.1.2.2 i hi

omit [Host] in
/-- A range off the stack is apart from the frame. -/
theorem apart_frame [Kraken.Labels] (hpre : Sort4Pre rt S σ sizes xs m0) (hS : 56 ≤ S) {b : BitVec 64} {n : Nat}
    (h : OffStack m0 S b n) : Apart (rspOf m0 - BitVec.ofNat 64 56) 64 b n := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h2 := h.2
  unfold Apart at h2 ⊢
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at h2
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
  omega

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 56, 64), (reg m0 .rdi, 32), (reg m0 .rsi, 32)] := by
  show [(g0 m0 17, 64), (g0 m0 5, 32), (g0 m0 4, 32)] = _
  rw [g0_17, show (5 : Nat) = Reg64.rdi.idx from rfl, g0_reg, show (4 : Nat) = Reg64.rsi.idx from rfl,
    g0_reg]

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hpre : Sort4Pre rt S σ sizes xs m0) (hS : 56 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨hrt, hlen, hv, hdst, -, -, -, ⟨hoff, hpw⟩, -⟩ := id hpre
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hoffD := (hoff (reg m0 .rsi, 32) (by simp)).1
  have hoffV := (hoff (reg m0 .rdi, 32) (by simp)).1
  have hDV : Apart (reg m0 .rsi) 32 (reg m0 .rdi) 32 := by
    simp only [List.pairwise_cons] at hpw; exact hpw.1 (reg m0 .rdi, 32) (by simp)
  have hv32 : Mapped m0.dmem (reg m0 .rdi) 32 := by
    have := usizes_mapped hv; rwa [hlen] at this
  refine ProverAsm.Commit.X64.wfro_of (fun x hx => ?_) (fun x hx => ?_) ?_ <;> rw [entry_regions] at *
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · unfold NoWrap; rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega
    · exact hoffV.1
    · exact hoffD.1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · intro i hi
      have hfr := frame_ok hpre hS (a := rspOf m0 - BitVec.ofNat 64 56 + BitVec.ofNat 64 i)
        (by rw [toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega),
          ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega)
        (by rw [toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega),
          ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega)
      exact hfr.2.1
    · exact hv32
    · exact hdst
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    exact ⟨⟨apart_frame hpre hS hoffV, apart_frame hpre hS hoffD⟩, by unfold Apart at hDV ⊢; omega⟩

/-- The facts at the entry: the direction flag clear, the runtime's invariant. -/
def PE [Kraken.Labels] (rt : Runtime) (σ : RtState) : (Nat → BitVec 64) → MachineData → Prop :=
  fun _ d => d.df = false ∧ rt.Inv σ d.dmem

/-- **At the entry.** -/
theorem entry_at (hpre : Sort4Pre rt S σ sizes xs m0) (hS : 56 ≤ S) :
    At2 k m0 56 NoOut NoH entry (PE rt σ) (g0 m0) ⟨m0, Host.addrOf k⟩ :=
  At2.entry2 (fsz := 56) (rest := [(5, 32), (4, 32)]) (labs := []) (lw := []) (ret := 0) (ro := [])
    (entry_wf hpre hS) (fun w hw => by cases hw) (fun _ _ _ _ _ _ h => h)
    ⟨hpre.2.2.2.2.2.2.2.2, hpre.1.2.1⟩

/-- A cut whose frame is its first region, 64 bytes, and whose dirty ranges are the frame's 56 bytes
below the return address. -/
def FrameCut (c : Cut2) : Prop := c.rs[0]? = some (17, 64) ∧ ∀ q ∈ c.dirty, q = (0, 0, 56)

/-- The bytes that may differ from the entry's before the last block: the frame's 56 bytes below
the return address, and what was not data memory. -/
def Fr (m0 : MachineData) (a : BitVec 64) : Prop :=
  ((rspOf m0).toNat - 56 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat) ∨ Unm m0 a

/-- The frame's region at a cut: its first, from 56 below the entry's RSP. -/
theorem frame_region {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 56 NoOut NoH c P g st)
    (hc : c.rs[0]? = some (17, 64)) {b : BitVec 64} {sz : Nat} {d : MachineData}
    (hb : (c.envAt k g d).regions[0]? = some (b, sz)) {lo hi : Nat} (hhi : hi ≤ 56) {a : BitVec 64}
    (h1 : b.toNat + lo ≤ a.toNat) (h2 : a.toNat < b.toNat + hi) :
    (rspOf m0).toNat - 56 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat := by
  have hb' : (c.regions g)[0]? = some (g 17, 64) := by rw [Cut.regions_get, hc]; rfl
  have : (b, sz) = (g 17, 64) := Option.some.inj (hb.symm.trans hb')
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  have e17 : g 17 = rspOf m0 - BitVec.ofNat 64 56 := by rw [← hA.fixed.base]; simp
  have hlo : 56 ≤ (rspOf m0).toNat := by
    by_contra hlt
    have := (hA.wf.noWrap 0 _ _ hb')
    rw [e17, BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    omega
  rw [e17, ProverAsm.Commit.X64.toNat_sub_ofNat hlo] at h1 h2
  omega

/-- **Memory at a cut** that dirties the frame only: as at the entry but in `Fr`. -/
theorem at_fr {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 56 NoOut NoH c P g st) (hc : FrameCut c) :
    SameOutside m0.dmem st.data.dmem (Fr m0) :=
  hA.frame.mono fun a h => by
    rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h | h | h
    · obtain rfl := hc.2 q hq
      exact .inl (frame_region hA hc.1 hb (le_refl 56) h1 h2)
    · exact h.elim
    · exact h.elim
    · exact .inr h

/-- **Memory after a leaf** from such a cut that writes the frame only. -/
theorem leaf_fr {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k m0 56 NoOut NoH c P g st) (hc : FrameCut c) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(0, 0, 56)] = true) :
    SameOutside m0.dmem st'.data.dmem (Fr m0) :=
  ((at_fr hA hc).trans (hm.sameOutside_within hA.wf hw)).mono fun a h => h.elim id
    fun ⟨q, hq, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact Or.inl (frame_region hA hc.1 hb (le_refl 56) h1 h2)

omit [Host] in
/-- **The four words at RDI**, where memory is as at the entry but in `Fr`. -/
theorem src_of [Kraken.Labels] (hpre : Sort4Pre rt S σ sizes xs m0) (hS : 56 ≤ S) {d : DataMem}
    (h : SameOutside m0.dmem d (Fr m0)) : UsizesAt d (reg m0 .rdi) xs := by
  obtain ⟨-, hlen, hv, -, -, -, -, ⟨hoff, -⟩, -⟩ := id hpre
  have hoffV : OffStack m0 S (reg m0 .rdi) 32 := (hoff (reg m0 .rdi, 32) (by simp)).1
  have hap : Apart (rspOf m0 - BitVec.ofNat 64 56) 64 (reg m0 .rdi) 32 := apart_frame hpre hS hoffV
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine UsizesAt.of_eq hv fun i hi => h _ fun hf => ?_
  rw [hlen] at hi
  rcases hf with ⟨h1, h2⟩ | hu
  · have hnw : (reg m0 .rdi).toNat + 32 ≤ 2 ^ 64 := hoffV.1
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    unfold Apart at hap
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)] at hap
    omega
  · have := usizes_mapped hv i (by rw [hlen]; exact hi)
    unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at this; cases this

omit [Host] in
/-- **`sizes`**, where memory is as at the entry but in `Fr`. -/
theorem sizes_of [Kraken.Labels] (hpre : Sort4Pre rt S σ sizes xs m0) (hS : 56 ≤ S) {d : DataMem}
    (h : SameOutside m0.dmem d (Fr m0)) : UsizesAt d (reg m0 .rdx) sizes := by
  obtain ⟨-, -, -, -, hsz, -, -, ⟨hoff, -⟩, -⟩ := id hpre
  have hoffS : OffStack m0 S (reg m0 .rdx) (8 * sizes.length) :=
    (hoff (reg m0 .rdx, 8 * sizes.length) (by simp)).1
  have hap : Apart (rspOf m0 - BitVec.ofNat 64 56) 64 (reg m0 .rdx) (8 * sizes.length) :=
    apart_frame hpre hS hoffS
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine UsizesAt.of_eq hsz fun i hi => h _ fun hf => ?_
  rcases hf with ⟨h1, h2⟩ | hu
  · have hnw : (reg m0 .rdx).toNat + 8 * sizes.length ≤ 2 ^ 64 := hoffS.1
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    unfold Apart at hap
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)] at hap
    omega
  · have := usizes_mapped hsz i hi
    unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at this; cases this

/-- **The runtime's invariant across a leaf** whose writes miss the runtime's memory. -/
theorem inv_leaf {c : Cut2} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hwf : (c.envAt k g st.data).WFRo) (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : ∀ a, (∃ p ∈ lim, ∃ b sz, (c.envAt k g st.data).regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) → ¬σ.own a)
    (hinv : rt.Inv σ st.data.dmem) : rt.Inv σ st'.data.dmem :=
  rt.inv_frame σ _ _ hinv fun p hp => hm.sameOutside_within hwf hw p fun h => hl p h hp

/-- A byte of the frame's region at a cut, below the return address, is not the runtime's. -/
theorem frame_not_own (hpre : Sort4Pre rt S σ sizes xs m0) (hS : 56 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 56 NoOut NoH c P g st) (hc : c.rs[0]? = some (17, 64)) {a : BitVec 64}
    {lo hi : Nat} (hhi : hi ≤ 56) :
    (∃ b sz, (c.envAt k g st.data).regions[0]? = some (b, sz) ∧ b.toNat + lo ≤ a.toNat ∧
      a.toNat < b.toNat + hi) → ¬σ.own a := by
  rintro ⟨b, sz, hb, h1, h2⟩
  obtain ⟨h3, h4⟩ := frame_region hA hc hb hhi h1 h2
  exact (frame_ok hpre hS h3 (by omega)).2.2

omit [Host] in
theorem ofNat_mul8 (x : Nat) : BitVec.ofNat 64 x * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

/-- An element the function reads: a size, `sizes.ptr + 8 x` for an index `x`, or one of the four
words, `v + 8 i`. -/
def Elem (m0 : MachineData) (sizes : List Nat) (a : BitVec 64) : Prop :=
  (∃ x < sizes.length, a = reg m0 .rdx + BitVec.ofNat 64 (8 * x)) ∨
    ∃ i < 4, a = reg m0 .rdi + BitVec.ofNat 64 (8 * i)

omit [Host] in
/-- **An element's 8 bytes**: data memory at the entry, not wrapping, apart from the frame and from
the destination. -/
theorem elem_ok [Kraken.Labels] (hpre : Sort4Pre rt S σ sizes xs m0) (hS : 56 ≤ S) {a : BitVec 64}
    (h : Elem m0 sizes a) :
    Mapped m0.dmem a 8 ∧ NoWrap a 8 ∧ Apart a 8 (rspOf m0 - BitVec.ofNat 64 56) 64 ∧
      Apart a 8 (reg m0 .rsi) 32 := by
  obtain ⟨-, hlen, hv, -, hsz, -, -, ⟨hoff, hpw⟩, -⟩ := id hpre
  have hDS : Apart (reg m0 .rsi) 32 (reg m0 .rdx) (8 * sizes.length) := by
    simp only [List.pairwise_cons] at hpw; exact hpw.1 (reg m0 .rdx, 8 * sizes.length) (by simp)
  have hDV : Apart (reg m0 .rsi) 32 (reg m0 .rdi) 32 := by
    simp only [List.pairwise_cons] at hpw; exact hpw.1 (reg m0 .rdi, 32) (by simp)
  have hoffS : OffStack m0 S (reg m0 .rdx) (8 * sizes.length) :=
    (hoff (reg m0 .rdx, 8 * sizes.length) (by simp)).1
  have hoffV : OffStack m0 S (reg m0 .rdi) 32 := (hoff (reg m0 .rdi, 32) (by simp)).1
  have hFS := apart_frame hpre hS hoffS
  have hFV := apart_frame hpre hS hoffV
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hfr : (rspOf m0 - BitVec.ofNat 64 56).toNat = (rspOf m0).toNat - 56 :=
    ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  rcases h with ⟨x, hx, rfl⟩ | ⟨i, hi, rfl⟩
  · have hnw : (reg m0 .rdx).toNat + 8 * sizes.length ≤ 2 ^ 64 := hoffS.1
    have ht : (reg m0 .rdx + BitVec.ofNat 64 (8 * x)).toNat = (reg m0 .rdx).toNat + 8 * x :=
      toNat_add_ofNat _ _ (by omega)
    refine ⟨fun j hj => ?_, by unfold NoWrap; omega, ?_, ?_⟩
    · rw [addr_add]; exact usizes_mapped hsz _ (by omega)
    · unfold Apart at hFS ⊢; rw [ht]; omega
    · unfold Apart at hDS ⊢; rw [ht]; omega
  · have hnw : (reg m0 .rdi).toNat + 32 ≤ 2 ^ 64 := hoffV.1
    have ht : (reg m0 .rdi + BitVec.ofNat 64 (8 * i)).toNat = (reg m0 .rdi).toNat + 8 * i :=
      toNat_add_ofNat _ _ (by omega)
    refine ⟨fun j hj => ?_, by unfold NoWrap; omega, ?_, ?_⟩
    · rw [addr_add]; exact usizes_mapped hv _ (by rw [hlen]; omega)
    · unfold Apart at hFV ⊢; rw [ht]; omega
    · unfold Apart at hDV ⊢; rw [ht]; omega

omit [Host] in
/-- **New element regions**: from `p` on, read-only elements of 8 bytes; the regions that are not
read-only the frame and the destination; none born. -/
theorem fresh_elems [Kraken.Labels] (hpre : Sort4Pre rt S σ sizes xs m0) (hS : 56 ≤ S) {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} {d : MachineData} (hk : Kept m0.dmem d.dmem)
    (hborn : B.born = [])
    (hel : ∀ r, p ≤ r → ∀ bb n, (B.regions g')[r]? = some (bb, n) →
      r ∈ B.ro ∧ n = 8 ∧ Elem m0 sizes bb)
    (hnro : ∀ r b2 n2, (B.regions g')[r]? = some (b2, n2) → r ∉ B.ro →
      (b2, n2) = (rspOf m0 - BitVec.ofNat 64 56, 64) ∨ (b2, n2) = (reg m0 .rsi, 32)) :
    Fresh2 m0 d NoOut B g' p := by
  intro r hr bb n hb
  obtain ⟨hro, rfl, he⟩ := hel r hr bb n hb
  obtain ⟨hm, hnw, hF, hD⟩ := elem_ok hpre hS he
  refine ⟨fun i hi => hk _ (hm i hi), hnw, fun r2 b2 n2 hne hb2 hro2 => ?_, fun _ _ _ h => h,
    fun h => by rw [hborn] at h; cases h⟩
  have hro2 : r2 ∉ B.ro := hro2.resolve_left (not_not.mpr hro)
  rcases hnro r2 b2 n2 hb2 hro2 with h | h <;> simp only [Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> assumption

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4
