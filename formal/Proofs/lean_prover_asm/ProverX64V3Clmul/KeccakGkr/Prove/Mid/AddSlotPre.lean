module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddDuplex
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddRed

/-!
# `add_scalar`'s slot: from the count a ghost to the count a literal (x86-64)

`.LBB220_291` is reached with the sponge's count a ghost (`c1610`, ghost `124`), over the outer
memory `Out`; the walks from it start from the count `k` and the table's words (`c1610k k`), over
`OutT` (the proof's old block among the outer memory: `do_reserve_and_handle` may give it back).

- `entry_notProofB`, `tab_notProofB`: no byte of the entry's regions, or of the table, is the
  proof's old block's;
- `At2.toOutT`: a cut over `Out` whose regions hold no byte of the proof's old block is one over
  `OutT`;
- `c1610x_reg`, `At2.setRdi`: the cut with RDI the literal its ghost is;
- `c1610_toK`: `c1610` over `Out` is `c1610k k` over `OutT`, `k` the count.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Runtime (not_inRange_of_apart)

/-! ## The proof's old block -/

public section

variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
/-- The proof's old block is one of the transcript's blocks. -/
theorem proofB_blocks {p : BitVec 64} (hp : ProofB c p) : InRegions c.h.blocks p := by
  obtain ⟨b, hb, hin⟩ := hp
  exact ⟨b, by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb), hin⟩

/-- **No byte of an entry region is the proof's old block's.** -/
theorem entry_notProofB (he : Entry c) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (entryC.regions (gE c))[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬ProofB c (b + BitVec.ofNat 64 i) := by
  intro hpb
  have hps := proofB_blocks hpb
  obtain ⟨q, hq, hin⟩ := hps
  obtain ⟨hnwL, -, hoL, hpwL⟩ := he.apartRest
  have hnq : NoWrap q.1 q.2 := hnwL q (.tail _ (.tail _ hq))
  rw [entry_regions] at hr
  match r, hr with
  | 0, hr =>
    cases hr
    exact (he.psBytes_off (.inr ⟨q, hq, hin⟩)).1 (he.frame_stack hi)
  | 1, hr =>
    cases hr
    exact not_inRange_of_apart (hoL q (.tail _ (.tail _ hq))) he.apart3.1 hnq hin
      (inRange_of_lt _ hi)
  | 2, hr =>
    cases hr
    exact (he.rd _ ((he.objs (reg c.m0 .rsi, 88) (by simp)).2 i hi).1).2.2.2.2 ⟨q, hq, hin⟩
  | 3, hr =>
    cases hr
    exact not_inRange_of_apart ((List.pairwise_cons.mp (List.pairwise_cons.mp hpwL).2).1 q hq)
      he.apart3.2.1 hnq hin (inRange_of_lt _ hi)
  | 4, hr =>
    cases hr
    exact (he.rd _ ((he.objs (reg c.m0 .r9, 96) (by simp)).2 i hi).1).2.2.2.2 ⟨q, hq, hin⟩
  | 5, hr =>
    cases hr
    exact he.rt.2.2.2.2.1.2.1 q (he.psBlocks_live q hq) "malloc" (by simp [runtimeSyms]) i hi hin
  | 6, hr =>
    cases hr
    exact he.rt.2.2.2.2.1.2.1 q (he.psBlocks_live q hq) "memcpy" (by simp [runtimeSyms]) i hi hin
  | 7, hr =>
    cases hr
    exact he.rt.2.2.2.2.1.2.1 q (he.psBlocks_live q hq) "free" (by simp [runtimeSyms]) i hi hin

end

/-! ## Cuts over `OutT` -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **A cut over `Out` is one over `OutT`** when its regions hold no byte of the proof's old
block. -/
theorem At2.toOutT {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c)))
    (hpb : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      ∀ i < n, ¬ProofB c (b + BitVec.ofNat 64 i)) :
    At2 k c.m0 2008 (OutT c) H A P g st (rtRel (RelC c)) where
  pc := hA.pc
  fixed := hA.fixed
  wf := hA.wf
  m := hA.m
  kept := hA.kept
  frame := hA.frame.mono fun q h ↦ by
    rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (.inl h)))
    · exact .inr (.inr (.inr h))
  outer := fun r b n hr hnb i hi ho ↦ ho.elim (hA.outer r b n hr hnb i hi) (hpb r b n hr i hi)
  born := fun r hr b n hb i hi ↦ (hA.born r hr b n hb i hi).imp_left .inl
  p := hA.p

/-- **A table cut's regions** (the entry's eight, then the table, ghost `93` its address) hold no
byte of the proof's old block. -/
theorem tab_notProofB (he : Entry c) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) (hrs : A.rs = rs0 ++ [(93, 16)])
    (hl : A.labels = entryC.labels) (h93 : g 93 = addrOf redLabel) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      ∀ i < n, ¬ProofB c (b + BitVec.ofNat 64 i) := by
  intro r b n hr i hi
  have hrs' : ∀ r < 8, A.rs[r]? = rs0[r]? := fun r hr ↦ by rw [hrs]; exact tabRs_pre r hr
  by_cases h8 : r < 8
  · rw [regions_preTab hA hrs' hl h8] at hr
    exact entry_notProofB he hr hi
  · rw [Cut.regions_get, hrs, rs0_eq] at hr
    rcases (show r = 8 ∨ 9 ≤ r by omega) with rfl | h9
    · simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [h93]
      exact fun hpb ↦ rd_notOutT he (red_rd he hi).1 (.inr hpb)
    · have hlen : (rs0 ++ [(93, 16)]).length ≤ r := by
        rw [rs0_eq]; simp only [List.length_cons, List.length_append, List.length_nil]; omega
      rw [← rs0_eq, List.getElem?_eq_none hlen] at hr
      cases hr

/-! ## The count a literal -/

omit [Host] in
/-- `.LBB220_291`'s registers: RDI `x`, the others as with the count a ghost. -/
theorem c1610x_reg (x : Sym) (r : Reg64) :
    (c1610x x).S.reg r = if r = .rdi then some x else (c1610x (.var 124)).S.reg r := by
  cases r <;> rfl

/-- **RDI the value `x` has**: at `c1610x x'`, the machine is at `c1610x x`. -/
theorem At2.setRdi {O : BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {x' : Sym}
    (hA : At2 k c.m0 2008 O NoH (c1610x x') P g st (rtRel (RelC c))) (x : Sym)
    (hx : reg st.data .rdi = x.eval ((c1610x x').envAt k g st.data)) :
    At2 k c.m0 2008 O NoH (c1610x x) P g st (rtRel (RelC c)) :=
  ⟨hA.pc, hA.fixed, hA.wf,
    { hA.m with
      regs := fun r v h ↦ by
        rw [c1610x_reg] at h
        by_cases hr : r = .rdi
        · subst hr
          simp only [↓reduceIte, Option.some.injEq] at h
          subst h
          exact hx
        · have h' := c1610x_reg x' r
          simp only [hr, ↓reduceIte] at h h'
          exact hA.m.regs r v (h'.trans h) },
    hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩

/-- No byte of `base`'s dirty ranges (the frame's region, the transcript) is a read byte. -/
theorem dirty_notRd (he : Entry c) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) (hrs : ∀ r < 8, A.rs[r]? = rs0[r]?)
    (hl : A.labels = entryC.labels) (hd : A.dirty = [(0, 0, 2008), (3, 0, 288)]) :
    ∀ a, InLim (A.envAt k g st.data) A.dirty a → ¬c.Rd a := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  intro a ⟨q, hq, b, sz, hb, hlo, hhi⟩ hrd
  rw [hd] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> simp only at hlo hhi
  · have hb' := regions_preTab hA hrs hl (r := 0) (by decide)
    rw [entry_regions] at hb'
    have : (A.envAt k g st.data).regions[0]? = some (c.base, 2016) := hb'
    rw [this, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact (he.rd a hrd).2.1 (he.stack_of_frame (by rw [inRange_iff (by omega)]; omega))
  · have hb' := regions_preTab hA hrs hl (r := 3) (by decide)
    rw [entry_regions] at hb'
    have : (A.envAt k g st.data).regions[3]? = some (reg c.m0 .rdx, 288) := hb'
    rw [this, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnw := he.apart3.2.1
    unfold NoWrap at hnw
    exact (he.rd a hrd).2.2.2.1 (by rw [inRange_iff hnw]; simp only [psSize]; omega)

/-- **`.LBB220_291` with the count a literal**: from `c1610` over `Out`, the count `n` in ghost
`124`, the machine is at `c1610k n` over `OutT`. -/
theorem c1610_toK (he : Entry c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1610 P g st (rtRel (RelC c))) (h93 : g 93 = addrOf redLabel) {n : Nat}
    (hn : g 124 = BitVec.ofNat 64 n) :
    At2 k c.m0 2008 (OutT c) NoH (c1610k n) P g st (rtRel (RelC c)) := by
  have hT : At2 k c.m0 2008 (OutT c) NoH c1610 P g st (rtRel (RelC c)) :=
    At2.toOutT hA (tab_notProofB he hA rfl rfl h93)
  have hK : At2 k c.m0 2008 (OutT c) NoH (c1610x (.lit n)) P g st (rtRel (RelC c)) :=
    At2.setRdi hT (.lit n) (by
      rw [show reg st.data .rdi = _ from hA.m.regs .rdi (.var 124) rfl]
      show g 124 = _
      exact hn)
  have hb8 : ((c1610x (.lit n)).envAt k g st.data).base 8 = addrOf redLabel := by
    rw [Env.base_eq (b := g 93) (n := 16)]
    · exact h93
    · show ((c1610x (.lit n)).regions g)[8]? = _
      rw [Cut.regions_get]
      rfl
  exact At2.withRed he hK hb8 (fun a ha ↦ dirty_notRd he hA tabRs_pre rfl rfl a ha)
    (fun q hq ↦ by cases hq)

end

end ProverX64V3Clmul.KeccakGkr.Prove
