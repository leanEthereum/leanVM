module

public import ProverX64V3Clmul.KeccakGkr.Prove.Segment

/-!
# `Witness::prove`'s calls into the runtime and the C library (x86-64)

A call from a cut `A` of `prove` whose callee changes memory only in the runtime's memory, its
scratch stack, some bytes `Wx` (in the ranges `clim` of `A`'s regions, or in a heap block of the
run) and where memory was unmapped meets `At2.call`'s `CallEff` with the footprint `RcOf`: outer
memory, or memory unmapped at the entry, in none of `A`'s regions (`callEff_rt`). `A`'s regions
are the entry's or blocks of the run, which the callee changes only in `clim`.

- `OnEntry`: a cut over the entry's regions alone; `regions_onEntry`: its regions are the entry's,
  and so (`regByte`) none of their bytes is outer memory, each was data memory at the entry;
- `scratch_split`: a callee's stack from the frame is outer memory or the frame's lowest `8` bytes.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile

@[expose] public section

variable [Kraken.Labels]

/-- A cut over the entry's regions alone, with the entry's labels. -/
structure OnEntry (A : Cut2) : Prop where
  rs : A.rs = rs0
  labels : A.labels = entryC.labels

/-- `p` is a byte of one of `env`'s regions. -/
def InRegs (env : Env) (a : BitVec 64) : Prop :=
  ∃ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) ∧ InRange b n a

/-- A callee's footprint: outer memory, or memory unmapped at the entry, in none of `env`'s
regions. -/
def RcOf (c : Call) (env : Env) (a : BitVec 64) : Prop :=
  (Out c a ∨ Unm c.m0 a) ∧ ¬InRegs env a

end

public section

variable [Host] {k : Nat} {c : Call}

omit [Host] in
theorem rs0_eq : rs0 = [(17, 2016), (Reg64.rdi.idx, 48), (Reg64.rsi.idx, 88),
    (Reg64.rdx.idx, 288), (Reg64.r9.idx, 96), (18, 8), (19, 8), (20, 8)] := rfl

omit [Host] in
theorem entryLabels_eq : entryC.labels =
    [(gotLabel "malloc", 5), (gotLabel "memcpy", 6), (gotLabel "free", 7)] := rfl

/-- **A cut over the entry's regions has the entry's regions.** -/
theorem regions_onEntry {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) (hE : OnEntry A) :
    (A.envAt k g st.data).regions = entryC.regions (gE c) := by
  have hlab : ∀ l r, entryC.labels.lookup l = some r →
      (A.envAt k g st.data).base r = (Kraken.Labels.label! l).toBitVec := fun l r h ↦
    hA.m.labels l r (by show A.labels.lookup l = _; rw [hE.labels]; exact h)
  have hreg : (A.envAt k g st.data).regions = A.regions g := rfl
  have hb : ∀ r j n, rs0[r]? = some (j, n) → (A.envAt k g st.data).base r = g j := fun r j n h ↦ by
    rw [Env.base_eq (b := g j) (n := n)]
    rw [hreg, Cut.regions_get, hE.rs, h]
    rfl
  have h18 := (hb 5 18 8 rfl).symm.trans (hlab (gotLabel "malloc") 5 (by rw [entryLabels_eq]; rfl))
  have h19 := (hb 6 19 8 rfl).symm.trans (hlab (gotLabel "memcpy") 6 (by rw [entryLabels_eq]; rfl))
  have h20 := (hb 7 20 8 rfl).symm.trans (hlab (gotLabel "free") 7 (by rw [entryLabels_eq]; rfl))
  rw [hreg]
  show (A.rs.map fun p ↦ (g p.1, p.2)) = entryC.rs.map fun p ↦ (gE c p.1, p.2)
  rw [hE.rs, show entryC.rs = rs0 from rfl, rs0_eq]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA.fixed.base_eq]; rfl
  · rw [hA.fixed.regs]; rfl
  · rw [hA.fixed.regs]; rfl
  · rw [hA.fixed.regs]; rfl
  · rw [hA.fixed.regs]; rfl
  · rw [h18]; rfl
  · rw [h19]; rfl
  · rw [h20]; rfl

/-- **A byte of an entry region** is no outer memory and was data memory at the entry. -/
theorem regByte (he : Entry c) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) (hE : OnEntry A) {p : BitVec 64}
    (hp : InRegs (A.envAt k g st.data) p) : ¬Out c p ∧ (c.m0.dmem.get? p).isSome := by
  obtain ⟨r, b, n, hr, hin⟩ := hp
  rw [regions_onEntry hA hE] at hr
  obtain ⟨-, hmap, hno⟩ := he.regions_clean hr
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
  exact ⟨hno i hi, hmap i hi⟩

/-- **A callee's stack** from the frame (RSP `2000` below the entry's): outer memory, or the frame's
region's lowest `8` bytes (`cstk`). -/
theorem scratch_split (he : Entry c) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) (hA0 : A.rs[0]? = some (17, 2016))
    {d : MachineData} (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) {p : BitVec 64}
    (hp : scratch d c.S p) :
    InRange c.lo (c.S - 8) p ∨ InLim (A.envAt k g st.data) [cstk] p := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hd : (rspOf d).toNat = (rspOf c.m0).toNat - 2000 := by
    rw [hr, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]
  rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega)] at hp
  by_cases hlt : p.toNat < c.lo.toNat + (c.S - 8)
  · exact .inl (by rw [inRange_iff (by omega)]; omega)
  · exact .inr ⟨cstk, List.mem_singleton_self _, c.base, 2016, region0 hA hA0,
      by simp only [cstk]; omega, by simp only [cstk]; omega⟩

omit [Host] in
theorem inLim_mono {env : Env} {l l' : List (Nat × Nat × Nat)} (h : ∀ q ∈ l, q ∈ l')
    {a : BitVec 64} (ha : InLim env l a) : InLim env l' a := by
  obtain ⟨q, hq, rest⟩ := ha
  exact ⟨q, h q hq, rest⟩

omit [Host] in
/-- A byte the run may hand out is outer memory or unmapped at the entry. -/
theorem born_out [Kraken.Labels] {q : BitVec 64} (hq : c.σ.own q ∨ Unm c.m0 q ∨ oldLine c q) :
    Out c q ∨ Unm c.m0 q := by
  rcases hq with h | h | h
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr (.inr (.inr (.inr h))))

/-- **A callee's effect, as `At2.call` takes it**: from the leaf `st1` of a cut `A`, RSP `2000`
below the entry's, the run at `σc` with blocks `bl`, memory changed only in the runtime's memory,
the callee's stack, `Wx` and where it was unmapped, `Wx` in the ranges `clim` (with `cstk`), in a
block of the run, or outer memory or unmapped at the entry, the callee-saved registers kept. -/
theorem callEff_rt (he : Entry c) {A B : Cut2} {PA : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 st2 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A PA g st (rtRel (RelC c))) (hA0 : A.rs[0]? = some (17, 2016))
    {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge}
    {σc : RtState} (hrun : RunAt c lines bl sp σc st1.data)
    (hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000)
    {clim : List (Nat × Nat × Nat)} (hcl : cstk ∈ clim) {Wx : BitVec 64 → Prop}
    (hWx : ∀ p, Wx p → InLim (A.envAt k g st.data) clim p ∨ (∃ b ∈ bl, InRange b.1 b.2 p) ∨
      Out c p ∨ Unm c.m0 p)
    (hreg : ∀ p, InRegs (A.envAt k g st.data) p → (¬Out c p ∧ (c.m0.dmem.get? p).isSome) ∨
      ((∃ b ∈ bl, InRange b.1 b.2 p) ∧ (Wx p → InLim (A.envAt k g st.data) clim p)))
    {Gr : BitVec 64 → Prop} (hk : KeptOff (fun p ↦ σc.own p ∨ Gr p) st1.data.dmem st2.data.dmem)
    (hs : SameOutside st1.data.dmem st2.data.dmem
      (fun p ↦ σc.own p ∨ scratch st1.data c.S p ∨ Wx p ∨ (st1.data.dmem.get? p).isNone))
    (hsv : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r)
    (g' : Nat → BitVec 64) (p : Nat)
    (hGr : ∀ q, Gr q → (c.σ.own q ∨ Unm c.m0 q ∨ oldLine c q) ∧ ¬InRegs (A.envAt k g st.data) q := by
      exact fun _ h ↦ h.elim) :
    CallEff (A.envAt k g st.data) (Out c) c.m0 B g' p clim (RcOf c (A.envAt k g st.data))
      st1.data st2.data (rtRel (RelC c)) := by
  let env := A.envAt k g st.data
  have hborn : ∀ q, c.σ.own q ∨ Unm c.m0 q ∨ oldLine c q → Out c q ∨ Unm c.m0 q := fun q ↦ born_out
  have hrel : ∀ q, σc.own q ∨ Gr q → RcOf c env q ∧ (RelC c q ∨ Unm c.m0 q) := fun q hq ↦ by
    have hb : c.σ.own q ∨ Unm c.m0 q ∨ oldLine c q := hq.elim (fun h ↦ hrun.born (.inl h)) fun h ↦ (hGr q h).1
    refine ⟨⟨hborn q hb, fun hin ↦ ?_⟩, ?_⟩
    · rcases hq with hq | hq
      · rcases hreg q hin with ⟨hno, hmap⟩ | ⟨⟨b, hb', hbin⟩, -⟩
        · exact (hborn q hb).elim hno (not_unm_of_isSome hmap)
        · exact (hrun.block_off hb' hbin).1 hq
      · exact (hGr q hq).2 hin
    · rcases hb with h | h | h
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr (.inl h))
  -- What the callee may change: in `clim`, or outer memory or unmapped at the entry.
  have hcat : ∀ q, (σc.own q ∨ scratch st1.data c.S q ∨ Wx q ∨ (st1.data.dmem.get? q).isNone) →
      InLim env clim q ∨ Out c q ∨ Unm c.m0 q := fun q hq ↦ by
    rcases hq with hq | hq | hq | hq
    · exact .inr (hborn q (hrun.born (.inl hq)))
    · rcases scratch_split he hA hA0 hr1 hq with h | h
      · exact .inr (.inl (.inr (.inl h)))
      · exact .inl (inLim_mono (fun q' hq' ↦ by rw [List.mem_singleton] at hq'; rw [hq']; exact hcl) h)
    · rcases hWx q hq with h | ⟨b, hb, hin⟩ | h
      · exact .inl h
      · exact .inr (hborn q ((hrun.blocks b hb).2 q hin))
      · exact .inr h
    · exact .inr (hborn q (hrun.born (.inr hq)))
  refine ⟨fun q hq ↦ hs q fun hx ↦ hq ?_, fun q hq ↦ hq.1, fun r b n hr i hi hq ↦
    hq.2 ⟨r, b, n, hr, inRange_of_lt _ hi⟩, hk.map_rt hrel, hsv⟩
  by_cases hin : InRegs env q
  · -- In a region: an entry region's byte, which the callee does not change, or a block's, which
    -- it changes only in `clim`.
    left
    rcases hreg q hin with ⟨hno, hmap⟩ | ⟨⟨b, hb, hbin⟩, hwc⟩
    · rcases hcat q hx with h | h | h
      · exact h
      · exact absurd h hno
      · exact absurd h (not_unm_of_isSome hmap)
    · obtain ⟨hno, hmap1⟩ := hrun.block_off hb hbin
      rcases hx with hx | hx | hx | hx
      · exact absurd hx hno
      · exact absurd (he.scratch_call hr1 hx) (he.born_off ((hrun.blocks b hb).2 q hbin)).1
      · exact hwc hx
      · exact absurd hx (not_isNone_of_isSome hmap1)
  · rcases hcat q hx with h | h
    · exact .inl h
    · exact .inr (.inl ⟨h, hin⟩)

end

end ProverX64V3Clmul.KeccakGkr.Prove
