module

public import ProverAsm.Commit.X64.Keep.SegXadd

/-!
# A sink call's return, from cuts that read nothing of the model

After a `lock xadd` that does not fill its unit the claim's task is done, and other claims may still add into
that unit's counter, so memory no longer holds the model's builder as `complete`'s cut `cXa` states it (`PA`).
The run from there to the sink call's return reads only the frames on the call's stack, so these walks take
cuts whose facts are only the direction flag:

- `cXa_exitR`: from `complete`'s `cXa`, the counter's old value plus the arrival short of the unit, the machine
  reaches `complete`'s return, its callee-saved registers and memory off its stack kept (`cXa_stepR`'s first
  leaf, without the model);
- `cC_exitR`: from `absorb`'s `cC` with any outer memory `X`, the epilogue returns, memory changed only on
  `absorb`'s stack (`Absorb.absorb_exit_wR`'s walk, without the model);
- `ret_tail`: `absorb`'s return is the sink closure's, after its tail jump (`Sink.Tail`).

`cXa_exitIn` and `cC_exitIn` are the walks confined to sets that hold `complete`'s and `absorb`'s own accesses.
`DoneRun` is the boundary after such a `lock xadd`; `DoneRun.ret` its run to the call's return, `DoneRun.stable`
its survival of other claims' writes.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW)
open ProverAsm.Commit.X64.Finish (AtF)
open ProverAsm.Bus.X64.Coarsen (df_leaf)
open LeanVM.Parameters

@[expose] public section

/-! ## `complete`'s return, the unit not filled -/

section
variable [Host] {k : Nat} {c : Complete.Call} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
open ProverAsm.Commit.X64.Complete ProverX64V3Clmul.Commit.MerkleBuilderComplete

/-- **Coverage at any outer memory** (`PreC.cut_in2`): at a cut of `complete` whose regions are the frame and
the builder (read only), each region is within `complete`'s accesses. -/
theorem cut_in2G (hp : PreC c) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz Out H A P g st) (hrs : A.rs = rs2) (hro : 1 ∈ A.ro) :
    A.In (completeRd c) (completeWr c) g := by
  intro r b n hb i hi
  rw [Cut.regions_get, hrs] at hb
  match r, hb with
  | 0, hb =>
    simp only [rs2, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have h := hA.fixed.base_eq ▸ hp.frame_scratch hi
    exact ⟨.inl h, fun _ ↦ h⟩
  | 1, hb =>
    simp only [rs2, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [show g 5 = c.p from hA.fixed.regs .rdi]
    exact ⟨.inr (.inl (inRange_base_add hi)), fun h ↦ (h hro).elim⟩
  | r + 2, hb => simp [rs2] at hb

/-- **A walk that writes only the frame, at any outer memory** (`PreC.frame_leaf`), changes no byte off the
stack. -/
theorem frame_leafG (hp : PreC c) {c' : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz Out H c' P g st)
    (h0 : c'.rs[0]? = some (17, fsz + 8)) {Sy : SState} {d' : MachineData}
    (hm : Match (c'.envAt k g st.data) Sy d') (hw : writesWithin Sy limF = true) (a : BitVec 64)
    (ha : ¬scratch c.m0 c.S a) : d'.dmem.get? a = st.data.dmem.get? a := by
  refine hm.sameOutside_within hA.wf hw a fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ha ?_
  simp only [limF, List.mem_singleton] at hq
  subst hq
  have hb' : (c'.regions g)[0]? = some (b, sz) := hb
  rw [Cut.regions_get, h0] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  obtain ⟨hS0, hS1⟩ := hp.stack_facts
  have := hp.stack
  rw [h17, toNat_sub_ofNat (by omega)] at h1 h2
  unfold scratch
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  simp only at h1 h2
  omega

/-- **`complete`'s return after an arrival that does not fill its unit**: from `cXa` with any outer memory and
any facts but a clear direction flag, the counter's old value (ghost `44`) plus the arrival (`38`) below `2^64`
and short of the unit (`31`), the machine reaches `complete`'s return, its callee-saved registers and mapped
memory kept and memory off its stack as at `cXa`; under any step relation that takes the steps within
`complete`'s accesses. -/
theorem cXa_exitR {tr : MachineState → (MachineState → Prop) → Prop} (hlift : Lift c tr) (hk : Placed code k)
    (hp : PreC c) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz Out H cXa P g st) (hdf : st.data.df = false)
    (h64 : (g 44).toNat + (g 38).toNat < 2 ^ 64) (hne : (g 44).toNat + (g 38).toNat ≠ (g 31).toNat) :
    Eventually tr (fun s ↦ s.pc = retOf c.m0 ∧ rspOf s.data = rspOf c.m0 + 8#64 ∧ Saved c.m0 s.data ∧
      s.data.df = false ∧ ∀ a, ¬ scratch c.m0 c.S a → s.data.dmem.get? a = st.data.dmem.get? a) st := by
  have hcond : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 38) (g 44)) (g 31) =
      decide ((g 44).toNat + (g 38).toNat = (g 31).toNat) := by
    rw [eq_toNat, add_toNat (by omega), Nat.add_comm]
  refine At2.walkR hlift hk hA (cut_in2G hp hA rfl (by decide)) (cuts := cuts) (jt := jumpTable code) wXa
    ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => ?_, fun s ⟨_, hc, _⟩ => ?_, fun s ⟨_, hc, _⟩ => ?_, trivial⟩
  · obtain ⟨hpc', hrsp, hsv, -⟩ := At2.exit hA hm hpc eXa_exit
    exact .done _ ⟨hpc', hrsp, hsv, (df_leaf hm).trans hdf, frame_leafG hp hA rfl hm wXa_ww.1⟩
  · have hc2 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 38) (g 44)) (g 31))) = false := hc.2.1
    rw [hcond] at hc2
    exact absurd (by simpa using hc2) hne
  · have hc2 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 38) (g 44)) (g 31))) = false := hc.2.1
    rw [hcond] at hc2
    exact absurd (by simpa using hc2) hne

/-- **`complete`'s return after an arrival that does not fill its unit, confined** (`cXa_exitR`), each step within
`Rd` and `Wr`, which hold `complete`'s own code's accesses. -/
theorem cXa_exitIn {rt : Runtime} {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, completeRd c q → Rd q)
    (hWr : ∀ q, completeWr c q → Wr q) (hk : Placed code k) (hp : PreC c)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz Out H cXa P g st) (hdf : st.data.df = false)
    (h64 : (g 44).toNat + (g 38).toNat < 2 ^ 64) (hne : (g 44).toNat + (g 38).toNat ≠ (g 31).toNat) :
    Eventually (step0In Host.exe rt Rd Wr) (fun s ↦ s.pc = retOf c.m0 ∧ rspOf s.data = rspOf c.m0 + 8#64 ∧
      Saved c.m0 s.data ∧ s.data.df = false ∧
      ∀ a, ¬ scratch c.m0 c.S a → s.data.dmem.get? a = st.data.dmem.get? a) st :=
  cXa_exitR (lift_step0In hRd hWr) hk hp hA hdf h64 hne

end

/-! ## `absorb`'s return from `cC` -/

section
variable [Host] {ka : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
  {m1 : MachineData}

/-- **`absorb`'s return from `cC`, without the model**: from `cC` with any outer memory `X` and any facts but a
clear direction flag, the epilogue reaches `absorb`'s return, its callee-saved registers and mapped memory kept
and memory off `absorb`'s stack as at `cC`; `absorb`'s precondition at its entry `m1` (which reads only the
entry) places its frame; under any step relation that takes the steps within `absorb`'s accesses. -/
theorem cC_exitR {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : Absorb.Lift σ0 S m1 st np first xs tr)
    (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1) (hS : Absorb.fsz ≤ S)
    {X : BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s0 : MachineState} (hA : AtF ka m1 Absorb.fsz σ0 S X Absorb.cC P g s0) (hdf : s0.data.df = false) :
    Eventually tr (fun s ↦ s.pc = retOf m1 ∧ rspOf s.data = rspOf m1 + 8#64 ∧ Saved m1 s.data ∧
      s.data.df = false ∧ SameOutside s0.data.dmem s.data.dmem (scratchRet m1 S)) s0 := by
  refine At2.walkR hlift hpa hA (Absorb.cut_in h hS hA rfl rfl rfl) (cuts := Absorb.cuts)
    (jt := jumpTable ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code) Absorb.wC ⟨trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  obtain ⟨hpc', hrsp', hsv, -⟩ := hA.exit hm hpc (lim := Absorb.limF) Absorb.eR_ok
  exact ⟨hpc', hrsp', hsv, (df_leaf hm).trans hdf,
    Absorb.same_leaf (Absorb.apre_rt h) hS hA rfl hm Absorb.eR_ww⟩

/-- **`absorb`'s return from `cC`, confined** (`cC_exitR`), each step within `Rd` and `Wr`, which hold
`absorb`'s accesses. -/
theorem cC_exitIn {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, Absorb.absorbRd σ0 S m1 st np first xs q → Rd q)
    (hWr : ∀ q, Absorb.absorbWr σ0 S m1 st np first xs q → Wr q)
    (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1) (hS : Absorb.fsz ≤ S)
    {X : BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s0 : MachineState} (hA : AtF ka m1 Absorb.fsz σ0 S X Absorb.cC P g s0) (hdf : s0.data.df = false) :
    Eventually (SegStepIn Host.exe rt Rd Wr) (fun s ↦ s.pc = retOf m1 ∧ rspOf s.data = rspOf m1 + 8#64 ∧
      Saved m1 s.data ∧ s.data.df = false ∧ SameOutside s0.data.dmem s.data.dmem (scratchRet m1 S)) s0 :=
  cC_exitR (Absorb.lift_segIn hRd hWr) hpa h hS hA hdf

/-- **`absorb`'s return from `cC`, reading only its regions**: `cC_exitR` under any step relation that takes the
steps reading only `absorb`'s regions (`Absorb.absorbProt`: its frame, the builder, `memcpy`'s GOT slot) and
writing only its stack. -/
theorem cC_exitP {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (Absorb.absorbProt m1) (scratchRet m1 S) Host.exe s P → tr s P)
    (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1) (hS : Absorb.fsz ≤ S)
    {X : BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s0 : MachineState} (hA : AtF ka m1 Absorb.fsz σ0 S X Absorb.cC P g s0) (hdf : s0.data.df = false) :
    Eventually tr (fun s ↦ s.pc = retOf m1 ∧ rspOf s.data = rspOf m1 + 8#64 ∧ Saved m1 s.data ∧
      s.data.df = false ∧ SameOutside s0.data.dmem s.data.dmem (scratchRet m1 S)) s0 := by
  have hin : Absorb.cC.In (Absorb.absorbProt m1) (scratchRet m1 S) g := by
    intro r b n hb i hi
    change (Absorb.cC.regions g)[r]? = some (b, n) at hb
    have hreg : Absorb.cC.regions g = [(rspOf m1 - BitVec.ofNat 64 Absorb.fsz, Absorb.fsz + 8),
        (reg m1 .rdi, 328), (gotAddr "memcpy", 8)] := Absorb.rs3_regions hA rfl rfl (d := s0.data)
    rw [hreg] at hb
    match r, hb with
    | 0, hb =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨.inl (Runtime.inRange_add hi), fun _ ↦ Absorb.frame_scratchRet h hS hi⟩
    | 1, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨.inr (.inl (Runtime.inRange_add hi)), fun h ↦ (h (by simp [Absorb.cC])).elim⟩
    | 2, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨.inr (.inr (Runtime.inRange_add hi)), fun h ↦ (h (by simp [Absorb.cC])).elim⟩
  refine At2.walkR hlift hpa hA hin (cuts := Absorb.cuts)
    (jt := jumpTable ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code) Absorb.wC ⟨trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  obtain ⟨hpc', hrsp', hsv, -⟩ := hA.exit hm hpc (lim := Absorb.limF) Absorb.eR_ok
  exact ⟨hpc', hrsp', hsv, (df_leaf hm).trans hdf,
    Absorb.same_leaf (Absorb.apre_rt h) hS hA rfl hm Absorb.eR_ww⟩

end

/-! ## The sink closure's return -/

section

/-- **`absorb`'s return is the sink closure's**: from the closure's entry `m`, whose tail jump enters `absorb`
at `m1` (`Sink.Tail`), a return from `m1` with its callee-saved registers and mapped memory kept returns from
the closure, keeping them. -/
theorem ret_tail {m m1 : MachineData} (ht : Sink.Tail m m1) {s : MachineState}
    (h : s.pc = retOf m1 ∧ rspOf s.data = rspOf m1 + 8#64 ∧ Saved m1 s.data ∧ s.data.df = false) :
    s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Saved m s.data ∧ s.data.df = false := by
  obtain ⟨hpc, hrsp, ⟨hsv, hkept⟩, hdf⟩ := h
  refine ⟨hpc.trans (Sink.retOf_tail ht), hrsp.trans (by rw [Sink.rspOf_tail ht]), ⟨fun r hr => ?_, ?_⟩, hdf⟩
  · rw [hsv r hr]
    exact ht.2.2.2 r (by rintro rfl; exact absurd hr (by decide))
  · rw [← ht.1]; exact hkept

end

/-- `cXa`'s template reads no memory. -/
theorem cXa_memFree : MemFree Complete.cXa := by decide +kernel

/-- `cXa`'s words lie in `complete`'s frame (region `0`). -/
theorem cXa_words : ∀ w ∈ Complete.cXa.words, w.r = 0 ∧ w.off + w.n ≤ Complete.fsz + 8 := by decide +kernel

/-! ## The call after an arrival short of its unit -/

section
variable [Host] {rt : Runtime} {S : Nat} {Rd Wr : BitVec 64 → Prop} {m : MachineData} {st : MachineState}

/-- **A sink call right after a `lock xadd` that left its unit short**, entered at `m`, its accesses within `Rd`
and `Wr`: after the closure's tail jump to `absorb` at `m1` (with `absorb`'s precondition there, which reads only
`m1`), `absorb`'s call of `complete` from `C.m0` (`PreC`), whose weak returns land at `absorb`'s `cC`
(`Absorb.BackW`), the machine at `complete`'s `cXa` with any outer memory and only the direction flag known, the
counter's old value plus the arrival short of the unit; `absorb`'s regions but the builder's `OnceLock`
(`Absorb.absorbProtW`) as at `C.m0` and off `complete`'s stack, which with its return slot is within the call's;
`complete`'s accesses and `absorb`'s regions within `Rd`, `complete`'s writes and `absorb`'s stack within `Wr`.
The run from here reads no byte of the model. -/
def DoneRun (rt : Runtime) (S : Nat) (Rd Wr : BitVec 64 → Prop) (m : MachineData) (st : MachineState) : Prop :=
  ∃ (m1 : MachineData) (ka kq lanes : Nat) (σA : RtState) (st0 : Builder) (np up : BitVec 64)
    (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done0 : Nat → Bool) (first : Nat) (xs : List K)
    (C : Complete.Call) (Out : BitVec 64 → Prop) (Hc : (Nat → BitVec 64) → BitVec 64 → Prop)
    (g : Nat → BitVec 64),
    Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka ∧
    Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq ∧ Sink.Tail m m1 ∧
    AbsorbPreW rt S lanes σA st0 np up ups fp done0 first xs m1 ∧ Absorb.fsz ≤ S ∧ Complete.PreC C ∧
    (∀ s2 : MachineState, s2.pc = retOf C.m0 → rspOf s2.data = rspOf C.m0 + 8#64 →
      Absorb.BackW ka m1 σA S (Absorb.Xa m1 st0 np up ups fp) C.m0 s2) ∧
    At2 kq C.m0 Complete.fsz Out Hc Complete.cXa (fun _ d => d.df = false) g st ∧
    (g 44).toNat + (g 38).toNat < 2 ^ 64 ∧ (g 44).toNat + (g 38).toNat ≠ (g 31).toNat ∧
    (∀ a, Absorb.absorbProtW m1 a → st.data.dmem.get? a = C.m0.dmem.get? a ∧ ¬ scratch C.m0 C.S a) ∧
    (∀ q, scratchRet C.m0 C.S q → scratchRet m S q) ∧
    (∀ q, Complete.completeRd C q ∨ Absorb.absorbProt m1 q → Rd q) ∧
    (∀ q, Complete.completeWr C q ∨ scratchRet m1 S q → Wr q)

/-- **From `DoneRun` the call returns**: `complete`'s return (`cXa_exitR`), a weak return of `complete`
(`Absorb.RetW`) at `absorb`'s `cC` (`Absorb.BackW`), `absorb`'s epilogue (`cC_exitP`) and the closure's return
(`ret_tail`): the machine reaches the return from `m` with RSP `8` above, the callee-saved registers and mapped
memory kept, the direction flag clear and memory off the call's stack as at `st`; each step within `Rd` and
`Wr`. -/
theorem DoneRun.ret (h : DoneRun rt S Rd Wr m st) :
    Eventually (SegStepIn Host.exe rt Rd Wr) (fun s ↦ s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧
      Saved m s.data ∧ s.data.df = false ∧ SameOutside st.data.dmem s.data.dmem (scratchRet m S)) st := by
  obtain ⟨m1, ka, kq, lanes, σA, st0, np, up, ups, fp, done0, first, xs, C, Out, Hc, g, hpa, hpq, ht, hpre, hS,
    hp, hKw, hA, h64, hne, hprot, hsc, hRd, hWr⟩ := h
  have hdf : st.data.df = false := hA.p
  refine (cXa_exitR (c := C) (tr := SegStepIn Host.exe rt Rd Wr) (fun s P h ↦ Or.inl (Complete.lift_step0In
      (rt := rt) (fun q hq ↦ hRd q (.inl hq)) (fun q hq ↦ hWr q (.inl hq)) s P h)) hpq hp hA hdf h64 hne).bindR
    fun s2 ⟨hpc2, hrsp2, hsv2, hdf2, hmem2⟩ ↦ ?_
  have hw : Absorb.RetW (Absorb.absorbProtW m1) C.m0 s2.data :=
    ⟨hsv2, hdf2, fun a ha ↦ (hmem2 a (hprot a ha).2).trans (hprot a ha).1⟩
  obtain ⟨g', hA'⟩ := hKw s2 hpc2 hrsp2 hw
  refine (cC_exitP (tr := SegStepIn Host.exe rt Rd Wr) (fun s P h ↦ .inl (.inl (step1Acc_iff.mp
      (Kraken.Effects.AllAcc.mono (fun q hq ↦ hRd q (.inr hq)) (fun q hq ↦ hWr q (.inr hq)) h)))) hpa hpre hS hA'
      hA'.p).monoR
    fun s3 ⟨hpc3, hrsp3, hsv3, hdf3, hmem3⟩ ↦ ?_
  obtain ⟨h1, h2, h3, h4⟩ := ret_tail ht ⟨hpc3, hrsp3, hsv3, hdf3⟩
  refine ⟨h1, h2, h3, h4, fun q hq ↦ ?_⟩
  have hq1 : ¬ scratchRet m1 S q := by
    unfold scratchRet at hq ⊢
    rw [Sink.rspOf_tail ht]
    exact hq
  rw [hmem3 q hq1, hmem2 q fun h ↦ hq (hsc q (Finish.scratch_ret h))]

/-- **`DoneRun` survives a change of memory** that keeps mapped memory mapped and the call's stack, the
builder but its `OnceLock` and `memcpy`'s GOT slot (`SinkCodeSteps.stable`): `cXa` re-anchored on the same
entry (`At2.reanchorAt`; its template reads no memory, its words are on the call's stack), with all but its
regions as outer memory. -/
theorem DoneRun.stable (h : DoneRun rt S Rd Wr m st) {M' : DataMem} (hk : Kept st.data.dmem M')
    (hstk : ∀ q, scratchRet m S q → M'.get? q = st.data.dmem.get? q)
    (hbld : ∀ q, InRange (word m.dmem (reg m .rdi)) 328 q → ¬ Absorb.OnceB (word m.dmem (reg m .rdi)) q →
      M'.get? q = st.data.dmem.get? q)
    (hgot : ∀ q, InRange (gotAddr "memcpy") 8 q → M'.get? q = st.data.dmem.get? q) :
    DoneRun rt S Rd Wr m ⟨{ st.data with dmem := M' }, st.pc⟩ := by
  obtain ⟨m1, ka, kq, lanes, σA, st0, np, up, ups, fp, done0, first, xs, C, Out, Hc, g, hpa, hpq, ht, hpre, hS,
    hp, hKw, hA, h64, hne, hprot, hsc, hRd, hWr⟩ := h
  have h17 : g 17 = rspOf C.m0 - BitVec.ofNat 64 Complete.fsz := hA.fixed.base_eq
  have hreg : ∀ r, (Complete.cXa.regions g)[r]? = (Complete.rs2[r]?).map fun p : Nat × Nat => (g p.1, p.2) :=
    Cut.regions_get _ _
  -- the frame of `complete`, return slot included, is the call's stack
  have hfr : ∀ q, InRange (g 17) (Complete.fsz + 8) q → M'.get? q = st.data.dmem.get? q := fun q hq => by
    obtain ⟨i, hi, rfl⟩ : ∃ i < Complete.fsz + 8, q = g 17 + BitVec.ofNat 64 i := ⟨_, hq, eq_add_of_inRange hq⟩
    refine hstk _ (hsc _ ?_)
    rw [h17]
    exact hp.frame_scratch hi
  have hA' := At2.reanchorAt hA cXa_memFree (dA := C.m0.dmem) (H' := fun _ _ => True)
    (P' := fun _ d => d.df = false)
    (Out' := fun a => ¬ (InRange (g 17) (Complete.fsz + 8) a ∨ InRange (g 5) 328 a)) hk (hA.kept.trans hk)
    (fun a ha => absurd (.inl trivial) ha) (fun w hw i hi => ?_) hA.fixed.ret.symm (fun r b n hb _ i hi => ?_)
    (fun r hr => by simp [Complete.cXa] at hr) hA.p
  · refine ⟨m1, ka, kq, lanes, σA, st0, np, up, ups, fp, done0, first, xs, C, _, _, g, hpa, hpq, ht, hpre, hS,
      hp, hKw, hA', h64, hne, fun a ha => ⟨?_, (hprot a ha).2⟩, hsc, hRd, hWr⟩
    refine Eq.trans ?_ (hprot a ha).1
    rcases ha with ha | ⟨ha, ho⟩ | ha
    · obtain ⟨i, hi, rfl⟩ : ∃ i < Absorb.fsz + 8, a = rspOf m1 - BitVec.ofNat 64 Absorb.fsz + BitVec.ofNat 64 i :=
        ⟨_, ha, eq_add_of_inRange ha⟩
      refine hstk _ ?_
      have := Absorb.frame_scratchRet hpre hS hi
      unfold scratchRet at this ⊢
      rwa [← Sink.rspOf_tail ht]
    · rw [ht.2.2.1] at ha ho
      exact hbld a ha ho
    · exact hgot a ha
  · obtain ⟨hr, hn⟩ := cXa_words w hw
    rw [hr, Env.base_eq (env := Complete.cXa.envAt kq g st.data) (r := 0) (b := g 17) (n := Complete.fsz + 8)
      (by rw [show (Complete.cXa.envAt kq g st.data).regions = Complete.cXa.regions g from rfl, hreg]; rfl)]
    exact hfr _ (Runtime.inRange_add (by omega))
  · rw [hreg] at hb
    match r, hb with
    | 0, hb =>
      simp only [Complete.rs2, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact fun h => h (.inl (Runtime.inRange_add hi))
    | 1, hb =>
      simp only [Complete.rs2, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact fun h => h (.inr (Runtime.inRange_add hi))
    | r + 2, hb => simp [Complete.rs2] at hb

end

end

#guard_axioms cXa_exitR
#guard_axioms cC_exitR
#guard_axioms cC_exitP
#guard_axioms DoneRun.ret
#guard_axioms DoneRun.stable
#guard_axioms ret_tail

end ProverAsm.Commit.X64.Keep
