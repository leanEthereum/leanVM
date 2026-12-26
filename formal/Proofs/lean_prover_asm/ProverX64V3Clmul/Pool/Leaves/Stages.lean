module

public import ProverX64V3Clmul.Pool.Leaves.Step

/-!
# `build_leaves`' trampoline: the stages in the frame

The three stages are bytes of the frame from `192` (`stage16`, `128` slots), `3264` (`stage4`,
`512`) and `15552` (`stage`, `2048`), above the words a walk writes (`[0, 192)`).

- `SlotsAt.keep`: slots survive a change of memory that misses them;
- `slotsAt_fresh`: unwritten slots of a mapped range;
- `StAt.low`: a leaf's writes below the stages keep the model's state in memory;
- `stAt_fresh`: a task's first chunk, from the output before the task.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Levels Stages chunk)

public section

theorem lenOf_le (y : LeavesJob) (t : Nat) : lenOf y t ≤ 2048 := Nat.min_le_left _ _

/-- **Slots survive a change of memory that misses them.** -/
theorem SlotsAt.keep {d d' : DataMem} {a : BitVec 64} {xs : Array (Option LeanVM.Parameters.E)}
    (h : SlotsAt d a xs) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ i < 24 * xs.size, ¬ W (a + BitVec.ofNat 64 i)) : SlotsAt d' a xs := by
  obtain ⟨hnw, hm, hb⟩ := h
  refine ⟨hnw, fun i hi ↦ by rw [hs _ (hW i hi)]; exact hm i hi, fun i hi v hv j hj ↦ ?_⟩
  have hl : v.toBytes.length = 24 := eLen v
  have e : off a (24 * i) + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (24 * i + j) := by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e, hs _ (hW _ (by omega)), ← e]
  exact hb i hi v hv j hj

/-- **Unwritten slots** of a range mapped and not wrapping. -/
theorem slotsAt_fresh {d : DataMem} {a : BitVec 64} {xs : Array (Option LeanVM.Parameters.E)}
    (hn : ∀ i (h : i < xs.size), xs[i] = none) (hnw : NoWrap a (24 * xs.size)) (hm : Mapped d a (24 * xs.size)) :
    SlotsAt d a xs :=
  ⟨hnw, hm, fun i hi v hv ↦ by rw [hn i hi] at hv; cases hv⟩

theorem size_extract_rep {n m : Nat} (h : m ≤ n) :
    ((Array.replicate n (none : Option LeanVM.Parameters.E)).extract 0 m).size = m := by
  simp only [Array.size_extract, Array.size_replicate]; omega

theorem get_extract_rep {n m i : Nat} (h : i < ((Array.replicate n (none : Option LeanVM.Parameters.E)).extract 0 m).size) :
    ((Array.replicate n (none : Option LeanVM.Parameters.E)).extract 0 m)[i] = none := by
  simp

section
variable [Host] {x : Ctx}

/-- Bytes `[o, o + n)` of the frame, inside `[0, fsz)`: mapped at the entry, not wrapping. -/
theorem Ok.framePart (hx : Ok x) {o n : Nat} (h : o + n ≤ fsz) :
    NoWrap (off x.fb o) n ∧ Mapped x.m0.dmem (off x.fb o) n ∧
      ∀ i < n, scratchRet x.m0 x.S (off x.fb o + BitVec.ofNat 64 i) := by
  have hnw := hx.frameNoWrap
  refine ⟨?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · unfold NoWrap at hnw ⊢
    rw [off, toNat_add_ofNat _ _ (by omega)]; omega
  · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hx.stackMapped (hx.frameByte (by omega)).2
  · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (hx.frameByte (by omega)).2

/-- A byte of the frame from `192` on is not one of the first `192`. -/
theorem Ok.notLow (hx : Ok x) {o i : Nat} (ho : 192 ≤ o) (h : o + i < fsz + 8) :
    ¬ InRange x.fb 192 (off x.fb o + BitVec.ofNat 64 i) := by
  have hnw := hx.frameNoWrap
  unfold NoWrap at hnw
  rw [inRange_iff (by omega), off, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **Writes below the stages keep the model's state in memory.** -/
theorem StAt.low (hx : Ok x) {t : Nat} {st : Levels × Stages} {d d' : MachineData} (h : StAt x t st d)
    (hs : SameOutside d.dmem d'.dmem (InRange x.fb 192)) : StAt x t st d' := by
  have hl := lenOf_le x.y t
  have hf : fsz = 64752 := rfl
  obtain ⟨hlv, h1, h2, h3⟩ := h
  refine ⟨fun p hp ↦ ?_, SlotsAt.keep h1 hs fun i hi ↦ ?_, SlotsAt.keep h2 hs fun i hi ↦ ?_,
    SlotsAt.keep h3 hs fun i hi ↦ ?_⟩
  · rw [hs p fun hin ↦ ?_]
    · exact hlv p hp
    · have hnw := hx.frameNoWrap
      unfold NoWrap at hnw
      exact hx.apart p (hx.frameRet ((inRange_iff (by omega)).mp hin).1 (by
        have := ((inRange_iff (by omega)).mp hin).2; omega)) (.inr hp)
  all_goals
    simp only [Array.size_extract] at hi
    exact hx.notLow (by decide) (by omega)

/-- **A leaf that writes only the frame's words below the stages.** -/
theorem Ok.lowWrites {k : Nat} (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out H c P g st (rtRel x.σ0.own)) (hr0 : c.rs[0]? = some (17, fsz + 8))
    {S : SState} {d' : MachineData} (hm : Match (c.envAt k g st.data) S d') (hw : writesWithin S limW = true) :
    SameOutside st.data.dmem d'.dmem (InRange x.fb 192) ∧ Kept st.data.dmem d'.dmem := by
  have h17 : g 17 = x.fb := by
    have := hA.fixed.base
    simp only [Ctx.fb, Ctx.rsp0]
    rw [← this, BitVec.add_sub_cancel]
  have hnw := hx.frameNoWrap
  unfold NoWrap at hnw
  have hf : fsz = 64752 := rfl
  refine ⟨(hm.sameOutside_within hA.wf hw).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_, hm.kept_ro hA.wf⟩
  simp only [List.mem_singleton] at hq
  subst hq
  obtain ⟨rfl, rfl⟩ := region0 hr0 hb
  rw [h17] at h1 h2
  rw [inRange_iff (by omega)]
  simp only at h1 h2
  omega

/-- A leaf writing below the stages keeps the runtime, the stages and the output. -/
theorem Ok.lowKeep {k : Nat} (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out H c P g st (rtRel x.σ0.own)) (hr0 : c.rs[0]? = some (17, fsz + 8))
    {S : SState} {d' : MachineData} (hm : Match (c.envAt k g st.data) S d') (hw : writesWithin S limW = true)
    (hrt : Rt x st.data) {t : Nat} {sm : Levels × Stages} (hst : StAt x t sm st.data) :
    Rt x d' ∧ StAt x t sm d' := by
  obtain ⟨hs, hk⟩ := hx.lowWrites hA hr0 hm hw
  have hnw := hx.frameNoWrap
  unfold NoWrap at hnw
  have hf : fsz = 64752 := rfl
  have hs' : SameOutside st.data.dmem d'.dmem (scratchRet x.m0 x.S) := hs.mono fun a h ↦ by
    have := (inRange_iff (by omega)).mp h
    exact hx.frameRet this.1 (by omega)
  exact ⟨(hx.stackKeep hs' hk hrt).1, StAt.low hx hst hs⟩

end

/-- **A task's fresh stages**, from slot `0` to `m`: slots of a mapped range. -/
theorem slotsAt_rep {d : DataMem} {a : BitVec 64} {n m : Nat} (h : m ≤ n) (hnw : NoWrap a (24 * m))
    (hm : Mapped d a (24 * m)) : SlotsAt d a ((Array.replicate n (none : Option LeanVM.Parameters.E)).extract 0 m) :=
  slotsAt_fresh (fun _ hi ↦ get_extract_rep hi) (by rw [size_extract_rep h]; exact hnw)
    (by rw [size_extract_rep h]; exact hm)

section
variable [Host] {x : Ctx}

/-- **A task's first chunk**: fresh levels over the memory before the task, fresh stages. -/
theorem Ok.stAt_fresh (hx : Ok x) {t : Nat} {d : MachineData} (hk : KeptRel (rtRel x.σ0.own) x.m0.dmem d.dmem)
    (hm : MemT x t d) : StAt x t (stC x.y t 0) d := by
  have hl := lenOf_le x.y t
  have hf : fsz = 64752 := rfl
  have hfit : ∀ l < 3, ∀ s < 3, NoWrap (x.y.bases l s) (24 * x.y.levelLen l s) :=
    fun l hl s hs ↦ (hx.inv.2.2.2.2.2.2.2.2.2 l hl s hs).2.1
  refine ⟨lvAt_none hfit hm, ?_, ?_, ?_⟩
  · obtain ⟨a, -, b⟩ := hx.framePart (o := 15552) (n := 24 * lenOf x.y t) (by omega)
    exact slotsAt_rep (by show _ ≤ 2048; omega) a fun i hi ↦ hx.stackKept hk (b i hi)
  · obtain ⟨a, -, b⟩ := hx.framePart (o := 3264) (n := 24 * (lenOf x.y t / 4)) (by omega)
    exact slotsAt_rep (by show _ ≤ 2048 / 4; omega) a fun i hi ↦ hx.stackKept hk (b i hi)
  · obtain ⟨a, -, b⟩ := hx.framePart (o := 192) (n := 24 * (lenOf x.y t / 16)) (by omega)
    exact slotsAt_rep (by show _ ≤ 2048 / 16; omega) a fun i hi ↦ hx.stackKept hk (b i hi)

end

end

end ProverX64V3Clmul.Pool.Leaves
