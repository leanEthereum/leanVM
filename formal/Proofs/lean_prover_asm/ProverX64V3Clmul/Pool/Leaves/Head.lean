module

public import ProverX64V3Clmul.Pool.Leaves.Regs
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Pool.Leaves.PadLoop
public meta import ProverX64V3Clmul.Pool.Leaves.PadLoop

/-!
# `build_leaves`' trampoline: from the entry to the claim's first task

`entry_at`: the entry is at the cut `entry` (the frame, the data word, `memcpy`'s GOT slot,
`F192::ONE`). `to_head`: the claim is not empty, so the walks from the entry, `k21` and `k24`
reach the task loop's head at the claim's first task, the output as at the entry (`Ph`).
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0

public section

/-- `F192::ONE`'s bytes, word by word: `1`, `0`, `0`. -/
theorem one_toBytes : (1 : LeanVM.Parameters.E).toBytes = (List.range 24).map oneByte := by
  heavy_decide

theorem one_word : ∀ o ∈ [0, 8, 16], ∀ i < 8,
    oneByte (o + i) = Sym.byteOf (BitVec.ofNat 64 (if o = 0 then 1 else 0)) i := by
  heavy_decide

theorem byteOf_eq (v : BitVec 64) (i : Nat) : Sym.byteOf v i = UInt8.ofNat (v.toNat / 256 ^ i) := by
  rw [Sym.byteOf, Nat.pow_mul]

/-- The entry's regions. -/
theorem entry_regions {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entry.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = fsz + 8) ∨ (r = 1 ∧ b = g 5 ∧ n = 8) ∨ (r = 2 ∧ b = g 18 ∧ n = 8) ∨
      (r = 3 ∧ b = g 19 ∧ n = 24) := by
  rw [Cut.regions_get, entry_rs] at h
  match r, h with
  | 0, h => simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h; exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  | 1, h => simp at h; exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
  | 2, h => simp at h; exact .inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))
  | 3, h => simp at h; exact .inr (.inr (.inr ⟨rfl, h.1.symm, h.2.symm⟩))
  | r + 4, h => simp at h

section
variable [Host] {k : Nat} {x : Ctx}

/-- A byte of `memcpy`'s GOT slot is off the claim's stack, the runtime and the output. -/
theorem Ok.gotOff (hx : Ok x) {i : Nat} (hi : i < 8) :
    ¬ scratchRet x.m0 x.S (gotAddr "memcpy" + BitVec.ofNat 64 i) ∧
      ¬ x.Out (gotAddr "memcpy" + BitVec.ofNat 64 i) := by
  have hne : ∀ p, GotApart p 1 → p ≠ gotAddr "memcpy" + BitVec.ofNat 64 i := fun p h he ↦
    h "memcpy" memcpy_mem i hi (by rw [he]; exact ProverAsm.Witness.X64.Tramp.inRange_one.mpr rfl)
  refine ⟨fun hs ↦ hne _ (hx.offRt _ (.inr hs)).2.1 rfl, ?_⟩
  rintro (h | h | h)
  · exact hne _ (hx.offRt _ (.inr (hx.lowRet h))).2.1 rfl
  · exact (hx.rtAt.2.2.1 _ memcpy_mem).2.2 i hi h
  · exact hne _ (hx.offRt _ (.inl (.inr h))).2.1 rfl

/-- `F192::ONE`'s bytes are inputs. -/
theorem Ok.oneIn (hx : Ok x) {i : Nat} (hi : i < 24) : x.y.inputs (addrOf oneL + BitVec.ofNat 64 i) :=
  hx.inv.2.2.2.2.1 i hi

/-- The data word's bytes are inputs. -/
theorem Ok.dataIn (hx : Ok x) {i : Nat} (hi : i < 8) : x.y.inputs (x.y.data + BitVec.ofNat 64 i) :=
  hx.inU (fun _ h ↦ R.data h) hi

theorem Ok.frameNotOut (hx : Ok x) {i : Nat} (hi : i < fsz + 8) : ¬ x.Out (x.fb + BitVec.ofNat 64 i) := by
  obtain ⟨e, hs⟩ := hx.frameByte hi
  rintro (h | h | h)
  · have := hx.fb_toNat
    have := hx.lo_toNat
    have := hx.big
    have := hx.rsp_toNat
    have e2 : (x.fb - x.lo).toNat = x.fb.toNat - x.lo.toNat := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    rw [e2] at h
    have := (inRange_iff (x := x.lo) (n := x.fb.toNat - x.lo.toNat) (by omega)).mp h
    omega
  · exact (hx.stackOff hs).1 h
  · exact hx.apart _ hs (.inr h)

theorem entry_wf (hx : Ok x) : (entry.envAt k (g0 x) x.m0).WFRo := by
  have hr := hx.reads0
  refine ⟨fun r b n h ↦ ?_, fun r b n h i hi ↦ ?_, fun r r' b b' n n' hro hne h h' ↦ ?_⟩
  · rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [g0_17]; exact hx.frameNoWrap
    · rw [g0_5 hx]; exact R.nwData hr
    · rw [g0_18]; exact (hx.rtAt.2.2.1 _ memcpy_mem).2.1
    · rw [g0_19]; exact hx.inv.2.2.2.2.2.1
  · show (x.m0.dmem.get? _).isSome
    rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [g0_17]; exact hx.stackMapped (hx.frameByte hi).2
    · rw [g0_5 hx]; exact (hx.inputOff (hx.dataIn hi)).1
    · rw [g0_18]; exact (hx.rtAt.2.2.1 _ memcpy_mem).1.1 i hi
    · rw [g0_19]; exact (hx.inputOff (hx.oneIn hi)).1
  · have hroE : (entry.envAt k (g0 x) x.m0).roRegions = [1, 2, 3] := rfl
    rw [hroE] at hro
    have hr0 : r = 0 := by
      rcases entry_regions h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rfl
      all_goals exact absurd (by simp) hro
    subst hr0
    rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨h01, -⟩ | ⟨h01, -⟩ | ⟨h01, -⟩
    rotate_left
    · exact absurd h01 (by decide)
    · exact absurd h01 (by decide)
    · exact absurd h01 (by decide)
    · rw [g0_17]
      have key : ∀ {b : BitVec 64} {n : Nat}, NoWrap b n → 0 < n →
          (∀ i < n, ¬ scratchRet x.m0 x.S (b + BitVec.ofNat 64 i)) →
          x.fb.toNat + (fsz + 8) ≤ b.toNat ∨ b.toNat + n ≤ x.fb.toNat := fun hnw hn hoff ↦
        frame_apart hx hnw hn hoff
      rcases entry_regions h' with ⟨rfl, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · exact absurd rfl hne
      · rw [g0_5 hx]
        exact key (R.nwData hr) (by decide) fun i hi ↦ (hx.inputOff (hx.dataIn hi)).2.1
      · rw [g0_18]
        exact key (hx.rtAt.2.2.1 _ memcpy_mem).2.1 (by decide) fun i hi ↦ (hx.gotOff hi).1
      · rw [g0_19]
        exact key hx.inv.2.2.2.2.2.1 (by decide) fun i hi ↦ (hx.inputOff (hx.oneIn hi)).2.1

/-- **The entry's regions are apart from the outer memory.** -/
theorem entry_out (hx : Ok x) {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entry.regions (g0 x))[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬ x.Out (b + BitVec.ofNat 64 i) := by
  rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · rw [g0_17]; exact hx.frameNotOut hi
  · rw [g0_5 hx]; exact hx.inputNotOut (hx.dataIn hi)
  · rw [g0_18]; exact (hx.gotOff hi).2
  · rw [g0_19]; exact hx.inputNotOut (hx.oneIn hi)

/-- The label words at the entry: `memcpy`'s address in its slot, `F192::ONE`'s words. -/
theorem entry_words (hx : Ok x) : ∀ w ∈ labW, ∀ i < w.n,
    x.m0.dmem.get? ((entry.envAt k (g0 x) x.m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (entry.envAt k (g0 x) x.m0)) i) := by
  have hb2 : (entry.envAt k (g0 x) x.m0).base 2 = gotAddr "memcpy" := by
    show ((entry.regions (g0 x))[2]?.map (·.1)).getD 0 = _
    rw [Cut.regions_get, entry_rs]; exact g0_18 (x := x)
  have hb3 : (entry.envAt k (g0 x) x.m0).base 3 = addrOf oneL := by
    show ((entry.regions (g0 x))[3]?.map (·.1)).getD 0 = _
    rw [Cut.regions_get, entry_rs]; exact g0_19 (x := x)
  have hone : ∀ j < 24, x.m0.dmem.get? (addrOf oneL + BitVec.ofNat 64 j) = some (oneByte j) := by
    intro j hj
    have := R.one hx.reads0 j (by rw [one_toBytes]; simpa using hj)
    rw [show addrOf ProverAsm.Contract.Bus.BalanceCallees.oneLabel = addrOf oneL from rfl] at this
    rw [this]
    simp [one_toBytes]
  intro w hw i hi
  simp only [labW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · simp only at hi ⊢
    rw [hb2, Nat.zero_add]
    have := WordAt.byte (hx.rtAt.2.2.1 _ memcpy_mem).1 hi
    rw [this, byteOf_eq]
    rfl
  all_goals
    simp only at hi ⊢
    rw [hb3, hone _ (by omega)]
    first
    | exact congrArg some (one_word 0 (by decide) i hi)
    | exact congrArg some (one_word 8 (by decide) i hi)
    | exact congrArg some (one_word 16 (by decide) i hi)

/-- **The entry**: the claim's state at the trampoline's address is at the cut `entry`. -/
theorem entry_at (hx : Ok x) :
    At2 k x.m0 fsz x.Out NoH entry (fun _ _ ↦ True) (g0 x) ⟨x.m0, Host.addrOf k⟩ :=
  At2.entry2 (entry_wf hx) (entry_words hx) (fun _ _ _ h _ hi ↦ entry_out hx h hi) trivial

end

end

end ProverX64V3Clmul.Pool.Leaves
