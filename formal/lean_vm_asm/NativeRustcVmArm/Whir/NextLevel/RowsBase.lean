module

public import NativeRustcVmArm.Whir.NextLevel.Ops
public import NativeRustcVmArm.Whir.RowsMove
public import NativeRustcVm.Arrays.ReadLemmas
public import NativeRustcVm.Layout.RepLemmas

/-!
# `next_level`: what the rows' batching needs

`H25`: the state at `b25`, the batched value at the frame's `8096`. Frame offsets (`loc_off`,
`loc_add`); frame ranges apart from each other (`apart_ll`), from the inputs apart from the stack
(`apart_lx`, `apart_xf`) and from the `WhirW` (`apart_lp`); a frame slice for a callee
(`locSlice`); the closure's words (`nextEnv_of`); the rounds read back (`roundsOf_of_roundsAt`).
-/

namespace NativeRustcVmArm.Whir.NextLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Vm.NextLevel

@[expose] public section

/-- At `b25`: the batched value `bt` at `8096`, the query weights' address (X22) and count
(X23). -/
structure H25 [Labels] (a : NativeRustcVm.Region) (level : Whir.Level) (m0 : MachineData) (xs ood : Array EW)
    (v lam : EW) (qs : Array UInt64) (bt : EW) (s9 : TState) (st : MachineData) : Prop where
  fr : NFr m0 st
  x19 : st.regs.X19 = m0.regs.X6
  x23 : st.regs.X23 = qs.size.toUInt64
  x22 : st.regs.X22.toBitVec = loc m0 688
  x24 : st.regs.X24.toBitVec = loc m0 200
  x26 : st.regs.X26 = v.c1
  x27 : st.regs.X27 = qs.size.toUInt64
  x29 : st.regs.X29.toBitVec = pA m0 + BitVec.ofNat 64 61360
  facts : Facts m0 st.dmem (F19 m0 xs ood v lam qs.size)
  pw : NativeRustcVm.EWsAt st.dmem (loc m0 688) (powers lam qs.size).toList
  bt : NativeRustcVm.EWAt st.dmem (loc m0 8096) bt
  size : xs.size = level.fold
  osize : ood.size = m0.regs.X5.toNat
  qsz : qs.size ≤ queryCap
  qbuf : NativeRustcVm.BufWordsAt st.dmem (qA m0) queryCap qs.toList
  ts : TStateAt st.dmem (tA m0) a s9

end

public section

theorem tob (x : BitVec 64) : (UInt64.ofBitVec x).toBitVec = x := rfl

theorem loc_off (m0 : MachineData) (o i : Nat) : off (loc m0 o) i = loc m0 (o + i) := by
  show _ + _ + _ = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem loc_add (m0 : MachineData) (o i : Nat) :
    loc m0 o + BitVec.ofNat 64 i = loc m0 (o + i) :=
  loc_off m0 o i

/-- The closure's word `i`. -/
theorem nextEnv_of {m m0 : MachineData} (h7 : m.regs.X7.toBitVec = loc m0 4368) {i : Nat}
    {u : UInt64} (hw : NativeRustcVm.WordAt m.dmem (loc m0 (4368 + 8 * i)) u) :
    nextEnv m i = u := by
  unfold nextEnv
  rw [h7, loc_add]
  exact NativeRustcVm.wordOf_of_wordAt hw

theorem roundsOf_succ (d : Mem 64) (p : BitVec 64) (n : Nat) :
    roundsOf d p (n + 1) =
      ⟨NativeRustcVm.ewOf d p, NativeRustcVm.ewOf d (p + BitVec.ofNat 64 16)⟩ ::
      roundsOf d (p + BitVec.ofNat 64 32) n := by
  unfold roundsOf
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  refine List.cons_eq_cons.mpr ⟨by simp, List.map_congr_left fun i _ ↦ ?_⟩
  simp only [Function.comp, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 4 <;> omega

/-- The rounds read back. -/
theorem roundsOf_of_roundsAt {d : Mem 64} {p : BitVec 64} {rs : List FoldRoundW}
    (h : RoundsAt d p rs) : roundsOf d p rs.length = rs := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih =>
    unfold RoundsAt at h
    rw [show roundEWs (r :: rs) = r.alpha :: r.beta :: roundEWs rs from rfl, ewsAt_cons,
      ewsAt_cons, off_off] at h
    obtain ⟨ha, hb, hr⟩ := h
    rw [List.length_cons, roundsOf_succ, NativeRustcVm.ewOf_of_ewAt ha,
      show p + BitVec.ofNat 64 16 = off p 16 from rfl, NativeRustcVm.ewOf_of_ewAt hb,
      show p + BitVec.ofNat 64 32 = off p (16 + 16) from rfl, ih hr]

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {rounds : Array FoldRoundW} {m0 : MachineData}

/-- Frame ranges apart. -/
theorem apart_ll (h : NextLevelPre a s level w rounds m0) {o n o' n' : Nat}
    (h1 : o + n ≤ 8208) (h2 : o' + n' ≤ 8208) (hd : o + n ≤ o' ∨ o' + n' ≤ o) :
    Apart (loc m0 o) n (loc m0 o') n' := by
  unfold Apart
  rw [loc_toNat (hN8 h) (by omega), loc_toNat (hN8 h) (by omega)]
  omega

theorem stk_nat (h : NextLevelPre a s level w rounds m0) :
    (stackBelow m0 nextLevelStack).toNat = m0.regs.SP.toNat - 11952 :=
  base_nat (by rw [stack_eq]; exact (geo h).hN)

/-- A frame range apart from what is apart from the entry's stack. -/
theorem apart_lx (h : NextLevelPre a s level w rounds m0) {x : BitVec 64} {n o k : Nat}
    (hx : Apart x n (stackBelow m0 nextLevelStack) nextLevelStack) (hok : o + k ≤ 8208) :
    Apart (loc m0 o) k x n := by
  have g := geo h
  unfold Apart at hx ⊢
  rw [stk_nat h, stack_eq] at hx
  rw [loc_toNat (hN8 h) (by omega)]
  have := g.hN
  omega

/-- What is apart from the entry's stack is apart from the frame. -/
theorem apart_xf (h : NextLevelPre a s level w rounds m0) {x : BitVec 64} {n : Nat}
    (hx : Apart x n (stackBelow m0 nextLevelStack) nextLevelStack) :
    Apart x n (base m0 8208) 8208 := by
  have := NativeRustcVm.Apart.symm (apart_lx h hx (o := 0) (k := 8208) le_rfl)
  rwa [show loc m0 0 = base m0 8208 from BitVec.add_zero _] at this

/-- Writes within the frame preserve the contents of an input outside the stack. -/
theorem sameAwayFrame (h : NextLevelPre a s level w rounds m0) {d d' : Mem 64} {x : BitVec 64}
    {n : Nat} (hs : SameOutside d d' (InRange (base m0 8208) 8208))
    (hx : WhirIn m0 x n nextLevelStack) : NativeRustcVm.Layout.Same d d' x n :=
  NativeRustcVm.Layout.Same.of_sameOutside hs fun _ hj hq ↦
    NativeRustcVm.Apart.not_inRange_add (apart_xf h hx.2) hx.1.2 (frNoWrap h) hj hq

/-- A frame range apart from bytes of the `WhirW`. -/
theorem apart_lp (h : NextLevelPre a s level w rounds m0) {o k j n : Nat} (hok : o + k ≤ 8208)
    (hj : j + n ≤ whirBytes) (hj' : j < whirBytes) :
    Apart (loc m0 o) k (pA m0 + BitVec.ofNat 64 j) n := by
  have g := geo h
  have hw : whirBytes = 83440 := rfl
  rw [hw] at hj hj'
  unfold Apart
  rw [loc_toNat (hN8 h) (by omega), toNat_off' (by have := g.pW; omega)]
  have := g.pS; have := g.hN
  omega

/-- A frame slice for a callee. -/
theorem locSlice (h : NextLevelPre a s level w rounds m0) {st : MachineData} (hf : NFr m0 st)
    {N' : Nat} (hle : 8208 + N' ≤ nextLevelStack) {o : Nat} {n : UInt64}
    (hon : o + 16 * n.toNat ≤ 8208) : SliceOk st (UInt64.ofBitVec (loc m0 o)) n N' :=
  locIn h hf hle hon

end

end

end NativeRustcVmArm.Whir.NextLevel
