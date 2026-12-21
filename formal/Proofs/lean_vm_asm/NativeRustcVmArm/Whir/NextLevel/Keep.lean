module

public import NativeRustcVmArm.Whir.NextLevel.Exit

/-! Memory facts kept across next-level blocks and calls. -/

namespace NativeRustcVmArm.Whir.NextLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Vm.NextLevel

public section

/-- Updating the unused next slot does not change the represented WHIR state. -/
theorem state_prefix {d d' : Mem 64} {p : BitVec 64} {w : WhirStateW}
    (hw : WhirStateAt d p w)
    (he : Agree d d' p (760 + 2576 * w.glued.size) fun _ ↦ False) : WhirStateAt d' p w := by
  have sub (o n : Nat) (hle : o + n ≤ 760 + 2576 * w.glued.size) :
      Agree d d' (off p o) n fun _ ↦ False := agree_sub he hle fun _ _ ↦ id
  refine ⟨?_, ?_, hw.glued_le, ?_, ?_⟩
  · exact ewAt_of_agree (by simpa only [off_zero] using sub 0 24 (by omega)) le_rfl hw.claim
  · exact bufEWAt_of_agree (sub 24 728 (by omega)) (by decide) hw.alphas
  · exact wordAt_of_agree (sub 752 8 (by omega)) le_rfl hw.glued_len
  · intro i hi
    have hle : 760 + 2576 * i + 2576 ≤ 760 + 2576 * w.glued.size := by
      have := Nat.mul_le_mul_left 2576 (Nat.succ_le_of_lt hi)
      rw [Nat.mul_succ] at this
      omega
    exact gluedAt_of_agree (sub (760 + 2576 * i) 2576 hle) (hw.glued i hi)

section
variable [Kraken.Labels] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m0 : MachineData}

/-- A frame byte is apart from both transcript areas. -/
theorem frame_not_t (h : NextLevelPre a s level w m0) {q : BitVec 64}
    (hq : InRange (base m0 272) 272 q) :
    ¬InRange (tA m0) tstateBytes q ∧ ¬InRange a.addr a.size q := by
  have c := ctx h
  exact ⟨fun ht ↦ c.frame_outs q (Or.inl ht) hq,
    fun ha ↦ NativeRustcVm.Apart.not_inRange
      (NativeRustcVmArm.Ring.apart_frame c.hN (by decide) c.tok.2.1)
      c.fp.2.1.2 (frNoWrap h) ha hq⟩

/-- **The `TState` across a block** writing the frame. -/
theorem tsB (h : NextLevelPre a s level w m0) {d d' : Mem 64} {s' : TState}
    (hk : Kept d d') (hs : SameOutside d d' (InRange (base m0 272) 272))
    (hts : TStateAt d (tA m0) a s') : TStateAt d' (tA m0) a s' :=
  hts.frame hk (fun _ hq ↦ frame_not_t h hq) hs

/-- **Frame bytes across a call** writing its stack, the frame's `n'` bytes at `o'` and the
outputs. -/
theorem keepC (c : TCtx m0 272 nextLevelStack (tA m0) a (outs m0)) {st : MachineData}
    (hf : NFr m0 st) {N' o' n' : Nat} (hle : 272 + N' ≤ nextLevelStack) (ho' : o' + n' ≤ 272)
    {d' : Mem 64} (hs : SameOutside st.dmem d' fun q ↦ InRange (stackBelow st N') N' q ∨
      InRange (loc m0 o') n' q ∨ outs m0 q)
    {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 272)
    (hd : o + bs.length ≤ o' ∨ o' + n' ≤ o) (hb : NativeRustcVm.BytesAt st.dmem (loc m0 o) bs) :
    NativeRustcVm.BytesAt d' (loc m0 o) bs :=
  hf.bytes_keep c.hN c.frame_outs hle ho' hs ho hd hb

end

/-- **Frame bytes across a block** whose writes miss them. -/
theorem keepB [Kraken.Labels] {m0 st m : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (Env.ofMachine st ((base m0 272, 272) :: rs)) S m)
    (hwf : (Env.ofMachine st ((base m0 272, 272) :: rs)).WF) {o n : Nat}
    (hmiss : missFrame S o n = true) (ho : o + n ≤ 272) {bs : List UInt8} (hl : bs.length = n)
    (hb : NativeRustcVm.BytesAt st.dmem (loc m0 o) bs) :
    NativeRustcVm.BytesAt m.dmem (loc m0 o) bs :=
  bytes_block hm hwf rfl hmiss ho hl hb

end

end NativeRustcVmArm.Whir.NextLevel
