module

public import ProverX64V3Clmul.BitFold.Inv

/-!
# `BitFold::new`, x86v3clmul: calls into the runtime

Every call is made with RSP at the frame's base (`c.base`), so the callee's stack of `S` bytes is the
outer memory below the frame:

- `rtPre_call`: the runtime's precondition at such a call, from `RtNow`;
- `scratch_out`, `safe_scratch`: the callee's stack is outer memory, and safe;
- `RtNow.alloc`: after an allocation that handed out a block, `RtNow` with the block live;
- `heapish_handed`: the bytes of a block handed out from the entry are heapish.
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

public section

variable [Kraken.Labels] {c : Call}

namespace Entry

variable (he : Entry c)
include he

theorem base_sub : c.base - BitVec.ofNat 64 c.S = rspOf c.m0 - BitVec.ofNat 64 c.n := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hF := frameSize_eq
  have hS : c.n = frameSize + c.S := rfl
  apply BitVec.eq_of_toNat_eq
  rw [h3, BitVec.toNat_sub, BitVec.toNat_ofNat, h4]
  omega

/-- A heapish byte is not on the call's stack or its return address. -/
theorem not_scratchRet_of_heapish {a : BitVec 64} (h : Heapish c a) : ¬scratchRet c.m0 c.n a := by
  intro hs
  rcases h with h | h
  · exact he.scr a hs h
  · obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
    unfold scratchRet at hs
    rw [inRange_iff (by rw [h3]; omega), h3] at hs
    have := he.stack.2.2 ((a - (rspOf c.m0 - BitVec.ofNat 64 c.n)).toNat) (by
      rw [BitVec.toNat_sub, h3]; omega)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    exact absurd this (by decide)

/-- The callee's stack, below the frame's base, is outer memory. -/
theorem scratch_out {d : MachineData} (hd : rspOf d = c.base) {a : BitVec 64}
    (h : scratch d c.S a) : Out c a := by
  unfold scratch at h
  rw [hd, he.base_sub] at h
  exact .inr h

/-- The callee's stack is in the function's stack. -/
theorem scratch_sub {d : MachineData} (hd : rspOf d = c.base) {a : BitVec 64}
    (h : scratchRet d c.S a) : scratchRet c.m0 c.n a := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hF := frameSize_eq
  have hS : c.n = frameSize + c.S := rfl
  unfold scratchRet at h ⊢
  rw [hd, he.base_sub] at h
  rw [inRange_iff (by rw [h3]; omega), h3] at h ⊢
  omega

/-- The callee's stack is safe. -/
theorem safe_scratch {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p) {d : MachineData}
    (hd : rspOf d = c.base) {a : BitVec 64} (h : scratchRet d c.S a) : Safe σ' a := by
  refine ⟨fun ho => he.not_scratchRet_of_heapish (hown a ho) (he.scratch_sub hd h),
    fun ⟨l, hl, i, hi, he'⟩ => he.gotOff l hl i hi ?_⟩
  rw [← he']
  exact he.scratch_sub hd h

/-- **The runtime's precondition at a call** from the frame's base. -/
theorem rtPre_call {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : RtNow c σ' bl d) (hd : rspOf d = c.base) (hk : Kept c.m0.dmem d.dmem) :
    RtPre c.rt c.S σ' d := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hF := frameSize_eq
  have hS : c.n = frameSize + c.S := rfl
  refine ⟨⟨?_, ?_, fun i hi => ?_⟩, hrt.at'.1, hrt.at'.2.1, fun p hp => (he.safe_scratch hrt.own hd hp).1,
    hrt.at'.2.2, fun l hl i hi h => (he.safe_scratch hrt.own hd h).2 ⟨l, hl, i, hi, rfl⟩⟩
  · rw [hd, h4]; omega
  · rw [hd, h4]; omega
  · rw [hd, he.base_sub]
    exact hk _ (he.stack.2.2 i (by omega))

end Entry

omit [Kraken.Labels] in
theorem unm_of_kept {d0 d1 : DataMem} (hk : Kept d0 d1) {a : BitVec 64} (h : (d1.get? a).isNone) :
    (d0.get? a).isNone := by
  cases h0 : d0.get? a with
  | none => rfl
  | some _ =>
    have := hk a (by rw [h0]; rfl)
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

omit [Kraken.Labels] in
/-- The bytes of a block handed out from the entry are heapish. -/
theorem heapish_handed {σ' : RtState} {d : MachineData} {b : BitVec 64} {n : Nat}
    (h : Handed c.n c.σ σ' (fun _ ↦ False) c.m0 d b n) : ∀ i < n, Heapish c (b + BitVec.ofNat 64 i) :=
  fun i hi => ((h.2.2 i hi).1).elim .inl fun h => h.elim .inr False.elim

/-- **After an allocation**: `malloc` from `d1` handed out `p`, `n` bytes,
and took the runtime from `σ'` to `σ''`; `RtNow` with the block live. -/
theorem RtNow.alloc (he : Entry c) {σ' σ'' : RtState} {bl : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} (hrt : RtNow c σ' bl d1)
    (hk : Kept c.m0.dmem d1.dmem) (hpost : RtPost c.rt c.S σ' σ'' (fun _ ↦ False) d1 d2)
    {p : BitVec 64} {n : Nat} (hH : Handed c.S σ' σ'' (fun _ ↦ False) d1 d2 p n)
    (hlive : σ''.live = (p, n) :: σ'.live) : RtNow c σ'' ((p, n) :: bl) d2 := by
  have hk2 : Kept d1.dmem d2.dmem := hpost.1.2
  have hown : ∀ q, σ''.own q → Heapish c q := fun q hq => by
    rcases hpost.2.2.2.2.1 q hq with h | h | h
    · exact hrt.own q h
    · exact .inr (unm_of_kept hk h)
    · exact h.elim
  refine ⟨⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2⟩, hown, by rw [hlive, hrt.live]; rfl,
    fun b hb => ?_⟩
  simp only [List.mem_cons] at hb
  rcases hb with rfl | hb
  · refine ⟨hH.1, hH.2.1, fun i hi => ?_⟩
    obtain ⟨ho, hno, -⟩ := hH.2.2 i hi
    have hh : Heapish c (p + BitVec.ofNat 64 i) := by
      rcases ho with h | h | h
      · exact hrt.own _ h
      · exact .inr (unm_of_kept hk h)
      · exact h.elim
    exact ⟨hh.elim .inl fun h => .inr (.inl h), hno, he.not_scratchRet_of_heapish hh⟩
  · obtain ⟨h1, h2, h3⟩ := hrt.handed b hb
    refine ⟨mapped_kept hk2 h1, h2, fun i hi => ⟨(h3 i hi).1, ?_, (h3 i hi).2.2⟩⟩
    have hbl : b ∈ σ''.live := by
      rw [hlive, hrt.live]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hb)
    exact hpost.2.2.1.1 b hbl i hi

end

end ProverX64V3Clmul.BitFold
