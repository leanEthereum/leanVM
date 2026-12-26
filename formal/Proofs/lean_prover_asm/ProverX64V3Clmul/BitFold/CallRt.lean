module

public import Elf.X64.Sym.Cfg.RtKeep
public import ProverX64V3Clmul.BitFold.Inv
public import Elf.X64.Sym.Cfg.Call2
import Elf.X64.Sym.Cfg.RtPost

/-!
# `BitFold::new`, x86v3clmul: calls into the runtime

Every call is made with RSP at the frame's base (`c.base`), so the callee's stack of `S` bytes is the
outer memory below the frame:

- `rtPre_call`: the runtime's precondition at such a call, from `RtNow`;
- `scratch_out`, `safe_scratch`: the callee's stack is outer memory, and safe;
- `RtNow.alloc`: after an allocation that handed out a block, `RtNow` with the block live;
- `heapish_handed`: the bytes of a block handed out from the entry are heapish;
- `callEff_rt`: a call into the runtime (its `RtPost`) is a `CallEff` whose footprint is the runtime's
  memory, the callee's stack and the bytes that were not data memory.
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
    (hrt : RtNow c σ' bl d) (hd : rspOf d = c.base) (hk : KeptOff c.σ.own c.m0.dmem d.dmem) :
    RtPre c.rt c.S σ' d := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hF := frameSize_eq
  have hS : c.n = frameSize + c.S := rfl
  refine ⟨⟨?_, ?_, fun i hi => ?_⟩, hrt.at'.1, hrt.at'.2.1, fun p hp => (he.safe_scratch hrt.own hd hp).1,
    hrt.at'.2.2, fun l hl i hi h => (he.safe_scratch hrt.own hd h).2 ⟨l, hl, i, hi, rfl⟩⟩
  · rw [hd, h4]; omega
  · rw [hd, h4]; omega
  · rw [hd, he.base_sub]
    refine hk _ (he.scr _ ?_) (he.stack.2.2 i (by omega))
    unfold scratchRet InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

end Entry

omit [Kraken.Labels] in
/-- A byte unmapped now is heapish. -/
theorem heapish_of_none {d : DataMem} (hk : KeptOff c.σ.own c.m0.dmem d) {a : BitVec 64} (h : (d.get? a).isNone) :
    Heapish c a := by
  by_cases ho : c.σ.own a
  · exact .inl ho
  · refine .inr ?_
    unfold Unm
    cases h0 : c.m0.dmem.get? a
    · rfl
    · have := hk a ho (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp h] at this; cases this

omit [Kraken.Labels] in
/-- The bytes of a block handed out from the entry are heapish. -/
theorem heapish_handed {σ' : RtState} {d : MachineData} {b : BitVec 64} {n : Nat}
    (h : Handed c.n c.σ σ' (fun _ ↦ False) c.m0 d b n) : ∀ i < n, Heapish c (b + BitVec.ofNat 64 i) :=
  fun i hi => ((h.2.2 i hi).1).elim .inl fun h => h.elim .inr False.elim

/-- **After an allocation**: `malloc` from `d1` handed out `p`, `n` bytes,
and took the runtime from `σ'` to `σ''`; `RtNow` with the block live. -/
theorem RtNow.alloc (he : Entry c) {σ' σ'' : RtState} {bl : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} (hrt : RtNow c σ' bl d1)
    (hk : KeptOff c.σ.own c.m0.dmem d1.dmem) (hpost : RtPost c.rt c.S σ' σ'' (fun _ ↦ False) d1 d2)
    {p : BitVec 64} {n : Nat} (hH : Handed c.S σ' σ'' (fun _ ↦ False) d1 d2 p n)
    (hlive : σ''.live = (p, n) :: σ'.live) : RtNow c σ'' ((p, n) :: bl) d2 := by
  have hown : ∀ q, σ''.own q → Heapish c q := fun q hq => by
    rcases hpost.2.2.2.2.1 q hq with h | h | h
    · exact hrt.own q h
    · exact heapish_of_none hk h
    · exact h.elim
  refine ⟨hpost.rtAt, hown, ⟨hpost.2.2.2.2.2.2.1.trans hrt.threads.1, hpost.2.2.2.2.2.2.2.trans hrt.threads.2⟩,
    by rw [hlive, hrt.live]; rfl,
    fun b hb => ?_⟩
  simp only [List.mem_cons] at hb
  rcases hb with rfl | hb
  · refine ⟨hH.1, hH.2.1, fun i hi => ?_⟩
    obtain ⟨ho, hno, -⟩ := hH.2.2 i hi
    have hh : Heapish c (p + BitVec.ofNat 64 i) := by
      rcases ho with h | h | h
      · exact hrt.own _ h
      · exact heapish_of_none hk h
      · exact h.elim
    exact ⟨hh.elim .inl fun h => .inr (.inl h), hno, he.not_scratchRet_of_heapish hh⟩
  · obtain ⟨-, h2, h3⟩ := hrt.handed b hb
    have hbl : b ∈ σ''.live := by
      rw [hlive, hrt.live]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hb)
    exact ⟨(hpost.2.2.1.2.2 b hbl).1, h2, fun i hi => ⟨(h3 i hi).1, hpost.2.2.1.1 b hbl i hi, (h3 i hi).2.2⟩⟩

/-- The footprint of a call into the runtime at `σ'` from `d1`. -/
def rtFoot (c : Call) (σ' : RtState) (d1 : MachineData) (a : BitVec 64) : Prop :=
  σ'.own a ∨ scratch d1 c.S a ∨ False ∨ (d1.dmem.get? a).isNone

/-- **A call into the runtime is a `CallEff`**: from `d1` (RSP the frame's base, `RtNow`), its
`RtPost` with nothing given; the caller's regions mapped and none of their bytes the runtime's or on
the callee's stack. -/
theorem callEff_rt (he : Entry c) {σ' σ'' : RtState} {bl : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} (hrt : RtNow c σ' bl d1) (hd : rspOf d1 = c.base)
    (hk0 : KeptOff c.σ.own c.m0.dmem d1.dmem) (hpost : RtPost c.rt c.S σ' σ'' (fun _ ↦ False) d1 d2)
    {E : Env} {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, ¬σ'.own (b + BitVec.ofNat 64 i) ∧ ¬scratch d1 c.S (b + BitVec.ofNat 64 i)) :
    CallEff E (Out c) c.m0 B g' p clim (rtFoot c σ' d1) d1 d2 (rtRel c.σ.own) where
  frame := hpost.2.2.2.1.mono fun a h => .inr (.inl h)
  rc a h := by
    rcases h with h | h | h | h
    · exact (hrt.own a h).elim (fun h => .inl (.inl h)) .inr
    · exact .inl (he.scratch_out hd h)
    · exact h.elim
    · exact (heapish_of_none hk0 h).elim (fun h => .inl (.inl h)) .inr
  apart r b n hr i hi h := by
    rcases h with h | h | h | h
    · exact (happ r b n hr i hi).1 h
    · exact (happ r b n hr i hi).2 h
    · exact h
    · have := hmapped r b n hr i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  kept := hpost.1.2.map_rt fun q h => h.elim (fun h => ⟨.inl h, hrt.own q h⟩) False.elim
  saved := hpost.1.1

/-- A byte of a clean region is not on the callee's stack below the frame. -/
theorem Entry.not_scratch_clean (he : Entry c) {d : MachineData} (hd : rspOf d = c.base)
    {b : BitVec 64} {n : Nat} (hc : Clean c b n) {i : Nat} (hi : i < n) :
    ¬scratch d c.S (b + BitVec.ofNat 64 i) := fun h => hc.2.2 i hi (he.scratch_out hd h)

end

end ProverX64V3Clmul.BitFold
