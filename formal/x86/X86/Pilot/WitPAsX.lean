module

public import X86.Pilot.WitPAsTr
public import X86.Pilot.WitPAsPre
public import X86.Pilot.WitPGrNKit

/-!
# `Witness::prove`'s `add_scalar` call: what it writes and keeps

`AsC`: a call of `add_scalar` from a call site reached from a cut by a walk writing the return address (`CS m 8`),
`ps` in RDI, back with its postcondition. Its writes (`as_fr`): the callee's stack window, bytes not data memory at
the call, the registry (`CX`), `ps`'s bytes from 24 to 256, the stream's old block (`SBk` at the cut). The new block
lies in the old one or was not data memory at the call (`as_new`). `as_keep`: a data byte outside them kept;
`as_live`: its registry entry too.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' psOf PSOk PsBytes)
open X86.Pilot.StackOpenHead (MkBytes StBytes)
open X86.Pilot.ConstraintsProveCuts (SBk MBk PsCap)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_ps bd_gone aG stkR nb2 mapped_get none_of_kept)

@[expose] public section

theorem add_sq (p q : BitVec 64) : p + BitVec.ofNat 64 (q - p).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem inR_self {p : BitVec 64} {n : Nat} (h : 0 < n) : InRange p n p := by
  unfold InRange
  rw [BitVec.sub_self, BitVec.toNat_zero]
  exact h

section
variable [XHostV] [AllocModel]

/-- **An `add_scalar` call** from a call site reached from the cut `st` by a walk writing the return address, `ps`
in RDI, back with `d2`. -/
structure AsC (m : MachineData) (st st1 : MachineState) (d2 : MachineData) : Prop where
  cs : CS m 8 st st1
  rdi : reg st1.data .rdi = psP m
  post : AddScalar.Post st1.data d2

omit [XHostV] in
/-- `add_scalar`'s writes: its stack window, bytes not data memory at the call, the registry, `ps` from 24 to 256,
the stream's old block. -/
def AsX (m : MachineData) (d : DataMem) (d1 : MachineData) (q : BitVec 64) : Prop :=
  CX m 32 0 (stack + 384) d1 q ∨ InRange (psP m + BitVec.ofNat 64 24) 232 q ∨ SBk d (psP m) q

omit [XHostV] in
theorem as_v {m : MachineData} {st st1 : MachineState} {d2 : MachineData} (h : AsC m st st1 d2) :
    AddScalar.vOf st1.data = at' (psP m) 232 := by
  unfold AddScalar.vOf AddScalar.selfOf at'
  rw [h.rdi]

omit [XHostV] [AllocModel] in
/-- A byte of the stream's block was not data memory at the entry or lay in the prover state's old blocks. -/
theorem sbk_sfr {m : MachineData} {d : DataMem} (hz : SFr m d) {q : BitVec 64} (h : SBk d (psP m) q) :
    m.dmem.get? q = none ∨ PsBlocks m q := by
  unfold SBk at h
  have hc : capAt d (at' (psP m) 232) ≠ 0 := fun h0 => by rw [h0] at h; unfold InRange at h; omega
  have := hz hc (q - ptrAt d (at' (psP m) 232)).toNat (by unfold InRange at h; omega)
  rwa [add_sq] at this

/-- A stack byte is not in the stream's block. -/
theorem stk_notS {C : Callees} {R : Rep C} {K : Nat} (hK : 32 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {d : DataMem} (hz : SFr m d) {q : BitVec 64} (hs : InRange (Stack K m).1 (Stack K m).2 q) :
    ¬SBk d (psP m) q := fun hx =>
  (sbk_sfr hz hx).elim (fun h => by
      have := mapped_get (stkR hpre hK).1 hs
      rw [h] at this; exact absurd this (by decide))
    (hpre.stkB q hs)

/-- A byte of the prover state is not in the stream's block. -/
theorem ps_notS {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R K m) {d : DataMem}
    (hz : SFr m d) {q : BitVec 64} (hp : InRange (psP m) 280 q) : ¬SBk d (psP m) q := fun hx =>
  (sbk_sfr hz hx).elim (fun h => by
      have := mapped_get hpre.psM hp
      rw [h] at this; exact absurd this (by decide))
    (hpre.psB q hp)

/-- The stream's old block at the call is the cut's. -/
theorem as_old {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {d2 : MachineData} (h : AsC m st st1 d2) {q : BitVec 64}
    (hq : InRange (AddScalar.ptrM st1.data) (AddScalar.blkM st1.data) q) : SBk st.data.dmem (psP m) q := by
  have hp := cs_ps hK hpre h.cs
  obtain ⟨sp, -⟩ := StackOpenPs.hdr_in (a := psP m) (o := 232) (by decide) hp
  have sc := StackOpenPs.word_in (a := psP m) (o := 232) (by decide) hp
  have hle := AddScalars.blk_le st1.data.dmem (at' (psP m) 232)
  unfold AddScalar.ptrM AddScalar.blkM at hq
  rw [as_v h] at hq
  have ec : capAt st1.data.dmem (at' (psP m) 232) = capAt st.data.dmem (at' (psP m) 232) := by
    unfold capAt; rw [sc]
  unfold SBk
  unfold InRange at hq ⊢
  rw [← sp]
  omega

/-- **A byte of the new block** lay in the old one or was not data memory at the call. -/
theorem as_new {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {d2 : MachineData} (h : AsC m st st1 d2) {q : BitVec 64}
    (hq : InRange (ptrAt d2.dmem (at' (psP m) 232)) (capAt d2.dmem (at' (psP m) 232) * 16) q) :
    SBk st.data.dmem (psP m) q ∨ st1.data.dmem.get? q = none := by
  obtain ⟨-, -, -, -, hre, -, -⟩ := h.post
  rw [as_v h] at hre
  by_cases ho : InRange (AddScalar.ptrM st1.data) (AddScalar.blkM st1.data) q
  · exact .inl (as_old hK hpre h ho)
  · refine .inr ?_
    have e := add_sq (ptrAt d2.dmem (at' (psP m) 232)) q
    have := hre.1 _ hq (by rw [e]; exact ho)
    rwa [e] at this

/-- **`add_scalar`'s writes.** -/
theorem as_fr {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {d2 : MachineData} (h : AsC m st st1 d2) :
    SameOutside st1.data.dmem d2.dmem (AsX m st.data.dmem st1.data) := by
  obtain ⟨-, -, -, -, -, hfr, -⟩ := h.post
  refine hfr.mono fun q hx => ?_
  rcases hx with hx | hx | hx | hx | hx
  · rw [show AddScalar.selfOf st1.data = psP m from h.rdi] at hx
    exact .inr (.inl hx)
  · exact .inr (.inr (as_old hK hpre h hx))
  · rw [as_v h] at hx
    rcases as_new hK hpre h hx with h' | h'
    · exact .inr (.inr h')
    · exact .inl (.inr (.inl h'))
  · exact .inl (.inr (.inr (.inl hx)))
  · refine .inl (.inr (.inr (.inr ?_)))
    have e : W 384 st1.data = G m + BitVec.ofNat 64 24 - BitVec.ofNat 64 (stack + 384) := by
      unfold W
      rw [h.cs.sp]
    rwa [e] at hx

/-- **A data byte outside `add_scalar`'s writes and the walk's** is kept. -/
theorem as_keep {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {d2 : MachineData} (h : AsC m st st1 d2) {q : BitVec 64} (hd : (st.data.dmem.get? q).isSome)
    (hb : ¬InRange base size q) (hw : ¬InRange (G m + BitVec.ofNat 64 24) 8 q)
    (hs : ¬InRange (G m + BitVec.ofNat 64 24 - BitVec.ofNat 64 (stack + 384)) (stack + 384) q)
    (hp : ¬InRange (psP m + BitVec.ofNat 64 24) 232 q) (hS : ¬SBk st.data.dmem (psP m) q) :
    d2.dmem.get? q = st.data.dmem.get? q :=
  (h.cs.f1.trans (as_fr hK hpre h)) q fun hx => by
    rcases hx with hx | (hx | hx | hx | hx) | hx | hx
    · exact hw hx
    · exact inRange_zero hx
    · have := h.cs.k1 q hd
      rw [hx] at this
      exact absurd this (by decide)
    · exact hb hx
    · exact hs hx
    · exact hp hx
    · exact hS hx

omit [XHostV] in
/-- The new block's capacity is not zero. -/
theorem as_cap {m : MachineData} {st st1 : MachineState} {d2 : MachineData} (h : AsC m st st1 d2) :
    capAt d2.dmem (at' (psP m) 232) ≠ 0 ∧
      lenAt d2.dmem (at' (psP m) 232) = lenAt st1.data.dmem (at' (psP m) 232) + 1 := by
  obtain ⟨-, -, hvec, hel, -, -, -⟩ := h.post
  rw [as_v h] at hvec hel
  have hl := congrArg List.length hel
  simp only [elems, List.length_map, List.length_range, List.length_append, List.length_cons,
    List.length_nil, AddScalar.xsOf, AddScalar.lenM] at hl
  rw [as_v h] at hl
  have hle := hvec.le
  exact ⟨by omega, by omega⟩

/-- **A data byte's registry entry** outside the stream's old block is kept. -/
theorem as_live {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {d2 : MachineData} (h : AsC m st st1 d2) {q : BitVec 64} (hd : (st.data.dmem.get? q).isSome)
    (hS : ¬SBk st.data.dmem (psP m) q) : live d2.dmem q = live st.data.dmem q := by
  obtain ⟨-, -, -, -, hre, -, -⟩ := h.post
  rw [← hcWalkLive hK hpre h.cs q]
  refine hre.2.2 q (fun hn he => hS (as_old hK hpre h (by rw [← he]; exact inR_self (Nat.pos_of_ne_zero hn))))
    fun he => ?_
  have hc := (as_cap h).1
  have hin : InRange (ptrAt d2.dmem (at' (psP m) 232)) (capAt d2.dmem (at' (psP m) 232) * 16) q := by
    rw [as_v h] at he
    rw [he]
    exact inR_self (by omega)
  rcases as_new hK hpre h hin with h' | h'
  · exact hS h'
  · have := h.cs.k1 q hd
    rw [h'] at this
    exact absurd this (by decide)

end

end

end X86.Pilot.WitPHead
