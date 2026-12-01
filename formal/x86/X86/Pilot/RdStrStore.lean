module

public import X86.Pilot.RdStrGrow3
public import X86.Pilot.DigHStore

/-!
# `bytes::Reader::string`: the store's environment

`ES`: the frame, `out`, the slot after the `i` bytes (`sl`); `ES_ok` its well-formedness and the store's match.
`last_cmp`: the walk's test of the last byte. `es_fr`: a walk's writes within the length, `out` and the slot.
`slot_byte`: the byte the store wrote.
-/

namespace X86.Pilot.RdStr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.RdStrWalks X86.Code.F.String_078c388f

@[expose] public section

theorem bytes_succ (d : DataMem) (a : BitVec 64) (n : Nat) :
    bytesOf d a (n + 1) = bytesOf d a n ++ [(d.get? (a + BitVec.ofNat 64 n)).getD 0] := by
  simp only [bytesOf, List.range_succ, List.map_append, List.map_cons, List.map_nil]

theorem byteT (x : BitVec 64) : (UnOp.apply (.bytes 0 1) .W64 (UnOp.apply .trunc .W8 x)).toNat = x.toNat % 256 := by
  simp only [UnOp.apply, Sym.bytesOf, low, ext, Width.bits, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

/-- The slot after the first `i` bytes. -/
def sl (d : DataMem) (m : MachineData) (i : Nat) : BitVec 64 := ptrAt d (hv m) + BitVec.ofNat 64 i

variable [AllocModel]

/-- The slot's facts: in the block, data memory, apart from the frame and `out`. -/
theorem sl_ok {m : MachineData} (hpre : Pre m) {i : Nat} {d : DataMem} (hM : SM m i d)
    (hr : i < capAt d (hv m)) :
    Mapped d (sl d m i) 1 ∧ NoWrap (sl d m i) 1 ∧ Apart (B m) 88 (sl d m i) 1 ∧ Apart (outOf m) 24 (sl d m i) 1 ∧
      (sl d m i).toNat = (ptrAt d (hv m)).toNat + i ∧ (ptrAt d (hv m)).toNat + capAt d (hv m) * 1 ≤ 2 ^ 64 := by
  have hc : capAt d (hv m) ≠ 0 := by omega
  obtain ⟨-, -, o3, o4, -, -⟩ := hM.vr.vec.own hc
  have o4' := o4
  unfold NoWrap at o4'
  have hs : (sl d m i).toNat = (ptrAt d (hv m)).toNat + i := by
    unfold sl; rw [toNat_add_ofNat _ _ (by omega)]
  obtain ⟨hBm0, hBn⟩ := B_ok hpre (Kept.refl m.dmem)
  have hin : InRange (ptrAt d (hv m)) (capAt d (hv m) * 1) (sl d m i + BitVec.ofNat 64 0) := by
    rw [add_ofNat_zero]; exact inRange_add o4 (by omega)
  refine ⟨o3.shift (o := i) (n' := 1) (by omega), by unfold NoWrap; omega,
    apart_of_out hBn (by decide) (by decide) fun j hj h => ?_,
    apart_of_out hpre.oN (by decide) (by decide) fun j hj h => ?_, hs, o4'⟩
  · obtain ⟨j', hj', e⟩ := in_split h
    have hj0 : j = 0 := by omega
    subst hj0
    rw [e] at hin
    exact blk_not hM (hBm0 j' hj') hin
  · obtain ⟨j', hj', e⟩ := in_split h
    have hj0 : j = 0 := by omega
    subst hj0
    rw [e] at hin
    exact blk_not hM (hpre.oM j' hj') hin

variable [XHostV]

/-- The store's environment: the frame, `out`, the slot. -/
abbrev ES (m d : MachineData) (i : Nat) : Env :=
  Env.ofMachine d [(B m, 88), (outOf m, 24), (sl d.dmem m i, 1)] (fun _ => 0) 0

/-- **The store's environment**: well-formed, and the store's state matches. -/
theorem ES_ok {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {st : MachineState} (hS : St k m i st) :
    (ES m st.data i).WF ∧ Match (ES m st.data i) SS st.data := by
  have hM := hS.lp.mem
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := B_ok hpre hM.kept
  obtain ⟨slM, slN, a2, a3, -, -⟩ := sl_ok hpre hM hS.room
  have oW := hpre.oW
  unfold Apart at oW
  have a1 : Apart (B m) 88 (outOf m) 24 := by unfold Apart; omega
  refine ⟨Env.wf_of ⟨⟨hBm, hBn⟩, ⟨hpre.oM.of_kept hM.kept, hpre.oN⟩, ⟨slM, slN⟩, trivial⟩ (by simp [a1, a2, a3]),
    ?_⟩
  refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hS.lp.r15.trans (eval_ptr rfl 8).symm,
    hS.lp.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
  · show BinOp.apply .add .W64 (reg st.data .rax) (reg st.data .r14) = (ES m st.data i).base 2 + BitVec.ofInt 64 0
    rw [hS.rax, hS.lp.r14, Env.base_eq (r := 2) rfl, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  · show reg st.data .rbx = (ES m st.data i).base 1 + BitVec.ofInt 64 0
    rw [hS.lp.rbx, Env.base_eq (r := 1) rfl, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]

/-- The test of the last byte. -/
theorem last_cmp {k : Nat} {m : MachineData} {i : Nat} {st : MachineState} (hS : St k m i st) :
    (SBool.not (.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.reg .r14) (.lit 1)))).eval (ES m st.data i) =
      !decide (nOf m = i + 1) := by
  have hi := hS.lp.lt
  have := nOf_lt m
  show (!(CmpOp.apply .eq .W64 (reg st.data .r12) (BinOp.apply .add .W64 (reg st.data .r14)
    (BitVec.ofNat 64 1)))) = _
  rw [hS.lp.r12, hS.lp.r14, addN, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- The frame of a walk from the store writing within the length, `out` (when `Z` holds there) and the slot. -/
theorem es_fr {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {st : MachineState} (hS : St k m i st)
    {S : SState} {d : MachineData} (hm : Match (ES m st.data i) S d) (hwf : (ES m st.data i).WF)
    {lim : List (Nat × Nat × Nat)} (hww : writesWithin S lim = true) {Z : BitVec 64 → Prop}
    (hl : ∀ p ∈ lim, p = (0, 24, 32) ∨ (p = (1, 0, 24) ∧ ∀ q, InRange (outOf m) 24 q → Z q) ∨ p = (2, 0, 1)) :
    SameOutside st.data.dmem d.dmem fun q => InRange (B m + BitVec.ofNat 64 24) 8 q ∨ Z q ∨
      InRange (sl st.data.dmem m i) 1 q := by
  obtain ⟨hBm, hBn⟩ := B_ok hpre hS.lp.mem.kept
  obtain ⟨-, slN, -, -, -, -⟩ := sl_ok hpre hS.lp.mem hS.room
  have hBn' := hBn
  have oN := hpre.oN
  have slN' := slN
  unfold NoWrap at hBn' oN slN'
  refine (hm.sameOutside_within hwf hww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
  rcases hl p hp with rfl | ⟨rfl, hZ⟩ | rfl
  · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    refine .inl ?_
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    omega
  · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    refine .inr (.inl (hZ _ ?_))
    rw [inRange_iff oN]
    omega
  · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    refine .inr (.inr ?_)
    rw [inRange_iff slN']
    omega

/-- **The byte the store wrote**: the slice's byte `i`. -/
theorem slot_byte {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {st : MachineState} (hS : St k m i st)
    {S : SState} {d : MachineData} (hm : Match (ES m st.data i) S d)
    (hl : loadSym S.mem 2 0 1 = .un (.bytes 0 1) .W64 (.un .trunc .W8 (.reg .rbp))) :
    (d.dmem.get? (sl st.data.dmem m i)).getD 0 = byteAt m i := by
  obtain ⟨hwf, -⟩ := ES_ok hpre hS
  have h1 := hm.mem 2 (sl st.data.dmem m i) 1 rfl 0 (by decide)
  rw [memByte_eq hwf rfl (by decide), add_ofNat_zero] at h1
  have h2 := hm.byteOf_loadSym hwf (r := 2) (o := 0) (n := 1) rfl (by decide) (by decide) (t := 0) (by decide)
  rw [hl] at h2
  rw [h1, Option.getD_some, show memByteD (ES m st.data i) S.mem 2 (sl st.data.dmem m i) 0 =
    memByteD (ES m st.data i) S.mem 2 (sl st.data.dmem m i) (0 + 0) from rfl, ← h2]
  have hr := congrArg BitVec.toNat hS.rbp
  simp only [low, Width.bits, BitVec.toNat_setWidth, UInt8.toNat_toBitVec] at hr
  apply UInt8.toNat.inj
  show (UInt8.ofNat ((UnOp.apply (.bytes 0 1) .W64 (UnOp.apply .trunc .W8 (reg st.data .rbp))).toNat /
    2 ^ (8 * 0))).toNat = _
  rw [byteT, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  show ((reg st.data .rbp).toNat % 256) % 2 ^ 8 = _
  omega_only [hr]

end

end X86.Pilot.RdStr
