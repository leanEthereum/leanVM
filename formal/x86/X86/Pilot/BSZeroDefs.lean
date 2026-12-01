module

public import X86.Pilot.BSScanSteps

/-!
# `deferred::bytecode_sums`: the zero point's branch, its cuts

`malloc(16384)` (back at 159: `A159`), `Vec { cap: 1024, ptr, len: 0 }` at the frame's 16 and `reserve(1024)` (back at
169: `A169`), the copy's head (`A177`: elements `< t` copied, `Els`). What every cut past the first call keeps
(`ZFix`): RSP, the caller's words, every byte outside the stack, the registry and bytes not data memory at the entry as
it was, the registry's entries at the entry's data memory, R12, R13, R15. The block (`ZBlk`): fresh since the entry,
live.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums_ccb8c562
open X86.Pilot.BSWalks

@[expose] public section

variable [AllocModel]

/-- **What every cut past the first call keeps.** -/
structure ZFix (D : Nat) (m : MachineData) (d : MachineData) : Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 16
  cf : CallFrame m (B m) (ws m) d
  fr : SameOutside m.dmem d.dmem
    (fun q => InRange (W D m) (Kw D + 224) q ∨ InRange base size q ∨ m.dmem.get? q = none)
  lv : ∀ q, (m.dmem.get? q).isSome → live d.dmem q = live m.dmem q
  r12 : d.regs.get64 .r12 = m.regs.get64 .rdx
  r13 : d.regs.get64 .r13 = m.regs.get64 .rdi
  r15 : d.regs.get64 .r15 = m.regs.get64 .rsi

/-- The result's block: nonnull, fresh since the entry, live. -/
structure ZBlk (m : MachineData) (p : BitVec 64) (d : DataMem) : Prop where
  ne : p ≠ 0
  fresh : Fresh m.dmem d p 16384
  lv : live d p = some 16384

/-- The vector's header at the frame's 16: `Vec { cap: 1024, ptr: p, len: 0 }`. -/
def Hdr (m : MachineData) (p : BitVec 64) (d : DataMem) : Prop :=
  word d (B m + BitVec.ofNat 64 16) = BitVec.ofNat 64 1024 ∧ word d (B m + BitVec.ofNat 64 24) = p ∧
    word d (B m + BitVec.ofNat 64 32) = 0

/-- Elements `< t` of the block: table word `s`, then zero. -/
def Els (m : MachineData) (p : BitVec 64) (d : DataMem) (t : Nat) : Prop :=
  ∀ s < t, word d (p + BitVec.ofNat 64 (16 * s)) = tw m s ∧ word d (p + BitVec.ofNat 64 (16 * s + 8)) = 0

/-! ## Facts -/

/-- A fresh block and a range of data memory at the entry are apart. -/
theorem fresh_apart {d d' : DataMem} {p a : BitVec 64} {n k : Nat} (hF : Fresh d d' p n) (hn : 0 < n)
    (hm : Mapped d a k) (hk : 0 < k) (ha : NoWrap a k) : Apart p n a k := by
  have hp := hF.1
  unfold NoWrap at hp ha
  unfold Apart
  rcases Nat.lt_or_ge (p.toNat + n) (a.toNat + 1) with h1 | h1
  · exact .inl (by omega)
  rcases Nat.lt_or_ge (a.toNat + k) (p.toNat + 1) with h2 | h2
  · exact .inr (by omega)
  exfalso
  rcases Nat.lt_or_ge a.toNat p.toNat with h | h
  · refine RustAlloc.not_fresh hF (hm (p.toNat - a.toNat) (by omega)) ?_
    rw [inRange_iff hF.1, toNat_add_ofNat _ _ (by omega)]
    omega
  · refine RustAlloc.not_fresh hF (hm 0 (by omega)) ?_
    rw [inRange_iff hF.1, BitVec.add_zero]
    omega

omit [AllocModel] in
/-- A byte not data memory at a later point was not at the entry. -/
theorem born_of {m d : MachineData} (hk : Kept m.dmem d.dmem) {q : BitVec 64} (h : d.dmem.get? q = none) :
    m.dmem.get? q = none := by
  cases hm : m.dmem.get? q with
  | none => rfl
  | some x =>
    have := hk q (by rw [hm]; rfl)
    rw [h] at this
    exact absurd this (by decide)

variable [XHostV]

/-- Back from `malloc` (159). -/
structure A159 (k D : Nat) (m : MachineData) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 159)
  zf : ZFix D m st.data
  rax : st.data.regs.get64 .rax = p
  bk : ZBlk m p st.data.dmem
  z : AllZero m

/-- Back from `reserve` (169). -/
structure A169 (k D : Nat) (m : MachineData) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 169)
  zf : ZFix D m st.data
  bk : ZBlk m p st.data.dmem
  hd : Hdr m p st.data.dmem
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 1024
  r14 : st.data.regs.get64 .r14 = B m + BitVec.ofNat 64 16
  z : AllZero m

/-- The copy's head (177): elements `< t` copied, RDX `8 t`. -/
structure A177 (k D : Nat) (m : MachineData) (p : BitVec 64) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 177)
  zf : ZFix D m st.data
  bk : ZBlk m p st.data.dmem
  hd : Hdr m p st.data.dmem
  lt : t < 1024
  els : Els m p st.data.dmem t
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 1024
  rcx : st.data.regs.get64 .rcx = p + BitVec.ofNat 64 8
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (8 * t)
  r14 : st.data.regs.get64 .r14 = B m + BitVec.ofNat 64 16
  z : AllZero m

/-- The frame lies in the stack below the return address. -/
theorem frame_in {D : Nat} {m : MachineData} (hpre : Pre D m) {q : BitVec 64} (h : InRange (B m) 232 q) :
    InRange (W D m) (Kw D + 224) q := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  have hk : 232 ≤ Kw D + 224 := by unfold Kw; omega
  rw [inRange_iff (by omega_only [hB, h0, h1, hk]), hB] at h
  rw [inRange_iff (by omega_only [hW, h0, h1, hk]), hW]
  omega_only [h, h0, hk]

/-- The registry kept by a change in the frame. -/
theorem live_frame {D : Nat} {m : MachineData} (hpre : Pre D m) {d d' : DataMem}
    (hf : SameOutside d d' (InRange (B m) 232)) : ∀ q, live d' q = live d q :=
  live_eq hf fun i hi h => by
    obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
    have b0 := base_nw (self := ‹AllocModel›)
    obtain ⟨hB, hW, h0, h1⟩ := geo hpre
    unfold NoWrap at b0 hBn
    unfold Apart at hBg
    rw [inRange_iff (by omega_only [hBn]), toNat_add_ofNat _ _ (by omega_only [b0, hi])] at h
    omega_only [h, hBg, hi]

/-- **`Fix` is a `ZFix`.** -/
theorem Fix.zfix {D : Nat} {m d : MachineData} (hpre : Pre D m) (h : Fix m d) : ZFix D m d :=
  ⟨h.rsp, h.cf, h.fr.mono fun _ hq => .inl (frame_in hpre hq),
    fun q _ => live_frame hpre h.fr q, h.r12, h.r13, h.r15⟩

end

end X86.Pilot.BS
