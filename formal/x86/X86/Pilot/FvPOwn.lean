module

public import X86.Pilot.FvPCuts
public import X86.Pilot.DropCall

/-!
# `leanvm_fv_prove`: the drops it owes

From the guest's decoding on, `leanvm_fv_prove` holds values it drops before returning: each a drop callee
(`DropCall.Callee`, a `free` too) with its arguments, a pending drop (`Pd`). `Own K m d ps` says the pending drops
`ps`, in the order the function makes them, can be made from `d`: each callee's precondition at the call's machine
(`vm`: RSP 8 below the frame, RDI and RSI its arguments), the bytes it reads in its frame part or not data memory at
the entry (`Safe`), its blocks not data memory at the entry; a later drop's bytes and blocks apart from an earlier
drop's blocks (`PSep`).

`Own.stable`: kept by any change that keeps each pending drop's bytes and blocks' registry entries. `Own.walk`: kept
by a change within the stack below the frame, the frame's word at 32 and the output (`Scr`). `dropCall`: the first
pending drop made at a call, the rest kept. `Body.step`: a cut's `Body` through any change within `Chg` (`Scr`, the
registry, bytes not data memory at the entry).
-/

namespace X86.Pilot.FvPOwn

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees X86.Pilot.DropKit X86.Pilot.DropCall
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts

@[expose] public section

/-- A byte of a range is data memory where the range is. -/
theorem in_mapped {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (h : InRange a n q) :
    (d.get? q).isSome := by
  obtain ⟨j, hj, rfl⟩ := PushLoopKit.in_split h
  exact hm j hj

section
variable [AllocModel]

/-- **A pending drop**: a drop callee, its RDI and RSI, the frame bytes `[lo, lo + n)` its value is in. -/
structure Pd where
  C : Callee
  a : BitVec 64
  b : BitVec 64
  lo : Nat
  n : Nat

/-- The callee's machine at the call: RSP 8 below the frame, RDI and RSI its arguments. -/
def vm (m d : MachineData) (p : Pd) : MachineData := setRegs d [(.rsp, G m - 8#64), (.rdi, p.a), (.rsi, p.b)]

/-- A byte no call of the function but a drop writes: in the frame part `[lo, lo + n)`, not data memory at the entry,
or data memory at the entry outside the stack window and the output (the image's tables); and not the registry. -/
def Safe (K : Nat) (m : MachineData) (lo n : Nat) (q : BitVec 64) : Prop :=
  (InRange (fa m lo) n q ∨ m.dmem.get? q = none ∨ ¬InRange (W K m) (stack + K + 8) q ∧ ¬InRange (oP m) (oN m) q) ∧
    ¬InRange base size q

/-- **A pending drop's facts at `d`.** -/
structure PdOk (K : Nat) (m d : MachineData) (p : Pd) : Prop where
  q : p.C.Q (vm m d p)
  args : ∀ r ∈ p.C.args, r = .rdi ∨ r = .rsi
  kd : p.C.K + frame + 16 ≤ stack + K
  lo : p.n = 0 ∨ 40 ≤ p.lo
  hi : p.lo + p.n ≤ frame
  foot : ∀ x ∈ p.C.foot (vm m d p), ∀ i < x.2, Safe K m p.lo p.n (x.1 + BitVec.ofNat 64 i)
  blk : ∀ b ∈ p.C.blk (vm m d p), ∀ i < b.2, m.dmem.get? (b.1 + BitVec.ofNat 64 i) = none

/-- A later drop `p'` apart from an earlier `p`'s blocks: its bytes, its blocks' starts. -/
def PSep (m d : MachineData) (p p' : Pd) : Prop :=
  (∀ b ∈ p.C.blk (vm m d p), ∀ x ∈ p'.C.foot (vm m d p'), ∀ i < x.2, ¬InRange b.1 b.2 (x.1 + BitVec.ofNat 64 i)) ∧
    ∀ b ∈ p.C.blk (vm m d p), ∀ b' ∈ p'.C.blk (vm m d p'), b.1 ≠ b'.1

/-- **The pending drops `ps`**, in order. -/
structure Own (K : Nat) (m d : MachineData) (ps : List Pd) : Prop where
  ok : ∀ p ∈ ps, PdOk K m d p
  sep : ps.Pairwise (PSep m d)

theorem Own.tail {K : Nat} {m d : MachineData} {p : Pd} {ps : List Pd} (h : Own K m d (p :: ps)) : Own K m d ps :=
  ⟨fun q hq => h.ok q (List.mem_cons_of_mem _ hq), (List.pairwise_cons.mp h.sep).2⟩

theorem Own.nil (K : Nat) (m d : MachineData) : Own K m d [] := ⟨fun _ h => (nomatch h), List.Pairwise.nil⟩

theorem vm_rsp (m d : MachineData) (p : Pd) : rspOf (vm m d p) = G m - 8#64 := by
  show reg (vm m d p) .rsp = _; unfold vm; rw [reg_setRegs]; rfl
theorem vm_rdi (m d : MachineData) (p : Pd) : reg (vm m d p) .rdi = p.a := by
  unfold vm; rw [reg_setRegs]; rfl
theorem vm_rsi (m d : MachineData) (p : Pd) : reg (vm m d p) .rsi = p.b := by
  unfold vm; rw [reg_setRegs]; rfl
theorem vm_dmem (m d : MachineData) (p : Pd) : (vm m d p).dmem = d.dmem := setRegs_dmem _ _
theorem vm_df (m d : MachineData) (p : Pd) : (vm m d p).df = d.df := setRegs_df _ _

end

section
variable [XHostV] [AllocModel]

/-! ## The places as numbers -/

/-- The stack's places: the window `W K m` to the return address's end, the frame `G m` 19656 below the entry's
RSP. -/
structure Geo (K : Nat) (m : MachineData) : Prop where
  sp : stack + K ≤ (rspOf m).toNat
  fr : frame ≤ K
  top : (rspOf m).toNat + 8 ≤ 2 ^ 64
  w : (W K m).toNat = (rspOf m).toNat - (stack + K)
  g : (G m).toNat = (rspOf m).toNat - frame

theorem geo {K Kn : Nat} {M : Ms} {m : MachineData} (hpre : Pre K Kn M m) : Geo K m := by
  have hst := hpre.stk
  have hsp := hst.sp
  have hwn := hst.wNw
  have hK := hpre.kLo
  rw [NoWrap] at hwn
  have hW : (W K m).toNat = (rspOf m).toNat - (stack + K) := toNat_below hsp
  have hG : (G m).toNat = (rspOf m).toNat - frame := toNat_below (by unfold frame at hK; omega)
  exact ⟨hsp, by omega, by omega, hW, hG⟩

/-- The range facts as numbers. -/
theorem nums {K Kn : Nat} {M : Ms} {m : MachineData} (hpre : Pre K Kn M m) :
    19656 + 1424 ≤ K ∧ stack + K ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧
    (W K m).toNat = (rspOf m).toNat - (stack + K) ∧ (G m).toNat = (rspOf m).toNat - 19656 ∧
    ((oP m).toNat + oN m ≤ (W K m).toNat ∨ (W K m).toNat + (stack + K + 8) ≤ (oP m).toNat) ∧
    (oP m).toNat + oN m ≤ 2 ^ 64 ∧ base.toNat + size ≤ 2 ^ 64 ∧
    ((W K m).toNat + (stack + K + 8) ≤ base.toNat ∨ base.toNat + size ≤ (W K m).toNat) ∧
    ((oP m).toNat + oN m ≤ base.toNat ∨ base.toNat + size ≤ (oP m).toNat) := by
  obtain ⟨gsp, gfr, gtop, gw, gg⟩ := geo hpre
  have hoW := hpre.oW
  have hoN := hpre.oNw
  have hgA := hpre.stk.wG
  have hoR := hpre.oR
  have hb := base_nw
  have hkN := hpre.kN
  have hkL := hpre.kLo
  rw [NoWrap] at hoN hb
  rw [Apart] at hoW hgA hoR
  unfold frame at gfr gg hkL
  exact ⟨by omega, gsp, gtop, gw, gg, hoW, hoN, hb, hgA, hoR⟩

/-- A byte in the window is data memory at the entry. -/
theorem win_data {K Kn : Nat} {M : Ms} {m : MachineData} (hpre : Pre K Kn M m) {q : BitVec 64}
    (h : (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8) : (m.dmem.get? q).isSome := by
  obtain ⟨n1, n2, n3, n4, -⟩ := nums hpre
  exact in_mapped hpre.stk.wMap ((inRange_iff (by rw [n4]; omega)).mpr ⟨h.1, by rw [n4]; omega⟩)

/-- What the function's walks and its calls but drops write: the stack below the frame, the frame's word at 32, the
output. -/
def Scr (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (W K m) (stack + K - frame) q ∨ InRange (fa m 32) 8 q ∨ InRange (oP m) (oN m) q

/-- What any of its steps writes: `Scr`, the registry, bytes not data memory at the entry. -/
def Chg (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  Scr K m q ∨ InRange base size q ∨ m.dmem.get? q = none

/-- `Scr` as numbers. -/
theorem scr_iff {K Kn : Nat} {M : Ms} {m : MachineData} (hpre : Pre K Kn M m) {q : BitVec 64} :
    Scr K m q ↔ ((rspOf m).toNat - (stack + K) ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 19656) ∨
      ((rspOf m).toNat - 19656 + 32 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 19656 + 40) ∨
      ((oP m).toNat ≤ q.toNat ∧ q.toNat < (oP m).toNat + oN m) := by
  obtain ⟨n1, n2, n3, n4, n5, -, n7, -⟩ := nums hpre
  unfold Scr frame
  rw [inRange_iff (by rw [n4]; omega), show fa m 32 = G m + BitVec.ofNat 64 32 from rfl,
    inRange_add_iff (by rw [n5]; omega), inRange_iff n7, n4, n5]
  constructor
  · rintro (h | h | h)
    · exact .inl ⟨h.1, by omega⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (h | h | h)
    · exact .inl ⟨h.1, by omega⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)

/-- A byte of the frame off the word at 32 is not `Chg`. -/
theorem frame_notChg {K Kn : Nat} {M : Ms} {m : MachineData} (hpre : Pre K Kn M m) {o : Nat} (ho : o < 32 ∨ 40 ≤ o)
    (ho' : o < frame + 8) : ¬Chg K m (fa m o) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  unfold frame at ho'
  have hq : (fa m o).toNat = (rspOf m).toNat - 19656 + o := by
    rw [show fa m o = G m + BitVec.ofNat 64 o from rfl, toNat_add_ofNat _ _ (by rw [n5]; omega), n5]
  have hd : (m.dmem.get? (fa m o)).isSome := win_data hpre (by rw [hq, n4]; omega)
  rintro (h | h | h)
  · rw [scr_iff hpre, hq] at h; omega
  · rw [inRange_iff n8, hq] at h; omega
  · rw [h] at hd; cases hd

/-- A `Safe` byte is not `Scr`, nor the registry. -/
theorem safe_notScr {K Kn : Nat} {M : Ms} {m : MachineData} (hpre : Pre K Kn M m) {lo n : Nat} {q : BitVec 64}
    (hs : Safe K m lo n q) (hlo : n = 0 ∨ 40 ≤ lo) (hhi : lo + n ≤ frame) : ¬Scr K m q ∧ ¬InRange base size q := by
  refine ⟨fun hc => ?_, hs.2⟩
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, -⟩ := nums hpre
  unfold frame at hhi
  rw [scr_iff hpre] at hc
  rcases hs.1 with h | h | ⟨h1, h2⟩
  · have hn0 : n ≠ 0 := fun e => by rw [e] at h; exact absurd h (by simp [InRange])
    have hlo' : 40 ≤ lo := hlo.resolve_left hn0
    rw [show fa m lo = G m + BitVec.ofNat 64 lo from rfl, inRange_add_iff (by rw [n5]; omega), n5] at h
    omega
  · have hd : (m.dmem.get? q).isSome := by
      rcases hc with h' | h' | h'
      · exact win_data hpre (by rw [n4]; omega)
      · exact win_data hpre (by rw [n4]; omega)
      · exact in_mapped hpre.oMap ((inRange_iff n7).mpr h')
    rw [h] at hd
    cases hd
  · rw [inRange_iff (by rw [n4]; omega), n4] at h1
    rw [inRange_iff n7] at h2
    omega

/-! ## Keeping the pending drops -/

/-- **Kept** by any change that keeps each pending drop's bytes and its blocks' registry entries. -/
theorem Own.stable {K Kn : Nat} {M : Ms} {m : MachineData} (hpre : Pre K Kn M m) {d d' : MachineData} {ps : List Pd}
    (h : Own K m d ps)
    (hf : ∀ p ∈ ps, ∀ x ∈ p.C.foot (vm m d p), ∀ i < x.2,
      d'.dmem.get? (x.1 + BitVec.ofNat 64 i) = d.dmem.get? (x.1 + BitVec.ofNat 64 i))
    (hl : ∀ p ∈ ps, ∀ b ∈ p.C.blk (vm m d p), live d'.dmem b.1 = live d.dmem b.1) (hk : Kept m.dmem d'.dmem)
    (hdf : d'.df = d.df) : Own K m d' ps := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have key : ∀ p ∈ ps, p.C.Q (vm m d' p) ∧ p.C.blk (vm m d' p) = p.C.blk (vm m d p) ∧
      p.C.foot (vm m d' p) = p.C.foot (vm m d p) := fun p hp => by
    have ho := h.ok p hp
    have hkd := ho.kd
    unfold frame at hkd
    refine p.C.stable ho.q (by rw [vm_rsp, vm_rsp]) (fun r hr => ?_) (by rw [vm_df, vm_df, hdf])
      (fun x hx i hi => by rw [vm_dmem, vm_dmem]; exact hf p hp x hx i hi)
      (fun b hb => by rw [vm_dmem, vm_dmem]; exact hl p hp b hb) ?_
    · rcases ho.args r hr with rfl | rfl
      · rw [vm_rdi, vm_rdi]
      · rw [vm_rsi, vm_rsi]
    · rw [vm_rsp, vm_dmem]
      have h8 : (G m - 8#64).toNat = (rspOf m).toNat - 19664 := by
        rw [BitVec.toNat_sub, n5]; simp only [BitVec.toNat_ofNat]; omega
      have hK : (G m - 8#64 - BitVec.ofNat 64 p.C.K).toNat = (rspOf m).toNat - 19664 - p.C.K := by
        rw [toNat_below (by rw [h8]; omega), h8]
      exact (part_ok hpre.stk.wMap hpre.stk.wNw hk (by rw [hK, n4]; omega) (by rw [hK, n4]; omega)).1
  refine ⟨fun p hp => ?_, h.sep.imp_of_mem fun {p p'} hp hp' hs => ?_⟩
  · obtain ⟨hq, hb, hft⟩ := key p hp
    have ho := h.ok p hp
    exact ⟨hq, ho.args, ho.kd, ho.lo, ho.hi, hft ▸ ho.foot, hb ▸ ho.blk⟩
  · obtain ⟨-, hb, -⟩ := key p hp
    obtain ⟨-, hb', hft'⟩ := key p' hp'
    exact ⟨hb ▸ hft' ▸ hs.1, hb ▸ hb' ▸ hs.2⟩

/-- **Kept** by a change within `Scr`. -/
theorem Own.walk {K Kn : Nat} {M : Ms} {m : MachineData} (hpre : Pre K Kn M m) {d d' : MachineData} {ps : List Pd}
    (h : Own K m d ps) (hs : SameOutside d.dmem d'.dmem (Scr K m)) (hk : Kept m.dmem d'.dmem) (hdf : d'.df = d.df) :
    Own K m d' ps := by
  refine h.stable hpre (fun p hp x hx i hi => hs _ ?_) (fun p _ b _ => congrFun (live_congr fun i hi => hs _ ?_) b.1)
    hk hdf
  · have ho := h.ok p hp
    exact (safe_notScr hpre (ho.foot x hx i hi) ho.lo ho.hi).1
  · obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := nums hpre
    have hq : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega)
    rw [scr_iff hpre, hq]
    omega

end

end

end X86.Pilot.FvPOwn
