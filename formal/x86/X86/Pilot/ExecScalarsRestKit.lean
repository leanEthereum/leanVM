module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Execute_execute_scalars_3f9f3033
public import X86.Pilot.ExecScalarsMemAt
public import X86.Pilot.DropKit
public import X86.Cfg.Tac2

/-!
# `cpu::execute::execute_scalars`: the frees' chain

From the first `free`'s call (`d0`), each point `RPt k j m d0 L` at directive `j` has RSP the frame, the stack window
data memory and the blocks `L` freed (`DropKit.Eff`, within the callees' window). `pt_walk`: a walk writing only the
callees' window; `pt_free`: a `free` call on a block the rest owns (`OwnR`), apart from those freed.
-/

namespace X86.Pilot.ExecScalarsRest

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DropKit
open X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep X86.Pilot.ExecScalarsMemAt

@[expose] public section

variable [AllocModel]

/-- A block the rest frees, at `d0`: nonnull, nonempty, live, data memory, not wrapping, apart from the registry and
the stack window. -/
def OwnR (m : MachineData) (d0 : DataMem) (b : BitVec 64 × Nat) : Prop :=
  b.1 ≠ 0 ∧ b.2 ≠ 0 ∧ live d0 b.1 = some b.2 ∧ Mapped d0 b.1 b.2 ∧ NoWrap b.1 b.2 ∧ Apart b.1 b.2 base size ∧
    Apart b.1 b.2 (Wn m) nWn

section
variable {m : MachineData} (hs : Stk (1736 + cStk) m)
include hs

theorem wn_nw : NoWrap (Wn m) nWn := (win_facts hs).1

theorem winM_nw : NoWrap (Wn m) (stack + cStk) := by
  have h := wn_nw hs
  unfold NoWrap nWn at *
  omega

omit hs in
/-- A block the rest owns is `Clear` of the callees' window. -/
theorem own_clear {d0 : DataMem} {b : BitVec 64 × Nat} (h : OwnR m d0 b) : Clear b (Wn m) (stack + cStk) := by
  obtain ⟨-, -, -, -, h5, h6, h7⟩ := h
  refine ⟨h5, h6, ?_⟩
  unfold Apart nWn at *
  omega

/-- `free`'s stack, from RSP at `F8`, inside the callees' window. -/
theorem win_sub {d : MachineData} (hr : rspOf d = F8 m) {q : BitVec 64} (h : InRange (win d) (stack + 8) q) :
    WinM m q := by
  have e1 := f8_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have hW := winM_nw hs
  unfold NoWrap at hW
  have ew : (win d).toNat = (F8 m).toNat - stack := by unfold win; rw [hr, toNat_below (by omega)]
  rw [X86.Sym.inRange_iff (by omega), ew] at h
  unfold WinM
  rw [X86.Sym.inRange_iff hW]
  omega

/-- A walk's return slot (offset 0 from `F8`) inside the callees' window. -/
theorem slot_win {q : BitVec 64}
    (h : ∃ p ∈ [((0 : Nat), (0 : Nat), (8 : Nat))], (F8 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F8 m).toNat + p.2.2) :
    WinM m q := by
  obtain ⟨p, hp, h1, h2⟩ := h
  rw [List.mem_singleton] at hp
  subst hp
  have e1 := f8_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have hW := winM_nw hs
  unfold NoWrap at hW
  unfold WinM
  rw [X86.Sym.inRange_iff hW]
  dsimp only at h1 h2
  omega

/-- A byte of the stack window is in no block the rest owns. -/
theorem win_notIn {d0 : DataMem} {L : List (BitVec 64 × Nat)} (hL : ∀ b ∈ L, OwnR m d0 b) {i : Nat} (hi : i < nWn) :
    ¬∃ b ∈ L, InRange b.1 b.2 (Wn m + BitVec.ofNat 64 i) := fun ⟨b, hb, h⟩ => by
  obtain ⟨-, -, -, -, h5, -, h7⟩ := hL b hb
  exact notIn_of_apart h7.symm (wn_nw hs) h5 hi h

end

variable [XHostV]

/-- **A point of the frees** at directive `j`: RSP the frame, the stack window data memory, the blocks `L` freed since
`d0`. -/
structure RPt (k j : Nat) (m d0 : MachineData) (L : List (BitVec 64 × Nat)) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + j)
  rsp : rspOf st.data = Fr m
  wmap : Mapped st.data.dmem (Wn m) nWn
  eff : Eff d0 st.data L (Wn m) (stack + cStk)

section
variable {m : MachineData} (hs : Stk (1736 + cStk) m)
include hs

omit [XHostV] in
/-- Through writes inside the callees' window. -/
theorem eff_walk {d0 d d' : MachineData} {L : List (BitVec 64 × Nat)} (hL : ∀ b ∈ L, OwnR m d0.dmem b)
    (h : Eff d0 d L (Wn m) (stack + cStk)) (hf : SameOutside d.dmem d'.dmem (WinM m)) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df) : Eff d0 d' L (Wn m) (stack + cStk) := by
  have hw := winM_nw hs
  have h2 : Eff d d' [] (Wn m) (stack + cStk) :=
    Eff.none hw (by have := (win_facts hs).2; unfold Apart nWn at *; omega) hf hk hdf
  have h3 := Eff.trans h h2 hw (fun b hb => own_clear (hL b hb)) fun _ _ b2 hb2 => absurd hb2 List.not_mem_nil
  rwa [List.append_nil] at h3

/-- **A walk to `free`'s call** from a point: the window kept mapped, the effect carried. -/
theorem pt_walk {k j : Nat} {d0 : MachineData} {L : List (BitVec 64 × Nat)} (hL : ∀ b ∈ L, OwnR m d0.dmem b)
    {st : MachineState} (hP : RPt k j m d0 L st) {d1 : MachineData} (hf : SameOutside st.data.dmem d1.dmem (WinM m))
    (hk : Kept st.data.dmem d1.dmem) (hdf : d1.df = st.data.df) :
    Mapped d1.dmem (Wn m) nWn ∧ Eff d0 d1 L (Wn m) (stack + cStk) :=
  ⟨hP.wmap.of_kept hk, eff_walk hs hL hP.eff hf hk hdf⟩

omit [XHostV] in
/-- **`free` of an owned block** at a call leaf `d1` (RSP at `F8`): its precondition, and after it the next point with
the block freed. -/
theorem pt_free {d0 d1 : MachineData} {L : List (BitVec 64 × Nat)} (hL : ∀ b ∈ L, OwnR m d0.dmem b)
    (hdf0 : d0.df = false) {b : BitVec 64 × Nat} (hb : OwnR m d0.dmem b)
    (hd : ∀ b' ∈ L, b'.1 ≠ b.1 ∧ Apart b'.1 b'.2 b.1 b.2) (hw1 : Mapped d1.dmem (Wn m) nWn)
    (he1 : Eff d0 d1 L (Wn m) (stack + cStk)) (hr1 : rspOf d1 = F8 m) (hrdi : reg d1 .rdi = b.1) :
    FreePre d1 ∧ ∀ d2 : MachineData, FreePost d1 d2 →
      Mapped d2.dmem (Wn m) nWn ∧ Eff d0 d2 (L ++ [b]) (Wn m) (stack + cStk) := by
  obtain ⟨b0, b2, b3, b4, b5, b6, b7⟩ := hb
  have hw := wn_nw hs
  have e1 := f8_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have hn : nWn = stack + cStk + 1744 := rfl
  unfold NoWrap at hw
  have ew : (win d1).toNat = (F8 m).toNat - stack := by unfold win; rw [hr1, toNat_below (by omega)]
  have hlv : live d1.dmem b.1 = some b.2 := by
    rw [he1.2.1 _ fun b' hb' => (hd b' hb').1.symm]
    exact b3
  have hmb : Mapped d1.dmem b.1 b.2 :=
    he1.mapped b4 b5 fun b' hb' => ⟨(hL b' hb').2.2.2.2.1, (hd b' hb').2.symm⟩
  have hwin : Apart b.1 b.2 (win d1) (stack + 8) := by
    unfold Apart at b7 ⊢
    rw [ew]
    omega
  refine ⟨⟨⟨by rw [hr1]; omega, (part_ok hw1 (by unfold NoWrap nWn; omega) (Kept.refl _) (by rw [ew]; omega)
      (by rw [ew]; omega)).1, by unfold NoWrap; rw [ew]; omega, ?_, he1.2.2.2.2.trans hdf0⟩,
    .inr ⟨b.2, by rw [hrdi]; exact ⟨hlv, hmb, b5, b6, hwin⟩⟩⟩, fun d2 hq => ?_⟩
  · have := (win_facts hs).2
    unfold Apart at this ⊢
    rw [ew]
    omega
  rw [← hrdi] at hlv
  have hE := Eff.ofFree hq hlv (by rw [hrdi]; exact b0)
  rw [hrdi] at hE
  have hE' := hE.widen fun q hq => win_sub hs hr1 (q := q) (by unfold InRange at hq ⊢; omega)
  refine ⟨fun i hi => hE'.2.2.2.1 _ (fun ⟨b', hb', h⟩ => ?_) (hw1 i hi), ?_⟩
  · rw [List.mem_singleton] at hb'
    subst hb'
    exact notIn_of_apart b7.symm (by unfold NoWrap nWn; omega) b5 hi h
  · exact Eff.trans he1 hE' (winM_nw hs) (fun b' hb' => own_clear (hL b' hb')) fun b' hb' b'' hb'' => by
      rw [List.mem_singleton] at hb''
      subst hb''
      exact ⟨(hd b' hb').1, b5, (hd b' hb').2⟩

end

end

end X86.Pilot.ExecScalarsRest
