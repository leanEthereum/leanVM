module

public import X86.Auto.WCommitWalks
public import X86.Auto.WCommitPost
public import X86.Auto.ViewVec
public meta import X86.Auto.WCommitWalks
public meta import X86.Sym

/-!
# `commit`: the window, the invariant and the entry

The window below the frame is `cw SX` bytes above the allocator's (`stack + cw SX = SX + 1128`): `commit_words`' stack
and the registry's are the outer ranges `Ow SX m` (`allocO`). The entry cut from the views: the frame (32 bytes, the
pads and arguments, with the return address) and `out` owned, the window below the frame read-only.
-/

namespace X86.Auto.WCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Whir_commit_5f76cc46

@[expose] public section

section
variable [XHostV] [AllocModel] {k SX : Nat} {m : MachineData}

/-- The callees' part of the window. -/
def cw (SX : Nat) : Nat := 1128 + SX - stack

/-- The outer ranges: the window, the registry. -/
abbrev Ow (SX : Nat) (m : MachineData) : List (BitVec 64 × Nat) := allocO m 32 (cw SX)

/-- The frame's base, `commit_words`' return slot. -/
abbrev Fb (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 32

/-- Back from `commit_words`: its result, memory and registry. -/
def IA (SX : Nat) (m : MachineData) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  ResC (argsC m) (outP m) (BitVec.ofNat 64 (nl m)) 64#64 m.dmem d.dmem ∧ Mem SX m d.dmem

/-- The return with `PostV`. -/
def RetV (SX : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = X86.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostV SX m st.data

omit [XHostV] in
theorem stack_cw (hS : stack + 304 ≤ SX) : stack + cw SX = 1128 + SX := by unfold cw; omega

omit [XHostV] in
theorem winBase_eq (hS : stack + 304 ≤ SX) : winBase m 32 (cw SX) = Wc SX m := by
  unfold winBase Wc
  rw [show stack + cw SX + 32 = 1160 + SX by unfold cw; omega]

theorem win (hv : PreV SX m) (hS : stack + 304 ≤ SX) : AllocWin m 32 (cw SX) := by
  have h0 := stack_cw hS
  refine ⟨by omega_only [h0, hv.sp], ?_, ?_, ?_, hv.df⟩
  · rw [winBase_eq hS]; exact hv.cell0.1.mono (by omega)
  · rw [winBase_eq hS]; exact hv.cell0.2.1.mono (by omega)
  · rw [winBase_eq hS]; exact apart_shl hv.cell0.2.2 (by omega)

/-- **The entry** from the views: the frame and `out` owned, the window below the frame read-only. -/
theorem entry0 (hv : PreV SX m) (hS : stack + 304 ≤ SX) :
    At2H k m 32 (Ow SX m ++ []) cE (fun _ _ => True) (entryG m 32 []) ⟨m, Host.addrOf k⟩ := by
  have hsp := hv.sp
  have h0 := stack_cw hS
  obtain ⟨hc0m, hc0n, hc0g⟩ := hv.cell0
  have hn := hc0n
  unfold NoWrap at hn
  have hWc : (Wc SX m).toNat = (rspOf m).toNat - (1160 + SX) := toNat_below hsp
  have hF : (Fb m).toNat = (rspOf m).toNat - 32 := toNat_below (by omega)
  have e1 : Wc SX m + BitVec.ofNat 64 (stack + cw SX) = Fb m := BitVec.eq_of_toNat_eq (by
    rw [toNat_add_ofNat _ _ (by omega_only [hn, h0, hWc]), hWc, hF]; omega_only [h0, hsp])
  have h := Sep.cut (pre := []) (post := [(outP m, 64)]) (o := stack + cw SX)
    (show Sep m.dmem ([] ++ (Wc SX m, 1168 + SX) :: [(outP m, 64)]) (ro m) from hv.sep) (by omega)
  rw [e1, show 1168 + SX - (stack + cw SX) = 40 by omega] at h
  have hS' : Sep m.dmem (entryCells m 32 [(5, 64)]) [(Wc SX m, stack + cw SX)] := by
    rw [show entryCells m 32 [(5, 64)] = [(Fb m, 40), (outP m, 64)] from rfl]
    exact h.sub (I := [1, 2]) (J := [0]) (by decide) (by cells) (by cells) (by decide)
  refine At2H.entryV (rest := [(5, 64)]) hS' (by decide) (fun c hc o ho => ?_) fun o ho => ?_
  · have hp : 0 < c.2 := by
      simp only [entryCells, List.map, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact Nat.succ_pos _
    simp only [allocO, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · rw [winBase_eq hS]
      exact (hS'.ro c hc _ (List.mem_singleton_self _)).apart hp (by dsimp only; omega)
    · exact hS'.reg c (List.mem_append_left _ hc)
  · simp only [allocO, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · rw [winBase_eq hS]; exact hc0n.mono (by omega)
    · exact AllocModel.base_nw

end

end

end X86.Auto.WCommit
