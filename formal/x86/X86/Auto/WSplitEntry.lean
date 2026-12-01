module

public import X86.Auto.WSplitWalks
public import X86.Auto.WSplitDefs
public import X86.Auto.ViewLoad
public import X86.Auto.ViewFn
public import X86.Auto.ViewVec
public import X86.Pilot.EqTableSerialModel
public meta import X86.Auto.WSplitWalks
public meta import X86.Sym

/-!
# `split_stack`: the window, the entry and the placements' heap range

The allocator's window is `stack + 32` bytes below the frame (`__rust_alloc`'s); the owned window cell is
`W 112 m`. The entry cut from the views (the frame and `out` owned, the window below read-only), then the placements
as a heap range (`At2H.addHeapRo`).
-/

namespace X86.Auto.WSplit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Auto.V
  X86.Code.F.Witness_split_stack_7bdb14c1

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- The outer ranges: the window, the registry. -/
abbrev Ow (m : MachineData) : List (BitVec 64 × Nat) := allocO m 80 32

/-- The frame's base. -/
abbrev Fb (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 80

omit [XHostV] in
theorem winB (m : MachineData) : winBase m 80 32 = W 112 m := by
  unfold winBase MallocKit.W
  rw [show stack + 32 + 80 = stack + 112 by omega]

omit [XHostV] in
theorem PreV.cell0 (h : PreV m) :
    Mapped m.dmem (W 112 m) (stack + 120) ∧ NoWrap (W 112 m) (stack + 120) ∧ Apart (W 112 m) (stack + 120) base size :=
  h.sep.cell (c := (W 112 m, stack + 120)) (by simp [own])

omit [XHostV] in
theorem win (hv : PreV m) : AllocWin m 80 32 := by
  obtain ⟨hm, hn, hg⟩ := hv.cell0
  refine ⟨by omega_only [hv.sp], ?_, ?_, ?_, hv.df⟩
  · rw [winB]; exact hm.mono (by omega)
  · rw [winB]; exact hn.mono (by omega)
  · rw [winB]; unfold Apart at *; omega

/-- **The entry** from the views: the frame and `out` owned, the window below the frame read-only. -/
theorem entry0 (hv : PreV m) :
    At2H k m 80 (Ow m) cE (fun _ _ => True) (entryG m 80 []) ⟨m, Host.addrOf k⟩ := by
  have hsp := hv.sp
  obtain ⟨hc0m, hc0n, hc0g⟩ := hv.cell0
  have hn := hc0n
  unfold NoWrap at hn
  have hWc : (W 112 m).toNat = (rspOf m).toNat - (stack + 112) := toNat_below hsp
  have hF : (Fb m).toNat = (rspOf m).toNat - 80 := toNat_below (by omega)
  have e1 : W 112 m + BitVec.ofNat 64 (stack + 32) = Fb m := BitVec.eq_of_toNat_eq (by
    rw [toNat_add_ofNat _ _ (by omega_only [hn, hWc]), hWc, hF]; omega_only [hsp])
  have h := Sep.cut (pre := []) (post := [(outP m, 24)]) (o := stack + 32)
    (show Sep m.dmem ([] ++ (W 112 m, stack + 120) :: [(outP m, 24)]) (ro m) from hv.sep) (by omega)
  rw [e1, show stack + 120 - (stack + 32) = 88 by omega] at h
  have hS' : Sep m.dmem (entryCells m 80 [(5, 24)]) [(W 112 m, stack + 32)] := by
    rw [show entryCells m 80 [(5, 24)] = [(Fb m, 88), (outP m, 24)] from rfl]
    exact h.sub (I := [1, 2]) (J := [0]) (by decide) (by cells) (by cells) (by decide)
  refine At2H.entryV (rest := [(5, 24)]) hS' (by decide) (fun c hc o ho => ?_) fun o ho => ?_
  · have hp : 0 < c.2 := by
      simp only [entryCells, List.map, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact Nat.succ_pos _
    simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · rw [winB]
      exact (hS'.ro c hc _ (List.mem_singleton_self _)).apart hp (by dsimp only; omega)
    · exact hS'.reg c (List.mem_append_left _ hc)
  · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · rw [winB]; exact hc0n.mono (by omega)
    · exact AllocModel.base_nw

/-- The placements as a heap range at the entry. -/
theorem entryH (hv : PreV m) :
    At2H k m 80 (Ow m) cH (fun _ _ => True) (entryG m 80 []) ⟨m, Host.addrOf k⟩ := by
  have hE := entry0 (k := k) hv
  have hsp := hv.sp
  have hn59 := hv.n59
  obtain ⟨hc0m, hc0n, hc0g⟩ := hv.cell0
  have hn := hc0n
  unfold NoWrap at hn
  have hWc : (W 112 m).toNat = (rspOf m).toNat - (stack + 112) := toNat_below hsp
  have hF : (Fb m).toNat = (rspOf m).toNat - 80 := toNat_below (by omega)
  have hrl := (rspOf m).isLt
  refine at2H_cut rfl (At2H.addHeapRo hE rfl hv.sep (e := (.var 2, x16 (.var 8))) (x := plP m)
    (l := 16 * nOf m) ?_ (by simp [ro]) ?_ ?_ ?_ trivial)
  · refine Prod.ext ?_ ?_
    · simp only [ev_var, vars_envAt]
      exact Fixed.rcx hE.fixed
    · simp only [x16, ev_bin, ev_var, ev_lit, vars_envAt, Fixed.r8 hE.fixed]
      rw [X86.Pilot.EqTableSerial.shlB _ (by decide)]
      simp only [BitVec.toNat_ofNat]
      have h59 : (m.regs.get64 .r8).toNat < 2 ^ 59 := hn59
      unfold nOf reg
      omega
  · intro r b n hb
    have hb' : [(Fb m, 88), (outP m, 24)][r]? = some (b, n) := hb
    rcases r with _ | _ | r <;> simp at hb' <;> obtain ⟨rfl, rfl⟩ := hb'
    · refine ⟨(W 112 m, stack + 120), by simp [own], ?_⟩
      unfold Wi Within
      dsimp only
      omega
    · exact ⟨(outP m, 24), by simp [own], wi_refl _⟩
  · exact fun y hy => by cases hy
  · intro o ho
    simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · refine .inr ⟨by dsimp only; omega, (W 112 m, stack + 120), by simp [own], ?_⟩
      rw [winB]
      unfold Wi Within
      dsimp only
      omega
    · exact .inl rfl

end

end

end X86.Auto.WSplit
