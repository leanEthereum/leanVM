module

public import X86.Auto.LinkEff
public import X86.Auto.LinkCall
public import X86.Auto.LinkTWalks
public import X86.Auto.Leaf
public import X86.Cfg.Tac2
public meta import X86.Auto.LinkTWalks
public meta import X86.Sym

/-!
# `Mem::link` by autoproof: the frame, the invariants, the entry

The cuts run over the erased entry `E0 m` (the `Mem`'s blocks at the entry erased, `At2H.erase`), with the outer
ranges `OA m` (the callees' window, the registry) and one-byte ranges `J` (`J1`). Each cut's invariant states the
`Mem` so far as an effect from the entry (`Ef`) with turn `t`'s model (`tm`, `tA` .. `tD`, `lkE`, `link1`), and the
named values the walks after it use.
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Code.F.Link_365d34c1
open X86.Auto.LinkT

@[expose] public section

variable [AllocModel]

/-- The `Mem`'s header. -/
abbrev MOf (m : MachineData) : BitVec 64 := reg m .rdi

/-- The entry with the `Mem`'s blocks erased. -/
noncomputable abbrev E0 (m : MachineData) : MachineData := eraseM m (InMem m.dmem (MOf m))

/-- The callees' window below the frame. -/
def cW : Nat := cStk - 8

/-- The outer ranges: the callees' window, the registry. -/
noncomputable abbrev OA (m : MachineData) : List (BitVec 64 × Nat) := allocO (E0 m) 96 cW

/-- Turn `t`'s cell (`a`, then `b`), its other cell, the `Mem` at its head. -/
def xOf (m : MachineData) (t : Nat) : Nat := if t = 0 then aOf m else bOf m
def yOf (m : MachineData) (t : Nat) : Nat := if t = 0 then bOf m else aOf m
def mOf (m : MachineData) (t : Nat) : MemW := if t = 0 then mwOf m else (mwOf m).link1 (aOf m) (bOf m)

/-- **The head of turn `t`.** -/
def IH (t : Nat) (m : MachineData) (_ : Nat → BitVec 64) (d : MachineData) : Prop := Ef m (MOf m) d (mOf m t)

omit [AllocModel] in
theorem lStk_eq : lStk = 4184 := rfl
omit [AllocModel] in
theorem cW_eq : cW = 4088 := rfl

section
variable {m : MachineData}

theorem stk (hpre : Pre m) : Stk lStk m := hpre.1.stk

/-- The window and the frame: data memory at the erased entry. -/
theorem allocWin (hpre : Pre m) : AllocWin (E0 m) 96 cW := by
  have hs := stk hpre
  have hM := hpre.1.memAt
  have e : winBase (E0 m) 96 cW = W lStk m := by
    unfold winBase W lStk fsz cW
    show rspOf m - _ = rspOf m - _
    rw [show stack + (cStk - 8) + 96 = stack + (cStk + 88) by unfold cStk; omega]
  have hsp := hs.sp
  refine ⟨by show _ ≤ (rspOf m).toNat; rw [cW_eq]; rw [lStk_eq] at hsp; omega, ?_, ?_, ?_, hs.df⟩
  · rw [e]
    intro i hi
    rw [cW_eq] at hi
    rw [eraseM_out (hM.notMem (by rw [lStk_eq]; omega))]
    exact hs.wMap i (by rw [lStk_eq]; omega)
  · rw [e]
    exact hs.wNw.mono (by rw [lStk_eq, cW_eq]; omega)
  · rw [e]
    exact hs.wG.mono (by rw [lStk_eq, cW_eq]; omega) (Nat.le_refl _)


/-- Facts about the frame and the window at the entry. -/
theorem frame (hpre : Pre m) :
    (rspOf m - BitVec.ofNat 64 96).toNat = (rspOf m).toNat - 96 ∧
      (W lStk m).toNat = (rspOf m).toNat - (stack + lStk) ∧
      stack + lStk ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have hs := stk hpre
  have hsp := hs.sp
  have hn := hs.wNw
  unfold NoWrap at hn
  have e1 : (W lStk m).toNat = (rspOf m).toNat - (stack + lStk) := toNat_below hsp
  refine ⟨toNat_below (by rw [lStk_eq] at hsp; omega), e1, hsp, by omega⟩

/-- A byte of the frame or the return address is in the window. -/
theorem frameWin (hpre : Pre m) {q : BitVec 64} (h : InRange (rspOf m - BitVec.ofNat 64 96) 104 q) : Link.Win m q := by
  obtain ⟨e0, e1, hsp, hn⟩ := frame hpre
  unfold Link.Win
  rw [lStk_eq] at e1 hsp ⊢
  have n1 : NoWrap (rspOf m - BitVec.ofNat 64 96) 104 := by unfold NoWrap; omega_only [e0, hn, hsp]
  have n2 : NoWrap (W 4184 m) (stack + 4184 + 8) := by unfold NoWrap; omega_only [e1, hn, hsp]
  rw [X86.Sym.inRange_iff n1] at h
  rw [X86.Sym.inRange_iff n2]
  omega_only [e0, e1, hn, hsp, h]

end

variable [XHostV] {k : Nat} {m : MachineData}

/-- **The entry, the `Mem`'s blocks erased.** -/
theorem entryE (hpre : Pre m) :
    At2H k (E0 m) 96 (OA m ++ xJ m (InMem m.dmem (MOf m))) cE (fun _ _ => True) (entryG m 96 [])
      ⟨m, Host.addrOf k⟩ := by
  have hM := hpre.1.memAt
  have hs := stk hpre
  obtain ⟨e0, e1, hsp, hn⟩ := frame hpre
  have hwN := hs.wNw
  have hG := hs.wG
  have hW := hM.hW
  have hMG := hM.hG
  have hMn := hM.hNw
  unfold NoWrap at hwN hMn
  unfold Apart at hG hW hMG
  have hb := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hb
  rw [lStk_eq] at *
  have hfM : Mapped m.dmem (rspOf m - BitVec.ofNat 64 96) 104 :=
    X86.mapped_sub hs.wMap hs.wNw (by rw [e1, e0]; omega_only [hsp]) (by rw [e1, e0]; omega_only [hsp, hn])
  have hE : At2H k m 96 (OA m) cE (fun _ _ => True) (entryG m 96 []) ⟨m, Host.addrOf k⟩ := by
    have hfN : NoWrap (rspOf m - BitVec.ofNat 64 96) 104 := by unfold NoWrap; omega_only [e0, hn, hsp]
    refine entryO (Env.wf_of ⟨⟨hfM, hfN⟩,
      ⟨hM.hMap, hM.hNw⟩, trivial⟩ (List.pairwise_pair.mpr (by
        show Apart (rspOf m - BitVec.ofNat 64 96) 104 (reg m .rdi) 144
        unfold Apart
        omega_only [e0, e1, hsp, hW, hn]))) (fun r b n hb o ho => ?_) (allocWin hpre).onw
    have hb' : [(rspOf m - BitVec.ofNat 64 96, 104), (reg m .rdi, 144)][r]? = some (b, n) := hb
    simp only [OA, allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
    have ew : (winBase (E0 m) 96 cW).toNat = (rspOf m).toNat - (stack + 4184) := by
      show (rspOf m - BitVec.ofNat 64 (stack + cW + 96)).toNat = _
      rw [cW_eq]
      exact toNat_below (by omega_only [hsp])
    unfold Apart
    rcases r with _ | _ | r <;> simp at hb' <;> obtain ⟨rfl, rfl⟩ := hb' <;> rcases ho with rfl | rfl <;>
      (try dsimp only) <;> (try rw [cW_eq] at *) <;> omega_only [ew, e0, e1, hsp, hn, hW, hMG, hMn, hG, hb]
  refine At2H.erase hE (fun r b n hb a ha hx => ?_) (fun i hi hx => ?_) (fun x hx => by
    rw [show cE.H k (entryG m 96 []) m = [] from rfl] at hx
    cases hx)
  · have hb' : [(rspOf m - BitVec.ofNat 64 96, 104), (reg m .rdi, 144)][r]? = some (b, n) := hb
    rcases r with _ | _ | r <;> simp at hb' <;> obtain ⟨rfl, rfl⟩ := hb'
    · exact hM.notMemQ (frameWin hpre ha) hx
    · obtain ⟨hk', e⟩ := inRange_eq ha
      rw [← e] at hx
      exact hM.hdrNotMem hk' hx
  · refine hM.notMemQ (frameWin hpre ?_) hx
    have n1 : NoWrap (rspOf m - BitVec.ofNat 64 96) 104 := by unfold NoWrap; omega_only [e0, hn, hsp]
    rw [X86.Sym.inRange_iff n1, X86.Sym.toNat_add_ofNat _ _ (by omega_only [hn, hi]), e0]
    omega_only [hsp, hi]

/-- **A leaf's writes in the frame** (region 0, below the return address) are in the window. -/
theorem inLimWin (hpre : Pre m) {O : List (BitVec 64 × Nat)} {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 m) 96 O A P g st) (hr : A.rs[0]? = some (17, 104)) {l : List (Nat × Nat × Nat)}
    (hl : l.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 104)) = true) {a : BitVec 64}
    (h : InLim (A.envAt k g st.data) l a) : Link.Win m a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  obtain ⟨h0, hle⟩ := hq'
  rw [h0] at hb
  have hb' : (A.regions g)[0]? = some (b, sz) := hb
  rw [Cut.regions_get, hr] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  have e := hA.fixed.base_eq
  obtain ⟨e0, -, hsp, hn⟩ := frame hpre
  refine frameWin hpre ?_
  have n1 : NoWrap (rspOf m - BitVec.ofNat 64 96) 104 := by unfold NoWrap; omega_only [e0, hn, hsp]
  rw [X86.Sym.inRange_iff n1]
  rw [e] at h1 h2
  show (rspOf m - BitVec.ofNat 64 96).toNat ≤ a.toNat ∧ a.toNat < (rspOf m - BitVec.ofNat 64 96).toNat + 104
  have : rspOf (E0 m) = rspOf m := rfl
  rw [this] at h1 h2
  omega

/-- **The entry**: the stack array `[(a, b), (b, a)]` written, turn 0's head. -/
theorem entry (hp : Placed code k) (hpre : Pre m) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cH0 (IH 0 m) g st)
      ⟨m, Host.addrOf k⟩ := by
  have hE := entryE (k := k) hpre
  have hM := hpre.1.memAt
  refine hE.walk hp wE (by walk_ret) ?_
  auto_leaves (fail "no return")
    (refine leafToH hE (σ0 := named) (B := cH0) (P' := IH 0 m) (by decide +kernel) fun st' hm hc =>
      ⟨fun q hq => by simp [cH0] at hq, ?_, fun hB => ⟨_, J1.xJ, _, hB⟩⟩
     show Ef m (MOf m) st'.data (mOf m 0)
     rw [show mOf m 0 = mwOf m from rfl]
     exact Ef.walk hM (d := m) hM.refl (hm.sameOutside_within hE.wf (writesWithin_limOf _))
       (fun q h => inLimWin hpre hE rfl (by decide +kernel) h) (hm.kept hE.wf))
    (fail "no call")

end

end X86.Auto.Link
