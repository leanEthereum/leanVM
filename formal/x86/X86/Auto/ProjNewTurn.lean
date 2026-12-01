module

public import X86.Auto.ProjNewMs
public meta import X86.Auto.ProjNewMs
public meta import X86.Sym

/-!
# `Projection::new`: a turn of the loop, to the next head or the return
-/

namespace X86.Auto.ProjNew

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot X86.Code.F.New_354f5ef1

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

theorem step6 (hpl : Placed code k) (hp : PreV m)
    (hmem : Spec (Labels.label "memset") X86.Pilot.Memset.Pre X86.Pilot.Memset.Post)
    {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 96 (allocO m 96 cW ++ J) c6 (InvC m) g st) :
    Eventually (stepX) (fun st2 => At2H k m 96 (allocO m 96 cW ++ J) c7 (InvM m)
      (gCH [] [] [] c6 c7 (relinE [] c6.toCut c7.toCut w6.S0) (c6.envAt k g st.data) st2.data) st2) st := by
  refine hA.walk hpl w6 (by walk_ret) ?_
  auto_leaves call
    (exact fun st1 hl => leafMs hp hmem hA st1 hl)

/-- The function's return: the caller's frame, `PostV`. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = X86.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostV m st.data

/-- The loop's exit leaf, as the walk gives it: back at the caller with the footprint, from a state at cut 7 holding
`InvM`; `PostV` from it is the return's assembly (not proved). -/
def RetLeaf (k : Nat) (m : MachineData) (J : List (BitVec 64 × Nat)) (st' : MachineState) : Prop :=
  ∃ (g : Nat → BitVec 64) (st : MachineState), At2H k m 96 (allocO m 96 cW ++ J) c7 (InvM m) g st ∧
    (g 24).toNat = 1 ∧ Match (c7.envAt k g st.data) w7.S1 st'.data ∧ st'.pc = X86.retOf m ∧
    rspOf st'.data = rspOf m + 8#64 ∧
    Saved m st'.data ∧ SameOutside m.dmem st'.data.dmem (fun a =>
      Foot m 96 (allocO m 96 cW ++ J) (c7.H k g st.data) a ∨
      ∃ r, r ∈ [1] ∧ ∃ b n, (c7.regions g)[r]? = some (b, n) ∧ InRange b n a)

/-- The `n = 0` return, as the walk gives it. -/
def RetLeaf0 (k : Nat) (m : MachineData) (J : List (BitVec 64 × Nat)) (st' : MachineState) : Prop :=
  ∃ (g : Nat → BitVec 64) (st : MachineState), At2H k m 96 (allocO m 96 cW ++ J) c3 (Inv3 m) g st ∧
    Match (c3.envAt k g st.data) w3.S0 st'.data ∧ st'.pc = X86.retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
    Saved m st'.data ∧ SameOutside m.dmem st'.data.dmem (fun a =>
      Foot m 96 (allocO m 96 cW ++ J) (c3.H k g st.data) a ∨
      ∃ r, r ∈ [1] ∧ ∃ b n, (c3.regions g)[r]? = some (b, n) ∧ InRange b n a)

theorem step4b (hpl : Placed code k)
    {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 96 (allocO m 96 cW ++ J) c3 (Inv3 m) g st) :
    Eventually (stepX) (fun st2 => RetLeaf0 k m J st2) st := by
  refine hA.walk hpl w3 (by walk_ret) ?_
  auto_leaves ret
    (auto_retW hA [1]
     exact ⟨g, st, hA, hm, h1, h2, h3, h4⟩)
    cut
    (obtain ⟨d1, h1, hn0, h30, -⟩ := hA.p
     auto_no [])

theorem step7 (hpl : Placed code k) (hp : PreV m)
    {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 96 (allocO m 96 cW ++ J) c7 (InvM m) g st) :
    Eventually (stepX) (fun st2 => At2H k m 96 (allocO m 96 cW ++ J) c5 (InvH m)
      (edgeG idN c7 c5 w7.S0 (c7.envAt k g st.data)) st2 ∨ RetLeaf k m J st2) st := by
  refine hA.walk hpl w7 (by walk_ret) ?_
  auto_leaves ret
    (auto_retW hA [1]
     have hc0 := hc.1
     simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, Bool.not_eq_false', beq_iff_eq] at hc0
     obtain ⟨⟨d1, h1', hnz, h30, -⟩, hpos, hle, -⟩ := hA.p
     have hn1 : (g 24).toNat = 1 := by
       have : g 24 = 1#64 := by
         have h5 : g 24 - 1#64 = 0#64 := hc0
         have h6 : g 24 - 1#64 + 1#64 = 0#64 + 1#64 := by rw [h5]
         rwa [BitVec.sub_add_cancel, BitVec.zero_add] at h6
       rw [this]; rfl
     exact .inr ⟨g, st, hA, hn1, hm, h1, h2, h3, h4⟩)
    cut
    (auto_toH hA c5 (InvH m) [InvH] with idN
     case el =>
       intro q hq
       have : c5.hregs = [] := by decide +kernel
       rw [this] at hq
       cases hq
     case inv.left =>
       exact coreLeaf (g' := edgeG idN c7 c5 w7.S0 (c7.envAt k g st.data)) hp hA hA.p.1 (by decide +kernel) hm
         (by decide +kernel)
         (edgeG_kept (js := [20, 21, 23, 30]) (by decide +kernel) (by simp))
         (edgeG_kept (js := [20, 21, 23, 30]) (by decide +kernel) (by simp))
         (edgeG_kept (js := [20, 21, 23, 30]) (by decide +kernel) (by simp))
         (edgeG_kept (js := [20, 21, 23, 30]) (by decide +kernel) (by simp))
     case inv.right.right.left =>
       obtain ⟨⟨d1, h1, hnz, h30, h23, hF, hFd, hL, hAl, hEff, hLq⟩, hpos, hle, hDone⟩ := hA.p
       have : (g 24 - 1#64).toNat = (g 24).toNat - 1 :=
         BitVec.toNat_sub_of_le (x := g 24) (y := 1#64) (by
           rw [BitVec.le_def]
           show 1 ≤ (g 24).toNat
           omega_only [hpos])
       omega_only [this, hle]
     case inv.right.right.right =>
       obtain ⟨⟨d1, h1, hnz, h30, h23, hF, hFd, hL, hAl, hEff, hLq⟩, hpos, hle, hDone⟩ := hA.p
       have hsub : (g 24 - 1#64).toNat = (g 24).toNat - 1 :=
         BitVec.toNat_sub_of_le (x := g 24) (y := 1#64) (by
           rw [BitVec.le_def]
           show 1 ≤ (g 24).toNat
           omega_only [hpos])
       have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
       have hwc := hp.sep.cell (c := (W m, stack + 400)) (by simp [own])
       have hSep := sep_fresh (hp.sep.map (W m, stack + 400) (by simp [own])) hF.2.1
       have hsp := hp.sp
       have hfbn : (fb m 96).toNat = (rspOf m).toNat - 96 := toNat_below (by omega_only [hsp])
       have hW0 : (W m).toNat = (rspOf m).toNat - (stack + 392) := toNat_below hsp
       have e : (2 : Nat) ^ 64 = 18446744073709551616 := by decide +kernel
       have hnwB : (g 23).toNat + 3136 * rn m ≤ 2 ^ 64 := hF.1
       have hDone' : Done st'.data (g 23) (rn m - (g 24).toNat + 1) := by
         refine done_keep (by omega_only [hnwB, hle, hpos]) (fun a h1' h2' => ?_) hDone
         refine hfr a fun ⟨c, hc', hin⟩ => ?_
         rw [List.mem_singleton] at hc'
         subst hc'
         have hin' := in_wi (fb_wi' hp) hwc.2.1 hin
         have h' := (inRange_iff hwc.2.1).mp hin'
         unfold SepH at hSep
         rcases hSep with h0 | h0 | h0
         · omega_only [h0, hnz]
         · omega_only [h0, hnz]
         · unfold Apart at h0
           omega_only [h0, h', h1', h2', hle, hpos, hnwB]
       have : rn m - (g 24 - 1#64).toNat = rn m - (g 24).toNat + 1 := by omega_only [hsub, hle, hpos]
       rw [this]
       exact hDone'
     )

omit [AllocModel] in
/-- The head's counter after a turn: one less. -/
theorem edge24 {g : Nat → BitVec 64} {st : MachineState} :
    edgeG idN c7 c5 w7.S0 (c7.envAt k g st.data) 24 = g 24 - 1#64 := by
  show At2H.g' (solveσ idN c7.toCut c5.toCut w7.S0) c7 c5
    (relinE (solveσ idN c7.toCut c5.toCut w7.S0) c7.toCut c5.toCut w7.S0) (c7.envAt k g st.data) 24 = _
  refine (At2H.g'_eq (v := .bin .sub .W64 (.var 24) (.lit 1)) (by decide +kernel)).trans ?_
  simp only [ev_bin, ev_var, ev_lit, vars_envAt, ap_sub]

end

end

end X86.Auto.ProjNew
