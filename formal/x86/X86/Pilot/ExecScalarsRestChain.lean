module

public import X86.Pilot.ExecScalarsRestBase
public import X86.Cfg.Tac2
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the frees

From the base (`RB`) the points `RPt` of the frees: the hints table's (`t0step`, from the first call), then `next`'s
(`v0`), the links' slots' (`v1`), `chains`' (`v2`), `edges`' (`v3`), each freed when its capacity is nonzero (`nzL`).
-/

namespace X86.Pilot.ExecScalarsRest

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ExecPages
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsLoop
open X86.Pilot.ExecScalarsKeep X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemAt X86.Pilot.DropKit
open X86.Code.F.Execute_execute_scalars

@[expose] public section

/-- A block, if nonempty. -/
def nzL (b : BitVec 64 × Nat) : List (BitVec 64 × Nat) := if b.2 = 0 then [] else [b]

variable [AllocModel] [XHost]

section
variable {m : MachineData} (hs : Stk (1736 + cStk) m)
include hs

omit [XHost] in
/-- A frame word at a point is the base's. -/
theorem pt_fw {d0 d : MachineData} {L : List (BitVec 64 × Nat)} (hL : ∀ b ∈ L, OwnR m d0.dmem b)
    (he : Eff d0 d L (Wn m) (stack + cStk)) {o : Nat} (ho : o + 8 ≤ 1744) :
    word d.dmem (at' (Fr m) o) = word d0.dmem (at' (Fr m) o) := he.2.2.1.word fun i hi h => by
  have hw := fr_win hs (o := o) (n := 8) ho hi
  obtain ⟨hk, he'⟩ := inRange_eq hw
  have hWn := (win_facts hs).1
  rcases h with ⟨b, hb, h⟩ | h | h
  · exact win_notIn hs hL hk ⟨b, hb, by rw [he']; exact h⟩
  · exact not_inRange_of_apart (win_facts hs).2.symm hWn base_nw hk (by rw [he']; exact h)
  · exact winM_fr hs ho hi h

/-- **`free` of an owned block** at its call, then the next point. -/
theorem vfree {k j' : Nat} {env : Env} (hfree : Spec (Labels.label "free") FreePre FreePost) {d0 : MachineData}
    {L : List (BitVec 64 × Nat)} (hL : ∀ b ∈ L, OwnR m d0.dmem b) (hdf0 : d0.df = false)
    {b : BitVec 64 × Nat} (hb : OwnR m d0.dmem b) (hd : ∀ b' ∈ L, RR b' b) {st1 : MachineState}
    (hw1 : Mapped st1.data.dmem (Wn m) nWn) (he1 : Eff d0 st1.data L (Wn m) (stack + cStk))
    (hr1 : rspOf st1.data = F8 m) (hrdi : reg st1.data .rdi = b.1) (hpc : Stop.Ok env k st1 (.call "free" j')) :
    Eventually stepX (RPt k j' m d0 (L ++ [b])) st1 := by
  obtain ⟨hpre, hpost⟩ := pt_free hs hL hdf0 hb (fun b' hb' => hd b' hb' (hL b' hb').2.1 hb.2.1) hw1 he1 hr1 hrdi
  exact call_leaf hpc hfree hpre fun st2 hpc2 hsp2 hq =>
    .done _ ⟨hpc2, by rw [hsp2, hr1, f8_add hs], (hpost _ hq).1, (hpost _ hq).2⟩

/-- **A walk's leaf at a cut**, writing only the callees' window. -/
theorem vcut {k j j' : Nat} {d0 : MachineData} {L : List (BitVec 64 × Nat)} (hL : ∀ b ∈ L, OwnR m d0.dmem b)
    {st st1 : MachineState} (hP : RPt k j m d0 L st) (hf : SameOutside st.data.dmem st1.data.dmem (WinM m))
    (hk : Kept st.data.dmem st1.data.dmem) (hdf : st1.data.df = st.data.df) (hrsp : rspOf st1.data = rspOf st.data)
    (hpc : st1.pc = Host.addrOf (k + j')) : RPt k j' m d0 L st1 :=
  have h := pt_walk hs hL hP hf hk hdf
  ⟨hpc, hrsp.trans hP.rsp, h.1, h.2⟩

/-- **A walk's leaf at `free`'s call** on a nonempty block. -/
theorem vcall {k j j' : Nat} {env : Env} (hfree : Spec (Labels.label "free") FreePre FreePost) {d0 : MachineData}
    {L : List (BitVec 64 × Nat)} (hL : ∀ b ∈ L, OwnR m d0.dmem b) (hdf0 : d0.df = false)
    {b : BitVec 64 × Nat} (hb : OwnR m d0.dmem b) (hd : ∀ b' ∈ L, RR b' b) {st st1 : MachineState}
    (hP : RPt k j m d0 L st) (hf : SameOutside st.data.dmem st1.data.dmem (WinM m))
    (hk : Kept st.data.dmem st1.data.dmem) (hdf : st1.data.df = st.data.df) (hr1 : rspOf st1.data = F8 m)
    (hrdi : reg st1.data .rdi = b.1) (hpc : Stop.Ok env k st1 (.call "free" j')) :
    Eventually stepX (RPt k j' m d0 (L ++ [b])) st1 :=
  have h := pt_walk hs hL hP hf hk hdf
  vfree hs hfree hL hdf0 hb hd h.1 h.2 hr1 hrdi hpc

/-- The frame from its return slot, data memory at a point. -/
theorem pt_f8 {k j : Nat} {d0 : MachineData} {L : List (BitVec 64 × Nat)} {st : MachineState}
    (hP : RPt k j m d0 L st) : Mapped st.data.dmem (F8 m) 1752 ∧ NoWrap (F8 m) 1752 := by
  have e1 := f8_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have hW := (win_facts hs).1
  unfold NoWrap nWn at hW
  exact part_ok hP.wmap (by unfold NoWrap nWn; omega_only [hW]) (Kept.refl _) (by omega_only [e1, e2, hsp, hc])
    (by unfold nWn; omega_only [e1, e2, hsp, hc])

end

omit [AllocModel] [XHost] in
/-- A capacity's test at a cut leaf, on a frame word. -/
theorem zc_true [Labels] {E : Env} {w : BitVec 64} {c : Nat} (hE : E.load 0 c 8 = w)
    (h : (zc c).eval E = true) : w = 0 := by
  simp only [zc, SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_iff_eq] at h
  rw [← hE]
  exact h

omit [AllocModel] [XHost] in
theorem zc_false [Labels] {E : Env} {w : BitVec 64} {c : Nat} (hE : E.load 0 c 8 = w)
    (h : (zc c).eval E = false) : w ≠ 0 := by
  simp only [zc, SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_eq_false_iff_ne, ne_eq] at h
  rw [← hE]
  exact h

end

end X86.Pilot.ExecScalarsRest
