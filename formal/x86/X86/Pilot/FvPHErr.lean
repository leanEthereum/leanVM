module

public import X86.Pilot.FvPHOwn3
public import X86.Pilot.FvPHErrWalks
public import X86.Pilot.FvPGOpErr

/-!
# `leanvm_fv_prove`'s guest: the hints' loop's error (1084 to 1102)

`s1084` (the result's slot set), `s1086` (`Drop_4` of the groups), `s1090` (the groups' buffer's `free`), then
`FvPG.s1094` (the instructions' buffer's) and `FvPHd.s1100`: `hErr`, from `E1084`.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPOut X86.Pilot.FvPHErrWalks
open X86.Pilot.FvPHd (wsG wsG_ok)
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

/-- **The result's slot set**, at 1084. -/
theorem s1084 (hp : Placed code k) (hpre : Pre K Kn M m) {oc op hc hp' hn : BitVec 64} {L : List Pd}
    {st : MachineState} (hT : TP k K m 1084 L (wsG oc op hc hp' hn) st) (hL : ∀ p ∈ L, p.n = 0)
    {R : MachineState → Prop} (cont : ∀ st', TP k K m 1086 L (wsG oc op hc hp' hn) st' → Eventually stepX R st') :
    Eventually stepX R st := by
  have hwf := E_wf hpre hT.bd.kept (0 : BitVec 64)
  have hm := E_match hT.bd.rsp (0 : BitVec 64)
  ok_split f1084 with a0 ww
  refine walk_then hp w1084 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, trivial⟩
  exact cont st1 (FvPHd.leafAtW hpre hT hh rfl a0 (o := 11792) (w := 8) ww (by omega) (by omega) hL
    (fun x hx => by simp only [wsG, List.mem_cons, List.not_mem_nil, or_false] at hx; unfold frame
                    rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega)).1

/-- **`Drop_4` of the groups**, at 1086. -/
theorem s1086 (hp : Placed code k) (hpre : Pre K Kn M m)
    (hd4 : Spec (Labels.label X86.Code.F.Drop_4.sym) Drop4.Pre Drop4.Post) {oc op hc hp' hn : BitVec 64}
    {L : List Pd} {st : MachineState} (hT : TP k K m 1086 (d4P hp' hn :: L) (wsG oc op hc hp' hn) st)
    {R : MachineState → Prop}
    (cont : ∀ st', TP k K m 1090 L (wsG oc op hc hp' hn) st' → reg st'.data .rbx = hp' → Eventually stepX R st') :
    Eventually stepX R st := by
  have hk := hT.bd.kept
  have hwf := E_wf hpre hk (Host.addrOf (k + 1090)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1090)).toBitVec
  have hl : ∀ o v, (o, v) ∈ wsG oc op hc hp' hn →
      (E m st.data (Host.addrOf (k + 1090)).toBitVec).load 0 (o + 16) 8 = v := fun o v h =>
    ld hpre hk hT.ws h (by simp [wsG] at h; omega) _
  ok_split f1086 with c0 v0 d0 e0 b0
  refine walk_then hp w1086 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, trivial⟩
  have hbx : reg st1.data .rbx = hp' := (hh.1.regs .rbx _ b0).trans (hl 6392 hp' (by simp [wsG]))
  exact leafDrop hpre hT hh rfl c0 v0 ((hh.1.regs .rdi _ d0).trans (hl 6392 hp' (by simp [wsG])))
    (fun _ => (hh.1.regs .rsi _ e0).trans (hl 6400 hn (by simp [wsG]))) (wsG_ok _ _ _ _ _) hd4
    fun st' hT' hcs _ => cont st' hT' ((hcs .rbx rfl).trans hbx)

/-- **The groups' buffer's `free`** if allocated, at 1090: RBX the buffer. -/
theorem s1090 (hp : Placed code k) (hpre : Pre K Kn M m) (hs : Specs) {oc op hc hp' hn : BitVec 64} {L : List Pd}
    {st : MachineState} (hT : TP k K m 1090 (optF hc hp' ++ L) (wsG oc op hc hp' hn) st)
    (hbx : reg st.data .rbx = hp') {R : MachineState → Prop}
    (cont : ∀ st', TP k K m 1094 L (wsG oc op hc hp' hn) st' → Eventually stepX R st') : Eventually stepX R st := by
  have hk := hT.bd.kept
  have hwf := E_wf hpre hk (Host.addrOf (k + 1094)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1094)).toBitVec
  have hlc := ld hpre hk hT.ws (o := 6384) (v := hc) (by simp [wsG]) (by decide) (Host.addrOf (k + 1094)).toBitVec
  ok_split f1090 with a0 m0 k0 c1 v1 k1 d1
  refine walk_then hp w1090 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, fun st1 hh => ?_, trivial⟩
  · have h0 := hh.2.1.1
    dsimp only at h0
    rw [loadZ, beq_iff_eq, hlc] at h0
    rw [show optF hc hp' ++ L = L by rw [h0, optF_zero]] at hT
    exact cont st1 (leafAt hpre hT hh rfl a0 m0).1
  · have h0 := hh.2.1.1
    dsimp only at h0
    rw [loadZ, beq_eq_false_iff_ne, hlc] at h0
    rw [optF_ne hp' L h0] at hT
    exact leafDrop hpre hT hh rfl c1 v1 ((hh.1.regs .rdi _ d1).trans hbx) (fun h => (rsi_not rfl h).elim)
      (wsG_ok _ _ _ _ _) hs.fr fun st' hT' _ _ => cont st' hT'

/-- **The hints' loop's error**: the drops, `Error::Guest` at 1102. -/
theorem hErr : HErr M k K Kn Kc := by
  intro hp hc m hpre st hE
  have hs := FvPOwn.specs hc
  have hT : TP k K m 1084 (d4P (word st.data.dmem (fa m 6392)) (word st.data.dmem (fa m 6400)) ::
      (optF (word st.data.dmem (fa m 6384)) (word st.data.dmem (fa m 6392)) ++
        optF (word st.data.dmem (fa m 480)) (word st.data.dmem (fa m 488))))
      (wsG (word st.data.dmem (fa m 480)) (word st.data.dmem (fa m 488)) (word st.data.dmem (fa m 6384))
        (word st.data.dmem (fa m 6392)) (word st.data.dmem (fa m 6400))) st := by
    refine ⟨hE.pc, hE.bd, hE.own, fun w hw => ?_⟩
    simp only [wsG, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine s1084 hp hpre hT (fun p hp' => ?_) fun st1 hT1 => ?_
  · rcases List.mem_cons.mp hp' with rfl | hp'
    · rfl
    · rcases List.mem_append.mp hp' with hp' | hp' <;> rw [(FvPPg.optF_eq hp').1] <;> rfl
  refine s1086 hp hpre hc.dHints hT1 fun st2 hT2 hbx => ?_
  refine s1090 hp hpre hs hT2 hbx fun st3 hT3 => ?_
  have hT3' : TP k K m 1094 _ (FvPG.wsO (word st.data.dmem (fa m 480)) (word st.data.dmem (fa m 488))) st3 :=
    ⟨hT3.pc, hT3.bd, hT3.own, fun w hw => hT3.ws w (by
      simp only [FvPG.wsO, List.mem_cons, List.not_mem_nil, or_false] at hw
      simp only [wsG, List.mem_cons, List.not_mem_nil, or_false]
      rcases hw with rfl | rfl <;> simp)⟩
  exact FvPG.errOp hp hpre hs hT3' (FvPHd.ans_guest hE.none)

end

end

end X86.Pilot.FvPH
