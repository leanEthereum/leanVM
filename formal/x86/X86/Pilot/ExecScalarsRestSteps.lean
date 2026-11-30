module

public import X86.Pilot.ExecScalarsRestFin
public import X86.Pilot.ExecScalarsFinOk
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the end's first walk, the drop, the return

`first`: from the copy (1111) the result's words 24, 232, 240 and the hints table's `free` (to 1118, the base `RB`).
`dstep`: the `GPow`'s drop glue on frame 640 (1259 to 1263), its blocks the representation's (`GDropLaw`). `estep`:
the pops and the return, with the contract's postcondition (`fin_post`).
-/

namespace X86.Pilot.ExecScalarsRest

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ExecPages
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsLoop
open X86.Pilot.ExecScalarsKeep X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemAt X86.Pilot.DropKit
open X86.Pilot.ExecScalarsFinCopy X86.Pilot.ExecScalarsLiveKit X86.Pilot.ExecScalarsFetch
open X86.Pilot.ExecScalarsFinMax X86.Code.F.Execute_execute_scalars

@[expose] public section

theorem outW_parts {S' : SState} (h : outW S' = true) : loadSym S'.mem 1 24 8 = .reg .r14 ∧
    loadSym S'.mem 1 232 8 = .reg .r12 ∧ loadSym S'.mem 1 240 8 = .reg .rbx := by
  simp only [outW, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

variable [AllocModel] [XHost]

section
variable {S : Sem} {GR : GRep S} {k : Nat} {m : MachineData}

/-- **The first walk and the hints table's `free`**: from the copy (1111) to 1118, the base at the call. -/
theorem first (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) {s : StW S.G}
    {st0 st : MachineState} (hX : CpAt GR k m s st0 st) (ho : OutOk m) :
    Eventually stepX (fun st' => ∃ d0, RB GR m s d0 ∧ RPt k 1118 m d0 [tB (reg d0 .rdi) (ctx m).nops] st') st := by
  have bd := hX.mx.bd
  have hs := bd.stk
  have hr := bd.rep
  have e2 := wn_nat hs
  have e3 := f8_nat hs
  have hsp := hs.sp
  have hcs : cStk = 4096 := rfl
  obtain ⟨hWn, -⟩ := win_facts hs
  unfold NoWrap nWn at hWn
  have hF8 : Mapped st.data.dmem (F8 m) 1752 ∧ NoWrap (F8 m) 1752 :=
    ⟨(f8_mapE bd).1.of_kept hX.kept, (f8_mapE bd).2⟩
  have hOm : Mapped st.data.dmem (outP m) 248 :=
    (Agree.mapped (agree_mE bd ho.map ho.nw ho.w ho.g) ho.map).of_kept hX.kept
  have hOw := ho.w
  have hOn := ho.nw
  unfold Apart nWn at hOw
  unfold NoWrap at hOn
  have aFO : Apart (F8 m) 1752 (outP m) 248 := by unfold Apart; omega_only [hOw, e2, e3, hsp, hcs]
  have hwf : (Env.ofMachine st.data [(F8 m, 1752), (outP m, 248)] (fun _ => 0)
      (Host.addrOf (k + 1118)).toBitVec).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨hF8, ⟨hOm, ho.nw⟩, trivial⟩
    · simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        List.Pairwise.nil, and_true, false_implies, implies_true]
      exact aFO
  let E := Env.ofMachine st.data [(F8 m, 1752), (outP m, 248)] (fun _ => 0) (Host.addrOf (k + 1118)).toBitVec
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := hX.rsp.trans (f8_add hs).symm
  have hr15 : st.data.regs.get64 .r15 = outP m := hX.r15
  have hm : Match E SR0 st.data := by match_with using [SR0] [hrsp8, hr15] []
  have hS0 : SameOutside st0.data.dmem st.data.dmem (X0 m) := hX.same
  have h440 : E.load 0 448 8 = word st0.data.dmem (at' (Fr m) 440) := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), show F8 m + BitVec.ofNat 64 448 = at' (Fr m) 440 from f8_at hs 440]
    exact fw0 hs ho hS0 (by decide) (by decide)
  walk_open hp wR0 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · exact absurd (zc_true h440 hc1.1) hr.hints.1
  · ok_split wR0_f with g1 g2 g3 g4 g5 g6 g7 g8
    obtain ⟨o24, o232, o240⟩ := outW_parts g8
    have hwO : ∀ o, o + 8 ≤ 248 → word st1.data.dmem (outP m + BitVec.ofNat 64 o) =
        (loadSym wR0.S1.mem 1 o 8).eval E := fun o ho' => hm1.word hwf (r := 1) (sz := 248) (by rw [g6]; rfl) rfl ho'
    have hf1 : SameOutside st.data.dmem st1.data.dmem fun q => WinM m q ∨ InRange (at' (outP m) 24) 8 q ∨
        InRange (at' (outP m) 232) 16 q :=
      (hm1.sameOutside_within hwf g7).mono fun q ⟨p, hp, b', sz', hbq, h1, h2⟩ => by
        simp only [Env.ofMachine_regions] at hbq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;>
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hbq <;>
          obtain ⟨rfl, rfl⟩ := hbq <;> dsimp only at h1 h2
        · refine .inl ?_
          unfold WinM
          rw [X86.Sym.inRange_iff (by omega_only [hWn, hcs])]
          omega_only [h1, h2, e2, e3, hsp, hcs]
        · refine .inr (.inl ?_)
          unfold at'
          rw [X86.Sym.inRange_iff (by rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]; omega),
            X86.Sym.toNat_add_ofNat _ _ (by omega)]
          omega
        · refine .inr (.inr ?_)
          unfold at'
          rw [X86.Sym.inRange_iff (by rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]; omega),
            X86.Sym.toNat_add_ofNat _ _ (by omega)]
          omega
    have hr1 : rspOf st1.data = F8 m := (reg_of hm1 g4).trans (ptr0 rfl)
    have hB : RB GR m s st1.data := rb_of hX ho hf1 (hm1.kept hwf) hm1.df hr1 ((reg_of hm1 g5).trans hX.rbp)
      ((hwO 24 (by decide)).trans (by rw [o24]; exact hX.r14))
      ((hwO 232 (by decide)).trans (by rw [o232]; exact hX.r12))
      ((hwO 240 (by decide)).trans (by rw [o240]; exact hX.rbx))
    exact Eventually.mono (vfree hs hfree (L := []) (fun _ h => absurd h List.not_mem_nil) hB.df
      (hB.own _ (by simp [fgL]) hB.t0) (fun _ h => absurd h List.not_mem_nil) hB.wmap (eff_refl hs _) hr1 rfl
      hpc1) fun st' h' => ⟨st1.data, hB, h'⟩

end

end

end X86.Pilot.ExecScalarsRest
