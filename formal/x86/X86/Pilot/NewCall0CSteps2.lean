module

public import X86.Pilot.NewCall0CW40
public import X86.Pilot.NewCall0CNs
public import X86.Pilot.NewCall0CSteps
import all X86.Pilot.NewCall0W0
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: a child slot's announced scalars, `next_scalar`

`s97`: the loop's head (97) calls `next_scalar` on the transcript in state `j` (`annS`), back at 102 with the output's
tag, the scalar's limbs and the transcript in state `j + 1` in the stream, the tag one past its end.
-/

namespace X86.Pilot.NewCall0CSteps2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0W0 X86.Pilot.NewCall0CModel

@[expose] public section

variable [AllocModel] [XHost]

/-- **The announced scalar `j`** (97 to 102). -/
theorem s97 {k : Nat} (hp : Placed code k)
    (hns : Spec (Labels.label X86.Code.F.Next_scalar.sym) NextScalar.PreImg NextScalar.Post) : S97 k := by
  intro m hpre hc i d0 j st h0 hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 102)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S97 st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.r15, .ptr 0 592),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.r12.trans (eval_ptr rfl 1232).symm, hX.r13.trans (eval_ptr rfl 1247).symm,
        hX.r15.trans (eval_ptr rfl 592).symm, hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w97_ok with kp si di sp r12 r13 r15 ra ww rg
  walk_open hp w97 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf ww (r := 0) rfl (by decide)
  refine ns_call hns hpre hc h0 hX.cb hX.tm hf1 (hm1.kept hwf) hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    ((reg_of hm1 si).trans (eval_ptr rfl 1232)) ((reg_of hm1 di).trans (eval_ptr rfl 592)) hpc1
    fun st2 hpc2 hB2 hcs hf2 _ _ hok her => .done _ ⟨hpc2, hB2, hX.lt,
      (hcs .r12 rfl).trans ((reg_of hm1 r12).trans (eval_ptr rfl 1232)),
      (hcs .r13 rfl).trans ((reg_of hm1 r13).trans (eval_ptr rfl 1247)),
      (hcs .r15 rfl).trans ((reg_of hm1 r15).trans (eval_ptr rfl 592)),
      (hcs .rbp rfl).trans ((reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp), hX.j8,
      (hcs .rbx rfl).trans ((reg_all hm1 kp (q := .rbx) (by simp)).trans hX.rbx),
      (hcs .r14 rfl).trans ((reg_all hm1 kp (q := .r14) (by simp)).trans hX.r14), hX.jl,
      hX.an.keep hpre (by have := hX.j8; omega) hf2 (fun q hq => by unfold NsW at hq; omega),
      fun hlt => ?_, her, (w40_keep hpre hf2 fun q hq => by unfold NsW at hq; omega).trans hX.w40⟩
  obtain ⟨h0w, hw0, hw1, hT⟩ := hok hlt
  refine ⟨h0w, hw0, hw1, ?_⟩
  rw [annS_succ]
  exact hT

end

end X86.Pilot.NewCall0CSteps2
