module

public import X86.Pilot.LogBelowAt

/-!
# `GPow::log_below`: the exit

`w77`: EAX the tag, EDX the value's low half, the pops, the return.
-/

namespace X86.Pilot.LogBelow

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GPowX X86.Pilot.ExtKit X86.Cfg X86.Code.F.Log_below_bcb8c248
  X86.Pilot.LogBelowWalks

@[expose] public section

theorem trunc_tag (c : Prop) [Decidable c] :
    UnOp.apply .trunc .W32 (if c then (1 : BitVec 64) else 0) = if c then 1 else 0 := by
  split <;> rfl

section
variable [AllocModel] [XHostV]

/-- **The exit**: from `At77`, the return with the postcondition. -/
theorem exit {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hA : At77 k m st) : Eventually (stepX) (Ret m) st := by
  have g := hpre.geo
  have gf := g.f
  have glo := g.lo
  have gtop := g.top
  have fM := hA.fM
  have fN : NoWrap (FL m) 120 := by unfold NoWrap; omega
  have fN' := fN
  unfold NoWrap at fN'
  let E := Env.ofMachine st.data [(FL m, 120)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E S30 st.data := by match_auto using [S30] [hA.rsp]
  ok_split w77_ok with c1 c2 c3 c4 c5 c6
  walk_leaves hp w77 hwf hA.pc hm []
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf c5
  have hw : ∀ p ∈ wsL m, word st.data.dmem (FL m + BitVec.ofNat 64 p.1) = p.2 := hA.words
  refine .done _ ⟨exit_ret (r := 0) (o := 112) rfl fM (by decide)
    (hw (112, _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) hpc',
    exit_rsp hm' rfl c3 (by rw [show (8#64) = BitVec.ofNat 64 8 from rfl, ← FL_add, BitVec.add_assoc,
      ← BitVec.ofNat_add]), ?_, ?_, by rw [hd]; exact hA.mem, ?_, by rw [hm'.df]; exact hA.df⟩
  · rw [show reg st'.data .rax = _ from hm'.regs .rax _ c1]
    show UnOp.apply .trunc .W32 (reg st.data .rbp) = _
    rw [hA.rbp, trunc_tag]
  · intro K hK
    rw [show reg st'.data .rdx = _ from hm'.regs .rdx _ c2]
    exact hA.r15 K hK
  · refine exit_saved hm' rfl fM c4 (fun p hp => ?_) fun q hq hn => ?_
    · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, hw (64, _) (.head _)⟩
      · exact ⟨by decide, hw (72, _) (.tail _ (.head _))⟩
      · exact ⟨by decide, hw (80, _) (.tail _ (.tail _ (.head _)))⟩
      · exact ⟨by decide, hw (88, _) (.tail _ (.tail _ (.tail _ (.head _))))⟩
      · exact ⟨by decide, hw (96, _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩
      · exact ⟨by decide, hw (104, _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩
    · exfalso
      cases q <;> simp_all [calleeSaved, pops]

end

end

end X86.Pilot.LogBelow
