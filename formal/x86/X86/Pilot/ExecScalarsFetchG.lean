module

public import X86.Pilot.ExecScalarsFetchWalks
public import X86.Pilot.ExecScalarsGKeep2
public import X86.Pilot.ExecScalarsHead
public meta import X86.Code.F.Execute_execute_scalars_3f9f3033
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the fetch's `grow_to`

`F1At` (301): the hints done, the `GPow` grown to `max(pc + 2, fp)`. `fetchG`: from `At44` by `wG`, the call to
`GPow::extend` by `GrowSpec` (`keep_g` after it) or, below the powers' length, none by `GrowSkip`.
-/

namespace X86.Pilot.ExecScalarsFetch

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsMemAt
open X86.Pilot.ExecScalarsGSpec X86.Pilot.ExecScalarsGKeep X86.Pilot.ExecScalarsHeadStep
open X86.Code.F.Execute_execute_scalars_3f9f3033

@[expose] public section

theorem nS_eval [Labels] {E : Env} {pc fp : Nat} (hb : E.regs .rbx = BitVec.ofNat 64 pc)
    (h14 : E.regs .r14 = BitVec.ofNat 64 fp) (hpc : pc < 2 ^ 32) (hfp : fp < 2 ^ 32) :
    nS.eval E = BitVec.ofNat 64 (max (pc + 2) fp) := by
  have e : UnOp.apply .trunc .W32 (BitVec.ofNat 64 fp) = BitVec.ofNat 64 fp :=
    X86.Pilot.ExecScalarsHeadStep.trunc_ofNat hfp
  simp only [UnOp.apply] at e
  simp only [nS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, UnOp.apply, hb, h14, low_W64, ext_W64, e]
  have h2 : (BitVec.ofNat 64 pc + 2#64) = BitVec.ofNat 64 (pc + 2) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [h2]
  have e1 : (BitVec.ofNat 64 (pc + 2)).toNat = pc + 2 := by simp; omega
  have e2 : (BitVec.ofNat 64 fp).toNat = fp := by simp; omega
  apply BitVec.eq_of_toNat_eq
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq,
      BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, e1, e2] at h
    obtain ⟨h1, h3⟩ := h
    have : fp ≠ pc + 2 := fun h' => h3 (by rw [h']) 
    rw [e1]; simp; omega
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq,
      BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, e1, e2, not_and, Decidable.not_not] at h
    rw [e2]; simp
    by_cases hc : pc + 2 ≤ fp
    · omega
    · have h' := h (by omega); have := congrArg BitVec.toNat h'; rw [e1, e2] at this; omega

theorem gEff_mono {S : Sem} {GR : GRep S} [AllocModel] {d d' : DataMem} {g : BitVec 64} {X Y : BitVec 64 → Prop}
    {gw : S.G} (he : GEff GR d d' g X gw) (h : ∀ q, X q → Y q) : GEff GR d d' g Y gw :=
  ⟨he.dec, he.inv, he.same.mono fun q hq => by
    rcases hq with hq | hq | hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl (h q hq)))
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr hq))), he.new, he.live, he.kept⟩

variable [AllocModel]

/-- **Frame bytes a `GPow` callee keeps**: outside the `GPow`'s header and its window. -/
theorem fr_callG {S : Sem} {GR : GRep S} {m : MachineData} {st st2 : MachineState} {gw : S.G}
    (bd : Body GR m st) (he : GEff GR st.data.dmem st2.data.dmem (at' (Fr m) 640) (WinM m) gw)
    {o n : Nat} (hon : o + n ≤ 1744) (hh : o + n ≤ 640 ∨ 736 ≤ o) : Agree st.data.dmem st2.data.dmem (at' (Fr m) o) n :=
  fun i hi => by
  have hs := bd.stk
  have hq := fr_win hs hon hi
  refine he.same _ fun h => ?_
  rcases h with h | h | h | h | h
  · exact fr_apart hs hon (by decide) (by omega) hi h
  · have := win_some bd hq
    rw [inG_fresh bd h] at this
    exact absurd this (by decide)
  · exact winM_fr hs hon hi h
  · have := bd.cf.kept _ (win_some bd hq)
    rw [h] at this
    exact absurd this (by decide)
  · exact win_notBase hs hq h

section
variable {S : Sem} (GR : GRep S) [XHostV]

/-- **The fetch** (301) in the turn from `s`, the hints' structures `x`, the `GPow` grown. -/
structure F1At (k : Nat) (m : MachineData) (s : StW S.G) (x : MemW × S.G × AdvW) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 301)
  bd : Body GR m st
  rbx : reg st.data .rbx = BitVec.ofNat 64 s.pc
  rbp : reg st.data .rbp = BitVec.ofNat 64 s.fp
  r14 : reg st.data .r14 = BitVec.ofNat 64 s.fp
  sv : Saved2 m s st.data.dmem
  dec : DecAt GR m st.data.dmem (x.1, S.grow x.2.1 (max (s.pc + 2) s.fp), x.2.2) s.tr
  ok : OkW s

end

end

end X86.Pilot.ExecScalarsFetch
