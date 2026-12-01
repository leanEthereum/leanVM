module

public import X86.Pilot.PutC
public import X86.Pilot.PutChain

/-!
# `Mem::put`: the lookup's result

`stepD`: `w44` from `A44`: the cell has no chain (to the outer loop's test, `H85`) or has chain `i` (`A46`). The
spread fuel is one turn more than what follows, else the model's propagation would be undefined. `Rg.keep`: the cut's
registers and words through a walk that writes no memory.
-/

namespace X86.Pilot.Put

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Code.F.Put_b99e3a94 X86.Pilot.PutWalks

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
/-- **The cut's registers and words** through a change of nothing but other registers. -/
theorem Rg.keep {m : MachineData} {st st' : MachineState} {P : BitVec 64} {cap n : Nat} (h : Rg m st P cap n)
    (hd : st'.data.dmem = st.data.dmem) (hdf : st'.data.df = st.data.df) (hsp : rspOf st'.data = rspOf st.data)
    (h15 : reg st'.data .r15 = reg st.data .r15) (h14 : reg st'.data .r14 = reg st.data .r14)
    (hbx : reg st'.data .rbx = reg st.data .rbx) (hbp : reg st'.data .rbp = reg st.data .rbp) : Rg m st' P cap n :=
  ⟨hsp.trans h.rsp, h15.trans h.r15, h14.trans h.r14, hbx.trans h.rbx, hbp.trans h.rbp, by rw [hd]; exact h.vhi,
    by rw [hd]; exact h.capw, by rw [hd]; exact h.ptrw,
    ⟨by rw [hd]; exact h.cf.words, hdf.trans h.cf.df, fun q hq hs => by rw [hd]; exact h.cf.kept q hq hs⟩⟩

variable [XHostV]

/-- The cell `c0` popped has chain `i`. -/
structure A46 (k : Nat) (m : MachineData) (st : MachineState) (P : BitVec 64) (cap n : Nat) (mw : MemW) (f i : Nat) :
    Prop where
  pc : st.pc = Host.addrOf (k + 46)
  rg : Rg m st P cap n
  mm : Mm m st.data.dmem P cap n mw
  get : mget mw.links (BitVec.ofNat 64 (u32 st.data.dmem (at' P (4 * n)))) = some i
  dx : reg st.data .rdx = BitVec.ofNat 64 i
  i32 : i < 2 ^ 32
  R : spreadE (vOf m) (f + 1) (u32 st.data.dmem (at' P (4 * n)) :: todoL st.data.dmem P n) mw = R0 m

theorem stepD {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState} {P : BitVec 64}
    {cap n : Nat} {mw : MemW} {f : Nat} (hA : A44 k m st P cap n mw f) :
    Eventually (stepX) (fun s => ∃ f', f = f' + 1 ∧ (H85 k m s f' ∨ ∃ i, A46 k m s P cap n mw f' i)) st := by
  rcases f with _ | f'
  · exact absurd (by rw [← hA.R]; rfl) hpre.fit
  have hko : KeptOut m.dmem st.data.dmem (InMem m.dmem (MOf m)) := fun q hq hs => hA.rg.cf.kept q hq hs
  have hFm := fr_kept hpre hko
  have mFn := (fr_map hpre).2
  let E := Env.ofMachine st.data [(F m, 120)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hFm, mFn⟩] []
  have hm : Match E S44 st.data := by match_with using [S44] [hA.rg.rsp] []
  ok_split w44_ok with cs0 k0 sp0 mem0 rg0
  walk_open hp w44 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  all_goals
    have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hrg : Rg m st1 P cap n := hA.rg.keep hd1 hm1.df
      ((show rspOf st1.data = F m + BitVec.ofNat 64 8 by reg_fast [] []).trans hA.rg.rsp.symm)
      (by show st1.data.regs.get64 _ = _; reg_fast [] []) (by show st1.data.regs.get64 _ = _; reg_fast [] [])
      (by show st1.data.regs.get64 _ = _; reg_fast [] []) (by show st1.data.regs.get64 _ = _; reg_fast [] [])
    have hc := hc1.1
    have hax : E.regs .rax = _ := hA.ax
    simp only [SBool.eval, Sym.eval, hax] at hc
  · refine .done _ ⟨f', rfl, .inl ⟨hpc1, P, cap, n, mw, hrg, by rw [hd1]; exact hA.mm, ?_⟩⟩
    rcases hg : mget mw.links (BitVec.ofNat 64 (u32 st.data.dmem (at' P (4 * n)))) with _ | i
    · have := hA.R
      simp only [spreadE, hg] at this
      rw [hd1]; exact this
    · simp [hg, CmpOp.apply, BinOp.apply] at hc
  · rcases hg : mget mw.links (BitVec.ofNat 64 (u32 st.data.dmem (at' P (4 * n)))) with _ | i
    · simp [hg, CmpOp.apply, BinOp.apply] at hc
    · obtain ⟨hdx, hi32⟩ := hA.dx i hg
      refine .done _ ⟨f', rfl, .inr ⟨i, hpc1, hrg, by rw [hd1]; exact hA.mm, by rw [hd1]; exact hg,
        ?_, hi32, by rw [hd1]; exact hA.R⟩⟩
      exact (show st1.data.regs.get64 .rdx = st.data.regs.get64 .rdx by reg_fast [] []).trans hdx

end

end X86.Pilot.Put
