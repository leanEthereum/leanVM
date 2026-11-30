module

public import X86.Pilot.EqSumsS162
import all X86.Pilot.EqSumsWalks
public meta import X86.Code.F.Multilinear_eq_sums
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: the return

`s204Ok`: from `free(lo)`'s return (`A204`), walk `w204` pops the callee-saved registers and returns; `Post` from
what `A204` carries.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums

@[expose] public section

theorem w204_pops : popsOk w204.S0 0 [(.rbx, 280), (.r12, 288), (.r13, 296), (.r14, 304), (.r15, 312), (.rbp, 320)] =
    true := by
  decide +kernel

theorem popsW {m d : MachineData} (hcf : CallFrame m (B m) (ws m) d) :
    ∀ p ∈ pops, p.2 + 8 ≤ 336 ∧ word d.dmem (B m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1 := by
  intro p hp
  simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hcf.word_at (by simp [ws])⟩

section
variable [XHost] [AllocModel]

/-- **The return.** -/
theorem s204Ok {D k : Nat} (hp : Placed code k) : S204 D k := by
  intro m hpre s st hA
  have hs := hpre.stk
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have hk := hA.cf.kept
  have hBm := frameM hs hk
  have hal := hpre.al
  have e := fr_eq D
  let E := Env.ofMachine st.data [(B m, 336)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [hBm] [hB, hW, hsp, hr8, e]
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 16 := hA.rsp
  have hm : Match E EqSumsWalks.S204 st.data := by match_with using [EqSumsWalks.S204] [hrsp] [hB, hal, hsp, e]
  ok_split w204_ok with x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  walk_open hp w204 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf x8
  have hsP : sP m st1.data = s := by unfold sP; rw [hd]; exact hA.out.2.1
  refine .done _ ⟨exit_ret (r := 0) rfl hBm.1 (o := 328) (by decide) (hA.cf.word_at (by simp [ws])) hpc1,
    exit_rsp hm1 rfl x3 (k := 336) (by rw [← r_add 328 m, BitVec.add_assoc, ← BitVec.ofNat_add]), ?_, ?_, ?_,
    fun q _ hq => by rw [hd]; exact hA.lvo q hq, ?_, by rw [hd]; exact hA.fr,
    exit_saved hm1 rfl hBm.1 w204_pops (popsW hA.cf) ?_, hk.trans (hm1.kept hwf), hm1.df.trans hA.cf.df⟩
  · rw [hd, hA.out.1]
    exact ofN _
  · rw [hd]
    exact hA.out.2.2.trans (ofN _)
  · rw [hsP, hd]
    exact hA.sblk
  · intro t ht
    rw [hsP, hd]
    exact hA.sum t ht
  · intro r hr hn
    have := calleeSaved_mem hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp) hn

end

end

end X86.Pilot.EqSums
