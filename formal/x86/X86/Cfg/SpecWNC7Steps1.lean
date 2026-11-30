module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7Steps1

/-!
# The Keccak permutation's pool task, every step's writes confined: `NC7Steps1`

`exit` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Steps1

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Inv1
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The exit**: the pushes popped, the return. -/
theorem exitW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hX : X593 k m st) : Eventually (wstepX Alloc.Reg (Wt m)) (Ret m) st := by
  have hcf := hX.cf
  obtain ⟨hmG, hnG⟩ := mapG hpre hcf.kept
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [hX.rsp]
  ok_split zX_0 with hsp hpop hmem
  walk_leavesWX hp zX hwf
    (allWithin_box zX zX_w (r := 0) (lo := 0) (hi := 41712) rfl (by decide) (covG7 hpre)) hX.pc hm [] as st' hm' hc hpc'
  refine .done _ ?_
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  refine ⟨exit_ret (r := 0) rfl hmG (o := 41712) (by decide) (hcf.word_at (by simp [wsX])) hpc',
    exit_rsp hm' rfl hsp (k := 41720) (g_ret m), fun g h1 h2 => hd ▸ hX.done g h1 h2, hd ▸ hX.frame,
    exit_saved hm' rfl hmG hpop (fun p hp => ?_) (fun q hq hn => ?_), hd ▸ hcf.kept, hm'.df.trans hcf.df⟩
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by decide, hcf.word_at (by simp [wsX])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pops]) hn

end

end X86.Pilot.NC7Steps1

end
