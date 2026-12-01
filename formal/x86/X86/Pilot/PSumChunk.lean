module

public import X86.Pilot.PSumKit
public meta import X86.Code.F.Sumcheck_product_sumcheck_79cce789
public meta import X86.Sym

/-!
# `sumcheck::product_sumcheck`: a chunk's start (62 to 64)

R11 cleared, nothing written (`w62`).
-/

namespace X86.Pilot.PSumChunk

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PSumDefs X86.Pilot.PSumCuts
  X86.Pilot.PSumKit X86.Pilot.PSumWalks X86.Code.F.Sumcheck_product_sumcheck_79cce789

@[expose] public section

variable [AllocModel] [XHostV]

/-- The one-region environment of a walk from a cut. -/
abbrev E0 (m : MachineData) (st : MachineState) (ret : BitVec 64) : Env :=
  Env.ofMachine st.data [(r0 m, 232)] (fun _ => 0) ret

theorem e0_wf {m : MachineData} (hpre : Pre m) {st : MachineState} (bd : Body m st) (ret : BitVec 64) :
    (E0 m st ret).WF :=
  Env.wf_of ⟨r0_ok hpre bd, trivial⟩ (List.pairwise_singleton _ _)

/-- `SB` matches a cut's machine. -/
theorem e0_sb {m : MachineData} (hpre : Pre m) {st : MachineState} (bd : Body m st) (ret : BitVec 64) :
    Match (E0 m st ret) SB st.data := by
  have hal := r0_al hpre
  have hsp : rspOf st.data = r0 m + BitVec.ofNat 64 16 := bd.rsp.trans (b_r0 m)
  have h0 : Match (E0 m st ret) (init [232] [(.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  exact h0.withAlign (r := 0) (k := 4) hal

end

end X86.Pilot.PSumChunk
