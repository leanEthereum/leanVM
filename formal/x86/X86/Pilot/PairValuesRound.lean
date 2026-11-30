module

public import X86.Pilot.PairValuesKit

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): the written path's setup (60 to 67)

Back from `Layer::state` (`s60`): the block at frame 128, the rounds left (25) at frame 64, RBX `transpose_bytes`'
output, R12 the first round's positions.
-/

namespace X86.Pilot.PairValuesRound

open X86.Sym X86.Code.F.Table_pair_values X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks X86.Pilot.PairValuesKit

@[expose] public section

variable [XHost]

theorem s60 {k : Nat} (hp : Placed code k) : S60 k := by
  intro m hpre st hB
  have hb := hB.base
  obtain ⟨m0, n0⟩ := f0_map hpre hb.fix.kept
  let E := Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, trivial⟩ (List.pairwise_singleton _ _)
  obtain ⟨hr0, hal⟩ := match0 (R := [(F0 m, 5664)]) hpre hb.rsp rfl
  have hm0 : Match E (init [5664] [(.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hr0, trivial⟩ trivial trivial trivial
  have hm : Match E S60 st.data := hm0.withAlign hal
  ok_split w60_ok with hsp hbp hbx h12 hww hrg h96 h160 hkp
  refine walk_then hp w60 hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hw := f0_same hpre hm' hwf rfl hww (by decide)
  have hrg0 : w60.S0.regions[0]? = some 5664 := by rw [hrg]; rfl
  have kp : ∀ o, 32 + o ∈ ([32, 64, 40, 48, 56] : List Nat) → fwd m st'.data.dmem o = fwd m st.data.dmem o :=
    fun o ho => fwd_keep hm' hwf rfl m0 hrg0 (by simp at ho; omega) (beq_iff_eq.mp (List.all_eq_true.mp hkp _ ho))
  refine ⟨hpc', Base.step hpre hb (hw.mono fun _ h => .inl h) (rsp_fb hm' rfl hsp) (X86.Cfg.reg_of hm' hbp)
    (hm'.kept hwf) hm'.df (kp 0 (by decide)) (kp 32 (by decide)), ⟨⟨hB.ww.ww, (kp 8 (by decide)).trans hB.ww.c8,
    (kp 16 (by decide)).trans hB.ww.c16, (kp 24 (by decide)).trans hB.ww.c24⟩, by decide,
    (X86.Cfg.reg_of hm' hbx).trans ((eval_ptr rfl 480).trans (f0_ptr m 448)), (X86.Cfg.reg_of hm' h12).trans rfl,
    ?_⟩, ?_, fun half _ x hx => absurd hx (by simp)⟩
  · rw [fwd_walk hm' hwf rfl hrg0 (by decide), h160]
    exact hB.rax
  · rw [fwd_walk hm' hwf rfl hrg0 (by decide), h96]
    rfl

end

end X86.Pilot.PairValuesRound
