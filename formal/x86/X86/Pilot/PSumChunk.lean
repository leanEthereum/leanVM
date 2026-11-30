module

public import X86.Pilot.PSumKit
public meta import X86.Code.F.Sumcheck_product_sumcheck
public meta import X86.Sym

/-!
# `sumcheck::product_sumcheck`: a chunk's start (62 to 64)

R11 cleared, nothing written (`w62`).
-/

namespace X86.Pilot.PSumChunk

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PSumDefs X86.Pilot.PSumCuts
  X86.Pilot.PSumKit X86.Pilot.PSumWalks X86.Code.F.Sumcheck_product_sumcheck

@[expose] public section

variable [AllocModel] [XHost]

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

/-- **A chunk's start.** -/
theorem chunkOk {k : Nat} (hp : Placed code k) : ChunkOk k := by
  intro m g c st hpre hA
  have hwf := e0_wf hpre hA.rd.bd 0
  have hm : Match (E0 m st 0) SV st.data :=
    (e0_sb hpre hA.rd.bd 0).withVReg .mm7 (hA.v7.trans (LayerMulAdd.tV_val _).symm)
  ok_split w62_ok with hcs hk hsp h11 hv7 hmem hr
  simp only [PSumWalks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨hax, hbx, hcx, hdx, hsi, hdi, hbp, h8, h9, h10, h12, h13, h14, h15⟩ := hk
  refine walk_then hp w62 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem
  have hsp1 : rspOf st1.data = rspOf st.data :=
    (hm1.regs .rsp _ hsp).trans ((eval_ptr rfl 16).trans (b_r0 m).symm |>.trans hA.rd.bd.rsp.symm)
  have r : ∀ q, w62.S0.reg q = some (.reg q) → reg st1.data q = reg st.data q := fun q h => hm1.regs q _ h
  refine ⟨hpc1, hA.rd.congr hd hsp1 hm1.df (r _ h14), hd ▸ hA.tr, hA.lt, hpre.w1, (r _ hax).trans hA.rax,
    (hm1.regs .r11 _ h11).trans rfl, ?_, ?_, by rw [hd]; exact hA.w96,
    (hm1.vregs .mm7 _ hv7).trans (LayerMulAdd.tV_val _)⟩
  · obtain ⟨c1, c2, c3, c4⟩ := hA.curs
    exact ⟨(r _ hdi).trans (hd ▸ c1), (r _ h8).trans (hd ▸ c2), (r _ h9).trans (hd ▸ c3), (r _ hsi).trans (hd ▸ c4)⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hA.acc
    exact ⟨(r _ hdx).trans a1, (r _ hcx).trans a2, (r _ h12).trans a3, (r _ hbx).trans a4⟩

end

end X86.Pilot.PSumChunk
