module

public import X86.Pilot.NC13Steps2
public import X86.Cfg.Tac2

/-! `NC13Steps2.hstep` again, by `X86.Cfg.Tac2` (a validation). -/

namespace X86.Cfg.Tac2CheckNC13

open X86.Sym X86.Cfg X86.Pilot X86.Code.F.New_call_13 X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
open X86.Pilot.NC13Steps2

@[expose] public section

variable [Host]

/-- **A block's head through `block`**: its tasks' bounds, the messages zeroed. -/
theorem hstep {k : Nat} (hp : Placed code k) (hbl : Spec (Labels.label blockL) Block.Pre Block.Post)
    {m : MachineData} (hpre : PreX m) {b : Nat} (st : MachineState) (hH : At22 k m b st) :
    Eventually (step1 Host.exe) (At38 k m b) st := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hB := hH.base
  have hk : Kept m.dmem st.data.dmem := hB.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  obtain ⟨hmN, hnN, haN⟩ := envQ hP (q := (nP m, 8)) (by simp [env0])
  obtain ⟨hmK, hnK, haK⟩ := envQ hP (q := (bP m, 8)) (by simp [env0])
  have aNK : Apart (nP m) 8 (bP m) 8 := envAp hP (i := 2) (j := 3) (by decide) (by simp [env0])
  dsimp only at haN haK
  unfold Apart at haN haK aNK
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 2368), (nP m, 8), (bP m, 8)] (fun _ => 0) (Host.addrOf (k + 38)).toBitVec
  have hwf : E.WF := by
    env_with [⟨hmG, hnG⟩, ⟨hmN.of_kept hk, hnN⟩, ⟨hmK.of_kept hk, hnK⟩] [g0, g1, g2, g3, g4, g5, haN, haK, aNK]
  have hm : Match E SI st.data := by
    match_with using [SI] [hB.rsp] [g0, g1, g2, g3, g4, g5]
    · exact alias_ld (r0 := 0) (r := 1) rfl hmG (by decide) rfl hB.cst.c120
    · exact alias_ld (r0 := 0) (r := 2) rfl hmG (by decide) rfl hB.cst.c112
  ok_split wI_1 with hcs hdx hsi hdi hsp h136 hww hrg
  walk_open hp wI hwf hH.pc hm [] [] as st1 hm1 hc1 hpc1
  obtain ⟨hcf1, hC1, hf1, hP1⟩ := walkG hpre rfl hm1 hwf hww (by decide) hB hH.blk
  have hw : ∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = (loadSym wI.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 2368) (by rw [hrg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := by reg_fast [] []
  have hrsi : st1.data.regs.get64 .rsi = nT m := by
    have h0 := envKeep hP hH.blk.frame (q := (nP m, 8)) (by simp [env0]) (o := 0) (by simp)
    rw [hm1.regs .rsi _ hsi, show (Sym.load 1 0 8).eval E = E.load 1 0 8 from rfl,
      load_eq rfl (hmN.of_kept hk) (by simp), h0]
    rfl
  have hrdx : st1.data.regs.get64 .rdx = nBl m := by
    have h0 := envKeep hP hH.blk.frame (q := (bP m, 8)) (by simp [env0]) (o := 0) (by simp)
    rw [hm1.regs .rdx _ hdx, show (Sym.load 2 0 8).eval E = E.load 2 0 8 from rfl,
      load_eq rfl (hmK.of_kept hk) (by simp), h0]
    rfl
  have hrdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 b := by reg_fast [hH.rax] []
  have hBP : Block.Pre st1.data := by
    obtain ⟨h8m, h8n⟩ := mapG hP (hm1.kept hwf |> hk.trans) (o := 24) (n := 8) (by decide)
    exact ⟨by rw [hrdx]; exact hP.bNz, by rw [hsp1]; exact h8m, by rw [hsp1]; exact h8n⟩
  refine CallFrame.step hcf1 hpc1 hbl hBP (X := fun _ => False)
    (fun d' hq => ⟨fun p _ => by rw [hq.2.2.1], hq.2.2.2⟩) (fun _ _ _ _ h => h)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx2, hd2, -⟩ := hq
  refine ⟨hpc2, by rw [hax, hrsi, hrdi, hrdx], by rw [hdx2, hrsi, hrdi, hrdx], ?_, fun o ho => ?_,
    ⟨hH.blk.ge, hH.blk.lt, by rw [hd2]; exact hf1, by rw [hd2]; exact hP1⟩,
    ⟨by rw [rsp_back hsp1 hsp2], by reg_fast [hB.rbp] [], hcf2,
      by rw [hd2]; exact hC1⟩⟩
  · unfold fwd
    rw [hd2]
    exact (hw 136 (by decide)).trans (by rw [h136]; exact hH.rax)
  · unfold fwd
    rw [hd2]
    refine (hw (512 + 8 * o) (by omega)).trans ?_
    rw [beq_iff_eq.mp (List.all_eq_true.mp wI_z o (List.mem_range.mpr ho))]
    rfl

end

end X86.Cfg.Tac2CheckNC13
