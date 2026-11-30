module

public import X86.Pilot.ExecScalarsFetchG
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: `grow_to`, from the hints done to the fetch

`wG` from 291: below the powers' length no call (`GrowSkip`), else `GPow::extend(&g, max(pc + 2, fp))` by
`GrowSpec`, `Body` after it by `keep_g`.
-/

namespace X86.Pilot.ExecScalarsFetch

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsMemAt
open X86.Pilot.ExecScalarsGSpec X86.Pilot.ExecScalarsGKeep X86.Pilot.ExecScalarsHeadStep
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

theorem fetchG {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hgrow : GrowSpec GR) (hskip : GrowSkip GR)
    {m : MachineData} {s : StW S.G} {x : MemW × S.G × AdvW} {st : MachineState} (hA : At44 GR k m s x st)
    (hlt : s.pc < (ctx m).nops) : Eventually stepX (F1At GR k m s x) st := by
  have bd := hA.bd
  have hs := bd.stk
  have hpc32 := hA.ok.pc
  have hfp32 := hA.ok.fp
  have hfpc : s.fp < 268435456 := hA.ok.fpc
  have hsm := bd.prog.small
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 301)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 s.pc := hA.rbx
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 s.fp := hA.r14
  have hn : nS.eval E = BitVec.ofNat 64 (max (s.pc + 2) s.fp) := nS_eval (E := E) hrbx hr14 hpc32 hfp32
  have hL : E.load 0 664 8 = word st.data.dmem (at' (at' (Fr m) 640) 16) := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), at_add]
    exact congrArg (word st.data.dmem) (f8_at hs 656)
  have hmx : max (s.pc + 2) s.fp < 2 ^ 30 := by omega
  have hrbp : ∀ {S' : SState} {st1 : MachineState}, Match E S' st1.data →
      S'.reg .rbp = some (.un .trunc .W32 (.reg .r14)) → reg st1.data .rbp = BitVec.ofNat 64 s.fp :=
    fun hm1 g => (reg_of hm1 g).trans (by
      show UnOp.apply .trunc .W32 (st.data.regs.get64 .r14) = _
      rw [hr14, trunc_ofNat hfp32])
  walk_open hp wG hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · ok_split wG_f0 with g1 g2 g3 g4 g5
    have h0 : (SBool.cmp .ult .W64 nS (.load 0 664 8)).eval E = true := hc1.1
    have h : (BitVec.ofNat 64 (max (s.pc + 2) s.fp)).ult (word st.data.dmem (at' (at' (Fr m) 640) 16)) = true := by
      rw [← hn, ← hL]
      exact h0
    have hlt' : max (s.pc + 2) s.fp < (word st.data.dmem (at' (at' (Fr m) 640) 16)).toNat := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h
      rwa [Nat.mod_eq_of_lt (by omega)] at h
    have hf1 := frR hm1 hwf wG_w0 (r := 0) rfl (by decide)
    have hall : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q :=
      fun q => hf1 q fun ⟨_, hp', _⟩ => by simp at hp'
    have hrsp1 : rspOf st1.data = rspOf st.data :=
      ((reg_of hm1 g1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
    obtain ⟨b1, d1⟩ := keep_scr bd hA.dec (fun q _ => hall q) (hm1.kept hwf) hm1.df hrsp1
    have hag : ∀ a n, Agree st.data.dmem st1.data.dmem a n := fun _ _ _ _ => hall _
    have hrbx1 := List.all_eq_true.mp g5 .rbx (by simp)
    have hr141 := List.all_eq_true.mp g5 .r14 (by simp)
    have hlen : (word st1.data.dmem (at' (at' (Fr m) 640) 16)).toNat =
        (word st.data.dmem (at' (at' (Fr m) 640) 16)).toNat := by rw [(hag _ 8).wd (Nat.le_refl 8)]
    have hg := hskip st1.data.dmem (at' (Fr m) 640) (max (s.pc + 2) s.fp) b1.rep.g (by rw [hlen]; exact hlt')
    refine .done _ ⟨hpc1, b1, (reg_of hm1 (beq_iff_eq.mp hrbx1)).trans hA.rbx, hrbp hm1 g4,
      (reg_of hm1 (beq_iff_eq.mp hr141)).trans hA.r14, ⟨?_, ?_⟩, ⟨d1.1, ?_, d1.2.2.1, d1.2.2.2⟩, hA.ok⟩
    · exact ((hag _ 8).wd (Nat.le_refl 8)).trans hA.sv.1
    · exact ((hag _ 8).wd (Nat.le_refl 8)).trans hA.sv.2
    · rw [← d1.2.1]
      exact hg.symm
  · ok_split wG_f1 with g1 g2 g3 g4 g5 g6 g7
    have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
    obtain ⟨bF, dF⟩ := keep_scr (st' := frSt st st1.data) bd hA.dec hscr hk1 hm1.df rfl
    have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
    have hGC := gCallAt_of bF (d1 := st1.data) rfl rfl hrsp1
    have hrdi : st1.data.regs.get64 .rdi = at' (Fr m) 640 :=
      (reg_of hm1 g4).trans ((eval_ptr rfl 648).trans (f8_at hs 640))
    have hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (max (s.pc + 2) s.fp) := (reg_of hm1 g5).trans hn
    have hsi : (st1.data.regs.get64 .rsi).toNat = max (s.pc + 2) s.fp := by
      rw [hrsi, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_trans hmx (by decide))
    have hPre : GrowPre GR st1.data := ⟨by rw [reg, hrdi]; exact hGC, by rw [reg, hsi]; exact hmx⟩
    refine call_leaf hpc1 hgrow hPre fun st2 hpc2 hsp2 hq => .done _ ?_
    obtain ⟨he, hcs, hdf2⟩ := hq
    simp only [reg] at he
    rw [hrdi, hsi, win_eq hs hrsp1] at he
    have e : GR.dec st1.data.dmem (at' (Fr m) 640) = x.2.1 := dF.2.1
    rw [e] at he
    have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
    obtain ⟨b2, d2⟩ := keep_g bF (gEff_mono he fun _ h => .inr h) dF hdf2 (hrsp2.trans bd.rsp.symm)
    have hrbx1 := List.all_eq_true.mp g7 .rbx (by simp)
    have hr141 := List.all_eq_true.mp g7 .r14 (by simp)
    have both : ∀ o, o + 8 ≤ 1744 → (o + 8 ≤ 640 ∨ 736 ≤ o) → offL [(0, 0, 8)] o 8 = true →
        word st2.data.dmem (at' (Fr m) o) = word st.data.dmem (at' (Fr m) o) := fun o h0 h1 h2 =>
      (agree_trans (walk_agree hs hf1 h0 h2) (fr_callG bF he h0 h1)).wd (Nat.le_refl 8)
    refine ⟨hpc2, b2, ?_, ?_, ?_, ⟨?_, ?_⟩, d2, hA.ok⟩
    · rw [reg, hcs .rbx rfl]
      exact (reg_of hm1 (beq_iff_eq.mp hrbx1)).trans hA.rbx
    · rw [reg, hcs .rbp rfl]
      exact hrbp hm1 g6
    · rw [reg, hcs .r14 rfl]
      exact (reg_of hm1 (beq_iff_eq.mp hr141)).trans hA.r14
    · exact (both 424 (by decide) (.inl (by decide)) (by decide)).trans hA.sv.1
    · exact (both 504 (by decide) (.inl (by decide)) (by decide)).trans hA.sv.2

end

end X86.Pilot.ExecScalarsFetch
