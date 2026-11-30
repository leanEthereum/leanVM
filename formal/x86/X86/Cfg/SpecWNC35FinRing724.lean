module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35FinRing724
import all X86.Pilot.NC35FinRingWalks

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35FinRing724`

`s724` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35FinRing724

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7 X86.Pilot.NC35FinDefs
open X86.Pilot.NC35FinKit X86.Pilot.NC35FinRingKit X86.Pilot.NC35FinRingWalks
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **A ring's sums copied** (724 to 735). -/
theorem s724W {k : Nat} (hp : Placed code k) (hmc : SpecWX Alloc.Reg (Labels.label "memcpy") Memcpy.Pre
    Memcpy.Wt Memcpy.Post) :
    S724W k := by
  intro m hpre hP t d0 A rc rp b st hC
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hF := hC.fb
  have hk := hF.bd.k0.trans hF.bd.kp
  have hb := hC.lt
  obtain ⟨ro1, ro2⟩ := runs_out hpre hF.bd (by omega_only [hb])
  have hrb := hF.bd.heap.rb (by omega_only [hb])
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) (Host.addrOf (k + 733)).toBitVec
  have hwf : E.WF := envF hpre hk _ _
  have hm : Match E SF st.data := matchF hpre hF.bd.rsp _ _
  ok_split w724_ok with hdi hsi hdx hsp h14 hkp w128 hww hrg
  walk_openWX hp w724 hwf (allWithin_box w724 w724_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hC.pc
      hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hf1 := walkW hpre hm1 hwf hww (by decide) (by decide)
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 hsp).trans (eval_ptr rfl 24)
  have hsp1n : (rspOf st1.data).toNat + 8 = (G m).toNat := by
    rw [hsp1, f_add hpre (by decide)]; omega_only [f0, g3]
  have hdst : Memcpy.dst st1.data = G m + BitVec.ofNat 64 1696 :=
    (reg_of hm1 hdi).trans ((eval_ptr rfl 1728).trans (f_g m 1696))
  have hlen : Memcpy.len st1.data = 2048 := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [reg_of hm1 hdx]; rfl
  have hrpL := A.rp.isLt
  have hsrc : Memcpy.src st1.data = runA A b + BitVec.ofNat 64 1056 := by
    show st1.data.regs.get64 .rsi = _
    rw [reg_of hm1 hsi]
    simp only [E, Sym.eval, Env.ofMachine_regs, BinOp.apply, low_W64, ext_W64, hC.rdi, hC.rax, runA]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega_only [hb, ro2, hrpL]
  have hsN : (Memcpy.src st1.data).toNat = A.rp.toNat + 3136 * b + 1056 := by
    rw [hsrc]; unfold runA
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega_only [hb, ro2])]; omega_only [hb, ro2]),
      toNat_add_ofNat _ _ (by omega_only [hb, ro2])]
  have hdf1 : st1.data.df = false := hm1.df.trans (hF.bd.cf.df.trans hpre.df)
  have gd := g_add hpre (o := 1696) (by decide)
  have hsM : Mapped st1.data.dmem (Memcpy.src st1.data) 2048 :=
    mapped_sub (hrb.map.of_kept hk1) hrb.nw (by rw [hsN]; omega_only []) (by rw [hsN]; omega_only [hb])
  have hP1 : Memcpy.Pre st1.data := by
    refine mc_pre hpre (hk.trans hk1) (o := 1696) (n := 2048) (by decide) hdst hlen hsp1n hdf1 hsM ?_ ?_ ?_
    · unfold NoWrap; rw [hsN]; omega_only [hb, ro2]
    · unfold Apart; rw [gd, hsN]; omega_only [hb, ro1, g3, g4, g0, g1]
    · have ez : (rspOf st1.data - BitVec.ofNat 64 40).toNat = (rspOf st1.data).toNat - 40 := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega_only [hsp1n, g3]
      unfold Apart; rw [ez, hsN]; omega_only [hb, ro1, hsp1n, g3, g4, g0, g1]
  refine call_leafWX hpc1 hmc hP1 (mcWin hpre (o := 1696) (n := 2048) (by decide) hsp1n hdst hlen) fun st2
      hpc2 hsp2 hQ => ?_
  obtain ⟨hby, -, hf2, hsv2⟩ := hQ
  have hf2' : SameOutside st1.data.dmem st2.data.dmem (InWin m [(1696, 1696 + 2048)]) :=
    hf2.mono fun q h => call_win hpre (by decide) hsp1n q (by rw [hdst, hlen] at h; exact h)
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv2.2.1
  have hsp2' : rspOf st2.data = G m := (rsp_back hsp1 hsp2).trans (f32 m)
  have hk02 := hk.trans (hk1.trans hk2)
  let E2 := Env.ofMachine st2.data [(F m, 5920)] (fun _ => 0) 0
  have hwf2 : E2.WF := envF hpre hk02 _ _
  have hm2 : Match E2 SF st2.data := matchF hpre hsp2' _ _
  ok_split w733_ok with hsi3 h123 hsp3 hkp3 hww3
  walk_openWX hp w733 hwf2 (allWithin_box w733 w733_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hpc2
      hm2 [] [] as st3 hm3 hc3 hpc3
  have hk3 := hm3.kept hwf2
  have hf3 := walkW hpre hm3 hwf2 hww3 (by decide) (by decide)
  have h03 := walk0 hm3 hwf2 hww3
  have hf : SameOutside st.data.dmem st3.data.dmem (InWin m ([(0, 0), (96, 104)] ++ [(1696, 1696 + 2048)] ++ [])) :=
    win_app (win_app hf1 hf2') hf3
  have hcs : ∀ q ∈ [Reg64.rbp, .r13, .r15], st3.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
    rw [reg_all hm3 hkp3 hq]
    show st2.data.regs.get64 q = _
    have hcq : calleeSaved q = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> rfl
    rw [hsv2.1 q hcq, reg_all hm1 hkp hq]; rfl
  have hsp3' : rspOf st3.data = G m := (reg_of hm3 hsp3).trans ((eval_ptr rfl 32).trans (f32 m))
  have hps1 := ps_stk hpre hf1 (fun _ h => win_stk hpre h) hF.bd.k0 hF.bd.heap hF.ps
  refine .done _ ⟨hpc3, fb_win hpre hF hf (by decide) (hk1.trans (hk2.trans hk3))
      (hm3.df.trans (hsv2.2.2.trans hm1.df)) hsp3'
      ((hcs .rbp (.head _)).trans hF.bd.rbp) ((hcs .r15 (.tail _ (.tail _ (.head _)))).trans hF.bd.r15),
    hb, by decide, ?_, ?_, ?_, ?_, ?_, fun n hn _ _ => absurd hn (by omega_only []), row_win hpre hF hf hC.row⟩
  · rw [reg_of hm3 h123]; rfl
  · rw [reg_of hm3 hsi3]
    show st2.data.regs.get64 .r14 = _
    rw [hsv2.1 .r14 rfl, reg_of hm1 h14]
    exact (eval_ptr rfl 1728).trans (f_g m 1696)
  · exact (hcs .r13 (.tail _ (.head _))).trans hC.r13
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · show fwd m st3.data.dmem 96 = _
      have e1 : fwd m st3.data.dmem 96 = fwd m st1.data.dmem 96 := by
        unfold fwd; rw [h03]; exact fwd_win hpre hf2' 96 (by decide)
      rw [e1, fwdW hm1 hwf hrg 96 (by decide), show 96 + 32 = 128 from rfl, w128]
      exact hC.rax
    · exact ws_win hpre hf hC.wr [224, 256, 416, 128] rfl (by decide) p hp
  · intro i hi
    have e1 : fwd m st3.data.dmem (1696 + 8 * i) = fwd m st2.data.dmem (1696 + 8 * i) := by unfold fwd; rw [h03]
    rw [e1]
    unfold fwd
    rw [← add_off, ← hdst]
    have hdM : Mapped st2.data.dmem (Memcpy.dst st1.data) (Memcpy.len st1.data) := hP1.dMap.of_kept hk2
    rw [word_of_bytesOf hby hP1.sMap hdM (by rw [hlen]; omega_only [hi]), hsrc, add_off]
    exact hps1.sig b hb i hi

end

end X86.Pilot.NC35FinRing724

end
