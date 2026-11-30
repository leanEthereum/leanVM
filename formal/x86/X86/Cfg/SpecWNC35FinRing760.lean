module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35FinRing760
import all X86.Pilot.NC35FinRingWalks

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35FinRing760`

`s760` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35FinRing760

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre6 X86.Pilot.NC35BodyPre7
open X86.Pilot.NC35FinDefs X86.Pilot.NC35FinKit X86.Pilot.NC35FinRingKit X86.Pilot.NC35FinRingWalks
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The table zeroed** (760 to 775). -/
theorem s760W {k : Nat} (hp : Placed code k) (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre
    Memset.Wt Memset.Post) :
    S760W k := by
  intro m hpre hP t d0 A rc rp b st hC
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hF := hC.fb
  have hk := hF.bd.k0.trans hF.bd.kp
  have hb := hC.lt
  obtain ⟨rM, rN, rZ, -, -⟩ := hP.ro .rings trivial (by simp only [oAt]; omega_only [hb])
  have rM' : Mapped m.dmem (rgP m) (88 * rgN m) := rM
  have rN' : (rgP m).toNat + 88 * rgN m ≤ 2 ^ 64 := rN
  have rZ' : (rgP m).toNat + 88 * rgN m ≤ (Z m).toNat ∨ (Z m).toNat + (stack + 8200) ≤ (rgP m).toNat := rZ
  have er : (rng m b).toNat = (rgP m).toNat + 88 * b := toNat_add_ofNat _ _ (by omega_only [rN', hb])
  have hmR : Mapped st.data.dmem (rng m b) 88 :=
    mapped_sub (rM'.of_kept hk) rN' (by rw [er]; omega_only []) (by rw [er]; omega_only [hb])
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := Env.ofMachine st.data [(F m, 5920), (rng m b, 88)] (fun _ => 0) (Host.addrOf (k + 771)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hmR, by unfold NoWrap; rw [er]; omega_only [rN', hb]⟩, trivial⟩
    (List.pairwise_pair.mpr (by unfold Apart; rw [er]; omega_only [rZ', hb, f0, f1, f2, g3, g4, g0, g1]))
  have hld : ∀ o, o + 8 ≤ 5888 → E.load 0 (o + 32) 8 = fwd m st.data.dmem o := fun o ho => by
    unfold fwd; rw [load_eq (r := 0) rfl hmF (by omega_only [ho]), f_g]
  have l160 : E.load 0 160 8 = rgP m :=
    (hld 128 (by decide)).trans (hC.wr (128, rgP m) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have l256' : E.load 0 256 8 = nTW m := (hld 224 (by decide)).trans (hC.wr (224, nTW m) (.tail _ (.head _)))
  have l256 : E.load 0 256 8 = BitVec.ofNat 64 (nT m) := l256'.trans (toN _)
  have hW : ∀ j, j + 8 ≤ 88 * rgN m → word st.data.dmem (rgP m + BitVec.ofNat 64 j) =
      word m.dmem (rgP m + BitVec.ofNat 64 j) := fun j hj =>
    ro_word hpre hP (o := .rings) trivial hF.bd.k0 hF.bd.hi hF.bd.h0 hF.bd.fr hj
  have hW' : ∀ j, j + 8 ≤ 88 → word st.data.dmem (rng m b + BitVec.ofNat 64 j) = ew m (rng m b) j :=
    fun j hj => by unfold rng ew; rw [add_off, hW _ (by omega_only [hj, hb])]
  have l80 : E.load 1 80 8 = BitVec.ofNat 64 (fst m b) := by
    rw [load_eq (r := 1) rfl hmR (by decide), hW' _ (by omega_only [hb])]
    exact toN _
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hF.bd.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E W760 st.data := by
    match_with using [W760] [hrsp] [hal]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show E.load 0 160 8 + st.data.regs.get64 .r14 = E.base 1 + BitVec.ofInt 64 0
    rw [l160, hC.r14, Env.base_eq (show E.regions[1]? = some (rng m b, 88) from rfl)]
    simp [rng]
  have hfst := hP.fst b hb
  have hnt := nT_eq hP
  have hntl : nT m < 2 ^ 64 := (nTW m).isLt
  ok_split w760_ok with hbx hdx hsi hdi hsp h12 h14 hkp w128 hww hrg
  walk_openWX hp w760 hwf (allWithin_box w760 w760_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hC.pc
      hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [l80, l256] at h
    have hfl : fst m b < 2 ^ 64 := by omega_only [hfst, hnt, hntl]
    have h1 : ¬ fst m b < nT m := fun c => by
      have := h.1
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfl, Nat.mod_eq_of_lt hntl] at this
      exact absurd c (by simpa using this)
    have h2 : fst m b ≠ nT m := fun c => by
      have := h.2
      rw [c] at this
      simp at this
    omega_only [h1, h2, hfst, hnt]
  have hk1 := hm1.kept hwf
  have hf1 := walk_win hpre (frR hm1 hwf hww (r := 0) rfl (by decide)) (by decide)
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 hsp).trans (eval_ptr rfl 24)
  have hsp1n : (rspOf st1.data).toNat + 8 = (G m).toNat := by
    rw [hsp1, f_add hpre (by decide)]; omega_only [f0, g3]
  have hdst : Memset.dst st1.data = G m + BitVec.ofNat 64 3744 := (reg_of hm1 hdi).trans hC.r13
  have hlen : Memset.len st1.data = 1024 := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [reg_of hm1 hdx]; rfl
  have hbyte : Memset.byte st1.data = 0 := by
    unfold Memset.byte
    rw [show reg st1.data .rsi = 0 from reg_of hm1 hsi]
    rfl
  have hdf1 : st1.data.df = false := hm1.df.trans (hF.bd.cf.df.trans hpre.df)
  have hP1 := ms_pre hpre (hk.trans hk1) (o := 3744) (n := 1024) (by decide) hdst hlen hsp1n hdf1
  refine call_leafWX hpc1 hms hP1 (msWin hpre (o := 3744) (n := 1024) (by decide) hsp1n hdst hlen) fun st2
      hpc2 hsp2 hQ => ?_
  obtain ⟨hby, -, hf2, hsv2⟩ := hQ
  have hf2' : SameOutside st1.data.dmem st2.data.dmem (InWin m [(3744, 3744 + 1024)]) :=
    hf2.mono fun q h => call_win hpre (by decide) hsp1n q (by rw [hdst, hlen] at h; exact h)
  have hsp2' : rspOf st2.data = G m := (rsp_back hsp1 hsp2).trans (f32 m)
  have hk02 := hk.trans (hk1.trans hsv2.2.1)
  let E2 := Env.ofMachine st2.data [(F m, 5920)] (fun _ => 0) 0
  have hwf2 : E2.WF := envF hpre hk02 _ _
  have hm2 : Match E2 SF st2.data := matchF hpre hsp2' _ _
  ok_split w771_ok with hax hcx hsp3 h10 h13 hkp3 hww3
  walk_openWX hp w771 hwf2 (allWithin_box w771 w771_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hpc2
      hm2 [] [] as st3 hm3 hc3 hpc3
  have hk3 := hm3.kept hwf2
  have h03 := walk0 hm3 hwf2 hww3
  have hf3 := walkW hpre hm3 hwf2 hww3 (by decide) (by decide)
  have hf : SameOutside st.data.dmem st3.data.dmem (InWin m ([(0, 0), (96, 104)] ++ [(3744, 3744 + 1024)] ++ [])) :=
    win_app (win_app hf1 hf2') hf3
  have hr : ∀ q ∈ [Reg64.rbp, .r12, .r14, .r15], st3.data.regs.get64 q = st1.data.regs.get64 q := fun q hq => by
    have hcq : calleeSaved q = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> rfl
    rw [reg_all hm3 hkp3 hq]; exact hsv2.1 q hcq
  have hr1 : ∀ q ∈ [Reg64.rbp, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    reg_all hm1 hkp hq
  have hav : ∀ o, 4768 ≤ o → ∀ w ∈ [(0, 0), (96, 104)] ++ [(3744, 3744 + 1024)] ++ [],
      o + 8 ≤ w.1 ∨ w.2 ≤ o :=
    fun o ho w hw => by
      simp only [List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact .inr (by omega_only [ho])
  refine .done _ ⟨hpc3, fb_win hpre hF hf (by decide) (hk1.trans (hsv2.2.1.trans hk3))
      (hm3.df.trans (hsv2.2.2.trans hm1.df)) ((reg_of hm3 hsp3).trans ((eval_ptr rfl 32).trans (f32 m)))
      ((hr .rbp (.head _)).trans ((hr1 .rbp (.head _)).trans hF.bd.rbp))
      ((hr .r15 (by simp)).trans ((hr1 .r15 (by simp)).trans hF.bd.r15)), hb, by decide, reg_of hm3 hax,
    reg_of hm3 hcx, reg_of hm3 h10, ?_, (reg_of hm3 h13).trans ((eval_ptr rfl 4800).trans (f_g m 4768)), ?_, ?_,
    fun n hn c hc => (fwd_winP hpre hf (by omega_only [hn, hc]) (hav _ (by omega_only []))).trans (hC.sl n hn c hc),
    ?_, row_win hpre hF hf hC.row⟩
  · rw [hr .r12 (by simp), reg_of hm1 h12]; exact l80
  · rw [hr .r14 (by simp), reg_of hm1 h14]; exact l256'
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · show word st3.data.dmem (G m + BitVec.ofNat 64 96) = _
      rw [h03, ← fwd, fwd_win hpre hf2' 96 (by decide), fwd, ← f_g m 96,
        hm1.word hwf (r := 0) (sz := 5920) (by rw [hrg]; rfl) rfl (by decide), show 96 + 32 = 128 from rfl, w128]
      show st.data.regs.get64 .rbx + BitVec.ofNat 64 1 = _
      rw [hC.rbx, BitVec.ofNat_add]
    · exact ws_win hpre hf (tbl := tbR m rp) (fun p hp => hC.wr p (.tail _ hp)) [224, 256, 416, 128] rfl
        (by decide) p hp
  · intro w hw
    have hdM : Mapped st2.data.dmem (Memset.dst st1.data) (Memset.len st1.data) := hP1.dMap.of_kept hsv2.2.1
    rw [hbyte] at hby
    unfold fwd
    rw [h03, show 3744 + 8 * w = 3744 + 8 * w from rfl, ← add_off, ← hdst,
      word_zero_of (hlen ▸ hby) (hlen ▸ hdM) (by omega_only [hw])]
    rfl

end

end X86.Pilot.NC35FinRing760

end
