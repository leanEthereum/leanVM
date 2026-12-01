module

public import X86.Pilot.TfBRgA
public import X86.Pilot.TfBKFree

/-!
# `transform_block` keeping the registry's invariant: the `Vec`'s `free`

`lyFreeRg`: `lyFreeK` from `RV` to `RS`: `free` drops the `Vec`'s entry, which the entry did not have (its block fresh,
`RegInv.r0`).
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Code.F.Transform_block_d4d1c2fa
open X86.Cfg X86.Pilot.NC35FinDiv
open X86.Pilot.DispatchAlloc (RegKept)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **`free`, then to the recursive calls' loop at turn 0**, with `RegKept` and `RS`. -/
theorem lyFreeRg {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} {v : BitVec 64} (hpre : Pre m) {st : MachineState} (hA : At104 k m v st)
    (hrk : RegKept m st.data) (hrv : RV m v st.data) :
    Eventually (stepX) (fun st' => At135 k m 0 st' ∧ RegKept m st'.data ∧ RS m st'.data) st := by
  have g := hpre.geo
  have gs := g.sp
  have gw := g.w
  have gws := g.ws
  have gt := g.top
  obtain ⟨-, rN, -, -, -⟩ := hpre.bm
  have hF := hA.mem.vec.fresh
  have hsub := hpre.sub
  have hlen := hpre.lenLt
  have hc8 := cnt8 m
  have hc1 : 1 ≤ cnt m := Nat.two_pow_pos _
  have hrl := hpre.rLt
  have hg3 := gle3 m
  have hgr : gOf m ≤ rOf m := Nat.min_le_left _ _
  have hk0 : Kept m.dmem st.data.dmem := hA.mem.cf.kept
  have hwf : (EF k 106 m st.data).WF := ef_wf hpre hk0 k 106
  refine walk_then hp w104 hwf (by walk_ret) hA.pc (ef_matchF hA.rsp) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  ok_split w104_c with c1 c2 c3 c4 c5
  have hdi1 : st1.data.regs.get64 .rdi = v := (hm1.regs _ _ c1).trans hA.r13
  have hsp1 : rspOf st1.data = Bm m + BitVec.ofNat 64 32 := (hm1.regs _ _ c2).trans (eval_ptr rfl 32)
  have hsp1' : (rspOf st1.data).toNat = (rspOf m).toNat - 144 := by
    rw [hsp1, bm_sub m 32 (by omega) (by omega), toNat_below (by omega)]
  have hw1 : SameOutside st.data.dmem st1.data.dmem (InRange (Bm m + BitVec.ofNat 64 32) 144) :=
    hm1.sameOutside_range hwf c4 (r := 0) (sz := 216) (lo := 32) (hi := 176) rfl (rN.mono (by omega)) (by decide)
  have hk1 : Kept m.dmem st1.data.dmem := hk0.trans (hm1.kept hwf)
  have hl1 : live st1.data.dmem = live st.data.dmem := live_frame hpre hw1
  have hcf1 := CallFrame.walk1 hA.mem.cf hm1 hwf c4 (r := 0) (sz := 216) rfl (ws_av104 m) rfl
  have hfw1 := WordsAt.walk1 hA.fw hm1 hwf c4 (r := 0) (sz := 216) rfl (fwB_av104 m) rfl
  have hcs1 : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (keeps_reg c3 hq)
  have hwin := win_toNat hpre hsp1
  obtain ⟨wM, wN', wG', -, -⟩ := hpre.win (b := win st1.data) (k := stack + 8) (by omega) (by unfold wN; omega)
  have hWv : Apart (win st1.data) (stack + 8) v (16 * cnt m) := apart_of_fresh hF.2.1 hF.1 wM (by omega) (by omega)
  have hlv1 : live st1.data.dmem v = some (16 * cnt m) := by rw [hl1]; exact hA.mem.vec.lvv
  have hrdi : reg st1.data .rdi = v := hdi1
  have hP : FreePre st1.data := by
    refine ⟨⟨by rw [hsp1']; omega, wM.of_kept hk1, wN', wG', hcf1.df.trans hpre.df⟩, .inr ⟨16 * cnt m, ?_⟩⟩
    rw [hrdi]
    exact ⟨hlv1, hF.2.2.1.of_kept (hm1.kept hwf), hF.1, hF.2.2.2, hWv.symm⟩
  have hFX : ∀ d', FreePost st1.data d' → SameOutside st1.data.dmem d'.dmem (FX m v st1.data) ∧
      SavedOut st1.data d' (InRange v (16 * cnt m)) := fun d' hq => by
    obtain ⟨-, h2⟩ := hq
    have := h2 (16 * cnt m) (by rw [hrdi]; exact hlv1) (by rw [hrdi]; exact hA.mem.vec.nz)
    rw [hrdi] at this
    exact ⟨this.2.2.2.1, this.2.2.2.2⟩
  refine CallFrame.free hcf1 hpc1 hfree hP hFX (fun p hp i hi => ?_) fun st2 hpc2 hsp2 hq hcfo hcs => ?_
  · have := List.all_eq_true.mp (ws_in m) p hp
    simp only [decide_eq_true_eq] at this
    exact FX.missB hpre hsp1 hF.2.1 this.1 (by omega)
  obtain ⟨-, h2⟩ := hq
  obtain ⟨-, hvn, hlvo, hafr, -⟩ := h2 (16 * cnt m) (by rw [hrdi]; exact hlv1) (by rw [hrdi]; exact hA.mem.vec.nz)
  rw [hrdi] at hvn hlvo hafr
  have hafr' : SameOutside st1.data.dmem st2.data.dmem (FX m v st1.data) := hafr
  have hk2 : Kept m.dmem st2.data.dmem := fun q hq => hcfo.kept q (fresh_miss hF.2.1 hq) hq
  have hcf2 : CallFrame m (Bm m) (ws m) st2.data := CallFrame.rebase hcfo rfl hk2
  have hfw2 : WordsAt st2.data.dmem (Bm m) (fwB m) := hfw1.keep hafr' fun p hp i hi => by
    have := List.all_eq_true.mp (fwB_in m) p hp
    simp only [decide_eq_true_eq] at this
    exact FX.missB hpre hsp1 hF.2.1 this.1 (by omega)
  have hsp2' : rspOf st2.data = Bm m + 40#64 := by rw [hsp2, hsp1, BitVec.add_assoc]; rfl
  have hcs2 : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st2.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => by
      have hcq : calleeSaved q = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      exact (hcs q hcq).trans (hcs1 q hq)
  have hwf2 : (EF k 106 m st2.data).WF := ef_wf hpre hk2 k 106
  have wv : ∀ o v', (o, v') ∈ fwB m → (Sym.load 0 o 8).eval (EF k 106 m st2.data) = v' := fun o v' h => by
    have := List.all_eq_true.mp (fwB_in m) _ h
    simp only [decide_eq_true_eq] at this
    exact (ef_load hpre hk2 this.2).trans (hfw2 _ h)
  have L48 : (Sym.load 0 48 8).eval (EF k 106 m st2.data) = BitVec.ofNat 64 (2 ^ rOf m) := wv _ _ (by simp [fwB, fwA])
  have L88 : (Sym.load 0 88 8).eval (EF k 106 m st2.data) = BitVec.ofNat 64 (gOf m) := wv _ _ (by simp [fwB, fwA])
  have L72 : (Sym.load 0 72 8).eval (EF k 106 m st2.data) = BitVec.ofNat 64 (2 ^ rOf m) := wv _ _ (by simp [fwB, fwA])
  have L96 : (Sym.load 0 96 8).eval (EF k 106 m st2.data) = BitVec.ofNat 64 (cnt m) := wv _ _ (by simp [fwB, fwA])
  have L80 : (Sym.load 0 80 8).eval (EF k 106 m st2.data) = selfOf m := wv _ _ (by simp [fwB, fwA])
  have L64 : (Sym.load 0 64 8).eval (EF k 106 m st2.data) = BitVec.ofNat 64 (layOf m) := wv _ _ (by simp [fwB, fwA])
  have L56 : (Sym.load 0 56 8).eval (EF k 106 m st2.data) = idxOf m := wv _ _ (by simp [fwB, fwA])
  have L112 : (Sym.load 0 112 8).eval (EF k 106 m st2.data) = blkOf m := wv _ _ (by simp [fwB, fwA])
  have hpr : 2 ^ rOf m < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hrc : rowsC m ≤ 2 ^ rOf m := Nat.pow_le_pow_right (by omega) (by omega)
  have hrc1 : 1 ≤ rowsC m := Nat.two_pow_pos _
  have hrg : rgS.eval (EF k 106 m st2.data) = BitVec.ofNat 64 (rowsC m) := by
    show BinOp.apply .shr .W64 ((Sym.load 0 48 8).eval (EF k 106 m st2.data))
      ((Sym.load 0 88 8).eval (EF k 106 m st2.data)) = _
    rw [L48, L88, shrE _ (by omega), toN hpr]
    congr 1
    exact Nat.pow_div hgr (by decide)
  refine walk_then hp w106 hwf2 (by walk_ret) hpc2 (ef_matchF hsp2') ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  · exfalso
    have hh : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (rgS.eval (EF k 106 m st2.data))
        (rgS.eval (EF k 106 m st2.data))) (BitVec.ofNat 64 0) = true := hc.1
    rw [hrg] at hh
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at hh
    have := congrArg BitVec.toNat hh
    rw [toN (by omega)] at this
    exact absurd this (by simp; omega)
  ok_split w106_1 with f1 f2 f3 f4 f5 f6
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp w106_d
  have hdp : (divRM .W64 d8 :: code.drop 114).IsInfixAt Host.prog (k + 113) :=
    List.IsInfixAt.trans (show (divRM .W64 d8 :: code.drop 114).IsInfixAt code 113 from ⟨[], by rfl⟩) hp.1
      (List.cons_ne_nil _ _)
  obtain ⟨d3, pc3⟩ := st3
  have hpc3' : pc3 = Host.addrOf (k + 113) := hpc3
  subst hpc3'
  refine Eventually.bind (div_okRM rfl hdp hwf2 hm3 hS' f1 ?_ ?_) fun st4 ⟨hm4, hpc4⟩ => ?_
  · rw [get_low, low_W64, hm3.regs _ _ f2]; rfl
  · rw [low_W64, hrg, toN (by omega)]; omega
  have hst : (divStateRM .W64 d8 (leafState (run code jumps cuts 106 SF) 1 SF)).getD SF = S' := by
    rw [w106_l1, hS']; rfl
  have hcnt : cntS.eval (EF k 106 m st2.data) = BitVec.ofNat 64 (cnt m) := by
    have hu : BinOp.apply .udiv .W64 ((Sym.load 0 72 8).eval (EF k 106 m st2.data)) (rgS.eval (EF k 106 m st2.data)) =
        BitVec.ofNat 64 (cnt m) := by
      rw [L72, hrg, udivE, toN hpr, toN (by omega)]
      congr 1
      unfold rowsC cnt
      rw [Nat.pow_div (by omega) (by decide)]
      congr 1
      omega
    show (if CmpOp.apply .ult .W64 ((Sym.load 0 96 8).eval (EF k 106 m st2.data))
      (BinOp.apply .udiv .W64 ((Sym.load 0 72 8).eval (EF k 106 m st2.data)) (rgS.eval (EF k 106 m st2.data))) = true
      then (Sym.load 0 96 8).eval (EF k 106 m st2.data) else BinOp.apply .udiv .W64
      ((Sym.load 0 72 8).eval (EF k 106 m st2.data)) (rgS.eval (EF k 106 m st2.data))) = _
    rw [hu, L96]
    split <;> rfl
  refine walk_then hp w114 hwf2 (by walk_ret) hpc4 (hst ▸ hm4) ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun st5 ⟨hm5, _, hpc5⟩ => ?_, trivial⟩
  · exfalso
    have hh : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (cntS.eval (EF k 106 m st2.data))
        (cntS.eval (EF k 106 m st2.data))) (BitVec.ofNat 64 0) = true := hc.1
    rw [hcnt] at hh
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at hh
    have := congrArg BitVec.toNat hh
    rw [toN (by omega)] at this
    exact absurd this (by simp; omega)
  ok_split w114_1 with e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  have hkp : ∀ q ∈ [Reg64.rbp, .r14, .r15], st5.data.regs.get64 q = st2.data.regs.get64 q :=
    fun q hq => hm5.regs q _ (keeps_reg e1 hq)
  have hbp : st2.data.regs.get64 .rbp = BitVec.ofNat 64 (subOf m) := (hcs2 _ (by simp)).trans hA.rbp
  have hw5 : SameOutside st2.data.dmem st5.data.dmem (InRange (Bm m + BitVec.ofNat 64 32) 144) :=
    hm5.sameOutside_range hwf2 e10 (r := 0) (sz := 216) (lo := 32) (hi := 176) rfl (rN.mono (by omega)) (by decide)
  have hW := words_walk hm5 hwf2 (r := 0) (sz := 216) (by rw [e11]; rfl) rfl e9
  simp only [List.map] at hW
  obtain ⟨h48, hW⟩ := wuncons hW
  obtain ⟨h56, hW⟩ := wuncons hW
  obtain ⟨h64, hW⟩ := wuncons hW
  obtain ⟨h72, hW⟩ := wuncons hW
  obtain ⟨h88, hW⟩ := wuncons hW
  obtain ⟨h96, -⟩ := wuncons hW
  have hsub2 : ∀ p ∈ [(104, vtOf m), (120, cloOf m)], p ∈ fwB m := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [fwB, fwA]
  have hrest : WordsAt st5.data.dmem (Bm m) [(104, vtOf m), (120, cloOf m)] :=
    WordsAt.walk1 (WordsAt.sub hfw2 hsub2) hm5 hwf2 e10 (r := 0) (sz := 216) rfl (fw_av114 m) rfl
  refine .done _ ⟨⟨hpc5, hA.big, hA.r1, hc1, (hm5.regs _ _ e4).trans (eval_ptr rfl 40),
    (hm5.regs _ _ e3).trans (L80), ?_, hm5.regs _ _ e6, ?_, ?_, ?_, ?_,
    ⟨CallFrame.walk1 hcf2 hm5 hwf2 e10 (r := 0) (sz := 216) rfl (ws_av114 m) rfl, ?_, ?_⟩, ?_⟩, ?_, ?rs⟩
  · simp only [reg]
    rw [hm5.regs _ _ e5]
    show BinOp.apply .add .W64 ((Sym.load 0 88 8).eval (EF k 106 m st2.data))
      ((Sym.load 0 64 8).eval (EF k 106 m st2.data)) = _
    rw [L88, L64, addE, ← BitVec.ofNat_add, Nat.add_comm]
  · simp only [reg]
    rw [hm5.regs _ _ e7]
    exact (hcs2 _ (by simp)).trans hA.r15
  · simp only [reg]
    rw [hm5.regs _ _ e8, L112]
    unfold blkAt
    rw [Nat.zero_mul, Nat.mul_zero, BitVec.add_zero]
  · simp only [reg]
    rw [hkp _ (by simp), hcs2 _ (by simp), Nat.zero_mul, Nat.mul_zero, BitVec.add_zero]
    exact hA.r14
  · refine wcons (h48.trans hrg) (wcons (h56.trans ?_) (wcons (h64.trans ?_) (wcons (h72.trans hbp)
      (wcons (h88.trans ?_) (wcons (h96.trans hcnt) hrest)))))
    · show BinOp.apply .shl .W64 (rgS.eval (EF k 106 m st2.data)) (BitVec.ofNat 64 5) = _
      rw [hrg, shlE _ (by omega), shl_small]
      congr 1
      omega
    · show BinOp.apply .shl .W64 ((Sym.load 0 56 8).eval (EF k 106 m st2.data))
        ((Sym.load 0 88 8).eval (EF k 106 m st2.data)) = _
      rw [L56, L88, shlE _ (by omega)]
    · show BinOp.apply .mul .W64 (st2.data.regs.get64 .rbp) (BitVec.ofNat 64 8) = _
      rw [hbp, mulE, mul_ofNat, Nat.mul_comm]
  · refine ((((hA.mem.f.trans hw1).trans hafr').trans hw5)).mono fun q hq => ?_
    rcases hq with (((hq | hq) | hq) | hq) | hq
    · exact hq
    · exact FX.fr hpre hsp1 hF.2.1 (.inl hq)
    · exact fr32' hpre hq
    · exact FX.fr hpre hsp1 hF.2.1 hq
    · exact fr32' hpre hq
  · intro q hq
    have hne : q ≠ v := fun e => by
      have h0 := hF.2.1 0 (by omega)
      rw [BitVec.add_zero, ← e] at h0
      rw [h0] at hq
      exact absurd hq (by decide)
    rw [live_frame hpre hw5, hlvo q hne, hl1]
    exact hA.mem.vec.lv q hq
  · refine ⟨fun c hc => absurd hc (Nat.not_lt_zero _), fun i hi _ => ?_, fun i hi => ?_⟩
    · have hb : ∀ j < 8, 8 * i + j < 8 * lenOf m := fun j hj => by omega
      unfold blkAt
      rw [hw5.word fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact blk_miss32 hpre (hb j hj),
        hafr'.word fun j hj => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact FX.missBlk hpre hsp1 hF.2.1 (hb j hj),
        hw1.word fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact blk_miss32 hpre (hb j hj)]
      exact hA.blk i hi
    · rw [Nat.zero_mul] at hi
      exact absurd hi (Nat.not_lt_zero _)
  · intro q hq
    have hne : q ≠ v := fun e => by
      have h0 := hF.2.1 0 (by omega)
      rw [BitVec.add_zero, ← e] at h0
      rw [h0] at hq
      exact absurd hq (by decide)
    rw [live_frame hpre hw5, hlvo q hne, hl1]
    exact hrk q hq
  case rs =>
    intro r q
    by_cases hne : q = v
    · have h0 := hF.2.1 0 (by omega)
      rw [BitVec.add_zero] at h0
      rw [hne, live_frame hpre hw5, hvn]
      exact (r.r0 v h0).symm
    · rw [live_frame hpre hw5, hlvo q hne, hl1]
      exact hrv r q hne

end

end

end X86.Pilot.TfB
