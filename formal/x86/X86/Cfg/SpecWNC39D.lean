module

public import X86.Pilot.NC39DStep
public import X86.Cfg.SpecWNC39Kit
public import X86.Cfg.SpecWXTac
public import X86.Cfg.SpecWMemset
public import X86.Cfg.SpecWBlock
public import X86.Cfg.SpecWFieldMul

/-!
# `eq_sums`' fold block task, every step's writes confined: a column's turn

The pilot's `callLeaf` and `t135Ok` over `wstepX Alloc.Reg (NC39Iface.Wt m)`: the walk writes the frame's words
(`wtG`), `field::mul` nothing.
-/

namespace X86.Pilot.NC39DCall

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks
open X86.Pilot.NC39Model X86.Pilot.NC39DKit X86.Pilot.NC39DKeep X86.Pilot.NC39DEnv X86.Pilot.NC39DWalks
open X86.Pilot.NC39DLeaf X86.Pilot.NC39DLeaves
open X86.Pilot.NC39Model

@[expose] public section

variable [AllocModel] [XHostV]

theorem callLeafW {k : Nat} (hmul : SpecWX Alloc.Reg (Labels.label mulL) FieldMul.Pre FieldMul.Wt
      FieldMul.Post) {m : MachineData}
    (hpre : Pre m) {b i h t : Nat} {p : BitVec 64} {st st1 : MachineState} (hT : T135 k m b i h t p st) {S : SState}
    (hm1 : Match (Env.ofMachine st.data (R135 m t h) (fun _ => 0) (Host.addrOf (k + 244)).toBitVec) S st1.data)
    (hS : (kps S [.rbp] && regsAre S [(.r12, .ptr 0 264), (.r13, .ptr 0 80), (.rsp, .ptr 0 8)] &&
      regsAre S [(.rbx, .bin .add .W64 (.reg .rbx) (.lit 1)), (.rdx, .lit 0), (.rcx, .lit 0),
        (.rdi, .load 4 0 8), (.rsi, .load 4 8 8), (.r14, .load 0 176 8),
        (.r15, .bin .add .W64 (.load 0 16 8) (.bin .shl .W64 (.reg .rbx) (.lit 4)))] &&
      memIs S 0 svL && loadSym S.mem 0 8 8 == .retAddr && writesWithin S limC &&
      S.regions == [336, 16, 24, 24, 16]) = true)
    (hz : (SBool.cmp .eq .W64 (.bin .and .W64 cntS cntS) (.lit 0)).eval
      (Env.ofMachine st.data (R135 m t h) (fun _ => 0) (Host.addrOf (k + 244)).toBitVec) = true)
    (hs : (SBool.or (.cmp .ult .W64 (.load 1 8 8) (.reg .r9)) (.cmp .eq .W64 (.load 1 8 8) (.reg .r9))).eval
      (Env.ofMachine st.data (R135 m t h) (fun _ => 0) (Host.addrOf (k + 244)).toBitVec) = false)
    (hpc : Stop.Ok (Env.ofMachine st.data (R135 m t h) (fun _ => 0) (Host.addrOf (k + 244)).toBitVec) k st1
      (.call "_RNvNtCsfbRHrTo4UN0_17stable_primitives5field3mul" 244)) :
    Eventually (wstepX Alloc.Reg (NC39Iface.Wt m)) (A244 k m b i h t p) st1 := by
  have hcH := hT.tc.hc
  have hK := hcH.rw.bk
  have hTc := hT.tc
  have hb : b ≤ eOf m := Nat.le_of_lt hK.lt
  have ht : t < colL m := Nat.lt_of_lt_of_le hT.t2 (Nat.min_le_left _ _)
  have hh : h < hiL m := Nat.lt_of_lt_of_le hcH.hlt (h1_le m i)
  have hwf := env135 hpre hK.bs.cf.kept ht hh (Host.addrOf (k + 244)).toBitVec
  obtain ⟨l0, -, l18, -, l216, -, -, l40, l48⟩ := ld135 hpre hb hK.bs ht hh (Host.addrOf (k + 244)).toBitVec
  ok_split hS with hkp hpt hrg hmi hra hww hreg
  rw [skip_eval l18 hTc.r9] at hs
  have hit : z0 m h < clt m t := by
    have := of_decide_eq_false hs
    unfold clt z0
    omega
  have hcn := cnt_eval l18 hTc.r9 l216 hit
  have hc64 : cnt m h t < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (word m.dmem (lP m + BitVec.ofNat 64 16)).isLt
  rw [zero_eval hcn hc64] at hz
  have hc0 : cnt m h t = 0 := of_decide_eq_true hz
  have hf := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have rr : ∀ q s, (q, s) ∈ [(Reg64.rbx, Sym.bin .add .W64 (.reg .rbx) (.lit 1)), (.rdx, .lit 0), (.rcx, .lit 0),
      (.rdi, .load 4 0 8), (.rsi, .load 4 8 8), (.r14, .load 0 176 8),
      (.r15, .bin .add .W64 (.load 0 16 8) (.bin .shl .W64 (.reg .rbx) (.lit 4)))] →
      st1.data.regs.get64 q =
        s.eval (Env.ofMachine st.data (R135 m t h) (fun _ => 0) (Host.addrOf (k + 244)).toBitVec) :=
    fun q s hq => hm1.regs q s (regs_of hrg hq)
  have hR0 : (Env.ofMachine st.data (R135 m t h) (fun _ => 0) (Host.addrOf (k + 244)).toBitVec).regions[0]? =
    some (G m, 336) := rfl
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 :=
    (hm1.regs .rsp _ (regs_of hpt (s := .ptr 0 8) (by simp))).trans (eval_ptr hR0 8)
  have h12 : st1.data.regs.get64 .r12 = G m + BitVec.ofNat 64 264 :=
    (hm1.regs .r12 _ (regs_of hpt (s := .ptr 0 264) (by simp))).trans (eval_ptr hR0 264)
  have h13 : st1.data.regs.get64 .r13 = G m + BitVec.ofNat 64 80 :=
    (hm1.regs .r13 _ (regs_of hpt (s := .ptr 0 80) (by simp))).trans (eval_ptr hR0 80)
  have hcf1 := cf_keep hpre (lim := limC) (by decide) hK.bs.cf hf hm1.df hk1
  have hbs1 := bs_keep hpre (lim := limC) (by decide) hf hm1.df hk1 hb hK.bs
  have hk0 : Kept m.dmem st1.data.dmem := hbs1.cf.kept
  have hw : ∀ o, o + 8 ≤ 336 → fwd m st1.data o =
      (loadSym S.mem 0 o 8).eval (Env.ofMachine st.data (R135 m t h) (fun _ => 0) (Host.addrOf (k + 244)).toBitVec) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 336) (by rw [hreg]; rfl) rfl ho
  have htb : word128 st1.data.dmem FieldMul.tableAddr = word128 m.dmem FieldMul.tableAddr := by
    have e0 := ro_word hpre hb hbs1.frame hpre.tC (o := 0) (by decide)
    have e8 := ro_word hpre hb hbs1.frame hpre.tC (o := 8) (by decide)
    rw [add_ofNat_zero] at e0
    unfold word128
    rw [e0, e8]
  have ersi : st1.data.regs.get64 .rsi = word m.dmem (hiP m + BitVec.ofNat 64 (16 * h + 8)) :=
    (rr .rsi (.load 4 8 8) (by simp)).trans l48
  have erdi : st1.data.regs.get64 .rdi = word m.dmem (hiP m + BitVec.ofNat 64 (16 * h)) :=
    (rr .rdi (.load 4 0 8) (by simp)).trans l40
  have ercx : st1.data.regs.get64 .rcx = 0 := (rr .rcx (.lit 0) (by simp)).trans rfl
  have erdx : st1.data.regs.get64 .rdx = 0 := (rr .rdx (.lit 0) (by simp)).trans rfl
  have hprod : FieldMul.prod st1.data = prod m h t := by
    unfold FieldMul.prod FieldMul.a FieldMul.b prod hiV
    simp only [reg]
    rw [htb, rowV_zero hc0, ersi, erdi, ercx, erdx]
    unfold word128
    rw [add_off]
  refine CallFrame.stepWX hcf1 hpc hmul (preMul hpre hk0 hsp1) (fun _ h => h.elim) (X := fun _ => False)
    (fun d' hq => ⟨SameOutside.of_eq hq.2.2.1 _, hq.2.2.2⟩) (fun _ _ _ _ h => h)
    fun st2 hpc2 hsp2 hq2 _ hcs2 => .done _ ?_
  have hd2 : st2.data.dmem = st1.data.dmem := hq2.2.2.1
  have hdf2 : st2.data.df = st.data.df := hq2.2.2.2.2.2.trans hm1.df
  have hf2 : SameOutside st.data.dmem st2.data.dmem (Fr m limC) := by rw [hd2]; exact hf
  have hk2 : Kept st.data.dmem st2.data.dmem := by rw [hd2]; exact hk1
  have hrg2 : Rg m st2.data :=
    ⟨rsp_back hsp1 hsp2, (hcs2 .r12 rfl).trans h12, (hcs2 .r13 rfl).trans h13⟩
  have hw2 : ∀ o, o + 8 ≤ 336 → fwd m st2.data o = fwd m st1.data o := fun o _ => by unfold fwd; rw [hd2]
  refine ⟨hpc2, hc_keep hpre (by decide) hf2 hdf2 hk2 hrg2 hcH, ⟨?_, ?_, ?_, ?_⟩,
    (keep_fr hpre hf2 (o := 216) (by decide) (by decide)).trans hTc.w216, hT.t2, hit, ?_, ?_, ?_, ?_,
    hq2.1.trans (by rw [hprod]), hq2.2.1.trans (by rw [hprod]), ?_⟩
  · rw [hw2 224 (by decide), hw 224 (by decide), mem_of hmi (s := .reg .r11) (by simp [svL])]; exact hTc.r11
  · rw [hw2 232 (by decide), hw 232 (by decide), mem_of hmi (s := .reg .r10) (by simp [svL])]; exact hTc.r10
  · rw [hw2 240 (by decide), hw 240 (by decide), mem_of hmi (s := .reg .r9) (by simp [svL])]; exact hTc.r9
  · rw [hw2 248 (by decide), hw 248 (by decide), mem_of hmi (s := .reg .rbp) (by simp [svL])]; exact hTc.rbp
  · rw [hcs2 .rbx rfl, rr .rbx (.bin .add .W64 (.reg .rbx) (.lit 1)) (by simp)]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1) = _
    rw [hTc.rbx, addN]
  · rw [hcs2 .rbp rfl, hm1.regs .rbp _ (kps_of hkp (q := .rbp) (by simp))]; exact hTc.rbp
  · rw [hcs2 .r14 rfl, rr .r14 (.load 0 176 8) (by simp)]
    exact (l0 176 (by decide)).trans hcH.rw.w176
  · rw [hcs2 .r15 rfl, rr .r15 (.bin .add .W64 (.load 0 16 8) (.bin .shl .W64 (.reg .rbx) (.lit 4))) (by simp)]
    show BinOp.apply .add .W64 ((Env.ofMachine st.data (R135 m t h) (fun _ => 0) (Host.addrOf (k + 244)).toBitVec).load
      0 16 8) (BinOp.apply .shl .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 4)) = _
    rw [l0 16 (by decide)]
    unfold fwd
    rw [hK.acc.ptr, hTc.rbx, shl4, add_eq, lt64 (Nat.lt_trans ht (colLW m).isLt)]
  · rw [hd2]
    exact vt_keep hpre (lim := limC) (by decide) hf hK.acc hTc.vals

end

end X86.Pilot.NC39DCall

namespace X86.Pilot.NC39DStep

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model
open X86.Pilot.NC39DKit X86.Pilot.NC39DKeep X86.Pilot.NC39DEnv X86.Pilot.NC39DMatch X86.Pilot.NC39DWalks
open X86.Pilot.NC39DLeaf X86.Pilot.NC39DLeaves X86.Pilot.NC39DTerm X86.Pilot.NC39DCall
open X86.Pilot.NC39Model

@[expose] public section

theorem w135_w : allWithin (run code jumps cuts 135 S135) [(0, 8, 328)] = true := by decide +kernel

variable [AllocModel] [XHostV]

theorem t135OkW {k : Nat} (hp : Placed code k) (hmul : SpecWX Alloc.Reg (Labels.label mulL) FieldMul.Pre FieldMul.Wt
      FieldMul.Post) :
    NC39Iface.T135OkW k := by
  intro m hpre b i h t p st hT
  have hc := hT.tc.hc
  have hK := hc.rw.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hK.lt
  have ht : t < colL m := Nat.lt_of_lt_of_le hT.t2 (Nat.min_le_left _ _)
  have hh : h < hiL m := Nat.lt_of_lt_of_le hc.hlt (h1_le m i)
  let E := Env.ofMachine st.data (R135 m t h) (fun _ => 0) (Host.addrOf (k + 244)).toBitVec
  have hwf : E.WF := env135 hpre hK.bs.cf.kept ht hh _
  have hm : Match E S135 st.data := m135 hpre hT _
  walk_openWX hp w135 hwf
    (allWithin_box w135 w135_w (r := 0) (lo := 8) (hi := 328) rfl (by decide) (wtG hpre)) hT.pc hm [] [] as st1 hm1 hc1
        hpc1
  · exact .done _ (.inl (skipLeaf hpre hT hm1 w135_0 hc1.1 hpc1))
  · exfalso
    obtain ⟨-, -, -, -, -, -, l316, -, -⟩ := ld135 hpre hb hK.bs ht hh (Host.addrOf (k + 244)).toBitVec
    have hc : (SBool.not (.cmp .ult .W64 (.reg .rbp) (.load 3 16 8))).eval E = true := hc1.1
    rw [bnd_eval hT.tc.rbp l316] at hc
    have := of_decide_eq_true hc
    rw [lt64 (Nat.lt_trans hh (hiLW m).isLt)] at this
    exact absurd hh (Nat.not_lt.mpr this)
  · exact Eventually.monoWX (callLeafW hmul hpre hT hm1 w135_2 hc1.2.1 hc1.2.2.1 hpc1) fun _ hA => .inr (.inr hA)
  · exact .done _ (.inr (.inl (termLeaf hpre hT hm1 w135_3 hc1.1 hc1.2.1 hpc1)))

end

end X86.Pilot.NC39DStep
