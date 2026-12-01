module

public import X86.Pilot.NC39DLeaves

/-!
# `eq_sums`' fold block task: a column's turn with no terms, through `field::mul`

The call leaf of `w135`: the column reaches past `z0` but `cnt = 0`, so the row is zero (`rowV_zero`); the slots
saved, `hi[h]` in RDI:RSI, the zero row in RDX:RCX, then `field::mul`'s contract, back at 244 (`callLeaf`).
-/

namespace X86.Pilot.NC39DCall

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks
open X86.Pilot.NC39Model X86.Pilot.NC39DKit X86.Pilot.NC39DKeep X86.Pilot.NC39DEnv X86.Pilot.NC39DWalks
open X86.Pilot.NC39DLeaf X86.Pilot.NC39DLeaves

@[expose] public section

variable [AllocModel] [XHostV]

/-- The frame words the call leaf writes. -/
def limC : List (Nat × Nat × Nat) := [(0, 8, 16), (0, 48, 88), (0, 224, 272)]

/-- `field::mul`'s precondition at the call, RSP 8 above `G`. -/
theorem preMul {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hsp : rspOf d = G m + BitVec.ofNat 64 8) : FieldMul.Pre d := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  have h8 := gk hpre (o := 8) (by decide)
  have tk := hpre.tC.k
  unfold Apart at tk
  unfold NoWrap at hnG
  refine ⟨hpre.tC.map.of_kept hk, hpre.tC.nw, hpre.tAl, ?_, ?_, ?_⟩
  · rw [hsp]; exact mapped_sub hmG hnG (by omega_only [h8]) (by omega_only [h8])
  · unfold NoWrap; rw [hsp, h8]; omega_only [g4]
  · unfold Apart; rw [hsp, h8]; omega_only [tk, g2]

theorem callLeaf {k : Nat} (hmul : Spec (Labels.label mulL) FieldMul.Pre FieldMul.Post) {m : MachineData}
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
    Eventually (stepX) (fun st' => A244 k m b i h t p st' ∧ ∀ q, live st'.data.dmem q = live st.data.dmem q) st1 := by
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
  refine CallFrame.step hcf1 hpc hmul (preMul hpre hk0 hsp1) (X := fun _ => False)
    (fun d' hq => ⟨SameOutside.of_eq hq.2.2.1 _, hq.2.2.2⟩) (fun _ _ _ _ h => h)
    fun st2 hpc2 hsp2 hq2 _ hcs2 => .done _ ?_
  have hd2 : st2.data.dmem = st1.data.dmem := hq2.2.2.1
  have hdf2 : st2.data.df = st.data.df := hq2.2.2.2.2.2.trans hm1.df
  have hf2 : SameOutside st.data.dmem st2.data.dmem (Fr m limC) := by rw [hd2]; exact hf
  have hk2 : Kept st.data.dmem st2.data.dmem := by rw [hd2]; exact hk1
  have hrg2 : Rg m st2.data :=
    ⟨rsp_back hsp1 hsp2, (hcs2 .r12 rfl).trans h12, (hcs2 .r13 rfl).trans h13⟩
  have hw2 : ∀ o, o + 8 ≤ 336 → fwd m st2.data o = fwd m st1.data o := fun o _ => by unfold fwd; rw [hd2]
  refine ⟨?_, keep_live hpre (lim := limC) (by decide) hf2⟩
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
