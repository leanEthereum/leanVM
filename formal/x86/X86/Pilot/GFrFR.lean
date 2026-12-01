module

public import X86.Pilot.GFrLo
public meta import X86.Code.F.Grind_from_836b3d50
public meta import X86.Sym

/-!
# `grind_from`: a window's `fold_reduce`

`frStep`: at a call of `fold_reduce(W, &closure)` from the frame's base (the closure at 120: `&captures` (40) and `&w`
(16)), window `w` with `from / 64 ≤ w ≤ n0 / 64`, the FS base the entry's: `fold_reduce`'s precondition (its `Amb`
from the entry's by `Fix`), and back from it `Fix`, the frame's
words, and the result: `Some(n0 / 64 - w)` when `n0`'s batch is in the window, else `None` with the window below it.
-/

namespace X86.Pilot.GFr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Model.Keccak X86.Pilot.ProverTr
  X86.Pilot.GrindN X86.Pilot.GFrWalks X86.Code.F.Grind_from_836b3d50
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.AddScalar (selfOf keep_of)
open X86.Pilot.FoldReduce (firstIn blocksFirst blockAt)

@[expose] public section

section
variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem addG (B : BitVec 64) (a b : Nat) :
    B + BitVec.ofNat 64 a + BitVec.ofNat 64 b = B + BitVec.ofNat 64 (a + b) :=
  (add_ofNat_add B a b).symm

open Classical in
/-- **A window's `fold_reduce`.** -/
theorem frStep {K D k i : Nat} {m : MachineData} (h : Pre K D m)
    (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hfr : Spec (Labels.label frL) (FoldReduce.Pre D) (FRPost D)) {n0 w : Nat}
    (hl : IsNonce (tIn m) (bitsOf m) (frmOf m) n0) (hn0 : n0 + 1 < 2 ^ 64) (h10 : 10 ≤ bitsOf m)
    (hw2 : w ≤ n0 / 64) {env : Env} {st : MachineState}
    (hpc : Stop.Ok env k st (.call frL i)) (hfs : st.data.regs.fsBase = m.regs.fsBase) (hsp : rspOf st.data = G m)
    (hdi : reg st.data .rdi = BitVec.ofNat 64 (Wn (bitsOf m))) (hsi : reg st.data .rsi = G m + BitVec.ofNat 64 120)
    (h16 : word st.data.dmem (G m + BitVec.ofNat 64 16) = BitVec.ofNat 64 w)
    (h120 : word st.data.dmem (G m + BitVec.ofNat 64 120) = G m + BitVec.ofNat 64 40)
    (h128 : word st.data.dmem (G m + BitVec.ofNat 64 128) = G m + BitVec.ofNat 64 16) (hF : Fix K m st.data)
    {ex : List (Nat × BitVec 64)} (hex : WordsAt st.data.dmem (G m) ex)
    (hexo : ∀ p ∈ ex, 8 ≤ p.1 ∧ p.1 + 8 ≤ 632)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = G m + BitVec.ofNat 64 8 →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Fix K m st'.data →
      WordsAt st'.data.dmem (G m) ((16, BitVec.ofNat 64 w) :: (120, G m + BitVec.ofNat 64 40) ::
        (128, G m + BitVec.ofNat 64 16) :: ex) →
      ((reg st'.data .rax = 1 ∧ reg st'.data .rdx = BitVec.ofNat 64 (n0 / 64 - w) ∧ n0 / 64 - w < Wn (bitsOf m)) ∨
        (reg st'.data .rax = 0 ∧ w + Wn (bitsOf m) ≤ n0 / 64)) → Eventually stepX R st') :
    Eventually stepX R st := by
  obtain ⟨hG, hW, h0, k6, ww, sN, sW, wG, sG, b0⟩ := geo h
  obtain ⟨fM, fN⟩ := frm_ok h
  have kG := h.kG
  have hb64 := bits64 h
  have hwt := win_tab ⟨bitsOf m, hb64⟩ h10
  simp only at hwt
  obtain ⟨-, -, -, hW4, hW18⟩ := hwt
  have hZ : (FoldReduce.K D st.data).toNat = (G m).toNat - FoldReduce.Z D := by
    unfold FoldReduce.K; rw [hsp, toNat_below (by unfold FoldReduce.Z; omega)]
  unfold FoldReduce.Z at hZ
  have ws := hF.ws
  have wv : ∀ p ∈ wsF m, word st.data.dmem (G m + BitVec.ofNat 64 p.1) = p.2 := ws
  -- the captures
  have ePE : FoldReduce.pE st.data = G m + BitVec.ofNat 64 120 := hsi
  have eBC : FoldReduce.bcE st.data = G m + BitVec.ofNat 64 40 := by unfold FoldReduce.bcE; rw [ePE, h120]
  have eWP : FoldReduce.wPE st.data = G m + BitVec.ofNat 64 16 := by unfold FoldReduce.wPE; rw [ePE, addG, h128]
  have eW : FoldReduce.wE st.data = BitVec.ofNat 64 w := by unfold FoldReduce.wE; rw [eWP, h16]
  have eT : FoldReduce.tplE st.data = G m + BitVec.ofNat 64 376 := by
    unfold FoldReduce.tplE; rw [eBC]; exact wv (40, G m + BitVec.ofNat 64 376) (by simp [wsF])
  have eLP : FoldReduce.lanePE st.data = G m + BitVec.ofNat 64 136 := by
    unfold FoldReduce.lanePE; rw [eBC, addG]; exact wv (48, G m + BitVec.ofNat 64 136) (by simp [wsF])
  have eL : FoldReduce.laneE st.data = BitVec.ofNat 64 (laneN (tIn m)) := by
    unfold FoldReduce.laneE; rw [eLP]; exact wv (136, BitVec.ofNat 64 (laneN (tIn m))) (by simp [wsF])
  have eFP : FoldReduce.fromPE st.data = G m + BitVec.ofNat 64 112 := by
    unfold FoldReduce.fromPE; rw [eBC, addG]; exact wv (56, G m + BitVec.ofNat 64 112) (by simp [wsF])
  have eF : FoldReduce.fromE st.data = BitVec.ofNat 64 (frmOf m) := by
    unfold FoldReduce.fromE; rw [eFP, wv (112, reg m .rdx) (by simp [wsF])]
    unfold frmOf; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have eBP : FoldReduce.bitsPE st.data = G m + BitVec.ofNat 64 36 := by
    unfold FoldReduce.bitsPE; rw [eBC, addG]; exact wv (64, G m + BitVec.ofNat 64 36) (by simp [wsF])
  have eB : FoldReduce.bitsE st.data = bitsOf m := by
    unfold FoldReduce.bitsE; rw [eBP, hF.bt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have eN : FoldReduce.nE st.data = Wn (bitsOf m) := by
    unfold FoldReduce.nE; rw [hdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlane := laneN_lt h.gf.n4
  -- a range of the frame from 16
  have fr16 : ∀ o n, 16 ≤ o → o + n ≤ 632 → 0 < n → Mapped st.data.dmem (G m + BitVec.ofNat 64 o) n ∧
      NoWrap (G m + BitVec.ofNat 64 o) n ∧
      Apart (G m + BitVec.ofNat 64 o) n (FoldReduce.K D st.data) (stack + D + 3072 + 8) ∧
      Apart (G m + BitVec.ofNat 64 o) n base size := fun o n h1 h2 h3 => by
    have ho : (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := toNat_add_ofNat _ _ (by omega)
    obtain ⟨a1, a2⟩ := part_ok fM fN hF.kept (b := G m + BitVec.ofNat 64 o) (n := n) (by omega) (by omega)
    exact ⟨a1, a2, by unfold Apart; omega, by unfold Apart; omega⟩
  have tb : ∀ (a : BitVec 64) (bs : List UInt8), BytesAt m.dmem a bs → NoWrap a bs.length →
      Apart a bs.length (W K m) (stack + K + 8) → Apart a bs.length base size →
      Mapped st.data.dmem a bs.length ∧ NoWrap a bs.length ∧
      Apart a bs.length (FoldReduce.K D st.data) (stack + D + 3072 + 8) ∧ Apart a bs.length base size :=
    fun a bs h1 h2 h3 h4 => by
      refine ⟨Mapped.of_bytesAt (hF.tbl h1 h2 h3 h4 h.gf.stk.wNw), h2, ?_, h4⟩
      unfold Apart at h3 ⊢
      omega
  have ap : ∀ a na b nb, a + na ≤ 632 → b + nb ≤ 632 → (a + na ≤ b ∨ b + nb ≤ a) → a < 632 →
      b < 632 →
      Apart (G m + BitVec.ofNat 64 a) na (G m + BitVec.ofNat 64 b) nb := fun a na b nb h1 h2 h3 h4 h5 => by
    unfold Apart
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  obtain ⟨kM, kN⟩ := part_ok h.gf.stk.wMap h.gf.stk.wNw hF.kept (b := FoldReduce.K D st.data)
    (n := FoldReduce.Z D + 8) (by rw [hZ]; omega_only [hG, h0, kG, hW]) (by
      rw [hZ]; unfold FoldReduce.Z; omega_only [hG, h0, kG, hW, ww])
  have hamb : Amb (FoldReduce.Z D) st.data := by
    have hZ' : (End.stackWin (FoldReduce.Z D) st.data).toNat = (G m).toNat - (stack + D + 3072) := hZ
    have hW' : (End.stackWin (stack + K) m).toNat = (rspOf m).toNat - (stack + K) := hW
    have hZd : FoldReduce.Z D = stack + D + 3072 := rfl
    exact h.amb.frame hfs hF.fr (fun q hq => hq.elim (fun hq => .inl (inRange_mono hq (by omega))) .inr)
      (fun q n hq => .inl (by rw [← hF.lv q]; exact hq)) (by omega_only [hW', hW, ww])
      (by omega_only [hW', hZ', hG, h0, kG]) (by omega_only [hW', hZ', hZd, hG, h0, kG])
  have hP : FoldReduce.Pre D st.data := by
    refine ⟨by rw [hsp]; unfold FoldReduce.Z; omega, by rw [hsp]; have := h.gf.al; omega, kM, kN,
      by unfold Apart FoldReduce.Z; omega, by rw [eN]; omega, ?_, by rw [eB]; exact hb64,
      by rw [eL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlane (by decide))]; omega, ?_, ?_,
      hF.tbl h.gf.rcAt (by rw [rcBytes_length]; exact h.gf.rcNw) (by rw [rcBytes_length]; exact h.gf.rcW)
        (by rw [rcBytes_length]; exact h.rcG) h.gf.stk.wNw,
      hF.tbl h.m0At (by rw [mask_len1]; exact h.m0Nw) (by rw [mask_len1]; exact h.m0W) (by rw [mask_len1]; exact h.m0G)
        h.gf.stk.wNw, h.m0Al,
      hF.tbl h.m1At (by rw [mask_len7]; exact h.m1Nw) (by rw [mask_len7]; exact h.m1W) (by rw [mask_len7]; exact h.m1G)
        h.gf.stk.wNw, h.m1Al, h.rcM0, h.rcM1, h.m0M1, hF.df.trans h.gf.stk.df, hz, hamb, ?_⟩
    · unfold FoldReduce.nb
      rw [eN]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hW18 (Nat.min_le_right _ _)) (by decide)
    · intro x hx
      simp only [FoldReduce.insE, FoldReduce.capsE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        at hx
      unfold FoldReduce.Z
      rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
      · rw [ePE]; exact fr16 120 16 (by omega) (by omega) (by omega)
      · rw [eBC]; exact fr16 40 32 (by omega) (by omega) (by omega)
      · rw [eWP]; exact fr16 16 8 (by omega) (by omega) (by omega)
      · rw [eLP]; exact fr16 136 8 (by omega) (by omega) (by omega)
      · rw [eFP]; exact fr16 112 8 (by omega) (by omega) (by omega)
      · rw [eBP]; exact fr16 36 1 (by omega) (by omega) (by omega)
      · rw [eT]; exact fr16 376 200 (by omega) (by omega) (by omega)
      · have := tb _ _ h.gf.rcAt (by rw [rcBytes_length]; exact h.gf.rcNw) (by rw [rcBytes_length]; exact h.gf.rcW)
          (by rw [rcBytes_length]; exact h.rcG)
        rw [rcBytes_length] at this
        exact this
      · have := tb _ _ h.m0At (by rw [mask_len1]; exact h.m0Nw) (by rw [mask_len1]; exact h.m0W)
          (by rw [mask_len1]; exact h.m0G)
        rw [mask_len1] at this
        exact this
      · have := tb _ _ h.m1At (by rw [mask_len7]; exact h.m1Nw) (by rw [mask_len7]; exact h.m1W)
          (by rw [mask_len7]; exact h.m1G)
        rw [mask_len7] at this
        exact this
    · show List.Pairwise _ [(FoldReduce.pE st.data, 16), (FoldReduce.bcE st.data, 32), (FoldReduce.wPE st.data, 8),
        (FoldReduce.lanePE st.data, 8), (FoldReduce.fromPE st.data, 8), (FoldReduce.bitsPE st.data, 1)]
      rw [ePE, eBC, eWP, eLP, eFP, eBP]
      refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))) <;> intro y hy <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      · rcases hy with rfl | rfl | rfl | rfl | rfl <;>
          exact ap _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      · rcases hy with rfl | rfl | rfl | rfl <;>
          exact ap _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      · rcases hy with rfl | rfl | rfl <;>
          exact ap _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      · rcases hy with rfl | rfl <;>
          exact ap _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      · rcases hy with rfl <;>
          exact ap _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    · intro x hx hp
      have hia : End.inTaskAddr st.data = End.inTaskAddr m := by simp only [End.inTaskAddr, hfs]
      have win : ∀ o n, o + n ≤ 632 → 0 < n → ∀ p, InRange (G m + BitVec.ofNat 64 o) n p →
          InRange (W K m) (stack + K + 8) p := fun o n h1 h2 p hp => by
        have ho : (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o :=
          toNat_add_ofNat _ _ (by have := (rspOf m).isLt; omega_only [this, hG, hW, h0, ww, h1, h2])
        rw [inRange_iff (by omega_only [ho, hG, hW, h0, ww, h1])] at hp
        rw [inRange_iff (by omega_only [ww])]
        omega_only [hp, ho, hG, hW, h0, k6, h1]
      refine h.amb.inTaskWin ?_
      rw [hia] at hp
      simp only [FoldReduce.capsE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> dsimp only at hp
      · rw [ePE] at hp; exact win 120 16 (by omega) (by omega) _ hp
      · rw [eBC] at hp; exact win 40 32 (by omega) (by omega) _ hp
      · rw [eWP] at hp; exact win 16 8 (by omega) (by omega) _ hp
      · rw [eLP] at hp; exact win 136 8 (by omega) (by omega) _ hp
      · rw [eFP] at hp; exact win 112 8 (by omega) (by omega) _ hp
      · rw [eBP] at hp; exact win 36 1 (by omega) (by omega) _ hp
      · rw [eT] at hp; exact win 376 200 (by omega) (by omega) _ hp
  refine call_leaf hpc hfr hP fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨henc, hlv, hfq, hcs, hk, hdf⟩ := hQ
  have hXl : ∀ q, (InRange (FoldReduce.K D st.data) (FoldReduce.Z D) q ∨ InRange base size q) →
      Lo K m q ∨ InRange base size q := fun q hq => by
    rcases hq with hq | hq
    · refine .inl ?_
      unfold FoldReduce.Z at hq
      rw [inRange_iff (by rw [hZ]; omega_only [hG, h0, kG, hW, ww]), hZ] at hq
      unfold Lo
      rw [inRange_iff (by omega_only [hG, h0, kG, hW, ww])]
      omega_only [hq, hG, h0, kG, hW, ww]
    · exact .inr hq
  have hl2 : ∀ q, live st2.data.dmem q = live st.data.dmem q := fun q => by
    rcases hlv q with e | ⟨e1, e2⟩
    · exact e
    · rw [e1, hF.lv q]
      refine (h.reg0 q ?_).symm
      cases hq : m.dmem.get? q with
      | none => rfl
      | some v => have := hF.kept q (by rw [hq]; rfl); rw [e2] at this; exact absurd this (by decide)
  have hF2 := hF.call h hfq hXl hk hdf hl2
  have hwd : ∀ o, 8 ≤ o → o + 8 ≤ 632 → word st2.data.dmem (G m + BitVec.ofNat 64 o) =
      word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o h1 h2 => hfq.word fun j hj hx => by
    rw [← add_ofNat_add] at hx
    rcases hXl _ hx with hx | hx
    · exact not_lo h (by omega) (by omega) hx
    · exact not_base h (by omega) hx
  refine cont st2 hpc2 (by rw [hsp2, hsp]) hcs hF2 (fun p hp => ?_) ?_
  · simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | hp
    · exact (hwd 16 (by omega) (by omega)).trans h16
    · exact (hwd 120 (by omega) (by omega)).trans h120
    · exact (hwd 128 (by omega) (by omega)).trans h128
    · exact (hwd p.1 (hexo p hp).1 (hexo p hp).2).trans (hex p hp)
  -- the result
  have hnb : 0 < FoldReduce.nb st.data := by unfold FoldReduce.nb; rw [eN]; omega
  have hres : FoldReduce.resE st.data = firstIn (FoldReduce.predB st.data) 0 (Wn (bitsOf m)) := by
    unfold FoldReduce.resE
    rw [findFirst_eq _ hnb, eN]
  have hlan : (FoldReduce.laneE st.data).toNat = laneN (tIn m) := by
    rw [eL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlane (by decide))]
  have hpv : ∀ j, w + j ≤ n0 / 64 → (FoldReduce.predB st.data j = true ↔ w + j = n0 / 64) := fun j hj => by
    have hargs : FoldReduce.predE st.data j = FoldReduce.predV (stT (tA (tIn m))) (laneN (tIn m))
        (BitVec.ofNat 64 w) (BitVec.ofNat 64 (frmOf m)) (bitsOf m) j := by
      unfold FoldReduce.predE
      rw [eT, hF.cpy, hlan, eW, eF, eB]
      rfl
    have hq := predV_iff hl hn0 h.gf.n4 hb64 hj
    rw [← hargs] at hq
    unfold FoldReduce.predB
    exact ⟨fun hd => hq.mp (of_decide_eq_true hd), fun hd => decide_eq_true (hq.mpr hd)⟩
  rw [hres] at henc
  obtain ⟨et, ei⟩ := henc
  by_cases hin : n0 / 64 - w < Wn (bitsOf m)
  · have hf : firstIn (FoldReduce.predB st.data) 0 (Wn (bitsOf m)) = some (n0 / 64 - w) :=
      firstIn_eq_some _ ((hpv _ (by omega)).mpr (by omega)) _ _ _ rfl (Nat.zero_le _) hin fun j _ hj => by
        cases e : FoldReduce.predB st.data j with
        | false => rfl
        | true => have := (hpv j (by omega)).mp e; omega
    rw [hf] at et ei
    exact .inl ⟨et, ei _ rfl, hin⟩
  · have hf : firstIn (FoldReduce.predB st.data) 0 (Wn (bitsOf m)) = none :=
      firstIn_eq_none _ _ _ _ rfl fun j _ hj => by
        cases e : FoldReduce.predB st.data j with
        | false => rfl
        | true => have := (hpv j (by omega)).mp e; omega
    rw [hf] at et
    exact .inr ⟨et, by omega⟩

end

end

end X86.Pilot.GFr
