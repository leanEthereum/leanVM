module

public import X86.Pilot.EqTabKit
public import X86.Pilot.EqTableSerialOuter

/-!
# `multilinear::eq_table`: the recursive call `high = eq_table(&r[10..])`

Its precondition is the caller's over `r[10..]`, its output the frame's slot at `B + 56`, its stack the caller's window
below the frame (`K` is the same, `Z` 112 less: `z_rec`). After it (`Mid`), `high` is a fresh live block holding
`eqTab (r[10..]) (n - 10)`.
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks X86.Code.F.Multilinear_eq_table_522dbc3e
open X86.Pilot.EqTableSerial (El eqT TblAt outOf rP nOf rV lenOf szOf blk)

@[expose] public section

section
variable [AllocModel]

/-- What every point from the recursive call's return to `dispatch`'s keeps: `low` and `high`, live; the registry
at every other address that was data memory; the frame; `high`'s header; both tables. -/
structure Mid (D : Nat) (m : MachineData) (q h : BitVec 64) (d : MachineData) : Prop where
  q0 : q ≠ 0
  qF : Fresh m.dmem d.dmem q 16384
  lq : live d.dmem q = some 16384
  hF : Fresh m.dmem d.dmem h (16 * 2 ^ (nOf m - 10))
  lh : live d.dmem h = some (16 * 2 ^ (nOf m - 10))
  lv : ∀ p, p ≠ q → p ≠ h → (m.dmem.get? p).isSome → live d.dmem p = live m.dmem p
  frame : SameOutside m.dmem d.dmem (fun a => InRange (outOf m) 24 a ∨ Fr D m a)
  cf : CallFrame m (B m) (ws m) d
  cs : ∀ r ∈ [Reg64.rbp, .r13], reg d r = reg m r
  h0 : word d.dmem (B m + BitVec.ofNat 64 56) = BitVec.ofNat 64 (2 ^ (nOf m - 10))
  h8 : word d.dmem (B m + BitVec.ofNat 64 64) = h
  h16 : word d.dmem (B m + BitVec.ofNat 64 72) = BitVec.ofNat 64 (2 ^ (nOf m - 10))
  htbl : TblAt d.dmem h (eqTab (fun k => rV m (k + 10)) (nOf m - 10)) (2 ^ (nOf m - 10))
  ltbl : TblAt d.dmem q (eqT (rV m) 10) 1024
  hnz : h ≠ 0
  qh : Apart q 16384 h (16 * 2 ^ (nOf m - 10))

end

section
variable [XHostV] [AllocModel]

/-- Where the recursive call returns. -/
structure At85 (D k : Nat) (m : MachineData) (q h : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 85)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = reg m .rdx
  r12 : reg st.data .r12 = q
  r14 : reg st.data .r14 = B m + BitVec.ofNat 64 56
  r15 : reg st.data .r15 = outOf m
  mid : Mid D m q h st.data

/-- The callee's window is the caller's below the frame. -/
theorem k_rec {D : Nat} {m d : MachineData} (hpre : Pre D m) (h16 : 15 < nOf m) (hsp : rspOf d = B m)
    (hn : nOf d = nOf m - 10) : K D d = K D m := by
  have hN := nums hpre
  have zR := hN.zR
  have hz := z_rec D (n := nOf m) (by omega)
  obtain ⟨hBN, -⟩ := frame hpre
  apply BitVec.eq_of_toNat_eq
  unfold K
  rw [hn, hsp, toNat_below (by rw [hBN]; omega), toNat_below zR, hBN]
  omega

/-- **The recursive call's precondition.** -/
theorem recPre {D k : Nat} {m : MachineData} (hpre : Pre D m) (h16 : 15 < nOf m) {q : BitVec 64} {st : MachineState}
    (hR : AtRec D k m q st) : Pre D st.data ∧ nOf st.data = nOf m - 10 ∧ K D st.data = K D m := by
  obtain ⟨hBN, hBm, hBn, hBG, hBo, hBr⟩ := frame hpre
  have hN := nums hpre
  have zR := hN.zR
  have kN := hN.kN
  have zS := hN.zS
  have hz := z_rec D (n := nOf m) (by omega)
  have hc := hR.com
  have hk := hc.cf.kept
  have hn : nOf st.data = nOf m - 10 := by
    unfold nOf
    rw [hR.rdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hN.n58; unfold nOf at this ⊢; omega)]
    rfl
  have hK := k_rec hpre h16 hR.rsp hn
  have w0 := hpre.wNw
  have r0 := hpre.rNw
  have hBn' := hBn
  unfold NoWrap at w0 r0 hBn'
  have hO : outOf st.data = B m + BitVec.ofNat 64 56 := hR.rdi
  have hP : rP st.data = rP m + BitVec.ofNat 64 160 := hR.rsi
  have hO' : (B m + BitVec.ofNat 64 56).toNat = (B m).toNat + 56 := toNat_add_ofNat _ _ (by omega)
  have hP' : (rP m + BitVec.ofNat 64 160).toNat = (rP m).toNat + 160 := toNat_add_ofNat _ _ (by omega)
  have hZ : Z D (nOf st.data) + 112 = Z D (nOf m) := by rw [hn]; omega
  have hsp : (rspOf st.data).toNat = (rspOf m).toNat - 112 := by rw [hR.rsp]; exact hBN
  have tb : ∀ {t : BitVec 64}, Tbl D m t → Tbl D st.data t := fun {t} ht => by
    obtain ⟨e0, e8⟩ := ht.words hpre hc.frame
    have hw := ht.win
    have hBo2 := hBo
    unfold Apart at hw hBo2
    refine ⟨ht.map.of_kept hk, ht.nw, ht.al, e0, e8, ?_, ht.g, ?_⟩
    · rw [hK, hn]
      unfold Apart
      rw [kN]
      omega
    · rw [hO]
      unfold Apart
      rw [hO']
      rw [kN] at hw
      omega
  refine ⟨⟨by rw [hsp]; omega, by rw [hsp]; have := hpre.al; omega, ?_, ?_, ?_, by rw [hn]; have := hN.n58; omega,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, tb hpre.t1, tb hpre.t2, tb hpre.t3, hc.cf.df.trans hpre.df, hpre.z32⟩,
    hn, hK⟩
  · rw [hK]
    exact (hpre.wMap.mono (by omega)).of_kept hk
  · rw [hK]
    exact hpre.wNw.mono (by omega)
  · rw [hK]
    exact hpre.wG.mono (by omega) (Nat.le_refl _)
  · rw [hO]
    exact (frame_part hBm hBn hk (o := 56) (n := 24) (by decide) (by decide)).1
  · rw [hO]
    exact (frame_part hBm hBn hk (o := 56) (n := 24) (by decide) (by decide)).2
  · rw [hO, hK]
    unfold Apart
    rw [hO', kN]
    omega
  · rw [hO]
    have := hBG
    unfold Apart at this ⊢
    rw [hO']
    omega
  · rw [hP, hn]
    exact (hpre.rMap.shift (o := 160) (by omega)).of_kept hk
  · rw [hP, hn]
    unfold NoWrap
    rw [hP']
    omega
  · rw [hP, hn, hK]
    have := hpre.rW
    unfold Apart at this ⊢
    rw [hP']
    omega
  · rw [hP, hn]
    have := hpre.rG
    unfold Apart at this ⊢
    rw [hP']
    omega
  · rw [hP, hn, hO]
    have := hBr
    unfold Apart at this ⊢
    rw [hP', hO']
    omega

end

end

end X86.Pilot.EqTab
