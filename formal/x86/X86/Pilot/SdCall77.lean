module

public import X86.Pilot.SdTurn
public meta import X86.Code.F.Statement_statement_digest_33f03de4
public meta import X86.Sym

/-!
# `statement_digest`: a turn's append

`call77`: from `T77`, the pair at R14 (`srcP`, the next two words of `allW`) copied to `Z + 48` by `w77`, appended by
`spec_extend` (`extCallLv`); the registry by `PostLv`: the old buffer gone or kept, the new one the vector's, every
other entry kept (`A84`).
-/

namespace X86.Pilot.Sd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Statement_statement_digest_33f03de4 X86.Pilot.SdWalks
open X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.PushKit

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **A turn's append.** -/
theorem call77 {k : Nat} (hp : Placed code k)
    (hse : Spec (Labels.label X86.Code.F.Spec_extend_0f894c1a.sym) SpecExtend.Pre SpecExtend.PostLv) {m : MachineData}
    (hpre : Pre m) {dw : Nat → BitVec 64} {d0 : DataMem} {c cw : BitVec 64} {p : Nat} (fx : Fx m dw d0 c cw)
    (st : MachineState) (hT : T77 k m dw d0 c cw p st) (hsM : Mapped st.data.dmem (srcP m c p) 16)
    (hsN : NoWrap (srcP m c p) 16) (hsA : Apart (srcP m c p) 16 (Z m) 104)
    (hw0 : word st.data.dmem (srcP m c p) = (allW m dw).getD (2 * p) 0)
    (hw1 : word st.data.dmem (srcP m c p + BitVec.ofNat 64 8) = (allW m dw).getD (2 * p + 1) 0) :
    Eventually stepX (A84 k m dw d0 c cw p) st := by
  have g := geo hpre.sp hpre.kNw
  have hZ := g.hZ; have hK := g.hK; have h0 := g.h0; have k0 := g.k0; have e0 := g.e0
  have hal := hpre.al
  have hkm : Kept m.dmem st.data.dmem := fx.k0.trans hT.mid.cf.kept
  obtain ⟨zM, zNw⟩ := kPart g hpre.kMap hkm (b := Z m) (n := 104) (by omega_only [hZ, hK, h0])
    (by omega_only [hZ, hK, h0, k0])
  have sA := hsA
  unfold Apart at sA
  let E := Env.ofMachine st.data [(Z m, 104), (srcP m c p, 16)] (fun _ => 0) (Host.addrOf (k + 84)).toBitVec
  have hwf : E.WF := by env_with [⟨zM, zNw⟩, ⟨hsM, hsN⟩] [sA]
  have hm : Match E S77 st.data := by match_with using [S77] [hT.rsp, hT.rbp, hT.r14] [hZ, hal, h0]
  ok_split w77_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  walk_open hp w77 hwf hT.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf a10 (r := 0) rfl rfl
  have hX1 : ∀ q : BitVec 64, (∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat)), (0, 48, 64)],
      (Z m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (Z m).toNat + p.2.2) →
      ((Z m).toNat + 8 ≤ q.toNat ∧ q.toNat < (Z m).toNat + 16) ∨
        ((Z m).toNat + 48 ≤ q.toNat ∧ q.toNat < (Z m).toNat + 64) := fun q ⟨p, hp, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨h1, h2⟩
  have hM1 := Mid.walkX hT.mid hf1 (hm1.kept hwf) hm1.df
    (fun q hq => by rcases hX1 q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact inWin hpre g fx (by omega) (by omega))
    fun p hp j hj hx => by
      have ho := wsL_off hp
      have hx' := hX1 _ hx
      rw [bZ, ← add_ofNat_add, zN g (a := p.1 + j) (by omega)] at hx'
      omega_only [hx', ho, hj]
  have z48 := zN g (a := 48) (by omega_only [])
  have z72 := zN g (a := 72) (by omega_only [])
  have kG := hpre.kG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at kG
  unfold NoWrap at b0
  obtain ⟨sM0, sN0⟩ := kPart g hpre.kMap fx.k0 (b := Z m + BitVec.ofNat 64 48) (n := 16)
    (by omega_only [z48, hZ, hK, h0]) (by omega_only [z48, hZ, hK, h0, k0])
  have hsi1 : st1.data.regs.get64 .rsi = Z m + BitVec.ofNat 64 48 := (reg_of hm1 a3).trans (eval_ptr rfl 48)
  have hdx1 : st1.data.regs.get64 .rdx = Z m + BitVec.ofNat 64 48 + BitVec.ofNat 64 16 :=
    (reg_of hm1 a2).trans ((eval_ptr rfl 64).trans (add_ofNat_add _ 48 16))
  have hdi1 : st1.data.regs.get64 .rdi = Z m + BitVec.ofNat 64 72 := (reg_of hm1 a4).trans (eval_ptr rfl 72)
  -- the pair through the walk
  have hW1 : ∀ o, o + 8 ≤ 104 →
      word st1.data.dmem (Z m + BitVec.ofNat 64 o) = (loadSym w77.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 104) (by rw [a11]; rfl) rfl ho
  have hb : bytesOf st1.data.dmem (Z m + BitVec.ofNat 64 48) 16 =
      wB ((allW m dw).getD (2 * p) 0) ++ wB ((allW m dw).getD (2 * p + 1) 0) := by
    rw [bytes16 ((sM0.of_kept hT.mid.cf.kept).of_kept (hm1.kept hwf)), ← add_ofNat_add, hW1 48 (by decide),
      hW1 56 (by decide), a9, a8]
    show le8 (E.load 1 0 8) ++ le8 (E.load 1 8 8) = _
    rw [load_eq (r := 1) rfl hsM (by decide), load_eq (r := 1) rfl hsM (by decide),
      show srcP m c p + BitVec.ofNat 64 0 = srcP m c p from BitVec.add_zero _, hw0, hw1]
    rfl
  have hlen : (bsP m dw p).length + 16 < 2 ^ 62 := by
    have := hpre.vfit
    have := hT.hp
    rw [bsP_length m dw (by omega)]
    omega
  refine extCallLv (src := Z m + BitVec.ofNat 64 48) (n := 16) fx.win (wsOk m dw c cw) hse hpc1 hM1
    ((reg_of hm1 a6).trans (eval_ptr rfl 8)) hdi1 hsi1 hdx1 (by decide) sM0 sN0
    (by unfold Apart; rw [z48, wcN g d0]; omega_only [hZ, h0]) (by rw [vZ]; unfold Apart; rw [z48, z72]; omega)
    (by unfold Apart; rw [z48]; omega_only [kG, hZ, hK, h0]) hlen fun st2 hpc2 hsp2 hM2 hcs2 hQ => .done _ ?_
  rw [hb, ← bsP_succ m dw hT.hp] at hM2
  -- the registry
  have hs1 : SpecExtend.selfOf st1.data = Z m + BitVec.ofNat 64 72 := hdi1
  have hn1 : SpecExtend.nOf st1.data = 16 := by
    show (st1.data.regs.get64 .rdx - st1.data.regs.get64 .rsi).toNat = 16
    rw [hdx1, hsi1, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    rfl
  obtain ⟨⟨hR, -, -, -, -⟩, hLK⟩ := hQ
  unfold SpecExtend.LiveK SpecExtend.capOf SpecExtend.ptrOf at hLK
  rw [hs1] at hLK hR
  rw [hn1] at hR
  have hgb : ∀ i < size, ¬(∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat)), (0, 48, 64)],
      (Z m).toNat + p.2.1 ≤ (base + BitVec.ofNat 64 i).toNat ∧
        (base + BitVec.ofNat 64 i).toNat < (Z m).toNat + p.2.2) := fun i hi hx => by
    have h' := hX1 _ hx
    rw [toNat_add_ofNat _ _ (by omega)] at h'
    omega_only [h', kG, hZ, hK, h0, hi, b0]
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf1 hgb
  have hwV : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (Z m + BitVec.ofNat 64 72 + BitVec.ofNat 64 o) =
      word st.data.dmem (Z m + BitVec.ofNat 64 72 + BitVec.ofNat 64 o) := fun o ho => hf1.word fun j hj hx => by
    have h' := hX1 _ hx
    rw [← add_ofNat_add, ← add_ofNat_add, zN g (a := 72 + (o + j)) (by omega)] at h'
    omega_only [h', ho, hj]
  have hcap1 : capW st1.data.dmem (Z m + BitVec.ofNat 64 72) = capW st.data.dmem (Z m + BitVec.ofNat 64 72) := by
    have := hwV 0 (by decide)
    rw [BitVec.add_zero] at this
    unfold capW; rw [this]
  have hptr1 : ptrW st1.data.dmem (Z m + BitVec.ofNat 64 72) = ptrW st.data.dmem (Z m + BitVec.ofNat 64 72) :=
    hwV 8 (by decide)
  have hcw := fx.cL
  have hc0 : (d0.get? c).isSome := by
    have := fx.cM 0 (by omega)
    rwa [BitVec.add_zero] at this
  have hold : capW st.data.dmem (Z m + BitVec.ofNat 64 72) ≠ 0 → c ≠ ptrW st.data.dmem (Z m + BitVec.ofNat 64 72) :=
    fun hc he => by
      have h' := hT.mid.vec.fresh 0 (by rw [vZ]; omega)
      rw [vZ, BitVec.add_zero, ← he] at h'
      have h'' : d0.get? c = none := h'
      rw [h''] at hc0
      exact absurd hc0 (by decide)
  have hcap2 : capW st2.data.dmem (Z m + BitVec.ofNat 64 72) ≠ 0 := by have := hR.room; omega
  have hnew : c ≠ ptrW st2.data.dmem (Z m + BitVec.ofNat 64 72) := fun he => by
    have h' := hM2.vec.fresh 0 (by rw [vZ]; omega)
    rw [vZ, BitVec.add_zero, ← he] at h'
    have h'' : d0.get? c = none := h'
    rw [h''] at hc0
    exact absurd hc0 (by decide)
  refine ⟨hpc2, hsp2, (hcs2 .rbp rfl).trans ((reg_of hm1 a5).trans (eval_ptr rfl 48)),
    (hcs2 .r13 rfl).trans ((reg_all hm1 a1 (q := .r13) (by simp)).trans hT.r13),
    (hcs2 .r15 rfl).trans ((reg_all hm1 a1 (q := .r15) (by simp)).trans hT.r15),
    (hcs2 .r12 rfl).trans ((reg_all hm1 a1 (q := .r12) (by simp)).trans hT.r12),
    (hcs2 .rbx rfl).trans ((reg_all hm1 a1 (q := .rbx) (by simp)).trans hT.rbx), hM2, fun q hq => ?_, ?_, hT.hp⟩
  · by_cases hn : q = ptrW st2.data.dmem (Z m + BitVec.ofNat 64 72)
    · exact .inr (.inr ⟨hcap2, hn⟩)
    by_cases ho : capW st.data.dmem (Z m + BitVec.ofNat 64 72) ≠ 0 ∧ q = ptrW st.data.dmem (Z m + BitVec.ofNat 64 72)
    · have hg := hR.gone (by unfold oszW; rw [hcap1]; simp only [ho.1, ↓reduceIte, Nat.mul_one]; exact ho.1)
        (by rw [hptr1, ← ho.2]; exact Ne.symm (Ne.symm hn))
      rw [hptr1, ← ho.2] at hg
      exact .inr (.inl hg)
    · have hk := hLK q (fun hc he => ho ⟨by rw [← hcap1]; exact hc, by rw [← hptr1]; exact he⟩) hn
      rcases hT.reg q hq with h | h | h
      · exact .inl (by rw [hk, hlv1, h])
      · exact .inr (.inl (by rw [hk, hlv1, h]))
      · exact absurd h ho
  · rw [hLK c (fun hc => by rw [hcap1] at hc; rw [hptr1]; exact hold hc) hnew, hlv1]
    exact hT.lc

end

end

end X86.Pilot.Sd
