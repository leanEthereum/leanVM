module

public import X86.Pilot.EqSumsXorKit
public meta import X86.Code.F.Multilinear_eq_sums
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: the XOR loop

`s162Ok`: walk `w162` XORs block `b`'s slot `u` into the sums' slot `u`; then the next slot (`u + 1 < cols`), or after
the last `free(ps b)` (its capacity `cols`, not zero: the skips refuted) and `A180`. The other leaves (the vector's
end before the sums', a zero capacity) are refuted.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums
open X86.Pilot.NC39Model (xv)

@[expose] public section

section
variable [AllocModel]

/-- A part of a block allocated since the entry: mapped, not wrapping, apart from the frame. -/
theorem blk_part {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {d : DataMem} {p : BitVec 64} {n o k : Nat}
    (hb : Bk m d p n) (hk : 0 < k) (hok : o + k ≤ n) :
    Mapped d (p + n64 o) k ∧ NoWrap (p + n64 o) k ∧ (p + n64 o).toNat = p.toNat + o ∧
      ((p + n64 o).toNat + k ≤ (B m).toNat ∨ (B m).toNat + 336 ≤ (p + n64 o).toNat) := by
  have pnw := hb.fresh.1
  unfold NoWrap at pnw
  have e1 : (p + n64 o).toNat = p.toNat + o := toNat_add_ofNat _ _ (by omega)
  have hF0 := frameM hs (Kept.refl m.dmem)
  have aB : Apart p n (B m) 336 := AllocZeroed.fresh_apart hb.fresh (by omega) hF0.1 (by decide) hF0.2
  unfold Apart at aB
  exact ⟨hb.fresh.2.2.1.shift hok, by unfold NoWrap; rw [e1]; omega, e1, by rw [e1]; omega⟩

end

section
variable [XHost] [AllocModel]

/-- **The XOR loop's turn**: walk `w162`, then the next slot or `free(ps b)`. -/
theorem s162Ok {D k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) :
    S162 D k := by
  intro m hpre lo hi a s ps b u st hH
  have hL := hH.lp
  have hs := hpre.stk
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have hBm := frameM hs hL.fm.cf.kept
  have hal := hpre.al
  have e := fr_eq D
  have hc0 := hpre.c0
  have hc16 := hpre.c16
  have hu := hH.ul
  have hb := hL.lt
  have hP := hL.slots.blk b (Nat.le_refl b) hb
  have hS := hL.sb.blk
  obtain ⟨pM, pN, pE, pB⟩ := blk_part hs hP (o := 16 * u) (k := 16) (by decide) (by omega)
  obtain ⟨sM, sN, sE, sB⟩ := blk_part hs hS (o := 16 * u) (k := 16) (by decide) (by omega)
  have aps := hL.sb.apS b (Nat.le_refl b) hb
  unfold Apart at aps
  let E := Env.ofMachine st.data [(B m, 336), (ps b + n64 (16 * u), 16), (s + n64 (16 * u), 16)] (fun _ => 0)
    (Host.addrOf (k + 180)).toBitVec
  have hwf : E.WF := by
    env_with [hBm, ⟨pM, pN⟩, ⟨sM, sN⟩] [hB, hW, hsp, hr8, e, pB, sB, pE, sE, aps, hu]
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 16 := hL.rsp
  have hdi : st.data.regs.get64 .rdi = ps b := hH.rdi
  have hdx : st.data.regs.get64 .rdx = n64 (16 * u) := hH.rdx
  have h13 : st.data.regs.get64 .r13 = s := hL.r13
  have hbp : st.data.regs.get64 .rbp = s + n64 (16 * cN m) := hL.rbp
  have hcx : st.data.regs.get64 .rcx = ps b + n64 (16 * cN m) := hH.rcx
  have hm : Match E EqSumsWalks.S162 st.data := by
    match_with using [EqSumsWalks.S162] [hrsp] [hB, hal, hsp, e]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (st.data.regs.get64 .rdx) = _
      rw [Env.base_eq (b := ps b + n64 (16 * u)) (n := 16) rfl, BitVec.ofInt_ofNat, add0, hdi, hdx]
      simp only [BinOp.apply, low_W64, ext_W64]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (st.data.regs.get64 .rdx) = _
      rw [Env.base_eq (b := s + n64 (16 * u)) (n := 16) rfl, BitVec.ofInt_ofNat, add0, h13, hdx]
      simp only [BinOp.apply, low_W64, ext_W64]
  have hcN : cN m < 2 ^ 60 := by omega
  have h0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
      (BitVec.ofNat 64 0) = false := by
    rw [show st.data.regs.get64 .rax = reg m .r8 from hH.rax]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_eq_false_iff_ne]
    intro h
    have : cN m = 0 := by unfold cN; rw [h]; rfl
    omega
  have sEnd : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16)
      (BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (st.data.regs.get64 .r13))) (st.data.regs.get64 .rbp) = true ↔
      u + 1 = cN m := by
    rw [hdx, h13, hbp]
    exact endS hu hcN
  have pEnd : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16)
      (BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (st.data.regs.get64 .rdx))) (st.data.regs.get64 .rcx) = true ↔
      u + 1 = cN m := by
    rw [hdi, hdx, hcx]
    exact endP hu hcN
  have hsN : NoWrap (s + n64 (16 * u)) 16 := sN
  have hpN := hP.fresh.1
  have hsBN := hS.fresh.1
  ok_split w162_ok with hk0 hbx0 hsi0 hsp0 hr80 hl280 hl200 hww0 hrg0 hcs1 hk1 hsi1 hsp1 hr81 hra1 hl281 hl201 hww1
    hrg1 hcs2 hk2 hdx2 hsi2 hsp2 hr82 hl282 hl202 hww2 hrg2 hk3 hbx3 hdx3 hsi3 hsp3 hr83 hl283 hl203 hww3 hrg3 hcs4
    hk4 hdx4 hsi4 hsp4 hr84 hra4 hl284 hl204 hww4 hrg4
  walk_open hp w162 hwf hH.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
      (BitVec.ofNat 64 0) = true := hc1.2.1
    rw [h0] at h
    exact absurd h (by decide)
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
      (BitVec.ofNat 64 0) = true := hc1.2.1
    rw [h0] at h
    exact absurd h (by decide)
  · -- the last slot: `free(ps b)`
    have hlast : u + 1 = cN m := sEnd.mp hc1.2.1
    have hfx := xor_fr hs hm1 hwf hww1 (by decide) hsN
    have hk1' := hm1.kept hwf
    obtain ⟨hfm1, hw1, ht1, hab1, hsl1, hsb1, -⟩ :=
      xor_keep hpre hL (hfx.mono fun q h => h.elim (.inl ∘ slot_in hu hsBN) .inr) hk1' hm1.df
    have wlo : word st1.data.dmem (s + n64 (16 * u)) =
        word st.data.dmem (s + n64 (16 * u)) ^^^ word st.data.dmem (ps b + n64 (16 * u)) := by
      have := hm1.word hwf (r := 2) (sz := 16) (by rw [hrg1]; rfl) rfl (o := 0) (by decide)
      rw [add0, hl201] at this
      rw [this]
      show BinOp.apply .xor .W64 (E.load 2 0 8) (E.load 1 0 8) = _
      rw [load_eq (r := 2) rfl sM (by decide), load_eq (r := 1) rfl pM (by decide), add0, add0, xorW]
    have whi : word st1.data.dmem (s + n64 (16 * u) + BitVec.ofNat 64 8) =
        word st.data.dmem (s + n64 (16 * u) + BitVec.ofNat 64 8) ^^^
          word st.data.dmem (ps b + n64 (16 * u) + BitVec.ofNat 64 8) := by
      rw [hm1.word hwf (r := 2) (sz := 16) (by rw [hrg1]; rfl) rfl (o := 8) (by decide), hl281]
      show BinOp.apply .xor .W64 (E.load 2 8 8) (E.load 1 8 8) = _
      rw [load_eq (r := 2) rfl sM (by decide), load_eq (r := 1) rfl pM (by decide), xorW]
    have hsum1 := xor_sum hpre hH hfx wlo whi
    have hn : 0 < 16 * cN m := by omega
    have hPb := hsl1.blk b (Nat.le_refl b) hb
    have hcs : ∀ q, calleeSaved q = true → reg st1.data q = reg st.data q := fun q hq => reg_cs hm1 hcs1 hq
    refine freeCall hfree hpre hpc1 hfm1 ((reg_of hm1 hsp1).trans (eval_ptr rfl 8))
      ((reg_all hm1 hk1 (q := .rdi) (by simp)).trans hdi) hPb hn
      fun st2 hpc2 hsp2 hfm2 hcs2' hfr2 hlv2 hso2 => ?_
    have hc : Ch D m st1.data.dmem st2.data.dmem (ps b) (16 * cN m) := ⟨hfr2, hso2, hlv2⟩
    have aA := (hsl1.apA b (Nat.le_refl b) hb).symm
    refine .done _ (.inr ⟨hpc2, hsp2, hfm2, ?_, hb, (hcs2' .rbx rfl).trans ((hcs .rbx rfl).trans hL.rbx),
      (hcs2' .rbp rfl).trans ((hcs .rbp rfl).trans hL.rbp), (hcs2' .r12 rfl).trans ((hcs .r12 rfl).trans hL.r12),
      (hcs2' .r13 rfl).trans ((hcs .r13 rfl).trans hL.r13), (hcs2' .r14 rfl).trans ((hcs .r14 rfl).trans hL.r14),
      (hcs2' .r15 rfl).trans ((hcs .r15 rfl).trans hL.r15),
      ht1.keepC hs hn hpN (hsl1.apLo b (Nat.le_refl b) hb).symm (hsl1.apHi b (Nat.le_refl b) hb).symm hc,
      hab1.keepC hn hpN aA hc,
      hsl1.keepC hs (Nat.le_succ b) hn hpN hc0 hab1.blk aA
        (fun b' h1 h2 => (hsl1.ap b b' (Nat.le_refl b) (by omega) h2).symm) hc,
      hsb1.keepC (Nat.le_succ b) hn hpN hc0 (hsb1.apS b (Nat.le_refl b) hb) hc, fun t ht => ?_⟩)
    · exact frame_keep3 hs hfm1.cf.kept (X := InRange (ps b) (16 * cN m)) hfr2
        (by simp [L88, L0, L28, L66, Lcl, L134])
        (fresh_offL hPb.fresh (frameM hs (Kept.refl _)).1 (by simp [L88, L0, L28, L66, Lcl, L134])) hw1
    · have := w128_keep hfr2 (a := s) (n := 16 * cN m) (o := 16 * t)
        (hsb1.blk.notAp hs (hsb1.apS b (Nat.le_refl b) hb) hpN) (by omega)
      refine this.trans ((hsum1 t ht).trans ?_)
      rw [hlast]
      simp [sumAt, ht]
  · -- the next slot
    have hne : u + 1 ≠ cN m := fun h => by
      have h2 : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16)
        (BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (st.data.regs.get64 .r13))) (st.data.regs.get64 .rbp) =
        false := hc1.2.1
      rw [sEnd.mpr h] at h2
      exact absurd h2 (by decide)
    have hfx := xor_fr hs hm1 hwf hww2 (by decide) hsN
    have hk1' := hm1.kept hwf
    obtain ⟨hfm1, hw1, ht1, hab1, hsl1, hsb1, -⟩ :=
      xor_keep hpre hL (hfx.mono fun q h => h.elim (.inl ∘ slot_in hu hsBN) .inr) hk1' hm1.df
    have wlo : word st1.data.dmem (s + n64 (16 * u)) =
        word st.data.dmem (s + n64 (16 * u)) ^^^ word st.data.dmem (ps b + n64 (16 * u)) := by
      have := hm1.word hwf (r := 2) (sz := 16) (by rw [hrg2]; rfl) rfl (o := 0) (by decide)
      rw [add0, hl202] at this
      rw [this]
      show BinOp.apply .xor .W64 (E.load 2 0 8) (E.load 1 0 8) = _
      rw [load_eq (r := 2) rfl sM (by decide), load_eq (r := 1) rfl pM (by decide), add0, add0, xorW]
    have whi : word st1.data.dmem (s + n64 (16 * u) + BitVec.ofNat 64 8) =
        word st.data.dmem (s + n64 (16 * u) + BitVec.ofNat 64 8) ^^^
          word st.data.dmem (ps b + n64 (16 * u) + BitVec.ofNat 64 8) := by
      rw [hm1.word hwf (r := 2) (sz := 16) (by rw [hrg2]; rfl) rfl (o := 8) (by decide), hl282]
      show BinOp.apply .xor .W64 (E.load 2 8 8) (E.load 1 8 8) = _
      rw [load_eq (r := 2) rfl sM (by decide), load_eq (r := 1) rfl pM (by decide), xorW]
    have hsum1 := xor_sum hpre hH hfx wlo whi
    have hcs : ∀ q, calleeSaved q = true → reg st1.data q = reg st.data q := fun q hq => reg_cs hm1 hcs2 hq
    have kr : ∀ q ∈ [Reg64.rax, .rcx, .rdi, .r9, .r10, .r11], reg st1.data q = reg st.data q :=
      fun q hq => reg_all hm1 hk2 hq
    refine .done _ (.inl ⟨hpc1, ⟨(reg_of hm1 hsp2).trans (eval_ptr rfl 16), hfm1, hw1, hb,
      (hcs .rbx rfl).trans hL.rbx, (hcs .rbp rfl).trans hL.rbp, (hcs .r12 rfl).trans hL.r12,
      (hcs .r13 rfl).trans hL.r13, (hcs .r14 rfl).trans hL.r14, (hcs .r15 rfl).trans hL.r15, ht1, hab1, hsl1, hsb1⟩,
      by omega_only [hu, hne], (kr .rax (by simp)).trans hH.rax, (kr .rcx (by simp)).trans hH.rcx, ?_,
      (kr .rdi (by simp)).trans hH.rdi, hsum1⟩)
    refine (reg_of hm1 hdx2).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rdx) = _
    rw [hdx]
    unfold n64
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show 16 * (u + 1) = 16 + 16 * u by omega, BitVec.ofNat_add]
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
      (BitVec.ofNat 64 0) = true := hc1.2.1
    rw [h0] at h
    exact absurd h (by decide)
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
      (BitVec.ofNat 64 0) = true := hc1.2.1
    rw [h0] at h
    exact absurd h (by decide)
  · exfalso
    have h1 : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16)
      (BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (st.data.regs.get64 .rdx))) (st.data.regs.get64 .rcx)) =
      false := hc1.2.1
    have h2 : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16)
      (BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (st.data.regs.get64 .r13))) (st.data.regs.get64 .rbp) =
      false := hc1.2.2.1
    rw [Bool.not_eq_false'] at h1
    rw [sEnd.mpr (pEnd.mp h1)] at h2
    exact absurd h2 (by decide)

end

end

end X86.Pilot.EqSums
