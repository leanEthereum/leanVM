module

public import X86.Pilot.SdCells
public meta import X86.Code.F.Statement_statement_digest_33f03de4
public meta import X86.Sym

/-!
# `statement_digest`: into the loop

From `A52`: `w52` moves the cells' vector out of `Z + 72` (its capacity to `Z + 24`, its pointer to `Z + 32`, R12
and RBX its ends) and puts an empty `Vec<u8>` there: the head after no turn (`Hd`), with the facts every turn reads
(`Fx`) of the memory there.
-/

namespace X86.Pilot.Sd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Statement_statement_digest_33f03de4 X86.Pilot.SdWalks
open X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.PushKit

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **Into the loop.** -/
theorem s52 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {dw : Nat → BitVec 64}
    (st : MachineState) (hA : A52 k m dw st) :
    Eventually stepX (fun st' => ∃ c cw, Fx m dw st'.data.dmem c cw ∧ Hd k m dw st'.data.dmem c cw 0 st') st := by
  have g := geo hpre.sp hpre.kNw
  have hZ := g.hZ; have hK := g.hK; have h0 := g.h0; have k0 := g.k0; have e0 := g.e0
  have hal := hpre.al
  have hk := hA.cf.kept
  obtain ⟨zM, zNw⟩ := kPart g hpre.kMap hk (b := Z m) (n := 288) (by omega_only [hZ, hK, h0])
    (by omega_only [hZ, hK, h0, k0])
  let E := Env.ofMachine st.data [(Z m, 288)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨zM, zNw⟩] []
  have hm : Match E S52 st.data := by
    match_with using [S52] [hA.r12, hA.r14, hA.r15, hA.rbx, hA.rsp, hA.rbp] [hZ, hal, h0]
  ok_split w52_ok with b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
  walk_open hp w52 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf b14 (r := 0) rfl rfl
  have hX1 : ∀ q : BitVec 64, (∃ p ∈ [((0 : Nat), (24 : Nat), (40 : Nat)), (0, 72, 96)],
      (Z m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (Z m).toNat + p.2.2) →
      ((Z m).toNat + 24 ≤ q.toNat ∧ q.toNat < (Z m).toNat + 40) ∨
        ((Z m).toNat + 72 ≤ q.toNat ∧ q.toNat < (Z m).toNat + 96) := fun q ⟨p, hp, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨h1, h2⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hW1 : ∀ o, o + 8 ≤ 288 → word st1.data.dmem (Z m + BitVec.ofNat 64 o) = (loadSym w52.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 288) (by rw [b15]; rfl) rfl ho
  have hL : ∀ o, o + 8 ≤ 288 → E.load 0 o 8 = word st.data.dmem (Z m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl zM ho
  have hkw : ∀ o, o + 8 ≤ 288 → (o + 8 ≤ 24 ∨ (40 ≤ o ∧ o + 8 ≤ 72) ∨ 96 ≤ o) →
      word st1.data.dmem (Z m + BitVec.ofNat 64 o) = word st.data.dmem (Z m + BitVec.ofNat 64 o) := fun o h1 h2 =>
    hf1.word fun j hj hx => by
      have := hX1 _ hx
      rw [← add_ofNat_add, zN g (a := o + j) (by omega)] at this
      omega
  -- the cells' vector
  have kG := hpre.kG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at kG
  unfold NoWrap at b0
  have hv := hA.vec
  have hlen := hA.len
  have hle := hv.le
  rw [hlen] at hle
  have hcap0 : capAt st.data.dmem (Z m + BitVec.ofNat 64 72) ≠ 0 := by omega
  obtain ⟨o1, o2, o3, o4, o5, -⟩ := hv.own hcap0
  have hcapOk := hv.capOk
  generalize hc : ptrAt st.data.dmem (Z m + BitVec.ofNat 64 72) = c at o1 o2 o3 o4 o5
  have hc' : word st.data.dmem (Z m + BitVec.ofNat 64 80) = c := by
    rw [← hc]; unfold ptrAt; rw [← add_ofNat_add]
  generalize hcw : word st.data.dmem (Z m + BitVec.ofNat 64 72) = cw
  have hcapw : capAt st.data.dmem (Z m + BitVec.ofNat 64 72) = cw.toNat := by rw [← hcw]; rfl
  rw [hcapw] at o2 o3 o4 o5 hle hcap0 hcapOk
  have cN := o4
  unfold NoWrap at cN
  -- the block's bytes are no frame bytes
  have hnone := hA.fresh
  rw [hc, hcapw] at hnone
  have aK := fresh_apart hnone o4 hpre.kMap (by omega) (by omega)
  unfold Apart at aK
  have hcb : ∀ i < cw.toNat * 16, ¬(∃ p ∈ [((0 : Nat), (24 : Nat), (40 : Nat)), (0, 72, 96)],
      (Z m).toNat + p.2.1 ≤ (c + BitVec.ofNat 64 i).toNat ∧ (c + BitVec.ofNat 64 i).toNat < (Z m).toNat + p.2.2) :=
    fun i hi hx => by
      have := hX1 _ hx
      rw [toNat_add_ofNat _ _ (by omega)] at this
      omega_only [this, aK, hZ, hK, h0, hi]
  have hgb : ∀ i < size, ¬(∃ p ∈ [((0 : Nat), (24 : Nat), (40 : Nat)), (0, 72, 96)],
      (Z m).toNat + p.2.1 ≤ (base + BitVec.ofNat 64 i).toNat ∧
        (base + BitVec.ofNat 64 i).toNat < (Z m).toNat + p.2.2) := fun i hi hx => by
    have := hX1 _ hx
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega_only [this, kG, hZ, hK, h0, hi, b0]
  have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf1 hgb
  have hw := wcN g st1.data.dmem
  have z72 := zN g (a := 72) (by omega_only [])
  have hcf1 : CallFrame m (Z m) (ws m) st1.data :=
    hA.cf.walk hm1 hwf b14 (r := 0) rfl (by simp [wordsAvoid, ws]) (by simp)
  have hkm : Kept m.dmem st1.data.dmem := hk.trans hk1
  obtain ⟨wM, wN⟩ := kPart g hpre.kMap hkm (b := Wc Gv (mH m st1.data.dmem)) (n := stack + 264 + 264)
    (by rw [hw]; omega_only [hZ, hK, h0]) (by rw [hw]; omega_only [hZ, hK, h0, k0])
  obtain ⟨vM, vN⟩ := kPart g hpre.kMap hkm (b := Z m + BitVec.ofNat 64 72) (n := 24)
    (by omega_only [z72, hZ, hK, h0]) (by omega_only [z72, hZ, hK, h0, k0])
  have hcap1 : word st1.data.dmem (Z m + BitVec.ofNat 64 72) = 0 := by rw [hW1 72 (by decide), b12]; rfl
  have hlen1 : word st1.data.dmem (Z m + BitVec.ofNat 64 72 + BitVec.ofNat 64 16) = 0 := by
    rw [← add_ofNat_add, hW1 88 (by decide), b10]; rfl
  have hhd : ∀ t < 16, word st1.data.dmem (Z m + BitVec.ofNat 64 (104 + 8 * t)) =
      (hdrW m.dmem (gOf m) (lsOf m) dw).getD t 0 := fun t ht => by
    rw [hkw _ (by omega) (by omega)]; exact hA.hdr t ht
  have hwin : Win Gv (mH m st1.data.dmem) := by
    refine ⟨by decide, by decide, ?_, hal, wM, wN, ?_, hpre.df⟩
    · show stack + 264 + 256 ≤ (rspOf m).toNat
      omega_only [h0]
    · show Apart (Wc Gv (mH m st1.data.dmem)) (stack + 264 + 264) base size
      unfold Apart; rw [hw]; omega_only [kG, hZ, hK, h0]
  have hcz : capW st1.data.dmem (V Gv (mH m st1.data.dmem)) = 0 := by
    rw [vZ]; unfold capW; rw [hcap1]; rfl
  have hvec : VecOk Gv (mH m st1.data.dmem) st1.data.dmem [] := by
    refine ⟨⟨by rw [vZ]; exact vM, by rw [vZ]; exact vN, ?_, ?_, ?_, by rw [hcz]; decide,
      fun h => absurd hcz h⟩, ?_, rfl, fun i hi => by rw [hcz] at hi; exact absurd hi (Nat.not_lt_zero _)⟩
    · rw [vZ]; unfold Apart; rw [z72]; omega_only [kG, hZ, hK, h0]
    · rw [vZ]; unfold Apart; rw [z72, hw]; omega_only [hZ, h0]
    · rw [hcz, vZ]; unfold lenW; rw [hlen1]; exact Nat.le_refl _
    · rw [vZ]; unfold lenW; rw [hlen1]; rfl
  have hwords : WordsAt st1.data.dmem (B Gv (mH m st1.data.dmem)) (wsL m dw c cw) := by
    intro p hp
    show word _ (Z m + _) = _
    simp only [wsL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at hp
    rcases hp with (hp | (rfl | rfl | rfl)) | ⟨t, ht, rfl⟩
    · exact hcf1.words p hp
    · rw [hW1 24 (by decide), b13]
      show E.load 0 72 8 = _
      rw [hL 72 (by decide), hcw]
    · rw [hW1 32 (by decide), b9]
      show E.load 0 80 8 = _
      rw [hL 80 (by decide), hc']
    · rw [hkw 40 (by decide) (by decide)]; exact hA.out
    · exact hhd t ht
  have hfr0 : SameOutside m.dmem st1.data.dmem (fun q => InRange (K m) (stack + 2424) q ∨ InRange base size q ∨
      m.dmem.get? q = none) := by
    refine (hA.fr.trans hf1).mono fun q hq => hq.elim id fun hq => ?_
    rcases hX1 q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl (inK g (by omega_only [h1, hZ, h0]) (by omega_only [h2]))
    · exact .inl (inK g (by omega_only [h1, hZ, h0]) (by omega_only [h2]))
  have hcells : elems st1.data.dmem c 2 (nC m + 1) = cellsL m := by
    rw [elems_keep hf1 fun i hi => hcb i (by omega), ← hc]
    exact hA.cells
  have hr12 : st1.data.regs.get64 .r12 = c := by
    rw [reg_of hm1 b6]
    show E.load 0 80 8 = _
    rw [hL 80 (by decide), hc']
  have hrbx : st1.data.regs.get64 .rbx = c + BitVec.ofNat 64 (16 * (nC m + 1)) := by
    rw [reg_of hm1 b3]
    show BinOp.apply .add .W64 (E.load 0 80 8) (BinOp.apply .shl .W64 (E.load 0 88 8) (BitVec.ofNat 64 4)) = _
    have hl : (word st.data.dmem (Z m + BitVec.ofNat 64 88)).toNat = nC m + 1 := by
      rw [← hlen]; unfold lenAt; rw [← add_ofNat_add]
    rw [hL 80 (by decide), hL 88 (by decide), hc']
    have hs : BinOp.apply .shl .W64 (word st.data.dmem (Z m + BitVec.ofNat 64 88)) (BitVec.ofNat 64 4) =
        BitVec.ofNat 64 (16 * (nC m + 1)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
        BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
      rw [hl]
      omega
    rw [hs]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hreg : RegOk m c st1.data.dmem := fun q hq => by
    rcases hA.reg q (by rw [hc]; exact hq) with h | h
    · exact .inl (by rw [hlv, h])
    · exact .inr (.inl (by rw [hlv, h]))
  refine .done _ ⟨c, cw, ⟨hA.dok, hfr0, hkm, hwin, hcells, hle, o3.of_kept hk1, o4, o5, hnone, o1⟩,
    ⟨hpc1, (reg_of hm1 b5).trans (eval_ptr rfl 16), (reg_of hm1 b4).trans (eval_ptr rfl 48),
    (reg_all hm1 b1 (q := .r13) (by simp)).trans hA.r13, ((reg_of hm1 b7).trans (eval_ptr rfl 104)).trans rfl,
    hr12.trans rfl, hrbx, ⟨⟨hwords, hm1.df.trans hA.cf.df, Kept.refl _⟩, hvec, fun _ _ => rfl⟩, hreg,
    by rw [hlv]; exact o2, by omega⟩⟩

end

end

end X86.Pilot.Sd
