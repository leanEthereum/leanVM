module

public import X86.Pilot.ToBytesInsStore
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: the insertion at the end of `distinct`

`placeS`: from `A170` with `pos` the length, `w170` stores path `i`'s pointer after the last distinct path
(`storeStep`, `ins_get`) and goes to the next path (`A131 (i + 1)`) or past the last (`A191`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **The insertion at the end.** -/
theorem placeS {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (p i : Nat) (c q : BitVec 64)
    (pos : Nat) (st : MachineState) (hA : A170 k m p i c q pos st) (hpl : pos = (dlI m p i).length) :
    Eventually (stepX) (fun st' => ∃ c' q', A131 k m p (i + 1) c' q' st' ∨ A191 k m p c' q' st') st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  obtain ⟨fM0, -, -⟩ := frameT hwin (Kept.refl m.dmem)
  have hph := hpre.phase p hA.lt
  have hdv := hA.dv
  have hroom := hA.room
  have hlen := hdv.lenLt
  have hc0 : c.toNat ≠ 0 := by omega
  have hb := hdv.buf hc0
  have hcap := hdv.cap
  obtain ⟨jM, jN, -⟩ := hb.slot (o := 8 * pos) (l := 8) (by omega) (by decide)
  have a1 := hb.apart (o := 8 * pos) (l := 8) (by omega) (by decide) fM0 (by decide)
  unfold Apart at a1
  let E := Env.ofMachine st.data [(B G m, 288), (q + BitVec.ofNat 64 (8 * pos), 8)] (fun _ => 0)
    (Host.addrOf (k + 181)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨jM, jN⟩] [a1]
  have hm : Match E S170 st.data := by
    match_with using [S170] [hA.rsp, hA.r14] [hal]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r10) (BinOp.apply .mul .W64 (st.data.regs.get64 .r15)
        (BitVec.ofNat 64 8)) = _
      rw [hA.r10, hA.r15, mulN, Env.base_eq (b := q + BitVec.ofNat 64 (8 * pos)) (n := 8) rfl, BitVec.ofInt_ofNat,
        BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      congr 2
      omega
  have w152 : word st.data.dmem (fa m 152) = q := hM.cf.word_at (by simp [ws131, wsQ])
  have w24 : word st.data.dmem (fa m 24) = pA m p (phN m p) := hM.cf.word_at (by simp [ws131])
  have l152 : E.load 0 152 8 = q := by rw [load_eq (r := 0) rfl fM (by decide)]; exact w152
  have l24 : E.load 0 24 8 = pA m p (phN m p) := by rw [load_eq (r := 0) rfl fM (by decide)]; exact w24
  have hnew := hA.new
  have hins := hA.ins
  have hL := ins_len hnew
  have hhi := hA.hi
  have hN := hph.le
  -- the store and the new `distinct`, either leaf
  have key : ∀ st1 : MachineState, Match E w170.S0 st1.data →
      Mid G (ws131 m p c q (dlI m p (i + 1)).length) m (bs0 m p) st1.data ∧
        DV m p c q (dlI m p (i + 1)) st1.data.dmem := by
    intro st1 hm1
    ok_split w170_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
    have hW1 : ∀ o, o + 8 ≤ 288 → word st1.data.dmem (fa m o) = (loadSym w170.S0.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 288) (by rw [a12]; rfl) rfl ho
    have h160 : word st1.data.dmem (fa m 160) = BitVec.ofNat 64 ((dlI m p i).length + 1) := by
      rw [hW1 160 (by decide), a9]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r9) (BitVec.ofNat 64 1) = _
      rw [hA.r9, addN]
    have hslot : word st1.data.dmem (q + BitVec.ofNat 64 (8 * pos)) = pA m p i := by
      have := hm1.word hwf (r := 1) (sz := 8) (by rw [a12]; rfl) rfl (o := 0) (by decide)
      rw [BitVec.add_zero, a10] at this
      exact this.trans hA.rbp
    have hf : SameOutside st.data.dmem st1.data.dmem (fun x => ((B G m).toNat + 160 ≤ x.toNat ∧
        x.toNat < (B G m).toNat + 168) ∨ InRange (q + BitVec.ofNat 64 (8 * pos)) 8 x) :=
      (hm1.sameOutside_within hwf a11).mono fun x ⟨w, hw, b', sz, hb', h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact .inl ⟨h1, h2⟩
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        have := jN
        unfold NoWrap at this
        exact .inr ((inRange_iff jN).mpr ⟨by omega, by omega⟩)
    obtain ⟨hM', hb', hkeep⟩ := storeStep hwin hM hb (by omega) hf (hm1.kept hwf) hm1.df h160
    refine ⟨by rw [hL]; exact hM', ⟨by rw [hL]; omega, hcap, fun _ => hb', fun j hj => ?_⟩⟩
    rw [ins_get hnew hins j]
    rw [hL] at hj
    by_cases hj1 : j < pos
    · simp only [hj1, ↓reduceIte]
      rw [hkeep j (by omega) (by omega)]
      exact hdv.el j (by omega)
    · have : j = pos := by omega
      subst this
      simp only [Nat.lt_irrefl, ↓reduceIte]
      exact hslot
  ok_split w170_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  walk_open hp w170 hwf hA.ip hm [] [] as st1 hm1 hc1 hpc1
  · obtain ⟨hM1, hdv1⟩ := key st1 hm1
    have hl : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 56) (st.data.regs.get64 .rbp))
      (E.load 0 24 8)) = true := hc1.1
    rw [Bool.not_eq_true', hA.rbp, pA_succ, l24] at hl
    have hne : i + 1 ≠ phN m p := fun e => by rw [e, (ceq _ _).mpr rfl] at hl; exact absurd hl (by decide)
    refine .done _ ⟨c, q, .inl ⟨hpc1, hA.lt, by omega, (reg_of hm1 a4).trans (eval_ptr rfl 16), ?_, ?_,
      (reg_of hm1 a6).trans l152, (keepR hm1 a1 (by simp)).trans hA.r12, (keepR hm1 a1 (by simp)).trans hA.rbx,
      (reg_of hm1 a8).trans (eval_ptr rfl 36), hM1, hdv1⟩⟩
    · rw [reg_of hm1 a3]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 56) (st.data.regs.get64 .rbp) = _
      rw [hA.rbp, pA_succ]
    · rw [reg_of hm1 a5]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r9) (BitVec.ofNat 64 1) = _
      rw [hA.r9, addN, hL]
  · obtain ⟨hM1, hdv1⟩ := key st1 hm1
    have hl : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 56) (st.data.regs.get64 .rbp))
      (E.load 0 24 8)) = false := hc1.1
    rw [Bool.not_eq_false', hA.rbp, pA_succ, l24, ceq, pA, pA, ptr_step_eq (by omega) (by omega) (by omega)] at hl
    have hD : dIdx m p = dlI m p (i + 1) := by
      show distinctOf (pkey m p) (phN m p) = _
      rw [show phN m p = i + 1 by omega]
    have hdN : dN m p = (dlI m p (i + 1)).length := by rw [dN, hD]
    refine .done _ ⟨c, q, .inr ⟨hpc1, hA.lt, (reg_of hm1 a4).trans (eval_ptr rfl 16), ?_,
      (reg_of hm1 a6).trans l152, (keepR hm1 a1 (by simp)).trans hA.r12, (keepR hm1 a1 (by simp)).trans hA.rbx,
      (reg_of hm1 a8).trans (eval_ptr rfl 36), ?_, by rw [hD]; exact hdv1⟩⟩
    · rw [reg_of hm1 a5]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r9) (BitVec.ofNat 64 1) = _
      rw [hA.r9, addN, hdN, hL]
    · refine Mid.sub hM1 fun x hx => ?_
      simp only [wsZ, ws131, hdN, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with hx | hx
      · exact .inl hx
      · exact .inr (.inl hx)
  · exfalso
    have h0 : (CmpOp.apply .ult .W64 (st.data.regs.get64 .r9) (st.data.regs.get64 .r15) ||
      CmpOp.apply .eq .W64 (st.data.regs.get64 .r9) (st.data.regs.get64 .r15)) = false := hc1.1
    rw [hA.r9, hA.r15, ← hpl, (ceq _ _).mpr rfl, Bool.or_true] at h0
    exact absurd h0 (by decide)

end

end

end X86.Pilot.ToBytes
