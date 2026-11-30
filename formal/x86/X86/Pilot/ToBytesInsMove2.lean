module

public import X86.Pilot.ToBytesInsMove
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: the insertion inside `distinct`

`placeM`: from `A170` with `pos` below the length, `w170` calls `memmove` to shift the words `[pos, len)` one place up
(`movePre`, `afterMove`), `w181` stores path `i`'s pointer at `pos` (`storeStep`, `ins_get`), then the next path or
past the last. `htop`: `distinct`'s block ends below `2 ^ 64` (`memmove`'s precondition asks the slice's end be an
address).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **The insertion inside.** -/
theorem placeM {k : Nat} (hp : Placed code k)
    (hmv : Spec (Labels.label X86.Code.F.Memmove.sym) Memmove.Pre Memmove.Post) {m : MachineData} (hpre : Pre m)
    (p i : Nat) (c q : BitVec 64) (pos : Nat) (st : MachineState) (hA : A170 k m p i c q pos st)
    (hpl : pos < (dlI m p i).length) (htop : q.toNat + c.toNat * 8 < 2 ^ 64) :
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
  have aS1 := hb.apart (o := 8 * pos) (l := 8) (by omega) (by decide) fM0 (by decide)
  unfold Apart at aS1
  let E := Env.ofMachine st.data [(B G m, 288), (q + BitVec.ofNat 64 (8 * pos), 8)] (fun _ => 0)
    (Host.addrOf (k + 181)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨jM, jN⟩] [aS1]
  have hslotE : BinOp.apply .add .W64 (st.data.regs.get64 .r10) (BinOp.apply .mul .W64 (st.data.regs.get64 .r15)
      (BitVec.ofNat 64 8)) = q + BitVec.ofNat 64 (8 * pos) := by
    rw [hA.r10, hA.r15, mulN]
    simp only [BinOp.apply, low_W64, ext_W64]
    congr 2
    omega
  have hm : Match E S170 st.data := by
    match_with using [S170] [hA.rsp, hA.r14] [hal]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r10) (BinOp.apply .mul .W64 (st.data.regs.get64 .r15)
        (BitVec.ofNat 64 8)) = _
      rw [hslotE, Env.base_eq (b := q + BitVec.ofNat 64 (8 * pos)) (n := 8) rfl, BitVec.ofInt_ofNat,
        BitVec.add_zero]
  have hnew := hA.new
  have hins := hA.ins
  have hL := ins_len hnew
  have hhi := hA.hi
  have hN := hph.le
  have hcl := hdv.le
  ok_split w170_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  walk_open hp w170 hwf hA.ip hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h0 : (CmpOp.apply .ult .W64 (st.data.regs.get64 .r9) (st.data.regs.get64 .r15) ||
      CmpOp.apply .eq .W64 (st.data.regs.get64 .r9) (st.data.regs.get64 .r15)) = true := hc1.2.1
    rw [hA.r9, hA.r15, cult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h0
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h0
    rcases h0 with h0 | h0
    · omega
    · have := congrArg BitVec.toNat ((ceq _ _).mp h0)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
  · exfalso
    have h0 : (CmpOp.apply .ult .W64 (st.data.regs.get64 .r9) (st.data.regs.get64 .r15) ||
      CmpOp.apply .eq .W64 (st.data.regs.get64 .r9) (st.data.regs.get64 .r15)) = true := hc1.2.1
    rw [hA.r9, hA.r15, cult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h0
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h0
    rcases h0 with h0 | h0
    · omega
    · have := congrArg BitVec.toNat ((ceq _ _).mp h0)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
  · -- `memmove`
    have hM1 := Mid.walk0 hwin hM hm1 hwf b10 rfl rfl rfl
    have hdv1 := DV.walk0 hwin hdv hm1 hwf b10 rfl rfl
    have hk1 := hM1.cf.kept
    have hb1 := hdv1.buf hc0
    have hsp1 : rspOf st1.data = fa m 8 := (reg_of hm1 b5).trans (eval_ptr rfl 8)
    have hsi1 : reg st1.data .rsi = q + BitVec.ofNat 64 (8 * pos) := (reg_of hm1 b3).trans hslotE
    have hdi1 : reg st1.data .rdi = q + BitVec.ofNat 64 (8 * pos + 8) := by
      rw [show reg st1.data .rdi = _ from reg_of hm1 b4]
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .r10) (BinOp.apply .mul .W64
        (st.data.regs.get64 .r15) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 8) = _
      rw [hslotE, add_ofNat_add]
      rfl
    have hdx1 : (reg st1.data .rdx).toNat = 8 * ((dlI m p i).length - pos) := by
      rw [show reg st1.data .rdx = _ from reg_of hm1 b2]
      show (BinOp.apply .shl .W64 (BinOp.apply .sub .W64 (st.data.regs.get64 .r9) (st.data.regs.get64 .r15))
        (BitVec.ofNat 64 3)).toNat = _
      rw [hA.r9, hA.r15, subN (by omega), shlN (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have h13 : st1.data.regs.get64 .r13 = q + BitVec.ofNat 64 (8 * pos) := (reg_of hm1 b6).trans hslotE
    have h15 : st1.data.regs.get64 .r15 = BitVec.ofNat 64 (dlI m p i).length := (reg_of hm1 b8).trans hA.r9
    refine call_leaf hpc1 hmv (movePre hwin hk1 hM1.cf.df hb1 (by omega) hpl htop hsp1 hdi1 hsi1 hdx1)
      fun st2 hpc2 hsp2 hq => ?_
    have hcs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r := hq.2.2.2.1
    obtain ⟨hM2, hb2, hlo, hhi'⟩ := afterMove hwin hM1 hb1 hroom hpl hsp1 hdi1 hsi1 hdx1 hq
    have hk2 := hM2.cf.kept
    obtain ⟨fM2, -, -⟩ := frameT hwin hk2
    obtain ⟨jM2, -, -⟩ := hb2.slot (o := 8 * pos) (l := 8) (by omega) (by decide)
    let E2 := Env.ofMachine st2.data [(B G m, 288), (q + BitVec.ofNat 64 (8 * pos), 8)] (fun _ => 0) 0
    have hwf2 : E2.WF := by env_with [⟨fM2, fN⟩, ⟨jM2, jN⟩] [aS1]
    have hsp2' : rspOf st2.data = fa m 16 := by rw [hsp2, hsp1, ← add_ofNat_add]
    have h14 : st2.data.regs.get64 .r14 = fa m 36 := (hcs .r14 rfl).trans ((reg_of hm1 b7).trans (eval_ptr rfl 36))
    have h13' : st2.data.regs.get64 .r13 = q + BitVec.ofNat 64 (8 * pos) := (hcs .r13 rfl).trans h13
    have hm2 : Match E2 S181 st2.data := by match_with using [S181] [hsp2', h14, h13'] [hal]
    have w152 : word st2.data.dmem (fa m 152) = q := hM2.cf.word_at (by simp [ws131, wsQ])
    have w24 : word st2.data.dmem (fa m 24) = pA m p (phN m p) := hM2.cf.word_at (by simp [ws131])
    have l152 : E2.load 0 152 8 = q := by rw [load_eq (r := 0) rfl fM2 (by decide)]; exact w152
    have l24 : E2.load 0 24 8 = pA m p (phN m p) := by rw [load_eq (r := 0) rfl fM2 (by decide)]; exact w24
    have hbp : st2.data.regs.get64 .rbp = pA m p i := (hcs .rbp rfl).trans ((keepR hm1 b1 (by simp)).trans hA.rbp)
    have h15' : st2.data.regs.get64 .r15 = BitVec.ofNat 64 (dlI m p i).length := (hcs .r15 rfl).trans h15
    have h12 : st2.data.regs.get64 .r12 = BitVec.ofNat 64 (56 * phN m p) :=
      (hcs .r12 rfl).trans ((keepR hm1 b1 (by simp)).trans hA.r12)
    have hbx : st2.data.regs.get64 .rbx = phP m p :=
      (hcs .rbx rfl).trans ((keepR hm1 b1 (by simp)).trans hA.rbx)
    have key : ∀ st3 : MachineState, Match E2 w181.S0 st3.data →
        Mid G (ws131 m p c q (dlI m p (i + 1)).length) m (bs0 m p) st3.data ∧
          DV m p c q (dlI m p (i + 1)) st3.data.dmem := by
      intro st3 hm3
      ok_split w181_ok with c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
      have hW3 : ∀ o, o + 8 ≤ 288 → word st3.data.dmem (fa m o) = (loadSym w181.S0.mem 0 o 8).eval E2 :=
        fun o ho => hm3.word hwf2 (r := 0) (sz := 288) (by rw [c10]; rfl) rfl ho
      have h160 : word st3.data.dmem (fa m 160) = BitVec.ofNat 64 ((dlI m p i).length + 1) := by
        rw [hW3 160 (by decide), c7]
        show BinOp.apply .add .W64 (st2.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
        rw [h15', addN]
      have hslot : word st3.data.dmem (q + BitVec.ofNat 64 (8 * pos)) = pA m p i := by
        have := hm3.word hwf2 (r := 1) (sz := 8) (by rw [c10]; rfl) rfl (o := 0) (by decide)
        rw [BitVec.add_zero, c8] at this
        exact this.trans hbp
      have hf : SameOutside st2.data.dmem st3.data.dmem (fun x => ((B G m).toNat + 160 ≤ x.toNat ∧
          x.toNat < (B G m).toNat + 168) ∨ InRange (q + BitVec.ofNat 64 (8 * pos)) 8 x) :=
        (hm3.sameOutside_within hwf2 c9).mono fun x ⟨w, hw, b', sz, hb', h1, h2⟩ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · simp only [E2, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
            obtain ⟨rfl, rfl⟩ := hb'
            exact .inl ⟨h1, h2⟩
          · simp only [E2, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq, Prod.mk.injEq] at hb'
            obtain ⟨rfl, rfl⟩ := hb'
            have := jN
            unfold NoWrap at this
            exact .inr ((inRange_iff jN).mpr ⟨by omega, by omega⟩)
      obtain ⟨hM', hb', hkeep⟩ := storeStep hwin hM2 hb2 (by omega) hf (hm3.kept hwf2) hm3.df h160
      refine ⟨by rw [hL]; exact hM', ⟨by rw [hL]; omega, hcap, fun _ => hb', fun j hj => ?_⟩⟩
      rw [ins_get hnew hins j]
      rw [hL] at hj
      by_cases hj1 : j < pos
      · simp only [hj1, ↓reduceIte]
        rw [hkeep j (by omega) (by omega), hlo j hj1]
        exact hdv1.el j (by omega)
      · by_cases hj2 : j = pos
        · subst hj2
          simp only [Nat.lt_irrefl, ↓reduceIte]
          exact hslot
        · simp only [hj1, hj2, ↓reduceIte]
          rw [hkeep j hj2 (by omega), hhi' j (by omega) (by omega)]
          exact hdv1.el (j - 1) (by omega)
    ok_split w181_ok with c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
    walk_open hp w181 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
    · obtain ⟨hM3, hdv3⟩ := key st3 hm3
      have hl : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 56) (st2.data.regs.get64 .rbp))
        (E2.load 0 24 8)) = true := hc3.1
      rw [Bool.not_eq_true', hbp, pA_succ, l24] at hl
      have hne : i + 1 ≠ phN m p := fun e => by rw [e, (ceq _ _).mpr rfl] at hl; exact absurd hl (by decide)
      refine .done _ ⟨c, q, .inl ⟨hpc3, hA.lt, by omega, (reg_of hm3 c3).trans (eval_ptr rfl 16), ?_, ?_,
        (reg_of hm3 c5).trans l152, (keepR hm3 c1 (by simp)).trans h12, (keepR hm3 c1 (by simp)).trans hbx,
        (reg_of hm3 c6).trans (eval_ptr rfl 36), hM3, hdv3⟩⟩
      · rw [reg_of hm3 c2]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 56) (st2.data.regs.get64 .rbp) = _
        rw [hbp, pA_succ]
      · rw [reg_of hm3 c4]
        show BinOp.apply .add .W64 (st2.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
        rw [h15', addN, hL]
    · obtain ⟨hM3, hdv3⟩ := key st3 hm3
      have hl : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 56) (st2.data.regs.get64 .rbp))
        (E2.load 0 24 8)) = false := hc3.1
      rw [Bool.not_eq_false', hbp, pA_succ, l24, ceq, pA, pA, ptr_step_eq (by omega) (by omega) (by omega)] at hl
      have hD : dIdx m p = dlI m p (i + 1) := by
        show distinctOf (pkey m p) (phN m p) = _
        rw [show phN m p = i + 1 by omega]
      have hdN : dN m p = (dlI m p (i + 1)).length := by rw [dN, hD]
      refine .done _ ⟨c, q, .inr ⟨hpc3, hA.lt, (reg_of hm3 c3).trans (eval_ptr rfl 16), ?_,
        (reg_of hm3 c5).trans l152, (keepR hm3 c1 (by simp)).trans h12, (keepR hm3 c1 (by simp)).trans hbx,
        (reg_of hm3 c6).trans (eval_ptr rfl 36), ?_, by rw [hD]; exact hdv3⟩⟩
      · rw [reg_of hm3 c4]
        show BinOp.apply .add .W64 (st2.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
        rw [h15', addN, hdN, hL]
      · refine Mid.sub hM3 fun x hx => ?_
        simp only [wsZ, ws131, hdN, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with hx | hx
        · exact .inl hx
        · exact .inr (.inl hx)

end

end

end X86.Pilot.ToBytes
