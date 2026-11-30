module

public import X86.Pilot.ToBytesQKit2
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: the queries' count and positions

`s251`: from `A251`, `w251` saves the zeros, `distinct`'s count, pointer and end, and appends the queries' count as a
`u32` (`spec_extend`, `distinct` kept by `qdv_ext`); `w265` enters the positions' loop (`A266 0`). `idx`: `w266`
converts path `i`'s position to a `u32` (the trap excluded by `PathOk.idx`) and appends it; `w281` moves to the next
path (`A266 (i + 1)`) or past the last (`A284`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **The queries' count.** -/
theorem s251 {k : Nat} (hp : Placed code k)
    (hse : Spec (Labels.label X86.Code.F.Spec_extend_3.sym) SpecExtend.Pre SpecExtend.PostLv) {m : MachineData}
    (hpre : Pre m) (p : Nat) (c q : BitVec 64) (st : MachineState) (hA : A251 k m p c q st) :
    Eventually (stepX) (A266 k m p c q 0) st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  have hph := hpre.phase p hA.lt
  have hN := hph.le
  let E := Env.ofMachine st.data [(B G m, 288)] (fun _ => 0) (Host.addrOf (k + 265)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hm : Match E S251 st.data := by match_with using [S251] [hA.rsp, hA.regs.r13, hA.regs.r14] [hal]
  have w104 : word st.data.dmem (fa m 104) = BitVec.ofNat 64 (phN m p) :=
    hM.cf.word_at (o := 104) (v := BitVec.ofNat 64 (phN m p)) (by simp [ws223, wsZ])
  have l104 : E.load 0 104 8 = BitVec.ofNat 64 (phN m p) := by
    rw [load_eq (r := 0) rfl fM (by decide)]
    exact w104
  ok_split w251_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 ww rg
  walk_open hp w251 hwf hA.ip hm [] [] as st1 hm1 hc1 hpc1
  have hM1 := Mid.walk0 hwin hM hm1 hwf ww rfl rfl rfl
  have hdv1 := qdv_walk0 hwin hM hm1 hwf ww rfl rfl hA.dv
  have hW1 : ∀ o, o + 8 ≤ 288 → word st1.data.dmem (fa m o) = (loadSym w251.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 288) (by rw [rg]; rfl) rfl ho
  have hM1' : Mid G (ws266 m p c q) m (bs0 m p) st1.data := by
    refine Mid.sub (Mid.add (Mid.add (Mid.add (Mid.add hM1 (o := 72) (v := BitVec.ofNat 64 (zerosOf m p)) ?_)
      (o := 88) (v := BitVec.ofNat 64 (dN m p)) ?_) (o := 80) (v := q) ?_)
      (o := 112) (v := q + BitVec.ofNat 64 (8 * dN m p)) ?_) ?_
    · rw [hW1 72 (by decide), a14]
      exact hA.r11
    · rw [hW1 88 (by decide), a13]
      exact hA.regs.r9
    · rw [hW1 80 (by decide), a12]
      exact hA.regs.r10
    · rw [hW1 112 (by decide), a11]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r10) (BinOp.apply .mul .W64 (st.data.regs.get64 .r9)
        (BitVec.ofNat 64 8)) = _
      rw [hA.regs.r10, hA.regs.r9, mulN, Nat.mul_comm]
      simp only [BinOp.apply, low_W64, ext_W64]
    · intro x hx
      simpa only [ws266, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hx
  obtain ⟨tM, tN, tW, tV, tG⟩ := fsrc hwin (o := 32) (l := 4) (by decide) (by decide) (by decide)
  have hb : bytesOf st1.data.dmem (fa m 32) 4 = u32le (phN m p) := by
    have hr0 : E.regions[0]? = some (B G m, 288) := rfl
    rw [hm1.bytesOf hwf (r := 0) (o := 32) (n := 4) hr0 (by decide)]
    have hbt : ∀ t < 4, memByteD E w251.S0.mem 0 (B G m) (32 + t) =
        byteOf ((loadSym w251.S0.mem 0 32 4).eval E) t := fun t ht =>
      (hm1.byteOf_loadSym hwf (r := 0) (o := 32) (n := 4) hr0 (by decide) (by decide) ht).symm
    rw [List.map_congr_left fun t htm => hbt t (List.mem_range.mp htm), a10]
    show (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (E.load 0 104 8))) = _
    rw [l104, u32le_bytes (by rw [BitVec.toNat_ofNat]; omega_only [hN]), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega_only [hN])]
  have hlen : (bs0 m p).length + 4 < 2 ^ 62 := by
    have := qtot hpre hA.lt
    omega_only [this]
  have hsp : rspOf st1.data = B G m + BitVec.ofNat 64 8 := (reg_of hm1 a6).trans (eval_ptr rfl 8)
  have hdi : reg st1.data .rdi = V G m := (reg_of hm1 a5).trans (eval_ptr rfl 120)
  refine Sd.extCallLv (src := fa m 32) (n := 4) hwin (WsOk.of_check rfl) hse hpc1 hM1' hsp hdi
    ((reg_of hm1 a4).trans (eval_ptr rfl 32)) ((reg_of hm1 a3).trans ((eval_ptr rfl 36).trans (add_ofNat_add _ 32 4)))
    (by decide) tM tN tW tV tG hlen fun st2 hpc2 hsp2 hM2 hcs2 hP2 => ?_
  rw [hb] at hM2
  have hdv2 := qdv_ext hwin hM1' hsp hdi hP2 hM2.vec (by rw [List.length_append, qu32_len]; omega) hdv1
  have e0 : bs0 m p ++ u32le (phN m p) = b266 m p 0 := by
    simp only [b266, idxBytes, List.range_zero, List.flatMap_nil, List.append_nil]
  rw [e0] at hM2
  have rbx : st2.data.regs.get64 .rbx = phP m p := (hcs2 .rbx rfl).trans ((keepR hm1 a1 (by simp)).trans hA.regs.rbx)
  have r12 : st2.data.regs.get64 .r12 = BitVec.ofNat 64 (56 * phN m p) :=
    (hcs2 .r12 rfl).trans ((keepR hm1 a1 (by simp)).trans hA.regs.r12)
  have rbp : st2.data.regs.get64 .rbp = 513 := (hcs2 .rbp rfl).trans ((keepR hm1 a1 (by simp)).trans hA.regs.rbp)
  have r13 : st2.data.regs.get64 .r13 = fa m 32 := (hcs2 .r13 rfl).trans ((reg_of hm1 a7).trans (eval_ptr rfl 32))
  have r14 : st2.data.regs.get64 .r14 = fa m 120 := (hcs2 .r14 rfl).trans ((reg_of hm1 a8).trans (eval_ptr rfl 120))
  have hk2 := hM2.cf.kept
  obtain ⟨gM, gN, -⟩ := frameT hwin hk2
  let E2 := Env.ofMachine st2.data [(B G m, 288)] (fun _ => 0) 0
  have hwf2 : E2.WF := by env_with [⟨gM, gN⟩] []
  have hm2 : Match E2 S265 st2.data := by match_with using [S265] [hsp2, r13, r14] [hal]
  ok_split w265_ok with b1 b2 b3 b4 b5 b6 b7
  walk_open hp w265 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
  have hww : writesWithin w265.S0 [] = true := by simp only [writesWithin, b6, List.all_nil]
  have hd : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 b6
  exact .done _ ⟨hpc3, hA.lt, hph.pos, (reg_of hm3 b2).trans (eval_ptr rfl 16), reg_of hm3 b5,
    (keepR hm3 b1 (by simp)).trans r12, (keepR hm3 b1 (by simp)).trans rbx,
    (reg_of hm3 b3).trans (eval_ptr rfl 32), (reg_of hm3 b4).trans (eval_ptr rfl 120),
    (keepR hm3 b1 (by simp)).trans rbp, Mid.walk0 hwin hM2 hm3 hwf2 hww rfl rfl rfl, hd ▸ hdv2⟩

/-- **A query's position.** -/
theorem idx {k : Nat} (hp : Placed code k)
    (hse : Spec (Labels.label X86.Code.F.Spec_extend_3.sym) SpecExtend.Pre SpecExtend.PostLv) {m : MachineData}
    (hpre : Pre m) (p : Nat) (c q : BitVec 64) (i : Nat) (st : MachineState) (hA : A266 k m p c q i st) :
    Eventually (stepX) (fun st' => A266 k m p c q (i + 1) st' ∨ A284 k m p c q st') st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  have hph := hpre.phase p hA.lt
  have hN := hph.le
  have hi := hA.hi
  have hP := hph.paths i hi
  have h1 := hP.src
  obtain ⟨a1, -, -⟩ := h1.frame hwin (by decide)
  unfold Apart at a1
  let E := Env.ofMachine st.data [(B G m, 288), (pA m p i, 56)] (fun _ => 0) (Host.addrOf (k + 281)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨h1.map.of_kept hk, h1.nw⟩] [a1]
  have hm : Match E S266 st.data := by
    match_with using [S266] [hA.rsp, hA.r13, hA.r14] [hal]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .r15) = _
    rw [hA.rbx, hA.r15, Env.base_eq (b := pA m p i) (n := 56) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  have q48 : (Sym.load 1 48 8).eval E = idxW m p i := by
    show E.load 1 48 8 = _
    rw [load_eq (r := 1) rfl (h1.map.of_kept hk) (by decide), h1.word hwin hM (by decide)]
    rfl
  have hx : (idxW m p i).toNat < 2 ^ 32 := hP.idx
  have hcv := qcvtR_ok (E := E) (s := .load 1 48 8) (r := .rbp) (by rw [q48]; exact hx)
  ok_split w266_ok with a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 ww rg
  walk_open hp w266 hwf hA.ip hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h : (SBool.cmp .eq .W8 (cvtR (.load 1 48 8) .rbp) (.lit 1)).eval E = true := hc1.1
    simp only [SBool.eval, Sym.eval] at h
    rw [hcv.1] at h
    exact absurd h (by decide)
  have hM1 := Mid.walk0 hwin hM hm1 hwf ww rfl rfl rfl
  have hdv1 := qdv_walk0 hwin hM hm1 hwf ww rfl rfl hA.dv
  obtain ⟨tM, tN, tW, tV, tG⟩ := fsrc hwin (o := 32) (l := 4) (by decide) (by decide) (by decide)
  have hb : bytesOf st1.data.dmem (fa m 32) 4 = u32le (pkey m p i) := by
    have hr0 : E.regions[0]? = some (B G m, 288) := rfl
    rw [hm1.bytesOf hwf (r := 0) (o := 32) (n := 4) hr0 (by decide)]
    have hbt : ∀ t < 4, memByteD E w266.S1.mem 0 (B G m) (32 + t) =
        byteOf ((loadSym w266.S1.mem 0 32 4).eval E) t := fun t ht =>
      (hm1.byteOf_loadSym hwf (r := 0) (o := 32) (n := 4) hr0 (by decide) (by decide) ht).symm
    rw [List.map_congr_left fun t htm => hbt t (List.mem_range.mp htm), b10]
    show (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (BinOp.apply .shr .W64
      ((cvtR (.load 1 48 8) .rbp).eval E) (BitVec.ofNat 64 32)))) = _
    rw [hcv.2, q48, u32le_bytes hx]
    rfl
  have hlen : (b266 m p i).length + 4 < 2 ^ 62 := by
    have := qtot hpre hA.lt
    rw [qb266_len]
    omega_only [this, hi]
  have hsp : rspOf st1.data = B G m + BitVec.ofNat 64 8 := (reg_of hm1 b6).trans (eval_ptr rfl 8)
  have hdi : reg st1.data .rdi = V G m := (reg_of hm1 b5).trans (eval_ptr rfl 120)
  refine Sd.extCallLv (src := fa m 32) (n := 4) hwin (WsOk.of_check rfl) hse hpc1 hM1 hsp hdi
    ((reg_of hm1 b4).trans (eval_ptr rfl 32)) ((reg_of hm1 b3).trans ((eval_ptr rfl 36).trans (add_ofNat_add _ 32 4)))
    (by decide) tM tN tW tV tG hlen fun st2 hpc2 hsp2 hM2 hcs2 hP2 => ?_
  rw [hb, ← qb266_succ] at hM2
  have hdv2 := qdv_ext hwin hM1 hsp hdi hP2 hM2.vec (by rw [qb266_len]; omega) hdv1
  have r15 : st2.data.regs.get64 .r15 = BitVec.ofNat 64 (56 * i) :=
    (hcs2 .r15 rfl).trans ((keepR hm1 b1 (by simp)).trans hA.r15)
  have rbx : st2.data.regs.get64 .rbx = phP m p := (hcs2 .rbx rfl).trans ((keepR hm1 b1 (by simp)).trans hA.rbx)
  have r12 : st2.data.regs.get64 .r12 = BitVec.ofNat 64 (56 * phN m p) :=
    (hcs2 .r12 rfl).trans ((keepR hm1 b1 (by simp)).trans hA.r12)
  have rbp : st2.data.regs.get64 .rbp = 513 := (hcs2 .rbp rfl).trans ((keepR hm1 b1 (by simp)).trans hA.rbp)
  have r13 : st2.data.regs.get64 .r13 = fa m 32 := (hcs2 .r13 rfl).trans ((reg_of hm1 b7).trans (eval_ptr rfl 32))
  have r14 : st2.data.regs.get64 .r14 = fa m 120 := (hcs2 .r14 rfl).trans ((reg_of hm1 b8).trans (eval_ptr rfl 120))
  have hk2 := hM2.cf.kept
  obtain ⟨gM, gN, -⟩ := frameT hwin hk2
  let E2 := Env.ofMachine st2.data [(B G m, 288)] (fun _ => 0) 0
  have hwf2 : E2.WF := by env_with [⟨gM, gN⟩] []
  have hm2 : Match E2 S281 st2.data := by match_with using [S281] [hsp2, r13, r14] [hal]
  ok_split w281_ok with c1 c2 c3 c4 c5 c6 c7
  walk_open hp w281 hwf2 hpc2 hm2 [r12, r15] [hi, hN] as st3 hm3 hc3 hpc3
  · -- the next path
    have hi1 : i + 1 < phN m p := by leaf_only hc3 [r12, r15] [hi, hN]
    have hww : writesWithin w281.S0 [] = true := by simp only [writesWithin, c6, List.all_nil]
    have hd : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 c6
    refine .done _ (.inl ⟨hpc3, hA.lt, hi1, (reg_of hm3 c2).trans (eval_ptr rfl 16), ?_,
      (keepR hm3 c1 (by simp)).trans r12, (keepR hm3 c1 (by simp)).trans rbx,
      (reg_of hm3 c3).trans (eval_ptr rfl 32), (reg_of hm3 c4).trans (eval_ptr rfl 120),
      (keepR hm3 c1 (by simp)).trans rbp, Mid.walk0 hwin hM2 hm3 hwf2 hww rfl rfl rfl, hd ▸ hdv2⟩)
    rw [reg_of hm3 c5]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 56) (st2.data.regs.get64 .r15) = _
    rw [r15, addN]
    congr 1
    omega
  · -- past the last path
    have hi1 : i + 1 = phN m p := by leaf_only hc3 [r12, r15] [hi, hN]
    have hww : writesWithin w281.S0 [] = true := by simp only [writesWithin, c6, List.all_nil]
    have hd : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 c6
    have e : b266 m p (i + 1) = b266 m p (phN m p) := by rw [hi1]
    refine .done _ (.inr ⟨hpc3, hA.lt, (reg_of hm3 c2).trans (eval_ptr rfl 16),
      (reg_of hm3 c3).trans (eval_ptr rfl 32), (reg_of hm3 c4).trans (eval_ptr rfl 120),
      (keepR hm3 c1 (by simp)).trans rbp, ?_, hd ▸ hdv2⟩)
    rw [← e]
    exact Mid.walk0 hwin hM2 hm3 hwf2 hww rfl rfl rfl

end

end

end X86.Pilot.ToBytes
