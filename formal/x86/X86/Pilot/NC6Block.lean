module

public import X86.Pilot.NC6Kit

/-!
# `New_call_6`: a block's range

`w51` from block `b`'s head: the accumulator zeroed (24 to 88), `block(b, n, blocks)` (`blockStep`) to directive 60.
-/

namespace X86.Pilot.NC6Model

open X86.Sym X86.Cfg X86.Code.F.New_call_2f8a699f X86.Pilot.NC6Walks

@[expose] public section

/-- `block`'s products, not wrapping, as numbers. -/
theorem blk_eq {x y : BitVec 64} {b : Nat} (h : x.toNat * b < 2 ^ 64) :
    x * BitVec.ofNat 64 b / y = BitVec.ofNat 64 (x.toNat * b / y.toNat) := by
  have hb : b < 2 ^ 64 ∨ x.toNat = 0 := by
    rcases Nat.eq_zero_or_pos x.toNat with h0 | h0
    · exact .inr h0
    · exact .inl (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left b h0) h)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rcases hb with hb | hb
  · rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h)]
  · simp [hb]

theorem ofNat_succ (b : Nat) : BitVec.ofNat 64 b + 1 = BitVec.ofNat 64 (b + 1) := by
  rw [BitVec.ofNat_add]
  rfl

section
variable [XHostV] {P : PV}

/-- **Block `b`'s range**: from its head through `block` to directive 60. -/
theorem blockStep {k : Nat} (hp : Placed code k) (hbl : Spec (Labels.label blockL) Block.Pre Block.Post)
    {m : MachineData} (hpre : Pre P m) {b : Nat} (st : MachineState) (hH : H51 k P m b st) :
    Eventually (stepX) (A60 k P m b) st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hB := hH.bs
  have hk := hB.cf.kept
  have hbe : b ≤ eOf m := Nat.le_of_lt hH.lt
  obtain ⟨fm, fn⟩ := frame_ok hpre hk
  have hmN := hpre.nC.map.of_kept hk
  have hmK := hpre.bC.map.of_kept hk
  have a1 := hpre.nC.k
  have a2 := hpre.bC.k
  have a3 := hpre.nb
  unfold Apart at a1 a2
  let E := Env.ofMachine st.data [(B m, 312), (nP m, 8), (bP m, 8)] (fun _ => 0) (Host.addrOf (k + 60)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fm, fn⟩, ⟨hmN, hpre.nC.nw⟩, ⟨hmK, hpre.bC.nw⟩, trivial⟩ (by
    refine List.Pairwise.cons ?_ (List.pairwise_pair.mpr a3)
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> (dsimp only; unfold Apart; omega))
  have hm : Match E S51 st.data := by
    have h0 : Match E (init [312, 8, 8] [(.r12, .ptr 0 56), (.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rg.r12.trans (eval_ptr rfl 56).symm,
        hB.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := nP m) (n := 8) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
      exact hH.rg.r13
    · rw [Env.base_eq (b := bP m) (n := 8) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
      exact hH.rg.rbp
  ok_split w51_ok with k0 dx0 si0 di0 sp0 r120 ra0 z80 z72 z64 z56 z48 z40 z32 z24 ww0 rg0
  refine walk_then hp w51 hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 := stackW hpre hm1 hwf ww0 rfl (by decide)
  have hcf1 : CallFrame m (B m) (ws m) st1.data :=
    CallFrame.walk1 hB.cf hm1 hwf ww0 (r := 0) rfl (by simp [wordsAvoid, ws]) (by decide)
  have hsp1 : rspOf st1.data = B m := (hm1.regs .rsp _ sp0).trans (ptr0 rfl)
  have hsi : st1.data.regs.get64 .rsi = word m.dmem (nP m) := by
    rw [hm1.regs .rsi _ si0, show (Sym.load 1 0 8).eval E = E.load 1 0 8 from rfl, load_eq (r := 1) rfl hmN
      (by decide), BitVec.add_zero]
    have h := hpre.nC.word hpre hB.fr (o := 0) (by decide)
    rwa [BitVec.add_zero] at h
  have hdx : st1.data.regs.get64 .rdx = word m.dmem (bP m) := by
    rw [hm1.regs .rdx _ dx0, show (Sym.load 2 0 8).eval E = E.load 2 0 8 from rfl, load_eq (r := 2) rfl hmK
      (by decide), BitVec.add_zero]
    have h := hpre.bC.word hpre hB.fr (o := 0) (by decide)
    rwa [BitVec.add_zero] at h
  have hdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 b := (hm1.regs .rdi _ di0).trans hH.rg.r14
  have hP : Block.Pre st1.data := by
    refine ⟨by rw [hdx]; exact fun h => hpre.bk (by unfold bN; rw [h]; rfl), ?_, ?_⟩
    · rw [hsp1]; exact fun i hi => hk1 _ (fm i (by omega))
    · rw [hsp1]; unfold NoWrap at fn ⊢; omega
  refine CallFrame.step hcf1 hpc1 hbl hP (X := fun _ => False) (fun d' hq => ⟨fun q _ => by rw [hq.2.2.1],
    hq.2.2.2⟩) (fun _ _ _ _ h => h) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx2, hd2, hsv2⟩ := hq
  have hov : nN m * (b + 1) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (show b + 1 ≤ eOf m from hH.lt)) hpre.ov
  have hov0 : nN m * b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ b)) hov
  have hW : ∀ o, o + 8 ≤ 312 → word st2.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym w51.S0.mem 0 o 8).eval E := fun o ho => by
    rw [hd2]; exact hm1.word hwf (r := 0) (sz := 312) (by rw [rg0]; rfl) rfl ho
  refine ⟨hpc2, hH.ge, hH.lt, ⟨hcf2, ?_, ?_, rsp_back (o := 0) (by rw [hsp1, BitVec.add_zero]) hsp2⟩,
    ⟨(hcs2 .r12 rfl).trans ((hm1.regs .r12 _ r120).trans (eval_ptr rfl 56)),
      (hcs2 .r13 rfl).trans ((reg_all hm1 k0 (q := .r13) (by simp)).trans hH.rg.r13),
      (hcs2 .rbp rfl).trans ((reg_all hm1 k0 (q := .rbp) (by simp)).trans hH.rg.rbp),
      (hcs2 .r14 rfl).trans ((reg_all hm1 k0 (q := .r14) (by simp)).trans hH.rg.r14),
      (hcs2 .rbx rfl).trans ((reg_all hm1 k0 (q := .rbx) (by simp)).trans hH.rg.rbx),
      (hcs2 .r15 rfl).trans ((reg_all hm1 k0 (q := .r15) (by simp)).trans hH.rg.r15)⟩, ?_, ?_, ?_⟩
  · rw [hd2]; exact hB.done.keepK hpre hbe (lo_mono m hbe) hf1
  · rw [hd2]; exact fr_keepK hB.fr hf1
  · rw [hax, hsi, hdi, hdx, blk_eq hov0]; rfl
  · rw [hdx2, hsi, hdi, hdx, ofNat_succ, blk_eq hov]; rfl
  · intro o ho
    simp only [zs, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hW 24 (by decide), z24]; rfl
    · rw [hW 32 (by decide), z32]; rfl
    · rw [hW 40 (by decide), z40]; rfl
    · rw [hW 48 (by decide), z48]; rfl
    · rw [hW 56 (by decide), z56]; rfl
    · rw [hW 64 (by decide), z64]; rfl
    · rw [hW 72 (by decide), z72]; rfl
    · rw [hW 80 (by decide), z80]; rfl

end

end

end X86.Pilot.NC6Model
