module

public import X86.Pilot.EqSumsLib
public meta import X86.Code.F.Multilinear_eq_sums
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: `blocks` and the slots' block

`s66Ok`: walk `w66` (`n_tasks`, the columns' slice, `blocks` stored; `rows ≤ hi.len()`, so the skip of `malloc` is
refuted) to 81. `s81Ok`: walk `w81` and `malloc(24 blocks)`. `s84Ok`: walk `w84` (the null trap refuted, the slots'
capacity stored) to 88.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums

@[expose] public section

/-! ## Numbers -/

theorem minLit (x : BitVec 64) {c : Nat} (hc : c < 2 ^ 64) :
    (if CmpOp.apply .ult .W64 x (BitVec.ofNat 64 c) = true then x else BitVec.ofNat 64 c) = n64 (min x.toNat c) := by
  rw [ultN]
  apply BitVec.eq_of_toNat_eq
  have hc' : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hc
  rw [hc']
  by_cases h : x.toNat < c
  · simp only [h, decide_true, ite_true, n64, BitVec.toNat_ofNat]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, n64, BitVec.toNat_ofNat]
    omega

theorem mulN (a b : Nat) : BinOp.apply .mul .W64 (n64 a) (n64 b) = n64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64, n64]
  rw [BitVec.ofNat_mul]

theorem addN (a b : Nat) : BinOp.apply .add .W64 (n64 a) (n64 b) = n64 (a + b) := by
  simp only [BinOp.apply, low_W64, ext_W64, n64]
  rw [BitVec.ofNat_add]

theorem truncN {a : Nat} (h : a < 2 ^ 32) : UnOp.apply .trunc .W32 (n64 a) = n64 a := by
  simp only [UnOp.apply]
  apply BitVec.eq_of_toNat_eq
  simp only [ext, low, n64, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]

theorem nT_lt (m : MachineData) (h : nOf m ≤ 58) : nT m < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.pow_lt_pow_right (by decide) (by unfold nh lb; omega))

theorem bk_le (m : MachineData) : bk m ≤ 128 := by unfold bk; omega

theorem bk_pos (m : MachineData) : 1 ≤ bk m := by
  unfold bk
  have := nT_pos m
  omega

section
variable [XHost] [AllocModel]

omit [XHost] in
/-- `lo` and `hi` through a call that allocates `p`. -/
theorem Tabs.keepNew {m : MachineData} {D : Nat} (hs : Stk (fr D) m) {d d' : DataMem} {lo hi p : BitVec 64}
    {n : Nat} (ht : Tabs m d lo hi) (hF : Fresh d d' p n) (hn : 0 < n)
    (hf : SameOutside d d' (fun q => InRange p n q ∨ Lw D m q ∨ InRange base size q)) (hk : Kept d d')
    (hl : ∀ q, q ≠ p → live d' q = live d q) : Tabs m d' lo hi := by
  have hpos : ∀ j, 0 < 16 * 2 ^ j := fun j => by have := Nat.two_pow_pos j; omega
  have ne : ∀ {q : BitVec 64} {k : Nat}, Bk m d q k → 0 < k → q ≠ p := fun {q k} hq hk0 e => by
    have h1 := hq.fresh.2.2.1 0 hk0
    have h2 := hF.2.1 0 hn
    rw [BitVec.add_zero] at h1 h2
    rw [e, h2] at h1
    exact absurd h1 (by decide)
  have nx : ∀ {q : BitVec 64} {k : Nat}, Bk m d q k → ∀ i < k, ¬(InRange p n (q + BitVec.ofNat 64 i) ∨
      Lw D m (q + BitVec.ofNat 64 i) ∨ InRange base size (q + BitVec.ofNat 64 i)) := fun {q k} hq i hi h => by
    rcases h with h | h
    · have e := EqTab.fresh_none hF h
      have := hq.fresh.2.2.1 i hi
      rw [e] at this
      exact absurd this (by decide)
    · exact hq.notCh hs hi (h.elim .inl (.inr ∘ .inl))
  exact ⟨ht.lB.keep hk (hl lo (ne ht.lB (hpos _))), ht.hB.keep hk (hl hi (ne ht.hB (hpos _))), ht.lh,
    tbl_keep hf (fun i hi' => nx ht.lB i hi') ht.lT, tbl_keep hf (fun i hi' => nx ht.hB i hi') ht.hT⟩

omit [XHost] in
/-- The slots' block through a change in the stack below the return address. -/
theorem Ab.keepW {m : MachineData} {d d' : DataMem} {lo hi a : BitVec 64} (h : Ab m d lo hi a)
    (hk : Kept d d') (hl : ∀ q, live d' q = live d q) : Ab m d' lo hi a :=
  ⟨h.blk.keep hk (hl a), h.apLo, h.apHi⟩

/-- **`blocks`**: walk `w66` to 81. -/
theorem s66Ok {D k : Nat} (hp : Placed code k) : S66 D k := by
  intro m hpre lo hi st hA
  have hs := hpre.stk
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have hBm := frameM hs hA.fm.cf.kept
  have hal := hpre.al
  have e := fr_eq D
  have hn58 := hpre.n58
  let E := Env.ofMachine st.data [(B m, 336)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [hBm] [hB, hW, hsp, hr8, e]
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 16 := hA.rsp
  have hm : Match E EqSumsWalks.S66 st.data := by match_with using [EqSumsWalks.S66] [hrsp] [hB, hal, hsp, e]
  have hrl := rows_le m
  have hrp := rows_pos m
  have hpw : 2 ^ nh m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by unfold nh lb; omega)
  have hbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (rows m) := hA.rbx
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (2 ^ nh m) := hA.r12
  have hax : st.data.regs.get64 .rax = n64 (nT m) := hA.rax
  have hbk := bk_le m
  have hnt := nT_lt m hn58
  have hbkS : bkS.eval E = n64 (bk m) := by
    show (if CmpOp.apply .ult .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 128) = true then st.data.regs.get64 .rax
      else BitVec.ofNat 64 128) = _
    rw [minLit _ (by decide), hax]
    unfold n64 bk
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnt]
  have hb8 : b8S.eval E = n64 (8 * bk m) := by
    show UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (bkS.eval E) (n64 8)) = _
    rw [hbkS, mulN, truncN (by omega), Nat.mul_comm]
  ok_split w66_ok with hk0 hax0 hsp0 h130 hl96 hl88 hl80 hl72 hww hrg hk1 hax1 hsp1 h131 h151 hl40 hl96' hl88' hl80'
    hl72' hww1 hrg1
  ok_split w66_r14 with h14 hsy
  walk_open hp w66 hwf hA.pc hm [hbx, h12] [hrl, hrp, hpw] as st1 hm1 hc1 hpc1
  · have hfm1 := fm_walk hs hA.fm hm1 hwf hww rfl (by simp [wordsAvoid, ws]) (by decide) (by decide)
    obtain ⟨hf1, hlv1⟩ := walk_fr hs hm1 hwf hww rfl (by decide) (by decide)
    have hW1 : WordsAt st1.data.dmem (B m) (L0 m ++ L28 m lo hi) :=
      WordsAt.walk1 hA.w hm1 hwf hww (r := 0) (sz := 336) rfl (by simp [wordsAvoid, L0, L28]) (by decide)
    have hw : ∀ o (v : Sym), (o, v) ∈ [(72, Sym.reg .rax), (80, .reg .r15), (88, .reg .r14), (96, bkS)] →
        word st1.data.dmem (B m + BitVec.ofNat 64 o) = v.eval E :=
      fun o v h' => words_walk hm1 hwf (r := 0) (sz' := 336) (by rw [hrg]; rfl) rfl hsy (o, _)
        (List.mem_map.mpr ⟨_, h', rfl⟩)
    have hL66 : WordsAt st1.data.dmem (B m) (L66 m) := by
      intro p hp'
      simp only [L66, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      · exact (hw 72 (.reg .rax) (by simp)).trans hax
      · exact (hw 80 (.reg .r15) (by simp)).trans hA.r15
      · exact (hw 88 (.reg .r14) (by simp)).trans hA.r14
      · exact (hw 96 bkS (by simp)).trans hbkS
    refine .done _ ⟨hpc1, (reg_of hm1 hsp0).trans (eval_ptr rfl 16), hfm1, WordsAt.append hW1 hL66,
      (reg_all hm1 hk0 (q := .rbx) (by simp)).trans hA.rbx, (reg_all hm1 hk0 (q := .r12) (by simp)).trans hA.r12,
      (reg_of hm1 h130).trans hbkS, (reg_of hm1 h14).trans ?_, hA.tabs.keepW hs hf1 (hm1.kept hwf) hlv1⟩
    show BinOp.apply .add .W64 (b8S.eval E) (BinOp.apply .mul .W64 (b8S.eval E) (n64 2)) = _
    rw [hb8, mulN, addN]
    congr 1
    omega
  · exfalso
    have h : (CmpOp.apply .ult .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .r12) ||
      CmpOp.apply .eq .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .r12)) = false := hc1.1
    rw [hbx, h12, ultN] at h
    simp only [CmpOp.apply, low_W64, BitVec.toNat_ofNat, Bool.or_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne] at h
    rw [Nat.mod_eq_of_lt (by omega : rows m < 2 ^ 64), Nat.mod_eq_of_lt hpw] at h
    exact h.2 (by rw [show rows m = 2 ^ nh m by omega])

end

end

end X86.Pilot.EqSums
