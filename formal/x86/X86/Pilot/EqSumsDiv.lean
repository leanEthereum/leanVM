module

public import X86.Pilot.EqSumsEntry
public meta import X86.Code.F.Multilinear_eq_sums_30834eaa
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: `rows`, the closure, `n_tasks`

`s28Ok`: walk `w28` (both tables' headers copied, `rows`, the fold closure) to a `DIV` (64 bits at 60, 32 at 65; the
zero divisor's trap refuted, `rows ≥ 1`), then past it (`ADiv`, `n_tasks = hi.len() / rows`). `s61Ok`: the 64-bit
path's jump to 66.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums_30834eaa

@[expose] public section

/-! ## Numbers -/

theorem pow_lb_nh (m : MachineData) (h : nOf m ≤ 58) : 2 ^ lb m * 2 ^ nh m ≤ 2 ^ 58 := by
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold nh lb; omega)

theorem rows_pos (m : MachineData) : 1 ≤ rows m := by
  unfold rows
  split
  · exact Nat.one_le_two_pow
  · exact Nat.le_refl _

theorem rows_le (m : MachineData) : rows m ≤ 2 ^ nh m := by
  unfold rows
  split
  · exact Nat.le_refl _
  · exact Nat.one_le_two_pow

theorem nT_pos (m : MachineData) : 1 ≤ nT m := by
  unfold nT
  exact (Nat.le_div_iff_mul_le (by have := rows_pos m; omega)).mpr (by have := rows_le m; omega)

/-- `rows` as the binary computes it. -/
theorem rows_eval [Labels] {E : Env} {m : MachineData} (h : nOf m ≤ 58) (h120 : E.load 0 120 8 = n64 (2 ^ lb m))
    (h144 : E.load 0 144 8 = n64 (2 ^ nh m)) : rowsS.eval E = n64 (rows m) := by
  have hp := pow_lb_nh m h
  have h1 : 2 ^ lb m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by unfold lb; omega)
  have h2 : 2 ^ nh m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by unfold nh lb; omega)
  show (if CmpOp.apply .ult .W64 (BinOp.apply .mul .W64 (E.load 0 120 8) (E.load 0 144 8)) (BitVec.ofNat 64 8192)
    then E.load 0 144 8 else BitVec.ofNat 64 1) = _
  have hm : BinOp.apply .mul .W64 (n64 (2 ^ lb m)) (n64 (2 ^ nh m)) = n64 (2 ^ lb m * 2 ^ nh m) := by
    simp only [BinOp.apply, low_W64, ext_W64, n64]
    rw [BitVec.ofNat_mul]
  rw [h120, h144, hm, ultN]
  unfold rows
  simp only [n64, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 2 ^ lb m * 2 ^ nh m < 2 ^ 64), Nat.mul_comm]
  by_cases hc : 2 ^ nh m * 2 ^ lb m < 8192
  · simp only [show 8192 % 2 ^ 64 = 8192 from rfl, hc, decide_true, ite_true]
  · simp only [show 8192 % 2 ^ 64 = 8192 from rfl, hc, decide_false, Bool.false_eq_true, ite_false]

theorem udiv64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BinOp.apply .udiv .W64 (n64 a) (n64 b) = n64 (a / b) := by
  simp only [BinOp.apply, low_W64, ext_W64, n64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem udiv32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BinOp.apply .udiv .W32 (UnOp.apply .trunc .W32 (n64 a)) (n64 b) = n64 (a / b) := by
  simp only [BinOp.apply, UnOp.apply, low_ext]
  apply BitVec.eq_of_toNat_eq
  simp only [ext, low, n64, BitVec.toNat_setWidth, BitVec.toNat_udiv, BitVec.toNat_ofNat, Width.bits]
  have : a / b < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt hb]

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- `lo` and `hi` through a change in the stack below the return address, data memory and the registry kept. -/
theorem Tabs.keepW {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {d d' : DataMem} {lo hi : BitVec 64}
    (ht : Tabs m d lo hi) (hf : SameOutside d d' (InRange (W (fr D) m) (stack + fr D))) (hk : Kept d d')
    (hl : ∀ q, live d' q = live d q) : Tabs m d' lo hi :=
  ⟨ht.lB.keep hk (hl lo), ht.hB.keep hk (hl hi), ht.lh, tbl_keep hf (fun _ hi' => ht.lB.notW hs hi') ht.lT,
    tbl_keep hf (fun _ hi' => ht.hB.notW hs hi') ht.hT⟩

/-- **Past a `DIV`**, from `A28` through the walk to it and the division: `ADiv`. -/
theorem toADiv {D k i : Nat} {m : MachineData} (hpre : Pre D m) {lo hi : BitVec 64} {st st2 : MachineState}
    (hA : A28 D k m lo hi st) {Dv : SState} {raxS : Sym}
    (hwf : (Env.ofMachine st.data [(B m, 336)] (fun _ => 0) 0).WF)
    (hm2 : Match (Env.ofMachine st.data [(B m, 336)] (fun _ => 0) 0) Dv st2.data) (hok : dOk Dv raxS = true)
    (hpc : st2.pc = Host.addrOf (k + i))
    (hrax : raxS.eval (Env.ofMachine st.data [(B m, 336)] (fun _ => 0) 0) = n64 (nT m)) :
    ADiv D k i m lo hi st2 := by
  have hs := hpre.stk
  have hBm := frameM hs hA.fm.cf.kept
  unfold dOk at hok
  ok_split hok with hkp hax hbx hsp h12 hsy hww hrg
  obtain ⟨hf, hlv⟩ := walk_fr hs hm2 hwf hww rfl (by decide) (by decide)
  have lw : ∀ o v, (o, v) ∈ L0 m ++ Llo m lo ++ Lhi m hi → o + 8 ≤ 336 →
      (Env.ofMachine st.data [(B m, 336)] (fun _ => 0) 0).load 0 o 8 = v :=
    fun o v h ho => (load_eq (r := 0) rfl hBm.1 ho).trans (hA.w (o, v) h)
  have h120 := lw 120 (n64 (2 ^ lb m)) (by simp [Llo]) (by decide)
  have h144 := lw 144 (n64 (2 ^ nh m)) (by simp [Lhi]) (by decide)
  have hr := rows_eval hpre.n58 h120 h144
  have hw : ∀ o (v : Sym), (o, v) ∈ t28 →
      word st2.data.dmem (B m + BitVec.ofNat 64 o) = v.eval (Env.ofMachine st.data [(B m, 336)] (fun _ => 0) 0) :=
    fun o v h' => words_walk hm2 hwf (r := 0) (sz' := 336) (by rw [hrg]; rfl) rfl hsy (o, _)
      (List.mem_map.mpr ⟨_, h', rfl⟩)
  have hL28 : WordsAt st2.data.dmem (B m) (L28 m lo hi) := by
    intro p hp
    simp only [L28, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hw 56 (.reg .r13) (by simp [t28])).trans hA.r13
    · exact (hw 64 rowsS (by simp [t28])).trans hr
    · exact (hw 160 (.load 0 104 8) (by simp [t28])).trans (lw 104 (n64 (2 ^ lb m)) (by simp [Llo]) (by decide))
    · exact (hw 168 (.load 0 112 8) (by simp [t28])).trans (lw 112 lo (by simp [Llo]) (by decide))
    · exact (hw 176 (.load 0 120 8) (by simp [t28])).trans h120
    · exact (hw 192 (.load 0 128 8) (by simp [t28])).trans (lw 128 (n64 (2 ^ nh m)) (by simp [Lhi]) (by decide))
    · exact (hw 200 (.load 0 136 8) (by simp [t28])).trans (lw 136 hi (by simp [Lhi]) (by decide))
    · exact (hw 208 (.load 0 144 8) (by simp [t28])).trans h144
    · exact (hw 240 (.ptr 0 64) (by simp [t28])).trans (eval_ptr rfl 64)
    · exact (hw 248 (.ptr 0 192) (by simp [t28])).trans (eval_ptr rfl 192)
    · exact (hw 256 (.ptr 0 56) (by simp [t28])).trans (eval_ptr rfl 56)
    · exact (hw 264 (.ptr 0 224) (by simp [t28])).trans (eval_ptr rfl 224)
    · exact (hw 272 (.ptr 0 160) (by simp [t28])).trans (eval_ptr rfl 160)
  have hL0 : WordsAt st2.data.dmem (B m) (L0 m) :=
    WordsAt.walk1 (WordsAt.sub hA.w fun p hp => by simp only [List.mem_append]; exact .inl (.inl hp)) hm2 hwf hww
      (r := 0) (sz := 336) rfl (by simp [wordsAvoid, L0]) (by decide)
  refine ⟨hpc, (reg_of hm2 hsp).trans (eval_ptr rfl 16),
    fm_walk hs hA.fm hm2 hwf hww rfl (by simp [wordsAvoid, ws]) (by decide) (by decide), WordsAt.append hL0 hL28,
    (reg_of hm2 hax).trans hrax, (reg_of hm2 hbx).trans hr, (reg_of hm2 h12).trans h144,
    (reg_all hm2 hkp (q := .r14) (by simp)).trans hA.r14, (reg_all hm2 hkp (q := .r15) (by simp)).trans hA.r15,
    hA.tabs.keepW hs hf (hm2.kept hwf) hlv⟩

end

end

end X86.Pilot.EqSums
