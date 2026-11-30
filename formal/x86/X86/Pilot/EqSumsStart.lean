module

public import X86.Pilot.EqSumsEntry
public meta import X86.Code.F.Multilinear_eq_sums
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: both calls of `eq_table`

`entryOk`: walk `w0` (the pushes, the output and the columns' slice stored) to `eq_table(&point[..lo_bits])` into the
slot at 104, then `A21`. `s21Ok`: walk `w21` to `eq_table(&point[lo_bits..])` into the slot at 128, then `A28`.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums

@[expose] public section

theorem ofN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by simp

/-- `min(n, 10)` as `cmovb` leaves it. -/
theorem min10 (x : BitVec 64) :
    (if CmpOp.apply .ult .W64 x (BitVec.ofNat 64 10) = true then x else BitVec.ofNat 64 10) = n64 (min x.toNat 10) := by
  rw [ultN]
  apply BitVec.eq_of_toNat_eq
  have h10 : (BitVec.ofNat 64 10).toNat = 10 := rfl
  rw [h10]
  by_cases h : x.toNat < 10
  · simp only [h, decide_true, ite_true, n64, BitVec.toNat_ofNat]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, n64, BitVec.toNat_ofNat]
    omega

/-- `rbp + (lo_bits << 4)` at 32 bits. -/
theorem shl32 (p : BitVec 64) {a : Nat} (ha : a ≤ 10) :
    BinOp.apply .add .W64 p (BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (n64 a)) (BitVec.ofNat 64 4)) =
      p + n64 (16 * a) := by
  simp only [BinOp.apply, UnOp.apply, low_W64, ext_W64]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [ext, low, shiftCount, shiftMask, n64, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Width.bits, Nat.shiftLeft_eq]
  have : a % 2 ^ 64 = a := Nat.mod_eq_of_lt (by omega)
  rw [this, Nat.mod_eq_of_lt (by omega : a < 2 ^ 32)]
  rw [show (4 % 2 ^ 64 % 2 ^ 8 &&& 31) = 4 from rfl]
  omega

section
variable [XHost] [AllocModel]

/-- **The entry**: walk `w0` to `eq_table(lo)`, its contract, `A21`. -/
theorem entryOk {D k : Nat} (hp : Placed code k) (heq : Spec (Labels.label eqL) (EqTab.Pre D) (EqTab.Post D)) :
    EntryOk D k := by
  intro m hpre
  have hs := hpre.stk
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have hBm := frameM hs (Kept.refl _)
  have hal := hpre.al
  have e := fr_eq D
  let E := Env.ofMachine m [(B m, 336)] (fun _ => 0) (Host.addrOf (k + 21)).toBitVec
  have hwf : E.WF := by env_with [hBm] [hB, hW, hsp, hr8, e]
  have hrsp : rspOf m = B m + BitVec.ofNat 64 328 := (r_add 328 m).symm
  have hm : Match E S0 m := by match_with using [S0] [hrsp] [hB, hal, hsp, e]
  ok_split w0_ok with hkp hdx hdi hbp hsp1 h12 h13 h14 h15 hl8 hl232 hl224 hl48 hl280 hl288 hl296 hl304 hl312
    hl320 hww hrg
  walk_open hp w0 hwf rfl hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hWA := words_walk hm1 hwf (r := 0) (sz' := 336) (by rw [hrg]; rfl) rfl w0_sy
  have hw : ∀ o (v : Sym), (o, v) ∈ [(280, Sym.reg .rbx), (288, .reg .r12), (296, .reg .r13), (304, .reg .r14),
      (312, .reg .r15), (320, .reg .rbp), (328, .load 0 328 8), (48, .reg .rdi), (224, .reg .rcx), (232, .reg .r8)] →
      word st1.data.dmem (B m + BitVec.ofNat 64 o) = v.eval E :=
    fun o v h => hWA (o, v.eval E) (List.mem_map.mpr ⟨_, h, rfl⟩)
  have hret : (Sym.load 0 328 8).eval E = word m.dmem (rspOf m) := by
    show E.load 0 328 8 = _
    rw [load_eq (r := 0) rfl hBm.1 (by decide), ← hrsp]
  have hcf : CallFrame m (B m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hw 280 (.reg .rbx) (by simp)
    · exact hw 288 (.reg .r12) (by simp)
    · exact hw 296 (.reg .r13) (by simp)
    · exact hw 304 (.reg .r14) (by simp)
    · exact hw 312 (.reg .r15) (by simp)
    · exact hw 320 (.reg .rbp) (by simp)
    · exact (hw 328 (.load 0 328 8) (by simp)).trans hret
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (W (fr D) m) (stack + fr D)) :=
    fr0 hs (frR hm1 hwf hww (r := 0) rfl (by decide)) (by decide)
  have w0 := hs.wNw
  have bg := base_nw (self := ‹AllocModel›)
  have gw := hs.wG
  unfold NoWrap at w0 bg
  unfold Apart at gw
  have hfm : Fm D m st1.data := ⟨hcf, hf1.mono fun q h => .inl h, fun q _ => by
    rw [live_eq hf1 fun i hi h => by
      rw [inRange_iff (by omega_only [w0]), toNat_add_ofNat _ _ (by omega_only [bg, hi])] at h
      omega_only [h, gw, hi]]⟩
  have hsp1' : rspOf st1.data = B m + n64 8 := (reg_of hm1 hsp1).trans (eval_ptr rfl 8)
  have hdi1 : reg st1.data .rdi = B m + n64 104 := (reg_of hm1 hdi).trans (eval_ptr rfl 104)
  have hsi1 : reg st1.data .rsi = pP m + n64 (16 * 0) :=
    (reg_all hm1 hkp (q := .rsi) (by simp)).trans (by simp only [n64, Nat.mul_zero, BitVec.add_zero]; rfl)
  have hdx1 : reg st1.data .rdx = n64 (lb m) := (reg_of hm1 hdx).trans (min10 _)
  have hn58 := hpre.n58
  refine eqCall heq hpre hpc1 hfm hsp1' (o := 104) (by decide) (by decide) hdi1 hsi1 hdx1
    (by unfold lb; omega) (by unfold lb; omega) fun st2 lo hpc2 hsp2 hfm2 hcs2 hw2 hlB _ hlT hX2 _ hk2 => ?_
  have hL0 : WordsAt st1.data.dmem (B m) (L0 m) := fun p hp => by
    simp only [L0, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hw 48 (.reg .rdi) (by simp)
    · exact hw 224 (.reg .rcx) (by simp)
    · exact hw 232 (.reg .r8) (by simp)
  have hL0' : WordsAt st2.data.dmem (B m) (L0 m) :=
    frame_keep hs hk1 hX2 (by simp [L0]) (words_off (hBm.2) (by simp [wordsOff, L0]) (by decide)) hL0
  refine .done _ ⟨lo, hpc2, hsp2, hfm2, WordsAt.append hL0' hw2, ?_, ?_, ?_, ?_, ?_, hlB, ?_⟩
  · exact (hcs2 .rbp rfl).trans (reg_of hm1 hbp)
  · exact (hcs2 .r12 rfl).trans (reg_of hm1 h12)
  · exact (hcs2 .r13 rfl).trans ((reg_of hm1 h13).trans (min10 _))
  · exact (hcs2 .r14 rfl).trans (reg_of hm1 h14)
  · exact (hcs2 .r15 rfl).trans (reg_of hm1 h15)
  · simp only [Nat.add_zero] at hlT
    exact hlT

end

end

end X86.Pilot.EqSums
