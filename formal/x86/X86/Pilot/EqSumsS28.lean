module

public import X86.Pilot.EqSumsDiv
public meta import X86.Code.F.Multilinear_eq_sums
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: the walk to `DIV` and past it

`s28Ok`: walk `w28`, the zero divisor's trap refuted (`rows ≥ 1`), `DIV` at 64 bits (60) or 32 bits (65, `hi.len()`
and `rows` below `2^32`), `toADiv`. `s61Ok`: the jump from 61 to 66.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums

@[expose] public section

section
variable [XHost] [AllocModel]

omit [XHost] in
/-- `Fm` in a state with the same memory and DF. -/
theorem Fm.same {D : Nat} {m d d' : MachineData} (h : Fm D m d) (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df) :
    Fm D m d' :=
  ⟨⟨hd ▸ h.cf.words, hdf.trans h.cf.df, hd ▸ h.cf.kept⟩, hd ▸ h.fr, hd ▸ h.lvo⟩

/-- **`rows`, the closure, `DIV`**: walk `w28` and the division. -/
theorem s28Ok {D k : Nat} (hp : Placed code k) : S28 D k := by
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
  have hm : Match E EqSumsWalks.S28 st.data := by match_with using [EqSumsWalks.S28] [hrsp] [hB, hal, hsp, e]
  have lw : ∀ o v, (o, v) ∈ L0 m ++ Llo m lo ++ Lhi m hi → o + 8 ≤ 336 → E.load 0 o 8 = v :=
    fun o v h ho => (load_eq (r := 0) rfl hBm.1 ho).trans (hA.w (o, v) h)
  have h120 := lw 120 (n64 (2 ^ lb m)) (by simp [Llo]) (by decide)
  have h144 := lw 144 (n64 (2 ^ nh m)) (by simp [Lhi]) (by decide)
  have hr := rows_eval hpre.n58 h120 h144
  have hrp := rows_pos m
  have hrl := rows_le m
  have hpw : 2 ^ nh m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by unfold nh lb; omega)
  ok_split w28_div with hdx2 hdx1 hbx2 hbx1 hd2 hd1 hok2 hok1
  walk_open hp w28 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (rowsS.eval E) (rowsS.eval E)) (BitVec.ofNat 64 0) =
      true := hc1.1
    rw [hr] at hc
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, n64, beq_iff_eq] at hc
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at this
    omega
  · have h32 : BinOp.apply .shr .W64 (BinOp.apply .or .W64 (E.load 0 144 8) (rowsS.eval E)) (BitVec.ofNat 64 32) =
        BitVec.ofNat 64 0 := by
      have h : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (E.load 0 144 8) (rowsS.eval E))
        (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true := hc1.1
      simpa only [CmpOp.apply, low_W64, beq_iff_eq] using h
    obtain ⟨hx, hy⟩ := Block.lt32 h32
    rw [h144, n64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpw] at hx
    rw [hr, n64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hy
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp hd1
    rcases st1 with ⟨d1, pc1⟩
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hdp : (divD .W32 .rbx :: code.drop 66).IsInfixAt Host.prog (k + 65) :=
      List.IsInfixAt.trans (show (divD .W32 .rbx :: code.drop 66).IsInfixAt code 65 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => .done _ (.inr ?_)
    · rw [hm1.getR hdx1]
      rfl
    · rw [get_low, hm1.regs .rbx _ hbx1, hr]
      simp only [low, n64, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
      rw [Nat.mod_eq_of_lt (by omega : rows m < 2 ^ 64), Nat.mod_eq_of_lt hy]
      omega
    have hD : D65 = S' := by unfold D65; rw [hS']; rfl
    rw [← hD] at hm2
    refine toADiv hpre hA hwf hm2 hok1 hpc2 ?_
    show BinOp.apply .udiv .W32 (UnOp.apply .trunc .W32 (E.load 0 144 8)) (rowsS.eval E) = _
    rw [h144, hr, udiv32 hx hy]
    rfl
  · obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp hd2
    rcases st1 with ⟨d1, pc1⟩
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hdp : (divD .W64 .rbx :: code.drop 61).IsInfixAt Host.prog (k + 60) :=
      List.IsInfixAt.trans (show (divD .W64 .rbx :: code.drop 61).IsInfixAt code 60 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => .done _ (.inl ?_)
    · rw [hm1.getR hdx2]
      rfl
    · rw [get_low, hm1.regs .rbx _ hbx2, low_W64, hr, n64, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : rows m < 2 ^ 64)]
      omega
    have hD : D60 = S' := by unfold D60; rw [hS']; rfl
    rw [← hD] at hm2
    refine toADiv hpre hA hwf hm2 hok2 hpc2 ?_
    show BinOp.apply .udiv .W64 (E.load 0 144 8) (rowsS.eval E) = _
    rw [h144, hr, udiv64 hpw (by omega)]
    rfl

/-- **The jump to 66.** -/
theorem s61Ok {D k : Nat} (hp : Placed code k) : S61 D k := by
  intro m hpre lo hi st hA
  have hs := hpre.stk
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have hBm := frameM hs hA.fm.cf.kept
  have hal := hpre.al
  have e := fr_eq D
  let E := Env.ofMachine st.data [(B m, 336)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [hBm] [hB, hW, hsp, hr8, e]
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 16 := hA.rsp
  have hm : Match E S61b st.data := by match_with using [S61b] [hrsp] [hB, hal, hsp, e]
  ok_split w61b_ok with hkp hsp1 hmem hrg
  walk_open hp w61b hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem
  have kr : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
      reg st1.data q = reg st.data q := fun q hq => reg_all hm1 hkp hq
  refine .done _ ⟨hpc1, (reg_of hm1 hsp1).trans (eval_ptr rfl 16), hA.fm.same hd hm1.df, hd ▸ hA.w,
    (kr .rax (by simp)).trans hA.rax, (kr .rbx (by simp)).trans hA.rbx, (kr .r12 (by simp)).trans hA.r12,
    (kr .r14 (by simp)).trans hA.r14, (kr .r15 (by simp)).trans hA.r15, hd ▸ hA.tabs⟩

end

end

end X86.Pilot.EqSums
