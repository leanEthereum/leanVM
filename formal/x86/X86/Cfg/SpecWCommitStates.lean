module

public import X86.Pilot.CommitStatesTask
public import X86.Cfg.SpecWMemcpy

/-!
# `commit_states`' pool task (`New_call_8`), every step's writes confined: the entry, the outer head, the call

`Wt m`, what `Post` frames: the range's columns and the frame below the return address. Each walk writes only the frame
(`covF`); `memcpy`'s window is the block's part of a column and its red zone in the frame (`mcWin`).
-/

namespace X86.Pilot.CommitStatesTask

open X86.Sym X86.Code.F.New_call_32d0c18a

@[expose] public section

theorem wA_w : allWithin (run code jumps [26] 0 SA) [(0, 0, 152)] = true := by decide +kernel
theorem wO_w : allWithin (run code jumps [26, 46] 26 SO) [(0, 0, 152)] = true := by decide +kernel
theorem wI_w : allWithin (run code jumps [] 46 SI) [(0, 0, 152)] = true := by decide +kernel
theorem wB_w : allWithin (run code jumps [46, 26] 72 SB) [(0, 0, 152)] = true := by decide +kernel

/-- What every step may write: the range's columns, the frame below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop :=
  fun p => InRange (outOf m) (8 * (min (eOf m * nN m) (lN m) - sOf m * nN m)) p ∨ InRange (F m) 152 p

theorem covF {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (F m).toNat + 0 ≤ q.toNat → q.toNat < (F m).toNat + 152 → Wt m q := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) h2)

section
variable [XHostV]

/-- `memcpy`'s window at a block: the block's words of the column, the red zone at the frame's bottom. -/
theorem mcWin {k : Nat} {m : MachineData} (hpre : Pre m) {t g : Nat} {st : MachineState} (hH : AtCall k m t g st) :
    ∀ p, Memcpy.Wt st.data p → Wt m p := by
  obtain ⟨hd, hs, hn, hz⟩ := args_of hH
  obtain ⟨hg, h512, hc1, hc5, hend, hst⟩ := blk_facts hpre hH.ge hH.lt hH.blk
  have hcol : colOf m t ≤ nN m := Nat.min_le_left _ _
  have hblk := hH.blk
  have hlt := hH.lt
  have o0 := hpre.oNw
  have k0 := hpre.kNw
  unfold NoWrap at o0 k0
  intro p hp
  rcases hp with hp | hp
  · rw [hd, hn] at hp
    refine .inl ?_
    have e : baseOf m + BitVec.ofNat 64 (8 * (t * nN m + 512 * g)) =
        outOf m + BitVec.ofNat 64 (8 * (t * nN m + 512 * g - sOf m * nN m)) := by
      unfold outOf
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    have hen : t * nN m + nN m ≤ eOf m * nN m := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
    unfold cntOf at hend hc5 hp
    rw [e] at hp
    exact hp.widen (by omega) (by unfold NoWrap outOf; rw [toNat_add_ofNat _ _ (by omega)]; omega) (by omega)
  · rw [hz] at hp
    exact .inr (hp.mono (by decide))

/-- **The entry**: an empty range returns; else the outer head at `s`. -/
theorem entryW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (wstep (Wt m)) (fun st => Ret m st ∨ OHead k m (sOf m) st) ⟨m, Host.addrOf k⟩ := by
  have hk := fk_nat hpre
  have k0 := hpre.kNw
  unfold NoWrap at k0
  let E := Env.ofMachine m [(F m, 160), (clOf m, 32)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.cMap, hpre.cNw⟩, trivial⟩ (by simp [E, hpre.kc])
  have hm : Match E SA m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 152).trans (fk_add m)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hl1 : ∀ o, o + 8 ≤ 32 → E.load 1 o 8 = word m.dmem (clOf m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 1) rfl hpre.cMap ho
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hcs0⟩, hww0⟩, hr0⟩, hsi1⟩, hsp1⟩, h64⟩, h72⟩, h80⟩, h88⟩, h96⟩, hpush⟩, hww1⟩, hr1⟩ := hok
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine walk_thenW hp wA hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 152) wA wA_w rfl (by decide) (covF hpre)) rfl hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hes := (hcond _ hc.1).mp rfl
    have hf := hm'.sameOutside_range hwf hww0 (r := 0) (sz := 160) (lo := 96) (hi := 152) rfl
      (hpre.kNw.mono (by decide)) (by decide)
    refine ⟨?_, ?_, fun t h1 h2 => absurd h2 (by omega), hf.mono fun p h => .inr (h.widen (by decide)
      (hpre.kNw.mono (by decide)) (by decide)), hm'.calleeSaved hcs0, hm'.kept hwf, hm'.df⟩
    · rw [hpc', show (Sym.load 0 152 8).eval E = E.load 0 152 8 from rfl, load_eq (r := 0) rfl hpre.kMap (by decide),
        fk_add]
      rfl
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp0]
      refine (eval_ptr (env := E) (sz := 160) rfl 160).trans ?_
      rw [← fk_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
  · have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hw0 : ∀ o, o + 8 ≤ 160 → word st'.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym wA.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 160) (by rw [hr1]; rfl) rfl ho
    have hf := hm'.sameOutside_range hwf hww1 (r := 0) (sz := 160) (lo := 64) (hi := 152) rfl
      (hpre.kNw.mono (by decide)) (by decide)
    refine ⟨hpc', Nat.le_refl _, hlt, (hm'.regs .rsi _ hsi1).trans (toNat_bv rfl),
      (hm'.regs .rsp _ hsp1).trans (eval_ptr rfl 48), ⟨?_, ?_, ?_, ?_, ?_, fun p hp => ?_, ?_, hm'.kept hwf, hm'.df⟩,
      ⟨fun t' j h1 h2 => absurd h2 (by omega), fun j hj => absurd hj (Nat.not_lt_zero _),
        hf.mono fun p h => .inr (h.widen (by decide) (hpre.kNw.mono (by decide)) (by decide))⟩⟩
    · rw [hw0 64 (by decide), h64]
      exact (hl1 0 (by decide)).trans (by rw [BitVec.add_zero]; rfl)
    · rw [hw0 72 (by decide), h72]
      exact hl1 8 (by decide)
    · rw [hw0 80 (by decide), h80]
      exact hl1 24 (by decide)
    · rw [hw0 88 (by decide), h88]
      exact hl1 16 (by decide)
    · rw [hw0 96 (by decide), h96]
      rfl
    · have hb : p.2 + 8 ≤ 160 := by
        simp only [pushL, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hw0 _ hb, beq_iff_eq.mp (List.all_eq_true.mp hpush p hp)]
      rfl
    · rw [hf.word fun j hj => by range_omega, fk_add]
      rfl

/-- **The outer head**: slot `t`'s column, then its first block. -/
theorem outerW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState)
    (hH : OHead k m t st) : Eventually (wstep (Wt m)) (IHead k m t 0) st := by
  have hge := hH.ge
  have hlt := hH.lt
  have hc := hpre.cols t hge hlt
  have hn1 := hpre.n1
  have hL1 := hpre.L1
  have hst : sOf m * nN m ≤ t * nN m := Nat.mul_le_mul_right _ hge
  have hlN : lN m < 2 ^ 64 := (lenOf m).isLt
  have hnN : nN m < 2 ^ 64 := (nOf m).isLt
  have hLN : LN m < 2 ^ 64 := (lnOf m).isLt
  have h512 : 512 * eOf m < 2 ^ 64 := Nat.lt_of_le_of_lt (hpre.lens 0 (by omega)) (by unfold dlOf; exact BitVec.isLt _)
  have hR := rd_of hpre (X := 8 * (t * nN m + 0 - sOf m * nN m)) (by omega) hH.prog.frame
  have hkd := hH.fix.kept
  let E := Env.ofMachine st.data [(F m, 160), (vOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ?_ (by simp [E, hpre.kv])
    exact ⟨⟨hpre.kMap.of_kept hkd, hpre.kNw⟩, ⟨hpre.vMap.of_kept hkd, hpre.vNw⟩, trivial⟩
  have hl0 : ∀ o, o + 8 ≤ 160 → E.load 0 o 8 = word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hpre.kMap.of_kept hkd) ho
  have hm : Match E SO st.data := by
    have h0 : Match E (init [160, 24] [(.rsp, .ptr 0 48)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 48).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show E.load 0 64 8 = E.base 1 + BitVec.ofInt 64 0
    rw [hl0 64 (by decide), hH.fix.s64, Env.base_eq (b := vOf m) (n := 24) rfl]
    exact (BitVec.add_zero _).symm
  have hrsi : E.regs .rsi = BitVec.ofNat 64 t := hH.rsi
  have hmul : BinOp.apply .mul .W64 (BitVec.ofNat 64 t) (nOf m) = BitVec.ofNat 64 (t * nN m) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    apply toNat_bv
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show t < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (show t * nN m < 2 ^ 64 by omega)
  have hsub : BinOp.apply .sub .W64 (lenOf m) (BitVec.ofNat 64 (t * nN m)) = BitVec.ofNat 64 (lN m - t * nN m) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    apply toNat_bv
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show t * nN m < 2 ^ 64 by omega)]
    unfold lN at hc ⊢
    omega
  have hcol : colS.eval E = BitVec.ofNat 64 (colOf m t) := by
    show (if CmpOp.apply .ult .W64 (E.load 0 88 8) (BinOp.apply .sub .W64 (E.load 0 80 8)
      (BinOp.apply .mul .W64 (E.regs .rsi) (E.load 0 88 8))) = true then E.load 0 88 8 else
      BinOp.apply .sub .W64 (E.load 0 80 8) (BinOp.apply .mul .W64 (E.regs .rsi) (E.load 0 88 8))) = _
    rw [hl0 88 (by decide), hl0 80 (by decide), hH.fix.s88, hH.fix.s80, hrsi, hmul, hsub]
    simp only [CmpOp.apply, low_W64]
    rw [show nOf m = BitVec.ofNat 64 (nN m) from toNat_bv rfl]
    exact ite_min _ _ hnN (by omega)
  have hcpos : 0 < colOf m t := by unfold colOf; omega
  have hcle : colOf m t < 2 ^ 64 := by unfold colOf; omega
  have hz : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 colS colS) (.lit 0)).eval E = b → b = false := by
    intro b hb
    rw [← hb]
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (colS.eval E) (colS.eval E)) (BitVec.ofNat 64 0) = false
    rw [hcol]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_eq_false_iff_ne, ne_eq]
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcle] at this
    omega
  have hok := wO_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hbx⟩, hbp⟩, h12⟩, h14⟩, h15⟩, hsp⟩, h56⟩, hww⟩, hr⟩ := hok
  refine walk_thenW hp wO hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 152) wO wO_w rfl (by decide) (covF hpre)) hH.pc hm
      ⟨fun _ ⟨_, hc0, _⟩ => ?_, fun _ ⟨_, hc1, _⟩ => ?_,
    fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  · exact absurd (hz _ hc0.2.1) (by decide)
  · exact absurd (hz _ hc1.2.1) (by decide)
  · have hf := hm'.sameOutside_range hwf hww (r := 0) (sz := 160) (lo := 56) (hi := 64) rfl
      (hpre.kNw.mono (by decide)) (by decide)
    simp only [Nat.reduceSub] at hf
    have hfix := fix_of hpre hH.fix (lo := 56) (w := 8) (by decide) hf (hm'.kept hwf) hm'.df
    refine ⟨hpc', hge, hlt, by rw [Nat.mul_zero]; exact hcpos, ?_, ?_, (hm'.regs .rbp _ hbp).trans
      ((load_eq (r := 1) rfl (hpre.vMap.of_kept hkd) (by decide)).trans hR.v16), ?_, ?_,
      (hm'.regs .r15 _ h15).trans rfl, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 48), ?_, hfix,
      by rw [Nat.mul_zero]; exact prog_of hpre hH.prog (by unfold colOf at hcpos; omega) (by decide) hf⟩
    · rw [hm'.regs .rdi _ hdi]
      show BinOp.apply .add .W64 (E.load 0 72 8) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (E.regs .rsi)
        (E.load 0 88 8)) (BitVec.ofNat 64 8)) = _
      rw [hl0 72 (by decide), hl0 88 (by decide), hH.fix.s72, hH.fix.s88, hrsi, hmul]
      simp only [BinOp.apply, low_W64, ext_W64, Nat.mul_zero, Nat.add_zero]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
      omega
    · rw [hm'.regs .r12 _ h12, hcol, Nat.mul_zero, Nat.sub_zero]
    · rw [hm'.regs .rbx _ hbx]
      show BinOp.apply .add .W64 (E.load 1 16 8) (BitVec.ofNat 64 18446744073709551615) = _
      rw [load_eq (r := 1) rfl (hpre.vMap.of_kept hkd) (by decide), hR.v16]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, show (BitVec.ofNat 64 18446744073709551615).toNat = 2 ^ 64 - 1 from rfl,
        BitVec.toNat_ofNat]
      unfold LN at hL1 hLN ⊢
      simp only [Width.bits]
      omega
    · rw [hm'.regs .r14 _ h14]
      show BinOp.apply .shl .W64 (E.regs .rsi) (BitVec.ofNat 64 9) = _
      rw [hrsi]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show shiftCount .W64 (BitVec.ofNat 64 9) = 9 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
      omega
    · rw [hm'.word hwf (r := 0) (sz := 160) (by rw [hr]; rfl) rfl (by decide), h56]
      exact hrsi

/-- **A block to its `memcpy`**: the lane's header read, the bounds checked, the arguments set, the call. -/
theorem toCallW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t g : Nat} (st : MachineState)
    (hH : IHead k m t g st) : Eventually (wstep (Wt m)) (AtCall k m t g) st := by
  have hge := hH.ge
  have hlt := hH.lt
  have hblk := hH.blk
  have hc := hpre.cols t hge hlt
  have hL1 := hpre.L1
  have hlN : lN m < 2 ^ 64 := (lenOf m).isLt
  have hLN : LN m < 2 ^ 64 := (lnOf m).isLt
  have hcol : colOf m t ≤ lN m - t * nN m := Nat.min_le_right _ _
  have hst : sOf m * nN m ≤ t * nN m := Nat.mul_le_mul_right _ hge
  obtain ⟨c, hcd⟩ : ∃ c, c = gOf m (512 * g) := ⟨_, rfl⟩
  have hcm : c = min g (LN m - 1) := hcd.trans (g_eq g)
  have hcL : c < LN m := by omega
  have hdl := hpre.lens c hcL
  have hdl64 : dlOf m c < 2 ^ 64 := by unfold dlOf; exact BitVec.isLt _
  have hkd := hH.fix.kept
  have hR := rd_of hpre (X := 8 * (t * nN m + 512 * g - sOf m * nN m)) (by omega) hH.prog.frame
  obtain ⟨-, hkh, hnh, hvh⟩ := hdr_apart hpre hcL
  have hmh : Mapped m.dmem (hdrOf m c) 24 := hpre.hMap.shift (by omega)
  let E := Env.ofMachine st.data [(F m, 160), (vOf m, 24), (hdrOf m c, 24)] (fun _ => 0) (Host.addrOf (k + 72)).toBitVec
  have hwf : E.WF := by
    refine Env.wf_of ?_ (by simp [E, hpre.kv, hkh, hvh])
    exact ⟨⟨hpre.kMap.of_kept hkd, hpre.kNw⟩, ⟨hpre.vMap.of_kept hkd, hpre.vNw⟩, ⟨hmh.of_kept hkd, hnh⟩, trivial⟩
  have hl0 : ∀ o, o + 8 ≤ 160 → E.load 0 o 8 = word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hpre.kMap.of_kept hkd) ho
  have hl2 : ∀ o, o + 8 ≤ 24 → E.load 2 o 8 = word st.data.dmem (hdrOf m c + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 2) rfl (hmh.of_kept hkd) ho
  have hcS : cS.eval E = BitVec.ofNat 64 c := by
    show (if CmpOp.apply .ult .W64 (E.regs .r15) (E.regs .rbx) = true then E.regs .r15 else E.regs .rbx) = _
    rw [show E.regs .r15 = _ from hH.r15, show E.regs .rbx = _ from hH.rbx]
    simp only [CmpOp.apply, low_W64]
    rw [ite_min _ _ (by omega) (by omega), hcm]
  have hm : Match E SI st.data := by
    have h0 : Match E (init [160, 24, 24] [(.rsp, .ptr 0 48)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 48).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlias ?_
    · show E.load 0 64 8 = E.base 1 + BitVec.ofInt 64 0
      rw [hl0 64 (by decide), hH.fix.s64, Env.base_eq (b := vOf m) (n := 24) rfl]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (cS.eval E)
        (BinOp.apply .mul .W64 (cS.eval E) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = E.base 2 + BitVec.ofInt 64 0
      rw [hcS, load_eq (r := 1) rfl (hpre.vMap.of_kept hkd) (by decide), hR.v8,
        Env.base_eq (b := hdrOf m c) (n := 24) rfl]
      unfold hdrOf
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
      omega
  have hdlw : (E.load 2 16 8).toNat = dlOf m c := by rw [hl2 16 (by decide), hR.h16 c hcL]; rfl
  have hr14 : E.regs .r14 = BitVec.ofNat 64 (512 * t) := hH.r14
  have h512 : 512 * t + 512 ≤ dlOf m c := by omega
  have hok := wI_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, h12⟩, h13⟩, h14⟩, h15⟩, hbx⟩, hbp⟩, hsp⟩, hww⟩, hr⟩ := hok
  refine walk_thenW hp wI hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 152) wI wI_w rfl (by decide) (covF hpre)) hH.pc hm
      ⟨fun _ ⟨_, hc0, _⟩ => ?_, fun _ ⟨_, hc1, _⟩ => ?_,
    fun _ ⟨_, hc2, _⟩ => ?_, fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  · exfalso
    have h : (!(CmpOp.apply .ult .W64 (cS.eval E) (E.regs .rbp))) = true := hc0.1
    rw [hcS, show E.regs .rbp = lnOf m from hH.rbp] at h
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_false_iff_not,
      Width.bits] at h
    unfold LN at hcL hLN
    omega
  · exfalso
    have h : ((!(CmpOp.apply .ult .W64 (E.regs .r14) (E.load 2 16 8))) &&
      !(CmpOp.apply .eq .W64 (E.regs .r14) (E.load 2 16 8))) = true := hc1.1
    rw [hr14] at h
    simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      beq_eq_false_iff_ne, ne_eq] at h
    obtain ⟨h1, -⟩ := h
    rw [BitVec.toNat_ofNat, hdlw] at h1
    simp only [Width.bits] at h1
    omega
  · exfalso
    have h : (CmpOp.apply .ult .W64 (E.load 2 16 8) (BinOp.apply .add .W64 (E.regs .r14) (BitVec.ofNat 64 511)) ||
      CmpOp.apply .eq .W64 (E.load 2 16 8) (BinOp.apply .add .W64 (E.regs .r14) (BitVec.ofNat 64 511))) = true := hc2.1
    have hadd : BinOp.apply .add .W64 (E.regs .r14) (BitVec.ofNat 64 511) = BitVec.ofNat 64 (512 * t + 511) := by
      rw [hr14]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    rw [hadd] at h
    simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with h | h
    · rw [hdlw, BitVec.toNat_ofNat] at h
      simp only [Width.bits] at h
      omega
    · have := congrArg BitVec.toNat h
      rw [hdlw, BitVec.toNat_ofNat] at this
      omega
  · have hpc'' : st'.pc = Labels.label "memcpy" ∧ retOf st'.data = Host.addrOf (k + 72) := hpc'
    have hf := hm'.sameOutside_range hwf hww (r := 0) (sz := 160) (lo := 40) (hi := 48) rfl
      (hpre.kNw.mono (by decide)) (by decide)
    simp only [Nat.reduceSub] at hf
    have k0 := hpre.kNw
    unfold NoWrap at k0
    have hcnt : cntOf m t g ≤ 512 ∧ 1 ≤ cntOf m t g ∧ cntOf m t g ≤ colOf m t - 512 * g := by
      unfold cntOf; omega
    have hcntS : cntS.eval E = BitVec.ofNat 64 (cntOf m t g) := by
      show (if CmpOp.apply .ult .W64 (E.regs .r12) (BitVec.ofNat 64 512) = true then E.regs .r12
        else BitVec.ofNat 64 512) = _
      rw [show E.regs .r12 = _ from hH.r12]
      simp only [CmpOp.apply, low_W64]
      rw [ite_min _ _ (by omega) (by decide), cntOf, Nat.min_comm]
    refine ⟨hpc''.1, hpc''.2, hge, hlt, hblk, (hm'.regs .rdi _ hdi).trans hH.rdi, ?_, ?_, ?_, ?_,
      (hm'.regs .rbp _ hbp).trans hH.rbp, (hm'.regs .rbx _ hbx).trans hH.rbx, (hm'.regs .r14 _ h14).trans hH.r14,
      (hm'.regs .r15 _ h15).trans hH.r15, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 40),
      (hf.word fun j hj => by range_omega).trans hH.t56,
      fix_of hpre hH.fix (by decide) hf (hm'.kept hwf) hm'.df,
      prog_of hpre hH.prog (by omega) (by decide) hf⟩
    · rw [hm'.regs .rsi _ hsi, ← hcd]
      show BinOp.apply .add .W64 (E.load 2 8 8) (BinOp.apply .mul .W64 (E.regs .r14) (BitVec.ofNat 64 8)) = _
      rw [hl2 8 (by decide), hR.h8 c hcL, hr14]
      simp only [BinOp.apply, low_W64, ext_W64]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
      omega
    · rw [hm'.regs .rdx _ hdx]
      show BinOp.apply .shl .W64 (cntS.eval E) (BitVec.ofNat 64 3) = _
      rw [hcntS]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
      omega
    · rw [hm'.regs .r12 _ h12]
      show BinOp.apply .sub .W64 (E.regs .r12) (cntS.eval E) = _
      rw [hcntS, show E.regs .r12 = _ from hH.r12]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply toNat_bv
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · rw [hm'.regs .r13 _ h13]
      show BinOp.apply .add .W64 (E.regs .rdi) (BinOp.apply .mul .W64 (UnOp.apply .trunc .W32 (cntS.eval E))
        (BitVec.ofNat 64 8)) = _
      rw [hcntS, trunc32 (by omega), show E.regs .rdi = _ from hH.rdi]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
      omega

end

end

end X86.Pilot.CommitStatesTask
