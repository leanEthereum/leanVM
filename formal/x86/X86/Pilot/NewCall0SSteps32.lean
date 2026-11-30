module

public import X86.Pilot.NewCall0SSteps19
public import X86.Pilot.NewCall0SKit3
import all X86.Pilot.NewCall0SW654
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): a FORS tree's leaf

`s654`: tree `c`'s leaf index read from the frame at `584 + 8 c` (`w654b`, the index bounded), its address at 2240
(layer 0, the key's tree and leaf, type 3, height 0, index `1024 c + leaf`), then `th(seed, ADRS, secret)` into 896
over the secret in the signature (`th_callS`).
-/

namespace X86.Pilot.NewCall0SSteps32

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.ADCallees X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit3 X86.Pilot.NewCall0SKit7
  X86.Pilot.NewCall0SKit12 X86.Pilot.NewCall0SKit13 X86.Pilot.NewCall0SBytes X86.Pilot.NewCall0SSteps7
  X86.Pilot.NewCall0SSteps12 X86.Pilot.NewCall0SSteps19 X86.Pilot.NewCall0SW654

@[expose] public section

theorem shl10 : ∀ c < 24, BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 c)) (BitVec.ofNat 64 10) =
    BitVec.ofNat 64 (c * 1024) := by
  decide +kernel

theorem z4 : (List.range 4).map (byteOf (BitVec.ofNat 64 0)) = be32 0 := by decide

theorem mul_lit {c s : Nat} (hc : c < 2 ^ 64) (hs : s < 2 ^ 64) (h : c * s < 2 ^ 64) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 s) = BitVec.ofNat 64 (c * s) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt h]

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **Tree `c`'s leaf** (654 to 678). -/
theorem s654 {k : Nat} (hp : Placed code k)
    (hth : Spec (Labels.label X86.Code.F.Hash_th.sym) HashTh.Pre HashTh.Post) : S654 k := by
  intro m hpre hP i d0 c st hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkm := hX.sh.sb.cf.kept
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  have hc24 := hX.ft.lt
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 678)).toBitVec
  have hwf : E.WF := env0 hpre hkm _
  have hm : Match E S654b st.data := by
    have h0 : Match E (init [3392] [(.r13, .ptr 0 912), (.r15, .ptr 0 272), (.rbx, .ptr 0 2256),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.ft.fk.r13.trans (sp_r m 896)).trans (eval_ptr rfl 912).symm,
        (hX.ft.r15.trans (sp_r m 256)).trans (eval_ptr rfl 272).symm,
        (hX.ft.rbx.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5]))
      |>.withBound ?_
    show (st.data.regs.get64 .rdx).toNat < 24
    rw [hX.rdx, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hc24
  ok_split w654b_ok with kp ax bx cx dx si di sp r8 r13 r15 ra l84 l80 l76 l72 l64 l56 l40 l64b ww rg
  walk_open hp w654b hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16), (0, 40, 48), (0, 64, 72), (0, 2256, 2288)]) :=
    frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  obtain ⟨hmR1, -⟩ := mapR hpre (hkm.trans hk1)
  have L : ∀ o, o + 8 ≤ 3392 → E.load 0 o 8 = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmR ho
  have hrdx : E.regs .rdx = BitVec.ofNat 64 c := hX.rdx
  have hlv : lv654.eval E = BitVec.ofNat 64 (leafS m.dmem (sT m i) c) := by
    show E.load 0 (600 + (BinOp.apply .mul .W64 (E.regs .rdx) (BitVec.ofNat 64 8)).toNat) 8 = _
    rw [hrdx, mul_lit (by omega) (by decide) (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      L _ (by omega)]
    have e : R m + BitVec.ofNat 64 (600 + c * 8) = SP m + BitVec.ofNat 64 584 + BitVec.ofNat 64 (8 * c) := by
      rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    rw [e]
    exact hX.ft.fk.lv c hc24
  have fld : ∀ off w, w ≤ 8 → off + w ≤ 3392 → bytesOf st1.data.dmem (R m + BitVec.ofNat 64 off) w =
      (List.range w).map (byteOf ((loadSym w654b.S0.mem 0 off w).eval E)) := fun off w hw ho => by
    rw [bytes_wordN hw (mapped_shift hmR1 ho), match_wordN hm1 hwf (r := 0) (by rw [rg]; rfl) rfl ho hw]
  have hlf := leafS_lt m.dmem (sT m i) c
  have ra : ∀ o, SP m + BitVec.ofNat 64 2240 + BitVec.ofNat 64 o = R m + BitVec.ofNat 64 (2256 + o) := fun o => by
    rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hAd : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 2240) 32 = adrs 0 (tr0 m.dmem (sT m i)) 3
      (lf0 m.dmem (sT m i)) 0 (c * 2 ^ (10 - 0) + leafS m.dmem (sT m i) c) := by
    refine adrs_eq ?_ ?_ ?_ ?_ ?_ ?_
    · rw [sp_r, fld 2256 8 (by decide) (by decide), l56]
      exact z8
    · rw [ra, fld 2264 8 (by decide) (by decide), l64]
      show (List.range 8).map (byteOf (E.load 0 56 8)) = _
      rw [L 56 (by decide)]
      have e := hX.ft.tr
      rw [sp_r] at e
      exact (bytes8 (mapped_shift hmR (o := 56) (by decide))).symm.trans e
    · rw [ra, fld 2272 4 (by decide) (by decide), l72]
      exact t3
    · rw [ra, fld 2276 4 (by decide) (by decide), l76]
      show (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (E.load 0 48 8))) = _
      rw [List.map_congr_left fun t ht => NewCall0XKit11.byteOf_trunc32 _ (List.mem_range.mp ht), L 48 (by decide)]
      have e := hX.ft.lf
      rw [sp_r] at e
      exact (bytes4_word (mapped_shift hmR (o := 48) (by decide))).symm.trans e
    · rw [ra, fld 2280 4 (by decide) (by decide), l80]
      exact z4
    · rw [ra, fld 2284 4 (by decide) (by decide), l84]
      show (List.range 4).map (byteOf (UnOp.apply .byteSwap .W32 (BinOp.apply .add .W32 (lv654.eval E)
        (BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (E.regs .rdx)) (BitVec.ofNat 64 10))))) = _
      rw [be32_swap, hlv, hrdx, shl10 c hc24, add32 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      congr 1
      rw [Nat.sub_zero, show 2 ^ 10 = 1024 from rfl]
      omega
  obtain ⟨tM, tN, tZ, -, -⟩ := hP.tM i hX.sh.sb.rng.1 hX.sh.sb.rng.2
  unfold Apart at tZ
  have hso : 64 + 176 * c + 160 + 16 ≤ 7804 := by omega
  have hms : (secA (sT m i) c).toNat = (sT m i).toNat + (64 + 176 * c + 160) := by
    unfold secA
    rw [toNat_add_ofNat _ _ (by omega)]
  have hcx : st1.data.regs.get64 .rcx = secA (sT m i) c := by
    rw [reg_of hm1 cx]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 160) (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (E.regs .rdx)
      (BitVec.ofNat 64 176)) (E.load 0 96 8)) = _
    have e96 : E.load 0 96 8 = tO m i 64 := by
      rw [L 96 (by decide), show R m + BitVec.ofNat 64 96 = SP m + BitVec.ofNat 64 80 from (sp_r m 80).symm]
      exact hX.ft.fk.ws (80, tO m i 64) (by unfold tF; exact List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hrdx, mul_lit (by omega) (by decide) (by omega), e96]
    simp only [BinOp.apply, low_W64, ext_W64, tO, secA]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  have hmsg : bytesOf st1.data.dmem (secA (sT m i) c) 16 = bytesOf m.dmem (secA (sT m i) c) 16 :=
    tuple_lo hpre hP hX.sh.sb hf1 (fun q hq => by
      have h := stk_wy hpre (by decide) (by decide) hq
      exact ⟨h.1, h.2.1⟩) hso
  refine th_callS (oo := 896) (oa := 2240) (ms := secA (sT m i) c) (n := 16) hpre hP hX.sh hf1
    (fun q hq => stk_wy hpre (by decide) (by decide) hq) hk1 hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    (by decide) (by decide) (by decide) (by decide)
    ((mapped_shift tM (o := 64 + 176 * c + 160) hso).of_kept (hkm.trans hk1)) (by rw [hms]; omega)
    (by rw [hms]; omega) ((reg_of hm1 di).trans ((eval_ptr rfl 912).trans (sp_r m 896).symm))
    ((reg_of hm1 si).trans hX.ft.fk.rbp) ((reg_of hm1 dx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm))
    hcx (reg_of hm1 r8) hth hpc1 fun st2 hpc2 hsh2 hout hcs hf2 => .done _ ?_
  have hfB : SameOutside st1.data.dmem st2.data.dmem (WZ m [(0, 912, 928)]) := hf2.mono fun q hq => by
    rcases hq with hq | hq
    · exact .inl ⟨(0, 912, 928), by simp, by dsimp only; omega, by dsimp only; omega⟩
    · exact .inr (.inl (by omega))
  have hfA : SameOutside st.data.dmem st2.data.dmem (WZ m [(0, 8, 16), (0, 40, 48), (0, 64, 72), (0, 2256, 2288),
      (0, 912, 928)]) :=
    (hf1.trans hfB).mono fun q hq => by
      rcases hq with hq | hq
      · exact wz_of_wy (by decide) hq
      · rcases hq with hq | hq
        · exact wz_of_wy (by decide) hq
        · exact .inr hq
  have W : ∀ o, o + 8 ≤ 3392 → word st1.data.dmem (R m + BitVec.ofNat 64 o) =
      (loadSym w654b.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 3392) (by rw [rg]; rfl) rfl ho
  have hft := hX.ft
  have hFm : FTm m i c st2.data.dmem := ftm_wz hpre hfA ⟨hft.fk.ws, hft.fk.lv, hft.lt, hft.tr, hft.lf, hft.rt⟩
    (by decide) (by decide) (by decide) (by decide)
  have R : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q := hcs
  refine ⟨hpc2, hsh2, ⟨⟨hFm.ws, hFm.lv,
    (R .rbp rfl).trans ((reg_all hm1 kp (q := .rbp) (by simp)).trans hft.fk.rbp),
    (R .r13 rfl).trans ((reg_of hm1 r13).trans ((eval_ptr rfl 912).trans (sp_r m 896).symm))⟩, hFm.lt, hFm.tr, hFm.lf,
    hFm.rt, (R .rbx rfl).trans ((reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)),
    (R .r15 rfl).trans ((reg_of hm1 r15).trans ((eval_ptr rfl 272).trans (sp_r m 256).symm))⟩, ?_, ?_,
    (R .r12 rfl).trans ((reg_all hm1 kp (q := .r12) (by simp)).trans hX.r12)⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> dsimp only
    · rw [word_wz hpre hfB (by decide), sp_r, W 40 (by decide), l40]
      exact hlv
    · rw [word_wz hpre hfB (by decide), sp_r, W 64 (by decide), l64b]
      exact hrdx
  · rw [hout, hAd, hmsg]
    rfl

end

end X86.Pilot.NewCall0SSteps32
