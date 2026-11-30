module

public import X86.Pilot.NewCall0SKit13
public import X86.Pilot.NewCall0SSteps12
import all X86.Pilot.NewCall0W2
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): a FORS node's hash

`s720`: the node's address at 2240 (layer 0, the key's tree and leaf, type 3, height `z`, index
`c 2^(10 - z) + leaf / 2^z`), then `th(seed, ADRS, children)` into 896 (`th_callS`).
-/

namespace X86.Pilot.NewCall0SSteps19

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.ADCallees X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit6 X86.Pilot.NewCall0SKit7
  X86.Pilot.NewCall0SKit12 X86.Pilot.NewCall0SKit13 X86.Pilot.NewCall0SBytes X86.Pilot.NewCall0SSteps7
  X86.Pilot.NewCall0SSteps12 X86.Pilot.NewCall0W2

@[expose] public section

theorem z8 : (List.range 8).map (byteOf (BitVec.ofNat 64 0)) = be32 0 ++ [0, 0, 0, 0] := by decide
theorem t3 : (List.range 4).map (byteOf (BitVec.ofNat 64 50331648)) = be32 3 := by decide

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A FORS node's hash** (720 to 740). -/
theorem s720 {k : Nat} (hp : Placed code k)
    (hth : Spec (Labels.label X86.Code.F.Hash_th.sym) HashTh.Pre HashTh.Post) : S720 k := by
  intro m hpre hP i d0 ⟨c, z⟩ st hX
  dsimp only at hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkm := hX.sh.sb.cf.kept
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  have hc24 := hX.fz.ft.lt
  have hz1 := hX.fz.lo
  have hz10 := hX.fz.hi
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 740)).toBitVec
  have hwf : E.WF := env0 hpre hkm _
  have hm : Match E S720 st.data := by
    have h0 : Match E (init [3392] [(.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.rbx.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w720_ok with kp ax bx cx dx si di bp sp r8 r13 r15 ra l84 l80 l76 l72 l64 l56 ww rg
  walk_open hp w720 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16), (0, 2256, 2288)]) :=
    frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  obtain ⟨hmR1, -⟩ := mapR hpre (hkm.trans hk1)
  have L : ∀ o, o + 8 ≤ 3392 → E.load 0 o 8 = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmR ho
  have Ws : ∀ p ∈ [(16, BitVec.ofNat 64 (10 - z)), (24, BitVec.ofNat 64 (leafS m.dmem (sT m i) c)),
      (48, BitVec.ofNat 64 c), (72, fpA (sT m i) c 0)], word st.data.dmem (R m + BitVec.ofNat 64 (16 + p.1)) = p.2 :=
    fun p hp => by rw [← sp_r]; exact hX.fz.ws p hp
  have w32 : E.load 0 32 8 = BitVec.ofNat 64 (10 - z) := (L 32 (by decide)).trans (Ws (16, _) List.mem_cons_self)
  have w40 : E.load 0 40 8 = BitVec.ofNat 64 (leafS m.dmem (sT m i) c) :=
    (L 40 (by decide)).trans (Ws (24, _) (List.mem_cons_of_mem _ List.mem_cons_self))
  have w64 : E.load 0 64 8 = BitVec.ofNat 64 c :=
    (L 64 (by decide)).trans (Ws (48, _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have w72 : E.load 0 72 8 = sT m i := by
    rw [L 72 (by decide), show R m + BitVec.ofNat 64 72 = SP m + BitVec.ofNat 64 56 from (sp_r m 56).symm]
    exact hX.fz.ft.ws (56, sT m i) (by simp [tF])
  have fld : ∀ off w, w ≤ 8 → off + w ≤ 3392 → bytesOf st1.data.dmem (R m + BitVec.ofNat 64 off) w =
      (List.range w).map (byteOf ((loadSym w720.S0.mem 0 off w).eval E)) := fun off w hw ho => by
    rw [bytes_wordN hw (mapped_shift hmR1 ho), match_wordN hm1 hwf (r := 0) (by rw [rg]; rfl) rfl ho hw]
  have hlf := leafS_lt m.dmem (sT m i) c
  have hpz : 2 ^ (10 - z) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
  have hcz : c * 2 ^ (10 - z) ≤ 23 * 2 ^ 9 := Nat.mul_le_mul (by omega) hpz
  have hdz : leafS m.dmem (sT m i) c / 2 ^ z ≤ leafS m.dmem (sT m i) c := Nat.div_le_self _ _
  have ra : ∀ o, SP m + BitVec.ofNat 64 2240 + BitVec.ofNat 64 o = R m + BitVec.ofNat 64 (2256 + o) := fun o => by
    rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hAd : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 2240) 32 = adrs 0 (tr0 m.dmem (sT m i)) 3
      (lf0 m.dmem (sT m i)) z (c * 2 ^ (10 - z) + leafS m.dmem (sT m i) c / 2 ^ z) := by
    refine adrs_eq ?_ ?_ ?_ ?_ ?_ ?_
    · rw [sp_r, fld 2256 8 (by decide) (by decide), l56]
      exact z8
    · rw [ra, fld 2264 8 (by decide) (by decide), l64]
      show (List.range 8).map (byteOf (E.load 0 56 8)) = _
      rw [L 56 (by decide)]
      have e := hX.fz.ft.tr
      rw [sp_r] at e
      exact (bytes8 (mapped_shift hmR (o := 56) (by decide))).symm.trans e
    · rw [ra, fld 2272 4 (by decide) (by decide), l72]
      exact t3
    · rw [ra, fld 2276 4 (by decide) (by decide), l76]
      show (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (E.load 0 48 8))) = _
      rw [List.map_congr_left fun t ht => NewCall0XKit11.byteOf_trunc32 _ (List.mem_range.mp ht), L 48 (by decide)]
      have e := hX.fz.ft.lf
      rw [sp_r] at e
      exact (bytes4_word (mapped_shift hmR (o := 48) (by decide))).symm.trans e
    · rw [ra, fld 2280 4 (by decide) (by decide), l80]
      show (List.range 4).map (byteOf (UnOp.apply .byteSwap .W32 (st.data.regs.get64 .r14))) = _
      rw [be32_swap, hX.fz.r14, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · rw [ra, fld 2284 4 (by decide) (by decide), l84]
      show (List.range 4).map (byteOf (UnOp.apply .byteSwap .W32 (BinOp.apply .add .W32
        (BinOp.apply .shr .W64 (E.load 0 40 8) (st.data.regs.get64 .r14))
        (BinOp.apply .shl .W64 (E.load 0 64 8) (E.load 0 32 8))))) = _
      rw [be32_swap, w40, w64, w32, hX.fz.r14, NewCall0XKit11.shr_nat (by omega) (by omega),
        shl_nat (by omega) (by omega), Nat.shiftRight_eq_div_pow, add32 (by omega), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  have hM320 : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 320) 32 = (fch m i c z).1 ++ (fch m i c z).2 := by
    rw [bytes_walk hpre hf1 (by decide)]
    exact hX.ch
  refine th_callS (oo := 896) (oa := 2240) (ms := SP m + BitVec.ofNat 64 320) (n := 32) hpre hP hX.sh hf1
    (fun q hq => stk_wy hpre (by decide) (by decide) hq) hk1 hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    (by decide) (by decide) (by decide) (by decide) (by rw [sp_r]; exact mapped_shift hmR1 (by decide))
    (by rw [sp_r, r_off hpre (by decide)]; omega) (.inl (by rw [sp_r, r_off hpre (by decide)]; omega))
    ((reg_of hm1 di).trans ((eval_ptr rfl 912).trans (sp_r m 896).symm)) ((reg_of hm1 si).trans w72)
    ((reg_of hm1 dx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm))
    ((reg_of hm1 cx).trans ((eval_ptr rfl 336).trans (sp_r m 320).symm)) (reg_of hm1 r8) hth hpc1
    fun st2 hpc2 hsh2 hout hcs hf2 => .done _ ?_
  have hfA : SameOutside st.data.dmem st2.data.dmem (WZ m [(0, 8, 16), (0, 2256, 2288), (0, 912, 928)]) :=
    (hf1.trans hf2).mono fun q hq => by
      rcases hq with hq | hq
      · exact wz_of_wy (by decide) hq
      · rcases hq with hq | hq
        · exact .inl ⟨(0, 912, 928), by simp, by dsimp only; omega, by dsimp only; omega⟩
        · exact .inr (.inl (by omega))
  have e : fcur m.dmem (sT m i) c z = thB (seedB m.dmem (sT m i) ++ adrs 0 (tr0 m.dmem (sT m i)) 3
      (lf0 m.dmem (sT m i)) z (c * 2 ^ (10 - z) + leafS m.dmem (sT m i) c / 2 ^ z) ++
        ((fch m i c z).1 ++ (fch m i c z).2)) := by
    obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
    rw [fcur_succ]
    simp only [fch, Nat.add_sub_cancel]
    rfl
  refine ⟨hpc2, hsh2, ⟨ftm_wz hpre hfA hX.fz.ft (by decide) (by decide) (by decide) (by decide),
    hX.fz.lo, hX.fz.hi, ws_wz hpre hfA hX.fz.ws
      (by simp only [List.all_cons, List.all_nil, Bool.and_true]; decide),
    (hcs .r14 rfl).trans ((reg_all hm1 kp (q := .r14) (by simp)).trans hX.fz.r14),
    (hcs .r12 rfl).trans ((reg_all hm1 kp (q := .r12) (by simp)).trans hX.fz.r12)⟩,
    by rw [hout, hAd, hM320, e],
    (hcs .r13 rfl).trans ((reg_of hm1 r13).trans ((eval_ptr rfl 912).trans (sp_r m 896).symm)),
    (hcs .r15 rfl).trans ((reg_of hm1 r15).trans w32),
    (hcs .rbp rfl).trans ((reg_of hm1 bp).trans w72),
    (hcs .rbx rfl).trans ((reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm))⟩

end

end X86.Pilot.NewCall0SSteps19
