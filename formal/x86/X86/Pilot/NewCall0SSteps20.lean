module

public import X86.Pilot.NewCall0SKit13
public import X86.Pilot.NewCall0SSteps13
import all X86.Pilot.NewCall0W4
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): a layer tree's node hash

`s1123`: the node's address at 2240 (layer `l`, the layer's tree, type 2, height `z`, index `leaf / 2^z`), then
`th(seed, ADRS, children)` into 144 (`th_callS`).
-/

namespace X86.Pilot.NewCall0SSteps20

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.ADCallees X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit6 X86.Pilot.NewCall0SKit7
  X86.Pilot.NewCall0SKit12 X86.Pilot.NewCall0SKit13 X86.Pilot.NewCall0SBytes X86.Pilot.NewCall0SSteps7
  X86.Pilot.NewCall0SSteps13 X86.Pilot.NewCall0W4

@[expose] public section

theorem bytes_adrs2 (d : DataMem) (a : BitVec 64) :
    bytesOf d a 32 = bytesOf d a 4 ++ bytesOf d (a + BitVec.ofNat 64 4) 4 ++ bytesOf d (a + BitVec.ofNat 64 8) 8 ++
      bytesOf d (a + BitVec.ofNat 64 16) 8 ++ bytesOf d (a + BitVec.ofNat 64 24) 4 ++
      bytesOf d (a + BitVec.ofNat 64 28) 4 := by
  rw [← bytesOf_add d a 4 4, ← bytesOf_add d a 8 8, ← bytesOf_add d a 16 8, ← bytesOf_add d a 24 4,
    ← bytesOf_add d a 28 4]

/-- **An address from its fields**, the type and its first word together. -/
theorem adrs_eq2 {d : DataMem} {a : BitVec 64} {L T t K A B : Nat} (h0 : bytesOf d a 4 = be32 L)
    (h1 : bytesOf d (a + BitVec.ofNat 64 4) 4 = [0, 0, 0, 0]) (h2 : bytesOf d (a + BitVec.ofNat 64 8) 8 = be64 T)
    (h3 : bytesOf d (a + BitVec.ofNat 64 16) 8 = be32 t ++ be32 K)
    (h4 : bytesOf d (a + BitVec.ofNat 64 24) 4 = be32 A) (h5 : bytesOf d (a + BitVec.ofNat 64 28) 4 = be32 B) :
    bytesOf d a 32 = adrs L T t K A B := by
  rw [bytes_adrs2, h0, h1, h2, h3, h4, h5]
  simp only [adrs, List.append_assoc]

theorem tcur_succ (d : DataMem) (T : BitVec 64) (l : Nat) (lf : List UInt8) (n : Nat) :
    tcur d T l lf (n + 1) = tnode d T l (n + 1) (lfL d T l / 2 ^ (n + 1))
      ((tkids d T l (tcur d T l lf n) n).1 ++ (tkids d T l (tcur d T l lf n) n).2) := by
  rw [tcur, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem z4 : (List.range 4).map (byteOf (BitVec.ofNat 64 0)) = [0, 0, 0, 0] := by decide
theorem t2 : (List.range 8).map (byteOf (BitVec.ofNat 64 33554432)) = be32 2 ++ be32 0 := by decide

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A layer tree's node hash** (1123 to 1138). -/
theorem s1123 {k : Nat} (hp : Placed code k)
    (hth : Spec (Labels.label X86.Code.F.Hash_th.sym) HashTh.Pre HashTh.Post) : S1123 k := by
  intro m hpre hP i d0 ⟨l, z⟩ st hX
  dsimp only at hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkm := hX.sh.sb.cf.kept
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  have hl3 : l < 3 := hX.tz.tk.lf.lt
  have hz1 : 1 ≤ z := hX.tz.lo
  have hzl : z ≤ hL l := hX.tz.hi
  have hz10 := hL_le l
  have hlf : lfS m i l < 2 ^ 10 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) hz10)
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1138)).toBitVec
  have hwf : E.WF := env0 hpre hkm _
  have hm : Match E S1123 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w1123_ok with cs kp ax cx dx si di sp r8 ra l84 l80 l72 l64 l60 l56 ww rg
  walk_open hp w1123 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16), (0, 2256, 2288)]) :=
    frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  obtain ⟨hmR1, -⟩ := mapR hpre (hkm.trans hk1)
  have w72 : E.load 0 72 8 = sT m i := by
    rw [load_eq (r := 0) rfl hmR (by decide), show R m + BitVec.ofNat 64 72 = SP m + BitVec.ofNat 64 56 from
      (sp_r m 56).symm]
    exact hX.tz.tk.lf.ws (56, sT m i) List.mem_cons_self
  have fld : ∀ off w, w ≤ 8 → off + w ≤ 3392 → bytesOf st1.data.dmem (R m + BitVec.ofNat 64 off) w =
      (List.range w).map (byteOf ((loadSym w1123.S0.mem 0 off w).eval E)) := fun off w hw ho => by
    rw [bytes_wordN hw (mapped_shift hmR1 ho), match_wordN hm1 hwf (r := 0) (by rw [rg]; rfl) rfl ho hw]
  have ra : ∀ o, SP m + BitVec.ofNat 64 2240 + BitVec.ofNat 64 o = R m + BitVec.ofNat 64 (2256 + o) := fun o => by
    rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hAd : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 2240) 32 =
      adrs l (trL m.dmem (sT m i) l) 2 0 z (lfL m.dmem (sT m i) l / 2 ^ z) := by
    refine adrs_eq2 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [sp_r, fld 2256 4 (by decide) (by decide), l56]
      show (List.range 4).map (byteOf (E.load 0 88 4)) = _
      rw [load_eqN (r := 0) rfl hmR (by decide)]
      have e := hX.tz.tk.kf.ly
      rw [sp_r] at e
      exact (bytes_wordN (by decide) (mapped_shift hmR (o := 88) (by decide))).symm.trans e
    · rw [ra, fld 2260 4 (by decide) (by decide), l60]
      exact z4
    · rw [ra, fld 2264 8 (by decide) (by decide), l64]
      show (List.range 8).map (byteOf (E.load 0 32 8)) = _
      rw [load_eq (r := 0) rfl hmR (by decide)]
      have e := hX.tz.tk.kf.tr
      rw [sp_r] at e
      exact (bytes8 (mapped_shift hmR (o := 32) (by decide))).symm.trans e
    · rw [ra, fld 2272 8 (by decide) (by decide), l72]
      exact t2
    · rw [ra, fld 2280 4 (by decide) (by decide), l80]
      show (List.range 4).map (byteOf (UnOp.apply .byteSwap .W32 (st.data.regs.get64 .r12))) = _
      rw [be32_swap, hX.tz.r12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · rw [ra, fld 2284 4 (by decide) (by decide), l84]
      show (List.range 4).map (byteOf (UnOp.apply .byteSwap .W32 (BinOp.apply .shr .W64
        (st.data.regs.get64 .r13) (st.data.regs.get64 .r12)))) = _
      rw [be32_swap, hX.tz.tk.r13, hX.tz.r12, NewCall0XKit11.shr_nat (by omega) (by omega),
        Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
      rfl
  have hM320 : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 320) 32 = (tch m i l z).1 ++ (tch m i l z).2 := by
    rw [bytes_walk hpre hf1 (by decide)]
    exact hX.ch
  refine th_callS (oo := 144) (oa := 2240) (ms := SP m + BitVec.ofNat 64 320) (n := 32) hpre hP hX.sh hf1
    (fun q hq => stk_wy hpre (by decide) (by decide) hq) hk1 hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    (by decide) (by decide) (by decide) (by decide) (by rw [sp_r]; exact mapped_shift hmR1 (by decide))
    (by rw [sp_r, r_off hpre (by decide)]; omega) (.inl (by rw [sp_r, r_off hpre (by decide)]; omega))
    ((reg_of hm1 di).trans ((eval_ptr rfl 160).trans (sp_r m 144).symm)) ((reg_of hm1 si).trans w72)
    ((reg_of hm1 dx).trans hX.tz.tk.rbx)
    ((reg_of hm1 cx).trans ((eval_ptr rfl 336).trans (sp_r m 320).symm)) (reg_of hm1 r8) hth hpc1
    fun st2 hpc2 hsh2 hout hcs hf2 => .done _ ?_
  have hfA : SameOutside st.data.dmem st2.data.dmem (WZ m [(0, 8, 16), (0, 2256, 2288), (0, 160, 176)]) :=
    (hf1.trans hf2).mono fun q hq => by
      rcases hq with hq | hq
      · exact wz_of_wy (by decide) hq
      · rcases hq with hq | hq
        · exact .inl ⟨(0, 160, 176), by simp, by dsimp only; omega, by dsimp only; omega⟩
        · exact .inr (.inl (by omega))
  have e : tcur m.dmem (sT m i) l (lfB m i l) z = thB (seedB m.dmem (sT m i) ++
      adrs l (trL m.dmem (sT m i) l) 2 0 z (lfL m.dmem (sT m i) l / 2 ^ z) ++
        ((tch m i l z).1 ++ (tch m i l z).2)) := by
    obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
    rw [tcur_succ]
    simp only [tch, Nat.add_sub_cancel]
    rfl
  have R : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    (hcs q hq).trans (reg_cs hm1 cs hq)
  refine ⟨hpc2, hsh2, ⟨⟨lf_wz hpre hfA hX.tz.tk.lf (by decide) (by decide),
    kf_wz hpre hfA hX.tz.tk.kf (by decide) (by decide) (by decide), hX.tz.tk.cw,
    ws_wz hpre hfA hX.tz.tk.ws (by simp only [List.all_cons, List.all_nil, Bool.and_true]; decide),
    (R .r13 rfl).trans hX.tz.tk.r13, (R .rbp rfl).trans hX.tz.tk.rbp, (R .r14 rfl).trans hX.tz.tk.r14,
    (R .rbx rfl).trans hX.tz.tk.rbx⟩, hX.tz.lo, hX.tz.hi, (R .r12 rfl).trans hX.tz.r12,
    (R .r15 rfl).trans hX.tz.r15⟩, by rw [hout, hAd, hM320, e]⟩

end

end X86.Pilot.NewCall0SSteps20
