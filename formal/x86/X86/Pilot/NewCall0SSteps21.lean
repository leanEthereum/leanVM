module

public import X86.Pilot.NewCall0SSteps19
import all X86.Pilot.NewCall0W3
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): the FORS key

`s761`: the key's address at 1216 (layer 0, the key's tree and leaf, type 4), then `th(seed, ADRS, roots)` over the
roots' copy at 2240 into 784 (`th_callS`).
-/

namespace X86.Pilot.NewCall0SSteps21

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.ADCallees X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit6 X86.Pilot.NewCall0SKit7
  X86.Pilot.NewCall0SKit12 X86.Pilot.NewCall0SKit13 X86.Pilot.NewCall0SBytes X86.Pilot.NewCall0SSteps7
  X86.Pilot.NewCall0SSteps19 X86.Pilot.NewCall0W3

@[expose] public section

theorem bytes_adrs3 (d : DataMem) (a : BitVec 64) :
    bytesOf d a 32 = bytesOf d a 8 ++ bytesOf d (a + BitVec.ofNat 64 8) 8 ++ bytesOf d (a + BitVec.ofNat 64 16) 4 ++
      bytesOf d (a + BitVec.ofNat 64 20) 4 ++ bytesOf d (a + BitVec.ofNat 64 24) 8 := by
  rw [← bytesOf_add d a 8 8, ← bytesOf_add d a 16 4, ← bytesOf_add d a 20 4, ← bytesOf_add d a 24 8]

/-- **An address from its fields**, its last two words together. -/
theorem adrs_eq3 {d : DataMem} {a : BitVec 64} {L T t K A B : Nat} (h0 : bytesOf d a 8 = be32 L ++ [0, 0, 0, 0])
    (h1 : bytesOf d (a + BitVec.ofNat 64 8) 8 = be64 T) (h2 : bytesOf d (a + BitVec.ofNat 64 16) 4 = be32 t)
    (h3 : bytesOf d (a + BitVec.ofNat 64 20) 4 = be32 K)
    (h4 : bytesOf d (a + BitVec.ofNat 64 24) 8 = be32 A ++ be32 B) : bytesOf d a 32 = adrs L T t K A B := by
  rw [bytes_adrs3, h0, h1, h2, h3, h4]
  simp only [adrs, List.append_assoc]

theorem z8 : (List.range 8).map (byteOf (BitVec.ofNat 64 0)) = be32 0 ++ be32 0 := by decide
theorem t4 : (List.range 4).map (byteOf (BitVec.ofNat 64 67108864)) = be32 4 := by decide

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [AllocModel] [XHost] in
/-- The first `n` roots as one list. -/
theorem rt_flat {d : DataMem} {a : BitVec 64} : ∀ n, RtAt m i d a n →
    bytesOf d a (16 * n) = (List.range n).flatMap fun c => fcur m.dmem (sT m i) c 10
  | 0, _ => by simp [bytesOf]
  | n + 1, h => by
    rw [show 16 * (n + 1) = 16 * n + 16 by omega, bytesOf_add, rt_flat n (fun c hc => h c (by omega)), h n (by omega),
      List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- **The FORS key** (761 to 775). -/
theorem s761 {k : Nat} (hp : Placed code k)
    (hth : Spec (Labels.label X86.Code.F.Hash_th.sym) HashTh.Pre HashTh.Post) : S761 k := by
  intro m hpre hP i d0 _ st hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkm := hX.sh.sb.cf.kept
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 775)).toBitVec
  have hwf : E.WF := env0 hpre hkm _
  have hm : Match E S761 st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 912), (.r15, .ptr 0 272),
        (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
        (hX.fk.r13.trans (sp_r m 896)).trans (eval_ptr rfl 912).symm,
        (hX.r15.trans (sp_r m 256)).trans (eval_ptr rfl 272).symm,
        (hX.rbx.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w761_ok with kp ax bx cx dx si di sp r8 r12 r13 r15 ra l56 l52 l48 l40 l32 ww rg
  walk_open hp w761 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16), (0, 1232, 1264)]) :=
    frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  obtain ⟨hmR1, -⟩ := mapR hpre (hkm.trans hk1)
  have L : ∀ o, o + 8 ≤ 3392 → E.load 0 o 8 = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmR ho
  have fld : ∀ off w, w ≤ 8 → off + w ≤ 3392 → bytesOf st1.data.dmem (R m + BitVec.ofNat 64 off) w =
      (List.range w).map (byteOf ((loadSym w761.S0.mem 0 off w).eval E)) := fun off w hw ho => by
    rw [bytes_wordN hw (mapped_shift hmR1 ho), match_wordN hm1 hwf (r := 0) (by rw [rg]; rfl) rfl ho hw]
  have ra : ∀ o, SP m + BitVec.ofNat 64 1216 + BitVec.ofNat 64 o = R m + BitVec.ofNat 64 (1232 + o) := fun o => by
    rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hAd : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 1216) 32 =
      adrs 0 (tr0 m.dmem (sT m i)) 4 (lf0 m.dmem (sT m i)) 0 0 := by
    refine adrs_eq3 ?_ ?_ ?_ ?_ ?_
    · rw [sp_r, fld 1232 8 (by decide) (by decide), l32]
      exact NewCall0SSteps19.z8
    · rw [ra, fld 1240 8 (by decide) (by decide), l40]
      show (List.range 8).map (byteOf (E.load 0 56 8)) = _
      rw [L 56 (by decide)]
      have e := hX.tr
      rw [sp_r] at e
      exact (bytes8 (mapped_shift hmR (o := 56) (by decide))).symm.trans e
    · rw [ra, fld 1248 4 (by decide) (by decide), l48]
      exact t4
    · rw [ra, fld 1252 4 (by decide) (by decide), l52]
      show (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (E.load 0 48 8))) = _
      rw [List.map_congr_left fun t ht => NewCall0XKit11.byteOf_trunc32 _ (List.mem_range.mp ht), L 48 (by decide)]
      have e := hX.lf
      rw [sp_r] at e
      exact (bytes4_word (mapped_shift hmR (o := 48) (by decide))).symm.trans e
    · rw [ra, fld 1256 8 (by decide) (by decide), l56]
      exact z8
  have hRt : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 2240) 384 =
      (List.range 24).flatMap fun c => fcur m.dmem (sT m i) c 10 := by
    rw [bytes_walk hpre hf1 (by decide)]
    exact rt_flat 24 hX.rt2
  refine th_callS (oo := 784) (oa := 1216) (ms := SP m + BitVec.ofNat 64 2240) (n := 384) hpre hP hX.sh hf1
    (fun q hq => stk_wy hpre (by decide) (by decide) hq) hk1 hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    (by decide) (by decide) (by decide) (by decide) (by rw [sp_r]; exact mapped_shift hmR1 (by decide))
    (by rw [sp_r, r_off hpre (by decide)]; omega) (.inl (by rw [sp_r, r_off hpre (by decide)]; omega))
    ((reg_of hm1 di).trans ((eval_ptr rfl 800).trans (sp_r m 784).symm)) ((reg_of hm1 si).trans hX.fk.rbp)
    ((reg_of hm1 dx).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm))
    ((reg_of hm1 cx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)) (reg_of hm1 r8) hth hpc1
    fun st2 hpc2 hsh2 hout hcs hf2 => .done _ ?_
  have hfA : SameOutside st.data.dmem st2.data.dmem (WZ m [(0, 8, 16), (0, 1232, 1264), (0, 800, 816)]) :=
    (hf1.trans hf2).mono fun q hq => by
      rcases hq with hq | hq
      · exact wz_of_wy (by decide) hq
      · rcases hq with hq | hq
        · exact .inl ⟨(0, 800, 816), by simp, by dsimp only; omega, by dsimp only; omega⟩
        · exact .inr (.inl (by omega))
  refine ⟨hpc2, hsh2,
    ⟨ws_wz hpre hfA hX.fk.ws (by simp only [tF, List.all_cons, List.all_nil, Bool.and_true]; decide),
      lv_wz hpre hfA (by decide) hX.fk.lv,
      (hcs .rbp rfl).trans ((reg_all hm1 kp (q := .rbp) (by simp)).trans hX.fk.rbp),
      (hcs .r13 rfl).trans ((reg_of hm1 r13).trans ((eval_ptr rfl 912).trans (sp_r m 896).symm))⟩,
    by rw [hout, hAd, hRt]; rfl,
    (hcs .rbx rfl).trans ((reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)),
    (hcs .r12 rfl).trans ((reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)),
    (hcs .r15 rfl).trans ((reg_of hm1 r15).trans ((eval_ptr rfl 272).trans (sp_r m 256).symm))⟩

end

end X86.Pilot.NewCall0SSteps21
