module

public import X86.Pilot.NewCall0SSteps22
public import X86.Pilot.NewCall0XSteps5
import all X86.Pilot.NewCall0W3
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): a chain step

`s917`: the value at 176 copied to 208, `f + 1` at 24, the step's address at 2240 (layer `l`, the layer's tree and
leaf, type 0, chain `c`, position `f`), then `th(seed, ADRS, value)` into 176 (`th_callS`): the value after the step.
-/

namespace X86.Pilot.NewCall0SSteps23

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.ADCallees X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit4 X86.Pilot.NewCall0SKit6
  X86.Pilot.NewCall0SKit7 X86.Pilot.NewCall0SKit12 X86.Pilot.NewCall0SKit13 X86.Pilot.NewCall0SBytes
  X86.Pilot.NewCall0SSteps7 X86.Pilot.NewCall0SSteps13 X86.Pilot.NewCall0SSteps14 X86.Pilot.NewCall0W3

@[expose] public section

theorem bytes_adrs5 (d : DataMem) (a : BitVec 64) :
    bytesOf d a 32 = bytesOf d a 4 ++ bytesOf d (a + BitVec.ofNat 64 4) 4 ++ bytesOf d (a + BitVec.ofNat 64 8) 8 ++
      bytesOf d (a + BitVec.ofNat 64 16) 4 ++ bytesOf d (a + BitVec.ofNat 64 20) 4 ++
      bytesOf d (a + BitVec.ofNat 64 24) 4 ++ bytesOf d (a + BitVec.ofNat 64 28) 4 := by
  rw [← bytesOf_add d a 4 4, ← bytesOf_add d a 8 8, ← bytesOf_add d a 16 4, ← bytesOf_add d a 20 4,
    ← bytesOf_add d a 24 4, ← bytesOf_add d a 28 4]

/-- **An address from its seven words' bytes**. -/
theorem adrs_eq5 {d : DataMem} {a : BitVec 64} {L T t K A B : Nat} (h0 : bytesOf d a 4 = be32 L)
    (h1 : bytesOf d (a + BitVec.ofNat 64 4) 4 = [0, 0, 0, 0]) (h2 : bytesOf d (a + BitVec.ofNat 64 8) 8 = be64 T)
    (h3 : bytesOf d (a + BitVec.ofNat 64 16) 4 = be32 t) (h4 : bytesOf d (a + BitVec.ofNat 64 20) 4 = be32 K)
    (h5 : bytesOf d (a + BitVec.ofNat 64 24) 4 = be32 A) (h6 : bytesOf d (a + BitVec.ofNat 64 28) 4 = be32 B) :
    bytesOf d a 32 = adrs L T t K A B := by
  rw [bytes_adrs5, h0, h1, h2, h3, h4, h5, h6]
  rfl

/-- A byte of the low 32 bits. -/
theorem byteOf_low32 {x y : BitVec 64} (h : x.toNat % 2 ^ 32 = y.toNat) {t : Nat} (ht : t < 4) :
    byteOf x t = byteOf y t := by
  rw [byteOf_mod, byteOf_mod, ← NewCall0XKit11.nmod32 _ _ ht, h]

theorem tz4 : (List.range 4).map (byteOf (UnOp.apply .trunc .W32 0)) = [0, 0, 0, 0] := by decide
theorem tz0 : (List.range 4).map (byteOf (UnOp.apply .trunc .W32 0)) = be32 0 := by decide

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [AllocModel] in
/-- The chain's value one step further. -/
theorem chP_succ {l c f : Nat} (hlo : dgt (enL m i l) c ≤ f) :
    NewCall0SCuts.chP m i l c (f + 1) =
      thS (seedB m.dmem (sT m i)) (adrs l (trS m i l) 0 (lfS m i l) c f) (NewCall0SCuts.chP m i l c f) := by
  unfold NewCall0SCuts.chP
  dsimp only
  rw [show f + 1 - dgt (enL m i l) c = f - dgt (enL m i l) c + 1 by omega, List.range'_1_concat, List.foldl_append,
    List.foldl_cons, List.foldl_nil, show dgt (enL m i l) c + (f - dgt (enL m i l) c) = f by omega]

theorem en_wz (hpre : Pre m) {l c : Nat} {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' (WZ m lim)) {o : Nat} (hc : c ≤ 64) (hl : offLim o 1024 lim = true)
    (h : EnAt m i l d (SP m + BitVec.ofNat 64 o) c) : EnAt m i l d' (SP m + BitVec.ofNat 64 o) c := fun c' hc' => by
  have e : SP m + BitVec.ofNat 64 o + BitVec.ofNat 64 (16 * c') = SP m + BitVec.ofNat 64 (o + 16 * c') := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e, bytes_wz hpre hf (offLim_sub hl (Nat.le_add_right _ _) (by omega)), ← e]
  exact h c' hc'

/-- **A chain step** (917 to 938). -/
theorem s917 {k : Nat} (hp : Placed code k)
    (hth : Spec (Labels.label X86.Code.F.Hash_th.sym) HashTh.Pre HashTh.Post) : S917 k := by
  intro m hpre hP i d0 ⟨l, c, f⟩ st hX
  dsimp only at hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkm := hX.sh.sb.cf.kept
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  have hf3 := hX.cs.hi
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 938)).toBitVec
  have hwf : E.WF := env0 hpre hkm _
  have hm : Match E S917 st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 224), (.r14, .ptr 0 2256), (.r15, .ptr 0 192),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.cs.r12.trans (sp_r m 208)).trans (eval_ptr rfl 224).symm,
        (hX.cs.r14.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm,
        (hX.cs.r15.trans (sp_r m 176)).trans (eval_ptr rfl 192).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w917_ok with kp cx dx si di sp r8 r12 r14 r15 ra l84 l80 l76 l72 l64 l60 l56 m240 m232 m224 m40 ww rg
  walk_open hp w917 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16), (0, 40, 48), (0, 224, 248), (0, 2256, 2288)]) :=
    frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  obtain ⟨hmR1, -⟩ := mapR hpre (hkm.trans hk1)
  have L : ∀ o, o + 8 ≤ 3392 → E.load 0 o 8 = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmR ho
  have W : ∀ o, o + 8 ≤ 3392 → word st1.data.dmem (R m + BitVec.ofNat 64 o) = (loadSym w917.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 3392) (by rw [rg]; rfl) rfl ho
  have fld : ∀ off w, w ≤ 8 → off + w ≤ 3392 → bytesOf st1.data.dmem (R m + BitVec.ofNat 64 off) w =
      (List.range w).map (byteOf ((loadSym w917.S0.mem 0 off w).eval E)) := fun off w hw ho => by
    rw [bytes_wordN hw (mapped_shift hmR1 ho), match_wordN hm1 hwf (r := 0) (by rw [rg]; rfl) rfl ho hw]
  have ra : ∀ o, SP m + BitVec.ofNat 64 2240 + BitVec.ofNat 64 o = R m + BitVec.ofNat 64 (2256 + o) := fun o => by
    rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
  have n4 : ∀ o, o + 4 ≤ 3392 → (List.range 4).map (byteOf (wordN st.data.dmem (R m + BitVec.ofNat 64 o) 4)) =
      bytesOf st.data.dmem (R m + BitVec.ofNat 64 o) 4 := fun o ho =>
    (bytes_wordN (by decide) (mapped_shift hmR ho)).symm
  have hAd : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 2240) 32 = adrs l (trS m i l) 0 (lfS m i l) c f := by
    refine adrs_eq5 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [sp_r, fld 2256 4 (by decide) (by decide), l56]
      show (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (st.data.regs.get64 .rbx))) = _
      have e := hX.cs.ck.kf.ly
      rw [sp_r] at e
      have hb := hX.cs.rbx
      rw [sp_r] at hb
      rw [List.map_congr_left fun t ht => (NewCall0XKit11.byteOf_trunc32 _ (List.mem_range.mp ht)).trans
        (byteOf_low32 hb (List.mem_range.mp ht))]
      exact (n4 88 (by decide)).trans e
    · rw [ra, fld 2260 4 (by decide) (by decide), l60]
      show (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (st.data.regs.get64 .rdi))) = _
      rw [hX.cs.rdi]
      exact tz4
    · rw [ra, fld 2264 8 (by decide) (by decide), l64]
      show (List.range 8).map (byteOf (st.data.regs.get64 .r8)) = _
      rw [hX.cs.r8]
      have e := hX.cs.ck.kf.tr
      rw [sp_r] at e ⊢
      exact (bytes8 (mapped_shift hmR (o := 32) (by decide))).symm.trans e
    · rw [ra, fld 2272 4 (by decide) (by decide), l72]
      show (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (st.data.regs.get64 .rdi))) = _
      rw [hX.cs.rdi]
      exact tz0
    · rw [ra, fld 2276 4 (by decide) (by decide), l76]
      show (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (st.data.regs.get64 .r13))) = _
      have e := hX.cs.ck.kf.lf
      rw [sp_r] at e
      have hb := hX.cs.r13
      rw [sp_r] at hb
      rw [List.map_congr_left fun t ht => (NewCall0XKit11.byteOf_trunc32 _ (List.mem_range.mp ht)).trans
        (byteOf_low32 hb (List.mem_range.mp ht))]
      exact (n4 104 (by decide)).trans e
    · rw [ra, fld 2280 4 (by decide) (by decide), l80]
      show (List.range 4).map (byteOf (E.load 0 64 4)) = _
      rw [load_eqN (r := 0) rfl hmR (by decide)]
      have e := hX.cs.cbe
      rw [sp_r] at e
      exact (n4 64 (by decide)).trans e
    · rw [ra, fld 2284 4 (by decide) (by decide), l84]
      show (List.range 4).map (byteOf (UnOp.apply .byteSwap .W32 (st.data.regs.get64 .rax))) = _
      rw [be32_swap, hX.rax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hV : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 208) 16 = NewCall0SCuts.chP m i l c f := by
    rw [bytes16 (by rw [sp_r]; exact mapped_shift hmR1 (by decide)), sp_r, BitVec.add_assoc, ← BitVec.ofNat_add,
      W 224 (by decide), W 232 (by decide), m224, m232]
    show lo8 (E.load 0 192 8) ++ lo8 (E.load 0 200 8) = _
    rw [L 192 (by decide), L 200 (by decide), ← hX.v, bytes16 (by rw [sp_r]; exact mapped_shift hmR (by decide)), sp_r,
      BitVec.add_assoc, ← BitVec.ofNat_add]
  refine th_callS (oo := 176) (oa := 2240) (ms := SP m + BitVec.ofNat 64 208) (n := 16) hpre hP hX.sh hf1
    (fun q hq => stk_wy hpre (by decide) (by decide) hq) hk1 hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    (by decide) (by decide) (by decide) (by decide) (by rw [sp_r]; exact mapped_shift hmR1 (by decide))
    (by rw [sp_r, r_off hpre (by decide)]; omega) (.inl (by rw [sp_r, r_off hpre (by decide)]; omega))
    ((reg_of hm1 di).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm)) ((reg_of hm1 si).trans hX.cs.rbp)
    ((reg_of hm1 dx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm))
    ((reg_of hm1 cx).trans ((eval_ptr rfl 224).trans (sp_r m 208).symm)) (reg_of hm1 r8) hth hpc1
    fun st2 hpc2 hsh2 hout hcs hf2 => .done _ ?_
  have hfA : SameOutside st.data.dmem st2.data.dmem
      (WZ m [(0, 8, 16), (0, 40, 48), (0, 224, 248), (0, 2256, 2288), (0, 192, 208)]) :=
    (hf1.trans hf2).mono fun q hq => by
      rcases hq with hq | hq
      · exact wz_of_wy (by decide) hq
      · rcases hq with hq | hq
        · exact .inl ⟨(0, 192, 208), by simp, by dsimp only; omega, by dsimp only; omega⟩
        · exact .inr (.inl (by omega))
  have h24 : word st2.data.dmem (SP m + BitVec.ofNat 64 24) = BitVec.ofNat 64 (f + 1) := by
    rw [sp_r, hf2.word fun j hj h => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, r_off hpre (by omega)] at h
      omega, W 40 (by decide), m40]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1) = _
    rw [hX.rax, NewCall0XSteps5.add_lit]
  have R : ∀ q ∈ [Reg64.rbp, .rbx, .r13], st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (hcs .rbp rfl).trans (reg_all hm1 kp (q := .rbp) (by simp))
    · exact (hcs .rbx rfl).trans (reg_all hm1 kp (q := .rbx) (by simp))
    · exact (hcs .r13 rfl).trans (reg_all hm1 kp (q := .r13) (by simp))
  refine ⟨hpc2, hsh2, ⟨⟨lf_wz hpre hfA hX.cs.ck.lf (by decide) (by decide),
    kf_wz hpre hfA hX.cs.ck.kf (by decide) (by decide) (by decide), hX.cs.ck.cw,
    dg_wz hpre hfA (by decide) hX.cs.ck.dg,
    ws_wz hpre hfA hX.cs.ck.ws (by simp only [List.all_cons, List.all_nil, Bool.and_true]; decide),
    by rw [bytes_wz hpre hfA (by decide)]; exact hX.cs.ck.cb⟩, hX.cs.lt, hX.cs.lo, hX.cs.hi,
    en_wz hpre hfA (Nat.le_of_lt hX.cs.lt) (by decide) hX.cs.en,
    ws_wz hpre hfA hX.cs.ws (by simp only [List.all_cons, List.all_nil, Bool.and_true]; decide),
    by rw [bytes_wz hpre hfA (by decide)]; exact hX.cs.cbe, (R .rbp (by simp)).trans hX.cs.rbp,
    by rw [R .rbx (by simp), hfA.wordN (off_wz hpre (by decide))]; exact hX.cs.rbx,
    by rw [R .r13 (by simp), hfA.wordN (off_wz hpre (by decide))]; exact hX.cs.r13,
    (hcs .r12 rfl).trans ((reg_of hm1 r12).trans ((eval_ptr rfl 224).trans (sp_r m 208).symm)),
    (hcs .r14 rfl).trans ((reg_of hm1 r14).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)),
    (hcs .r15 rfl).trans ((reg_of hm1 r15).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm))⟩,
    by rw [hout, hAd, hV, chP_succ hX.cs.lo]; rfl, fun p hp => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact h24

end

end X86.Pilot.NewCall0SSteps23
