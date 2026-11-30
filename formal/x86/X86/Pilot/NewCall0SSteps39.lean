module

public import X86.Pilot.NewCall0SSteps33
public import X86.Pilot.NewCall0SW565
public import X86.Pilot.NewCall0SSteps26
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): `H_msg`'s outputs, FORS's leaves and the index

`s565`: after `H_msg`'s first call its output stored at 320 and the next call (`w565a`, 549); after the second its
output at 352, the digest copied to 464, FORS's 24 leaves built at 1216 (ten bits each, `NewCall0SLeaf.horner`), the
index at 248 and 576 and the bottom leaf at 32 (`w565b`), then the leaves copied to 584 (`memcpy`, 624).
-/

namespace X86.Pilot.NewCall0SSteps39

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit7 X86.Pilot.NewCall0SKit13 X86.Pilot.NewCall0SCopy
  X86.Pilot.NewCall0SSteps4 X86.Pilot.NewCall0SSteps7 X86.Pilot.NewCall0SSteps33 X86.Pilot.NewCall0SW565
  X86.Pilot.NewCall0SLeaf

@[expose] public section

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- Frame bytes a change misses. -/
theorem keepR (hpre : Pre m) {d d' : DataMem} {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y) {o n : Nat}
    (ho : o + n ≤ 3392) (hY : ∀ q, Y q → q.toNat < (R m).toNat + o ∨ (R m).toNat + o + n ≤ q.toNat) :
    ∀ j < n, d'.get? (R m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
      d.get? (R m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
  fun j hj => hf _ fun hy => by
    have := hY _ hy
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, r_off hpre (by omega)] at this
    omega

theorem keepB (hpre : Pre m) {d d' : DataMem} {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y) {o n : Nat}
    (ho : o + n ≤ 3392) (hY : ∀ q, Y q → q.toNat < (R m).toNat + o ∨ (R m).toNat + o + n ≤ q.toNat) :
    bytesOf d' (R m + BitVec.ofNat 64 o) n = bytesOf d (R m + BitVec.ofNat 64 o) n :=
  List.map_congr_left fun j hj => by rw [keepR hpre hf ho hY j (List.mem_range.mp hj)]

theorem keepW (hpre : Pre m) {d d' : DataMem} {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y) {o : Nat}
    (ho : o + 8 ≤ 3392) (hY : ∀ q, Y q → q.toNat < (R m).toNat + o ∨ (R m).toNat + o + 8 ≤ q.toNat) :
    word d' (R m + BitVec.ofNat 64 o) = word d (R m + BitVec.ofNat 64 o) :=
  word_congr fun j hj => keepR hpre hf ho hY j hj

omit [AllocModel] in
/-- Words from equal mapped bytes. -/
theorem word_of_bytes {d d' : DataMem} {a a' : BitVec 64} (hm : Mapped d a 8) (hm' : Mapped d' a' 8)
    (h : bytesOf d' a' 8 = bytesOf d a 8) : word d' a' = word d a := by
  rw [word_eq hm', word_eq hm]
  exact congrArg (fun l => BitVec.ofNat 64 (Nat.ofBytes l)) h

omit [AllocModel] in
theorem k32_len (x : List UInt8) : (k32 x).length = 32 := by
  simp only [k32, List.length_flatMap, lo8, List.length_map, List.length_range]
  rfl

omit [AllocModel] in
theorem dgS_getD (m : MachineData) (i : Nat) {t : Nat} (ht : t < 64) :
    (dgS m i).getD t 0 = if t < 32 then (k32 (zB m.dmem (sT m i) ++ be32 0)).getD t 0
      else (k32 (zB m.dmem (sT m i) ++ be32 1)).getD (t - 32) 0 := by
  have hl := k32_len
  unfold dgS hmsgB
  split
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hl]; exact h), ← List.getD_eq_getElem?_getD]
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hl]; omega), hl,
      ← List.getD_eq_getElem?_getD]

variable [XHost]

/-- Back from the leaves' copy (624), from the second call's walk. -/
theorem fin565 {k : Nat} (hpre : Pre m) {st1 st2 : MachineState} (hkm1 : Kept m.dmem st1.data.dmem)
    (hws1 : WordsAt st1.data.dmem (SP m) (tF m i)) (hlv1 : LvAt m i st1.data.dmem (SP m + BitVec.ofNat 64 1216))
    (hdg1 : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 464) 64 = dgS m i)
    (hw32 : WordsAt st1.data.dmem (SP m) [(32, BitVec.ofNat 64 (lf0 m.dmem (sT m i)))])
    (hrbp : st1.data.regs.get64 .rbp = sT m i) (hr12 : st1.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216)
    (hr13 : st1.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 896)
    (hr15 : st1.data.regs.get64 .r15 = SP m + BitVec.ofNat 64 256) (hpc2 : st2.pc = Host.addrOf (k + 624))
    (hsh : SH m i d0 (hsR m i) st2)
    (hb : bytesOf st2.data.dmem (SP m + BitVec.ofNat 64 584) 192 =
      bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 1216) 192)
    (hcs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r)
    (hfn : SameOutside st1.data.dmem st2.data.dmem (fun q => (R m).toNat + 16 + 584 ≤ q.toNat ∧
      q.toNat < (R m).toNat + 16 + 584 + 192 ∨ (R m).toNat - 32 ≤ q.toNat ∧ q.toNat < (R m).toNat + 8))
    (hk2 : Kept st1.data.dmem st2.data.dmem) : X624 k m i d0 st2 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  obtain ⟨hmR1, -⟩ := mapR hpre hkm1
  obtain ⟨hmR2, -⟩ := mapR hpre (hkm1.trans hk2)
  have hY : ∀ q : BitVec 64, ((R m).toNat + 16 + 584 ≤ q.toNat ∧ q.toNat < (R m).toNat + 16 + 584 + 192 ∨
      (R m).toNat - 32 ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) → ∀ o n, 8 ≤ o →
      (o + n ≤ 600 ∨ 792 ≤ o) →
      q.toNat < (R m).toNat + o ∨ (R m).toNat + o + n ≤ q.toNat := fun q hq o n h1 h2 => by omega
  have kw : ∀ o, 8 ≤ o → o + 8 ≤ 3392 → (o + 8 ≤ 600 ∨ 792 ≤ o) →
      word st2.data.dmem (R m + BitVec.ofNat 64 o) = word st1.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o h1 h2 h3 => keepW hpre hfn h2 fun q hq => hY q hq o 8 h1 h3
  have hws2 : WordsAt st2.data.dmem (SP m) (tF m i) := by
    intro p hp
    have h1 : 8 ≤ 16 + p.1 ∧ 16 + p.1 + 8 ≤ 600 := by
      simp only [tF, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩
    rw [sp_r, kw _ h1.1 (by omega) (.inl h1.2), ← sp_r]
    exact hws1 p hp
  have hlv2 : LvAt m i st2.data.dmem (SP m + BitVec.ofNat 64 584) := fun c hc => by
    rw [← hlv1 c hc]
    have e := bytes_sub_eq hb (show 8 * c + 8 ≤ 192 by omega)
    refine word_of_bytes ?_ ?_ e
    · rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hmR1.shift (by omega)
    · rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hmR2.shift (by omega)
  have hlv3 : LvAt m i st2.data.dmem (SP m + BitVec.ofNat 64 1216) := fun c hc => by
    rw [← hlv1 c hc, sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact kw _ (by omega) (by omega) (by omega)
  have hw2 : WordsAt st2.data.dmem (SP m) [(32, BitVec.ofNat 64 (lf0 m.dmem (sT m i)))] := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    show word st2.data.dmem (SP m + BitVec.ofNat 64 32) = _
    rw [sp_r, kw 48 (by decide) (by decide) (by decide),
    show R m + BitVec.ofNat 64 48 = SP m + BitVec.ofNat 64 32 from (sp_r m 32).symm]
    exact hw32 (32, _) List.mem_cons_self
  exact ⟨hpc2, hsh, ⟨hws2, hlv2, (hcs .rbp rfl).trans hrbp, (hcs .r13 rfl).trans hr13⟩,
    by rw [sp_r, keepB hpre hfn (by decide) fun q hq => hY q hq _ 64 (by decide) (by decide), ← sp_r]; exact hdg1,
    hlv3, hw2,
    (hcs .r12 rfl).trans hr12, (hcs .r15 rfl).trans hr15⟩


/-- After the first call (565 to 549). -/
theorem s565a {k : Nat} (hp : Placed code k) (hpre : Pre m) {st : MachineState} (hX : X565 k m i d0 0 st) :
    Eventually (stepX) (fun st => X549 k m i d0 (0 + 1) st ∨ X624 k m i d0 st) st := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkm := hX.xj.sh.sb.cf.kept
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hkm 0
  have hm : Match E S565a st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 912), (.rbx, .lit 0), (.r15, .lit 32),
        (.rbp, .lit 1), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.xj.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
        (hX.xj.r13.trans (sp_r m 896)).trans (eval_ptr rfl 912).symm, hX.xj.rbx, hX.r15, hX.rbp,
        hX.xj.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w565a_ok with kp bx r14 r12 r13 sp ww rg cp
  walk_open hp w565a hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 336, 368)]) :=
    frR hm1 hwf ww (r := 0) rfl (by decide)
  have hfz : SameOutside st.data.dmem st1.data.dmem (WZ m [(0, 336, 368)]) := hf1.mono fun _ h => .inl h
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
  have hout : OutP m i st1.data.dmem 1 := fun j' hj' => by
    obtain rfl : j' = 0 := by omega
    rw [show 320 + 32 * 0 = 320 from rfl, sp_r, ← hX.o, sp_r]
    exact cpy_bytes fun t ht => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact NewCall0SCopy.Match.copyY hm1 cp rfl (by decide) rfl ht
  refine .done _ (.inl ⟨hpc1, ⟨sh_walk hpre hX.xj.sh hm1 hwf ww (by decide) hsp, by decide,
    ws_wz hpre hfz hX.xj.ws (by simp only [List.all_cons, List.all_nil, Bool.and_true]; decide),
    hv_walk hpre hf1 hX.xj.hv (by decide), hout,
    (reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm),
    (reg_of hm1 r13).trans ((eval_ptr rfl 912).trans (sp_r m 896).symm), reg_of hm1 bx⟩, reg_of hm1 r14⟩)

/-- After the second call (565 to 624). -/
theorem s565b {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hpre : Pre m) {st : MachineState} (hX : X565 k m i d0 1 st) :
    Eventually (stepX) (fun st => X549 k m i d0 (1 + 1) st ∨ X624 k m i d0 st) st := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkm := hX.xj.sh.sb.cf.kept
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 624)).toBitVec
  have hwf : E.WF := env0 hpre hkm _
  have hm : Match E S565b st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 912), (.rbx, .lit 32), (.r15, .lit 64),
        (.rbp, .lit 2), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.xj.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
        (hX.xj.r13.trans (sp_r m 896)).trans (eval_ptr rfl 912).symm, hX.xj.rbx, hX.r15, hX.rbp,
        hX.xj.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w565b_ok with bp r12 r13 r15 sp di si dx ra ww rg c480 c512 m96 m48 m264 m592
  walk_open hp w565b hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16), (0, 48, 56), (0, 96, 104), (0, 264, 272),
      (0, 336, 400), (0, 480, 544), (0, 592, 600), (0, 1232, 1424)]) := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hfz : SameOutside st.data.dmem st1.data.dmem (WZ m [(0, 8, 16), (0, 48, 56), (0, 96, 104), (0, 264, 272),
      (0, 336, 400), (0, 480, 544), (0, 592, 600), (0, 1232, 1424)]) := hf1.mono fun _ h => .inl h
  have hk1 := hm1.kept hwf
  obtain ⟨hmR1, -⟩ := mapR hpre (hkm.trans hk1)
  have W : ∀ o, o + 8 ≤ 3392 →
      word st1.data.dmem (R m + BitVec.ofNat 64 o) = (loadSym w565b.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 3392) (by rw [rg]; rfl) rfl ho
  have hb0 : E.base 0 = R m := Env.base_eq (b := R m) (n := 3392) rfl
  -- The digest's bytes at the entry of the walk.
  have hdg : ∀ t < 64, (E.mem0.get? (E.base 0 + BitVec.ofNat 64 (dOff t))).getD 0 = (dgS m i).getD t 0 :=
    fun t ht => by
      rw [dgS_getD m i ht, hb0]
      unfold dOff
      split
      · rename_i h
        have := hX.xj.out 0 (by decide)
        rw [show 320 + 32 * 0 = 320 from rfl] at this
        rw [← this, HasherModel.bytesOf_getD h, sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
        rfl
      · rename_i h
        rw [← hX.o, HasherModel.bytesOf_getD (by omega), sp_r, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 16 + 256 + (t - 32) = 240 + t by omega]
        rfl
  have hd : ∀ t, t < 64 → (st.data.dmem.get? (R m + BitVec.ofNat 64 (dOff t))).getD 0 = (dgS m i).getD t 0 :=
    fun t ht => by rw [← hb0]; exact hdg t ht
  have hdt : ∀ t, t < 64 → ∀ o, dOff t = o →
      ((E.mem0.get? (E.base 0 + BitVec.ofNat 64 o)).getD 0) = (dgS m i).getD t 0 := fun t ht o ho => by
    rw [← ho]; exact hdg t ht
  -- The leaves at 1216.
  have hlv1 : LvAt m i st1.data.dmem (SP m + BitVec.ofNat 64 1216) := fun c hc => by
    rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + 1216 + 8 * c = 1232 + 8 * c by omega,
      W _ (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [horner_eval (w565b_lv c hc) (by simp [lbits]), hval_lbits hdg hc, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (leafS_lt _ _ c) (by decide))]
    rfl
  -- The index.
  have hix : (idxE.eval E).toNat = ixS m i := by
    rw [idxE_eval, hdt 30 (by decide) 366 rfl, hdt 31 (by decide) 367 rfl, hdt 32 (by decide) 272 rfl,
      hdt 33 (by decide) 273 rfl]
    rfl
  have hixw : ∀ o, loadSym w565b.S0.mem 0 o 8 = idxE → o + 8 ≤ 3392 →
      word st1.data.dmem (R m + BitVec.ofNat 64 o) = BitVec.ofNat 64 (ixS m i) := fun o ho ho' => by
    rw [W o ho', ho]
    apply BitVec.eq_of_toNat_eq
    rw [hix, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (NewCall0SSteps26.idxS_lt _ _)).symm
  have hb33 : ((zb 1 272).eval E).toNat = lf0 m.dmem (sT m i) := by
    rw [show (zb 1 272).eval E = UnOp.apply (.zext .W8) .W32 (Sym.bytesOf (E.load 0 272 8) 1 1) from rfl,
      zb_toNat (by decide), hdt 33 (by decide) 273 rfl]
    unfold lf0 idxS dgS
    have := UInt8.toNat_lt ((hmsgB m.dmem (sT m i)).getD 33 0)
    dsimp only
    omega
  have hws1 : WordsAt st1.data.dmem (SP m) (tF m i) := by
    intro p hp
    simp only [tF, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show word st1.data.dmem (SP m + BitVec.ofNat 64 56) = sT m i
      rw [word_wz hpre hfz (o := 56) (by decide)]
      exact hX.xj.ws _ List.mem_cons_self
    · show word st1.data.dmem (SP m + BitVec.ofNat 64 80) = tO m i 64
      rw [sp_r, W 96 (by decide), m96]
      show BinOp.apply .add .W64 (E.load 0 72 8) (BitVec.ofNat 64 64) = _
      rw [load_eq (r := 0) rfl hmR (by decide), show R m + BitVec.ofNat 64 72 = SP m + BitVec.ofNat 64 56 from
        (sp_r m 56).symm, hX.xj.ws _ List.mem_cons_self]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    · show word st1.data.dmem (SP m + BitVec.ofNat 64 248) = _
      rw [sp_r]
      exact hixw 264 m264 (by decide)
    · show word st1.data.dmem (SP m + BitVec.ofNat 64 576) = _
      rw [sp_r]
      exact hixw 592 m592 (by decide)
  have hdg1 : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 464) 64 = dgS m i := by
    have o0 := hX.xj.out 0 (by decide)
    rw [show 320 + 32 * 0 = 320 from rfl] at o0
    rw [NewCall0SBytes.bytesOf_add _ _ 32 32, BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold dgS hmsgB
    congr 1
    · rw [← o0, sp_r, sp_r]
      exact cpy_bytes fun t ht => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact NewCall0SCopy.Match.copyY hm1 c480 rfl (by decide) rfl ht
    · rw [← hX.o, sp_r, sp_r]
      exact cpy_bytes fun t ht => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact NewCall0SCopy.Match.copyY hm1 c512 rfl (by decide) rfl ht
  have hw32 : WordsAt st1.data.dmem (SP m) [(32, BitVec.ofNat 64 (lf0 m.dmem (sT m i)))] := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    show word st1.data.dmem (SP m + BitVec.ofNat 64 32) = _
    rw [sp_r, W 48 (by decide), m48]
    apply BitVec.eq_of_toNat_eq
    rw [hb33, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lf0; omega)]
  have hrbp1 : st1.data.regs.get64 .rbp = sT m i := by
    rw [reg_of hm1 bp]
    show E.load 0 72 8 = _
    rw [load_eq (r := 0) rfl hmR (by decide), show R m + BitVec.ofNat 64 72 = SP m + BitVec.ofNat 64 56 from
      (sp_r m 56).symm]
    exact hX.xj.ws _ List.mem_cons_self
  refine cpy_call (od := 584) (os := 1216) (n := 192) hpre hX.xj.sh hf1
    (fun q hq => stk_wy hpre (by decide) (by decide) hq) hk1 hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ((reg_of hm1 di).trans ((eval_ptr rfl 600).trans (sp_r m 584).symm))
    ((reg_of hm1 si).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)) (by rw [reg_of hm1 dx]; rfl) hmc hpc1
    fun st2 hpc2 _ hsh hb hcs hfn hk2 => .done _ (.inr (fin565 hpre (hkm.trans hk1) hws1 hlv1 hdg1 hw32 hrbp1
      ((reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm))
      ((reg_of hm1 r13).trans ((eval_ptr rfl 912).trans (sp_r m 896).symm))
      ((reg_of hm1 r15).trans ((eval_ptr rfl 272).trans (sp_r m 256).symm)) hpc2 hsh hb hcs hfn hk2))

/-- **`H_msg`'s outputs, FORS's leaves and the index** (565 to 549 or 624). -/
theorem s565 {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    S565 k := by
  intro m hpre _ i d0 j st hX
  have hj := hX.xj.lt
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact s565a hp hpre hX
  · exact s565b hp hmc hpre hX

end

end X86.Pilot.NewCall0SSteps39
