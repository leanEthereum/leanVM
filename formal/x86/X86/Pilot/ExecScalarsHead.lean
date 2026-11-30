module

public import X86.Pilot.ExecScalarsKeep
public import X86.Pilot.ExecScalarsHeadWalks
public import X86.Cfg.Tac2
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the head's step (`HeadOk`)

The walk `wH` from the loop head: `HaltOutsideMain` and `StepLimit` refuted by the turn's checks, the table's bounds
check by `pc < B`; with no hints at `pc` the hints done, else the first hint's call.
-/

namespace X86.Pilot.ExecScalarsHeadStep

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsHead X86.Code.F.Execute_execute_scalars

@[expose] public section

theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

theorem wordN4_lt {d : DataMem} {a : BitVec 64} (hm : Mapped d a 4) : (wordN d a 4).toNat < 2 ^ 32 := by
  have h := loadInt_of_get? d a 4 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hb]
    rfl
  unfold wordN
  rw [h, show List.range 4 = [0, 1, 2, 3] from rfl]
  have l0 := ((d.get? (a + BitVec.ofNat 64 0)).getD 0).toNat_lt
  have l1 := ((d.get? (a + BitVec.ofNat 64 1)).getD 0).toNat_lt
  have l2 := ((d.get? (a + BitVec.ofNat 64 2)).getD 0).toNat_lt
  have l3 := ((d.get? (a + BitVec.ofNat 64 3)).getD 0).toNat_lt
  simp only [List.map_cons, List.map_nil, ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast, Nat.ofBytes,
    List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat]
  omega

theorem trunc_ofNat {a : Nat} (h : a < 2 ^ 32) : UnOp.apply .trunc .W32 (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  omega

theorem mul40 (x : BitVec 64) :
    BinOp.apply .add .W64 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 3)) (BitVec.ofNat 64 4)) =
      BitVec.ofNat 64 (40 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

theorem getD_hintList {p : BitVec 64} {n : Nat} (hn : n ≠ 0) : (hintList p n).getD 0 0 = p := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [hintList, List.range_succ_eq_map, List.map_cons, List.getD_cons_zero, at', Nat.mul_zero,
    BitVec.add_zero]

theorem shl16 {a : Nat} (h : a < 2 ^ 32) :
    BinOp.apply .shl .W64 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 a)) (BitVec.ofNat 64 4) = 
    BitVec.ofNat 64 (16 * a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  omega

variable [AllocModel] [XHost]

/-- What the hints done and the first hint's call share: `Body`, the structures, RBX, R14, the saved words. -/
theorem post_wH {S : Sem} {GR : GRep S} {k : Nat} {m : MachineData} {s : StW S.G} {st : MachineState}
    (hH : Head GR k m s st) {R : List (BitVec 64 × Nat)} (hR0 : R[0]? = some (Fr m, 1744))
    (hwf : (Env.ofMachine st.data R (fun _ => 0) 0).WF) {S' : SState} {st1 : MachineState}
    (hm1 : Match (Env.ofMachine st.data R (fun _ => 0) 0) S' st1.data) (g1 : S'.reg .rsp = some (.ptr 0 0))
    (g2 : S'.regions = [1744, 16]) (g3 : writesWithin S' [(0, 424, 432), (0, 504, 512)] = true)
    (g4 : loadSym S'.mem 0 424 8 = .reg .rdx) (g5 : loadSym S'.mem 0 504 8 = .reg .r12)
    (g6 : S'.reg .rbx = some pcS) (g7 : S'.reg .r14 = some (.reg .r14)) :
    Body GR m st1 ∧ DecAt GR m st1.data.dmem (s.mem, s.g, s.adv) s.tr ∧ reg st1.data .rbx = BitVec.ofNat 64 s.pc ∧
      reg st1.data .r14 = BitVec.ofNat 64 s.fp ∧ Saved2 m s st1.data.dmem := by
  have bd := hH.bd
  have hs := bd.stk
  have hf : SameOutside st.data.dmem st1.data.dmem (Scr m) :=
    (frR hm1 hwf g3 (r := 0) hR0 (by decide)).mono fun q hq => scr_of hs (by decide) hq
  have hrsp : rspOf st1.data = rspOf st.data :=
    ((reg_of hm1 g1).trans ((eval_ptr hR0 0).trans (BitVec.add_zero _))).trans bd.rsp.symm
  obtain ⟨b1, d1⟩ := keep_scr bd hH.dec hf (hm1.kept hwf) hm1.df hrsp
  have hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 s.pc := hH.rdx
  have hw : ∀ o, o + 8 ≤ 1744 → word st1.data.dmem (Fr m + BitVec.ofNat 64 o) =
      (loadSym S'.mem 0 o 8).eval (Env.ofMachine st.data R (fun _ => 0) 0) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 1744) (by rw [g2]; rfl) hR0 ho
  refine ⟨b1, d1, (reg_of hm1 g6).trans ?_, (reg_of hm1 g7).trans hH.r14, ?_, ?_⟩
  · show UnOp.apply .trunc .W32 (st.data.regs.get64 .rdx) = _
    rw [hrdx, trunc_ofNat hH.ok.pc]
  · exact (hw 424 (by decide)).trans (by rw [g4]; exact hrdx)
  · exact (hw 504 (by decide)).trans (by rw [g5]; exact hH.r12)

theorem headOk {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) : HeadOk GR k := by
  intro m s st hH hpc hst
  have bd := hH.bd
  have hs := bd.stk
  have hr := bd.rep
  have hn0 := bd.pos
  have hlt : s.pc < (ctx m).nops := by omega
  obtain ⟨-, -, hTm, hTn⟩ := hr.hints
  have hTn' := hTn
  unfold NoWrap at hTn'
  have hTw := hr.win _ (mem_O GR st.data.dmem (Fr m) (ctx m).nops (b := (word st.data.dmem (Fr m),
    16 * (ctx m).nops)) (by simp)) (by dsimp only; omega)
  dsimp only at hTw
  unfold Apart at hTw
  have e1 := fr_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hF := fr_nw hs
  have eT : (word st.data.dmem (Fr m) + BitVec.ofNat 64 (16 * s.pc)).toNat =
      (word st.data.dmem (Fr m)).toNat + 16 * s.pc := toNat_add_ofNat _ _ (by omega)
  have hFr : Mapped st.data.dmem (Fr m) 1744 ∧ NoWrap (Fr m) 1744 :=
    ⟨(fr_map hs).1.of_kept bd.cf.kept, (fr_map hs).2⟩
  have hEn := part_ok hTm hTn (Kept.refl _) (b := word st.data.dmem (Fr m) + BitVec.ofNat 64 (16 * s.pc)) (n := 16)
    (by omega) (by omega)
  unfold nWn at hTw
  let E := Env.ofMachine st.data [(Fr m, 1744), (word st.data.dmem (Fr m) + BitVec.ofNat 64 (16 * s.pc), 16)]
    (fun _ => 0) 0
  have hwf : E.WF := by env_with [hFr, hEn] [eT, e1, e2, hsp, hF, hTw, hlt]
  have hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 s.pc := hH.rdx
  have hrbp : st.data.regs.get64 .rbp = word st.data.dmem (Fr m) := hH.rbp
  have hm : Match E SH st.data := by
    match_with using [SH] [bd.rsp] []
    rw [Env.base_eq (r := 1) rfl]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (BinOp.apply .shl .W64
      (UnOp.apply .trunc .W32 (st.data.regs.get64 .rdx)) (BitVec.ofNat 64 4)) = _ + BitVec.ofInt 64 0
    rw [hrbp, hrdx, shl16 (by have := hH.ok.pc; omega)]
    simp only [BinOp.apply, low_W64, ext_W64, ofInt_natLit, add_ofNat_zero]
  have h40 : E.load 0 40 4 = BitVec.ofNat 64 ((ctx m).nops - 1) := by
    rw [load_eqN (r := 0) rfl hFr.1 (by decide), ← bd.w40]
    exact (ofNat_toNat64 _).symm
  have h496 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (ctx m).nops := hH.r13.trans bd.w496
  have hr12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 s.steps := hH.r12
  have hpc' : s.pc < 2 ^ 32 := hH.ok.pc
  have hms : maxSteps = 153391689 := rfl
  have hn32 : (ctx m).nops - 1 < 2 ^ 32 := by
    rw [← bd.w40]
    exact wordN4_lt (hFr.1.shift (o := 40) (n' := 4) (by decide))
  have hErdx : E.regs .rdx = BitVec.ofNat 64 s.pc := hrdx
  have hEr13 : E.regs .r13 = BitVec.ofNat 64 (ctx m).nops := h496
  have hL8 : E.load 1 8 8 = word st.data.dmem (at' (word st.data.dmem (Fr m)) (16 * s.pc + 8)) := by
    rw [load_eq (r := 1) rfl hEn.1 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have hL0 : E.load 1 0 8 = word st.data.dmem (at' (word st.data.dmem (Fr m)) (16 * s.pc)) := by
    rw [load_eq (r := 1) rfl hEn.1 (by decide), BitVec.add_zero]
    rfl
  have htbl := bd.tbl s.pc hlt
  walk_open hp wH hwf hH.pc hm [hrdx, h40, h496, hr12] [hpc, hst, hpc', hms, hlt] as st1 hm1 hc1 hpc1
  · exfalso
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, h40, hErdx, CmpOp.apply, BitVec.ult, low, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, decide_eq_true_eq] at h
    rw [Nat.mod_eq_of_lt (by omega : (ctx m).nops - 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : s.pc < 2 ^ 64),
      Nat.mod_eq_of_lt hn32, Nat.mod_eq_of_lt hpc'] at h
    omega
  · exfalso
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, hEr13, hErdx, CmpOp.apply, low_W64, trunc_ofNat hpc', Bool.or_eq_true,
      BitVec.ult, decide_eq_true_eq, beq_iff_eq, BitVec.toNat_ofNat, Width.bits] at h
    have e1 : (ctx m).nops % 2 ^ 64 = (ctx m).nops := Nat.mod_eq_of_lt (by omega)
    have e2 : s.pc % 2 ^ 64 = s.pc := Nat.mod_eq_of_lt (by omega)
    rcases h with h | h
    · omega
    · have h' := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h'
      omega
  · have h := hc1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq,
      hL8] at h
    have hnil : (ctx m).hints s.pc = [] := by
      rw [← htbl, h]
      rfl
    ok_split wH_f3 with g1 g2 g3 g4 g5 g6 g7
    obtain ⟨b1, d1, r1, r2, sv⟩ := post_wH hH rfl hwf hm1 g1 g2 g3 g4 g5 g6 g7
    exact .done _ (.inr ⟨hnil, hpc1, b1, r1, r2, sv, d1, hH.ok⟩)
  · have h := hc1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
      beq_eq_false_iff_ne, hL8] at h
    have hn : (word st.data.dmem (at' (word st.data.dmem (Fr m)) (16 * s.pc + 8))).toNat ≠ 0 :=
      fun h0 => h (BitVec.eq_of_toNat_eq h0)
    have hlen' : ((ctx m).hints s.pc).length =
        (word st.data.dmem (at' (word st.data.dmem (Fr m)) (16 * s.pc + 8))).toNat := by
      rw [← htbl]
      simp only [hintList, List.length_map, List.length_range]
    have hne : (ctx m).hints s.pc ≠ [] := fun h0 => hn (by rw [← hlen', h0]; rfl)
    have hg : ((ctx m).hints s.pc).getD 0 0 = word st.data.dmem (at' (word st.data.dmem (Fr m)) (16 * s.pc)) := by
      rw [← htbl]
      exact getD_hintList hn
    ok_split wH_f4 with g1 g2 g3 g4 g5 g6 g7 g8 g9
    obtain ⟨b1, d1, r1, r2, sv⟩ := post_wH hH rfl hwf hm1 g1 g2 g3 g4 g5 g6 g7
    refine .done _ (.inl ⟨hne, hpc1, b1, by rw [hlen']; omega, ?_, ?_, r1, r2, sv, d1, hH.ok⟩)
    · rw [hg]
      exact (reg_of hm1 g8).trans hL0
    · refine (reg_of hm1 g9).trans ?_
      show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (E.load 1 8 8) (BitVec.ofNat 64 3))
        (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (E.load 1 8 8) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 4)) = _
      rw [hL8, mul40, Nat.sub_zero, hlen']

end

end X86.Pilot.ExecScalarsHeadStep
