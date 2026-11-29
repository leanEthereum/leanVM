module

public import X86.Pilot.ExpandStore
import all X86.Pilot.ExpandWalks

/-!
# `constraints::expand`'s pool task (`New_call_23`): the odd path

At an odd column's head (`AtOdd`, 138): the group's column, its block loaded (`AtO`, 160) or by `partial` past the
rows (`AtO3`, 170), the bounds checks refuted from `ItemOk` (`oStep`); then the block's words interleaved with zeros
into the slot, the next item's head or the exit (`o2Step`, `o3Step`). Also the walks' tests as numbers (`notUlt`,
`leCond`).
-/

namespace X86.Pilot.ExpandOdd

open X86.Sym X86.Code.F.New_call_23 X86.Pilot.ExpandWalks X86.Pilot.ExpandModel X86.Pilot.ExpandInv
  X86.Pilot.ExpandGeo X86.Pilot.ExpandHead X86.Pilot.ExpandCase X86.Pilot.ExpandLin X86.Pilot.ExpandStore
  X86.Pilot.ExpandCalls2

@[expose] public section

theorem wO2_ok2 : (wO2.S0.reg .rsi == some (.bin .add .W64 (.load 0 96 8) (.lit 1)) &&
    wO2.S0.reg .r15 == some (.reg .r15) && wO2.S0.reg .rsp == some (.ptr 0 96) &&
    keeps wO2.S0 [.rbx, .r12, .r15, .rbp] &&
    (List.range 8).all (fun j => loadSym wO2.S0.mem 2 (16 * j) 8 == .load 1 (8 * j) 8 &&
      loadSym wO2.S0.mem 2 (16 * j + 8) 8 == .lit 0) &&
    writesWithin wO2.S0 [(2, 0, 128), (0, 160, 864)] && wO2.S0.regions == [896, 64, 128]) = true := by
  decide +kernel

theorem wO3_ok2 : (wO3.S0.reg .rsi == some (.bin .add .W64 (.load 0 96 8) (.lit 1)) &&
    wO3.S0.reg .r15 == some (.reg .r15) && wO3.S0.reg .rsp == some (.ptr 0 96) &&
    keeps wO3.S0 [.rbx, .r12, .r15, .rbp] &&
    (List.range 8).all (fun j => loadSym wO3.S0.mem 1 (16 * j) 8 == .load 0 (160 + 8 * j) 8 &&
      loadSym wO3.S0.mem 1 (16 * j + 8) 8 == .lit 0) &&
    writesWithin wO3.S0 [(1, 0, 128), (0, 160, 864)] && wO3.S0.regions == [896, 128]) = true := by
  decide +kernel

theorem shl4 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

/-- A bounds check's test. -/
theorem notUlt [Labels] {E : Env} {x y : Sym} {a c : Nat} (ha : a < 2 ^ 64) (hc : c < 2 ^ 64)
    (hx : x.eval E = BitVec.ofNat 64 a) (hy : y.eval E = BitVec.ofNat 64 c) {b : Bool}
    (h : (SBool.not (SBool.cmp .ult .W64 x y)).eval E = b) : b = !decide (a < c) := by
  rw [← h]
  show (!CmpOp.apply .ult .W64 (x.eval E) (y.eval E)) = _
  rw [hx, hy, ultN ha hc]

/-- `partial`'s test: at most seven rows left. -/
theorem leCond [Labels] {E : Env} {x y : Sym} {R B : Nat} (hR : R < 2 ^ 64) (hBR : B ≤ R)
    (hx : x.eval E = BitVec.ofNat 64 R) (hy : y.eval E = BitVec.ofNat 64 B) {b : Bool}
    (h : (SBool.or (.cmp .ult .W64 (.bin .sub .W64 x y) (.lit 7))
      (.cmp .eq .W64 (.bin .sub .W64 x y) (.lit 7))).eval E =
      b) : b = decide (R - B ≤ 7) := by
  rw [← h]
  show (CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (x.eval E) (y.eval E)) (BitVec.ofNat 64 7) ||
    CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (x.eval E) (y.eval E)) (BitVec.ofNat 64 7)) = _
  rw [hx, hy, subW _ (by rw [lt64 hR]; omega), lt64 hR, ultN (by omega) (by decide)]
  simp only [CmpOp.apply, low_W64]
  rw [bv_beq_ofNat (by omega), Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rw [show (BitVec.ofNat 64 7).toNat = 7 from rfl]
  omega

/-- `7 + 8 b` as a number. -/
theorem add7 {b : Nat} (hb : 8 * b + 7 < 2 ^ 64) (x : BitVec 64) (hx : x = BitVec.ofNat 64 b) :
    BinOp.apply .add .W64 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 3)) (BitVec.ofNat 64 7) =
      BitVec.ofNat 64 (8 * b + 7) := by
  rw [hx, shl3, lt64 (n := b) (by omega)]
  simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]

/-- A walk's writes in two regions, as intervals of each. -/
theorem frW2 [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st' : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st'.data)
    (hwf : (Env.ofMachine d R vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    {r0 r1 : Nat} {b0 b1 : BitVec 64} {n0 n1 : Nat} (h0 : R[r0]? = some (b0, n0)) (h1 : R[r1]? = some (b1, n1))
    (hl : ∀ p ∈ lim, p.1 = r0 ∨ p.1 = r1) :
    SameOutside d.dmem st'.data.dmem (fun q => ∃ p ∈ lim,
      (p.1 = r0 ∧ b0.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b0.toNat + p.2.2) ∨
      (p.1 = r1 ∧ b1.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b1.toNat + p.2.2)) :=
  (hm.sameOutside_within hwf hw).mono fun q ⟨p, hp, b', sz', hbq, h1', h2'⟩ => ⟨p, hp, by
    simp only [Env.ofMachine_regions] at hbq
    rcases hl p hp with h | h
    · rw [h, h0] at hbq
      cases hbq
      exact .inl ⟨h, h1', h2'⟩
    · rw [h, h1] at hbq
      cases hbq
      exact .inr ⟨h, h1', h2'⟩⟩

/-- The odd column's column, its group's word, its header. -/
def oCol (m : MachineData) (v : Nat) : Nat := (grW m (cOf m v / 2) 0).toNat
def gAd (m : MachineData) (v : Nat) : BitVec 64 := grP m + BitVec.ofNat 64 (32 * (cOf m v / 2))
def hAd (m : MachineData) (v : Nat) : BitVec 64 := colsP m + BitVec.ofNat 64 (16 * oCol m v)

section
variable [Host]

omit [Host] in
/-- An odd item's word: its column's block word, or zero. -/
theorem expandW_odd {m : MachineData} {v : Nat} (h : cOf m v % 2 = 1) (j : Nat) :
    expandW m v (2 * j) = ld m (grW m (cOf m v / 2) 0).toNat (bOf m v) j ∧ expandW m v (2 * j + 1) = 0 := by
  unfold expandW
  have h' : v % widthOf m % 2 = 1 := h
  simp only [h', ↓reduceIte, show 2 * j % 2 = 0 by omega, show (2 * j + 1) % 2 = 1 by omega,
    show 2 * j / 2 = j by omega]
  exact ⟨rfl, rfl⟩

/-- **Item `v` stored from the frame or the block**: its words, the next item's head or the exit. -/
theorem storeNext {k : Nat} {m : MachineData} (hpre : Pre m) {v : Nat} (hge : sOf m ≤ v) (hlt : v < eOf m)
    {st st' : MachineState} (hB : Base m v st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → LW m p ∨ InRange (outV m v) 128 p)
    (hw : ∀ w < 16, word st'.data.dmem (outV m v + BitVec.ofNat 64 (8 * w)) = expandW m v w)
    (hrsp : rspOf st'.data = FB m + BitVec.ofNat 64 96) (hrbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) (hpc : v + 1 ≠ eOf m → st'.pc = Host.addrOf (k + 25))
    (hpcX : v + 1 = eOf m → st'.pc = Host.addrOf (k + 224))
    (hsi : st'.data.regs.get64 .rsi = BitVec.ofNat 64 (v + 1))
    (h12 : st'.data.regs.get64 .r12 = m.regs.get64 .rdx) (h15 : st'.data.regs.get64 .r15 = outP m) :
    OH k m (v + 1) st' ∨ EX k m st' := by
  have hB' := base_next hpre hge hlt hB hf hX hw hrsp hrbx hrbp hdf hk
  by_cases he : v + 1 = eOf m
  · refine .inr ⟨hpcX he, hB'.rsp, hB'.fix, ?_, ?_⟩
    · rw [← he]; exact hB'.frame
    · rw [← he]; exact hB'.done
  · exact .inl ⟨hpc he, Nat.le_succ_of_le hge, Nat.lt_of_le_of_ne hlt he, hsi, h12, h15, hB'⟩

/-- A range apart from the stack is apart from the frame. -/
theorem fbApart {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (h : Apart (T m) 984 a n) :
    Apart (FB m) 896 a n := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  unfold Apart at *
  omega

/-- The odd path's environment at 138: the frame, `form`'s header, the group's column word, the column's header,
`rows`. -/
abbrev EO (k : Nat) (m : MachineData) (v : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(FB m, 896), (formP m, 48), (gAd m v, 8), (hAd m v, 16), (rowsP m, 8)] (fun _ => 0)
    (Host.addrOf (k + 170)).toBitVec

/-- The odd path's head: its environment, its loads as the entry's words. -/
theorem oEnv {k : Nat} {m : MachineData} (hpre : Pre m) {v : Nat} {st : MachineState} (hA : AtOdd k m v st) :
    cOf m v / 2 < grN m ∧ ColOk m (oCol m v) (bOf m v) ∧ (EO k m v st.data).WF ∧ Match (EO k m v st.data) SO st.data ∧
      (Sym.load 2 0 8).eval (EO k m v st.data) = grW m (cOf m v / 2) 0 ∧
      (Sym.load 3 0 8).eval (EO k m v st.data) = colData m (oCol m v) ∧
      (Sym.load 3 8 8).eval (EO k m v st.data) = BitVec.ofNat 64 (colLen m (oCol m v)) ∧
      (Sym.load 4 0 8).eval (EO k m v st.data) = BitVec.ofNat 64 (rowsOf m) ∧
      (Sym.load 1 40 8).eval (EO k m v st.data) = BitVec.ofNat 64 (grN m) ∧
      (Sym.load 0 120 8).eval (EO k m v st.data) = BitVec.ofNat 64 (colsN m) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hA.base
  have hk := hB.fix.kept
  have hge := hA.ge
  have hlt := hA.lt
  obtain ⟨hcl, hbl, hvl⟩ := cb_lt hpre hlt
  obtain ⟨hj, hC⟩ : cOf m v / 2 < grN m ∧ ColOk m (oCol m v) (bOf m v) := (hpre.items v hge hlt).odd hA.odd
  have hcol := hC.lt
  have hS := sep hpre
  have gn := hpre.gNw
  have hn := hpre.hNw
  have kn := hpre.kNw
  have un := hpre.oNw
  have gn' := gn
  have hn' := hn
  unfold NoWrap at gn' hn'
  have hpos : 0 < 128 * (eOf m - sOf m) := by omega
  have e_g : (gAd m v).toNat = (grP m).toNat + 32 * (cOf m v / 2) := toNat_add_ofNat _ _ (by omega)
  have e_h : (hAd m v).toNat = (colsP m).toNat + 16 * oCol m v := toNat_add_ofNat _ _ (by omega)
  have m_g : Mapped m.dmem (gAd m v) 8 := mapped_sub hpre.gMap hpre.gNw (by omega) (by omega)
  have m_h : Mapped m.dmem (hAd m v) 16 := mapped_sub hpre.hMap hpre.hNw (by omega) (by omega)
  have n_g : NoWrap (gAd m v) 8 := by unfold NoWrap; omega
  have n_h : NoWrap (hAd m v) 16 := by unfold NoWrap; omega
  have pg : 32 * (cOf m v / 2) + 8 ≤ 32 * grN m := by omega
  have ph : 16 * oCol m v + 16 ≤ 16 * colsN m := by omega
  have gT : Apart (gAd m v) 8 (T m) 984 := (hS.tG.part kn gn pg (by decide) (by decide)).symm
  have gO : Apart (gAd m v) 8 (outV m (sOf m)) (128 * (eOf m - sOf m)) := (hS.oG.part un gn pg hpos (by decide)).symm
  have hT : Apart (hAd m v) 16 (T m) 984 := (hS.tH.part kn hn ph (by decide) (by decide)).symm
  have hO : Apart (hAd m v) 16 (outV m (sOf m)) (128 * (eOf m - sOf m)) :=
    (hS.oH.part un hn ph hpos (by decide)).symm
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have a01 : Apart (FB m) 896 (formP m) 48 := fbApart hpre hS.tF
  have a02 : Apart (FB m) 896 (gAd m v) 8 := fbApart hpre gT.symm
  have a03 : Apart (FB m) 896 (hAd m v) 16 := fbApart hpre hT.symm
  have a04 : Apart (FB m) 896 (rowsP m) 8 := fbApart hpre hS.tR
  have a12 : Apart (formP m) 48 (gAd m v) 8 := hS.fG.part hpre.fNw gn pg (by decide) (by decide)
  have a13 : Apart (formP m) 48 (hAd m v) 16 := hS.fH.part hpre.fNw hn ph (by decide) (by decide)
  have a14 : Apart (formP m) 48 (rowsP m) 8 := hS.fR.symm
  have a23 : Apart (gAd m v) 8 (hAd m v) 16 := hS.gH.shift gn hn pg ph (by decide) (by decide)
  have a24 : Apart (gAd m v) 8 (rowsP m) 8 := (hS.rG.part hpre.rNw gn pg (by decide) (by decide)).symm
  have a34 : Apart (hAd m v) 16 (rowsP m) 8 := (hS.rH.part hpre.rNw hn ph (by decide) (by decide)).symm
  have hwf : (EO k m v st.data).WF :=
    Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hpre.fMap.of_kept hk, hpre.fNw⟩, ⟨m_g.of_kept hk, n_g⟩, ⟨m_h.of_kept hk, n_h⟩,
      ⟨hpre.rMap.of_kept hk, hpre.rNw⟩, trivial⟩ (by simp [a01, a02, a03, a04, a12, a13, a14, a23, a24, a34])
  have hl0 : ∀ o, o + 8 ≤ 896 → (Sym.load 0 o 8).eval (EO k m v st.data) = fwd m st.data.dmem o :=
    fun o ho => load_eq (r := 0) rfl hmF ho
  have hl1 : ∀ o, o + 8 ≤ 48 → (Sym.load 1 o 8).eval (EO k m v st.data) = word m.dmem (formP m + BitVec.ofNat 64 o) :=
    fun o ho => loadIn hpre (Nat.le_of_lt hlt) hB.frame hk rfl hpre.fMap hpre.fNw (Apart.symm hS.tF)
      (Apart.symm hS.oF) ho
  have hl2 : (Sym.load 2 0 8).eval (EO k m v st.data) = grW m (cOf m v / 2) 0 := by
    rw [loadIn hpre (Nat.le_of_lt hlt) hB.frame hk (r := 2) rfl m_g n_g gT gO (by decide), BitVec.add_zero]
    rfl
  have hl3 : ∀ o, o + 8 ≤ 16 → (Sym.load 3 o 8).eval (EO k m v st.data) = word m.dmem (hAd m v + BitVec.ofNat 64 o) :=
    fun o ho => loadIn hpre (Nat.le_of_lt hlt) hB.frame hk (r := 3) rfl m_h n_h hT hO ho
  have hl4 : (Sym.load 4 0 8).eval (EO k m v st.data) = word m.dmem (rowsP m) := by
    rw [loadIn hpre (Nat.le_of_lt hlt) hB.frame hk (r := 4) rfl hpre.rMap hpre.rNw (Apart.symm hS.tR) (Apart.symm hS.oR)
      (by decide), BitVec.add_zero]
  have hm : Match (EO k m v st.data) SO st.data := by
    have h0 : Match (EO k m v st.data) (init [896, 48, 8, 16, 8] [(.rsp, .ptr 0 96)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 96).symm, trivial⟩ trivial
        trivial trivial
    refine ((((h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := FB m) (n := 896) rfl]; omega
    · rw [hl0 104 (by decide), hB.cst.c104, Env.base_eq (b := formP m) (n := 48) rfl]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 ((Sym.load 1 32 8).eval (EO k m v st.data)) (BinOp.apply .shl .W64
        (BinOp.apply .shr .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 5)) = _
      rw [hl1 32 (by decide), hA.rdx, shr1 hcl, shl5, lt64 (n := cOf m v / 2) (by omega),
        Env.base_eq (b := gAd m v) (n := 8) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BinOp.apply .shl .W64
        ((Sym.load 2 0 8).eval (EO k m v st.data)) (BitVec.ofNat 64 4)) = _
      rw [hB.rbx, hl2, shl4, Env.base_eq (b := hAd m v) (n := 16) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · rw [hl0 112 (by decide), hB.cst.c112, Env.base_eq (b := rowsP m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
  refine ⟨hj, hC, hwf, hm, hl2, ?_, ?_, by rw [hl4]; exact toN _, by rw [hl1 40 (by decide)]; exact toN _,
    by rw [hl0 120 (by decide), hB.cst.c120]; exact toN _⟩
  · rw [hl3 0 (by decide), BitVec.add_zero]
    rfl
  · rw [hl3 8 (by decide), toN (word m.dmem (hAd m v + BitVec.ofNat 64 8))]
    unfold hAd colLen
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The odd path's head**: the group's column, its block loaded or by `partial`. -/
theorem oStep {k : Nat} (hp : Placed code k) (hpart : Spec (Labels.label partL) Partial.Pre Partial.Post)
    {m : MachineData} (hpre : Pre m) {v : Nat} (st : MachineState) (hA : AtOdd k m v st) :
    Eventually (step1 Host.exe) (fun st' => AtO k m v st' ∨ AtO3 k m v st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hA.base
  have hk := hB.fix.kept
  have hge := hA.ge
  have hlt := hA.lt
  have hodd := hA.odd
  obtain ⟨hcl, hbl, hvl⟩ := cb_lt hpre hlt
  have hrows : 8 * bOf m v < rowsOf m := (hpre.items v hge hlt).rows
  have hrl : rowsOf m < 2 ^ 64 := (word m.dmem (rowsP m)).isLt
  obtain ⟨hj, hC, hwf, hm, hl2, hl30, hl38, hl4, hl140, hl0120⟩ := oEnv hpre hA
  have hgn : grN m < 2 ^ 64 := (fw m 40).isLt
  have hcn : colsN m < 2 ^ 64 := (cw m 16).isLt
  have hcw : oCol m v < 2 ^ 64 := (grW m (cOf m v / 2) 0).isLt
  have hlw : colLen m (oCol m v) < 2 ^ 64 := BitVec.isLt _
  have hshr : (Sym.bin .shr .W64 (.reg .rdx) (.lit 1)).eval (EO k m v st.data) = BitVec.ofNat 64 (cOf m v / 2) :=
    (congrArg (BinOp.apply .shr .W64 · (BitVec.ofNat 64 1)) hA.rdx).trans (shr1 hcl)
  have h8b : (Sym.bin .shl .W64 (.reg .r13) (.lit 3)).eval (EO k m v st.data) = BitVec.ofNat 64 (8 * bOf m v) := by
    show BinOp.apply .shl .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 3) = _
    rw [hA.r13, shl3, lt64 (n := bOf m v) (by omega)]
  have hb7 : (Sym.bin .add .W64 (.bin .shl .W64 (.reg .r13) (.lit 3)) (.lit 7)).eval (EO k m v st.data) =
      BitVec.ofNat 64 (8 * bOf m v + 7) := add7 (by omega) _ hA.r13
  have hcol : (Sym.load 2 0 8).eval (EO k m v st.data) = BitVec.ofNat 64 (oCol m v) := hl2.trans (toN _)
  ok_split andL wO_ok with s2di s2si s2dx s2cx s2r8 s2r13 s2sp s2kp s2ret s2ww s2rg
  ok_split andR wO_ok with s3si s3dx s3r13 s3sp s3kp s3mem s3rg
  refine walk_then hp wO hwf (by walk_ret) hA.pc hm ⟨fun _ ⟨_, hc, _⟩ => absurd hc.1 fun h => ?_,
    fun _ ⟨_, hc, _⟩ => absurd hc.1 fun h => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun _ ⟨_, hc, _⟩ => absurd hc.1 fun h => ?_, fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have := notUlt (by omega) hgn hshr hl140 h
    simp [hj] at this
  · have := notUlt hcw hcn hcol hl0120 h
    simp [hC.lt] at this
  · -- `partial`.
    have hn := leCond hrl (by omega) hl4 h8b hc.1
    have hn' : rowsOf m - 8 * bOf m v < 8 := by
      have : rowsOf m - 8 * bOf m v ≤ 7 := of_decide_eq_true hn.symm
      omega
    have hf := frW hm1 hwf s2ww (r := 0) (b := FB m) (sz := 896) rfl (by decide)
    have hB1 : ExpandGeo.BaseC m v st1 := basec_keep hpre (Nat.le_of_lt hlt) (basec_of hB) hf
      (fun p hp => lwLim (by decide) hp) (keeps_reg hm1 s2kp (by simp)) (keeps_reg hm1 s2kp (by simp)) hm1.df
      (hm1.kept hwf)
    have hrsp1 : rspOf st1.data = FB m + BitVec.ofNat 64 88 := (hm1.regs .rsp _ s2sp).trans (eval_ptr rfl 88)
    obtain ⟨hP, hQ⟩ := partGet hpre hlt hrows hn' hC hB1 ((hm1.regs .rdi _ s2di).trans (eval_ptr rfl 160))
      ((hm1.regs .rsi _ s2si).trans hl30) (by rw [hm1.regs .rdx _ s2dx, hl38, lt64 hlw])
      ((hm1.regs .rcx _ s2cx).trans h8b)
      (by
        rw [hm1.regs .r8 _ s2r8]
        show BinOp.apply .sub .W64 ((Sym.load 4 0 8).eval (EO k m v st.data))
          ((Sym.bin .shl .W64 (.reg .r13) (.lit 3)).eval (EO k m v st.data)) = _
        rw [hl4, h8b, subW _ (by rw [lt64 hrl]; omega), lt64 hrl]) hrsp1
    refine call_leaf hpc1 hpart hP fun st2 hpc2 hsp2 hq => .done _ (.inr ?_)
    obtain ⟨hld, hf2, hsv⟩ := hQ st2 hq
    exact ⟨hpc2, hge, hlt, hodd, hld, (hsv.1 .r12 rfl).trans ((keeps_reg hm1 s2kp (by simp)).trans hA.r12),
      (hsv.1 .r15 rfl).trans ((keeps_reg hm1 s2kp (by simp)).trans hA.r15),
      (keepF hpre hf2 (o := 96) (by decide) fun p hp => by unfold PW at hp; omega).trans
        ((keepF hpre hf (o := 96) (by decide) fun p hp => outLim (by decide) hp).trans hA.w96),
      (basec_call hpre (Nat.le_of_lt hlt) hB1 hf2 (fun p hp => cw_lw (pw_cw hp)) hsv).base
        (hsp2.trans (by rw [hrsp1, BitVec.add_assoc]; rfl))⟩
  · have h1 := notUlt (by omega) hlw hb7 hl38 h
    have h2 := leCond hrl (by omega) hl4 h8b hc.2.1
    have h8 := hC.len8
    have : ¬(rowsOf m - 8 * bOf m v ≤ 7) := fun h' => by simp [h'] at h2
    have : ¬(8 * bOf m v + 7 < colLen m (oCol m v)) := fun h' => by simp [h'] at h1
    omega
  · -- The block in the column.
    have h2 := leCond hrl (by omega) hl4 h8b hc.2.1
    have hfull : ¬(rowsOf m - 8 * bOf m v ≤ 7) := fun h' => by simp [h'] at h2
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s3mem
    exact ⟨hpc', hge, hlt, hodd, by omega, (hm'.regs .rsi _ s3si).trans hl30, (hm'.regs .r13 _ s3r13).trans h8b,
      (keeps_reg hm' s3kp (by simp)).trans hA.r12, (keeps_reg hm' s3kp (by simp)).trans hA.r15,
      by unfold fwd; rw [hd]; exact hA.w96,
      base_of_dmem hB hd ((hm'.regs .rsp _ s3sp).trans ((eval_ptr rfl 96).trans hB.rsp.symm))
        (keeps_reg hm' s3kp (by simp)) (keeps_reg hm' s3kp (by simp)) hm'.df⟩

/-- The slot's writes and the frame's from 160, apart. -/
theorem oddX {m : MachineData} (hpre : Pre m) {v : Nat} (hge : sOf m ≤ v) (hlt : v < eOf m) {r1 : Nat} {p : BitVec 64}
    (h : ∃ q ∈ [(r1, (0 : Nat), (128 : Nat)), ((0 : Nat), (160 : Nat), (864 : Nat))],
      (q.1 = 0 ∧ (FB m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (FB m).toNat + q.2.2) ∨
      (q.1 = r1 ∧ (outV m v).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (outV m v).toNat + q.2.2)) (hr1 : r1 ≠ 0) :
    LW m p ∨ InRange (outV m v) 128 p := by
  obtain ⟨hmO, hnO, a1, hal⟩ := slot_ok hpre hge hlt (Kept.refl _)
  unfold NoWrap at hnO
  obtain ⟨q, hq, h⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rcases h with ⟨h0, -⟩ | ⟨-, h1, h2⟩
    · exact absurd h0 hr1
    · right
      rw [inRange_iff (by omega)]
      dsimp only at h1 h2
      omega
  · rcases h with ⟨-, h1, h2⟩ | ⟨h0, -⟩
    · left
      unfold LW
      dsimp only at h1 h2
      omega
    · exact absurd h0.symm hr1

/-- **The odd path's store from the block**: the words interleaved with zeros, the next head or the exit. -/
theorem o2Step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {v : Nat} (st : MachineState)
    (hO : AtO k m v st) : Eventually (step1 Host.exe) (fun st' => OH k m (v + 1) st' ∨ EX k m st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hO.base
  have hk := hB.fix.kept
  have hge := hO.ge
  have hlt := hO.lt
  have hodd := hO.odd
  obtain ⟨hcl, hbl, hvl⟩ := cb_lt hpre hlt
  obtain ⟨hj, hC⟩ : cOf m v / 2 < grN m ∧ ColOk m (oCol m v) (bOf m v) := (hpre.items v hge hlt).odd hodd
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  obtain ⟨hmO, hnO, a1, hal⟩ := slot_ok hpre hge hlt hk
  have dK := hC.dK
  have dO := hC.dO
  have d0 := hC.dNw
  have u0 := hpre.oNw
  have hb := outV_base hpre hge hlt
  unfold Apart at dK dO
  unfold NoWrap at d0 u0
  have hn' := hnO
  unfold NoWrap at hn'
  have a2 : Apart (FB m) 896 (colData m (oCol m v) + BitVec.ofNat 64 (64 * bOf m v)) 64 := by unfold Apart; omega
  have a3 : Apart (colData m (oCol m v) + BitVec.ofNat 64 (64 * bOf m v)) 64 (outV m v) 128 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(FB m, 896), (colData m (oCol m v) + BitVec.ofNat 64 (64 * bOf m v), 64),
    (outV m v, 128)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hC.dMap.of_kept hk, hC.dNw⟩, ⟨hmO, hnO⟩, trivial⟩ (by simp [E, a1, a2, a3])
  have hl0 : ∀ o, o + 8 ≤ 896 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o :=
    fun o ho => load_eq (r := 0) rfl hmF ho
  have hm : Match E SO2 st.data := by
    have h0 : Match E (init [896, 64, 128] [(.rsp, .ptr 0 96)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 96).symm, trivial⟩ trivial trivial trivial
    refine (((h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_).withAlias ?_).withAlign (r := 2) (k := 5) ?_
    · rw [Env.base_eq (b := FB m) (n := 896) rfl]; omega
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BinOp.apply .mul .W64 (st.data.regs.get64 .r13)
        (BitVec.ofNat 64 8)) = _
      rw [hO.rsi, hO.r13, mul8, show 8 * (8 * bOf m v) = 64 * bOf m v by omega,
        Env.base_eq (b := colData m (oCol m v) + BitVec.ofNat 64 (64 * bOf m v)) (n := 64) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BinOp.apply .shl .W64 ((Sym.load 0 96 8).eval E)
        (BitVec.ofNat 64 7)) = _
      rw [hO.r15, hl0 96 (by decide), hO.w96, shl7, lt64 (n := v) hvl, Env.base_eq (b := outV m v) (n := 128) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · rw [Env.base_eq (b := outV m v) (n := 128) rfl]; exact hal
  have h96 := (hl0 96 (by decide)).trans hO.w96
  ok_split wO2_ok2 with h_si h_15 h_sp h_kp h_out h_ww h_rg
  have common : ∀ st' : MachineState, Match E wO2.S0 st'.data →
      (v + 1 ≠ eOf m → st'.pc = Host.addrOf (k + 25)) → (v + 1 = eOf m → st'.pc = Host.addrOf (k + 224)) →
      OH k m (v + 1) st' ∨ EX k m st' := fun st' hm' hpc hpcX => by
    have hf := frW2 hm' hwf h_ww (r0 := 0) (r1 := 2) rfl rfl (by simp)
    refine storeNext hpre hge hlt hB hf (fun p hp => oddX hpre hge hlt hp (by decide)) (fun w hw => ?_)
      ((hm'.regs .rsp _ h_sp).trans (eval_ptr rfl 96)) (keeps_reg hm' h_kp (by simp)) (keeps_reg hm' h_kp (by simp))
      hm'.df (hm'.kept hwf) hpc hpcX ?_ ((keeps_reg hm' h_kp (by simp)).trans hO.r12)
      ((hm'.regs .r15 _ h_15).trans hO.r15)
    · obtain ⟨j, hj⟩ : ∃ j, w = 2 * j ∨ w = 2 * j + 1 := ⟨w / 2, by omega⟩
      have hjo := List.all_eq_true.mp h_out j (List.mem_range.mpr (by omega))
      rcases hj with rfl | rfl
      · rw [show 8 * (2 * j) = 16 * j by omega,
          hm'.word hwf (r := 2) (sz := 128) (by rw [h_rg]; rfl) rfl (o := 16 * j) (by omega),
          beq_iff_eq.mp (andL hjo), (expandW_odd hodd j).1,
          loadIn hpre (Nat.le_of_lt hlt) hB.frame hk (r := 1) rfl hC.dMap hC.dNw hC.dK hC.dO (by omega)]
        unfold ld
        simp only [show j < rowsOf m - 8 * bOf m v by have := hO.full; omega, ↓reduceIte]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 64 * bOf m v + 8 * j = 8 * (8 * bOf m v + j) by omega]
        rfl
      · rw [show 8 * (2 * j + 1) = 16 * j + 8 by omega,
          hm'.word hwf (r := 2) (sz := 128) (by rw [h_rg]; rfl) rfl (o := 16 * j + 8) (by omega),
          beq_iff_eq.mp (andR hjo), (expandW_odd hodd j).2]
        rfl
    · rw [hm'.regs .rsi _ h_si]
      show BinOp.apply .add .W64 ((Sym.load 0 96 8).eval E) (BitVec.ofNat 64 1) = _
      rw [h96]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  have hc : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 96 8) (.lit 1)) (.reg .r12))).eval E =
      b → b = !decide (v + 1 = eOf m) := fun b h => nextCond (y := .reg .r12) hlt h96 hO.r12 h
  refine walk_then hp wO2 hwf (by walk_ret) hO.pc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hcd, hpc'⟩ => .done _ ?_, trivial⟩
  · refine common st' hm' (fun _ => hpc') fun he => ?_
    have := hc _ hcd.1
    simp [he] at this
  · refine common st' hm' (fun hne => ?_) fun _ => hpc'
    have := hc _ hcd.1
    simp [hne] at this

/-- **The odd path's store after `partial`**: the frame's words interleaved with zeros, the next head or the exit. -/
theorem o3Step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {v : Nat} (st : MachineState)
    (hO : AtO3 k m v st) : Eventually (step1 Host.exe) (fun st' => OH k m (v + 1) st' ∨ EX k m st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hO.base
  have hk := hB.fix.kept
  have hge := hO.ge
  have hlt := hO.lt
  have hodd := hO.odd
  obtain ⟨hcl, hbl, hvl⟩ := cb_lt hpre hlt
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have hl0 : ∀ o, o + 8 ≤ 896 → (Sym.load 0 o 8).eval (Env.ofMachine st.data [(FB m, 896), (outV m v, 128)]
      (fun _ => 0) 0) = fwd m st.data.dmem o := fun o ho => load_eq (r := 0) rfl hmF ho
  have h96 := (hl0 96 (by decide)).trans hO.w96
  obtain ⟨hwf, hm⟩ := matchSlot hpre hge hlt hk hB.rsp (x := outR) (by
    show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BinOp.apply .shl .W64 ((Sym.load 0 96 8).eval _)
      (BitVec.ofNat 64 7)) = _
    rw [hO.r15, h96, shl7, lt64 (n := v) hvl]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl)
  ok_split wO3_ok2 with h_si h_15 h_sp h_kp h_out h_ww h_rg
  have common : ∀ st' : MachineState, Match (Env.ofMachine st.data [(FB m, 896), (outV m v, 128)] (fun _ => 0) 0)
      wO3.S0 st'.data → (v + 1 ≠ eOf m → st'.pc = Host.addrOf (k + 25)) →
      (v + 1 = eOf m → st'.pc = Host.addrOf (k + 224)) → OH k m (v + 1) st' ∨ EX k m st' := fun st' hm' hpc hpcX => by
    have hf := frW2 hm' hwf h_ww (r0 := 0) (r1 := 1) rfl rfl (by simp)
    refine storeNext hpre hge hlt hB hf (fun p hp => oddX hpre hge hlt hp (by decide)) (fun w hw => ?_)
      ((hm'.regs .rsp _ h_sp).trans (eval_ptr rfl 96)) (keeps_reg hm' h_kp (by simp)) (keeps_reg hm' h_kp (by simp))
      hm'.df (hm'.kept hwf) hpc hpcX ?_ ((keeps_reg hm' h_kp (by simp)).trans hO.r12)
      ((hm'.regs .r15 _ h_15).trans hO.r15)
    · obtain ⟨j, hj⟩ : ∃ j, w = 2 * j ∨ w = 2 * j + 1 := ⟨w / 2, by omega⟩
      have hjo := List.all_eq_true.mp h_out j (List.mem_range.mpr (by omega))
      rcases hj with rfl | rfl
      · rw [show 8 * (2 * j) = 16 * j by omega,
          hm'.word hwf (r := 1) (sz := 128) (by rw [h_rg]; rfl) rfl (o := 16 * j) (by omega),
          beq_iff_eq.mp (andL hjo), (expandW_odd hodd j).1, hl0 _ (by omega)]
        exact hO.ld8 j (by omega)
      · rw [show 8 * (2 * j + 1) = 16 * j + 8 by omega,
          hm'.word hwf (r := 1) (sz := 128) (by rw [h_rg]; rfl) rfl (o := 16 * j + 8) (by omega),
          beq_iff_eq.mp (andR hjo), (expandW_odd hodd j).2]
        rfl
    · rw [hm'.regs .rsi _ h_si]
      show BinOp.apply .add .W64 ((Sym.load 0 96 8).eval _) (BitVec.ofNat 64 1) = _
      rw [h96]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  have hc : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 96 8) (.lit 1)) (.reg .r12))).eval
      (Env.ofMachine st.data [(FB m, 896), (outV m v, 128)] (fun _ => 0) 0) = b → b = !decide (v + 1 = eOf m) :=
    fun b h => nextCond (y := .reg .r12) hlt h96 hO.r12 h
  refine walk_then hp wO3 hwf (by walk_ret) hO.pc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hcd, hpc'⟩ => .done _ ?_, trivial⟩
  · refine common st' hm' (fun _ => hpc') fun he => ?_
    have := hc _ hcd.1
    simp [he] at this
  · refine common st' hm' (fun hne => ?_) fun _ => hpc'
    have := hc _ hcd.1
    simp [hne] at this

end

end

end X86.Pilot.ExpandOdd
