module

public import X86.Pilot.InduceBasisTask
public meta import X86.Code.F.New_call_25
public meta import X86.Pilot.InduceBasisTask
public meta import X86.Sym

/-!
# Pilot: `induce_basis`' pool task, the chunk's steps

A table entry's regions exist only while a table is left, so the chunk head and a table turn are cut at the table loop's
head (85) before they read one: the chunk head to 85 or past an empty table list (`wC0`), from 85 to the product's call
(`wM`, its traps refuted by `hiB`, `loB`), from the call back to 85 or past the last table (`wT0`). At 85 the sums
over the tables before are in the accumulator registers (`H85`).
-/

namespace X86.Pilot.InduceBasisTask

open X86.Sym X86.Model X86.Code.F.New_call_25
open X86.Pilot.EndRun (and_m32 mapped_sub)
open X86.Pilot.FieldMul (tableAddr)
open X86.Pilot.ReduceMap (red64)

@[expose] public section

/-- The chunk head to the table loop: the frame, the tables' header (1, at RBX). -/
def SC0 : SState := (init [896, 24] [(.rsp, .ptr 0 96), (.rbx, .ptr 1 0)]).withAlign 0 5
/-- Table `t`'s entry at the loop's head. -/
def tM : Sym := .bin .add .W64 (.reg .r15) (.reg .r13)
/-- The table loop's head: the frame, the entry (1), its `high[i]` (2), low words (3), the sums in the registers. -/
def SM : SState := (List.range 8).foldl (fun S q => S.setVReg (ymmR q) (some (accV q)))
  (((((init [896, 48, 16, 64] [(.rsp, .ptr 0 96)]).withAlias tM 1 0).withAlias (hiS 1) 2 0).withAlias (loT 1) 3
    0).withAlign 0 5)

sym_walk wC0 := run code jumps [85, 144] 61 SC0
sym_walk wM := run code jumps [] 85 SM
sym_walk wT0 := run code jumps [85, 144] 115 SF

theorem wC0_0 : (chunkOk wC0.S0 && wC0.S0.reg .rsp == some (.ptr 0 96) && wC0.S0.reg .r14 == some (.reg .r14) &&
    wC0.S0.reg .rbp == some (.reg .rbp) && (List.range 8).all (fun q => wC0.S0.vreg (ymmR q) == some (zR q)) &&
    writesWithin wC0.S0 [(0, 120, 128), (0, 200, 224)] && wC0.S0.regions == [896, 24]) = true := by decide +kernel

theorem wC0_1 : (chunkOk wC0.S1 && wC0.S1.reg .rsp == some (.ptr 0 96) && wC0.S1.reg .r14 == some (.reg .r14) &&
    wC0.S1.reg .rbp == some (.reg .rbp) && (List.range 8).all (fun q => wC0.S1.vreg (ymmR q) == some (zR q)) &&
    wC0.S1.reg .r13 == some (.lit 0) && wC0.S1.reg .r15 == some (.load 1 8 8) &&
    wC0.S1.reg .rbx == some (.bin .mul .W64 (.reg .rcx) (.lit 8)) && wC0.S1.reg .r12 == some r12C &&
    writesWithin wC0.S1 [(0, 120, 128), (0, 200, 224)] && wC0.S1.regions == [896, 24]) = true := by decide +kernel

def vSp (j : Nat) : Sym := .var j

theorem wM_3 : (wM.S3.reg .rdi == some (.ptr 0 224) && wM.S3.reg .rsi == some (.ptr 0 480) &&
    wM.S3.reg .rsp == some (.ptr 0 88) && wM.S3.vreg .mm0 == some (lo0 3) && wM.S3.vreg .mm1 == some (lo1 3) &&
    (List.range 16).all (fun j => loadSym wM.S3.mem 0 (480 + 8 * j) 8 == bcS 2 j) &&
    (List.range 32).all (fun j => loadSym wM.S3.mem 0 (608 + 8 * j) 8 == vSp j) &&
    [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun q => wM.S3.reg q == some (.reg q)) &&
    writesWithin wM.S3 [(0, 88, 96), (0, 480, 864)] && wM.S3.regions == [896, 48, 16, 64]) = true := by
  decide +kernel

theorem wT0_0 : (wT0.S0.reg .r13 == some (.bin .add .W64 (.lit 48) (.reg .r13)) &&
    [Reg64.rbx, .r12, .r14, .r15, .rbp].all (fun q => wT0.S0.reg q == some (.reg q)) &&
    wT0.S0.reg .rsp == some (.ptr 0 96) && (List.range 8).all (fun q => wT0.S0.vreg (ymmR q) == some (xR q)) &&
    wT0.S0.mem == [] && wT0.S0.regions == [896]) = true := by decide +kernel


/-! ## Helpers -/

theorem inLim {g x : Nat} {lim : List (Nat × Nat × Nat)} {lo hi : Nat}
    (hl : lim.all (fun q => decide (lo ≤ q.2.1) && decide (q.2.2 ≤ hi)) = true)
    (h : ∃ q ∈ lim, g + q.2.1 ≤ x ∧ x < g + q.2.2) : g + lo ≤ x ∧ x < g + hi := by
  obtain ⟨q, hq, h1, h2⟩ := h
  have := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  omega

theorem outLim {g x : Nat} {lim : List (Nat × Nat × Nat)} {o n : Nat}
    (hl : lim.all (fun q => decide (q.2.2 ≤ o) || decide (o + n ≤ q.2.1)) = true)
    (h : ∃ q ∈ lim, g + q.2.1 ≤ x ∧ x < g + q.2.2) : x < g + o ∨ g + o + n ≤ x := by
  obtain ⟨q, hq, h1, h2⟩ := h
  have := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  omega

theorem mulN (a b : Nat) : BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.mul_mod]

theorem addN (a b : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact (BitVec.ofNat_add a b).symm

theorem word_of_li {d : DataMem} {a x : BitVec 64} (h : Mem.loadInt d a 8 = some (x.toNat : Int)) : word d a = x := by
  unfold word
  rw [h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem offA (b : BitVec 64) (x y : Nat) : b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem mnS_eval [Labels] {E : Env} {n : Nat} (hn : n < 2 ^ 64) (h : (Sym.reg .r15).eval E = BitVec.ofNat 64 n) :
    mnS.eval E = BitVec.ofNat 64 (min n 8) := by
  simp only [mnS, Sym.eval, SBool.eval, CmpOp.apply, low_W64]
  rw [show E.regs .r15 = BitVec.ofNat 64 n from h, minA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rfl

theorem bcS_eval [Labels] (E : Env) (r j : Nat) : (bcS r j).eval E = (Sym.load r (8 * (j % 2)) 8).eval E := by
  have h4 : j % 4 < 4 := Nat.mod_lt _ (by decide)
  have h2 : j % 2 = j % 4 % 2 := by omega
  unfold bcS
  rw [h2]
  generalize j % 4 = a at *
  obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  all_goals simp only [Sym.eval, VSym.eval, VUn.apply, BitVec.zeroExtend_eq_setWidth]
  all_goals lane_simp

theorem acc_succ (m : MachineData) (n i x c h : Nat) :
    acc m (n + 1) i x c h = acc m n i x c h ^^^ prodH m n i x c h := by
  unfold acc
  rw [List.range_succ, List.foldl_append]
  rfl

theorem accV_eval [Labels] (E : Env) (q : Nat) :
    (accV q).eval E = L4 (E.vars (4 * q)) (E.vars (4 * q + 1)) (E.vars (4 * q + 2)) (E.vars (4 * q + 3)) := rfl

theorem match_regs [Labels] {E : Env} {d : MachineData} (l : List Nat)
    (hl : ∀ q ∈ l, d.zmms.get512 (ymmR q) = (accV q).eval E) {S : SState} (hm : Match E S d) :
    Match E (l.foldl (fun S q => S.setVReg (ymmR q) (some (accV q))) S) d := by
  induction l generalizing S with
  | nil => exact hm
  | cons q l ih =>
    exact ih (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')) (hm.withVReg _ (hl q List.mem_cons_self))

section
variable [Host]

/-- `basis`' words outside the frame's writes. -/
theorem bkeep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → (G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 896) {a : BitVec 64}
    (h1 : (bP m).toNat ≤ a.toNat) (h2 : a.toNat + 8 ≤ (bP m).toNat + 16 * bN m) : word d' a = word d a := by
  obtain ⟨_, g1, g2, g3, g4, g5⟩ := gp hpre
  have kB := hpre.kB
  have b0 := hpre.bNw
  unfold Apart at kB
  unfold NoWrap at b0
  exact keepW hf (by omega) fun p hp => by have := hX p hp; omega

/-- A word of task `i`'s chunk, inside `basis`. -/
theorem oBx {m : MachineData} (hpre : Pre m) {i x : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m)
    (hx : x + 8 ≤ 16 * oL m i) :
    (bP m).toNat ≤ (oB m i + BitVec.ofNat 64 x).toNat ∧
      (oB m i + BitVec.ofNat 64 x).toNat + 8 ≤ (bP m).toNat + 16 * bN m := by
  have := oB_nat hpre h1 h2
  have := ch_le hpre h1 h2
  have b0 := hpre.bNw
  unfold NoWrap at b0
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- The frame's writes keep a task's state. -/
theorem tk_keep {m : MachineData} (hpre : Pre m) {i j : Nat} (hj : j ≤ oL m i) {st st' : MachineState}
    (hT : Tk m i j true st) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ p, X p → (G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 896) : Tk m i j true st' := by
  have hge := hT.ge
  have hlt := hT.lt
  refine ⟨hge, hlt, fun i' h1 h2 j' hj' c hc => ?_, fun _ j' h1 h2 => ?_, ?_⟩
  · have hb : 16 * j' + 8 * c + 8 ≤ 16 * oL m i' := by
      rcases Nat.lt_or_ge i' i with h | h
      · simp only [h, ↓reduceIte] at hj'; omega
      · simp only [show ¬i' < i by omega, ↓reduceIte] at hj'
        rw [show i' = i by omega]; omega
    obtain ⟨b1, b2⟩ := oBx hpre h1 (by omega) hb
    rw [bkeep hpre hf hX b1 b2]
    exact hT.done i' h1 h2 j' hj' c hc
  · obtain ⟨b1, b2⟩ := oBx hpre hge hlt (x := 16 * j') (by omega)
    obtain ⟨b3, b4⟩ := oBx hpre hge hlt (x := 16 * j' + 8) (by omega)
    rw [← hT.rest rfl j' h1 h2]
    refine w128_eq (bkeep hpre hf hX b1 b2) ?_
    rw [offA]
    exact bkeep hpre hf hX b3 b4
  · obtain ⟨_, g1, g2, g3, g4, g5⟩ := gp hpre
    refine (hT.frame.trans hf).mono fun p hp => ?_
    rcases hp with h | h
    · exact h
    · have := hX p h
      right
      unfold InRange
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      omega

/-- The chunk's frame words outside the writes. -/
theorem cw_keep {m : MachineData} (hpre : Pre m) {i kk : Nat} {st st' : MachineState} (hC : CW m i kk st)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ p, X p → p.toNat < (G m).toNat + 120 ∨
      ((G m).toNat + 128 ≤ p.toNat ∧ p.toNat < (G m).toNat + 200) ∨ (G m).toNat + 224 ≤ p.toNat) :
    CW m i kk st' :=
  ⟨(keepG hpre hf (o := 120) (by decide) fun p hp => by have := hX p hp; omega).trans hC.w120,
    (keepG hpre hf (o := 200) (by decide) fun p hp => by have := hX p hp; omega).trans hC.w200,
    (keepG hpre hf (o := 208) (by decide) fun p hp => by have := hX p hp; omega).trans hC.w208,
    (keepG hpre hf (o := 216) (by decide) fun p hp => by have := hX p hp; omega).trans hC.w216⟩

/-- At the table loop's head, table `t`: the sums over the tables before in the accumulator registers. -/
structure H85 (k : Nat) (m : MachineData) (i kk t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 85)
  tlt : t < tN m
  lt : 8 * kk < oL m i
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (48 * tN m)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (48 * t)
  r15 : st.data.regs.get64 .r15 = tD m
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (8 * kk)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 i
  rsp : rspOf st.data = G m + BitVec.ofNat 64 96
  cw : CW m i kk st
  regs : ∀ q < 8, st.data.zmms.get512 (ymmR q) = L4 (accK m t i kk (4 * q)) (accK m t i kk (4 * q + 1))
    (accK m t i kk (4 * q + 2)) (accK m t i kk (4 * q + 3))
  fix : Fix m st
  cst : Cst m st
  tk : Tk m i (8 * kk) true st

/-- At table `t`'s product's call: `high_t[i]` broadcast at 480, `low_t`'s eight words in YMM0 and YMM1, the sums
spilled at 608. -/
structure M114 (k : Nat) (m : MachineData) (i kk t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Labels.label mulL
  ret : retOf st.data = Host.addrOf (k + 115)
  tlt : t < tN m
  lt : 8 * kk < oL m i
  rdi : st.data.regs.get64 .rdi = G m + BitVec.ofNat 64 224
  rsi : st.data.regs.get64 .rsi = G m + BitVec.ofNat 64 480
  rsp : rspOf st.data = G m + BitVec.ofNat 64 88
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (48 * tN m)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (48 * t)
  r15 : st.data.regs.get64 .r15 = tD m
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (8 * kk)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 i
  bc : ∀ j < 16, word st.data.dmem (G m + BitVec.ofNat 64 (480 + 8 * j)) =
    word m.dmem (highP m t + BitVec.ofNat 64 (16 * i + 8 * (j % 2)))
  fa : ∀ e < 8, MulBaseUnreduced.factor st.data e = word m.dmem (lowP m t + BitVec.ofNat 64 (8 * (8 * kk + e)))
  spill : ∀ w < 32, word st.data.dmem (G m + BitVec.ofNat 64 (608 + 8 * w)) = accK m t i kk w
  cw : CW m i kk st
  fix : Fix m st
  cst : Cst m st
  tk : Tk m i (8 * kk) true st


/-- What the chunk head keeps: its frame words, the saves, the constants, the task's state. -/
theorem c_after {k : Nat} {m : MachineData} (hpre : Pre m) {i kk : Nat} {st st' : MachineState} (hC : C61 k m i kk st)
    {R : List (BitVec 64 × Nat)} {ret : BitVec 64} (hR : R[0]? = some (G m, 896))
    (hwf : (Env.ofMachine st.data R (fun _ => 0) ret).WF) {S : SState}
    (hm : Match (Env.ofMachine st.data R (fun _ => 0) ret) S st'.data) (hS : S.regions[0]? = some 896)
    (hok : chunkOk S = true)
    (hww : writesWithin S [(0, 120, 128), (0, 200, 224)] = true) (hbp : S.reg .rbp = some (.reg .rbp)) :
    CW m i kk st' ∧ Fix m st' ∧ Cst m st' ∧ Tk m i (8 * kk) true st' := by
  unfold chunkOk at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨h120, h200⟩, h216⟩, h208⟩ := hok
  have hch := ch_le hpre hC.tk.ge hC.tk.lt
  have hbN : bN m < 2 ^ 64 := (cw m 56).isLt
  have hf := frR hm hwf hww (r := 0) (b := G m) (sz := 896) hR (by decide)
  have hX : ∀ p : BitVec 64, (∃ q ∈ [((0 : Nat), (120 : Nat), (128 : Nat)), (0, 200, 224)],
      (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) →
      (G m).toNat + 120 ≤ p.toNat ∧ p.toNat < (G m).toNat + 224 := fun p hp => inLim (by decide) hp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fix_keep hpre hC.fix hf (fun p hp => .inl (by have := hX p hp; omega))
    (hm.regs .rbp _ hbp) hm.df (hm.kept hwf), cst_keep hpre hC.cst hf fun p hp => ?_,
    tk_keep hpre (by have := hC.lt; omega) hC.tk hf fun p hp => by have := hX p hp; omega⟩
  · rw [hm.word hwf hS hR (by decide), h120]; exact hC.rcx
  · rw [hm.word hwf hS hR (by decide), h200,
      mnS_eval (E := Env.ofMachine st.data R (fun _ => 0) ret) (n := oL m i - 8 * kk) (by omega) hC.r15]
    rfl
  · rw [hm.word hwf hS hR (by decide), h208]; exact hC.r12
  · rw [hm.word hwf hS hR (by decide), h216]; exact hC.r15
  · obtain ⟨q, hq, h1, h2⟩ := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl (by simp only at h2; omega)
    · exact .inr (.inl ⟨by simp only at h1; omega, by simp only at h2; omega⟩)

omit [Host] in
/-- Accumulator register `q` empty, as the sum over no table. -/
theorem zR_val [Labels] (E : Env) (m : MachineData) (i kk q : Nat) :
    (zR q).eval E = L4 (accK m 0 i kk (4 * q)) (accK m 0 i kk (4 * q + 1)) (accK m 0 i kk (4 * q + 2))
      (accK m 0 i kk (4 * q + 3)) := by
  simp only [accK, acc, List.range_zero, List.foldl_nil]
  rfl

omit [Host] in
/-- `48 tN` as the chunk head computes it. -/
theorem r12C_eval [Labels] {E : Env} {x : BitVec 64} (h : (Sym.load 1 16 8).eval E = x) :
    r12C.eval E = BitVec.ofNat 64 (48 * x.toNat) := by
  simp only [r12C, Sym.eval]
  rw [show E.load 1 16 8 = x from h, toN x, BitVec.toNat_ofNat, shl4, mulN, addN]
  congr 1
  rw [Nat.mod_eq_of_lt x.isLt]
  omega

/-- **The chunk head**: past an empty table list to `reduce`, else the table loop's head. -/
theorem chead {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i kk : Nat} (st : MachineState)
    (hC : C61 k m i kk st) : Eventually (step1 Host.exe) (fun st => E144 k m i kk st ∨ H85 k m i kk 0 st) st := by
  have hge := hC.tk.ge
  have hlt := hC.tk.lt
  have hf0 : SameOutside m.dmem st.data.dmem (Wr m (i + 1)) := hC.tk.frame
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hk : Kept m.dmem st.data.dmem := hC.fix.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  have kH := hpre.kH
  unfold Apart at kH
  have a1 : Apart (G m) 896 (tbQ m) 24 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(G m, 896), (tbQ m, 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hpre.hMap.of_kept hk, hpre.hNw⟩, trivial⟩ (by simp [E, a1])
  have hm : Match E SC0 st.data := by
    have h0 : Match E (init [896, 24] [(.rsp, .ptr 0 96), (.rbx, .ptr 1 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hC.rsp.trans (eval_ptr rfl 96).symm,
        hC.rbx.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 896) rfl]; omega)
  have hh : ∀ o, o + 8 ≤ 24 → E.load 1 o 8 = word m.dmem (tbQ m + BitVec.ofNat 64 o) := fun o ho =>
    (load_eq (r := 1) rfl (hpre.hMap.of_kept hk) ho).trans
      (keepRd hpre (by omega) hf0 hpre.bH.symm hpre.kH.symm hpre.hNw ho)
  have hz : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval E = b →
      (b = true ↔ tN m = 0) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at hb
    rw [hh 16 (by decide)] at hb
    subst hb
    unfold tN
    rw [beq_iff_eq]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq h
  have hch := ch_le hpre hge hlt
  have hbN : bN m < 2 ^ 64 := (cw m 56).isLt
  refine walk_then hp wC0 hwf (by walk_ret) hC.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · ok_split wC0_0 with hok hsp h14 hbp hzr hww hrg
    have htn := (hz _ hc.1).mp rfl
    obtain ⟨hcw, hfx, hcs, htk⟩ := c_after hpre hC rfl hwf hm' (by rw [hrg]; rfl) hok hww hbp
    refine ⟨hpc', hC.lt, (hm'.regs .r14 _ h14).trans hC.r14, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 96), hcw,
      fun q hq => ?_, hfx, hcs, htk⟩
    rw [hm'.vregs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hzr q (List.mem_range.mpr hq))), htn]
    exact zR_val E m i kk q
  · ok_split wC0_1 with hok hsp h14 hbp hzr h13 h15 hbx h12 hww hrg
    have htn : 0 < tN m := by
      have := hz _ hc.1
      simp only [Bool.false_eq_true, false_iff] at this
      omega
    obtain ⟨hcw, hfx, hcs, htk⟩ := c_after hpre hC rfl hwf hm' (by rw [hrg]; rfl) hok hww hbp
    have hd0 := hpre.dNw
    unfold NoWrap at hd0
    refine ⟨hpc', htn, hC.lt, ?_, (hm'.regs .r13 _ h13).trans rfl, (hm'.regs .r15 _ h15).trans (hh 8 (by decide)),
      ?_, (hm'.regs .r14 _ h14).trans hC.r14, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 96), hcw, fun q hq => ?_,
      hfx, hcs, htk⟩
    · rw [hm'.regs .r12 _ h12, r12C_eval (hh 16 (by decide))]
      rfl
    · rw [hm'.regs .rbx _ hbx]
      show BinOp.apply .mul .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 8) = _
      rw [hC.rcx, mulN, Nat.mul_comm]
    · rw [hm'.vregs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hzr q (List.mem_range.mpr hq)))]
      exact zR_val E m i kk q


omit [Host] in
theorem frV [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st' : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st'.data)
    (hwf : (Env.ofMachine d R vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) {r : Nat}
    {b : BitVec 64} {sz : Nat} (hr : R[r]? = some (b, sz)) (hl : ∀ p ∈ lim, p.1 = r) :
    SameOutside d.dmem st'.data.dmem
      (fun q => ∃ p ∈ lim, b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) :=
  (hm.sameOutside_within hwf hw).mono fun q ⟨p, hp, b', sz', hbq, h1, h2⟩ => ⟨p, hp, by
    simp only [Env.ofMachine_regions] at hbq
    rw [hl p hp, hr] at hbq
    cases hbq
    exact ⟨h1, h2⟩⟩

/-- Table `t`'s entry words, as the model reads them. -/
theorem entW {m : MachineData} (hpre : Pre m) {i t : Nat} (hi : i < eOf m) (ht : t < tN m) {d : DataMem}
    (hf : SameOutside m.dmem d (Wr m (i + 1))) {o : Nat} (ho : o + 8 ≤ 48) :
    word d (tE m t + BitVec.ofNat 64 o) = word m.dmem (tE m t + BitVec.ofNat 64 o) := by
  unfold tE
  rw [offA]
  exact keepRd hpre (by omega) hf hpre.bD.symm hpre.kD.symm hpre.dNw (by omega)

omit [Host] in
theorem lo0_lane [Labels] (E : Env) (r : Nat) {e : Nat} (he : e < 4) :
    ((lo0 r).eval E).extractLsb' (64 * e) 64 = E.load r (8 * e) 8 := by
  obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  all_goals simp only [lo0, VSym.eval, Sym.eval, BitVec.zeroExtend_eq_setWidth]
  all_goals lane_simp

omit [Host] in
theorem lo1_lane [Labels] (E : Env) (r : Nat) {e : Nat} (he : e < 4) :
    ((lo1 r).eval E).extractLsb' (64 * e) 64 = E.load r (32 + 8 * e) 8 := by
  obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  all_goals simp only [lo1, VSym.eval, Sym.eval, BitVec.zeroExtend_eq_setWidth]
  all_goals lane_simp

/-- **From the table loop's head to the product's call**: the bounds checks pass (`hiB`, `loB`). -/
theorem mwalk {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i kk t : Nat} (st : MachineState)
    (hH : H85 k m i kk t st) : Eventually (step1 Host.exe) (M114 k m i kk t) st := by
  have hge := hH.tk.ge
  have hlt := hH.tk.lt
  have hf0 : SameOutside m.dmem st.data.dmem (Wr m (i + 1)) := hH.tk.frame
  have ht := hH.tlt
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hk : Kept m.dmem st.data.dmem := hH.fix.kept
  have hiB := hpre.hiB i hge hlt t ht
  have hloB := hpre.loB i hge hlt t ht kk hH.lt
  have d0 := hpre.dNw
  have l0 := hpre.lNw t ht
  have h0' := hpre.gNw t ht
  have kD := hpre.kD
  have kG := hpre.kG t ht
  have kL := hpre.kL t ht
  have dG := hpre.dG t ht
  have dL := hpre.dL t ht
  have lG := hpre.lG t ht
  unfold NoWrap at d0 l0 h0'
  unfold Apart at kD kG kL dG dL lG
  have hte : (tE m t).toNat = (tD m).toNat + 48 * t := by unfold tE; rw [toNat_add_ofNat _ _ (by omega)]
  have hhe : (highP m t + BitVec.ofNat 64 (16 * i)).toNat = (highP m t).toNat + 16 * i := toNat_add_ofNat _ _ (by omega)
  have hle : (lowP m t + BitVec.ofNat 64 (64 * kk)).toNat = (lowP m t).toNat + 64 * kk :=
    toNat_add_ofNat _ _ (by omega)
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmE, hnE⟩ := part_ok hpre.dMap hpre.dNw hk (b := tE m t) (n := 48) (by omega) (by omega)
  obtain ⟨hmH, hnH⟩ := part_ok (hpre.gMap t ht) (hpre.gNw t ht) hk (b := highP m t + BitVec.ofNat 64 (16 * i))
    (n := 16) (by omega) (by omega)
  obtain ⟨hmL, hnL⟩ := part_ok (hpre.lMap t ht) (hpre.lNw t ht) hk (b := lowP m t + BitVec.ofNat 64 (64 * kk))
    (n := 64) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 896), (tE m t, 48), (highP m t + BitVec.ofNat 64 (16 * i), 16),
    (lowP m t + BitVec.ofNat 64 (64 * kk), 64)] (accK m t i kk) (Host.addrOf (k + 115)).toBitVec
  have hwf : E.WF := by simp only [E]; env_wf
  have hld1 : ∀ o, o + 8 ≤ 48 → E.load 1 o 8 = word m.dmem (tE m t + BitVec.ofNat 64 o) := fun o ho =>
    (load_eq (r := 1) rfl hmE ho).trans (entW hpre hlt ht hf0 ho)
  have hld2 : ∀ o, o + 8 ≤ 16 → E.load 2 o 8 = word m.dmem (highP m t + BitVec.ofNat 64 (16 * i + o)) :=
    fun o ho =>
    (load_eq (r := 2) rfl hmH ho).trans (by
      rw [offA]
      exact keepRd hpre (by omega) hf0 (hpre.bG t ht).symm (hpre.kG t ht).symm (hpre.gNw t ht) (by omega))
  have hld3 : ∀ o, o + 8 ≤ 64 → E.load 3 o 8 = word m.dmem (lowP m t + BitVec.ofNat 64 (64 * kk + o)) :=
    fun o ho =>
    (load_eq (r := 3) rfl hmL ho).trans (by
      rw [offA]
      exact keepRd hpre (by omega) hf0 (hpre.bL t ht).symm (hpre.kL t ht).symm (hpre.lNw t ht) (by omega))
  have hm : Match E SM st.data := by
    have h0 : Match E (init [896, 48, 16, 64] [(.rsp, .ptr 0 96)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 96).symm, trivial⟩ trivial
        trivial trivial
    have hregs : ∀ q ∈ List.range 8, st.data.zmms.get512 (ymmR q) = (accV q).eval E := fun q hq => by
      rw [accV_eval]; exact hH.regs q (List.mem_range.mp hq)
    have h1 : Match E (((((init [896, 48, 16, 64] [(.rsp, .ptr 0 96)]).withAlias tM 1 0).withAlias (hiS 1) 2
        0).withAlias (loT 1) 3 0).withAlign 0 5) st.data :=
      (((h0.withAlias ?_).withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5) ?_
    · exact match_regs (List.range 8) hregs h1
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .r13) = E.base 1 + BitVec.ofInt 64 0
      rw [hH.r15, hH.r13, Env.base_eq (b := tE m t) (n := 48) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (E.load 1 32 8) (BinOp.apply .shl .W64 (st.data.regs.get64 .r14)
        (BitVec.ofNat 64 4)) = E.base 2 + BitVec.ofInt 64 0
      rw [hld1 32 (by decide), hH.r14, shl4, Env.base_eq (b := highP m t + BitVec.ofNat 64 (16 * i)) (n := 16) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .mul .W64 (st.data.regs.get64 .rbx)
        (BitVec.ofNat 64 8)) = E.base 3 + BitVec.ofInt 64 0
      rw [hld1 8 (by decide), hH.rbx, mulN, Env.base_eq (b := lowP m t + BitVec.ofNat 64 (64 * kk)) (n := 64) rfl,
        show 8 * kk * 8 = 64 * kk by omega]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · rw [Env.base_eq (b := G m) (n := 896) rfl]; omega
  have hi64 : i < 2 ^ 64 := by
    have := (m.regs.get64 .rdx).isLt; simp only [Width.bits] at this; unfold eOf at hlt; omega
  have hlN : lowN m t < 2 ^ 64 := (word m.dmem (tE m t + BitVec.ofNat 64 16)).isLt
  have hL : E.load 1 16 8 = BitVec.ofNat 64 (lowN m t) := (hld1 16 (by decide)).trans (toN _)
  have hX : E.regs .rbx = BitVec.ofNat 64 (8 * kk) := hH.rbx
  refine walk_then hp wM hwf (by walk_ret) hH.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun _ ⟨_, hc, _⟩ => ?_, fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  · exfalso
    have h : (SBool.not (SBool.cmp .ult .W64 (.reg .r14) (.load 1 40 8))).eval E = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, Bool.not_eq_true', BitVec.ult,
      decide_eq_false_iff_not] at h
    rw [show E.regs .r14 = _ from hH.r14, hld1 40 (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64] at h
    unfold highN at hiB
    omega
  · exfalso
    have h : (SBool.cmp .ult .W64 (.load 1 16 8) (.reg .rbx)).eval E = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BitVec.ult, decide_eq_true_eq] at h
    rw [hL, hX, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlN, Nat.mod_eq_of_lt (by omega)] at h
    omega
  · exfalso
    have h : (SBool.or (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 1 16 8) (.reg .rbx)) (.lit 7))
      (SBool.cmp .eq .W64 (.bin .sub .W64 (.load 1 16 8) (.reg .rbx)) (.lit 7))).eval E = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, Bool.or_eq_true, BitVec.ult,
      decide_eq_true_eq, beq_iff_eq] at h
    rw [hL, hX, subN (by omega) hlN] at h
    rcases h with h | h
    · simp only [BitVec.toNat_ofNat, Width.bits] at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
    · have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      omega
  · ok_split wM_3 with hdi hsi hsp hv0 hv1 hbc hspl hkp hww hrg
    have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    have hf := frV hm' hwf hww (r := 0) (b := G m) (sz := 896) rfl (by decide)
    have hXl : ∀ p : BitVec 64, (∃ q ∈ [((0 : Nat), (88 : Nat), (96 : Nat)), (0, 480, 864)],
        (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) →
        ((G m).toNat + 88 ≤ p.toNat ∧ p.toNat < (G m).toNat + 96) ∨
          ((G m).toNat + 480 ≤ p.toNat ∧ p.toNat < (G m).toNat + 864) := by
      rintro p ⟨q, hq, h1, h2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨h1, h2⟩
    have hw : ∀ o, o + 8 ≤ 896 →
        word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wM.S3.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 896) (by rw [hrg]; rfl) rfl ho
    refine ⟨hpc'.1, hpc'.2, ht, hH.lt, (hm'.regs .rdi _ hdi).trans (eval_ptr rfl 224),
      (hm'.regs .rsi _ hsi).trans (eval_ptr rfl 480), (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 88),
      (hkq .r12 (by simp)).trans hH.r12, (hkq .r13 (by simp)).trans hH.r13, (hkq .r15 (by simp)).trans hH.r15,
      (hkq .rbx (by simp)).trans hH.rbx, (hkq .r14 (by simp)).trans hH.r14, fun j hj => ?_, fun e he => ?_,
      fun w hw' => ?_, cw_keep hpre hH.cw hf fun p hp => ?_,
      fix_keep hpre hH.fix hf (fun p hp => .inl (by rcases hXl p hp with h | h <;> omega)) (hkq .rbp (by simp))
        hm'.df (hm'.kept hwf), cst_keep hpre hH.cst hf fun p hp => ?_,
      tk_keep hpre (by have := hH.lt; omega) hH.tk hf fun p hp => by rcases hXl p hp with h | h <;> omega⟩
    · rw [hw _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hbc j (List.mem_range.mpr hj)), bcS_eval]
      exact hld2 _ (by omega)
    · unfold MulBaseUnreduced.factor
      by_cases h4 : e < 4
      · simp only [h4, ↓reduceIte]
        rw [hm'.vregs _ _ hv0, Nat.mod_eq_of_lt h4, lo0_lane E 3 h4, hld3 _ (by omega),
          show 64 * kk + 8 * e = 8 * (8 * kk + e) by omega]
      · simp only [h4, ↓reduceIte]
        rw [hm'.vregs _ _ hv1, lo1_lane E 3 (Nat.mod_lt _ (by decide)), hld3 _ (by omega),
          show 64 * kk + (32 + 8 * (e % 4)) = 8 * (8 * kk + e) by omega]
    · rw [hw _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hspl w (List.mem_range.mpr hw'))]
      rfl
    · rcases hXl p hp with h | h <;> omega
    · rcases hXl p hp with h | h
      · exact .inl (by omega)
      · exact .inr (.inl ⟨by omega, by omega⟩)


/-- `mul_base_unreduced`'s precondition at the call: input at 480, output at 224, the return address at 88. -/
theorem mbuPre {k : Nat} {m : MachineData} (hpre : Pre m) {i kk t : Nat} {st : MachineState}
    (hM : M114 k m i kk t st) : MulBaseUnreduced.Pre st.data := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hmG, hnG⟩ := mapG hpre hM.fix.kept
  unfold NoWrap at hnG
  have eA := g_add hpre.kLo (o := 480) (by decide)
  have eO := g_add hpre.kLo (o := 224) (by decide)
  have eK := g_add hpre.kLo (o := 88) (by decide)
  unfold MulBaseUnreduced.Pre
  simp only [reg]
  rw [hM.rsi, hM.rdi, hM.rsp]
  refine ⟨hmG.shift (by decide), by unfold NoWrap; omega, by rw [eA]; omega, hmG.shift (by decide),
    by unfold NoWrap; omega, by rw [eO]; omega, hmG.shift (by decide), by unfold NoWrap; omega, ?_, ?_, ?_⟩ <;>
    unfold Apart
  · rw [eA, eO]; omega
  · rw [eA, eK]; omega
  · rw [eO, eK]; omega

omit [Host] in
theorem outWord_eq (d : MachineData) (w : Nat) : MulBaseUnreduced.outWord d w =
    (BitVec.clmul (word d.dmem (reg d .rsi + BitVec.ofNat 64 (8 * (2 * eOfW w + w / 4 % 2))))
      (MulBaseUnreduced.factor d (eOfW w))).extractLsb' (64 * (w % 2)) 64 := rfl

/-- **Table `t`'s product**: back from `mul_base_unreduced` with `high_t[i] * low_t[8 kk + e]` at 224. -/
theorem mcall {k : Nat} (hmul : Spec (Labels.label mulL) MulBaseUnreduced.Pre MbuFrame.PostS) {m : MachineData}
    (hpre : Pre m) {i kk t : Nat} (st : MachineState) (hM : M114 k m i kk t st) :
    Eventually (step1 Host.exe) (R115 k m i kk t) st := by
  refine call_leaf (env := Env.ofMachine st.data []) (k := k) (i := 115) ⟨hM.pc, hM.ret⟩ hmul (mbuPre hpre hM)
    fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hf, hsv⟩ := hQ
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have eO := g_add hpre.kLo (o := 224) (by decide)
  have hX : ∀ p, InRange (reg st.data .rdi) 256 p → (G m).toNat + 224 ≤ p.toNat ∧ p.toNat < (G m).toNat + 480 :=
    fun p hp => by
      simp only [reg] at hp
      rw [hM.rdi, inRange_iff (by rw [eO]; omega), eO] at hp
      omega
  refine ⟨hpc2, hM.tlt, hM.lt, (hsv.1 .r12 rfl).trans hM.r12, (hsv.1 .r13 rfl).trans hM.r13,
    (hsv.1 .r15 rfl).trans hM.r15, (hsv.1 .rbx rfl).trans hM.rbx, (hsv.1 .r14 rfl).trans hM.r14,
    hsp2.trans (by rw [hM.rsp, BitVec.add_assoc]; rfl), cw_keep hpre hM.cw hf fun p hp => by have := hX p hp; omega,
    fun w hw => ?_, fun w hw => ?_,
    fix_keep hpre hM.fix hf (fun p hp => .inl (by have := hX p hp; omega)) (hsv.1 .rbp rfl) hsv.2.2 hsv.2.1,
    cst_keep hpre hM.cst hf (fun p hp => .inr (.inl (by have := hX p hp; omega))),
    tk_keep hpre (by have := hM.lt; omega) hM.tk hf fun p hp => by have := hX p hp; omega⟩
  · rw [keepG hpre hf (o := 608 + 8 * w) (by omega) fun p hp => by have := hX p hp; omega]
    exact hM.spill w hw
  · have h0 := word_of_li (hout w hw)
    simp only [reg] at h0
    rw [hM.rdi, offA] at h0
    rw [h0, outWord_eq]
    simp only [reg]
    rw [hM.rsi, offA, hM.fa _ (by unfold eOfW; omega),
      show 480 + 8 * (2 * eOfW w + w / 4 % 2) = 480 + 8 * (2 * eOfW w + w / 4 % 2) from rfl,
      hM.bc _ (by unfold eOfW; omega), show (2 * eOfW w + w / 4 % 2) % 2 = w / 4 % 2 by omega]
    rfl

/-- **The table loop's turn to the product.** -/
theorem mstep {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) MulBaseUnreduced.Pre MbuFrame.PostS)
    {m : MachineData} (hpre : Pre m) {i kk t : Nat} (st : MachineState) (hH : H85 k m i kk t st) :
    Eventually (step1 Host.exe) (R115 k m i kk t) st :=
  Eventually.bind (mwalk hp hpre st hH) fun st' hM => mcall hmul hpre st' hM

omit [Host] in
theorem cw_of_eq {m : MachineData} {i kk : Nat} {st st' : MachineState} (hd : st'.data.dmem = st.data.dmem)
    (hC : CW m i kk st) : CW m i kk st' := ⟨hd ▸ hC.w120, hd ▸ hC.w200, hd ▸ hC.w208, hd ▸ hC.w216⟩

/-- The sums over the tables to `t + 1`, as a table turn's XORs leave them. -/
theorem xR_val {k : Nat} {m : MachineData} (hpre : Pre m) {i kk t : Nat} {st : MachineState}
    (hR : R115 k m i kk t st) (q : Nat) (hq : q < 8) :
    (xR q).eval (Env.ofMachine st.data [(G m, 896)] (fun _ => 0) 0) = L4 (accK m (t + 1) i kk (4 * q))
      (accK m (t + 1) i kk (4 * q + 1)) (accK m (t + 1) i kk (4 * q + 2)) (accK m (t + 1) i kk (4 * q + 3)) := by
  obtain ⟨_, _, hld⟩ := envF hpre hR.fix.kept hR.rsp 0
  have hx : ∀ j < 32, (xSp j).eval (Env.ofMachine st.data [(G m, 896)] (fun _ => 0) 0) = accK m (t + 1) i kk j :=
    fun j hj => by
      simp only [xSp, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show (Env.ofMachine st.data [(G m, 896)] (fun _ => 0) 0).load 0 (608 + 8 * j) 8 = _ from hld _ (by omega),
        show (Env.ofMachine st.data [(G m, 896)] (fun _ => 0) 0).load 0 (224 + 8 * j) 8 = _ from hld _ (by omega),
        hR.spill j hj, hR.out j hj]
      unfold accK
      rw [acc_succ]
  simp only [xR, VSym.eval]
  rw [hx _ (by omega), hx _ (by omega), hx _ (by omega), hx _ (by omega)]
  rfl

/-- **A table turn**: the product added into the sums; the next table's head, or past the last to `reduce`. -/
theorem tturn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i kk t : Nat} (st : MachineState)
    (hR : R115 k m i kk t st) :
    Eventually (step1 Host.exe) (fun st => E144 k m i kk st ∨ H85 k m i kk (t + 1) st) st := by
  obtain ⟨hwf, hm, hld⟩ := envF hpre hR.fix.kept hR.rsp 0
  have ht := hR.tlt
  have hd0 := hpre.dNw
  unfold NoWrap at hd0
  have hiff : BitVec.ofNat 64 (48 * tN m) = BitVec.ofNat 64 (48 + 48 * t) ↔ t + 1 = tN m := by
    rw [ofN_eq (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hev : (SBool.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.lit 48) (.reg .r13))).eval
      (Env.ofMachine st.data [(G m, 896)] (fun _ => 0) 0) = decide (t + 1 = tN m) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval]
    rw [show (Env.ofMachine st.data [(G m, 896)] (fun _ => 0) 0).regs .r12 = _ from hR.r12,
      show (Env.ofMachine st.data [(G m, 896)] (fun _ => 0) 0).regs .r13 = _ from hR.r13, addN]
    exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, decide_eq_true_iff, hiff])
  ok_split wT0_0 with h13 hkp hsp hxr hmem hrg
  refine walk_then hp wT0 hwf (by walk_ret) hR.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have h : (!(SBool.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.lit 48) (.reg .r13))).eval
        (Env.ofMachine st.data [(G m, 896)] (fun _ => 0) 0)) = true := hc.1
    rw [hev] at h
    have htn : t + 1 ≠ tN m := by simpa using h
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
    have hkq : ∀ q ∈ [Reg64.rbx, .r12, .r14, .r15, .rbp], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    refine ⟨hpc', by omega, hR.lt, (hkq .r12 (by simp)).trans hR.r12, ?_, (hkq .r15 (by simp)).trans hR.r15,
      (hkq .rbx (by simp)).trans hR.rbx, (hkq .r14 (by simp)).trans hR.r14,
      (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 96), cw_of_eq hd hR.cw, fun q hq => ?_,
      fix_of_eq hd (hkq .rbp (by simp)) hm'.df hR.fix, cst_of_eq hd hR.cst, tk_of_eq hd hR.tk⟩
    · rw [hm'.regs .r13 _ h13]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 48) (st.data.regs.get64 .r13) = _
      rw [hR.r13, addN]
      congr 1
      omega
    · rw [hm'.vregs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hxr q (List.mem_range.mpr hq)))]
      exact xR_val hpre hR q hq
  · have h : (!(SBool.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.lit 48) (.reg .r13))).eval
        (Env.ofMachine st.data [(G m, 896)] (fun _ => 0) 0)) = false := hc.1
    rw [hev] at h
    have htn : t + 1 = tN m := by simpa using h
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
    have hkq : ∀ q ∈ [Reg64.rbx, .r12, .r14, .r15, .rbp], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    refine ⟨hpc', hR.lt, (hkq .r14 (by simp)).trans hR.r14, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 96),
      cw_of_eq hd hR.cw, fun q hq => ?_, fix_of_eq hd (hkq .rbp (by simp)) hm'.df hR.fix, cst_of_eq hd hR.cst,
      tk_of_eq hd hR.tk⟩
    rw [hm'.vregs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hxr q (List.mem_range.mpr hq))), ← htn]
    exact xR_val hpre hR q hq


omit [Host] in
theorem shl32 : ∀ n, n ≤ 8 →
    BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 4) =
      BitVec.ofNat 64 (16 * n) := by
  decide

/-- A frame byte is the stack's. -/
theorem wr_fr {m : MachineData} (hpre : Pre m) {j : Nat} {p : BitVec 64}
    (h : (G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 896) : Wr m j p := by
  obtain ⟨_, g1, g2, g3, g4, g5⟩ := gp hpre
  right
  unfold InRange
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
  omega

/-- **`reduce`**: the chunk's sums reduced at 480; also RBX's twin R13, the chunk's end. -/
theorem zstep {k : Nat} (hp : Placed code k) (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {i kk : Nat} (st : MachineState) (hE : E144 k m i kk st) :
    Eventually (step1 Host.exe) (fun st => Z167 k m i kk st ∧
      st.data.regs.get64 .r13 = oB m i + BitVec.ofNat 64 (128 * kk + 16 * mnK m i kk)) st := by
  have hge := hE.tk.ge
  have hlt := hE.tk.lt
  have hf0 : SameOutside m.dmem st.data.dmem (Wr m (i + 1)) := hE.tk.frame
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hk := hE.fix.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  let E := Env.ofMachine st.data [(G m, 896)] (accK m (tN m) i kk) (Host.addrOf (k + 167)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hld : ∀ o, o + 8 ≤ 896 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hm : Match E SZ st.data := by
    have h0 : Match E (init [896] [(.rsp, .ptr 0 96)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hE.rsp.trans (eval_ptr rfl 96).symm, trivial⟩ trivial trivial trivial
    exact match_regs (List.range 8) (fun q hq => by rw [accV_eval]; exact hE.regs q (List.mem_range.mp hq))
      (h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 896) rfl]; omega))
  ok_split wZ_0 with hdi hsi hsp h14 hbp h12 h13 h15 hbx hacc h120 hww hrg
  have hch := ch_le hpre hge hlt
  have hbN : bN m < 2 ^ 64 := (cw m 56).isLt
  have hmn : mnK m i kk ≤ 8 := Nat.min_le_right _ _
  have hmn' : mnK m i kk ≤ oL m i - 8 * kk := Nat.min_le_left _ _
  have e224 := g_add hpre.kLo (o := 224) (by decide)
  have e480 := g_add hpre.kLo (o := 480) (by decide)
  have e88 := g_add hpre.kLo (o := 88) (by decide)
  have kR := hpre.kR
  have r0' := hpre.rNw
  unfold Apart at kR
  unfold NoWrap at r0'
  have h208 : E.load 0 208 8 = oB m i + BitVec.ofNat 64 (128 * kk) := (hld 208 (by decide)).trans hE.cw.w208
  have h200 : E.load 0 200 8 = BitVec.ofNat 64 (mnK m i kk) := (hld 200 (by decide)).trans hE.cw.w200
  refine walk_then hp wZ hwf (by walk_ret) hE.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frV hm1 hwf hww (r := 0) (b := G m) (sz := 896) rfl (by decide)
  have hX1 : ∀ p : BitVec 64, (∃ q ∈ [((0 : Nat), (88 : Nat), (96 : Nat)), (0, 120, 128), (0, 224, 480)],
      (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) →
      ((G m).toNat + 88 ≤ p.toNat ∧ p.toNat < (G m).toNat + 128) ∨
        ((G m).toNat + 224 ≤ p.toNat ∧ p.toNat < (G m).toNat + 480) := by
    rintro p ⟨q, hq, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl ⟨h1, by simp only at h2; omega⟩
    · exact .inl ⟨by simp only at h1; omega, h2⟩
    · exact .inr ⟨h1, h2⟩
  have hk1 := hm1.kept hwf
  have hw1 : ∀ o, o + 8 ≤ 896 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wZ.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 896) (by rw [hrg]; rfl) rfl ho
  have ha : AccReduce.accOf st1.data = G m + BitVec.ofNat 64 224 := (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 224)
  have ho : AccReduce.outOf st1.data = G m + BitVec.ofNat 64 480 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 480)
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 88 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 88)
  have hfr1 : SameOutside m.dmem st1.data.dmem (Wr m (i + 1)) := (hf0.trans hf1).mono fun p hp =>
    hp.elim id fun h => wr_fr hpre (by rcases hX1 p h with h | h <;> omega)
  have hT : ∀ o, o + 8 ≤ 16 → word st1.data.dmem (AccReduce.T + BitVec.ofNat 64 o) =
      word m.dmem (AccReduce.T + BitVec.ofNat 64 o) := fun o ho =>
    keepRd hpre (by omega) hfr1 hpre.bR.symm hpre.kR.symm hpre.rNw ho
  have hmG1 : Mapped st1.data.dmem (G m) 896 := hmG.of_kept hk1
  have hpre1 : AccReduce.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hpre.rMap.of_kept (hk.trans hk1), hpre.rNw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    · rw [ha]; exact hmG1.shift (by decide)
    · rw [ha]; unfold NoWrap; rw [e224]; omega
    · rw [ho]; exact hmG1.shift (by decide)
    · rw [ho]; unfold NoWrap; rw [e480]; omega
    · rw [hsp1]; exact hmG1.shift (by decide)
    · rw [hsp1]; unfold NoWrap; rw [e88]; omega
    · have := hT 0 (by decide)
      rw [BitVec.add_zero] at this
      rw [this]; exact hpre.r0
    · rw [hT 8 (by decide)]; exact hpre.r1
    · rw [ha, e224]; omega
    · rw [ho, e480]; omega
    · rw [ha, ho]; unfold Apart; rw [e224, e480]; omega
    · rw [ha, hsp1]; unfold Apart; rw [e224, e88]; omega
    · rw [ha]; unfold Apart; rw [e224]; omega
    · rw [ho, hsp1]; unfold Apart; rw [e480, e88]; omega
    · rw [ho]; unfold Apart; rw [e480]; omega
    · rw [hsp1]; unfold Apart; rw [e88]; omega
  refine call_leaf hpc1 hred hpre1 fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hf2, hsv⟩ := hQ
  have hX2 : ∀ p, InRange (AccReduce.outOf st1.data) 128 p →
      (G m).toNat + 480 ≤ p.toNat ∧ p.toNat < (G m).toNat + 608 := fun p hp => by
    rw [ho, inRange_iff (by rw [e480]; omega), e480] at hp
    omega
  have hf12 := hf1.trans hf2
  have hX : ∀ p, ((∃ q ∈ [((0 : Nat), (88 : Nat), (96 : Nat)), (0, 120, 128), (0, 224, 480)],
      (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) ∨
        InRange (AccReduce.outOf st1.data) 128 p) →
      ((G m).toNat + 88 ≤ p.toNat ∧ p.toNat < (G m).toNat + 128) ∨
        ((G m).toNat + 224 ≤ p.toNat ∧ p.toNat < (G m).toNat + 608) := fun p hp =>
    hp.elim (fun h => (hX1 p h).elim .inl fun h' => .inr ⟨h'.1, by omega⟩) fun h =>
      .inr ⟨by have := hX2 p h; omega, (hX2 p h).2⟩
  refine ⟨⟨hpc2, hE.lt, (hsv.1 .r14 rfl).trans ((hm1.regs .r14 _ h14).trans hE.r14),
    (hsv.1 .r12 rfl).trans ((hm1.regs .r12 _ h12).trans h208), ?_, ?_,
    hsp2.trans (by rw [hsp1, BitVec.add_assoc]; rfl), ?_, fun e he c hc => ?_,
    fix_keep hpre hE.fix hf12 (fun p hp => .inl (by rcases hX p hp with h | h <;> omega))
      ((hsv.1 .rbp rfl).trans (hm1.regs .rbp _ hbp)) (hsv.2.2.trans hm1.df) (hk1.trans hsv.2.1),
    cst_keep hpre hE.cst hf12 (fun p hp => by
      rcases hX p hp with h | h
      · exact .inl (by omega)
      · exact .inr (.inl ⟨by omega, by omega⟩)),
    tk_keep hpre (by have := hE.lt; omega) hE.tk hf12 fun p hp => by rcases hX p hp with h | h <;> omega⟩, ?_⟩
  · rw [hsv.1 .rbx rfl, hm1.regs .rbx _ hbx]
    show BinOp.apply .add .W64 (E.load 0 208 8) (BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (E.load 0 200 8))
      (BitVec.ofNat 64 4)) = _
    rw [h208, h200, shl32 _ hmn]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [offA]
  · rw [hsv.1 .r15 rfl, hm1.regs .r15 _ h15]
    show BinOp.apply .sub .W64 (E.load 0 216 8) (E.load 0 200 8) = _
    rw [hld 216 (by decide), hE.cw.w216, h200]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [subN hmn' (by omega)]
  · rw [keepG hpre hf2 (o := 120) (by decide) fun p hp => by have := hX2 p hp; omega, hw1 120 (by decide), h120]
    show BinOp.apply .add .W64 (E.load 0 120 8) (BitVec.ofNat 64 1) = _
    rw [hld 120 (by decide), hE.cw.w120, addN]
  · have h0 := hout e he c hc
    rw [ho, offA, ← Nat.add_assoc] at h0
    rw [h0]
    have hw : ∀ h < 2, AccReduce.accW st1.data e c h = acc m (tN m) i (8 * kk + e) c h := fun h hh => by
      unfold AccReduce.accW
      have hW : 224 + (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * h) =
          224 + 8 * (8 * (e / 2) + 4 * c + 2 * (e % 2) + h) := by omega
      rw [ha, offA, hW, hw1 _ (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hacc _ (List.mem_range.mpr (by omega)))]
      show accK m (tN m) i kk _ = _
      unfold accK
      rw [show eOfW (8 * (e / 2) + 4 * c + 2 * (e % 2) + h) = e by unfold eOfW; omega,
        show (8 * (e / 2) + 4 * c + 2 * (e % 2) + h) / 4 % 2 = c by omega,
        show (8 * (e / 2) + 4 * c + 2 * (e % 2) + h) % 2 = h by omega]
    rw [hw 0 (by decide), hw 1 (by decide)]
  · rw [hsv.1 .r13 rfl, hm1.regs .r13 _ h13]
    show BinOp.apply .add .W64 (E.load 0 208 8) (BinOp.apply .shl .W64 (E.load 0 200 8) (BitVec.ofNat 64 4)) = _
    rw [h208, h200, shl4]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [offA]


/-- The add-in's leaves, every one's state checked (`rOk` leaves the exits' unchecked). -/
def rOk2 (mn : Nat) : Bool :=
  match wR mn with
  | some [l0, l1, l2] =>
    l0.stop == .at 61 && l1.stop == .at 30 && l2.stop == .at 202 &&
      l0.conds == [(c15, true)] && l1.conds == [(cE, true), (c15, false)] && l2.conds == [(cE, false), (c15, false)] &&
      addOk l0.S mn && addOk l1.S mn && addOk l2.S mn && l0.S.reg .r12 == some (.reg .rbx) &&
      l0.S.reg .rbx == some (.load 0 192 8) && l1.S.reg .rbx == some (.load 0 192 8) &&
      l0.S.reg .rcx == some (.load 0 120 8) && l0.S.reg .r14 == some (.reg .r14) && l0.S.reg .r15 == some (.reg .r15) &&
      l1.S.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1))
  | _ => false

omit [Host] in
theorem r_ok2 : ∀ n < 8, rOk2 (n + 1) = true := by decide +kernel

omit [Host] in
theorem w128_lo (d : DataMem) (a : BitVec 64) : (word128 d a).extractLsb' 0 64 = word d a :=
  BitVec.extractLsb'_append64_lo _ _

omit [Host] in
theorem w128_hi (d : DataMem) (a : BitVec 64) : (word128 d a).extractLsb' 64 64 = word d (a + BitVec.ofNat 64 8) :=
  BitVec.extractLsb'_append64_hi _ _

/-- **The add-in's memory**: the chunk's `mn` elements get the reduced sums. -/
theorem tk_add {m : MachineData} (hpre : Pre m) {i kk mn : Nat} (hlt : 8 * kk + mn ≤ oL m i)
    {st st' : MachineState} (hT : Tk m i (8 * kk) true st)
    (hred : ∀ e < 8, ∀ c < 2, word st.data.dmem (G m + BitVec.ofNat 64 (480 + 16 * e + 8 * c)) =
      red64 (acc m (tN m) i (8 * kk + e) c 0) (acc m (tN m) i (8 * kk + e) c 1)) (hmn : mn ≤ 8)
    (hel : ∀ w < 2 * mn, word st'.data.dmem (oB m i + BitVec.ofNat 64 (128 * kk) + BitVec.ofNat 64 (8 * w)) =
      word st.data.dmem (oB m i + BitVec.ofNat 64 (128 * kk) + BitVec.ofNat 64 (8 * w)) ^^^
        word st.data.dmem (G m + BitVec.ofNat 64 (480 + 8 * w)))
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ p, X p → ((G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 896) ∨
      ((oB m i).toNat + 128 * kk ≤ p.toNat ∧ p.toNat < (oB m i).toNat + 128 * kk + 16 * mn)) :
    Tk m i (8 * kk + mn) true st' := by
  have hge := hT.ge
  have hlt' := hT.lt
  obtain ⟨_, g1, g2, g3, g4, g5⟩ := gp hpre
  have kB := hpre.kB
  have b0 := hpre.bNw
  unfold Apart at kB
  unfold NoWrap at b0
  have hob := oB_nat hpre hge hlt'
  have hch := ch_le hpre hge hlt'
  have hkeep : ∀ x, x + 8 ≤ 16 * oL m i → (x + 8 ≤ 128 * kk ∨ 128 * kk + 16 * mn ≤ x) →
      word st'.data.dmem (oB m i + BitVec.ofNat 64 x) = word st.data.dmem (oB m i + BitVec.ofNat 64 x) := by
    intro x hx hr
    exact keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      rw [toNat_add_ofNat _ _ (by omega)]
      rcases hX p hp with h | h <;> omega
  refine ⟨hge, hlt', fun i' h1 h2 j' hj' c hc => ?_, fun _ j' h1 h2 => ?_, ?_⟩
  · rcases Nat.lt_or_ge i' i with hi | hi
    · have hj2 := hj'
      simp only [hi, ↓reduceIte] at hj2
      have ha := ch_apart hpre h1 hi hlt'
      have hc' := ch_le hpre h1 (by omega)
      have ho' := oB_nat hpre h1 (by omega)
      rw [keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
        rw [toNat_add_ofNat _ _ (by omega)]
        rcases hX p hp with h | h <;> omega]
      exact hT.done i' h1 h2 j' (by simp only [hi, ↓reduceIte]; exact hj2) c hc
    · have hii : i' = i := by omega
      subst hii
      simp only [Nat.lt_irrefl, ↓reduceIte] at hj'
      rcases Nat.lt_or_ge j' (8 * kk) with hj | hj
      · rw [hkeep _ (by omega) (.inl (by omega))]
        exact hT.done i' h1 h2 j' (by simp only [Nat.lt_irrefl, ↓reduceIte]; exact hj) c hc
      · obtain ⟨e, rfl⟩ : ∃ e, j' = 8 * kk + e := ⟨j' - 8 * kk, by omega⟩
        have hw := hel (2 * e + c) (by omega)
        rw [offA, show 128 * kk + 8 * (2 * e + c) = 16 * (8 * kk + e) + 8 * c by omega] at hw
        rw [hw, show 480 + 8 * (2 * e + c) = 480 + 16 * e + 8 * c by omega, hred e (by omega) c hc]
        have hax := hT.rest rfl (8 * kk + e) (by omega) (by omega)
        unfold newW
        rw [← hax]
        rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
        · simp only [Nat.mul_zero, Nat.add_zero]
          rw [w128_lo]
        · simp only [Nat.mul_one]
          rw [w128_hi, offA]
  · rw [← hT.rest rfl j' (by omega) h2]
    refine w128_eq (hkeep _ (by omega) (.inr (by omega))) ?_
    rw [offA]
    exact hkeep _ (by omega) (.inr (by omega))
  · refine (hT.frame.trans hf).mono fun p hp => hp.elim id fun h => ?_
    rcases hX p h with h | h
    · exact wr_fr hpre h
    · exact .inl ⟨i, hge, by simp, by rw [inRange_iff (by rw [hob]; omega)]; omega⟩

theorem done_next {m : MachineData} {d : DataMem} {i : Nat} (h : Done m d i (oL m i)) : Done m d (i + 1) 0 := by
  intro i' h1 h2 j' hj c hc
  rcases Nat.lt_or_ge i' i with hi | hi
  · simp only [show i' < i + 1 by omega, ↓reduceIte] at hj
    exact h i' h1 (by omega) j' (by simp only [hi, ↓reduceIte]; exact hj) c hc
  · rcases (show i' = i ∨ i' = i + 1 by omega) with rfl | rfl
    · simp only [show i' < i' + 1 by omega, ↓reduceIte] at hj
      exact h i' h1 (Nat.le_refl _) j' (by simp only [Nat.lt_irrefl, ↓reduceIte]; exact hj) c hc
    · simp at hj

/-- What an add-in leaf's state gives: RSP, RBP, the elements' words, the frame. -/
theorem add_of {m : MachineData} {i kk mn : Nat} {st st' : MachineState} {S : SState}
    (hwf : (Env.ofMachine st.data [(G m, 896), (oB m i + BitVec.ofNat 64 (128 * kk), 16 * mn)] (fun _ => 0) 0).WF)
    (hm : Match (Env.ofMachine st.data [(G m, 896), (oB m i + BitVec.ofNat 64 (128 * kk), 16 * mn)] (fun _ => 0) 0)
      S st'.data) (hmG : Mapped st.data.dmem (G m) 896)
    (hm1 : Mapped st.data.dmem (oB m i + BitVec.ofNat 64 (128 * kk)) (16 * mn)) (hmn : mn ≤ 8)
    (hok : addOk S mn = true) :
    rspOf st'.data = G m + BitVec.ofNat 64 96 ∧ st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp ∧
      (∀ w < 2 * mn, word st'.data.dmem (oB m i + BitVec.ofNat 64 (128 * kk) + BitVec.ofNat 64 (8 * w)) =
        word st.data.dmem (oB m i + BitVec.ofNat 64 (128 * kk) + BitVec.ofNat 64 (8 * w)) ^^^
          word st.data.dmem (G m + BitVec.ofNat 64 (480 + 8 * w))) ∧
      SameOutside st.data.dmem st'.data.dmem (fun p =>
        ((G m).toNat + 256 ≤ p.toNat ∧ p.toNat < (G m).toNat + 400) ∨
          ((oB m i + BitVec.ofNat 64 (128 * kk)).toNat ≤ p.toNat ∧
            p.toNat < (oB m i + BitVec.ofNat 64 (128 * kk)).toNat + 16 * mn)) := by
  unfold addOk at hok
  ok_split hok with hsp hbp hel hww hrg
  refine ⟨(hm.regs .rsp _ hsp).trans (eval_ptr rfl 96), hm.regs .rbp _ hbp, fun w hw => ?_,
    (hm.sameOutside_within hwf hww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_⟩
  · rw [hm.word hwf (r := 1) (sz := 16 * mn) (by rw [hrg]; rfl) rfl (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp hel w (List.mem_range.mpr hw))]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [load_eq (r := 1) rfl hm1 (by omega), load_eq (r := 0) rfl hmG (by omega)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr ⟨by simp only at h1; omega, h2⟩
    · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl ⟨h1, h2⟩


omit [Host] in
theorem beqN {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · intro h; rw [h]

/-- The add-in's regions: the frame, or the chunk's elements inside `basis`. -/
theorem addX {m : MachineData} (hpre : Pre m) {i kk mn : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m)
    (hl : 8 * kk + mn ≤ oL m i) (hk : 8 * kk < oL m i) {p : BitVec 64}
    (hp : ((G m).toNat + 256 ≤ p.toNat ∧ p.toNat < (G m).toNat + 400) ∨
      ((oB m i + BitVec.ofNat 64 (128 * kk)).toNat ≤ p.toNat ∧
        p.toNat < (oB m i + BitVec.ofNat 64 (128 * kk)).toNat + 16 * mn)) :
    (((G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 896) ∨
      ((oB m i).toNat + 128 * kk ≤ p.toNat ∧ p.toNat < (oB m i).toNat + 128 * kk + 16 * mn)) ∧
      (((G m).toNat + 200 ≤ p.toNat ∧ p.toNat < (G m).toNat + 896) ∨ BA m p) := by
  have hch := ch_le hpre h1 h2
  have hob := oB_nat hpre h1 h2
  have b0 := hpre.bNw
  unfold NoWrap at b0
  have hb1 : (oB m i + BitVec.ofNat 64 (128 * kk)).toNat = (oB m i).toNat + 128 * kk := toNat_add_ofNat _ _ (by omega)
  rw [hb1] at hp
  unfold BA
  rcases hp with h | h
  · exact ⟨.inl ⟨by omega, by omega⟩, .inl ⟨by omega, by omega⟩⟩
  · exact ⟨.inr h, .inr ⟨by omega, by omega⟩⟩

/-- **The add-in**: the chunk's elements updated; the next chunk, the next task, or past the range. -/
theorem rstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i kk : Nat} (st : MachineState)
    (hZ : Z167 k m i kk st) (h13 : st.data.regs.get64 .r13 = oB m i + BitVec.ofNat 64 (128 * kk + 16 * mnK m i kk)) :
    Eventually (step1 Host.exe) (fun st => C61 k m i (kk + 1) st ∨ H30 k m (i + 1) st ∨ EX k m st) st := by
  have hge := hZ.tk.ge
  have hlt := hZ.tk.lt
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hk := hZ.fix.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  have hch := ch_le hpre hge hlt
  have hob := oB_nat hpre hge hlt
  have b0 := hpre.bNw
  have kB := hpre.kB
  unfold NoWrap at b0
  unfold Apart at kB
  have hzl := hZ.lt
  have hmn8 : mnK m i kk ≤ 8 := Nat.min_le_right _ _
  have hmnO : mnK m i kk ≤ oL m i - 8 * kk := Nat.min_le_left _ _
  have hmnL : 8 * kk + mnK m i kk ≤ oL m i := by omega
  have hmn1 : 1 ≤ mnK m i kk := Nat.le_min.mpr ⟨by omega, by decide⟩
  have hb1 : (oB m i + BitVec.ofNat 64 (128 * kk)).toNat = (oB m i).toNat + 128 * kk := toNat_add_ofNat _ _ (by omega)
  obtain ⟨hm1, hn1⟩ := part_ok hpre.bMap hpre.bNw hk (b := oB m i + BitVec.ofNat 64 (128 * kk))
    (n := 16 * mnK m i kk) (by omega) (by omega)
  have a1 : Apart (G m) 896 (oB m i + BitVec.ofNat 64 (128 * kk)) (16 * mnK m i kk) := by unfold Apart; rw [hb1]; omega
  let E := Env.ofMachine st.data [(G m, 896), (oB m i + BitVec.ofNat 64 (128 * kk), 16 * mnK m i kk)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hm1, hn1⟩, trivial⟩ (by simp [E, a1])
  have hm : Match E (SR (mnK m i kk)) st.data := by
    have h0 : Match E (init [896, 16 * mnK m i kk] [(.rsp, .ptr 0 96), (.r12, .ptr 1 0),
        (.r13, .ptr 1 (16 * mnK m i kk))]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hZ.rsp.trans (eval_ptr rfl 96).symm,
        hZ.r12.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, h13.trans (by
          show _ = E.base 1 + BitVec.ofInt 64 ((16 * mnK m i kk : Nat) : Int)
          rw [Env.base_eq (b := oB m i + BitVec.ofNat 64 (128 * kk)) (n := 16 * mnK m i kk) rfl, BitVec.ofInt_natCast,
            offA]), trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 896) rfl]; omega)
  have hbN : bN m < 2 ^ 64 := (cw m 56).isLt
  have hi64 : i + 1 < 2 ^ 64 := by
    have := (m.regs.get64 .rdx).isLt; simp only [Width.bits] at this; unfold eOf at hlt; omega
  have hc15 : c15.eval E = !decide (oL m i - 8 * kk - mnK m i kk = 0) := by
    simp only [c15, SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self]
    rw [show E.regs .r15 = _ from hZ.r15, beqN (by omega) (by decide)]
  have hcE : cE.eval E = !decide (i + 1 = eOf m) := by
    simp only [cE, SBool.eval, CmpOp.apply, low_W64, Sym.eval]
    rw [show E.regs .r14 = _ from hZ.r14, addN, load_eq (r := 0) rfl hmG (by decide), hZ.cst.c184,
      toN (m.regs.get64 .rdx), beqN hi64 (m.regs.get64 .rdx).isLt]
    rfl
  have h := r_ok2 (mnK m i kk - 1) (by omega)
  rw [show mnK m i kk - 1 + 1 = mnK m i kk by omega] at h
  unfold rOk2 at h
  split at h
  next l0 l1 l2 heq =>
    ok_split h with s0 s1 s2 c0 c1 c2 a0 a1' a2 r12e rbx0 rbx1 rcx0 r140 r150 r141
    refine walk_then hp heq hwf ⟨by show Stop.RetOk E k l0.stop; rw [s0]; trivial,
      by show Stop.RetOk E k l1.stop; rw [s1]; trivial, by show Stop.RetOk E k l2.stop; rw [s2]; trivial, trivial⟩
      hZ.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)),
        fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)), trivial⟩
    · rw [c0] at hc
      rw [s0] at hpc'
      have hx : c15.eval E = true := hc.1
      rw [hc15] at hx
      have hx' : oL m i - 8 * kk - mnK m i kk ≠ 0 := by simpa using hx
      have hm8 : mnK m i kk = 8 := by
        rcases Nat.le_total (oL m i - 8 * kk) 8 with h | h
        · rw [mnK, Nat.min_eq_left h] at hx'; omega
        · unfold mnK; exact Nat.min_eq_right h
      obtain ⟨hsp', hbp', hel, hf⟩ := add_of hwf hm' hmG hm1 hmn8 a0
      have htk := tk_add hpre hmnL hZ.tk hZ.red hmn8 hel hf fun p hp => (addX hpre hge hlt hmnL hzl hp).1
      refine ⟨hpc', by omega, (hm'.regs .rcx _ rcx0).trans ((load_eq (r := 0) rfl hmG (by decide)).trans hZ.w120),
        (hm'.regs .r12 _ r12e).trans (hZ.rbx.trans (by rw [hm8, show 128 * kk + 16 * 8 = 128 * (kk + 1) by omega])),
        (hm'.regs .r15 _ r150).trans (hZ.r15.trans (by rw [hm8, show oL m i - 8 * kk - 8 = oL m i - 8 * (kk + 1) by
          omega])), (hm'.regs .r14 _ r140).trans hZ.r14,
        (hm'.regs .rbx _ rbx0).trans ((load_eq (r := 0) rfl hmG (by decide)).trans (hZ.cst.cs (192, 32) (by decide))),
        hsp', fix_keep hpre hZ.fix hf (fun p hp => ?_) hbp' hm'.df (hm'.kept hwf),
        cst_keep hpre hZ.cst hf fun p hp => ?_, by rw [show 8 * (kk + 1) = 8 * kk + mnK m i kk by omega]; exact htk⟩
      · rcases (addX hpre hge hlt hmnL hzl hp).2 with h | h
        · exact .inl ⟨by omega, h.2⟩
        · exact .inr h
      · rcases (addX hpre hge hlt hmnL hzl hp).2 with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
    · rw [c1] at hc
      rw [s1] at hpc'
      have hx : c15.eval E = false := hc.2.1
      have hy : cE.eval E = true := hc.1
      rw [hc15] at hx
      rw [hcE] at hy
      have hx' : oL m i - 8 * kk - mnK m i kk = 0 := by simpa using hx
      have hy' : i + 1 ≠ eOf m := by simpa using hy
      obtain ⟨hsp', hbp', hel, hf⟩ := add_of hwf hm' hmG hm1 hmn8 a1'
      have htk := tk_add hpre hmnL hZ.tk hZ.red hmn8 hel hf fun p hp => (addX hpre hge hlt hmnL hzl hp).1
      rw [show 8 * kk + mnK m i kk = oL m i by omega] at htk
      refine ⟨hpc', ?_, (hm'.regs .rbx _ rbx1).trans ((load_eq (r := 0) rfl hmG (by decide)).trans
        (hZ.cst.cs (192, 32) (by decide))), hsp', fix_keep hpre hZ.fix hf (fun p hp => ?_) hbp' hm'.df (hm'.kept hwf),
        cst_keep hpre hZ.cst hf fun p hp => ?_,
        ⟨by omega, by omega, done_next htk.done, fun h => absurd h (by decide), htk.frame⟩⟩
      · rw [hm'.regs .r14 _ r141]
        show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
        rw [hZ.r14, addN]
      · rcases (addX hpre hge hlt hmnL hzl hp).2 with h | h
        · exact .inl ⟨by omega, h.2⟩
        · exact .inr h
      · rcases (addX hpre hge hlt hmnL hzl hp).2 with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
    · rw [c2] at hc
      rw [s2] at hpc'
      have hx : c15.eval E = false := hc.2.1
      have hy : cE.eval E = false := hc.1
      rw [hc15] at hx
      rw [hcE] at hy
      have hx' : oL m i - 8 * kk - mnK m i kk = 0 := by simpa using hx
      have hy' : i + 1 = eOf m := by simpa using hy
      obtain ⟨hsp', hbp', hel, hf⟩ := add_of hwf hm' hmG hm1 hmn8 a2
      have htk := tk_add hpre hmnL hZ.tk hZ.red hmn8 hel hf fun p hp => (addX hpre hge hlt hmnL hzl hp).1
      rw [show 8 * kk + mnK m i kk = oL m i by omega] at htk
      refine ⟨hpc', fix_keep hpre hZ.fix hf (fun p hp => ?_) hbp' hm'.df (hm'.kept hwf), ?_, ?_⟩
      · rcases (addX hpre hge hlt hmnL hzl hp).2 with h | h
        · exact .inl ⟨by omega, h.2⟩
        · exact .inr h
      · rw [← hy']; exact done_next htk.done
      · rw [← hy']; exact htk.frame
  next => exact absurd h (by simp)

end

end

end X86.Pilot.InduceBasisTask
