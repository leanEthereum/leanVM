module

public import X86.Pilot.PairSteps2

/-!
# `keccak_gkr::table::Summand::pair`: a turn's blocks

From the turn loop's head, the bounds checks (ten traps, each refuted: `BITS` bounds the positions, `Pre` the
lengths) and the blocks `x`, `y`, the constant and zeros, to the `k` loop's first head (`turn`). The walk reads
`low[b + z..]`, `low[c + z..]`, `high[b + z..]`, `high[c + z..]` and `constant[a + z..]` as regions of their own
(`RM`), apart by `Apt` and by `b` and `c` lying in different lanes (`bc_apart`).
-/

namespace X86.Pilot.PairSteps4

open X86.Sym X86.Code.F.Pair_5591b055 X86.Pilot.PairWalks X86.Pilot.PairModel X86.Pilot.PairInv X86.Pilot.PairSteps
open X86.Pilot.PairSteps2
open X86.Pilot.Along (along)

@[expose] public section

/-! ## Arithmetic -/

theorem bc_apart (t : Nat) : posB t + 8 ≤ posC t ∨ posC t + 8 ≤ posB t := by
  unfold posB posC along
  omega

theorem shl4 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

theorem addN (a b : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]

theorem subN (a : Nat) (h : 1 ≤ a) (h' : a < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (a - 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, lt64 h', lt64 (by decide), lt64 (by omega)]
  simp only [Width.bits]
  omega

theorem ult_false {x y : BitVec 64} (h : y.toNat ≤ x.toNat) : CmpOp.apply .ult .W64 x y = false := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_false_iff_not]
  omega

theorem ult_true {x y : BitVec 64} (h : x.toNat < y.toNat) : CmpOp.apply .ult .W64 x y = true := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq]
  exact h

theorem le7_false {x y : BitVec 64} (h : y.toNat + 8 ≤ x.toNat) :
    (CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 x y) (BitVec.ofNat 64 7) ||
      CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 x y) (BitVec.ofNat 64 7)) = false := by
  have hs : (BinOp.apply .sub .W64 x y).toNat = x.toNat - y.toNat := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_sub]
    omega
  rw [ult_false (by rw [hs, lt64 (by decide)]; omega), eqLit (by decide), hs]
  simp only [Bool.false_or, decide_eq_false_iff_not]
  omega

/-! ## The environment -/

/-- The turn's regions. -/
def RM (m : MachineData) (t : Nat) : List (BitVec 64 × Nat) :=
  [(G m, 2304), (lowP m + BitVec.ofNat 64 (16 * posB t), 128), (lowP m + BitVec.ofNat 64 (16 * posC t), 128),
    (highP m + BitVec.ofNat 64 (16 * posB t), 128), (highP m + BitVec.ofNat 64 (16 * posC t), 128),
    (cP m + BitVec.ofNat 64 (16 * posA t), 128)]

section
variable [XHostV]

/-- An input's word, apart from the frame, as the caller's. -/
theorem keepIn {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hf : SameOutside m.dmem d (fun p => InRange (G m) 2400 p))
    {P : BitVec 64} (hA : Apart P (16 * 1600) (G m) 2400) (hN : NoWrap P (16 * 1600)) {o : Nat}
    (ho : o + 8 ≤ 16 * 1600) : word d (P + BitVec.ofNat 64 o) = word m.dmem (P + BitVec.ofNat 64 o) := by
  have k0 := hpre.kNw
  unfold Apart at hA
  unfold NoWrap at hN k0
  refine keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => ?_
  rw [inRange_iff k0] at hp
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

omit [XHostV] in
/-- A part of an input, mapped. -/
theorem mapIn {m : MachineData} {d : DataMem} (hk : Kept m.dmem d) {P : BitVec 64} (hM : Mapped m.dmem P (16 * 1600))
    (hN : NoWrap P (16 * 1600)) {i : Nat} (hi : i + 8 ≤ 1600) :
    Mapped d (P + BitVec.ofNat 64 (16 * i)) 128 ∧ (P + BitVec.ofNat 64 (16 * i)).toNat = P.toNat + 16 * i := by
  have h0 := hN
  unfold NoWrap at h0
  have e : (P + BitVec.ofNat 64 (16 * i)).toNat = P.toNat + 16 * i := toNat_add_ofNat _ _ (by omega)
  exact ⟨(part_ok hM hN hk (by omega) (by omega)).1, e⟩

/-- A region's load, as the caller's element word. -/
theorem ldIn {m : MachineData} (hpre : Pre m) {st : MachineState} (hF : Fix m st) {P : BitVec 64}
    (hM : Mapped m.dmem P (16 * 1600)) (hN : NoWrap P (16 * 1600)) (hA : Apart P (16 * 1600) (G m) 2400) {i : Nat}
    (hi : i + 8 ≤ 1600) {R : List (BitVec 64 × Nat)} {j : Nat} (hR : R[j]? = some (P + BitVec.ofNat 64 (16 * i), 128))
    {ret : BitVec 64} {e h : Nat} (he : e < 8) (hh : h < 2) :
    (Env.ofMachine st.data R (fun _ => 0) ret).load j (8 * (2 * e + h)) 8 = elW m.dmem P (i + e) h := by
  rw [load_eq hR (mapIn hF.kept hM hN hi).1 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
    show 16 * i + 8 * (2 * e + h) = 16 * (i + e) + 8 * h by omega, keepIn hpre hF.frame hA hN (by omega)]
  rfl

theorem wfM {m : MachineData} (hpre : Pre m) (ha : Apt m) {t : Nat} (ht : t < 200) {st : MachineState}
    (hk : Kept m.dmem st.data.dmem) (ret : BitVec 64) : (Env.ofMachine st.data (RM m t) (fun _ => 0) ret).WF := by
  obtain ⟨hga, g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  have hA := posA_lt ht (e := 7) (by decide)
  have hB := posB_lt ht (e := 7) (by decide)
  have hC := posC_lt ht (e := 7) (by decide)
  have hbc := bc_apart t
  obtain ⟨m1, e1⟩ := mapIn hk hpre.lMap hpre.lNw (i := posB t) (by omega)
  obtain ⟨m2, e2⟩ := mapIn hk hpre.lMap hpre.lNw (i := posC t) (by omega)
  obtain ⟨m3, e3⟩ := mapIn hk hpre.hMap hpre.hNw (i := posB t) (by omega)
  obtain ⟨m4, e4⟩ := mapIn hk hpre.hMap hpre.hNw (i := posC t) (by omega)
  obtain ⟨m5, e5⟩ := mapIn hk hpre.cMap hpre.cNw (i := posA t) (by omega)
  have lK := hpre.lK
  have hK := hpre.hK
  have cK := hpre.cK
  have lh := ha.lh
  have cl := ha.cl
  have ch := ha.ch
  have l0 := hpre.lNw
  have h0 := hpre.hNw
  have c0 := hpre.cNw
  unfold Apart at lK hK cK lh cl ch
  unfold NoWrap at l0 h0 c0 hnG
  unfold RM
  env_wf

/-- The turn's facts the trap conditions read. -/
structure TV (m : MachineData) (t : Nat) (E : Env) : Prop where
  a : (Sym.bin .add .W64 (.reg .r10) (.load 0 160 8)).eval E = BitVec.ofNat 64 (posA t)
  b : (Sym.bin .add .W64 (.reg .r10) (.load 0 152 8)).eval E = BitVec.ofNat 64 (posB t)
  c : (Sym.bin .add .W64 (.reg .r10) (.load 0 144 8)).eval E = BitVec.ofNat 64 (posC t)
  w : 1600 ≤ ((Sym.load 0 136 8).eval E).toNat
  h : 1600 ≤ ((Sym.reg .r14).eval E).toNat

theorem tv {kk : Nat} {m : MachineData} (hpre : Pre m) {t : Nat} {st : MachineState} (hH : MH kk m t st)
    (ret : BitVec 64) : TV m t (Env.ofMachine st.data (RM m t) (fun _ => 0) ret) := by
  have hl := hH.lt
  obtain ⟨hmG, -⟩ := mapG hpre hH.fix.kept
  have hld : ∀ o, o + 8 ≤ 2304 → (Sym.load 0 o 8).eval (Env.ofMachine st.data (RM m t) (fun _ => 0) ret) =
      word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho => load_eq (r := 0) rfl hmG ho
  have hB := posB_lt hl (e := 7) (by decide)
  have hC := posC_lt hl (e := 7) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show BinOp.apply .add .W64 (st.data.regs.get64 .r10) ((Sym.load 0 160 8).eval _) = _
    rw [hld 160 (by decide), hH.r10, hH.wA, addN]
    unfold posA
    rw [Nat.add_comm]
  · show BinOp.apply .add .W64 (st.data.regs.get64 .r10) ((Sym.load 0 152 8).eval _) = _
    rw [hld 152 (by decide), hH.r10, hH.wB, addN]
    unfold posB
    rw [Nat.add_comm]
  · show BinOp.apply .add .W64 (st.data.regs.get64 .r10) ((Sym.load 0 144 8).eval _) = _
    rw [hld 144 (by decide), hH.r10, hH.wC, addN]
    unfold posC
    rw [Nat.add_comm]
  · rw [hld 136 (by decide), hH.fix.aWN]
    exact hpre.wLo
  · show 1600 ≤ (st.data.regs.get64 .r14).toNat
    rw [hH.r14]
    exact hpre.hLo

theorem matchM {kk : Nat} {m : MachineData} (hpre : Pre m) {t : Nat} {st : MachineState} (hH : MH kk m t st)
    (ret : BitVec 64) : Match (Env.ofMachine st.data (RM m t) (fun _ => 0) ret) SM st.data := by
  obtain ⟨hga, -, -, -, -⟩ := gp hpre
  have hl := hH.lt
  have hT := tv hpre hH ret
  obtain ⟨hmG, -⟩ := mapG hpre hH.fix.kept
  have hld : ∀ o, o + 8 ≤ 2304 → (Sym.load 0 o 8).eval (Env.ofMachine st.data (RM m t) (fun _ => 0) ret) =
      word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho => load_eq (r := 0) rfl hmG ho
  have hA := posA_lt hl (e := 7) (by decide)
  have hB := posB_lt hl (e := 7) (by decide)
  have hC := posC_lt hl (e := 7) (by decide)
  have sh : ∀ (x : Sym) (n : Nat), x.eval (Env.ofMachine st.data (RM m t) (fun _ => 0) ret) = BitVec.ofNat 64 n →
      n < 2 ^ 59 → (Sym.bin .shl .W64 x (.lit 4)).eval (Env.ofMachine st.data (RM m t) (fun _ => 0) ret) =
        BitVec.ofNat 64 (16 * n) := fun x n hx hn => by
    show BinOp.apply .shl .W64 (x.eval _) (BitVec.ofNat 64 4) = _
    rw [hx, shl4, lt64 (by omega)]
  have eA : aS.eval (Env.ofMachine st.data (RM m t) (fun _ => 0) ret) = BitVec.ofNat 64 (16 * posA t) :=
    sh _ _ hT.a (by omega)
  have eB : bS.eval (Env.ofMachine st.data (RM m t) (fun _ => 0) ret) = BitVec.ofNat 64 (16 * posB t) :=
    sh _ _ hT.b (by omega)
  have eC : cS.eval (Env.ofMachine st.data (RM m t) (fun _ => 0) ret) = BitVec.ofNat 64 (16 * posC t) :=
    sh _ _ hT.c (by omega)
  have h0 : Match (Env.ofMachine st.data (RM m t) (fun _ => 0) ret)
      (init [2304, 128, 128, 128, 128, 128] [(.rsp, .ptr 0 64), (.r8, .ptr 0 1632)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 64).symm,
      hH.r8.trans (eval_ptr rfl 1632).symm, trivial⟩ trivial trivial trivial
  have z : BitVec.ofInt 64 0 = BitVec.ofNat 64 0 := rfl
  refine ((((((h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_)
  · rw [Env.base_eq (b := G m) (n := 2304) rfl]; omega
  · show BinOp.apply .add .W64 ((Sym.load 0 128 8).eval _) (bS.eval _) = _
    rw [Env.base_eq (b := lowP m + BitVec.ofNat 64 (16 * posB t)) (n := 128) rfl, z, BitVec.add_zero,
        hld 128 (by decide),
      hH.fix.aL, eB]
    rfl
  · show BinOp.apply .add .W64 ((Sym.load 0 128 8).eval _) (cS.eval _) = _
    rw [Env.base_eq (b := lowP m + BitVec.ofNat 64 (16 * posC t)) (n := 128) rfl, z, BitVec.add_zero,
        hld 128 (by decide),
      hH.fix.aL, eC]
    rfl
  · show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (bS.eval _) = _
    rw [Env.base_eq (b := highP m + BitVec.ofNat 64 (16 * posB t)) (n := 128) rfl, z, BitVec.add_zero, hH.r15,
      eB]
    rfl
  · show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (cS.eval _) = _
    rw [Env.base_eq (b := highP m + BitVec.ofNat 64 (16 * posC t)) (n := 128) rfl, z, BitVec.add_zero, hH.r15,
      eC]
    rfl
  · show BinOp.apply .add .W64 ((Sym.load 0 104 8).eval _) (aS.eval _) = _
    rw [Env.base_eq (b := cP m + BitVec.ofNat 64 (16 * posA t)) (n := 128) rfl, z, BitVec.add_zero, hld 104 (by decide),
      hH.fix.aC, eA]
    rfl

end

end

end X86.Pilot.PairSteps4
