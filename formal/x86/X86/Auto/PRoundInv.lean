module

public import X86.Auto.PRoundKit
public import X86.Auto.PRoundWalks
public import X86.Auto.ViewLoad
public import X86.Auto.ViewEntry
public import X86.Auto.EvArith
public import X86.Auto.Leaf
public import X86.Pilot.HashManySetup
public meta import X86.Auto.PRoundWalks
public meta import X86.Sym

/-!
# `position_round`: the invariants and the entry

The cuts carry no vector registers, so the loop's `vmovups %ymm0` zero stores (`ymm0` zeroed outside the loop) read
an unknown register at the cut: `Zr` (`zmms .mm0 = 0`) rides in the invariants of the head and its carve and is
restored by the leaf back at the head. Every cut states the function's writes as `PostV`'s cells from the start (`Wr`:
only the frame below the return
slot), so every other cell of the entry's views is kept (`keep`) until the return writes the result. The head `I2`
(chunk `i` = ghost 22 over 128, `h` = `hAfter m i` at frame offset 248): `i < nCh`. `I4` back from the first call
(`acc = s1`, the loads `t1`, `line(2)[1]` kept in registers as born ghosts 40 to 43); `I6` back from the second
(`acc = s2`); `I8` back from the third (`h = hAfter m (i + 1)`). `I3`, `I5`, `I7` carve chunk `i` (ghosts 23, 24, 25).
-/

namespace X86.Auto.PRound

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Layer_position_round_e793e44d
open X86.Pilot.LayerMulAdd (mulP pxor)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

abbrev iN (g : Nat → BitVec 64) : Nat := (g 22).toNat / 128

def Keep (m : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 18 = tP m ∧ g 19 = BitVec.ofNat 64 (128 * nCh m) ∧ g 20 = (kap m).1 ∧ g 21 = (kap m).2 ∧
    (g 22).toNat = 128 * iN g

/-- The vector register the loop's zero stores use, zero (the cuts carry no vector registers). -/
def Zr (d : MachineData) : Prop := d.zmms.get512 .mm0 = 0

/-- The facts every cut of the chunk keeps: chunk `i` next, `h` the chunks' so far. -/
def B (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Keep m g ∧ iN g < nCh m ∧ Wr m d.dmem ∧ AccAt d.dmem m 248 (hAfter m (iN g)) 4
/-- The head. -/
def I2 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := B m g d ∧ Zr d
def I3 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := I2 m g d ∧ g 23 = tP m + g 22
/-- Back from the first call: `acc = s1`, `t1[0]` and `line(2)[1]` in the callee-saved registers. -/
def I4 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  B m g d ∧ AccAt d.dmem m 200 (s1 m (iN g)) 3 ∧ g 40 = (elt m (iN g) 2).1 ∧ g 41 = (lineP m (iN g) 2 1).1 ∧
    g 42 = (elt m (iN g) 2).2 ∧ g 43 = (lineP m (iN g) 2 1).2
def I5 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := I4 m g d ∧ g 24 = tP m + g 22
def I6 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  B m g d ∧ AccAt d.dmem m 200 (s2 m (iN g)) 3
def I7 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := I6 m g d ∧ g 25 = tP m + g 22
def I8 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Keep m g ∧ iN g < nCh m ∧ Wr m d.dmem ∧ AccAt d.dmem m 248 (hAfter m (iN g + 1)) 4

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = X86.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostV m st.data

/-! ## The entry -/

theorem entryA (hpre : PreV m) : At2H k m 368 [] cE (fun _ _ => True) (entryG m 368 []) ⟨m, Host.addrOf k⟩ :=
  At2H.entryV (rest := [(5, 64)]) hpre.sep (by simp) (by simp) (by simp)

/-- The bytes of whole chunks the binary computes. -/
theorem nbEval (hpre : PreV m) {env : Env} (hr : env.vars 3 = reg m .rdx) :
    nbX.eval env = BitVec.ofNat 64 (128 * nCh m) := by
  have h59 := hpre.nLt
  unfold nbX
  rw [ev_bin, ev_bin, ev_var, ev_lit, ev_lit, hr]
  have h1 : BinOp.apply .shl .W64 (reg m .rdx) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * nT m) := by
    rw [X86.Pilot.EqTableSerial.shlB _ (by decide)]
    unfold nT
    rw [show 2 ^ 4 = 16 from rfl, Nat.mul_comm]
  rw [h1]
  have hx : (BitVec.ofNat 64 (16 * nT m)).toNat = 16 * nT m := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega_only [h59])
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.and_comm, X86.Pilot.HashMany.mask63 _ (by rw [hx]; omega_only [h59]), hx]
  congr 2
  unfold nCh
  omega

/-- The condition's `& mask` of `16 len`, as the chunks' bytes. -/
theorem nbConc (hpre : PreV m) :
    BinOp.and.apply .W64 (m.regs.get64 .rdx * 16#64) 9223372036854775680#64 = BitVec.ofNat 64 (128 * nCh m) := by
  have h59 := hpre.nLt
  have h1 : m.regs.get64 .rdx * 16#64 = BitVec.ofNat 64 (16 * nT m) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
    show (m.regs.get64 .rdx).toNat * 16 % 2 ^ 64 = 16 * (m.regs.get64 .rdx).toNat % 2 ^ 64
    rw [Nat.mul_comm]
  have hx : (BitVec.ofNat 64 (16 * nT m)).toNat = 16 * nT m := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega_only [h59])
  rw [h1]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.and_comm, X86.Pilot.HashMany.mask63 _ (by rw [hx]; omega_only [h59]), hx]
  congr 2
  unfold nCh
  omega

theorem nbConc' (hpre : PreV m) :
    (BinOp.and.apply .W64 (9223372036854775680#64) (m.regs.get64 .rdx * 16#64)).toNat = 128 * nCh m := by
  have h1 := nbConc hpre
  simp only [BinOp.apply, low_W64, ext_W64] at h1 ⊢
  rw [BitVec.and_comm, h1, BitVec.toNat_ofNat]
  have := hpre.nLt
  exact Nat.mod_eq_of_lt (by unfold nCh nT at *; omega_only [this])

theorem nbPos (hpre : PreV m)
    (h : BinOp.and.apply .W64 (9223372036854775680#64) (m.regs.get64 .rdx * 16#64) ≠ 0#64) : 0 < nCh m := by
  refine Nat.pos_of_ne_zero fun h0 => h ?_
  have h1 := nbConc hpre
  rw [h0] at h1
  simp only [BinOp.apply, low_W64, ext_W64] at h1 ⊢
  rw [BitVec.and_comm]
  exact h1

theorem nbZero (hpre : PreV m)
    (h : (BinOp.and.apply .W64 (9223372036854775680#64) (m.regs.get64 .rdx * 16#64)).toNat = 0) : nCh m = 0 := by
  have h1 := nbConc hpre
  simp only [BinOp.apply, low_W64, ext_W64] at h1 h
  rw [BitVec.and_comm] at h
  rw [h1, BitVec.toNat_ofNat] at h
  have := hpre.nLt
  unfold nCh nT at *
  rw [Nat.mod_eq_of_lt (by omega_only [this])] at h
  omega_only [h]

/-- **A return writing the result**: `PostV` from the leaf's cells (the frame and the result's 64 bytes), `Saved`,
and the result's words. -/
theorem leafPost (hpre : PreV m) {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {S : SState} (hA : At2H k m 368 [] A P g st) (hr0 : A.rs[0]? = some (17, 376))
    (hr1 : A.rs[1]? = some (5, 64)) (hm : Match (A.envAt k g st.data) S st'.data)
    (hok : wrOkR 368 [(1, 0, 64)] S = true) (hW : Wr m st.data.dmem) (hsv : Saved m st'.data)
    (hout : ∀ j < 4, outW st'.data.dmem m j 0 = (hAfter m (nCh m) j).1 ∧
      outW st'.data.dmem m j 1 = (hAfter m (nCh m) j).2) : PostV m st'.data := by
  have hs := At2H.leafCells hA hr0 hm hok
  have hg5 : g 5 = outP m := Fixed.rdi hA.fixed
  have hn := nwW hpre
  have hno : NoWrap (outP m) 64 := hpre.sep.nw (outP m, 64) (by simp [own])
  refine ⟨⟨SameOutside.cells (F := [(W m, 368), (outP m, 64)]) (hW.mono fun a ⟨c, hc, h⟩ =>
    ⟨c, by simp at hc; simp [hc], h⟩) hs fun c hc => ?_, hsv⟩, hout⟩
  simp only [cellsOf, hr1, List.filterMap_cons, Option.map_some, List.filterMap_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨(W m, 368), by simp, wi_refl _, hn.mono (by omega)⟩
  · refine ⟨(outP m, 64), by simp, ?_, hno⟩
    rw [hg5]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact wi_refl _

omit [XHostV] [AllocModel] in
theorem all8 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6)
    (h7 : P 7) : ∀ q < 8, P q := by
  intro q hq
  match q, hq with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6
  | 7, _ => exact h7
  | n + 8, h => exact absurd h (by omega)

omit [XHostV] [AllocModel] in
/-- No chunk yet: `h` zero. -/
theorem accZero {d : DataMem} (hz : ∀ q < 8, word d (W m + BitVec.ofNat 64 (248 + 8 * q)) = 0) :
    AccAt d m 248 (hAfter m 0) 4 := fun j hj =>
  ⟨by rw [show 248 + 16 * j = 248 + 8 * (2 * j) by omega]; exact hz (2 * j) (by omega),
    by rw [show 248 + 16 * j + 8 = 248 + 8 * (2 * j + 1) by omega]; exact hz (2 * j + 1) (by omega)⟩

/-- The heap range: the chunks, a read-only cell. -/
theorem entryH (hpre : PreV m) : At2H k m 368 [] c1 (fun _ _ => True) (entryG m 368 []) ⟨m, Host.addrOf k⟩ := by
  have hE := entryA (k := k) hpre
  refine at2H_cut rfl (At2H.addHeapRo hE rfl hpre.sep (e := (.var 4, nbX)) (x := tP m) (l := 128 * nCh m) ?_
    (by simp [ro]) ?_ ?_ ?_ trivial)
  · refine Prod.ext ?_ ?_
    · simp only [ev_var, vars_envAt]
      exact Fixed.rsi hE.fixed
    · rw [nbEval hpre (by simp only [vars_envAt]; exact Fixed.rdx hE.fixed), BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := hpre.nLt; unfold nCh; omega_only [this])
  · intro r b n hb
    have hb' : [(W m, 376), (outP m, 64)][r]? = some (b, n) := hb
    rcases r with _ | _ | r <;> simp at hb' <;> obtain ⟨rfl, rfl⟩ := hb'
    · exact ⟨(W m, 376), by simp [own], wi_refl _⟩
    · exact ⟨(outP m, 64), by simp [own], wi_refl _⟩
  · exact fun y hy => by cases hy
  · intro o ho
    cases ho

theorem step0 (hp : Placed code k) (hpre : PreV m) :
    Eventually stepX (fun st => Ret m st ∨ ∃ g, At2H k m 368 [] c2 (I2 m) g st) ⟨m, Host.addrOf k⟩ := by
  have hE := entryH (k := k) hpre
  refine hE.walk hp wH (by walk_ret) ?_
  auto_leaves ret (
    auto_retW hE [1]
    refine .inl ⟨h1, h2, leafPost hpre hE rfl rfl hm (by decide +kernel) (SameOutside.refl _ _) h3 ?_⟩
    conds hc []
    have hc' := hc
    simp only [show entryG m 368 [] 3 = m.regs.get64 .rdx from rfl] at hc'
    have h0 := nbZero hpre hc'
    have hg5 : (entryG m 368 []) 5 = outP m := rfl
    have hz : ∀ q < 8, word st'.data.dmem (outP m + BitVec.ofNat 64 (8 * q)) = 0 := by
      refine all8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        exact (At2H.leafWord hE hm (r := 1) rfl (by decide) (t := .lit 0) (by decide +kernel)).trans rfl
    intro j hj
    rw [h0]
    refine ⟨?_, ?_⟩
    · show word _ (outP m + BitVec.ofNat 64 (16 * j + 8 * 0)) = 0
      rw [show 16 * j + 8 * 0 = 8 * (2 * j) by omega]; exact hz _ (by omega)
    · show word _ (outP m + BitVec.ofNat 64 (16 * j + 8 * 1)) = 0
      rw [show 16 * j + 8 * 1 = 8 * (2 * j + 1) by omega]; exact hz _ (by omega)) cut (
    auto_toH hE c2 (I2 m) [I2, B, Keep, iN] with named pre (
      have hZ : Zr st'.data := (hm.vregs .mm0 _ (by decide +kernel)).trans eval_zeroLanes
      have hnb := nbConc hpre
      conds hc []
      have hc' := hc
      simp only [show entryG m 368 [] 3 = m.regs.get64 .rdx from rfl] at hc'
      have hpos : 0 < nCh m := nbPos hpre (fun h0 => hc' (by rw [h0]; rfl))
      have hpos' : (0#64).toNat / 128 < nCh m := hpos
      have hW : Wr m st'.data.dmem := Wr.step (fun a _ => rfl) (At2H.leafFr hE rfl hm (by decide +kernel))
      have hz : ∀ q < 8, word st'.data.dmem (W m + BitVec.ofNat 64 (248 + 8 * q)) = 0 := by
        refine all8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          exact (At2H.leafWord hE hm (r := 0) rfl (by decide) (t := .lit 0) (by decide +kernel)).trans rfl
      have hAz : AccAt st'.data.dmem m 248 (hAfter m ((0#64).toNat / 128)) 4 := accZero (m := m) hz)
    · exact fun q hq => nomatch hq)

end

end

end X86.Auto.PRound
