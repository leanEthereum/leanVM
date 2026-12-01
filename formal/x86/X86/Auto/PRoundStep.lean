module

public import X86.Auto.PRoundInv
public import X86.Auto.CallKit
public meta import X86.Auto.PRoundInv
public meta import X86.Sym

/-!
# `position_round`: the carves and the calls
-/

namespace X86.Auto.PRound

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Layer_position_round_e793e44d
open X86.Pilot.LayerMulAdd (mulP pxor)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- The loop's address facts: no wrapping, the element inside the chunks. -/
theorem keepNat (hpre : PreV m) {g : Nat → BitVec 64} (hK : Keep m g) (hlt : iN g < nCh m) :
    (g 19).toNat = 128 * nCh m ∧ (g 18 + g 22).toNat = (g 18).toNat + (g 22).toNat ∧
      (g 22).toNat + 128 ≤ 128 * nCh m := by
  obtain ⟨h18, h19, -, -, h22⟩ := hK
  have hnw := hpre.sep.nw (tP m, 128 * nCh m) (by simp [ro])
  unfold NoWrap at hnw
  dsimp only at hnw
  have h59 := hpre.nLt
  have e2 : (g 19).toNat = 128 * nCh m := by
    rw [h19, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by unfold nCh; omega_only [h59])
  refine ⟨e2, ?_, by omega⟩
  rw [BitVec.toNat_add, h18]
  exact Nat.mod_eq_of_lt (by omega)

/-- Chunk `i` carved: the head's facts. -/
theorem stepC (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 368 [] c2 (I2 m) g st) :
    At2H k m 368 [] c3 (I3 m) (carveG c2 c3 23 eX (c2.envAt k g st.data)) st := by
  obtain ⟨⟨hK, hlt, hW, hH⟩, hZ⟩ := id hA.p
  have hy : (c2.H k g st.data)[0]? = some (g 18, (g 19).toNat) := rfl
  refine At2H.carveH hA 23 128 0 eX ok23 hy ?_ ?_
  · obtain ⟨e2, e1, e3⟩ := keepNat hpre hK hlt
    unfold Within
    auto_ghosts
    omega
  · unfold I3 I2 B Keep iN
    auto_ghosts
    exact ⟨⟨⟨hK, hlt, hW, hH⟩, hZ⟩, by rw [hK.1]⟩

/-- A word of the carved chunk a leaf loads, as the entry's memory. -/
theorem ldElt (hpre : PreV m) {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2H k m 368 [] A P g st) {j : Nat} (hr : A.rs[2]? = some (j, 128))
    (hK : Keep m g) (hlt : iN g < nCh m) (hW : Wr m st.data.dmem) (hg : g j = tP m + g 22) {o : Nat}
    (ho : o + 8 ≤ 128) :
    (Sym.load 2 o 8).eval (A.envAt k g st.data) = word m.dmem (tP m + BitVec.ofNat 64 (128 * iN g + o)) := by
  have hS := hpre.sep.kept hA.kept
  obtain ⟨-, e1, e3⟩ := keepNat hpre hK hlt
  have h22 : g 22 = BitVec.ofNat 64 (128 * iN g) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hK.2.2.2.2]
    exact (Nat.mod_eq_of_lt (by have := hK.2.2.2.2; omega)).symm
  have h := At2H.ldOwnW (k := k) (c := A) (g := g) hS (x := tP m) (l := 128 * nCh m) (by simp [ro]) hr
    (off := 128 * iN g)
    (by rw [hg, h22]) (by have := hK.2.2.2.2; omega) ho
  have hs := keep hpre hW (j := 2) (c := (tP m, 128 * nCh m)) rfl (by decide)
  have hn : NoWrap (tP m) (128 * nCh m) := hpre.sep.nw (tP m, 128 * nCh m) (by simp [ro])
  refine h.trans ?_
  exact SameOn.word hs hn (o := 128 * iN g + o) (by have := hK.2.2.2.2; omega)

omit [XHostV] [AllocModel] in
theorem aW_eq {d : MachineData} {oa : Nat} (h : LayerMulAdd.AOf d = W m + BitVec.ofNat 64 oa) (i q : Nat) :
    LayerMulAdd.aW d i q = word d.dmem (W m + BitVec.ofNat 64 (oa + (16 * i + 8 * q))) := by
  unfold LayerMulAdd.aW
  rw [h, ← add_ofNat_add]

omit [XHostV] [AllocModel] in
theorem bW_eq {d : MachineData} {ob : Nat} (h : LayerMulAdd.BOf d = W m + BitVec.ofNat 64 ob) (i q : Nat) :
    LayerMulAdd.bW d i q = word d.dmem (W m + BitVec.ofNat 64 (ob + (16 * i + 8 * q))) := by
  unfold LayerMulAdd.bW
  rw [h, ← add_ofNat_add]

omit [XHostV] [AllocModel] in
theorem cW_eq {d : MachineData} {oc : Nat} (h : LayerMulAdd.COf d = W m + BitVec.ofNat 64 oc) (d' : DataMem)
    (j q : Nat) : LayerMulAdd.cW d' d j q = word d' (W m + BitVec.ofNat 64 (oc + (16 * j + 8 * q))) := by
  unfold LayerMulAdd.cW
  rw [h, ← add_ofNat_add]

omit [AllocModel] in
/-- The zero stores of a zero vector register. -/
theorem evZ (env : Env) (h : env.zmms .mm0 = 0) (k : Nat) :
    (Sym.vlane (VSym.un VUn.low AvxWidth.W256 (VSym.reg RegMm.mm0)) k).eval env = 0 := by
  show ((VSym.un VUn.low AvxWidth.W256 (VSym.reg RegMm.mm0)).eval env).extractLsb' (64 * k) 64 = 0
  simp only [VSym.eval, VUn.apply, h]
  have e : vext AvxWidth.W256 (vlow AvxWidth.W256 (0 : BitVec 512)) = 0 := by decide +kernel
  rw [e]
  simp

omit [XHostV] [AllocModel] in
theorem all6 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ q < 6, P q := by
  intro q hq
  match q, hq with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | n + 6, h => exact absurd h (by omega)

omit [XHostV] [AllocModel] in
theorem xor_apply (a b : BitVec 64) : BinOp.xor.apply Width.W64 a b = a ^^^ b := by
  simp [BinOp.apply, low_W64, ext_W64]

omit [AllocModel] in
theorem xor_ev (env : Env) (a b : Sym) :
    (Sym.bin BinOp.xor Width.W64 a b).eval env = a.eval env ^^^ b.eval env := by
  simp [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem step3 (hp : Placed code k) (hpre : PreV m)
    (hmul : Spec (Labels.label X86.Code.F.Layer_mul_add_db2c0601.sym) LMA.Pre LMA.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 368 [] c3 (I3 m) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 368 [] c4 (fun g' d => I4 m g' d ∧ iN g' = iN g) g' st') st := by
  obtain ⟨⟨⟨hK, hlt, hW, hH⟩, hZ⟩, hg23⟩ := id hA.p
  refine hA.walk hp w3 (by walk_ret) ?_
  auto_leaves call (
    auto_callW hA hmul ok34 (fun g' d => I4 m g' d ∧ iN g' = iN g)
    all_goals
      auto_args hA hm [.rdi, .rsi, .rdx, .rcx, .r8, .r9, .rsp] with (W m)
      have hW1 : Wr m st1.data.dmem := Wr.step hW (At2H.leafFr hA rfl hm (by decide +kernel))
    · exact lmaPre hpre hk hW1 hsp (oa := 168) (ob := 104) (oc := 200) (nA := 1) (nB := 2) (nC := 3) hdx
        (by unfold LayerMulAdd.nAOf; rw [hcx]; rfl) h8 (by unfold LayerMulAdd.nBOf; rw [h9]; rfl) hdi
        (by unfold LayerMulAdd.nCOf; rw [hsi]; rfl) (by omega) (by omega) (by omega) (by omega)
    · have hf := lmaPostFr hq hsp (o := 96) (oc := 200) (nC := 3) (by omega) hdi
        (by unfold LayerMulAdd.nCOf; rw [hsi]; rfl)
      exact ⟨At2H.footFr hA rfl hsp (by decide) hf.1, hf.2⟩
    · have hn3 : LayerMulAdd.nCOf st1.data = 3 := by unfold LayerMulAdd.nCOf; rw [hsi]; rfl
      have hn1 : LayerMulAdd.nAOf st1.data = 1 := by unfold LayerMulAdd.nAOf; rw [hcx]; rfl
      have hn2 : LayerMulAdd.nBOf st1.data = 2 := by unfold LayerMulAdd.nBOf; rw [h9]; rfl
      have hf := lmaPostFr hq hsp (o := 96) (oc := 200) (nC := 3) (by omega) hdi hn3
      have hZe : (c3.envAt k g st.data).zmms .mm0 = 0 := hZ
      have le : ∀ {o : Nat}, o + 8 ≤ 128 → (Sym.load 2 o 8).eval (c3.envAt k g st.data) =
          word m.dmem (tP m + BitVec.ofNat 64 (128 * iN g + o)) := fun {o} ho => ldElt hpre hA rfl hK hlt hW hg23 ho
      have fw : ∀ {o : Nat} {t : Sym}, o + 8 ≤ 376 → loadSym w3.S0.mem 0 o 8 = t →
          word st1.data.dmem (W m + BitVec.ofNat 64 o) = t.eval (c3.envAt k g st.data) := fun ho ht =>
        At2H.frWord hA hm (sz := 376) rfl ho ht
      have zw : ∀ {o k : Nat}, o + 8 ≤ 376 → loadSym w3.S0.mem 0 o 8 =
          Sym.vlane (VSym.un VUn.low AvxWidth.W256 (VSym.reg RegMm.mm0)) k →
          word st1.data.dmem (W m + BitVec.ofNat 64 o) = 0 := fun ho ht => (fw ho ht).trans (evZ _ hZe _)
      have hz6 : ∀ q < 6, word st1.data.dmem (W m + BitVec.ofNat 64 (200 + 8 * q)) = 0 := by
        refine all6 ?_ ?_ ?_ ?_ ?_ ?_
        · exact zw (k := 0) (by decide) (by decide +kernel)
        · exact zw (k := 1) (by decide) (by decide +kernel)
        · exact zw (k := 2) (by decide) (by decide +kernel)
        · exact zw (k := 3) (by decide) (by decide +kernel)
        · exact zw (k := 2) (by decide) (by decide +kernel)
        · exact zw (k := 3) (by decide) (by decide +kernel)
      have hc : ∀ j < LayerMulAdd.nCOf st1.data, (LayerMulAdd.cW st1.data.dmem st1.data j 0,
          LayerMulAdd.cW st1.data.dmem st1.data j 1) = zeroV j := fun j hj => by
        rw [cW_eq hdi, cW_eq hdi]
        refine Prod.ext ?_ ?_
        · rw [show 200 + (16 * j + 8 * 0) = 200 + 8 * (2 * j) by omega]; exact hz6 _ (by omega)
        · rw [show 200 + (16 * j + 8 * 1) = 200 + 8 * (2 * j + 1) by omega]; exact hz6 _ (by omega)
      have a0 := fw (o := 168) (t := .var 20) (by decide) (by decide +kernel)
      have a1 := fw (o := 176) (t := .var 21) (by decide) (by decide +kernel)
      have ha : ∀ i < LayerMulAdd.nAOf st1.data, (LayerMulAdd.aW st1.data i 0, LayerMulAdd.aW st1.data i 1) =
          kapV m i := fun i hi => by
        have : i = 0 := by omega
        subst this
        rw [aW_eq hdx, aW_eq hdx]
        exact Prod.ext (a0.trans hK.2.2.1) (a1.trans hK.2.2.2.1)
      have b0 := fw (o := 104) (t := .load 2 16 8) (by decide) (by decide +kernel)
      have b1 := fw (o := 112) (t := .load 2 24 8) (by decide) (by decide +kernel)
      have b2 := fw (o := 120) (t := .bin .xor .W64 (.load 2 80 8) (.load 2 16 8)) (by decide) (by decide +kernel)
      have b3 := fw (o := 128) (t := .bin .xor .W64 (.load 2 88 8) (.load 2 24 8)) (by decide) (by decide +kernel)
      rw [le (by decide)] at b0 b1
      rw [xor_ev, le (o := 80) (by decide), le (o := 16) (by decide)] at b2
      rw [xor_ev, le (o := 88) (by decide), le (o := 24) (by decide)] at b3
      have hb : ∀ t < LayerMulAdd.nBOf st1.data, (LayerMulAdd.bW st1.data t 0, LayerMulAdd.bW st1.data t 1) =
          lineP m (iN g) 1 t := fun t ht => by
        rw [bW_eq h8, bW_eq h8]
        have : t = 0 ∨ t = 1 := by omega
        rcases this with rfl | rfl
        · exact Prod.ext b0 b1
        · exact Prod.ext (b2.trans (BitVec.xor_comm _ _)) (b3.trans (BitVec.xor_comm _ _))
      have hAcc := accPost hq hdi hn3 (f := s1 m (iN g)) (fun j hj => by
        rw [hn1]
        have := accAfter_eq st1.data zeroV (kapV m) (lineP m (iN g) 1) hc ha hb 1 (by omega) j (by omega)
        rw [hn2] at this
        exact this)
      unfold I4 B Keep iN
      auto_ghosts
      refine ⟨⟨⟨hK, hlt, Wr.fr hpre hW1 (L := [(200, 16 * 3), (96 - 96, 96)]) (by decide) hf.1, ?_⟩, hAcc,
        ?_, ?_, ?_, ?_⟩, True.intro⟩
      · have h1 := FrLocal.leaf hA hm rfl (AccAt.fr (nwW hpre) (hAfter m (iN g)) (by decide)) (by decide +kernel) hH
        exact FrLocal.eff (AccAt.fr (nwW hpre) (hAfter m (iN g)) (by decide)) (nwW hpre) (by decide) hf.1 h1
      · exact le (by decide)
      · rw [xor_apply, le (o := 96) (by decide), le (o := 32) (by decide)]
        exact BitVec.xor_comm _ _
      · exact le (by decide)
      · rw [xor_apply, le (o := 104) (by decide), le (o := 40) (by decide)]
        exact BitVec.xor_comm _ _)

/-- Chunk `i` carved again, after the first call. -/
theorem stepC5 (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 368 [] c4 (I4 m) g st) :
    At2H k m 368 [] c5 (I5 m) (carveG c4 c5 24 eX (c4.envAt k g st.data)) st := by
  obtain ⟨⟨hK, hlt, hW, hH⟩, hAcc, g40, g41, g42, g43⟩ := id hA.p
  have hy : (c4.H k g st.data)[0]? = some (g 18, (g 19).toNat) := rfl
  refine At2H.carveH hA 24 128 0 eX ok45 hy ?_ ?_
  · obtain ⟨e2, e1, e3⟩ := keepNat hpre hK hlt
    unfold Within
    auto_ghosts
    omega
  · unfold I5 I4 B Keep iN
    auto_ghosts
    exact ⟨⟨⟨hK, hlt, hW, hH⟩, hAcc, g40, g41, g42, g43⟩, by rw [hK.1]⟩

/-- **The second call**: `acc += [kappa + t1[0], t1[1]] line(3)`. -/
theorem step5 (hp : Placed code k) (hpre : PreV m)
    (hmul : Spec (Labels.label X86.Code.F.Layer_mul_add_db2c0601.sym) LMA.Pre LMA.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 368 [] c5 (I5 m) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 368 [] c6 (fun g' d => I6 m g' d ∧ iN g' = iN g) g' st') st := by
  obtain ⟨⟨⟨hK, hlt, hW, hH⟩, hAcc, g40, g41, g42, g43⟩, hg24⟩ := id hA.p
  refine hA.walk hp w5 (by walk_ret) ?_
  auto_leaves call (
    auto_callW hA hmul ok56 (fun g' d => I6 m g' d ∧ iN g' = iN g)
    all_goals
      auto_args hA hm [.rdi, .rsi, .rdx, .rcx, .r8, .r9, .rsp] with (W m)
      have hW1 : Wr m st1.data.dmem := Wr.step hW (At2H.leafFr hA rfl hm (by decide +kernel))
    · exact lmaPre hpre hk hW1 hsp (oa := 168) (ob := 104) (oc := 200) (nA := 2) (nB := 2) (nC := 3) hdx
        (by unfold LayerMulAdd.nAOf; rw [hcx]; rfl) h8 (by unfold LayerMulAdd.nBOf; rw [h9]; rfl) hdi
        (by unfold LayerMulAdd.nCOf; rw [hsi]; rfl) (by omega) (by omega) (by omega) (by omega)
    · have hf := lmaPostFr hq hsp (o := 96) (oc := 200) (nC := 3) (by omega) hdi
        (by unfold LayerMulAdd.nCOf; rw [hsi]; rfl)
      exact ⟨At2H.footFr hA rfl hsp (by decide) hf.1, hf.2⟩
    · have hn3 : LayerMulAdd.nCOf st1.data = 3 := by unfold LayerMulAdd.nCOf; rw [hsi]; rfl
      have hn1 : LayerMulAdd.nAOf st1.data = 2 := by unfold LayerMulAdd.nAOf; rw [hcx]; rfl
      have hn2 : LayerMulAdd.nBOf st1.data = 2 := by unfold LayerMulAdd.nBOf; rw [h9]; rfl
      have hf := lmaPostFr hq hsp (o := 96) (oc := 200) (nC := 3) (by omega) hdi hn3
      have le : ∀ {o : Nat}, o + 8 ≤ 128 → (Sym.load 2 o 8).eval (c5.envAt k g st.data) =
          word m.dmem (tP m + BitVec.ofNat 64 (128 * iN g + o)) := fun {o} ho => ldElt hpre hA rfl hK hlt hW hg24 ho
      have fw : ∀ {o : Nat} {t : Sym}, o + 8 ≤ 376 → loadSym w5.S0.mem 0 o 8 = t →
          word st1.data.dmem (W m + BitVec.ofNat 64 o) = t.eval (c5.envAt k g st.data) := fun ho ht =>
        At2H.frWord hA hm (sz := 376) rfl ho ht
      have hacc1 : AccAt st1.data.dmem m 200 (s1 m (iN g)) 3 :=
        FrLocal.leaf hA hm rfl (AccAt.fr (nwW hpre) (s1 m (iN g)) (by decide)) (by decide +kernel) hAcc
      have hc : ∀ j < LayerMulAdd.nCOf st1.data, (LayerMulAdd.cW st1.data.dmem st1.data j 0,
          LayerMulAdd.cW st1.data.dmem st1.data j 1) = s1 m (iN g) j := fun j hj => by
        have hj3 : j < 3 := by omega
        obtain ⟨c0, c1⟩ := hacc1 j hj3
        rw [cW_eq hdi, cW_eq hdi, show 200 + (16 * j + 8 * 0) = 200 + 16 * j by omega,
          show 200 + (16 * j + 8 * 1) = 200 + 16 * j + 8 by omega]
        exact Prod.ext c0 c1
      have a0 := fw (o := 168) (t := .bin .xor .W64 (.var 40) (.var 20)) (by decide) (by decide +kernel)
      have a1 := fw (o := 176) (t := .bin .xor .W64 (.var 42) (.var 21)) (by decide) (by decide +kernel)
      have a2 := fw (o := 184) (t := .var 41) (by decide) (by decide +kernel)
      have a3 := fw (o := 192) (t := .var 43) (by decide) (by decide +kernel)
      rw [xor_ev] at a0 a1
      have ha : ∀ i < LayerMulAdd.nAOf st1.data, (LayerMulAdd.aW st1.data i 0, LayerMulAdd.aW st1.data i 1) =
          cA m (iN g) i := fun i hi => by
        rw [aW_eq hdx, aW_eq hdx]
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · refine Prod.ext (a0.trans ?_) (a1.trans ?_)
          · show g 40 ^^^ g 20 = _
            rw [g40, hK.2.2.1]; exact BitVec.xor_comm _ _
          · show g 42 ^^^ g 21 = _
            rw [g42, hK.2.2.2.1]; exact BitVec.xor_comm _ _
        · exact Prod.ext (a2.trans g41) (a3.trans g43)
      have b0 := fw (o := 104) (t := .load 2 48 8) (by decide) (by decide +kernel)
      have b1 := fw (o := 112) (t := .load 2 56 8) (by decide) (by decide +kernel)
      have b2 := fw (o := 120) (t := .bin .xor .W64 (.load 2 112 8) (.load 2 48 8)) (by decide) (by decide +kernel)
      have b3 := fw (o := 128) (t := .bin .xor .W64 (.load 2 120 8) (.load 2 56 8)) (by decide) (by decide +kernel)
      rw [le (by decide)] at b0 b1
      rw [xor_ev, le (o := 112) (by decide), le (o := 48) (by decide)] at b2
      rw [xor_ev, le (o := 120) (by decide), le (o := 56) (by decide)] at b3
      have hb : ∀ t < LayerMulAdd.nBOf st1.data, (LayerMulAdd.bW st1.data t 0, LayerMulAdd.bW st1.data t 1) =
          lineP m (iN g) 3 t := fun t ht => by
        rw [bW_eq h8, bW_eq h8]
        have : t = 0 ∨ t = 1 := by omega
        rcases this with rfl | rfl
        · exact Prod.ext b0 b1
        · exact Prod.ext (b2.trans (BitVec.xor_comm _ _)) (b3.trans (BitVec.xor_comm _ _))
      have hAcc2 := accPost hq hdi hn3 (f := s2 m (iN g)) (fun j hj => by
        rw [hn1]
        have := accAfter_eq st1.data (s1 m (iN g)) (cA m (iN g)) (lineP m (iN g) 3) hc ha hb 2 (by omega) j
          (by omega)
        rw [hn2] at this
        exact this)
      unfold I6 B Keep iN
      auto_ghosts
      refine ⟨⟨⟨hK, hlt, Wr.fr hpre hW1 (L := [(200, 16 * 3), (96 - 96, 96)]) (by decide) hf.1, ?_⟩, hAcc2⟩,
        True.intro⟩
      have h1 := FrLocal.leaf hA hm rfl (AccAt.fr (nwW hpre) (hAfter m (iN g)) (by decide)) (by decide +kernel) hH
      exact FrLocal.eff (AccAt.fr (nwW hpre) (hAfter m (iN g)) (by decide)) (nwW hpre) (by decide) hf.1 h1)

/-- Chunk `i` carved a third time. -/
theorem stepC7 (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 368 [] c6 (I6 m) g st) :
    At2H k m 368 [] c7 (I7 m) (carveG c6 c7 25 eX (c6.envAt k g st.data)) st := by
  obtain ⟨⟨hK, hlt, hW, hH⟩, hAcc⟩ := id hA.p
  have hy : (c6.H k g st.data)[0]? = some (g 18, (g 19).toNat) := rfl
  refine At2H.carveH hA 25 128 0 eX ok67 hy ?_ ?_
  · obtain ⟨e2, e1, e3⟩ := keepNat hpre hK hlt
    unfold Within
    auto_ghosts
    omega
  · unfold I7 I6 B Keep iN
    auto_ghosts
    exact ⟨⟨⟨hK, hlt, hW, hH⟩, hAcc⟩, by rw [hK.1]⟩

/-- **The third call**: `h += line(0) a`. -/
theorem step7 (hp : Placed code k) (hpre : PreV m)
    (hmul : Spec (Labels.label X86.Code.F.Layer_mul_add_db2c0601.sym) LMA.Pre LMA.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 368 [] c7 (I7 m) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 368 [] c8 (fun g' d => I8 m g' d ∧ iN g' = iN g) g' st') st := by
  obtain ⟨⟨⟨hK, hlt, hW, hH⟩, hAcc⟩, hg25⟩ := id hA.p
  refine hA.walk hp w7 (by walk_ret) ?_
  auto_leaves call (
    auto_callW hA hmul ok78 (fun g' d => I8 m g' d ∧ iN g' = iN g)
    all_goals
      auto_args hA hm [.rdi, .rsi, .rdx, .rcx, .r8, .r9, .rsp] with (W m)
      have hW1 : Wr m st1.data.dmem := Wr.step hW (At2H.leafFr hA rfl hm (by decide +kernel))
    · exact lmaPre hpre hk hW1 hsp (oa := 104) (ob := 200) (oc := 248) (nA := 2) (nB := 3) (nC := 4) hdx
        (by unfold LayerMulAdd.nAOf; rw [hcx]; rfl) h8 (by unfold LayerMulAdd.nBOf; rw [h9]; rfl) hdi
        (by unfold LayerMulAdd.nCOf; rw [hsi]; rfl) (by omega) (by omega) (by omega) (by omega)
    · have hf := lmaPostFr hq hsp (o := 96) (oc := 248) (nC := 4) (by omega) hdi
        (by unfold LayerMulAdd.nCOf; rw [hsi]; rfl)
      exact ⟨At2H.footFr hA rfl hsp (by decide) hf.1, hf.2⟩
    · have hn4 : LayerMulAdd.nCOf st1.data = 4 := by unfold LayerMulAdd.nCOf; rw [hsi]; rfl
      have hn1 : LayerMulAdd.nAOf st1.data = 2 := by unfold LayerMulAdd.nAOf; rw [hcx]; rfl
      have hn2 : LayerMulAdd.nBOf st1.data = 3 := by unfold LayerMulAdd.nBOf; rw [h9]; rfl
      have hf := lmaPostFr hq hsp (o := 96) (oc := 248) (nC := 4) (by omega) hdi hn4
      have le : ∀ {o : Nat}, o + 8 ≤ 128 → (Sym.load 2 o 8).eval (c7.envAt k g st.data) =
          word m.dmem (tP m + BitVec.ofNat 64 (128 * iN g + o)) := fun {o} ho => ldElt hpre hA rfl hK hlt hW hg25 ho
      have fw : ∀ {o : Nat} {t : Sym}, o + 8 ≤ 376 → loadSym w7.S0.mem 0 o 8 = t →
          word st1.data.dmem (W m + BitVec.ofNat 64 o) = t.eval (c7.envAt k g st.data) := fun ho ht =>
        At2H.frWord hA hm (sz := 376) rfl ho ht
      have hh1 : AccAt st1.data.dmem m 248 (hAfter m (iN g)) 4 :=
        FrLocal.leaf hA hm rfl (AccAt.fr (nwW hpre) (hAfter m (iN g)) (by decide)) (by decide +kernel) hH
      have hs1 : AccAt st1.data.dmem m 200 (s2 m (iN g)) 3 :=
        FrLocal.leaf hA hm rfl (AccAt.fr (nwW hpre) (s2 m (iN g)) (by decide)) (by decide +kernel) hAcc
      have hc : ∀ j < LayerMulAdd.nCOf st1.data, (LayerMulAdd.cW st1.data.dmem st1.data j 0,
          LayerMulAdd.cW st1.data.dmem st1.data j 1) = hAfter m (iN g) j := fun j hj => by
        have hj4 : j < 4 := by omega
        obtain ⟨c0, c1⟩ := hh1 j hj4
        rw [cW_eq hdi, cW_eq hdi, show 248 + (16 * j + 8 * 0) = 248 + 16 * j by omega,
          show 248 + (16 * j + 8 * 1) = 248 + 16 * j + 8 by omega]
        exact Prod.ext c0 c1
      have hb : ∀ t < LayerMulAdd.nBOf st1.data, (LayerMulAdd.bW st1.data t 0, LayerMulAdd.bW st1.data t 1) =
          s2 m (iN g) t := fun t ht => by
        have ht3 : t < 3 := by omega
        obtain ⟨c0, c1⟩ := hs1 t ht3
        rw [bW_eq h8, bW_eq h8, show 200 + (16 * t + 8 * 0) = 200 + 16 * t by omega,
          show 200 + (16 * t + 8 * 1) = 200 + 16 * t + 8 by omega]
        exact Prod.ext c0 c1
      have b0 := fw (o := 104) (t := .load 2 0 8) (by decide) (by decide +kernel)
      have b1 := fw (o := 112) (t := .load 2 8 8) (by decide) (by decide +kernel)
      have b2 := fw (o := 120) (t := .bin .xor .W64 (.load 2 64 8) (.load 2 0 8)) (by decide) (by decide +kernel)
      have b3 := fw (o := 128) (t := .bin .xor .W64 (.load 2 72 8) (.load 2 8 8)) (by decide) (by decide +kernel)
      rw [le (by decide)] at b0 b1
      rw [xor_ev, le (o := 64) (by decide), le (o := 0) (by decide)] at b2
      rw [xor_ev, le (o := 72) (by decide), le (o := 8) (by decide)] at b3
      have ha : ∀ i < LayerMulAdd.nAOf st1.data, (LayerMulAdd.aW st1.data i 0, LayerMulAdd.aW st1.data i 1) =
          lineP m (iN g) 0 i := fun i hi => by
        rw [aW_eq hdx, aW_eq hdx]
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · exact Prod.ext b0 b1
        · exact Prod.ext (b2.trans (BitVec.xor_comm _ _)) (b3.trans (BitVec.xor_comm _ _))
      have hAcc3 := accPost hq hdi hn4 (f := hAfter m (iN g + 1)) (fun j hj => by
        rw [hn1]
        have := accAfter_eq st1.data (hAfter m (iN g)) (lineP m (iN g) 0) (s2 m (iN g)) hc ha hb 2 (by omega) j
          (by omega)
        rw [hn2] at this
        exact this)
      unfold I8 Keep iN
      auto_ghosts
      exact ⟨⟨hK, hlt, Wr.fr hpre hW1 (L := [(248, 16 * 4), (96 - 96, 96)]) (by decide) hf.1, hAcc3⟩,
        True.intro⟩)

/-- A frame word a template loads, read from the cut's memory. -/
theorem ldFr (hpre : PreV m) {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2H k m 368 [] A P g st) (hr : A.rs[0]? = some (17, 376)) {o : Nat}
    (ho : o + 8 ≤ 376) :
    (Sym.load 0 o 8).eval (A.envAt k g st.data) = word st.data.dmem (W m + BitVec.ofNat 64 o) := by
  have hg : g 17 = W m := At2H.frameBase hA
  have hmp := mapP hpre hA.kept (o := 0) (l := 376) (by decide)
  rw [BitVec.add_zero] at hmp
  rw [← hg] at hmp ⊢
  exact ev_load (by rw [Cut.regions_get, hr]; rfl) hmp ho

/-- **Back from the third call**: the next chunk, or the return of `h`. -/
theorem step8 (hp : Placed code k) (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 368 [] c8 (I8 m) g st) :
    Eventually stepX (fun st' => Ret m st' ∨ ∃ g', At2H k m 368 [] c2 (I2 m) g' st' ∧ iN g' = iN g + 1) st := by
  obtain ⟨hK, hlt, hW, hH⟩ := id hA.p
  obtain ⟨e2, e1, e3⟩ := keepNat hpre hK hlt
  have hnb := nbConc' hpre
  have h3r : g 3 = m.regs.get64 .rdx := Fixed.rdx hA.fixed
  have e : (g 22 - 18446744073709551488#64).toNat = (g 22).toNat + 128 := by
    rw [BitVec.toNat_sub, show (18446744073709551488#64).toNat = 18446744073709551488 from rfl]
    have := (g 19).isLt
    have := hK.2.2.2.2
    omega
  have ei : (g 22 - 18446744073709551488#64).toNat / 128 = iN g + 1 := by
    have := hK.2.2.2.2
    rw [e]
    omega
  refine hA.walk hp w8 (by walk_ret) ?_
  auto_leaves ret (
    auto_retW hA [1]
    conds hc []
    rw [h3r, hnb] at hc
    have hn : nCh m = iN g + 1 := by have := hK.2.2.2.2; omega
    refine .inl ⟨h1, h2, leafPost hpre hA rfl rfl hm (by decide +kernel) hW h3 ?_⟩
    have hg5 : g 5 = outP m := Fixed.rdi hA.fixed
    have hq8 : ∀ q < 8, loadSym w8.S1.mem 1 (8 * q) 8 = Sym.load 0 (248 + 8 * q) 8 := by decide +kernel
    have hword : ∀ q < 8, word st'.data.dmem (outP m + BitVec.ofNat 64 (8 * q)) =
        word st.data.dmem (W m + BitVec.ofNat 64 (248 + 8 * q)) := fun q hq => by
      have := At2H.leafWord hA hm (r := 1) rfl (o := 8 * q) (by omega) (t := Sym.load 0 (248 + 8 * q) 8) (hq8 q hq)
      rw [hg5] at this
      exact this.trans (ldFr hpre hA rfl (by omega))
    intro j hj
    rw [hn]
    obtain ⟨c0, c1⟩ := hH j hj
    refine ⟨?_, ?_⟩
    · show word _ (outP m + BitVec.ofNat 64 (16 * j + 8 * 0)) = _
      rw [show 16 * j + 8 * 0 = 8 * (2 * j) by omega, hword _ (by omega),
        show 248 + 8 * (2 * j) = 248 + 16 * j by omega]
      exact c0
    · show word _ (outP m + BitVec.ofNat 64 (16 * j + 8 * 1)) = _
      rw [show 16 * j + 8 * 1 = 8 * (2 * j + 1) by omega, hword _ (by omega),
        show 248 + 8 * (2 * j + 1) = 248 + 16 * j + 8 by omega]
      exact c1) cut (
    auto_toH hA c2 (I2 m) [I2, B, Keep, iN] with (Skel.idσ [18, 19, 20, 21]) pre (
      have hZ : Zr st'.data := (hm.vregs .mm0 _ (by decide +kernel)).trans eval_zeroLanes
      have hW' : Wr m st'.data.dmem := Wr.step hW (At2H.leafFr hA rfl hm (by decide +kernel))
      have hH' : AccAt st'.data.dmem m 248 (hAfter m (iN g + 1)) 4 :=
        FrLocal.leaf hA hm rfl (AccAt.fr (nwW hpre) (hAfter m (iN g + 1)) (by decide)) (by decide +kernel) hH
      conds hc []
      rw [h3r] at hc)
    · rw [ei]; exact hH'
    · exact fun q hq => nomatch hq)

end

end

end X86.Auto.PRound
