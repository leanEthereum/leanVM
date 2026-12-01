module

public import X86.Auto.SBlockP0
public import X86.Auto.ViewLoad

/-!
# `Sequences::block`, the `FoldedXf` path: the entry, the `&Folded` cell, the row
-/

namespace X86.Auto.SBlock

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Block_6b0bc3d6
open X86.Pilot.XmulXAt (T)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- The `FoldedXf` variant. -/
structure PreV2 (m : MachineData) : Prop where
  v : PreV m
  t2 : tagN m = 2

/-- Past the pointer chase: `&Folded` in ghost 24. -/
def I9 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := I6 m g d ∧ g 24 = fP m
/-- The cell carved (ghost 41). -/
def I10 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := I9 m g d ∧ g 41 = fP m

theorem step0F (hp : Placed code k) (hpre : PreV2 m) :
    Eventually stepX (fun st' => ∃ g, At2H k m 200 [] c8 (I6 m) g st') ⟨m, Host.addrOf k⟩ := by
  have hE := entryH (k := k) hpre.v
  have e0 : (Sym.load 1 0 8).eval (c1.envAt k (entryG m 200 []) m) = sw m 0 :=
    ev_load (b := selfP m) rfl (hpre.v.sep.map (selfP m, 32) (by simp [own])) (by decide)
  have ht := hpre.t2
  unfold tagN at ht
  refine hE.walk hp w1 (by walk_ret) ?_
  auto_leaves cut (
    cut_to [c8 => (
      auto_toH hE c8 (I6 m) [I6, Keep] with named pre (
        have hW' : Wr m st'.data.dmem :=
          Wr.leaf (SameOutside.refl _ _) (At2H.leafFr hE rfl hm (by decide +kernel))
        have hat := atEq hpre.v)),
      c6 => (
      auto_no [e0]
      all_goals (rw [e0] at hc; rw [hc] at ht; exact absurd ht (by decide)))]) call (
    intro st1 hl
    have hz := hl.2.1.1
    conds hz [e0]
    omega)

/-- **The pointer chase**: `&Folded` loaded. -/
theorem step8F (hp : Placed code k) (hpre : PreV2 m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 200 [] c8 (I6 m) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 200 [] c9 (I9 m) g' st') st := by
  obtain ⟨hK, hW⟩ := id hA.p
  refine hA.walk hp w8 (by walk_ret) ?_
  auto_leaves cut (
    auto_toH hA c9 (I9 m) [I9, I6, Keep] with (Skel.idσ [18]) pre (
      have hW' : Wr m st'.data.dmem := Wr.leaf hW (At2H.leafFr hA rfl hm (by decide +kernel))
      have hld := ldSelf hpre.v hA rfl hW (o := 8) (by decide))
    · exact fun q hq => nomatch hq)

/-- **`&Folded` as a heap range.** -/
theorem step9 (hpre : PreV2 m) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 200 [] c9 (I9 m) g st) :
    At2H k m 200 [] c10 (I9 m) g st := by
  obtain ⟨⟨hK, hW⟩, h24⟩ := id hA.p
  have ht := hpre.t2
  have hg8 : g 8 = outP m := Fixed.r8 hA.fixed
  have hg5 : g 5 = selfP m := Fixed.rdi hA.fixed
  have hg17 : g 17 = W m := At2H.frameBase hA
  refine at2H_cut rfl (At2H.addHeapRo hA rfl (hpre.v.sep.kept hA.kept) (e := (.var 24, .lit 40)) (x := fP m)
    (l := 40) ?_ (by simp [ro, shape, ht]) ?_ ?_ ?_ hA.p)
  · exact Prod.ext h24 rfl
  · intro r b n hb
    have hb' : [(W m, 208), (selfP m, 32)][r]? = some (b, n) := by
      rw [← hg17, ← hg5]; exact hb
    rcases r with _ | _ | r <;> simp at hb' <;> obtain ⟨rfl, rfl⟩ := hb'
    · exact ⟨(W m, 208), by simp [own], wi_refl _⟩
    · exact ⟨(selfP m, 32), by simp [own], wi_refl _⟩
  · intro y hy
    have hH : c9.H k g st.data = [(g 8, 512)] := rfl
    rw [hH] at hy
    rw [List.mem_singleton.mp hy]
    exact ⟨(outP m, 512), by simp [own], by rw [hg8]; exact wi_refl _⟩
  · intro o ho
    cases ho

omit [AllocModel] in
/-- **`&Folded` carved.** -/
theorem step10 {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 200 [] c10 (I9 m) g st) :
    At2H k m 200 [] c11 (I10 m) (carveG c10 c11 41 (.var 24) (c10.envAt k g st.data)) st := by
  obtain ⟨⟨hK, hW⟩, h24⟩ := id hA.p
  have hy : (c10.H k g st.data)[1]? = some (g 24, 40) := rfl
  refine At2H.carveH hA 41 40 1 (.var 24) ok1011 hy ?_ ?_
  · unfold Within
    auto_ghosts
    omega
  · unfold I10 I9 I6 Keep
    auto_ghosts
    exact ⟨⟨⟨hK, hW⟩, h24⟩, h24⟩

/-- `rowPost` for `FoldedXf` (`row::<F128>`). -/
theorem rowPostF (hpre : PreV m) (htag : 2 ≤ tagN m) {d d' : MachineData} (hq : WhirRow.Post d d')
    (hdi : d.regs.get64 .rdi = cP m)
    (hsi : d.regs.get64 .rsi = fw m 2) (hdx : d.regs.get64 .rdx = fw m 4)
    (hcx : d.regs.get64 .rcx = BitVec.ofNat 64 (rowL m)) :
    d'.regs.get64 .rax = rp m ∧ d'.regs.get64 .rdx = BitVec.ofNat 64 (rl m) := by
  have hl := hpre.lLt
  have hr := hpre.row
  have e2 : rowN m = (fw m 4).toNat := by unfold rowN; simp; omega
  have e3 : rowLen m = (fw m 2).toNat := by unfold rowLen cN; simp; omega
  have e4 : rowBase m = cP m := by unfold rowBase; simp; omega
  have e5 : esz m = 16 := by unfold esz; simp; omega
  rw [e2] at hr
  obtain ⟨h1, h2, -, -⟩ := hq
  have hlt : (BitVec.ofNat 64 (rowL m)).toNat = rowL m := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hb : WhirRow.bad d = rowBad m := by
    unfold WhirRow.bad rowBad
    rw [hcx, hdx, hsi, bad_eq _ _ _ (by rw [hlt]; exact hl) (by rw [hlt]; exact hr), hlt, e2, e3]
  rw [hb] at h1 h2
  unfold rp rl
  rw [e4, e5, e2]
  cases hbad : rowBad m
  · simp only [hbad, ↓reduceIte, Bool.false_eq_true] at h1 h2 ⊢
    refine ⟨?_, ?_⟩
    · rw [h1, hdi, hcx, hdx]
      congr 1
      have hW : (2 : Nat) ^ Width.W64.bits = 2 ^ 64 := rfl
      have hmono : rowL m * (fw m 4).toNat ≤ (rowL m + 1) * (fw m 4).toNat :=
        Nat.mul_le_mul_right _ (by omega)
      have e6 : (BitVec.ofNat 64 (rowL m) * fw m 4).toNat = rowL m * (fw m 4).toNat := by
        rw [BitVec.toNat_mul, hlt]; exact Nat.mod_eq_of_lt (by omega)
      have e7 : ((BitVec.ofNat 64 (rowL m) * fw m 4) <<< 4).toNat = 16 * (rowL m * (fw m 4).toNat) := by
        rw [BitVec.toNat_shiftLeft, e6, Nat.shiftLeft_eq]
        show (rowL m * (fw m 4).toNat * 2 ^ 4) % 2 ^ 64 = 16 * (rowL m * (fw m 4).toNat)
        rw [Nat.mul_comm (rowL m * (fw m 4).toNat) (2 ^ 4)]
        exact Nat.mod_eq_of_lt (by omega)
      apply BitVec.eq_of_toNat_eq
      rw [e7, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · rw [h2, hdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · simp only [hbad, ↓reduceIte] at h1 h2 ⊢
    exact ⟨h1, h2⟩

/-- Back from the row: `(rp, rl)` in ghosts 28, 29. -/
def I12 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  I6 m g d ∧ g 28 = rp m ∧ g 29 = BitVec.ofNat 64 (rl m) ∧ g 24 = fP m

/-- A word of the `&Folded` cell a template loads, as the entry's memory. -/
theorem ldFold (hpre : PreV2 m) {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2H k m 200 [] A P g st) (hr : A.rs[2]? = some (41, 40)) (hW : Wr m st.data.dmem)
    (hg : g 41 = fP m) {o : Nat} (ho : o + 8 ≤ 40) :
    (A.envAt k g st.data).load 2 o 8 = word m.dmem (fP m + BitVec.ofNat 64 o) := by
  have ht := hpre.t2
  have hS := hpre.v.sep.kept hA.kept
  have h := At2H.ldOwnW (k := k) (c := A) (g := g) hS (x := fP m) (l := 40) (by simp [own, ro, shape, ht]) hr
    (off := 0) (by rw [hg, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]) (by omega) ho
  have hs : SameOn m.dmem st.data.dmem (fP m, 40) :=
    hpre.v.sep.keepOut (I := [0, 2]) (F := [(W m, 200), (outP m, 512)])
      (.cons ⟨_, rfl, ⟨Nat.le_refl _, by dsimp only; omega⟩⟩ (.cons ⟨_, rfl, wi_refl _⟩ .nil)) hW 3
      (fP m, 40)
      (by simp [own, ro, shape, ht]) (by decide)
  rw [Nat.zero_add] at h
  exact h.trans (SameOn.word hs (hpre.v.sep.nw (fP m, 40) (by simp [own, ro, shape, ht])) (o := o) ho)

/-- **The row of the folded lanes.** -/
theorem step11 (hp : Placed code k) (hpre : PreV2 m)
    (hrow : Spec (Labels.label X86.Code.F.Whir_lanes_row_5dede984.sym) WhirRow.Pre WhirRow.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 200 [] c11 (I10 m) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 200 [] c12 (I12 m) g' st') st := by
  obtain ⟨⟨⟨hK, hW⟩, h24⟩, h41⟩ := id hA.p
  refine hA.walk hp w11 (by walk_ret) ?_
  auto_leaves call (
    auto_callW hA hrow ok1112 (I12 m)
    all_goals
      auto_args hA hm [.rdi, .rsi, .rdx, .rcx, .rsp] with (W m)
    · have hsp' : rspOf st1.data = W m + BitVec.ofNat 64 120 := hsp
      exact ⟨by rw [hsp']; exact mapP hpre.v hk (o := 120) (l := 8) (by omega),
        by rw [hsp']; exact nwP (nwW hpre.v) (o := 120) (l := 8) (by omega) (by omega)⟩
    · exact ⟨SameOutside.of_eq hq.2.2.1 _, hq.2.2.2⟩
    · have hl := hpre.v.lLt
      have ht := hpre.t2
      have hg4 : g 4 = reg m .rsi := Fixed.rsi hA.fixed
      have hcx' : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (rowL m) := by
        rw [hcx, hg4]
        apply BitVec.eq_of_toNat_eq
        have e : rowL m = 2 * mI m := by unfold rowL; simp; omega
        rw [e] at hl
        rw [e, BitVec.toNat_ofNat, BitVec.toNat_mul]
        show ((reg m .rsi).toNat * 2 % 2 ^ 64) = (2 * mI m) % 2 ^ 64
        unfold mI at *
        omega
      have hld : ∀ {o : Nat}, o + 8 ≤ 40 → (c11.envAt k g st.data).load 2 o 8 =
          word m.dmem (fP m + BitVec.ofNat 64 o) := fun {o} ho => ldFold hpre hA rfl hW h41 ho
      have hrw := rowPostF hpre.v (by omega) hq (hdi.trans (hld (o := 8) (by decide)))
        (hsi.trans (hld (o := 16) (by decide))) (hdx.trans (hld (o := 32) (by decide))) hcx'
      have hW1 : Wr m st1.data.dmem := Wr.leaf hW (At2H.leafFr hA rfl hm (by decide +kernel))
      unfold I12 I6 Keep
      auto_ghosts
      refine ⟨⟨hK, ?_⟩, hrw.1, hrw.2, h24⟩
      rw [← hq.2.2.1] at hW1; exact hW1)

theorem rl_lt2 (hpre : PreV2 m) : rl m < 2 ^ 64 := by
  have ht := hpre.t2
  have e2 : rowN m = (fw m 4).toNat := by unfold rowN; simp; omega
  have := (fw m 4).isLt
  unfold rl
  cases hb : rowBad m
  · simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [↓reduceIte]; omega

/-- The head of the folded loop: `i` words written, the row in ghosts 28, 29. -/
def I14 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Keep m g ∧ Wr m d.dmem ∧ g 28 = rp m ∧ g 29 = BitVec.ofNat 64 (rl m) ∧ iN g < 64 ∧ OutAt d.dmem m (iN g)

/-- **`&Folded` given back.** -/
theorem step12 (hpre : PreV2 m) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 200 [] c12 (I12 m) g st) :
    At2H k m 200 [] c13 (I12 m) g st := by
  obtain ⟨⟨hK, hW⟩, h28, h29, h24⟩ := id hA.p
  have ht := hpre.t2
  have hs : SameOn m.dmem st.data.dmem (fP m, 40) :=
    hpre.v.sep.keepOut (I := [0, 2]) (F := [(W m, 200), (outP m, 512)])
      (.cons ⟨_, rfl, ⟨Nat.le_refl _, by dsimp only; omega⟩⟩ (.cons ⟨_, rfl, wi_refl _⟩ .nil)) hW 3
      (fP m, 40)
      (by simp [own, ro, shape, ht]) (by decide)
  exact at2H_cut rfl (At2H.dropRO hA rfl (T := [(.var 8, .lit 512)]) (e := (.var 24, .lit 40)) rfl (x := fP m)
    (l := 40) (Prod.ext h24 rfl) fun i hi => hs _ (in_off _ hi))

omit [AllocModel] in
/-- **The head of the folded loop**: no word written yet. -/
theorem step13 (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 200 [] c13 (I12 m) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 200 [] c14 (I14 m) g' st') st := by
  obtain ⟨⟨hK, hW⟩, h28, h29, h24⟩ := id hA.p
  refine hA.walk hp w13 (by walk_ret) ?_
  auto_leaves cut (
    auto_toH hA c14 (I14 m) [I14, Keep, iN, OutAt] with ((22, .lit 0) :: Skel.idσ [18, 28, 29]) pre (
      have hW' : Wr m st'.data.dmem := Wr.leaf hW (At2H.leafFr hA rfl hm (by decide +kernel)))
    · exact fun q hq => nomatch hq)

/-- The row, nonempty, is inside the coefficients (`FoldedXf`). -/
theorem rowWF (hpre : PreV m) (ht : 2 ≤ tagN m) (h : 0 < rl m) : Wi (rp m, 16 * rl m) (cP m, 16 * cN m) := by
  have hr := hpre.row
  have hn : NoWrap (cP m) (16 * cN m) :=
    hpre.sep.nw (cP m, 16 * cN m) (by simp [ro, shape, show ¬ tagN m ≤ 1 by omega])
  unfold NoWrap at hn
  have hnb : rowBad m = false := by
    cases hb : rowBad m
    · rfl
    · unfold rl at h; simp [hb] at h
  have e3 : rowLen m = cN m := by unfold rowLen; simp; omega
  have e4 : rowBase m = cP m := by unfold rowBase; simp; omega
  have e5 : esz m = 16 := by unfold esz; simp; omega
  have hl : rl m = rowN m := by unfold rl; simp [hnb]
  have hrp : rp m = cP m + BitVec.ofNat 64 (16 * (rowL m * rowN m)) := by
    unfold rp; simp [hnb, e4, e5]
  have hge : (rowL m + 1) * rowN m ≤ rowLen m := by
    unfold rowBad at hnb; simpa using hnb
  have hsucc : (rowL m + 1) * rowN m = rowL m * rowN m + rowN m := by rw [Nat.add_mul, Nat.one_mul]
  rw [e3] at hge
  show (cP m).toNat ≤ (rp m).toNat ∧ (rp m).toNat + 16 * rl m ≤ (cP m).toNat + 16 * cN m
  rw [hrp, toNat_add_ofNat _ _ (by omega), hl]
  omega

/-- `x_at::<F128>`'s precondition at a call (RSP at `W m + 120`) from the views. -/
theorem xPreF (hpre : PreV2 m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hsp : rspOf d = W m + BitVec.ofNat 64 120) (hsl : XmulXAtF128.slOf d = rp m)
    (hle : XmulXAtF128.lenOf d = rl m) : XmulXAtF128.Pre d := by
  have ht := hpre.t2
  have ht' : ¬ tagN m ≤ 1 := by omega
  have hS := hpre.v.sep.kept hk
  have hcell : (own m ++ ro m)[4]? = some (cP m, 16 * cN m) := by simp [own, ro, shape, ht']
  have hT5 : (own m ++ ro m)[5]? = some (T, 1536) := by simp [own, ro, shape, ht']
  have hB : XmulXAtF128.B d = W m := by
    unfold XmulXAtF128.B; rw [hsp, BitVec.add_sub_cancel]
  have hn := nwW hpre.v
  have hfr : Wi (W m, 128) (W m, 208) := ⟨Nat.le_refl _, by dsimp only; omega⟩
  have hroC : Ap (W m, 208) (cP m, 16 * cN m) :=
    hpre.v.sep.ro (W m, 208) (by simp [own]) (cP m, 16 * cN m) (by simp [ro, shape, ht'])
  have hroT : Ap (W m, 208) (T, 1536) := hpre.v.sep.ro (W m, 208) (by simp [own]) (T, 1536) (by simp [ro, shape, ht'])
  have hnwT : NoWrap T 1536 := hS.nw (T, 1536) (by simp [own, ro, shape, ht'])
  have hmapT : Mapped d.dmem T 1536 := (hS.wIn (j := 5) ⟨_, hT5, wi_refl _⟩).1
  have hmapB : Mapped d.dmem (W m) 128 := by
    have := mapP hpre.v hk (o := 0) (l := 128) (by omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hnwB : NoWrap (W m) 128 := hn.mono (by omega)
  have hrow : 0 < rl m → Wi (rp m, 16 * rl m) (cP m, 16 * cN m) := fun h => rowWF hpre.v (by omega) h
  refine ⟨?_, ?_, hmapT, hnwT, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsl, hle]
    by_cases h0 : rl m = 0
    · rw [h0]; exact fun i hi => absurd hi (by omega)
    · exact (hS.wIn (j := 4) ⟨_, hcell, hrow (by omega)⟩).1
  · rw [hsl, hle]
    by_cases h0 : rl m = 0
    · rw [h0]; show (rp m).toNat + 16 * 0 ≤ 2 ^ 64; have := (rp m).isLt; omega
    · exact (hS.wIn (j := 4) ⟨_, hcell, hrow (by omega)⟩).2.1
  · rw [hsp, toNat_add_ofNat _ _ (by unfold NoWrap at hn; omega)]; omega
  · have h16 := hpre.v.al
    have hW : (W m).toNat = (rspOf m).toNat - 200 := by unfold W; exact toNat_below hpre.v.sp
    rw [hsp, toNat_add_ofNat _ _ (by unfold NoWrap at hn; omega), hW]
    omega
  · rw [hB]; exact hmapB
  · rw [hB]; exact hnwB
  · intro hpos
    rw [hsl, hle] at *
    have hwi := hrow hpos
    have hcN : 0 < cN m := by
      have h0 : (cP m).toNat ≤ (rp m).toNat := hwi.1
      have h1 : (rp m).toNat + 16 * rl m ≤ (cP m).toNat + 16 * cN m := hwi.2
      omega
    exact apart_wi hwi (hpre.v.colT (by omega) hcN)
  · intro hpos
    rw [hsl, hle] at *
    rw [hB]
    exact Or.symm ((ap_wi hfr (hrow hpos) hroC).apart (by show 0 < 128; omega) (by show 0 < 16 * rl m; omega))
  · rw [hB]
    exact Or.symm ((ap_wi hfr (wi_refl _) hroT).apart (by show 0 < 128; omega) (by show 0 < 1536; omega))

omit [XHostV] [AllocModel] in
theorem hAt2_congr {d d' : DataMem} {P : BitVec 64} {len : Nat}
    (h : ∀ i < len, word d' (P + BitVec.ofNat 64 (16 * i)) = word d (P + BitVec.ofNat 64 (16 * i)) ∧
      word d' (P + BitVec.ofNat 64 (16 * i + 8)) = word d (P + BitVec.ofNat 64 (16 * i + 8))) (i : Nat) :
    XmulXAtF128.hAt2 d' P len i = XmulXAtF128.hAt2 d P len i := by
  unfold XmulXAtF128.hAt2
  by_cases hi : i < len
  · simp only [hi, ↓reduceIte]; rw [(h i hi).1, (h i hi).2]
  · simp only [hi, ↓reduceIte]

omit [AllocModel] in
theorem xAt2_congr {d d' : DataMem} {P c : BitVec 64} {len : Nat}
    (h : ∀ i < len, word d' (P + BitVec.ofNat 64 (16 * i)) = word d (P + BitVec.ofNat 64 (16 * i)) ∧
      word d' (P + BitVec.ofNat 64 (16 * i + 8)) = word d (P + BitVec.ofNat 64 (16 * i + 8)))
    (h2 : ∀ t < 64, word d' (T + BitVec.ofNat 64 (1024 + 8 * t)) = word d (T + BitVec.ofNat 64 (1024 + 8 * t))) :
    XmulXAtF128.xAt2 d' P len T c = XmulXAtF128.xAt2 d P len T c := by
  unfold XmulXAtF128.xAt2
  by_cases hc : c = 0
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte, hAt2_congr h, h2 _ (XmulXAt.ctz_lt hc)]

/-- The folded loop's head, after the call: the callee's pair in ghosts 33, 34. -/
def I15 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  I14 m g d ∧ g 33 = (XmulXAtF128.xAt2 m.dmem (rp m) (rl m) T (BitVec.ofNat 64 (atN m + iN g))).1 ∧
    g 34 = (XmulXAtF128.xAt2 m.dmem (rp m) (rl m) T (BitVec.ofNat 64 (atN m + iN g))).2

/-- A read-only cell of `FoldedXf`, kept. -/
theorem keepRo2 (hpre : PreV2 m) {d : DataMem} (hw : Wr m d) {j : Nat} {c : Rng}
    (hc : (own m ++ ro m)[j]? = some c) (hj : j ∉ [0, 2]) : SameOn m.dmem d c :=
  hpre.v.sep.keepOut (I := [0, 2]) (F := [(W m, 200), (outP m, 512)])
    (.cons ⟨_, rfl, ⟨Nat.le_refl _, by dsimp only; omega⟩⟩ (.cons ⟨_, rfl, wi_refl _⟩ .nil)) hw j c hc hj

/-- **The call of `x_at::<F128>`.** -/
theorem step14 (hp : Placed code k) (hpre : PreV2 m)
    (hx : Spec (Labels.label X86.Code.F.Xmul_x_at_5fe99578.sym) XmulXAtF128.Pre XmulXAtF128.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 200 [] c14 (I14 m) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 200 [] c15 (fun g' d => I15 m g' d ∧ iN g' = iN g) g' st') st := by
  obtain ⟨hK, hW, h28, h29, hlt, hOut⟩ := id hA.p
  have ht := hpre.t2
  have hrl := rl_lt2 hpre
  have hl29 : (g 29).toNat = rl m := by rw [h29, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hrl
  refine hA.walk hp w14 (by walk_ret) ?_
  auto_leaves call (
    auto_callW hA hx ok1415 (fun g' d => I15 m g' d ∧ iN g' = iN g)
    all_goals
      auto_args hA hm [.rdi, .rsi, .rdx, .rsp] with (W m)
      have hsp' : rspOf st1.data = W m + BitVec.ofNat 64 120 := hsp
    · exact xPreF hpre hk hsp' (hdi.trans h28) (by show (st1.data.regs.get64 .rsi).toNat = _; rw [hsi, hl29])
    · exact ⟨hq.2.2.1.mono fun a h => Or.inl h, hq.2.2.2⟩
    · have hW1 : Wr m st1.data.dmem := Wr.leaf hW (At2H.leafFr hA rfl hm (by decide +kernel))
      have hS := hpre.v.sep
      have hfr : SameOutside st.data.dmem st1.data.dmem fun a => ∃ c ∈ [(fb m 200, 200)], In c a :=
        At2H.leafFr hA rfl hm (by decide +kernel)
      have hapo : Ap (W m, 208) (outP m, 512) := hS.ap_own (i := 0) (j := 2) rfl rfl (by decide)
      have hno : NoWrap (outP m) 512 := hS.nw (outP m, 512) (by simp [own])
      have hOut1 : SameOn st.data.dmem st1.data.dmem (outP m, 512) :=
        sameOn_ap hfr (fun c hc => by
          rw [List.mem_singleton.mp hc]
          exact ⟨ap_wi (⟨Nat.le_refl _, by dsimp only; omega⟩ : Wi (W m, 200) (W m, 208)) (wi_refl _) hapo,
            (nwW hpre.v).mono (by omega)⟩) hno
      have hwin : SameOutside st1.data.dmem st2.data.dmem (InRange (W m) 120) := by
        have := hq.2.2.1
        have hB : XmulXAtF128.B st1.data = W m := by
          unfold XmulXAtF128.B; rw [hsp', BitVec.add_sub_cancel]
        rw [hB] at this
        exact this
      have hOut2 : SameOn st1.data.dmem st2.data.dmem (outP m, 512) :=
        sameOn_ap (G := [(W m, 120)]) (hwin.mono fun a h => ⟨(W m, 120), by simp, h⟩) (fun c hc => by
          rw [List.mem_singleton.mp hc]
          exact ⟨ap_wi (⟨Nat.le_refl _, by dsimp only; omega⟩ : Wi (W m, 120) (W m, 208)) (wi_refl _) hapo,
            (nwW hpre.v).mono (by omega)⟩) hno
      have hW2 : Wr m st2.data.dmem :=
        SameOutside.cells (F := [(W m, 200), (outP m, 512)]) (G := [(W m, 120)]) hW1
          (hwin.mono fun a h => ⟨(W m, 120), by simp, h⟩)
          fun c hc => by
            rw [List.mem_singleton.mp hc]
            exact ⟨(W m, 200), by simp, ⟨Nat.le_refl _, by dsimp only; omega⟩, (nwW hpre.v).mono (by omega)⟩
      have hc4 : (own m ++ ro m)[4]? = some (cP m, 16 * cN m) := by simp [own, ro, shape, show ¬ tagN m ≤ 1 by omega]
      have hT5 : (own m ++ ro m)[5]? = some (T, 1536) := by simp [own, ro, shape, show ¬ tagN m ≤ 1 by omega]
      have hk4 := keepRo2 hpre hW1 (j := 4) hc4 (by decide)
      have hk5 := keepRo2 hpre hW1 (j := 5) hT5 (by decide)
      have hcc : XmulXAtF128.cOf st1.data = BitVec.ofNat 64 (atN m + iN g) := by
        show st1.data.regs.get64 .rdx = _
        have e22 : BitVec.ofNat 64 (iN g) = g 22 := by unfold iN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [hdx, hK, ← e22, ← BitVec.ofNat_add]
      have hsl : XmulXAtF128.slOf st1.data = rp m := hdi.trans h28
      have hle : XmulXAtF128.lenOf st1.data = rl m := by
        show (st1.data.regs.get64 .rsi).toNat = _; rw [hsi, hl29]
      have hq1 := hq.1
      have hq2 := hq.2.1
      rw [hcc, hsl, hle] at hq1 hq2
      have hslice : SameOn m.dmem st1.data.dmem (rp m, 16 * rl m) := by
        by_cases h0 : rl m = 0
        · rw [h0]; intro a ha; exact absurd ha (by show ¬ (a - rp m).toNat < 16 * 0; omega)
        · exact SameOn.sub hk4 (rowWF hpre.v (by omega) (by omega))
            (hS.nw (cP m, 16 * cN m) (by simp [own, ro, shape, show ¬ tagN m ≤ 1 by omega]))
      have hnwr : NoWrap (rp m) (16 * rl m) := by
        by_cases h0 : rl m = 0
        · rw [h0]; show (rp m).toNat + 16 * 0 ≤ 2 ^ 64; have := (rp m).isLt; omega
        · exact nowrap_within (rowWF hpre.v (by omega) (by omega))
            (hS.nw (cP m, 16 * cN m) (by simp [own, ro, shape, show ¬ tagN m ≤ 1 by omega]))
      have hcong : XmulXAtF128.xAt2 st1.data.dmem (rp m) (rl m) T (BitVec.ofNat 64 (atN m + iN g)) =
          XmulXAtF128.xAt2 m.dmem (rp m) (rl m) T (BitVec.ofNat 64 (atN m + iN g)) :=
        xAt2_congr (fun i hi => ⟨SameOn.word hslice hnwr (o := 16 * i) (by omega),
          SameOn.word hslice hnwr (o := 16 * i + 8) (by omega)⟩) (fun t ht => by
          have := SameOn.word hk5 (hS.nw (T, 1536) (by simp [own, ro, shape, show ¬ tagN m ≤ 1 by omega]))
            (o := 1024 + 8 * t) (by omega)
          exact this)
      rw [hcong] at hq1 hq2
      unfold I15 I14 Keep iN
      auto_ghosts
      refine ⟨⟨⟨hK, hW2, h28, h29, hlt, ?_⟩, hq1, hq2⟩, True.intro⟩
      exact OutAt.keep (hOut1.trans hOut2) hno (by unfold iN at hlt; omega) hOut)

/-- The pair stored in the frame (words 136 and 144). -/
def I16 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  I15 m g d ∧ word d.dmem (W m + BitVec.ofNat 64 136) = g 33 ∧ word d.dmem (W m + BitVec.ofNat 64 144) = g 34
/-- The element carved. -/
def I17 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  I16 m g d ∧ g 42 = outP m + BitVec.ofNat 64 (8 * iN g)

/-- **The trap check** (`j <= 1`) and the pair stored in the frame. -/
theorem step15 (hp : Placed code k) (hpre : PreV2 m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 200 [] c15 (I15 m) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 200 [] c16 (fun g' d => I16 m g' d ∧ iN g' = iN g) g' st') st := by
  obtain ⟨⟨hK, hW, h28, h29, hlt, hOut⟩, h33, h34⟩ := id hA.p
  have hj := hpre.v.j1
  refine hA.walk hp w15 (by walk_ret) ?_
  auto_leaves cut (
    auto_toH hA c16 (fun g' d => I16 m g' d ∧ iN g' = iN g) [I16, I15, I14, Keep, iN, OutAt] with
        (Skel.idσ [18, 22, 28, 29, 33, 34]) pre (
      have hW' : Wr m st'.data.dmem := Wr.leaf hW (At2H.leafFr hA rfl hm (by decide +kernel))
      have hS := hpre.v.sep
      have hfr : SameOutside st.data.dmem st'.data.dmem fun a => ∃ c ∈ [(fb m 200, 200)], In c a :=
        At2H.leafFr hA rfl hm (by decide +kernel)
      have hapo : Ap (W m, 208) (outP m, 512) := hS.ap_own (i := 0) (j := 2) rfl rfl (by decide)
      have hno : NoWrap (outP m) 512 := hS.nw (outP m, 512) (by simp [own])
      have hOut1 : SameOn st.data.dmem st'.data.dmem (outP m, 512) :=
        sameOn_ap hfr (fun c hc => by
          rw [List.mem_singleton.mp hc]
          exact ⟨ap_wi (⟨Nat.le_refl _, by dsimp only; omega⟩ : Wi (W m, 200) (W m, 208)) (wi_refl _) hapo,
            (nwW hpre.v).mono (by omega)⟩) hno
      have hO' : OutAt st'.data.dmem m (g 22).toNat := OutAt.keep hOut1 hno (by unfold iN at hlt; omega) hOut
      have w136 := At2H.frWord hA hm (sz := 208) rfl (o := 136) (by decide) (t := .var 33) (by decide +kernel)
      have w144 := At2H.frWord hA hm (sz := 208) rfl (o := 144) (by decide) (t := .var 34) (by decide +kernel))
    · exact fun q hq => nomatch hq) trap (
    auto_no []
    have hg3' : g 3 = reg m .rdx := Fixed.rdx hA.fixed
    rw [hg3'] at hc
    have h1 : (1#64).toNat = 1 := rfl
    unfold jI at hj
    omega)

/-- A frame word a template loads, as the cut's memory. -/
theorem ldFrAt (hpre : PreV m) {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2H k m 200 [] A P g st) (hr : A.rs[0]? = some (17, 208)) {o : Nat}
    (ho : o + 8 ≤ 208) :
    (A.envAt k g st.data).load 0 o 8 = word st.data.dmem (W m + BitVec.ofNat 64 o) := by
  have hg : g 17 = W m := At2H.frameBase hA
  have hmp := mapP hpre hA.kept (o := 0) (l := 208) (by decide)
  rw [BitVec.add_zero] at hmp
  rw [← hg] at hmp ⊢
  exact ev_load (by rw [Cut.regions_get, hr]; rfl) hmp ho

/-- Element `i` of `out` carved (`FoldedXf`). -/
theorem stepC17 (hpre : PreV2 m) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 200 [] c16 (I16 m) g st) :
    At2H k m 200 [] c17 (I17 m) (carveG c16 c17 42 oX (c16.envAt k g st.data)) st := by
  obtain ⟨⟨⟨hK, hW, h28, h29, hlt, hOut⟩, h33, h34⟩, w136, w144⟩ := id hA.p
  have hy : (c16.H k g st.data)[0]? = some (g 8, 512) := rfl
  have hg8 : g 8 = outP m := Fixed.r8 hA.fixed
  have hno : NoWrap (outP m) 512 := hpre.v.sep.nw (outP m, 512) (by simp [own])
  have e22 : BitVec.ofNat 64 (iN g) = g 22 := by unfold iN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e8 : g 22 * 8#64 = BitVec.ofNat 64 (8 * iN g) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, ← e22, BitVec.toNat_ofNat]
    show (iN g % 2 ^ 64 * 8) % 2 ^ 64 = (8 * iN g) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega : iN g < 2 ^ 64), Nat.mul_comm]
  refine At2H.carveH hA 42 8 0 oX ok1617 hy ?_ ?_
  · unfold Within
    auto_ghosts
    rw [hg8, e8]
    unfold NoWrap at hno
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · unfold I17 I16 I15 I14 Keep iN
    auto_ghosts
    refine ⟨⟨⟨⟨hK, hW, h28, h29, hlt, hOut⟩, h33, h34⟩, w136, w144⟩, ?_⟩
    rw [hg8, e8]

/-- **The store of word `i`**: the next word, or the return. -/
theorem step17 (hp : Placed code k) (hpre : PreV2 m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 200 [] c17 (I17 m) g st) :
    Eventually stepX (fun st' => Ret m st' ∨ ∃ g', At2H k m 200 [] c14 (I14 m) g' st' ∧ iN g' = iN g + 1) st := by
  obtain ⟨⟨⟨⟨hK, hW, h28, h29, hlt, hOut⟩, h33, h34⟩, w136, w144⟩, h42⟩ := id hA.p
  have hS := hpre.v.sep
  have hno : NoWrap (outP m) 512 := hS.nw (outP m, 512) (by simp [own])
  have hapo : Ap (W m, 208) (outP m, 512) := hS.ap_own (i := 0) (j := 2) rfl rfl (by decide)
  have e22 : BitVec.ofNat 64 (iN g) = g 22 := by unfold iN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlt64 : iN g < 64 := hlt
  have hval : (Sym.loadx 0 136 (.bin .mul .W64 (.var 3) (.lit 8)) 8).eval (c17.envAt k g st.data) = outV m (iN g) := by
    have hg3 : g 3 = reg m .rdx := Fixed.rdx hA.fixed
    have hj := hpre.v.j1
    have ht := hpre.t2
    have e3 : (g 3 * 8#64).toNat = 8 * jI m := by
      rw [BitVec.toNat_mul, hg3]
      show (jI m * 8) % 2 ^ 64 = 8 * jI m
      rw [Nat.mul_comm]
      exact Nat.mod_eq_of_lt (by omega)
    have hl : (Sym.loadx 0 136 (.bin .mul .W64 (.var 3) (.lit 8)) 8).eval (c17.envAt k g st.data) =
        word st.data.dmem (W m + BitVec.ofNat 64 (136 + 8 * jI m)) := by
      show (c17.envAt k g st.data).load 0 (136 + (g 3 * 8#64).toNat) 8 = _
      rw [e3]
      exact ldFrAt hpre.v hA rfl (by omega)
    rw [hl]
    unfold outV
    by_cases h0 : jI m = 0
    · simp only [h0, show tagN m ≠ 0 by omega, show tagN m ≠ 1 by omega, ↓reduceIte]
      exact w136.trans h33
    · have h1 : jI m = 1 := by omega
      simp only [h1, show tagN m ≠ 0 by omega, show tagN m ≠ 1 by omega, ↓reduceIte,
        show ¬ (1 = 0) from by omega]
      exact w144.trans h34
  have hnwo : NoWrap (outP m) 512 := hno
  have e1 : (g 22 + 1#64).toNat = iN g + 1 := by
    rw [BitVec.toNat_add]
    show ((g 22).toNat + 1) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by have h : (g 22).toNat < 64 := hlt64; omega)
  have e8 : (g 22 * 8#64 + 8#64).toNat = 8 * iN g + 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, ← e22, BitVec.toNat_ofNat]
    show (((iN g % 2 ^ 64) * 8) % 2 ^ 64 + 8) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega : iN g < 2 ^ 64), Nat.mod_eq_of_lt (by omega : iN g * 8 < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hs : ∀ {st' : MachineState} {S : SState}, Match (c17.envAt k g st.data) S st'.data →
      wrOkR 200 [(2, 0, 8)] S = true → SameOutside st.data.dmem st'.data.dmem
        fun a => ∃ c ∈ [(W m, 200), (outP m + BitVec.ofNat 64 (8 * iN g), 8)], In c a := fun hm hok =>
    (At2H.leafCells hA rfl hm hok).mono fun a ⟨c, hc, hin⟩ => ⟨c, by
      have hcells : cellsOf c17 g [(2, 0, 8)] = [(g 42 + BitVec.ofNat 64 0, 8 - 0)] := rfl
      rw [hcells] at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact List.mem_cons_self
      · rw [List.mem_singleton.mp hc]
        simp [h42], hin⟩
  have hb : ((Sym.var 3).eval (c17.envAt k g st.data)).toNat < 2 := by
    show (g 3).toNat < 2
    rw [Fixed.rdx hA.fixed]
    exact Nat.lt_of_le_of_lt (hpre.v.j1 : (reg m .rdx).toNat ≤ 1) (by decide)
  refine At2H.walkB hp hA (x := .var 3) (N := 2) hb w17 (by walk_ret) ?_
  auto_leaves ret (
    auto_retW hA [2]
    conds hc []
    have hwo := hs hm (by decide +kernel)
    have hv : word st'.data.dmem (outP m + BitVec.ofNat 64 (8 * iN g)) = outV m (iN g) := by
      have := At2H.leafWord hA hm (r := 2) rfl (o := 0) (by decide)
        (t := .loadx 0 136 (.bin .mul .W64 (.var 3) (.lit 8)) 8) (by decide +kernel)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h42] at this
      exact this.trans hval
    have hst := outStore hpre.v hlt64 hW hOut hwo hv
    have hi63 : iN g + 1 = 64 := by
      have h22 : (g 22).toNat < 64 := hlt64
      show (g 22).toNat + 1 = 64
      omega
    refine .inl ⟨h1, h2, ⟨⟨hst.1, h3⟩, fun i hi => hst.2 i (by omega)⟩⟩) cut (
    auto_toH hA c14 (I14 m) [I14, Keep, iN, OutAt, e1] with (Skel.idσ [18, 28, 29]) pre (
      have hwo := hs hm (by decide +kernel)
      have hv : word st'.data.dmem (outP m + BitVec.ofNat 64 (8 * iN g)) = outV m (iN g) := by
        have := At2H.leafWord hA hm (r := 2) rfl (o := 0) (by decide)
          (t := .loadx 0 136 (.bin .mul .W64 (.var 3) (.lit 8)) 8) (by decide +kernel)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h42] at this
        exact this.trans hval
      have hst := outStore hpre.v hlt64 hW hOut hwo hv
      have hW' : Wr m st'.data.dmem := hst.1
      have hO' : OutAt st'.data.dmem m ((g 22 + 1#64).toNat) := by rw [e1]; exact hst.2
      have hO'' : OutAt st'.data.dmem m ((g 22).toNat + 1) := hst.2
      conds hc [])
    · intro q hq
      rw [show c14.hregs = [] from rfl] at hq
      cases hq)

/-- **`Sequences::block` on a `FoldedXf`**: the contract. -/
theorem spec2 (hp : Placed code k)
    (hrow : Spec (Labels.label X86.Code.F.Whir_lanes_row_5dede984.sym) WhirRow.Pre WhirRow.Post)
    (hx : Spec (Labels.label X86.Code.F.Xmul_x_at_5fe99578.sym) XmulXAtF128.Pre XmulXAtF128.Post) :
    Spec (Host.addrOf k) PreV2 PostV := fun m hpre =>
  (step0F hp hpre).bind fun _ ⟨_, hA8⟩ =>
    (step8F hp hpre hA8).bind fun _ ⟨_, hA9⟩ =>
      (step11 hp hpre hrow (step10 (step9 hpre hA9))).bind fun _ ⟨_, hA12⟩ =>
        (step13 hp (step12 hpre hA12)).bind fun _ ⟨g14, hA14⟩ =>
          Sym.loop (Q := Ret m) (fun n st => ∃ g, n = 64 - iN g ∧ At2H k m 200 [] c14 (I14 m) g st)
            (fun _ _ ⟨g, hn, hA⟩ => (step14 hp hpre hx hA).bind fun _ ⟨g15, h15⟩ =>
              (step15 hp hpre { h15 with p := h15.p.1 }).bind fun st16 ⟨g16, h16⟩ =>
                (step17 hp hpre (stepC17 hpre { h16 with p := h16.p.1 })).mono fun _ q =>
                  q.elim .inl fun ⟨g', hB, e⟩ => .inr ⟨_, by
                    have h1 := hA.p.2.2.2.2.1
                    have h2 := hB.p.2.2.2.2.1
                    have e1 := h15.p.2
                    have e2 := h16.p.2
                    have e3 : iN (carveG c16 c17 42 oX (c16.envAt k g16 st16.data)) = iN g16 := rfl
                    omega, g', rfl, hB⟩)
            ⟨g14, rfl, hA14⟩

end

end

end X86.Auto.SBlock
