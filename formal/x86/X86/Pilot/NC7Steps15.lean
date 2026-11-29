module

public import X86.Pilot.NC7Steps13
public import X86.Pilot.NC7Steps14

/-!
# `New_call_7`: the rows inputs' transposes and loops

211 (`R211`): `transpose64` on the rows, to 216 (`R216`); the column's store (`col_storeG`), then the next block (190),
lane (183) or the inputs' end (238). The rows loops (`rturns`, `rblock`, `rblocks`, `rlanes`) and both inputs' paths
from 80 to 238 (`inputs`).
-/

namespace X86.Pilot.NC7Steps15

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4
  X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps6 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps10
  X86.Pilot.NC7Steps11 X86.Pilot.NC7Steps12 X86.Pilot.NC7Steps13 X86.Pilot.NC7Steps14 X86.Pilot.NC7Facts2
  X86.Pilot.NC7Facts4

@[expose] public section

variable [Host] [AllocModel]

/-- **The column's store**, from a point with the task's facts and the transposed rows. -/
theorem col_storeG {m : MachineData} (hP : Pre m) {g : Nat} {sP uP : BitVec 64} {l w : Nat} (hl : l < 25)
    (hw : w < 8) {st : MachineState} (htf : TF m g sP uP (wsB m g sP uP) st.data)
    (hst0 : Loaded m g sP l w st.data.dmem)
    (hrows : ∀ i < 64, word st.data.dmem (G m + BitVec.ofNat 64 (184 + 8 * i)) =
      NC7Model.load (inpOf m) g (512 * l + 8 * i + w)) {S : SState} {st1 : MachineState}
    (hm1 : Match (Env.ofMachine st.data [(G m, 41720), (sP + BitVec.ofNat 64 (4096 * l + 8 * w), 4040)]
      (fun _ => 0) 0) S st1.data)
    (hwf : (Env.ofMachine st.data [(G m, 41720), (sP + BitVec.ofNat 64 (4096 * l + 8 * w), 4040)]
      (fun _ => 0) 0).WF)
    (ww : writesWithin S col64 = true) (rg : S.regions = [41720, 4040])
    (hcol : (List.range 64).all (fun i => loadSym S.mem 1 (0 + 64 * i) 8 == .load 0 (184 + 8 * i) 8) = true)
    (hsp : rspOf st1.data = G m + BitVec.ofNat 64 8) :
    TF m g sP uP (wsB m g sP uP) st1.data ∧ Loaded m g sP l (w + 1) st1.data.dmem ∧
      ∀ o, o + 8 ≤ 41720 →
        word st1.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) := by
  have hsB := htf.sB
  have hsnw := hsB.nw
  unfold NoWrap at hsnw
  obtain ⟨hmG, -⟩ := mapG hP htf.cf.kept
  have hc : (sP + BitVec.ofNat 64 (4096 * l + 8 * w)).toNat = sP.toNat + (4096 * l + 8 * w) :=
    toNat_add_ofNat _ _ (by omega)
  have hf : SameOutside st.data.dmem st1.data.dmem
      (fun q => ∃ i < 64, InRange (sP + BitVec.ofNat 64 (4096 * l + 8 * w + 64 * i)) 8 q) := by
    refine (hm1.sameOutside_within hwf ww).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
    unfold col64 at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have hi' := List.mem_range.mp hi
    dsimp only at hb h1 h2
    simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨i, hi', ?_⟩
    rw [hc] at h1 h2
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    omega
  have hS : ∀ q, (∃ i < 64, InRange (sP + BitVec.ofNat 64 (4096 * l + 8 * w + 64 * i)) 8 q) →
      InRange sP 102400 q := fun q ⟨i, hi, h⟩ => h.widen (by omega) hsB.nw (by decide)
  have hk : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hfw : ∀ o, o + 8 ≤ 41720 →
      word st1.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun j hj h => frame_notS hP hsB (o := o + j) (by omega)
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact hS _ h)
  have hcf : CallFrame m (G m) (wsB m g sP uP) st1.data :=
    htf.cf.keep hf (fun p hp j hj h => frame_notS hP hsB (o := p.1 + j)
      (by have := inFrame_of (ws := wsB m g sP uP) (by simp [wsB, wsG, wsE, wsX]) p hp; omega)
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact hS _ h)) hm1.df hk
  refine ⟨TF.step hP htf hcf hsp hf (fun q h => .inr (hS q h)) hk fun h => frame_notS hP hsB (by decide) (hS _ h),
    Loaded.col hl hw hsB.nw hst0 hf (fun q h => h) fun i hi => ?_, hfw⟩
  have h1 := hm1.word hwf (r := 1) (sz := 4040) (o := 64 * i) (by rw [rg]; rfl) rfl (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1
  rw [h1]
  have hci := List.all_eq_true.mp hcol i (List.mem_range.mpr hi)
  simp only [beq_iff_eq, Nat.zero_add] at hci
  rw [hci]
  show (Env.ofMachine st.data [(G m, 41720), (sP + BitVec.ofNat 64 (4096 * l + 8 * w), 4040)] (fun _ => 0) 0).load
    0 (184 + 8 * i) 8 = _
  rw [load_eq (r := 0) rfl hmG (by omega)]
  exact hrows i hi


/-- **Rows, the rows transposed** (216): row `i` is the state's word of lane `l`, position `i`, block `w`. -/
structure R216 (k : Nat) (m : MachineData) (g : Nat) (sP uP : BitVec 64) (l w : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 216)
  tf : TF m g sP uP (wsB m g sP uP) st.data
  row : inW m 0 = 0
  l25 : l < 25
  w8 : w < 8
  rl : RL m g sP l st.data
  r12 : reg st.data .r12 = BitVec.ofNat 64 w
  r13 : reg st.data .r13 = BitVec.ofNat 64 (512 * g + 64 * w)
  r15 : reg st.data .r15 = inW m 1 + BitVec.ofNat 64 (102400 * g + 8 * l + 12800 * w)
  rbx : reg st.data .rbx = sP + BitVec.ofNat 64 (4096 * l + 8 * w)
  rbp : reg st.data .rbp = inW m 1 + BitVec.ofNat 64 (102400 * g + 8 * l)
  rows : ∀ i < 64, word st.data.dmem (G m + BitVec.ofNat 64 (184 + 8 * i)) =
    NC7Model.load (inpOf m) g (512 * l + 8 * i + w)
  st0 : Loaded m g sP l w st.data.dmem

/-- **211 to 216**: the rows through `transpose64`. -/
theorem r211 {k : Nat} (hp : Placed code k) (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post)
    {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64} {l w : Nat} (st : MachineState)
    (hK : R211 k m g sP uP l w st) : Eventually (step1 Host.exe) (R216 k m g sP uP l w) st := by
  have hP := hpre.toPre
  have hcf := hK.tf.cf
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) (Host.addrOf (k + 216)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [hK.tf.rsp]
  ok_split yR19_0 with di bp sp k1 k2 ra ww rg
  walk_leaves hp yR19 hwf hK.pc hm [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 0) (8 - 0)) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 41720) (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega)
      (by decide)
  have hX1 : ∀ q, InRange (G m + BitVec.ofNat 64 0) (8 - 0) q → InRange (WB m) (WIN + 41712) q :=
    fun q h => fr_in0 hP h (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hcf1 : CallFrame m (G m) (wsB m g sP uP) st1.data := by cf_walk hcf hm1 hwf ww
  have hsp1 : rspOf st1.data = G m := by reg_auto []
  have hdi1 : reg st1.data .rdi = G m + BitVec.ofNat 64 184 := by
    show st1.data.regs.get64 .rdi = _
    reg_auto []
  have hfr1 : SameOutside m.dmem st1.data.dmem (XT m g) :=
    (hK.tf.frame.trans hf1).mono fun q h => h.elim id fun h => .inl (hX1 q h)
  have hws : InFrame (wsB m g sP uP) := inFrame_of (by simp [wsB, wsG, wsE, wsX])
  have hB1 : Transpose64.B st1.data = G m - BitVec.ofNat 64 96 := by unfold Transpose64.B; rw [hsp1]
  refine CallFrame.step (env := E) hcf1 hpc1 htr (tr_pre hP (Nat.le_of_lt hK.tf.hi) hcf1.kept hfr1 hdi1 hsp1)
    (X := fun p => InRange (Transpose64.aOf st1.data) 512 p ∨ InRange (Transpose64.B st1.data) 96 p)
    (fun d' hq => ⟨hq.2.1, hq.2.2⟩) ?_ fun st2 hpc2 hsp2 hq hcf2 hcs => .done _ ?_
  · intro p hp j hj h
    rw [show Transpose64.aOf st1.data = G m + BitVec.ofNat 64 184 from hdi1, hB1] at h
    rcases h with h | h
    · exact ws_off hP (wsB_off m g sP uP) (o := 184) (n := 512) (by decide) (by decide) (by decide) p hp j hj h
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      exact below_notIn hP (by have := hws p hp; omega) h
  have hXc : ∀ q, (InRange (Transpose64.aOf st1.data) 512 q ∨ InRange (Transpose64.B st1.data) 96 q) →
      InRange (WB m) (WIN + 41712) q := fun q h => by
    rw [show Transpose64.aOf st1.data = G m + BitVec.ofNat 64 184 from hdi1, hB1] at h
    exact h.elim (fun h => fr_in0 hP h (by decide)) (below_in hP)
  have hfc := hq.2.1
  have hk2 : Kept st1.data.dmem st2.data.dmem := hq.2.2.2.1
  have hf2 := hf1.trans hfc
  have hX2 : ∀ q, (InRange (G m + BitVec.ofNat 64 0) (8 - 0) q ∨
      (InRange (Transpose64.aOf st1.data) 512 q ∨ InRange (Transpose64.B st1.data) 96 q)) →
      InRange (WB m) (WIN + 41712) q := fun q h => h.elim (hX1 q) (hXc q)
  have hnot : ∀ o, 8 ≤ o → o + 8 ≤ 184 → ∀ j < 8, ¬(InRange (G m + BitVec.ofNat 64 0) (8 - 0)
      (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨ (InRange (Transpose64.aOf st1.data) 512
      (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange (Transpose64.B st1.data) 96 (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j))) := by
    intro o h1 h2 j hj h
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      show Transpose64.aOf st1.data = G m + BitVec.ofNat 64 184 from hdi1, hB1] at h
    rcases h with h | h | h
    · exact notIn_fr2 hP (by omega) (by decide) (by omega) h
    · exact notIn_fr2 hP (by omega) (by decide) (by omega) h
    · exact below_notIn hP (by omega) h
  have htf := TF.step hP hK.tf hcf2 (by rw [hsp2, hsp1]) hf2 (fun q h => .inl (hX2 q h)) (hk1.trans hk2)
    (fun h => by
      rw [show Transpose64.aOf st1.data = G m + BitVec.ofNat 64 184 from hdi1, hB1] at h
      rcases h with h | h | h
      · exact notIn_fr2 hP (by decide) (by decide) (by decide) h
      · exact notIn_fr2 hP (by decide) (by decide) (by decide) h
      · exact below_notIn hP (by decide) h)
  have hfw : ∀ o, 8 ≤ o → o + 8 ≤ 184 →
      word st2.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf2.word fun j hj h => hnot o h1 h2 j hj h
  have hrg : ∀ q, calleeSaved q = true → q ≠ .rbp → reg st2.data q = reg st.data q := fun q hq hb => by
    show st2.data.regs.get64 q = st.data.regs.get64 q
    rw [hcs q hq]
    cases q <;> first | (refine reg_all hm1 k1 ?_; simp; done) | (refine reg_all hm1 k2 ?_; simp; done) |
      (exfalso; revert hq; decide) | exact absurd rfl hb
  refine ⟨hpc2, htf, hK.row, hK.l25, hK.w8, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_,
    Loaded.keep hP hK.tf.sB hK.st0 hf2 hX2⟩
  · rw [hfw 24 (by decide) (by decide)]
    exact hK.rl.w24
  · rw [hfw 32 (by decide) (by decide)]
    exact hK.rl.w32
  · exact (hrg .r14 rfl (by decide)).trans hK.rl.r14
  · exact (hrg .r12 rfl (by decide)).trans hK.r12
  · exact (hrg .r13 rfl (by decide)).trans hK.r13
  · exact (hrg .r15 rfl (by decide)).trans hK.r15
  · exact (hrg .rbx rfl (by decide)).trans hK.rbx
  · show st2.data.regs.get64 .rbp = _
    rw [hcs .rbp rfl]
    show st1.data.regs.get64 .rbp = _
    reg_auto [hK.rdi]
  · have hr := hq.1 i hi
    rw [show Transpose64.aOf st1.data = G m + BitVec.ofNat 64 184 from hdi1, BitVec.add_assoc,
      ← BitVec.ofNat_add] at hr
    rw [hr, load_lw _ _ _ _ _ hi hK.w8]
    unfold tr Transpose64.words
    congr 2
    refine List.map_congr_left fun i' hi' => ?_
    have hi'' := List.mem_range.mp hi'
    rw [show Transpose64.aOf st1.data = G m + BitVec.ofNat 64 184 from hdi1, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    rw [hf1.word fun j hj h => ?_]
    · exact hK.rows i' hi''
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    exact notIn_fr2 hP (by omega) (by decide) (by omega) h

omit [Host] [AllocModel] in
theorem cnt_ne [Labels] {E : Env} {x : Sym} {a c : Nat}
    (h : (SBool.not (.cmp .eq .W64 (.bin .add .W64 x (.lit 1)) (.lit c))).eval E = true)
    (hx : x.eval E = BitVec.ofNat 64 a) : a + 1 ≠ c := by
  have h1 := NC7Conds.toNat_ne (NC7Conds.neq_t h)
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  omega

omit [Host] [AllocModel] in
theorem cnt_eq [Labels] {E : Env} {x : Sym} {a c : Nat}
    (h : (SBool.not (.cmp .eq .W64 (.bin .add .W64 x (.lit 1)) (.lit c))).eval E = false)
    (hx : x.eval E = BitVec.ofNat 64 a) (ha : a + 1 < 2 ^ 64) (hc : c < 2 ^ 64) : a + 1 = c := by
  have h1 := congrArg BitVec.toNat (NC7Conds.neq_f h)
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  omega

/-- **216 to the next block, lane or the inputs' end**. -/
theorem r216 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64}
    {l w : Nat} (st : MachineState) (hK : R216 k m g sP uP l w st) :
    Eventually (step1 Host.exe) (fun st' => R190 k m g sP uP l (w + 1) st' ∨ R183 k m g sP uP (l + 1) st' ∨
      A238 k m g sP uP st') st := by
  have hP := hpre.toPre
  have hcf := hK.tf.cf
  have hl := hK.l25
  have hw := hK.w8
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  have hsB := hK.tf.sB
  have hsG := s_frame hP hsB
  have hsnw := hsB.nw
  unfold NoWrap at hsnw
  have hc : (sP + BitVec.ofNat 64 (4096 * l + 8 * w)).toNat = sP.toNat + (4096 * l + 8 * w) :=
    toNat_add_ofNat _ _ (by omega)
  have hmC : Mapped st.data.dmem (sP + BitVec.ofNat 64 (4096 * l + 8 * w)) 4040 := hsB.map.shift (by omega)
  let E := Env.ofMachine st.data [(G m, 41720), (sP + BitVec.ofNat 64 (4096 * l + 8 * w), 4040)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E (SCol .rbx) st.data := by match_auto using [SCol] [hK.tf.rsp, hK.rbx]
  have l24 : E.load 0 24 8 = BitVec.ofNat 64 l := (load_eq (r := 0) rfl hmG (by decide)).trans hK.rl.w24
  have l32 : E.load 0 32 8 = sP + BitVec.ofNat 64 (4096 * l) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans hK.rl.w32
  have x12 : (Sym.reg .r12).eval E = BitVec.ofNat 64 w := by
    simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]
    exact hK.r12
  have x24 : (Sym.load 0 24 8).eval E = BitVec.ofNat 64 l := l24
  walk_leaves hp zR14 hwf hK.pc hm [] as st1 hm1 hc1 hpc1
  · ok_split zR14_0 with ax bx cx di sp r12 r13 r15 k1 k2 hcol ww rg
    obtain ⟨htf, hst, hfw⟩ := col_storeG hP hl hw hK.tf hK.st0 hK.rows hm1 hwf ww rg hcol (by reg_auto [hK.tf.rsp])
    have hw1 : w + 1 < 8 := by
      have := cnt_ne hc1.1 x12
      omega
    refine .done _ (.inl ⟨hpc1, htf, hK.row, hl, hw1, ⟨(hfw 24 (by decide)).trans hK.rl.w24,
      (hfw 32 (by decide)).trans hK.rl.w32, ?_⟩, ?_, ?_, ?_, ?_, ?_, hst⟩)
    · show st1.data.regs.get64 .r14 = _
      reg_auto [hK.rl.r14]
    · show st1.data.regs.get64 .r12 = _
      reg_auto [hK.r12]
    · show st1.data.regs.get64 .r13 = _
      reg_auto [hK.r13]
    · show st1.data.regs.get64 .r15 = _
      reg_auto [hK.r15]
    · show st1.data.regs.get64 .rbx = _
      reg_auto [hK.rbx]
    · show st1.data.regs.get64 .rdi = _
      reg_auto [hK.rbp]
  all_goals
    ok_split zR14_1 with ax bx cx di sp r12 r13 r15 k1 k2 hcol ww rg
    obtain ⟨htf, hst, hfw⟩ := col_storeG hP hl hw hK.tf hK.st0 hK.rows hm1 hwf ww rg hcol (by reg_auto [hK.tf.rsp])
    have hw8 : w + 1 = 8 := cnt_eq hc1.2.1 x12 (by omega) (by decide)
    rw [hw8] at hst
    have hst' := Loaded.next hst
  · have hl1 : l + 1 < 25 := by
      have := cnt_ne hc1.1 x24
      omega
    refine .done _ (.inr (.inl ⟨hpc1, htf, hK.row, hl1, ?_, ?_, ?_, ?_, hst'⟩))
    · show st1.data.regs.get64 .rax = _
      reg_auto [l24]
    · show st1.data.regs.get64 .rbx = _
      reg_auto [l32]
    · show st1.data.regs.get64 .rdi = _
      reg_auto [hK.rbp]
    · show st1.data.regs.get64 .r14 = _
      reg_auto [hK.rl.r14]
  · have hl1 : l + 1 = 25 := cnt_eq hc1.1 x24 (by omega) (by decide)
    rw [hl1] at hst'
    exact .done _ (.inr (.inr ⟨hpc1, htf, hst'⟩))

/-- **The rows turns**: from row `i`, to 211. -/
theorem rturns {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64}
    {l w i : Nat} (st : MachineState) (hK : R205 k m g sP uP l w i st) :
    Eventually (step1 Host.exe) (R211 k m g sP uP l w) st :=
  Sym.loop (Q := R211 k m g sP uP l w) (fun n st => ∃ i, R205 k m g sP uP l w i st ∧ n = 64 - i)
    (fun _ st ⟨i, hK, hn⟩ => Eventually.mono (r205 hp hpre st hK) fun _ h => h.elim
      (fun h' => .inr ⟨64 - (i + 1), by have := h'.i64; omega, i + 1, h', rfl⟩) .inl) ⟨i, hK, rfl⟩

/-- **A rows block**: its rows read and transposed into the state; the next block, lane or the end. -/
theorem rblock {k : Nat} (hp : Placed code k) (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post)
    {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64} {l w : Nat} (st : MachineState)
    (hK : R190 k m g sP uP l w st) :
    Eventually (step1 Host.exe) (fun st' => R190 k m g sP uP l (w + 1) st' ∨ R183 k m g sP uP (l + 1) st' ∨
      A238 k m g sP uP st') st :=
  Eventually.bind (r190 hp hpre st hK) fun s1 h1 =>
  Eventually.bind (rturns hp hpre s1 h1) fun s2 h2 =>
  Eventually.bind (r211 hp htr hpre s2 h2) fun s3 h3 =>
  r216 hp hpre s3 h3

/-- **The blocks of a rows lane**: from block `w`, to the next lane or the end. -/
theorem rblocks {k : Nat} (hp : Placed code k) (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post)
    {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64} {l w : Nat} (st : MachineState)
    (hK : R190 k m g sP uP l w st) :
    Eventually (step1 Host.exe) (fun st' => R183 k m g sP uP (l + 1) st' ∨ A238 k m g sP uP st') st :=
  Sym.loop (Q := fun st' => R183 k m g sP uP (l + 1) st' ∨ A238 k m g sP uP st')
    (fun n st => ∃ w, R190 k m g sP uP l w st ∧ n = 8 - w)
    (fun _ st ⟨w, hK, hn⟩ => Eventually.mono (rblock hp htr hpre st hK) fun _ h => h.elim
      (fun h' => .inr ⟨8 - (w + 1), by have := h'.w8; omega, w + 1, h', rfl⟩) .inl) ⟨w, hK, rfl⟩

/-- **The rows lanes**: from lane `l`'s head, to the inputs' end. -/
theorem rlanes {k : Nat} (hp : Placed code k) (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post)
    {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64} {l : Nat} (st : MachineState)
    (hK : R183 k m g sP uP l st) : Eventually (step1 Host.exe) (A238 k m g sP uP) st :=
  Sym.loop (Q := A238 k m g sP uP) (fun n st => ∃ l, R183 k m g sP uP l st ∧ n = 25 - l)
    (fun _ st ⟨l, hK, hn⟩ => Eventually.bind (r183 hp hpre st hK) fun s1 h1 =>
      Eventually.mono (rblocks hp htr hpre s1 h1) fun _ h => h.elim
        (fun h' => .inr ⟨25 - (l + 1), by have := h'.l25; omega, l + 1, h', rfl⟩) .inl) ⟨l, hK, rfl⟩

/-- **The inputs into the state**: from 80, both kinds, to 238. -/
theorem inputs {k : Nat} (hp : Placed code k) (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post)
    {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64} (st : MachineState)
    (hA : A80 k m g sP uP st) : Eventually (step1 Host.exe) (A238 k m g sP uP) st :=
  Eventually.bind (t80 hp hpre st hA) fun s1 h1 => h1.elim (klanes hp htr hpre s1) fun h =>
    Eventually.bind (t178 hp hpre s1 h) fun s2 h2 => rlanes hp htr hpre s2 h2

end

end X86.Pilot.NC7Steps15
