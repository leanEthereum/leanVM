module

public import X86.Pilot.NC7Steps10
public import X86.Pilot.NC7Facts2

/-!
# `New_call_7`: the rows inputs' heads and row turn

183 (`R183`) to the block head 190 (`R190`, block 0), 190 to the first row turn 205 (`R205`); a row turn: instance
`512 g + 64 w + i` past the rows' count stores a zero row, else its word `l` through 196; then the next turn or 211
(`R211`).
-/

namespace X86.Pilot.NC7Steps14

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4
  X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps10 X86.Pilot.NC7Facts2

@[expose] public section

variable [Host] [AllocModel]

/-- **Rows, the rows read** (211): block `w`'s 64 rows in the buffer. -/
structure R211 (k : Nat) (m : MachineData) (g : Nat) (sP uP : BitVec 64) (l w : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 211)
  tf : TF m g sP uP (wsB m g sP uP) st.data
  row : inW m 0 = 0
  l25 : l < 25
  w8 : w < 8
  rl : RL m g sP l st.data
  r12 : reg st.data .r12 = BitVec.ofNat 64 w
  r13 : reg st.data .r13 = BitVec.ofNat 64 (512 * g + 64 * w)
  r15 : reg st.data .r15 = inW m 1 + BitVec.ofNat 64 (102400 * g + 8 * l + 12800 * w)
  rbx : reg st.data .rbx = sP + BitVec.ofNat 64 (4096 * l + 8 * w)
  rdi : reg st.data .rdi = inW m 1 + BitVec.ofNat 64 (102400 * g + 8 * l)
  rows : RowsAt m g l w 64 st.data.dmem
  st0 : Loaded m g sP l w st.data.dmem

omit [Host] [AllocModel] in
/-- An instance past the rows' count is zero. -/
theorem inp_rzero {m : MachineData} (hc : inW m 0 = 0) {i l : Nat} (hi : ¬i < (inW m 2).toNat) : inpOf m i l = 0 := by
  unfold inpOf rows
  simp only [ne_eq, hc, not_true_eq_false, ↓reduceIte, hi]

/-- An instance below the rows' count: its word `l`, as the entry had it. -/
theorem inp_row {m : MachineData} (hpre : Pre m) (hc : inW m 0 = 0) {g : Nat} (hg : g ≤ eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (XT m g)) {i l : Nat} (hi : i < (inW m 2).toNat) (hl : l < 25) :
    word d (inW m 1 + BitVec.ofNat 64 (8 * (25 * i + l))) = inpOf m i l := by
  have hdp : dataP m = inW m 1 := by
    unfold dataP
    split
    · next h => exact absurd hc h
    · rfl
  have hdn : dataN m = 200 * (inW m 2).toNat := by
    unfold dataN
    split
    · next h => exact absurd hc h
    · rfl
  have hX := notXT hpre (hpre.xMap) hpre.xNw hpre.fX hpre.oX hpre.rX hg
  rw [hdp, hdn] at hX
  unfold inpOf rows
  simp only [ne_eq, hc, not_true_eq_false, ↓reduceIte, hi]
  refine hf.word fun j hj h => hX (8 * (25 * i + l) + j) (by omega) ?_
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h

/-- **The rows lane head to its first block** (183 to 190). -/
theorem r183 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64}
    {l : Nat} (st : MachineState) (hK : R183 k m g sP uP l st) :
    Eventually (step1 Host.exe) (R190 k m g sP uP l 0) st := by
  have hP := hpre.toPre
  have hcf := hK.tf.cf
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [hK.tf.rsp]
  have l56 : E.load 0 56 8 = BitVec.ofNat 64 (512 * g) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsB, wsG]))
  ok_split yR10_0 with sp r12 r13 r15 k1 k2 l32 l24 ww rg
  walk_leaves hp yR10 hwf hK.pc hm [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) (40 - 24)) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 41720) (lo := 24) (hi := 40) rfl (by unfold NoWrap; omega)
      (by decide)
  have hw1 : ∀ o, o + 8 ≤ 41720 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
      (loadSym yR10.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 41720) (by rw [rg]; rfl) rfl ho
  have hX : ∀ q, InRange (G m + BitVec.ofNat 64 24) (40 - 24) q → InRange (WB m) (WIN + 41712) q :=
    fun q h => fr_in0 hP h (by decide)
  have hcf1 : CallFrame m (G m) (wsB m g sP uP) st1.data := by cf_walk hcf hm1 hwf ww
  have htf := TF.step hP hK.tf hcf1 (by reg_auto [hK.tf.rsp]) hf1 (fun q h => .inl (hX q h)) (hm1.kept hwf)
    (notIn_fr2 hP (by decide) (by decide) (by decide))
  refine .done _ ⟨hpc1, htf, hK.row, hK.l25, by decide, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_,
    Loaded.keep hP hK.tf.sB hK.st0 hf1 hX⟩
  · rw [hw1 24 (by decide), l24]
    simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]
    exact hK.rax
  · rw [hw1 32 (by decide), l32]
    simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]
    exact hK.rbx
  · show st1.data.regs.get64 .r14 = _
    reg_auto [hK.r14]
  · show st1.data.regs.get64 .r12 = _
    reg_auto []
  · rw [show 64 * 0 = 0 from rfl, Nat.add_zero]
    show st1.data.regs.get64 .r13 = _
    reg_auto [l56]
  · rw [show 12800 * 0 = 0 from rfl, Nat.add_zero]
    show st1.data.regs.get64 .r15 = _
    reg_auto [hK.rdi]
  · rw [show 8 * 0 = 0 from rfl, Nat.add_zero]
    show st1.data.regs.get64 .rbx = _
    reg_auto [hK.rbx]
  · show st1.data.regs.get64 .rdi = _
    reg_auto [hK.rdi]

/-- **The rows block head to its first row** (190 to 205). -/
theorem r190 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64}
    {l w : Nat} (st : MachineState) (hK : R190 k m g sP uP l w st) :
    Eventually (step1 Host.exe) (R205 k m g sP uP l w 0) st := by
  have hP := hpre.toPre
  have hcf := hK.tf.cf
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [hK.tf.rsp]
  ok_split yR11_0 with ax cx dx sp k1 k2 mm rg
  walk_leaves hp yR11 hwf hK.pc hm [] as st1 hm1 hc1 hpc1
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mm
  refine .done _ ⟨hpc1, TF.of_eq hK.tf hd hm1.df (by reg_auto [hK.tf.rsp]), hK.row, hK.l25, hK.w8, by decide,
    ⟨hd ▸ hK.rl.w24, hd ▸ hK.rl.w32, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i' h => absurd h (Nat.not_lt_zero _),
    hd ▸ hK.st0⟩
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
    reg_auto [hK.rdi]
  · rw [show 8 * 0 = 0 from rfl]
    show st1.data.regs.get64 .rdx = _
    reg_auto []
  · rw [Nat.add_zero]
    show st1.data.regs.get64 .rax = _
    reg_auto [hK.r13]
  · rw [Nat.add_zero]
    show st1.data.regs.get64 .rcx = _
    reg_auto [hK.r15]

/-- **A rows turn's end**: row `i` stored, RAX, RCX, RDX advanced, the lane's registers kept; to the next turn or,
after 64, to 211. -/
theorem rturn_next {k : Nat} {m : MachineData} (hpre : Pre m) {g : Nat} {sP uP : BitVec 64} {l w i : Nat}
    {st : MachineState} (hK : R205 k m g sP uP l w i st) {st1 : MachineState}
    (hpc : st1.pc = Host.addrOf (k + 211) ∧ i + 1 = 64 ∨ st1.pc = Host.addrOf (k + 205) ∧ i + 1 < 64)
    (hsp : rspOf st1.data = rspOf st.data) (hdf : st1.data.df = st.data.df)
    (hf : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 (184 + 8 * i)) 8))
    (hk : Kept st.data.dmem st1.data.dmem)
    (hv : word st1.data.dmem (G m + BitVec.ofNat 64 (184 + 8 * i)) = inpOf m (512 * g + 64 * w + i) l)
    (hax : reg st1.data .rax = reg st.data .rax + 1#64) (hcx : reg st1.data .rcx = 200#64 + reg st.data .rcx)
    (hdx : reg st1.data .rdx = 8#64 + reg st.data .rdx)
    (hkp : ∀ q ∈ [Reg64.r12, .r13, .r15, .rbx, .rdi, .r14], reg st1.data q = reg st.data q) :
    R205 k m g sP uP l w (i + 1) st1 ∨ R211 k m g sP uP l w st1 := by
  have hi := hK.i64
  have hcf : CallFrame m (G m) (wsB m g sP uP) st1.data :=
    hK.tf.cf.keep hf (ws_off hpre (wsB_off m g sP uP) (by omega) (by omega) (by decide)) hdf hk
  have htf := TF.step hpre hK.tf hcf (hsp.trans hK.tf.rsp) hf (fun q h => .inl (fr_in0 hpre h (by omega))) hk
    (notIn_fr2 hpre (by omega) (by omega) (by decide))
  have hrl : RL m g sP l st1.data := by
    refine ⟨?_, ?_, (hkp .r14 (by simp)).trans hK.rl.r14⟩
    · rw [fw_keep hpre hf (by omega) (by omega) (by decide)]
      exact hK.rl.w24
    · rw [fw_keep hpre hf (by omega) (by omega) (by decide)]
      exact hK.rl.w32
  have hst := Loaded.keep hpre hK.tf.sB hK.st0 hf fun q h => fr_in0 hpre h (by omega)
  have hrw := RowsAt.step hpre hi hK.rows hf hv
  rcases hpc with ⟨hpc, h64⟩ | ⟨hpc, h64⟩
  · refine .inr ⟨hpc, htf, hK.row, hK.l25, hK.w8, hrl, (hkp .r12 (by simp)).trans hK.r12,
      (hkp .r13 (by simp)).trans hK.r13, (hkp .r15 (by simp)).trans hK.r15, (hkp .rbx (by simp)).trans hK.rbx,
      (hkp .rdi (by simp)).trans hK.rdi, h64 ▸ hrw, hst⟩
  · refine .inl ⟨hpc, htf, hK.row, hK.l25, hK.w8, h64, hrl, (hkp .r12 (by simp)).trans hK.r12,
      (hkp .r13 (by simp)).trans hK.r13, (hkp .r15 (by simp)).trans hK.r15, (hkp .rbx (by simp)).trans hK.rbx,
      (hkp .rdi (by simp)).trans hK.rdi, ?_, ?_, ?_, hrw, hst⟩
    · rw [hdx, hK.rdx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · rw [hax, hK.rax]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · rw [hcx, hK.rcx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega

/-- **A rows turn** (205): the row stored, to the next turn or to 211. -/
theorem r205 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64}
    {l w i : Nat} (st : MachineState) (hK : R205 k m g sP uP l w i st) :
    Eventually (step1 Host.exe) (fun st' => R205 k m g sP uP l w (i + 1) st' ∨ R211 k m g sP uP l w st') st := by
  have hP := hpre.toPre
  have hcf := hK.tf.cf
  have hi := hK.i64
  have hl := hK.l25
  have hw := hK.w8
  have hgi := hK.tf.hi
  have hbig := hP.big
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  have ht : (G m + BitVec.ofNat 64 (184 + 8 * i)).toNat = (G m).toNat + (184 + 8 * i) :=
    toNat_add_ofNat _ _ (by omega)
  have hmR : Mapped st.data.dmem (G m + BitVec.ofNat 64 (184 + 8 * i)) 8 := hmG.shift (by omega)
  let E := Env.ofMachine st.data [(G m + BitVec.ofNat 64 (184 + 8 * i), 8)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SK st.data := by match_auto using [SK, rowS] [hK.tf.rsp, hK.rdx]
  walk_leaves hp yR12 hwf hK.pc hm [] as st1 hm1 hc1 hpc1
  -- leaf 0: below the rows' count, the word through 196
  · ok_split yR12_0 with k1 k2 k3 mm rg
    have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mm
    have hlt := NC7Conds.ult_t hc1.1
    simp +zetaDelta only [Sym.eval, Env.ofMachine_regs] at hlt
    rw [show st.data.regs.get64 .rax = _ from hK.rax, show st.data.regs.get64 .r14 = _ from hK.rl.r14,
      BitVec.toNat_ofNat] at hlt
    have hic : 512 * g + 64 * w + i < (inW m 2).toNat := by
      rwa [Nat.mod_eq_of_lt (by omega)] at hlt
    clear hlt
    have e : ∀ q, st1.data.regs.get64 q = st.data.regs.get64 q := by
      intro q
      cases q <;> first | (refine reg_all hm1 k1 ?_; simp; done) | (refine reg_all hm1 k2 ?_; simp; done) |
        (refine reg_all hm1 k3 ?_; simp; done)
    have r1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := (e .rsp).trans hK.tf.rsp
    have rdx1 : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (8 * i) := (e .rdx).trans hK.rdx
    have rcx1 : st1.data.regs.get64 .rcx =
        inW m 1 + BitVec.ofNat 64 (200 * (512 * g + 64 * w + i) + 8 * l) := (e .rcx).trans hK.rcx
    have hdp : dataP m = inW m 1 := by
      unfold dataP
      split
      · next h => exact absurd hK.row h
      · rfl
    have hdn : dataN m = 200 * (inW m 2).toNat := by
      unfold dataN
      split
      · next h => exact absurd hK.row h
      · rfl
    have hxm := hP.xMap
    have hxn := hP.xNw
    have hfx := apartG hP hP.fX hP.xNw (by rw [hdn]; omega)
    rw [hdp, hdn] at hxm hxn hfx
    unfold NoWrap at hxn
    unfold Apart at hfx
    have ht2 : (inW m 1 + BitVec.ofNat 64 (8 * (25 * (512 * g + 64 * w + i) + l))).toNat =
        (inW m 1).toNat + 8 * (25 * (512 * g + 64 * w + i) + l) := toNat_add_ofNat _ _ (by omega)
    have hmD : Mapped st1.data.dmem (inW m 1 + BitVec.ofNat 64 (8 * (25 * (512 * g + 64 * w + i) + l))) 8 :=
      hd1 ▸ (hxm.shift (by omega)).of_kept hcf.kept
    have hmR1 : Mapped st1.data.dmem (G m + BitVec.ofNat 64 (184 + 8 * i)) 8 := hd1 ▸ hmR
    let E2 := Env.ofMachine st1.data [(G m + BitVec.ofNat 64 (184 + 8 * i), 8),
      (inW m 1 + BitVec.ofNat 64 (8 * (25 * (512 * g + 64 * w + i) + l)), 8)] (fun _ => 0) 0
    have hwf2 : E2.WF := by env_auto
    have hm2 : Match E2 SR2 st1.data := by match_auto using [SR2, rowS] [r1, rdx1, rcx1]
    walk_leaves hp yR17 hwf2 hpc1 hm2 [] as st2 hm2' hc2 hpc2
    all_goals
      ok_split yR17_0 with ax cx dx si k1' k2' w0 ww rg2
      have hf2 : SameOutside st.data.dmem st2.data.dmem (InRange (G m + BitVec.ofNat 64 (184 + 8 * i)) 8) := by
        have h := hm2'.sameOutside_range hwf2 ww (r := 0) (sz := 8) (lo := 0) (hi := 8) rfl
          (by unfold NoWrap; omega) (by decide)
        rw [BitVec.add_zero, Nat.sub_zero] at h
        rw [← hd1]
        exact h
      have hk2 : Kept st.data.dmem st2.data.dmem := by
        rw [← hd1]
        exact hm2'.kept hwf2
      have hw2 := hm2'.word hwf2 (r := 0) (sz := 8) (o := 0) (by rw [rg2]; rfl) rfl (by decide)
      rw [BitVec.add_zero, w0] at hw2
      refine .done _ (rturn_next hP hK ?_ (by reg_auto [r1, hK.tf.rsp]) (hm2'.df.trans hm1.df) hf2 hk2 ?_ ?_ ?_
        ?_ ?_)
      · first
        | exact .inl ⟨hpc2, rdx_t hc2.1 rdx1 hi⟩
        | exact .inr ⟨hpc2, rdx_f hc2.1 rdx1 hi⟩
      · rw [hw2]
        simp only [Sym.eval]
        rw [show E2.load 1 0 8 = _ from load_eq (r := 1) rfl hmD (by decide), BitVec.add_zero, hd1]
        exact inp_row hP hK.row (Nat.le_of_lt hgi) hK.tf.frame hic hl
      · show st2.data.regs.get64 .rax = _
        reg_auto [e]
      · show st2.data.regs.get64 .rcx = _
        reg_auto [e]
      · show st2.data.regs.get64 .rdx = _
        reg_auto [e]
      · intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        show st2.data.regs.get64 q = st.data.regs.get64 q
        rw [← e q]
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | (refine reg_all hm2' k1' ?_; simp; done) | (refine reg_all hm2' k2' ?_; simp; done)
  -- leaves 1 and 2: past the rows' count, a zero row
  all_goals
    ok_split yR12_1 with ax cx dx si k1 k2 w0 ww rg
    have hge : ¬512 * g + 64 * w + i < (inW m 2).toNat := by
      have h2 := NC7Conds.ult_f hc1.2.1
      simp +zetaDelta only [Sym.eval, Env.ofMachine_regs] at h2
      rw [show st.data.regs.get64 .rax = _ from hK.rax, show st.data.regs.get64 .r14 = _ from hK.rl.r14,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
      omega
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 (184 + 8 * i)) 8) := by
      have h := hm1.sameOutside_range hwf ww (r := 0) (sz := 8) (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega)
        (by decide)
      rwa [BitVec.add_zero, Nat.sub_zero] at h
    have hw1 := hm1.word hwf (r := 0) (sz := 8) (o := 0) (by rw [rg]; rfl) rfl (by decide)
    rw [BitVec.add_zero, w0] at hw1
    refine .done _ (rturn_next hP hK ?_ (by reg_auto []) hm1.df hf1 (hm1.kept hwf) ?_ ?_ ?_ ?_ ?_)
    · first
      | exact .inl ⟨hpc1, rdx_t hc1.1 hK.rdx hi⟩
      | exact .inr ⟨hpc1, rdx_f hc1.1 hK.rdx hi⟩
    · rw [hw1, inp_rzero hK.row hge]
      rfl
    · show st1.data.regs.get64 .rax = _
      reg_auto []
    · show st1.data.regs.get64 .rcx = _
      reg_auto []
    · show st1.data.regs.get64 .rdx = _
      reg_auto []
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (refine reg_all hm1 k1 ?_; simp; done) | (refine reg_all hm1 k2 ?_; simp; done)

end

end X86.Pilot.NC7Steps14
