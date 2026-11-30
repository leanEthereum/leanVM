module

public import X86.Pilot.NewCall0CSteps45
public import X86.Pilot.NewCall0CW1969
import all X86.Pilot.NewCall0CW1969
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the layouts' frees on a failed check (1969, 1974)

`s1969`: layout `j`'s capacity (frame `2256 + 32 j`, `nW`) zero to 1974, else `free` of its offsets block (fresh,
live, apart from the summary's and the copy's blocks by `MB` and from the later layouts' by `LAp`), back at 1974 with
the later layouts kept. `s1974`: R14 up 32, to the next layout or, past the last, BPL one and R14 2 to 1980.
-/

namespace X86.Pilot.NewCall0CSteps46

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1969 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.PushKit
  X86.Pilot.NewCall0CSteps38 X86.Pilot.NewCall0CSteps23

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
theorem slotC (m : MachineData) (j : Nat) :
    vA m 2256 + BitVec.ofNat 64 (32 * j) = R m + BitVec.ofNat 64 (2256 + 32 * j) := by
  rw [vA_add]
  rfl

omit [AllocModel] in
theorem slotP (m : MachineData) (j : Nat) :
    vA m 2256 + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 8 = R m + BitVec.ofNat 64 (2264 + 32 * j) := by
  rw [vA_add, vA_add, show 2256 + 32 * j + 8 = 2264 + 32 * j by omega]
  rfl

variable [XHost]

/-- Layout `j`'s capacity zero: to 1974 with memory and RBX, R12, R14, R15 as at 1969. -/
theorem x1974_skip {k : Nat} {m : MachineData} {i : Nat} {d0 : DataMem} {j : Nat} {st st1 : MachineState}
    (hX : X1969 k m i d0 j st) (hpc : st1.pc = Host.addrOf (k + 1974)) (hB : CB m i d0 st1)
    (he : st1.data.dmem = st.data.dmem) (h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14)
    (hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (h12 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12)
    (h15 : st1.data.regs.get64 .r15 = st.data.regs.get64 .r15) : X1974 k m i d0 j st1 := by
  obtain ⟨pt, c, m1, d1, m2, hG, hV, h15', hLo, hP, hLK, hQ, hk2, hbx', h12', hlay, hap, hmb⟩ := hX.lo
  exact ⟨hpc, hB, hX.lt, hX.j3, h14.trans hX.r14, hX.nr, pt, c, m1, d1, m2, by rw [he]; exact hG,
    by rw [he]; exact hV, h15.trans h15', hLo, hP, by rw [he]; exact hLK, hQ, hk2, hbx.trans hbx', h12.trans h12',
    fun t ht hjt => by rw [he]; exact hlay t ht (by omega), by rw [he]; exact lap_mono hap (by omega),
    by rw [he]; exact hmb⟩

/-- **Layout `j`'s capacity nonzero**: `free` of its offsets block from the walk's leaf, back at 1974. -/
theorem free1969 (hfree : Spec (Labels.label "free") FreePre FreePost) {k : Nat} {env : Env} {m : MachineData}
    (hpre : Pre m) {i : Nat} {d0 : DataMem} {j : Nat} {st st1 : MachineState} (hX : X1969 k m i d0 j st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))], (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8)
    (hrdi : reg st1.data .rdi = word st.data.dmem (R m + BitVec.ofNat 64 (2264 + 32 * j)))
    (hcap : word st.data.dmem (R m + BitVec.ofNat 64 (2256 + 32 * j)) ≠ 0)
    (h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14)
    (hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (h12 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12)
    (h15 : st1.data.regs.get64 .r15 = st.data.regs.get64 .r15)
    (hpc : Stop.Ok env k st1 (.call "free" 1974)) : Eventually (stepX) (X1974 k m i d0 j) st1 := by
  obtain ⟨g0, -, g2, g3, -, -, -⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨pt, c, m1, d1, m2, hG, hV, h15', hLo, hP, hLK, hQ, hk2, hbx', h12', hlay, hap, hmb⟩ := hX.lo
  have hj3 := hX.j3
  obtain ⟨hL, hLv⟩ := hlay j hj3 (Nat.le_refl _)
  have hn : TryMap.nT m2 j ≠ 0 := fun h0 => hcap (by
    rw [← slotC, hL.1]
    exact BitVec.eq_of_toNat_eq h0)
  have hFB := lay_fb hk2 hL hLv hn
  have hpf := (hL.2.2.2.2.1 hn).2.2.2.2.2
  obtain ⟨p, hpv⟩ : ∃ p, word st.data.dmem (vA m 2256 + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 8) = p :=
    ⟨_, rfl⟩
  rw [hpv] at hFB hpf
  have hrdi' : reg st1.data .rdi = p := hrdi.trans (by rw [← slotP]; exact hpv)
  have hapR : Apart p (8 * TryMap.nT m2 j) (word st.data.dmem (vA m 344)) 48 :=
    TryMap.freshApart hpf hFB.nw hmb.r (by omega) (by decide)
  have hapP : capAt st.data.dmem (vA m 360) ≠ 0 → Apart p (8 * TryMap.nT m2 j) (ptrAt st.data.dmem (vA m 360))
      (capAt st.data.dmem (vA m 360) * 16) := fun h0 => TryMap.freshApart hpf hFB.nw (hmb.p h0) (by omega) (by omega)
  have hapC : c ≠ 0 → Apart p (8 * TryMap.nT m2 j) (word st.data.dmem (vA m 96)) (c * 16) := fun h0 =>
    TryMap.freshApart hpf hFB.nw (hmb.c h0) (by omega) (by omega)
  have hapT : ∀ t < 3, j < t → TryMap.nT m2 t ≠ 0 → Apart p (8 * TryMap.nT m2 j)
      (word st.data.dmem (vA m 2256 + BitVec.ofNat 64 (32 * t) + BitVec.ofNat 64 8)) (8 * TryMap.nT m2 t) :=
    fun t ht hjt hnt => by
      have := hap t ht j hjt (Nat.le_refl _) hnt hn
      rw [hpv] at this
      exact this.symm
  refine fc_call' hfree hpre hX.cb (lim := [(0, 8, 16)]) (by decide) hFB (hf1.mono fun _ h => .inl h) hk1 hdf1 hsp1
    hrdi' hpc fun st2 hpc2 hB2 hcs hfr hs hlv => ?_
  have hf12 : SameOutside st.data.dmem st2.data.dmem (FFr m p (8 * TryMap.nT m2 j)) :=
    (hf1.trans hfr).mono fun q hq => by
      rcases hq with ⟨x, hx, h1, h2⟩ | h | h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        dsimp only at h1 h2
        exact .inr (.inr ⟨by omega_only [h1, g0, g2, g3, hK], h2⟩)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨h.1, by omega⟩)
  have hs12 : ∀ q, ¬InRange p (8 * TryMap.nT m2 j) q → (st.data.dmem.get? q).isSome →
      (st2.data.dmem.get? q).isSome := fun q h1 h2 => hs q h1 (hk1 q h2)
  have hlv1 := fw_lv hpre (lim := [(0, 8, 16)]) (by decide) hf1
  have hlv12 : ∀ q, q ≠ p → live st2.data.dmem q = live st.data.dmem q := fun q hq =>
    (hlv q hq).trans (congrFun hlv1 q)
  refine .done _ ⟨hpc2, hB2, hX.lt, hj3, (hcs .r14 rfl).trans (h14.trans hX.r14), hX.nr, pt, c, m1, d1, m2,
    hG.free hpre hX.cb hFB hapP hapR hf12 hs12 hlv12, hV.free hpre hX.cb hFB hapC hf12 hs12 hlv12,
    (hcs .r15 rfl).trans (h15.trans h15'), hLo, hP, lox_free hpre hX.cb hQ hLK hFB hpf hf12, hQ, hk2,
    (hcs .rbx rfl).trans (hbx.trans hbx'), (hcs .r12 rfl).trans (h12.trans h12'),
    fun t ht hjt => lay_free hpre hX.cb hk2 hFB hf12 hs12 hlv12 ht (hapT t ht hjt) (hlay t ht (by omega)),
    lap_keep hpre hf12 (fun q hq => by have := ffr_out hpre hX.cb hFB.fresh hq; omega) (lap_mono hap (by omega)),
    hmb.keep hpre hf12 fun q hq => by
      have := ffr_out hpre hX.cb hFB.fresh hq
      exact ⟨by omega, by omega⟩⟩

/-- The walk's start at layout `j`: R14 `8 + 32 j`. -/
theorem m1969 {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {j : Nat} {st : MachineState}
    (hX : X1969 k m i d0 j st) :
    Match (Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1974)).toBitVec)
      ((init [3392] [(.r14, .lit (8 + 32 * j)), (.rsp, .ptr 0 16)]).withAlign 0 4) st.data := by
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have h0' : Match (Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1974)).toBitVec)
      (init [3392] [(.r14, .lit (8 + 32 * j)), (.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.r14, hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])

/-- From 1969 at layout 0. -/
theorem s1969_0 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {st : MachineState} (hX : X1969 k m i d0 0 st) :
    Eventually (stepX) (X1974 k m i d0 0) st := by
  obtain ⟨hmR, -⟩ := mapR hpre hX.cb.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1974)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1969_0 st.data := m1969 hpre hX
  ok_split w1969_0_ok with kp0 r140 sp0 mem0 rg0 kp1 r141 di1 sp1 ra1 rg1 ww1
  walk_open hp w1969_0 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · have he := hm1.dmem_eq hwf mem0
    exact .done _ (x1974_skip hX hpc1 (cb_dmem hX.cb he hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16))) he
      ((reg_of hm1 r140).trans hX.r14.symm) (reg_all hm1 kp0 (q := .rbx) (by simp))
      (reg_all hm1 kp0 (q := .r12) (by simp)) (reg_all hm1 kp0 (q := .r15) (by simp)))
  · have h1 : CmpOp.apply .eq .W64 (E.load 0 2256 8) (BitVec.ofNat 64 0) = false := hc1.1
    rw [load_eq (r := 0) rfl hmR (by decide)] at h1
    exact free1969 hfree hpre hX (frR hm1 hwf ww1 (r := 0) rfl (by decide)) (hm1.kept hwf) hm1.df
      ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) ((reg_of hm1 di1).trans (load_eq (r := 0) rfl hmR (by decide)))
      (neW h1) ((reg_of hm1 r141).trans hX.r14.symm) (reg_all hm1 kp1 (q := .rbx) (by simp))
      (reg_all hm1 kp1 (q := .r12) (by simp)) (reg_all hm1 kp1 (q := .r15) (by simp)) hpc1

/-- From 1969 at layout 1. -/
theorem s1969_1 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {st : MachineState} (hX : X1969 k m i d0 1 st) :
    Eventually (stepX) (X1974 k m i d0 1) st := by
  obtain ⟨hmR, -⟩ := mapR hpre hX.cb.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1974)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1969_1 st.data := m1969 hpre hX
  ok_split w1969_1_ok with kp0 r140 sp0 mem0 rg0 kp1 r141 di1 sp1 ra1 rg1 ww1
  walk_open hp w1969_1 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · have he := hm1.dmem_eq hwf mem0
    exact .done _ (x1974_skip hX hpc1 (cb_dmem hX.cb he hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16))) he
      ((reg_of hm1 r140).trans hX.r14.symm) (reg_all hm1 kp0 (q := .rbx) (by simp))
      (reg_all hm1 kp0 (q := .r12) (by simp)) (reg_all hm1 kp0 (q := .r15) (by simp)))
  · have h1 : CmpOp.apply .eq .W64 (E.load 0 2288 8) (BitVec.ofNat 64 0) = false := hc1.1
    rw [load_eq (r := 0) rfl hmR (by decide)] at h1
    exact free1969 hfree hpre hX (frR hm1 hwf ww1 (r := 0) rfl (by decide)) (hm1.kept hwf) hm1.df
      ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) ((reg_of hm1 di1).trans (load_eq (r := 0) rfl hmR (by decide)))
      (neW h1) ((reg_of hm1 r141).trans hX.r14.symm) (reg_all hm1 kp1 (q := .rbx) (by simp))
      (reg_all hm1 kp1 (q := .r12) (by simp)) (reg_all hm1 kp1 (q := .r15) (by simp)) hpc1

/-- From 1969 at layout 2. -/
theorem s1969_2 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {st : MachineState} (hX : X1969 k m i d0 2 st) :
    Eventually (stepX) (X1974 k m i d0 2) st := by
  obtain ⟨hmR, -⟩ := mapR hpre hX.cb.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1974)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1969_2 st.data := m1969 hpre hX
  ok_split w1969_2_ok with kp0 r140 sp0 mem0 rg0 kp1 r141 di1 sp1 ra1 rg1 ww1
  walk_open hp w1969_2 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · have he := hm1.dmem_eq hwf mem0
    exact .done _ (x1974_skip hX hpc1 (cb_dmem hX.cb he hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16))) he
      ((reg_of hm1 r140).trans hX.r14.symm) (reg_all hm1 kp0 (q := .rbx) (by simp))
      (reg_all hm1 kp0 (q := .r12) (by simp)) (reg_all hm1 kp0 (q := .r15) (by simp)))
  · have h1 : CmpOp.apply .eq .W64 (E.load 0 2320 8) (BitVec.ofNat 64 0) = false := hc1.1
    rw [load_eq (r := 0) rfl hmR (by decide)] at h1
    exact free1969 hfree hpre hX (frR hm1 hwf ww1 (r := 0) rfl (by decide)) (hm1.kept hwf) hm1.df
      ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) ((reg_of hm1 di1).trans (load_eq (r := 0) rfl hmR (by decide)))
      (neW h1) ((reg_of hm1 r141).trans hX.r14.symm) (reg_all hm1 kp1 (q := .rbx) (by simp))
      (reg_all hm1 kp1 (q := .r12) (by simp)) (reg_all hm1 kp1 (q := .r15) (by simp)) hpc1

/-- **From 1969**: layout `j`'s offsets freed when it has some, to 1974. -/
theorem s1969 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) : S1969 k := by
  intro m hpre _ i d0 j st _ hX
  have hj := hX.j3
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · exact s1969_0 hp hfree hpre hX
  · exact s1969_1 hp hfree hpre hX
  · exact s1969_2 hp hfree hpre hX

/-- **From 1974**: R14 up 32; to the next layout (1969) or, past the last, BPL one and R14 2 (1980). -/
theorem s1974 {k : Nat} (hp : Placed code k) : S1974 k := by
  intro m hpre _ i d0 j st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1980)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1974c st.data := by
    have h0' : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w1974c_ok with kp0 r140 sp0 mem0 rg0 kp1 bp1 r141 sp1 mem1 rg1
  obtain ⟨pt, c, m1, d1, m2, hG, hV, h15, hLo, hP, hLK, hQ, hk2, hbx, h12, hlay, hap, hmb⟩ := hX.lo
  have hj3 := hX.j3
  have e14 : BinOp.apply .add .W64 (BitVec.ofNat 64 32) (st.data.regs.get64 .r14) =
      BitVec.ofNat 64 (8 + 32 * (j + 1)) := by
    rw [hX.r14, addN, show 32 + (8 + 32 * j) = 8 + 32 * (j + 1) by omega]
  walk_open hp w1974c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- the next layout
    have h : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (st.data.regs.get64 .r14))
        (BitVec.ofNat 64 104))) = true := hc1.1
    rw [Bool.not_eq_true', e14] at h
    have hne := neW h
    have hj2 : j < 2 := by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · decide
      · decide
      · exact absurd rfl hne
    have he := hm1.dmem_eq hwf mem0
    exact .done _ (.inl ⟨hpc1, cb_dmem hX.cb he hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16)), by omega,
      by omega, (reg_of hm1 r140).trans e14, hX.nr, pt, c, m1, d1, m2, by rw [he]; exact hG, by rw [he]; exact hV,
      (reg_all hm1 kp0 (q := .r15) (by simp)).trans h15, hLo, hP, by rw [he]; exact hLK, hQ, hk2,
      (reg_all hm1 kp0 (q := .rbx) (by simp)).trans hbx, (reg_all hm1 kp0 (q := .r12) (by simp)).trans h12,
      fun t ht hjt => by rw [he]; exact hlay t ht (by omega), by rw [he]; exact hap, by rw [he]; exact hmb⟩)
  · -- past the last layout
    have he := hm1.dmem_eq hwf mem1
    refine .done _ (.inr ⟨hpc1, cb_dmem hX.cb he hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 16)), ?_,
      reg_of hm1 r141, hX.nr, pt, c, m1, d1, m2, by rw [he]; exact hG, by rw [he]; exact hV,
      (reg_all hm1 kp1 (q := .r15) (by simp)).trans h15, hLo, hP, by rw [he]; exact hLK, hQ, hk2,
      (reg_all hm1 kp1 (q := .rbx) (by simp)).trans hbx, (reg_all hm1 kp1 (q := .r12) (by simp)).trans h12,
      by rw [he]; exact hmb⟩)
    rw [reg_of hm1 bp1]
    show low .W8 (BinOp.apply .merge .W8 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 1)) = _
    simp only [BinOp.apply]
    rw [Gf2.low8_replaceLow]
    rfl

end

end X86.Pilot.NewCall0CSteps46
