module

public import NativeRustcVmArm.Sumcheck.InsD.Arith
public import NativeRustcVmArm.Spec.Sumcheck
public import NativeRustcVm.Transcript.InsD
public meta import NativeRustcVmArm.Sumcheck.InsD.Exec

/-! The descending shift and final store of `ins_d` on AArch64. -/

namespace NativeRustcVmArm.Sumcheck.InsD

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TranscriptInsD
open NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Transcript

public section

abbrev ptr (m : MachineData) := m.regs.X0.toBitVec

/-- The scan and shift preserve the array arguments, the reciprocal, and the return address. -/
structure Cm (m d : MachineData) : Prop where
  saved : Saved m d
  same : NativeRustcVm.SameOutside m.dmem d.dmem (NativeRustcVm.InRange (ptr m) 1808)
  x0 : d.regs.X0 = m.regs.X0
  x1 : d.regs.X1 = m.regs.X1
  x2 : d.regs.X2 = m.regs.X2
  x8 : d.regs.X8.toBitVec = BitVec.ofNat 64 magic
  lr : d.regs.X30 = m.regs.X30

abbrev Goal [Host] (ps : List UInt64) (m : MachineData) (st : MachineState) :=
  st.pc = retOf m ∧ InsDPost ps m st.data

section
variable [Labels] {ps : List UInt64} {m : MachineData}
omit [Labels] in
private theorem chunkWF (h : InsDPre ps m) {d : MachineData} (hc : Cm m d) {o n : Nat}
    (hle : o + n ≤ 1808) (hn : 0 < n) :
    (Env.ofMachine d [(off (ptr m) o, n)]).WF := by
  have hw : (ptr m).toNat + 1808 ≤ 2 ^ 64 := h.2.2.2.2.2
  have ho : (off (ptr m) o).toNat = (ptr m).toNat + o := toNat_off (by omega)
  have hm : Mapped m.dmem (off (ptr m) o) n := fun i hi ↦ by
    rw [show off (ptr m) o + BitVec.ofNat 64 i = ptr m + BitVec.ofNat 64 (o + i) from off_add _ _ _]
    have hcap : queryCap = 226 := rfl
    exact h.2.2.2.2.1 (o + i) (by omega)
  exact Env.wf_of ⟨⟨Mapped.keeps hm hc.saved.2.2,
    by show (off (ptr m) o).toNat + n ≤ 2 ^ 64; omega⟩, trivial⟩ (List.pairwise_singleton _ _)

omit [Labels] in
private theorem shifted_bound {j i : Nat} {w : UInt64} (h : shifted ps j i = some w) :
    i ≤ ps.length := by
  unfold shifted at h
  split at h <;> have := (List.getElem?_eq_some_iff.mp h).1 <;> omega

private theorem keepOnChunk {d d' : MachineData} {S : SState} {o n lo hi : Nat}
    (hwf : (Env.ofMachine d [(off (ptr m) o, n)]).WF)
    (hm : Match (Env.ofMachine d [(off (ptr m) o, n)]) S d') (hle : o + n ≤ 1808)
    (hhi : hi ≤ n) (hw : ∀ w ∈ S.mem, w.r = 0 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi) :
    NativeRustcVm.SameOutside d.dmem d'.dmem
      (fun p ↦ Touch (ptr m) 1808 (fun j ↦ o + lo ≤ j ∧ j < o + hi) p ∨ False) := by
  intro p hp
  apply sameOutside_touch hwf hm (r := 0) rfl hhi hw p
  rintro (⟨j, hj, ⟨hj₁, hj₂⟩, rfl⟩ | hfalse)
  · apply hp
    exact Or.inl ⟨o + j, by omega, ⟨by omega, by omega⟩, off_off _ _ _⟩
  · exact hfalse

end

variable {ps : List UInt64} {m : MachineData}
variable [Host] {c : Nat}

/-- The stores have moved every word strictly above `i`. Write `x` into the hole and return. -/
theorem finishInsert (hp : Placed code c) (h : InsDPre ps m) {st : MachineState} {i : Nat}
    (hpc : st.pc = Host.addrOf (c + b10Offset)) (hc : Cm m st.data)
    (hi : i ≤ ps.length) (h9 : st.data.regs.X9.toBitVec = BitVec.ofNat 64 i)
    (ha : ArrAt st.data.dmem (ptr m) (shifted ps i))
    (he : insD ps m.regs.X2 = ps.take i ++ m.regs.X2 :: ps.drop i) :
    Eventually (step1 Host.exe) (Goal ps m) st := by
  have hn : ps.length < 226 := h.2.2.1
  have hnw : (ptr m).toNat + 1808 ≤ 2 ^ 64 := h.2.2.2.2.2
  have hwf := chunkWF h hc (o := 8 * i) (n := 8) (by omega) (by native_decide)
  let env := Env.ofMachine st.data [(off (ptr m) (8 * i), 8)]
  have hA := endAddr_eval (env := env) (p := ptr m) (i := i) hc.x8 (by omega)
    (congrArg UInt64.toBitVec hc.x0) h9
  rw [off_zero] at hA
  have hm : Match env endS st.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl trivial trivial trivial
      ⟨hA, trivial⟩
  refine exec_at (infix_of b10_in_code (by simp [b10]) hp) exit_b10 hwf hpc hm fun st' hm' hpc' ↦ ?_
  obtain ⟨hw, hmem, hkeep, h0, hlr⟩ := ok_b10
  have hchunk : 8 * i + 8 ≤ 1808 := by omega
  have hs := keepOnChunk (m := m) (o := 8 * i) (n := 8) hwf hm'
    (lo := 0) (hi := 8) hchunk le_rfl hmem
  have hb : env.regions[0]? = some (off (ptr m) (8 * i), 8) := rfl
  have hx := wordAt_write hm' (o := 0) hb (by native_decide)
    (fun j hj ↦ by rw [Nat.zero_add]; exact hw j hj)
  rw [off_zero] at hx
  change NativeRustcVm.WordAt st'.data.dmem (off (ptr m) (8 * i)) st.data.regs.X2 at hx
  rw [hc.x2] at hx
  have ha' : ArrAt st'.data.dmem (ptr m) (Function.update (shifted ps i) i (some m.regs.X2)) := by
    intro j w hj
    by_cases hji : j = i
    · subst j; rw [Function.update_self] at hj; cases hj; exact hx
    · rw [Function.update_of_ne hji] at hj
      have hb := shifted_bound hj
      exact wordAt_keep hnw (fun _ hf ↦ hf.elim) hs (by omega)
        (fun k hk ⟨hlo, hhi⟩ ↦ by omega) (ha _ _ hj)
  rw [shifted_final ps hi m.regs.X2, ← he] at ha'
  have hret : st'.data.regs.X30 = st.data.regs.X30 :=
    Match.reg_eq hm hm' (r := .X30) rfl hlr
  have hsave := Match.saved hm hm' hwf rfl hkeep
  refine .done _ ⟨?_, ?_, ha'.wordsAt, ?_, ?_⟩
  · simp only [PcOk] at hpc'
    rw [hpc', retOf, retOf, hret, hc.lr]
  · have hlen : m.regs.X1.toBitVec = BitVec.ofNat 64 ps.length := by
      rw [h.2.1, ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]; rfl
    have hv := hm'.regs .X0 _ h0
    change st'.data.regs.X0.toBitVec = BinOp.apply .add .W64 st.data.regs.X1.toBitVec 1 at hv
    rw [hc.x1, hlen, show BinOp.apply .add .W64 (BitVec.ofNat 64 ps.length) 1 =
      BitVec.ofNat 64 (ps.length + 1) by simp [BinOp.apply, BitVec.ofNat_add]] at hv
    rw [← UInt64.toNat_toBitVec, hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), he]
    simp [Nat.min_eq_left hi]; omega
  · intro p hp'
    rw [hs p fun ht ↦ hp' (ht.elim (inRange_of_touch hnw) False.elim)]
    exact hc.same p hp'
  · exact ⟨fun r hr ↦ (hsave.1 r hr).trans (hc.saved.1 r hr),
      hsave.2.1.trans hc.saved.2.1, fun p hb ↦ hsave.2.2 p (hc.saved.2.2 p hb)⟩

omit [Host] in
private theorem saved_trans {d d' : MachineData} (h : Saved m d) (h' : Saved d d') :
    Saved m d' :=
  ⟨fun r hr ↦ (h'.1 r hr).trans (h.1 r hr), h'.2.1.trans h.2.1,
    fun p hp ↦ h'.2.2 p (h.2.2 p hp)⟩

omit [Host] in
private theorem regWF (d : MachineData) : (Env.ofMachine d []).WF :=
  Env.wf_of trivial List.Pairwise.nil

omit [Host] in
private theorem regMatch [Labels] (d : MachineData) : Match (Env.ofMachine d []) regS d :=
  match_ofMachine trivial rfl trivial trivial trivial trivial

private theorem nextPc {st : MachineState} {o n o' : Nat} (h : o + n = o')
    (hpc : st.pc = Host.addrOf (c + o + n)) : st.pc = Host.addrOf (c + o') := by
  rw [hpc, Nat.add_assoc, h]

omit [Host] in
private theorem symKeep [Labels] {d d' : MachineData} {env : Env} {S S' : SState}
    (hm : Match env S d) (hm' : Match env S' d') {rs : List XReg}
    (hS : ∀ r ∈ allXRegs, S.reg r = some (.reg r))
    (hS' : ∀ r ∈ allXRegs, rs.contains r = false → S'.reg r = S.reg r) :
    ∀ r, rs.contains r = false → d'.regs.getXReg r = d.regs.getXReg r := by
  intro r hr
  have all := mem_allXRegs r
  exact Match.reg_eq hm hm' (hS r all) ((hS' r all hr).trans (hS r all))

omit [Host] in
private theorem noWrite [Labels] {d d' : MachineData} {R : List (BitVec 64 × Nat)}
    {S S' : SState} {rs : List XReg} (hc : Cm m d)
    (hwf : (Env.ofMachine d R).WF) (hm : Match (Env.ofMachine d R) S d)
    (hm' : Match (Env.ofMachine d R) S' d')
    (hS : ∀ r ∈ allXRegs, S.reg r = some (.reg r)) (hok : RegsOk S S' rs)
    (h0 : rs.contains .X0 = false) (h1 : rs.contains .X1 = false)
    (h2 : rs.contains .X2 = false) (h8 : rs.contains .X8 = false)
    (hlr : rs.contains .X30 = false) :
    Cm m d' ∧ d'.dmem = d.dmem ∧
      ∀ r, rs.contains r = false → d'.regs.getXReg r = d.regs.getXReg r := by
  obtain ⟨hmem, hs, hk⟩ := hok
  have hd := hm'.dmem_eq hwf hmem
  have hR := symKeep hm hm' hS hk
  exact ⟨⟨saved_trans hc.saved (Match.saved hm hm' hwf rfl hs),
    fun p hp ↦ by rw [hd]; exact hc.same p hp,
    (hR _ h0).trans hc.x0, (hR _ h1).trans hc.x1, (hR _ h2).trans hc.x2,
    (congrArg UInt64.toBitVec (hR _ h8)).trans hc.x8, (hR _ hlr).trans hc.lr⟩, hd, hR⟩

omit [Host] in
private theorem regS_regs : ∀ r ∈ allXRegs, regS.reg r = some (.reg r) := by native_decide
omit [Host] in
private theorem scanS_regs : ∀ r ∈ allXRegs, scanS.reg r = some (.reg r) := by native_decide
omit [Host] in
private theorem shiftS_regs : ∀ r ∈ allXRegs, shiftS.reg r = some (.reg r) := by native_decide

omit [Host] in
private theorem lenBits (h : InsDPre ps m) : m.regs.X1.toBitVec = BitVec.ofNat 64 ps.length := by
  rw [h.2.1, ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]; rfl

omit [Host] in
private theorem wordLT (x y : UInt64) :
    CmpOp.apply .ult .W64 x.toBitVec y.toBitVec = decide (x < y) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, UInt64.toNat_toBitVec, UInt64.lt_iff_toNat_lt]

omit [Host] in
private theorem wordEQ (x y : UInt64) :
    CmpOp.apply .eq .W64 x.toBitVec y.toBitVec = decide (x = y) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, UInt64.toBitVec_inj]

omit [Host] in
private theorem natLT {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy]

omit [Host] in
private theorem natEQ {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x = y) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at ht
  · rintro rfl; rfl

omit [Host] in
private theorem bitsSub {x y : Nat} (h : y ≤ x) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  apply (BitVec.sub_eq_iff_eq_add).2
  rw [← BitVec.ofNat_add, Nat.sub_add_cancel h]

omit [Host] in
private theorem bitsDelta {j T : Nat} (hj : j ≤ T) (hT : T < 226) :
    BitVec.ofNat 64 j - BitVec.ofNat 64 T = BitVec.ofNat 64 (2 ^ 64 - (T - j)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : T < 2 ^ 64)]
  congr 1
  omega

private structure Shift (i j : Nat) (d : MachineData) : Prop where
  cm : Cm m d
  hj : i < j
  top : j ≤ ps.length
  x9 : d.regs.X9.toBitVec = BitVec.ofNat 64 i
  x10 : d.regs.X10.toBitVec = BitVec.ofNat 64 ps.length
  x11 : d.regs.X11.toBitVec = BitVec.ofNat 64 j - BitVec.ofNat 64 ps.length
  x12 : d.regs.X12.toBitVec = off (ptr m) (8 * j)
  x13 : d.regs.X13.toBitVec = off (ptr m) (8 * (ps.length - 1))
  x14 : d.regs.X14.toBitVec = BitVec.ofNat 64 (j - 1)
  x16 : d.regs.X16.toBitVec = BitVec.ofNat 64 j
  arr : ArrAt d.dmem (ptr m) (shifted ps j)

private theorem shiftLoop (hp : Placed code c) (h : InsDPre ps m) {st : MachineState} {i j : Nat}
    (hpc : st.pc = Host.addrOf (c + b9Offset)) (L : Shift (ps := ps) (m := m) i j st.data)
    (he : insD ps m.regs.X2 = ps.take i ++ m.regs.X2 :: ps.drop i) :
    Eventually (step1 Host.exe) (Goal ps m) st := by
  have hT : ps.length < 226 := h.2.2.1
  have hj := L.hj
  have htop := L.top
  have hnw : (ptr m).toNat + 1808 ≤ 2 ^ 64 := h.2.2.2.2.2
  let o := 8 * (j - 1)
  have ho : o + 16 ≤ 1808 := by dsimp [o]; omega
  let env := Env.ofMachine st.data [(off (ptr m) o, 16)]
  have hwf : env.WF := chunkWF h L.cm ho (by native_decide)
  have hAL := loadAddr_eval (env := env) (T := ps.length) (j := j) (p := ptr m)
    L.cm.x8 (by omega) htop hT L.x13 L.x14 (L.x11.trans (bitsDelta htop hT))
  have hAS := storeAddr_eval (env := env) (j := j) (p := ptr m)
    L.cm.x8 (by omega) (by omega) L.x12 L.x16
  rw [off_zero] at hAL hAS
  have hm : Match env shiftS st.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl trivial trivial trivial ⟨hAL, hAS, trivial⟩
  refine exec_at (infix_of b9_in_code (by simp [b9]) hp) exit_b9 hwf hpc hm fun st' hm' hpc' ↦ ?_
  obtain ⟨hw, hmem, hkeep, h11, h12, h14, h16, hregs⟩ := ok_b9
  have hs := keepOnChunk (m := m) (o := o) (n := 16) hwf hm' (lo := 8) (hi := 16) ho le_rfl hmem
  have hR := symKeep hm hm' shiftS_regs hregs
  have hc' : Cm m st'.data :=
    ⟨saved_trans L.cm.saved (Match.saved hm hm' hwf rfl hkeep),
      fun p hp ↦ by
        rw [hs p fun ht ↦ hp (ht.elim (inRange_of_touch hnw) False.elim)]
        exact L.cm.same p hp,
      (hR .X0 rfl).trans L.cm.x0, (hR .X1 rfl).trans L.cm.x1, (hR .X2 rfl).trans L.cm.x2,
      (congrArg UInt64.toBitVec (hR .X8 rfl)).trans L.cm.x8, (hR .X30 rfl).trans L.cm.lr⟩
  have hix : j - 1 < ps.length := by omega
  have hword : NativeRustcVm.WordAt st.data.dmem (off (ptr m) o) ps[j - 1] := by
    exact L.arr _ _ (by simp [shifted, show j - 1 ≤ j by omega, List.getElem?_eq_getElem hix])
  have hload : env.load 0 0 8 = ps[j - 1].toBitVec := by
    apply load_ofMachine (m := st.data) (rs := [(off (ptr m) o, 16)]) rfl
    rwa [off_zero]
  have hjoff : o + 8 = 8 * j := by dsimp [o]; omega
  have hw' := wordAt_write hm' (r := 0) (o := 8)
    (show env.regions[0]? = some (off (ptr m) o, 16) from rfl) (by native_decide) hw
  change NativeRustcVm.WordAt st'.data.dmem (off (off (ptr m) o) 8)
    (UInt64.ofBitVec (env.load 0 0 8)) at hw'
  rw [off_off, hjoff, hload, UInt64.ofBitVec_toBitVec] at hw'
  have harr : ArrAt st'.data.dmem (ptr m) (shifted ps (j - 1)) := by
    rw [← shifted_one ps (by omega : 1 ≤ j), List.getElem?_eq_getElem hix]
    intro k w hk
    by_cases hkj : k = j
    · subst k
      rw [Function.update_self] at hk
      cases hk
      exact hw'
    · rw [Function.update_of_ne hkj] at hk
      have hb := shifted_bound hk
      exact wordAt_keep hnw (fun _ hf ↦ hf.elim) hs (by omega)
        (fun t ht ⟨hlo, hhi⟩ ↦ by dsimp [o] at hlo hhi; omega) (L.arr _ _ hk)
  have hx9 : st'.data.regs.X9.toBitVec = BitVec.ofNat 64 i :=
    (congrArg UInt64.toBitVec (hR .X9 rfl)).trans L.x9
  have hsub : BitVec.ofNat 64 j - BitVec.ofNat 64 1 = BitVec.ofNat 64 (j - 1) :=
    bitsSub (by omega)
  have hnext : (jNext.eval env) = BitVec.ofNat 64 (j - 1) := by
    change BinOp.apply .add .W64 st.data.regs.X10.toBitVec
      (BinOp.apply .sub .W64 st.data.regs.X11.toBitVec 1) = _
    rw [L.x10, L.x11]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← hsub, BitVec.sub_sub,
      BitVec.add_comm (BitVec.ofNat 64 ps.length) (1 : BitVec 64),
      ← BitVec.sub_sub _ (1 : BitVec 64) (BitVec.ofNat 64 ps.length),
      BitVec.add_comm (BitVec.ofNat 64 ps.length), BitVec.sub_add_cancel]
    rfl
  have h9eval : (Sym.reg .X9).eval env = BitVec.ofNat 64 i := L.x9
  have hltEval := natLT (x := j - 1) (y := i) (by omega) (by omega)
  have heqEval := natEQ (x := j - 1) (y := i) (by omega) (by omega)
  simp only [PcOk, SBool.eval, hnext, h9eval, hltEval, heqEval] at hpc'
  by_cases hn : i < j - 1
  · have hcpc : st'.pc = Host.addrOf (c + b9Offset) := by
      simpa only [show ¬ j - 1 < i by omega, show j - 1 ≠ i by omega, decide_false,
        Bool.not_false, Bool.and_self, ↓reduceIte, hp.label (j := b9Offset) label_9_at] using hpc'
    refine shiftLoop (i := i) (j := j - 1) hp h hcpc ⟨hc', hn, by omega, hx9,
      (congrArg UInt64.toBitVec (hR .X10 rfl)).trans L.x10, ?_, ?_,
      (congrArg UInt64.toBitVec (hR .X13 rfl)).trans L.x13, ?_, ?_, harr⟩ he
    · have h' := hm'.regs .X11 _ h11
      change st'.data.regs.X11.toBitVec = BinOp.apply .sub .W64 st.data.regs.X11.toBitVec 1 at h'
      rw [h', L.x11, ← hsub]
      simp only [BinOp.apply, low_W64, ext_W64]
      change (BitVec.ofNat 64 j - BitVec.ofNat 64 ps.length) - (1 : BitVec 64) =
        (BitVec.ofNat 64 j - (1 : BitVec 64)) - BitVec.ofNat 64 ps.length
      rw [BitVec.sub_sub, BitVec.sub_sub, BitVec.add_comm (BitVec.ofNat 64 ps.length)]
    · have h' := hm'.regs .X12 _ h12
      change st'.data.regs.X12.toBitVec = BinOp.apply .sub .W64 st.data.regs.X12.toBitVec 8 at h'
      rw [h', L.x12, ← hjoff]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← off_off]
      change off (off (ptr m) o) 8 - (8 : BitVec 64) = off (ptr m) o
      exact BitVec.add_sub_cancel _ _
    · have h' := hm'.regs .X14 _ h14
      change st'.data.regs.X14.toBitVec = BinOp.apply .sub .W64 st.data.regs.X14.toBitVec 1 at h'
      rw [h', L.x14]
      simp only [BinOp.apply, low_W64, ext_W64]
      change BitVec.ofNat 64 (j - 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (j - 1 - 1)
      exact bitsSub (by omega)
    · have h' := hm'.regs .X16 _ h16
      change st'.data.regs.X16.toBitVec = BinOp.apply .sub .W64 st.data.regs.X16.toBitVec 1 at h'
      rw [h', L.x16]
      simp only [BinOp.apply, low_W64, ext_W64]
      change BitVec.ofNat 64 j - BitVec.ofNat 64 1 = _
      exact hsub
  · have heq : j - 1 = i := by omega
    have hcpc : st'.pc = Host.addrOf (c + b9Offset + b9.length) := by
      simpa only [heq, Nat.lt_irrefl, decide_false, decide_true, Bool.not_false, Bool.not_true,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte] using hpc'
    exact finishInsert hp h (nextPc b9_next hcpc) hc' (by omega) hx9 (heq ▸ harr) he
termination_by j
decreasing_by omega

/-- Set up the descending shift, or write immediately if the insertion is at the end. -/
private theorem startInsert (hp : Placed code c) (h : InsDPre ps m) {st : MachineState} {i : Nat}
    (hpc : st.pc = Host.addrOf (c + b7Offset)) (hc : Cm m st.data)
    (hi : i ≤ ps.length) (h9 : st.data.regs.X9.toBitVec = BitVec.ofNat 64 i)
    (ha : NativeRustcVm.WordsAt st.data.dmem (ptr m) ps)
    (he : insD ps m.regs.X2 = ps.take i ++ m.regs.X2 :: ps.drop i) :
    Eventually (step1 Host.exe) (Goal ps m) st := by
  have hT : ps.length < 226 := h.2.2.1
  have hlen : st.data.regs.X1.toBitVec = BitVec.ofNat 64 ps.length :=
    (congrArg UInt64.toBitVec hc.x1).trans (lenBits h)
  have hm := regMatch st.data
  have hf := regWF st.data
  refine exec_at (infix_of b7_in_code (by simp [b7]) hp) exit_b7 hf hpc hm fun st' hm' hpc' ↦ ?_
  obtain ⟨hok, h10⟩ := ok_b7
  obtain ⟨hc', hd, hR⟩ := noWrite hc hf hm hm' regS_regs hok rfl rfl rfl rfl rfl
  have hmin : min225.eval (Env.ofMachine st.data []) = BitVec.ofNat 64 ps.length := by
    change (if CmpOp.apply .ult .W64 st.data.regs.X1.toBitVec (BitVec.ofNat 64 225)
      then st.data.regs.X1.toBitVec else BitVec.ofNat 64 225) = _
    rw [hlen]
    have hlt := natLT (x := ps.length) (y := 225) (by omega) (by native_decide)
    by_cases hlt' : ps.length < 225
    · simp [hlt, hlt']
    · have heq : ps.length = 225 := by omega
      rw [heq]
      split <;> rfl
  have h9eval : (Sym.reg .X9).eval (Env.ofMachine st.data []) = BitVec.ofNat 64 i := h9
  have hcLT := natLT (x := ps.length) (y := i) (by omega) (by omega)
  have hcEQ := natEQ (x := ps.length) (y := i) (by omega) (by omega)
  simp only [PcOk, SBool.eval, hmin, h9eval, hcLT, hcEQ, show ¬ ps.length < i by omega,
    decide_false, Bool.false_or] at hpc'
  have hx9 : st'.data.regs.X9.toBitVec = BitVec.ofNat 64 i :=
    (congrArg UInt64.toBitVec (hR .X9 rfl)).trans h9
  have harr : ArrAt st'.data.dmem (ptr m) (shifted ps ps.length) := by
    rw [hd, shifted_top]
    exact ArrAt.of_wordsAt ha
  by_cases heq : ps.length = i
  · have hcpc : st'.pc = Host.addrOf (c + b10Offset) := by
      simpa only [heq, decide_true, ↓reduceIte, hp.label (j := b10Offset) label_10_at] using hpc'
    exact finishInsert hp h hcpc hc' hi hx9 (heq ▸ harr) he
  · have hiT : i < ps.length := by omega
    have hcpc : st'.pc = Host.addrOf (c + b7Offset + b7.length) := by
      simpa only [heq, decide_false, Bool.false_eq_true, ↓reduceIte] using hpc'
    have hx10 : st'.data.regs.X10.toBitVec = BitVec.ofNat 64 ps.length :=
      (hm'.regs .X10 _ h10).trans hmin
    have hm'0 := regMatch st'.data
    have hf' := regWF st'.data
    refine exec_at (infix_of b8_in_code (by simp [b8]) hp) exit_b8 hf'
      (nextPc b7_next hcpc) hm'0 fun st'' hm'' hpc'' ↦ ?_
    obtain ⟨hok8, h11, h12, h13, h14, -, h16⟩ := ok_b8
    obtain ⟨hc'', hd', hR'⟩ := noWrite hc' hf' hm'0 hm'' regS_regs hok8 rfl rfl rfl rfl rfl
    have hl := (congrArg UInt64.toBitVec (hR' .X10 rfl)).trans hx10
    have hi' := (congrArg UInt64.toBitVec (hR' .X9 rfl)).trans hx9
    have hshift : UnOp.apply (.shift .LSL 3) .W64 st'.data.regs.X10.toBitVec =
        BitVec.ofNat 64 (8 * ps.length) := by
      rw [hx10]
      apply BitVec.eq_of_toNat_eq
      simp only [UnOp.apply, shiftW, low_W64, ext_W64, BitVec.toNat_shiftLeft,
        Nat.shiftLeft_eq, BitVec.toNat_ofNat]
      omega
    have hx12 : Sym.eval (Env.ofMachine st'.data [])
        (.bin .add .W64 (.reg .X0) (.un (.shift .LSL 3) .W64 (.reg .X10))) =
        off (ptr m) (8 * ps.length) := by
      change BinOp.apply .add .W64 st'.data.regs.X0.toBitVec
        (UnOp.apply (.shift .LSL 3) .W64 st'.data.regs.X10.toBitVec) = _
      rw [hshift, hc'.x0]
      simp only [BinOp.apply, low_W64, ext_W64, off]
    have ho : off (ptr m) (8 * ps.length) = off (off (ptr m) (8 * (ps.length - 1))) 8 := by
      rw [off_off, show 8 * (ps.length - 1) + 8 = 8 * ps.length by omega]
    simp only [PcOk] at hpc''
    refine shiftLoop (i := i) (j := ps.length) hp h (nextPc b8_next hpc'')
      ⟨hc'', hiT, le_rfl, hi', hl, ?_, ?_, ?_,
      ?_, ?_, by rw [hd']; exact harr⟩ he
    · exact (hm''.regs .X11 _ h11).trans (BitVec.sub_self _).symm
    · exact (hm''.regs .X12 _ h12).trans hx12
    · have hh := hm''.regs .X13 _ h13
      change st''.data.regs.X13.toBitVec = BinOp.apply .sub .W64 _ 8 at hh
      rw [hh, hx12, ho]
      simp only [BinOp.apply, low_W64, ext_W64]
      change off (off (ptr m) (8 * (ps.length - 1))) 8 - (8 : BitVec 64) = _
      exact BitVec.add_sub_cancel _ _
    · have hh := hm''.regs .X14 _ h14
      change st''.data.regs.X14.toBitVec = BinOp.apply .sub .W64 st'.data.regs.X10.toBitVec 1 at hh
      rw [hh, hx10]
      simp only [BinOp.apply, low_W64, ext_W64]
      change BitVec.ofNat 64 ps.length - BitVec.ofNat 64 1 = BitVec.ofNat 64 (ps.length - 1)
      exact bitsSub (by omega)
    · exact (hm''.regs .X16 _ h16).trans hx10

/-- Duplicate positions leave the array unchanged. -/
private theorem duplicate (hp : Placed code c) (h : InsDPre ps m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c + b6Offset)) (hc : Cm m st.data)
    (ha : NativeRustcVm.WordsAt st.data.dmem (ptr m) ps) (he : insD ps m.regs.X2 = ps) :
    Eventually (step1 Host.exe) (Goal ps m) st := by
  have hf := regWF st.data
  have hm := regMatch st.data
  refine exec_at (infix_of b6_in_code (by simp [b6]) hp) exit_b6 hf hpc hm fun st' hm' hpc' ↦ ?_
  obtain ⟨⟨hmem, hkeep, hk⟩, h0⟩ := ok_b6
  have hd := hm'.dmem_eq hf hmem
  have hr := symKeep hm hm' regS_regs hk
  have hret : st'.data.regs.X30 = m.regs.X30 := (hr .X30 rfl).trans hc.lr
  have h0' : st'.data.regs.X0.toBitVec = st.data.regs.X1.toBitVec := hm'.regs .X0 _ h0
  refine .done _ ⟨?_, ?_, ?_, ?_, saved_trans hc.saved (Match.saved hm hm' hf rfl hkeep)⟩
  · simp only [PcOk] at hpc'
    rw [hpc', retOf, retOf, hret]
  · rw [← UInt64.toNat_toBitVec, h0', hc.x1, UInt64.toNat_toBitVec, ← h.2.1, he]
  · rw [hd, he]; exact ha
  · intro p hp'
    rw [hd]; exact hc.same p hp'

private theorem scan (hp : Placed code c) (h : InsDPre ps m) {st : MachineState} {i : Nat}
    (hpc : st.pc = Host.addrOf (c + b2Offset)) (hc : Cm m st.data)
    (hi : i < ps.length) (h9 : st.data.regs.X9.toBitVec = BitVec.ofNat 64 i)
    (ha : NativeRustcVm.WordsAt st.data.dmem (ptr m) ps)
    (hlt : ∀ k < i, ∀ w, ps[k]? = some w → w < m.regs.X2) :
    Eventually (step1 Host.exe) (Goal ps m) st := by
  have hT : ps.length < 226 := h.2.2.1
  let env := Env.ofMachine st.data [(off (ptr m) (8 * i), 8)]
  have hwf : env.WF := chunkWF h hc (o := 8 * i) (n := 8) (by omega) (by native_decide)
  have hA := scanAddr_eval (env := env) (p := ptr m) (j := i) hc.x8 (by omega)
    (congrArg UInt64.toBitVec hc.x0) h9
  have hm : Match env scanS st.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl trivial trivial trivial ⟨hA, trivial⟩
  have hload : env.load 0 0 8 = ps[i].toBitVec := by
    apply load_ofMachine (m := st.data) (rs := [(off (ptr m) (8 * i), 8)]) rfl
    rw [off_zero]
    exact wordsAt_iff.mp ha i hi
  have hX : (Sym.reg .X2).eval env = m.regs.X2.toBitVec := congrArg UInt64.toBitVec hc.x2
  change (Sym.load 0 0 8).eval env = ps[i].toBitVec at hload
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) exit_b2 hwf hpc hm fun st' hm' hpc' ↦ ?_
  obtain ⟨hc', hd, hR⟩ := noWrite hc hwf hm hm' scanS_regs ok_b2 rfl rfl rfl rfl rfl
  simp only [PcOk, SBool.eval, hload, hX, wordLT] at hpc'
  by_cases hw : ps[i] < m.regs.X2
  · have hpc3 : st'.pc = Host.addrOf (c + b2Offset + b2.length) := by
      simpa only [hw, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hpc'
    have hf' := regWF st'.data
    have hr' := regMatch st'.data
    have h9' : st'.data.regs.X9.toBitVec = BitVec.ofNat 64 i :=
      (congrArg UInt64.toBitVec (hR .X9 rfl)).trans h9
    refine exec_at (infix_of b3_in_code (by simp [b3]) hp) exit_b3 hf'
      (nextPc b2_next hpc3) hr' fun st'' hm'' hpc'' ↦ ?_
    obtain ⟨hok3, h9s⟩ := ok_b3
    obtain ⟨hc'', hd', -⟩ := noWrite hc' hf' hr' hm'' regS_regs hok3 rfl rfl rfl rfl rfl
    have hn' : st'.data.regs.X1.toBitVec = BitVec.ofNat 64 ps.length :=
      (congrArg UInt64.toBitVec hc'.x1).trans (lenBits h)
    have hinc : BinOp.apply .add .W64 st'.data.regs.X9.toBitVec (BitVec.ofNat 64 1) =
        BitVec.ofNat 64 (i + 1) := by rw [h9']; simp [BinOp.apply, BitVec.ofNat_add]
    have h9'' : st''.data.regs.X9.toBitVec = BitVec.ofNat 64 (i + 1) :=
      (hm''.regs .X9 _ h9s).trans hinc
    have hslt : ∀ k < i + 1, ∀ w, ps[k]? = some w → w < m.regs.X2 := by
      intro k hk w he
      by_cases hki : k = i
      · subst k
        rw [List.getElem?_eq_getElem hi] at he
        cases he
        exact hw
      · exact hlt k (by omega) w he
    have ha'' : NativeRustcVm.WordsAt st''.data.dmem (ptr m) ps := by rw [hd', hd]; exact ha
    simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs,
      show (st'.data.regs.getXReg .X1).toBitVec = _ from hn',
      show BinOp.apply .add .W64 (st'.data.regs.getXReg .X9).toBitVec _ = _ from hinc,
      natEQ (x := ps.length) (y := i + 1) (by omega) (by omega)] at hpc''
    by_cases heq : ps.length = i + 1
    · have hpc4 : st''.pc = Host.addrOf (c + b3Offset + b3.length) := by
        simpa only [heq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hpc''
      have he : insD ps m.regs.X2 = ps.take ps.length ++ m.regs.X2 :: ps.drop ps.length := by
        have hnone := List.getElem?_eq_none (l := ps) (i := ps.length) le_rfl
        have eq := insD_of_scan (l := ps) (k := ps.length) (x := m.regs.X2) le_rfl
          (heq ▸ hslt) (fun w hh ↦ by rw [hnone] at hh; cases hh)
        simpa only [hnone, reduceCtorEq, ↓reduceIte] using eq
      have hf'' := regWF st''.data
      have hr'' := regMatch st''.data
      refine exec_at (infix_of b4_in_code (by simp [b4]) hp) exit_b4 hf''
        (nextPc b3_next hpc4) hr'' fun st''' hm''' hpc''' ↦ ?_
      obtain ⟨hok4, h9s4⟩ := ok_b4
      obtain ⟨hc''', hd'', -⟩ := noWrite hc'' hf'' hr'' hm''' regS_regs hok4 rfl rfl rfl rfl rfl
      have h9''' : st'''.data.regs.X9.toBitVec = BitVec.ofNat 64 ps.length :=
        (hm'''.regs .X9 _ h9s4).trans ((congrArg UInt64.toBitVec hc''.x1).trans (lenBits h))
      simp only [PcOk, hp.label (j := b10Offset) label_10_at] at hpc'''
      exact finishInsert hp h hpc''' hc''' le_rfl h9'''
        (by rw [hd'', shifted_top]; exact ArrAt.of_wordsAt ha'') he
    · have hpc2 : st''.pc = Host.addrOf (c + b2Offset) := by
        simpa only [heq, decide_false, Bool.not_false, ↓reduceIte,
          hp.label (j := b2Offset) label_2_at] using hpc''
      exact scan hp h hpc2 hc'' (by omega) h9'' ha'' hslt
  · have hpc5 : st'.pc = Host.addrOf (c + b5Offset) := by
      simpa only [hw, decide_false, Bool.not_false, ↓reduceIte,
        hp.label (j := b5Offset) label_5_at] using hpc'
    refine exec_at (infix_of b5_in_code (by simp [b5]) hp) exit_b5 hwf hpc5 hm'
      fun st'' hm'' hpc'' ↦ ?_
    obtain ⟨hc'', hd'', hR''⟩ := noWrite hc hwf hm hm'' scanS_regs ok_b5 rfl rfl rfl rfl rfl
    have hx9 : st''.data.regs.X9.toBitVec = BitVec.ofNat 64 i :=
      (congrArg UInt64.toBitVec (hR'' .X9 rfl)).trans h9
    have ha'' : NativeRustcVm.WordsAt st''.data.dmem (ptr m) ps := by rw [hd'']; exact ha
    have hes := insD_of_scan (x := m.regs.X2) (le_of_lt hi) hlt (fun w he ↦ by
      rw [List.getElem?_eq_getElem hi] at he
      cases he
      exact hw)
    simp only [PcOk, SBool.eval, hload, hX, wordEQ] at hpc''
    by_cases heq : ps[i] = m.regs.X2
    · have hpc6 : st''.pc = Host.addrOf (c + b5Offset + b5.length) := by
        simpa only [heq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hpc''
      have he : insD ps m.regs.X2 = ps := by
        simpa only [List.getElem?_eq_getElem hi, heq, ↓reduceIte] using hes
      exact duplicate hp h (nextPc b5_next hpc6) hc'' ha'' he
    · have hpc7 : st''.pc = Host.addrOf (c + b7Offset) := by
        simpa only [heq, decide_false, Bool.not_false, ↓reduceIte,
          hp.label (j := b7Offset) label_7_at] using hpc''
      have he : insD ps m.regs.X2 = ps.take i ++ m.regs.X2 :: ps.drop i := by
        simpa only [List.getElem?_eq_getElem hi, Option.some.injEq, heq, ↓reduceIte] using hes
      exact startInsert hp h hpc7 hc'' (le_of_lt hi) hx9 ha'' he
termination_by ps.length - i
decreasing_by omega

/-- `ins_d` inserts one position into the array unless its first non-smaller entry equals it. -/
theorem insD_spec (hp : Placed code c) (ps : List UInt64) :
    Spec (Labels.label entryLabel) (InsDPre ps) (InsDPost ps) := by
  intro m h
  have hf := regWF m
  have hm := regMatch m
  have hpc : (⟨m, Labels.label entryLabel⟩ : MachineState).pc = Host.addrOf (c + b0Offset) :=
    hp.label entry_at
  refine exec_at (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hf hpc hm fun st hm' hpc' ↦ ?_
  obtain ⟨⟨hmem, hkeep, hk⟩, hx8, hx9⟩ := ok_b0
  have hd := hm'.dmem_eq hf hmem
  have hr := symKeep hm hm' regS_regs hk
  have hc : Cm m st.data := ⟨Match.saved hm hm' hf rfl hkeep, fun p _ ↦ by rw [hd]; rfl,
    hr .X0 rfl, hr .X1 rfl, hr .X2 rfl, hm'.regs .X8 _ hx8, hr .X30 rfl⟩
  have h9 : st.data.regs.X9.toBitVec = BitVec.ofNat 64 0 := hm'.regs .X9 _ hx9
  have ha : NativeRustcVm.WordsAt st.data.dmem (ptr m) ps := by rw [hd]; exact h.2.2.2.1
  have hT : ps.length < 226 := h.2.2.1
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs,
    show (m.regs.getXReg .X1).toBitVec = _ from lenBits h,
    natEQ (x := ps.length) (y := 0) (by omega) (by native_decide)] at hpc'
  by_cases hn : ps.length = 0
  · have hpc7 : st.pc = Host.addrOf (c + b7Offset) := by
      simpa only [hn, decide_true, ↓reduceIte, hp.label (j := b7Offset) label_7_at] using hpc'
    have he : insD ps m.regs.X2 = ps.take 0 ++ m.regs.X2 :: ps.drop 0 := by
      rw [List.length_eq_zero_iff.mp hn]
      rfl
    exact startInsert hp h hpc7 hc (by omega) h9 ha he
  · have hpc1 : st.pc = Host.addrOf (c + b0Offset + b0.length) := by
      simpa only [hn, decide_false, Bool.false_eq_true, ↓reduceIte] using hpc'
    have hf' := regWF st.data
    have hr' := regMatch st.data
    refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hf'
      (nextPc b0_next hpc1) hr' fun st' hm'' hpc'' ↦ ?_
    obtain ⟨hok, -⟩ := ok_b1
    obtain ⟨hc', hd', hR⟩ := noWrite hc hf' hr' hm'' regS_regs hok rfl rfl rfl rfl rfl
    simp only [PcOk] at hpc''
    exact scan hp h (nextPc b1_next hpc'') hc' (by omega)
      ((congrArg UInt64.toBitVec (hR .X9 rfl)).trans h9) (by rw [hd']; exact ha)
      (fun k hk ↦ by omega)

end

end NativeRustcVmArm.Sumcheck.InsD
