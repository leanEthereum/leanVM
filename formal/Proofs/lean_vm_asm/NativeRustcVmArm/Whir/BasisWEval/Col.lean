module

public import NativeRustcVmArm.Whir.BasisWEval.First

/-! Identify the column placement and spill its cubic scale. -/

namespace NativeRustcVmArm.Whir.BasisWEval

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model LeanVM.Parameters
open NativeRustcVmArm.Ring NativeRustcVm.Whir NativeRustcVm.Layout NativeRustcVm.Ring
open NativeRustcVm.KeccakGkr NativeRustcVmArm.Vm.BasisWEval
open LeanVM.Protocol.Verifier (Placement)
open NativeRustcVm (EWAt)

@[expose] public section

/-- Column claim `i`'s address. -/
def cA (ba : BasisAddrs) (i : Nat) : BitVec 64 := ba.claims + BitVec.ofNat 64 (8 + 904 * i)

/-- The placement entry of column `c`. -/
def pA (ba : BasisAddrs) (c : Nat) : BitVec 64 := ba.layout + BitVec.ofNat 64 (128 + 24 * c)

/-- The state before advancing the column cursor, with the current claim included. -/
structure AtB9 (m : MachineData) (ba : BasisAddrs) (b : BasisW) (v : Vals) (i : Nat)
    (st : MachineData) : Prop where
  keep : Keep m ba st
  acc : Acc ba b (ws v (xpt m) (i + 1)) st
  ilt : i < v.cs.size
  x29 : st.regs.X29.toNat = 904 * (v.cs.size - i)
  x20 : st.regs.X20.toBitVec = ba.claims + BitVec.ofNat 64 (24 + 904 * i)
  x19 : st.regs.X19.toBitVec = addr m 72

/-- The placed column and its scale at `sp + 200`. -/
structure AtB15 (m : MachineData) (ba : BasisAddrs) (b : BasisW) (v : Vals) (i : Nat)
    (p : Placement) (st : MachineData) : Prop where
  keep : Keep m ba st
  ilt : i < v.cs.size
  pl : (v.L.placements[v.cs[i].column]?).getD none = some p
  clt : v.cs[i].column < 210
  x8 : st.regs.X8.toBitVec = pA ba v.cs[i].column
  x19 : st.regs.X19.toBitVec = addr m 72
  x20 : st.regs.X20.toBitVec = ba.claims + BitVec.ofNat 64 (24 + 904 * i)
  x25 : st.regs.X25 = (dot b.scales (ws v (xpt m) i)).c0
  x26 : st.regs.X26 = (dot b.scales (ws v (xpt m) i)).c1
  x27 : st.regs.X27 = (dot b.scales (ws v (xpt m) i)).c2
  x28 : st.regs.X28.toBitVec = ba.scales + BitVec.ofNat 64 (24 * ba.count)
  x29 : st.regs.X29.toNat = 904 * (v.cs.size - i)
  x24 : st.regs.X24.toBitVec = ba.scales + BitVec.ofNat 64 (24 * min ((ws v (xpt m) i).size + 1) ba.count)
  scale : EWAt st.dmem (addr m 200) (sAt b.scales (ws v (xpt m) i).size)

/-- Registers of the column cursor and accumulator. -/
abbrev live : List XReg := [.X19,.X20,.X21,.X22,.X23,.X24,.X25,.X26,.X27,.X28,.X29]

end

public section

variable {m0 : MachineData} {ba : BasisAddrs} {b : BasisW} {v : Vals} [Host] {k : Nat}

omit [Host] in
theorem In.claimIn (h : In m0 ba b v) {i : Nat} (hi : i < v.cs.size) :
    WhirIn m0 (cA ba i) 904 basisWEvalStack := by
  have hle := h.claims.len_le
  unfold claimCap at hle
  exact WhirIn.sub h.claimsIn (by unfold claimsBytes columnClaimBytes columnClaimValueOff pointCap claimCap; omega)

omit [Host] in
theorem In.claimAt (h : In m0 ba b v) {sl : List (Nat × XReg)} {st : MachineData}
    (hf : Fr m0 320 basisWEvalStack sl [] (fun _ ↦ False) st) {i : Nat} (hi : i < v.cs.size) :
    ColumnClaimAt st.dmem (cA ba i) v.cs[i] := (h.claimsAt hf).claims i hi

omit [Host] in
theorem In.placeIn (h : In m0 ba b v) {c : Nat} (hc : c < 210) :
    WhirIn m0 (pA ba c) 24 basisWEvalStack :=
  WhirIn.sub h.layoutIn (by unfold layoutBytes placementBytes columnCountW; omega)

omit [Host] in
theorem cA_16 (ba : BasisAddrs) (i : Nat) :
    ba.claims + BitVec.ofNat 64 (24 + 904 * i) = cA ba i + BitVec.ofNat 64 16 := by
  rw [cA, NativeRustcVm.addr_add_add, show 8 + 904 * i + 16 = 24 + 904 * i by omega]

omit [Host] in
/-- Updating the frame and preserving the traversal registers keeps the loop state. -/
theorem Loop.mono {i : Nat} {s t : MachineData} (h : Loop m0 ba b v i s) (hf : Fr1 m0 t)
    (hr : ∀ r ∈ live, t.regs.getXReg r = s.regs.getXReg r) : Loop m0 ba b v i t where
  keep := ⟨hf, (hr .X21 (by simp)).trans h.keep.x21, (hr .X22 (by simp)).trans h.keep.x22,
    (hr .X23 (by simp)).trans h.keep.x23⟩
  acc := ⟨(hr .X25 (by simp)).trans h.acc.x25, (hr .X26 (by simp)).trans h.acc.x26,
    (hr .X27 (by simp)).trans h.acc.x27, (congrArg UInt64.toBitVec (hr .X24 (by simp))).trans h.acc.x24,
    (congrArg UInt64.toBitVec (hr .X28 (by simp))).trans h.acc.x28⟩
  ilt := h.ilt
  x29 := (congrArg UInt64.toNat (hr .X29 (by simp))).trans h.x29
  x20 := (congrArg UInt64.toBitVec (hr .X20 (by simp))).trans h.x20
  x19 := (congrArg UInt64.toBitVec (hr .X19 (by simp))).trans h.x19

omit [Host] in
private theorem none_step {i : Nat} {st : MachineData} (hl : Loop m0 ba b v i st) (hi : i < v.cs.size)
    (hnone : (v.L.placements[v.cs[i].column]?).getD none = none) : AtB9 m0 ba b v i st := by
  have hw : ws v (xpt m0) (i + 1) = ws v (xpt m0) i := by rw [ws_succ _ _ hi, hnone]
  exact ⟨hl.keep, hw ▸ hl.acc, hl.ilt, hl.x29, hl.x20, hl.x19⟩

private theorem col_scale (hp : Placed code k) (h : In m0 ba b v) {i : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b12Offset)) (hl : Loop m0 ba b v i st.data) (hi : i < v.cs.size)
    (hc : v.cs[i].column < 210) {pl : Placement}
    (hgd : (v.L.placements[v.cs[i].column]?).getD none = some pl)
    (hx8 : st.data.regs.X8.toBitVec = pA ba v.cs[i].column) {G : MachineState → Prop}
    (cont : ∀ s : MachineState, ∀ p, s.pc = Host.addrOf (k + b15Offset) → AtB15 m0 ba b v i p s.data →
      Eventually (step1 Host.exe) G s) : Eventually (step1 Host.exe) G st := by
  let j := (ws v (xpt m0) i).size
  refine hl.keep.fr.regsBlock (inf hp b12_in_code (by native_decide)) run_b12 hpc rfl rfl rfl
    fun s hf _ hm hp1 ↦ ?_
  simp only [PcOk] at hp1
  sym_simp at hp1
  have hr (r : XReg) : s.data.regs.getXReg r = st.data.regs.getXReg r :=
    reg_of hm (v := .reg r) (by cases r <;> rfl) rfl
  have ht : (st.data.regs.X24.toBitVec == st.data.regs.X28.toBitVec) = decide (ba.count ≤ j) := by
    rw [hl.acc.x24, hl.acc.x28]; exact h.scale_beq j
  change s.pc = (if (st.data.regs.X24.toBitVec == st.data.regs.X28.toBitVec) = true then _ else _) at hp1
  rw [ht] at hp1
  have result (t : MachineState) (pc : t.pc = Host.addrOf (k + b15Offset)) (ft : Fr1 m0 t.data)
      (hk : ∀ r, r ≠ .X24 → r ∈ .X8 :: live → t.data.regs.getXReg r = s.data.regs.getXReg r)
      (hptr : t.data.regs.X24.toBitVec = ba.scales + BitVec.ofNat 64 (24 * min (j + 1) ba.count))
      (hval : EWAt t.data.dmem (addr m0 200) (sAt b.scales j)) : Eventually (step1 Host.exe) G t := by
    have g (r : XReg) (h24 : r ≠ .X24) (h : r ∈ .X8 :: live) := (hk r h24 h).trans (hr r)
    exact cont t pl pc ⟨⟨ft, (g .X21 (by native_decide) (by simp [live])).trans hl.keep.x21,
      (g .X22 (by native_decide) (by simp [live])).trans hl.keep.x22,
      (g .X23 (by native_decide) (by simp [live])).trans hl.keep.x23⟩, hi, hgd, hc,
      (congrArg UInt64.toBitVec (g .X8 (by native_decide) (by simp [live]))).trans hx8,
      (congrArg UInt64.toBitVec (g .X19 (by native_decide) (by simp [live]))).trans hl.x19,
      (congrArg UInt64.toBitVec (g .X20 (by native_decide) (by simp [live]))).trans hl.x20,
      (g .X25 (by native_decide) (by simp [live])).trans hl.acc.x25, (g .X26 (by native_decide) (by simp [live])).trans hl.acc.x26,
      (g .X27 (by native_decide) (by simp [live])).trans hl.acc.x27,
      (congrArg UInt64.toBitVec (g .X28 (by native_decide) (by simp [live]))).trans hl.acc.x28,
      (congrArg UInt64.toNat (g .X29 (by native_decide) (by simp [live]))).trans hl.x29, hptr, hval⟩
  by_cases hj : ba.count ≤ j
  · have p14 : s.pc = Host.addrOf (k + b14Offset) :=
      (by simpa only [hj, decide_true, ↓reduceIte] using hp1 : s.pc = Labels.label label_11).trans
        (hp.label label_11_at)
    refine zeroScale hp h b14_in_code (by native_decide) run_b14 p14 hf (by native_decide) (o := 200) hj
      (by native_decide) (by native_decide) (next := .reg .X28) (by unfold ScaleWrites; native_decide)
      fun t ft pc mt hcursor hv ↦ result t pc ft (fun r h24 hr ↦ ?_) ?_ hv
    · exact reg_of mt (v := .reg r) (by cases r <;> first | rfl | contradiction) rfl
    · rw [hcursor, Nat.min_eq_right (by omega)]
      exact (congrArg UInt64.toBitVec (hr .X28)).trans hl.acc.x28
  · have p13 : s.pc = Host.addrOf (k + b13Offset) := by
      simpa only [decide_eq_false hj, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b12_next] using hp1
    have hptr : s.data.regs.X24.toBitVec = ba.scales + BitVec.ofNat 64 (24 * j) := by
      rw [show s.data.regs.X24 = s.data.regs.getXReg .X24 from rfl, hr .X24]
      change st.data.regs.X24.toBitVec = _
      rw [hl.acc.x24, Nat.min_eq_left (by omega)]
    refine takeScale hp h b13_in_code (by native_decide) run_b13 p13 hf (by native_decide) (j := j) (o := 200)
      (by omega) (by native_decide) hptr (by native_decide) (δ := 24) (by unfold ScaleWrites; native_decide)
      fun t ft pc mt hcursor hv ↦ result t (pc.trans (hp.label label_12_at)) ft (fun r h24 hr ↦ ?_) ?_ hv
    · exact reg_of mt (v := .reg r) (by cases r <;> first | rfl | contradiction) rfl
    · rw [Nat.min_eq_left (by omega), Nat.mul_succ]; exact hcursor

/-- From `b11`: the placement entry, then the scale. -/
theorem col_place (hp : Placed code k) (h : In m0 ba b v) {i : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.BasisWEval.b11Offset)) (hl : Loop m0 ba b v i st.data) (hi : i < v.cs.size)
    (hc : v.cs[i].column < 210)
    (hx8 : (st.data.regs.getXReg .X8).toBitVec = BitVec.ofNat 64 v.cs[i].column)
    {R : MachineState → Prop}
    (hb9 : ∀ st' : MachineState, st'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.BasisWEval.b9Offset) → AtB9 m0 ba b v i st'.data →
      Eventually (step1 Host.exe) R st')
    (hb15 : ∀ st' : MachineState, ∀ pl, st'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.BasisWEval.b15Offset) →
      AtB15 m0 ba b v i pl st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hf := hl.keep.fr
  have hpin := h.placeIn hc
  have hidx : v.cs[i].column < v.L.placements.size := by
    rw [h.layout.placements_size]; unfold columnCountW; omega
  have hpw : PlacementWAt st.data.dmem (pA ba v.cs[i].column) v.L.placements[v.cs[i].column] :=
    (h.layoutAt hf).placements _ hidx
  let env := Env.ofMachine st.data [(pA ba v.cs[i].column, 24)]
  have hwf : env.WF := Env.wf_of ⟨mapped_of hf hpin, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env placeS st.data := by
    refine match_ofMachine ⟨rfl, fun h ↦ absurd h (by native_decide), trivial⟩ rfl trivial trivial trivial
      ⟨?_, trivial⟩
    simp only [Sym.eval, BinOp.apply, Sym.ext_W64, Sym.low_W64, Env.ofMachine_regs]
    rw [hx8, show (st.data.regs.getXReg .X23) = st.data.regs.X23 from rfl, hl.keep.x23]
    show _ = pA ba v.cs[i].column + BitVec.ofInt 64 0
    have hc' := hc
    generalize v.cs[i].column = c at hc' ⊢
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, pA, UInt64.toBitVec_ofBitVec,
      show BitVec.ofNat 64 c * 24#64 = BitVec.ofNat 64 (24 * c) by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega,
      BitVec.add_comm (BitVec.ofNat 64 (24 * c)), BitVec.add_assoc, ← BitVec.ofNat_add]
  refine exec_at (inf hp b11_in_code (by simp [b11])) run_b11 hwf hpc hm fun st2 hm2 hpc2 ↦ ?_
  simp only [PcOk] at hpc2
  have hf2 : Fr1 m0 st2.data :=
    Fr.ofBlock hf hm hm2 hwf rfl rfl rfl (fun _ h ↦ absurd h (by simp))
  have hk2 : ∀ r : XReg, r ≠ .X8 → r ≠ .X9 → r ≠ .X10 →
      st2.data.regs.getXReg r = st.data.regs.getXReg r := fun r h8 h9 h10 ↦
    reg_of hm2 (v := .reg r) (by cases r <;> first | rfl | contradiction) rfl
  have hl2 : Loop m0 ba b v i st2.data :=
    hl.mono hf2 fun r hr ↦ hk2 r (by rintro rfl; simp [live] at hr)
      (by rintro rfl; simp [live] at hr) (by rintro rfl; simp [live] at hr)
  sym_simp at hpc2
  have hpw' : PlacementWAt st.data.dmem (env.base 0 + BitVec.ofNat 64 0)
      v.L.placements[v.cs[i].column] := by
    rw [NativeRustcVm.addr_add_zero]; exact hpw
  cases hpl : v.L.placements[v.cs[i].column] with
  | none =>
    rw [hpl] at hpw'
    rw [Ring.load_word (env := env) hpw', show ((0 : UInt64).toBitVec == 0#64) = true from rfl]
      at hpc2
    simp only [↓reduceIte] at hpc2
    rw [hp.label (j := NativeRustcVmArm.Vm.BasisWEval.b9Offset) NativeRustcVmArm.Vm.BasisWEval.label_6_at] at hpc2
    refine hb9 st2 hpc2 (none_step hl2 hi ?_)
    rw [Array.getElem?_eq_getElem hidx, hpl]; rfl
  | some pl =>
    rw [hpl] at hpw'
    obtain ⟨htag, -, -, -, -⟩ := hpw'
    rw [Ring.load_word (env := env) htag, show ((1 : UInt64).toBitVec == 0#64) = false from rfl]
      at hpc2
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc2
    rw [show k + NativeRustcVmArm.Vm.BasisWEval.b11Offset + b11.length = k + NativeRustcVmArm.Vm.BasisWEval.b12Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.BasisWEval.b11_next]] at hpc2
    have hx8' : st2.data.regs.X8.toBitVec = pA ba v.cs[i].column := by
      refine (reg_val hm2 (r := .X8) rfl).trans ?_
      show placeSym.eval env = _
      rw [hm.aliases placeSym 0 0 rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    have hgd : (v.L.placements[v.cs[i].column]?).getD none = some pl := by
      rw [Array.getElem?_eq_getElem hidx, hpl]; rfl
    exact col_scale hp h hpc2 hl2 hi hc hgd hx8' hb15

/-- **Column claim `i`**, from `b10` to `b9` (no placement) or `b15`. -/
theorem col_head (hp : Placed code k) (h : In m0 ba b v) {i : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.BasisWEval.b10Offset)) (hl : Loop m0 ba b v i st.data)
    {R : MachineState → Prop}
    (hb9 : ∀ st' : MachineState, st'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.BasisWEval.b9Offset) → AtB9 m0 ba b v i st'.data →
      Eventually (step1 Host.exe) R st')
    (hb15 : ∀ st' : MachineState, ∀ pl, st'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.BasisWEval.b15Offset) →
      AtB15 m0 ba b v i pl st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hf := hl.keep.fr
  have hi := hl.ilt
  have hcin := h.claimIn hi
  have hca := h.claimAt hf hi
  -- b10
  let env := Env.ofMachine st.data [(cA ba i, 904)]
  have hwf : env.WF :=
    Env.wf_of ⟨mapped_of hf hcin, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env colS st.data :=
    match_ofMachine ⟨rfl, fun h ↦ absurd h (by native_decide), trivial⟩ rfl
      ⟨by show st.data.regs.X20.toBitVec = _; rw [hl.x20, cA_16]; rfl, trivial⟩
      trivial trivial trivial
  refine exec_at (inf hp b10_in_code (by simp [b10])) run_b10 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  simp only [PcOk] at hpc1
  have hf1 : Fr1 m0 st1.data :=
    Fr.ofBlock hf hm hm1 hwf rfl rfl rfl (fun _ h ↦ absurd h (by simp))
  have l0 : env.load 0 0 8 = v.cs[i].column.toUInt64.toBitVec :=
    Ring.load_word (env := env) (r := 0) (off := 0) (by
      show NativeRustcVm.WordAt st.data.dmem (cA ba i + BitVec.ofNat 64 0) _
      rw [NativeRustcVm.addr_add_zero]; exact hca.column)
  have hc64 := hca.column_lt
  have hk1 : ∀ r : XReg, r ≠ .X8 → r ≠ .X20 → st1.data.regs.getXReg r = st.data.regs.getXReg r :=
    fun r h8 h20 ↦ reg_of hm1 (v := .reg r) (by cases r <;> first | rfl | contradiction) rfl
  have hx20 : st1.data.regs.X20 = st.data.regs.X20 := reg_eq <| by
    refine (hm1.regs .X20 _ rfl).trans ?_
    rw [hl.x20, cA_16]; rfl
  sym_simp at hpc1
  rw [l0, toBitVec_ult_ofNat (by native_decide), natCast_toUInt64_toNat hc64] at hpc1
  have hl1 : Loop m0 ba b v i st1.data := hl.mono hf1 fun r hr ↦ by
    by_cases h20 : r = .X20
    · subst r; exact hx20
    · exact hk1 r (by rintro rfl; simp [live] at hr) h20
  have hx8 : (st1.data.regs.getXReg .X8).toBitVec = BitVec.ofNat 64 v.cs[i].column := by
    rw [reg_val hm1 (r := .X8) rfl]
    simp only [Sym.eval]
    rw [l0]; rfl
  by_cases hc : v.cs[i].column < 210
  · simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [show k + NativeRustcVmArm.Vm.BasisWEval.b10Offset + b10.length = k + NativeRustcVmArm.Vm.BasisWEval.b11Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.BasisWEval.b10_next]] at hpc1
    exact col_place hp h hpc1 hl1 hi hc hx8 hb9 hb15
  · simp only [hc, decide_false, Bool.not_false, ↓reduceIte] at hpc1
    rw [hp.label (j := NativeRustcVmArm.Vm.BasisWEval.b9Offset) NativeRustcVmArm.Vm.BasisWEval.label_6_at] at hpc1
    have hnone : (v.L.placements[v.cs[i].column]?).getD none = none := by
      rw [Array.getElem?_eq_none (by rw [h.layout.placements_size]; unfold columnCountW; omega)]
      rfl
    exact hb9 st1 hpc1 (none_step hl1 hi hnone)

end

end NativeRustcVmArm.Whir.BasisWEval
