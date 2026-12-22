module

public import NativeRustcVmArm.Whir.BasisWEval.Defs
public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.KeccakGkr.Common

/-! Read-only inputs, cubic scales, and calls that use disjoint scratch slots. -/

namespace NativeRustcVmArm.Whir.BasisWEval

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model LeanVM.Parameters
open NativeRustcVmArm.Ring NativeRustcVm.Whir NativeRustcVm.Layout NativeRustcVm.Ring
open NativeRustcVm.KeccakGkr NativeRustcVmArm.Vm.BasisWEval
open LeanVM.Protocol.Verifier (qkeccak Placement)
open NativeRustcVm (EWAt WordAt addr_add_add)

@[expose] public section

/-- Registers unchanged by the evaluator after its entry. -/
structure Keep (m0 : MachineData) (ba : BasisAddrs) (st : MachineData) : Prop where
  fr : Fr1 m0 st
  x21 : st.regs.X21 = m0.regs.X2
  x22 : st.regs.X22 = m0.regs.X1
  x23 : st.regs.X23 = UInt64.ofBitVec ba.layout

/-- The running cubic sum in X25–X27 and the current scales interval. -/
structure Acc (ba : BasisAddrs) (b : BasisW) (W : Array EW) (st : MachineData) : Prop where
  x25 : st.regs.X25 = (dot b.scales W).c0
  x26 : st.regs.X26 = (dot b.scales W).c1
  x27 : st.regs.X27 = (dot b.scales W).c2
  x24 : st.regs.X24.toBitVec = ba.scales + BitVec.ofNat 64 (24 * min W.size ba.count)
  x28 : st.regs.X28.toBitVec = ba.scales + BitVec.ofNat 64 (24 * ba.count)

/-- Loop head: the current claim and the remaining number of column-claim bytes. -/
structure Loop (m0 : MachineData) (ba : BasisAddrs) (b : BasisW) (v : Vals) (i : Nat)
    (st : MachineData) : Prop where
  keep : Keep m0 ba st
  acc : Acc ba b (ws v (xpt m0) i) st
  ilt : i < v.cs.size
  x29 : st.regs.X29.toNat = 904 * (v.cs.size - i)
  x20 : st.regs.X20.toBitVec = ba.claims + BitVec.ofNat 64 (24 + 904 * i)
  x19 : st.regs.X19.toBitVec = base m0 320 + BitVec.ofNat 64 72

/-- The loop finished at the exact byte count. -/
structure End (m0 : MachineData) (ba : BasisAddrs) (b : BasisW) (v : Vals) (st : MachineData) : Prop where
  keep : Keep m0 ba st
  acc : Acc ba b (ws v (xpt m0) v.cs.size) st

end

public section

theorem _root_.NativeRustcVmArm.Ring.Fr.addSlot {m0 st : MachineData} {F N : Nat}
    {sl : List (Nat × XReg)} {keep : List XReg} {outs : BitVec 64 → Prop}
    (h : Fr m0 F N sl keep outs st) {o : Nat} {r : XReg}
    (hw : NativeRustcVm.WordAt st.dmem (base m0 F + BitVec.ofNat 64 o) (m0.regs.getXReg r)) :
    Fr m0 F N ((o, r) :: sl) keep outs st where
  sp := h.sp
  keep := h.keep
  slots p hp := by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hw
    · exact h.slots p hp
  same := h.same
  kept := h.kept

/-! ## The weights -/

theorem dot_single (sc : Array EW) (w : EW) : dot sc #[w] = EW.mul (sAt sc 0) w := by
  rw [show #[w] = (#[] : Array EW).push w from rfl, dot_push, dot_empty]
  exact ew_zero_add _

theorem ws_size (v : Vals) (x : Array EW) (i : Nat) :
    (ws v x i).size = 1 + (colWs v.L x v.cs i).length := by
  simp [ws, Nat.add_comm]

theorem ws_succ (v : Vals) (x : Array EW) {i : Nat} (hi : i < v.cs.size) :
    ws v x (i + 1) = match (v.L.placements[v.cs[i].column]?).getD none with
      | none => ws v x i
      | some pl => (ws v x i).push (eqEval (stackPoint pl v.cs[i].point v.L.stackLog) x) := by
  unfold ws
  rw [colWs_succ _ _ _ hi]
  cases (v.L.placements[v.cs[i].column]?).getD none <;> simp

theorem ws_zero (v : Vals) (x : Array EW) : ws v x 0 = #[ringW v x] := by
  simp [ws, colWs_zero]

theorem placement_lt {d : Mem 64} {a : BitVec 64} {L : LayoutW} (h : LayoutWAt d a L) (c : Nat) :
    (L.placement c).variableCount < 2 ^ 64 ∧ (L.placement c).index < 2 ^ 64 := by
  unfold LayoutW.placement
  cases hc : L.placements[c]? with
  | none => exact ⟨by decide, by decide⟩
  | some o =>
    cases o with
    | none => exact ⟨by decide, by decide⟩
    | some p =>
      obtain ⟨hc', he⟩ := Array.getElem?_eq_some_iff.mp hc
      have := h.placements c hc'
      rw [he] at this
      exact ⟨this.2.1, this.2.2.1⟩

theorem placementArg_eq {m : MachineData} {p : Placement} (hp : p.variableCount < 2 ^ 64 ∧
    p.index < 2 ^ 64) (h1 : m.regs.X1 = p.variableCount.toUInt64)
    (h2 : m.regs.X2 = p.index.toUInt64) : placementArg m = p := by
  unfold placementArg
  rw [h1, h2, natCast_toUInt64_toNat hp.1, natCast_toUInt64_toNat hp.2]

/-! ## Scales -/

private theorem scale_beq {s : BitVec 64} {c j : Nat} (hnw : NativeRustcVm.NoWrap s (24 * c)) :
    ((s + BitVec.ofNat 64 (24 * min j c)) == (s + BitVec.ofNat 64 (24 * c))) =
      decide (c ≤ j) := by
  rw [bv_beq_toNat]
  unfold NativeRustcVm.NoWrap at hnw
  have e1 := NativeRustcVm.toNat_add_ofNat_le (a := s) (i := 24 * min j c) (by omega)
  have e2 := NativeRustcVm.toNat_add_ofNat_le (a := s) (i := 24 * c) (by omega)
  by_cases hc : c ≤ j
  · simp only [hc, decide_true, decide_eq_true_eq]
    rw [Nat.min_eq_right hc]
  · simp only [hc, decide_false, decide_eq_false_iff_not]
    omega

variable {m0 : MachineData} {ba : BasisAddrs} {b : BasisW} {v : Vals}

/-- The scales' pointer against their end: equal once `j` scales are taken. -/
theorem In.scale_beq (h : In m0 ba b v) (j : Nat) :
    ((ba.scales + BitVec.ofNat 64 (24 * min j ba.count)) ==
      (ba.scales + BitVec.ofNat 64 (24 * ba.count))) = decide (ba.count ≤ j) :=
  BasisWEval.scale_beq h.scales.1.2

theorem sAt_ge {sc : Array EW} {j : Nat} (hj : sc.size ≤ j) : sAt sc j = 0 := by
  rw [sAt, Array.getElem?_eq_none hj]; rfl

theorem sAt_lt {sc : Array EW} {j : Nat} (hj : j < sc.size) : sAt sc j = sc[j] := by
  rw [sAt, Array.getElem?_eq_getElem hj, Option.getD_some]


theorem inf [Host] {k : Nat} (hp : Placed code k) {b : List Directive} {j : Nat}
    (hb : b.IsInfixAt code j) (hne : b ≠ []) : b.IsInfixAt Host.prog (k + j) :=
  hb.trans hp.1 hne

variable {m0 : MachineData} {ba : BasisAddrs} {b : BasisW} {v : Vals}

/-- Word `i` of the `BasisW` in a state of the frame. -/
theorem In.word (h : In m0 ba b v) {F : Nat} {sl : List (Nat × XReg)} {st : MachineData}
    (hf : Fr m0 F basisWEvalStack sl [] (fun _ ↦ False) st) (i : Nat) (hi : i < 7) :
    NativeRustcVm.WordAt st.dmem (m0.regs.X1.toBitVec + BitVec.ofNat 64 (8 * i))
      ([UInt64.ofBitVec ba.scales, ba.count.toUInt64, UInt64.ofBitVec ba.layout,
        UInt64.ofBitVec ba.ring, UInt64.ofBitVec ba.keccak, UInt64.ofBitVec ba.claims,
        UInt64.ofBitVec ba.ood][i]'(by simpa using hi)) :=
  (h.wordsAt hf).getElem (by simpa using hi)

/-- The scales in a state of the frame. -/
theorem In.scalesAt (h : In m0 ba b v) {F : Nat} {sl : List (Nat × XReg)} {st : MachineData}
    (hf : Fr m0 F basisWEvalStack sl [] (fun _ ↦ False) st) :
    NativeRustcVm.EWsAt st.dmem ba.scales b.scales.toList :=
  NativeRustcVm.Tables.EWsAt.of_same h.pre.2.1.scales (same_of h.hN hf h.scales)
    (by rw [Array.length_toList, h.pre.2.1.scales_size])

theorem count_lt (h : In m0 ba b v) : ba.count < 2 ^ 64 := h.pre.2.1.count_lt

section
variable {sl : List (Nat × XReg)} {st : MachineData}

/-- Scale `j` at its full three-limb stride. -/
theorem In.scaleAt (h : In m0 ba b v) (hf : Fr m0 320 basisWEvalStack sl [] (fun _ ↦ False) st)
    {j : Nat} (hj : j < ba.count) :
    EWAt st.dmem (ba.scales + BitVec.ofNat 64 (24 * j)) (sAt b.scales j) := by
  have hsz := h.pre.2.1.scales_size
  have hj' : j < b.scales.toList.length := by simp; omega
  rw [sAt_lt (by omega)]
  exact (h.scalesAt hf).getElem hj'

/-- Scale `j`'s 24 bytes are inside the scale slice. -/
theorem In.scaleIn (h : In m0 ba b v) {j : Nat} (hj : j < ba.count) :
    WhirIn m0 (ba.scales + BitVec.ofNat 64 (24 * j)) 24 basisWEvalStack :=
  WhirIn.sub h.scales (by omega)

/-- An input: readable, apart from a callee's stack. -/
theorem In.argOk (h : In m0 ba b v) (hf : Fr m0 320 basisWEvalStack sl [] (fun _ ↦ False) st)
    {a : BitVec 64} {n : Nat} (ha : WhirIn m0 a n basisWEvalStack) {N' : Nat}
    (hle : 320 + N' ≤ basisWEvalStack) : Readable st a n ∧ OffStack st a n N' :=
  ⟨mapped_of hf ha, hf.apart h.hN ha.2 hle⟩

/-- A scratch subregion, mapped and above the callee's stack. -/
theorem frame_arg (h : In m0 ba b v) (hf : Fr m0 320 basisWEvalStack sl [] (fun _ ↦ False) st)
    {N' o n : Nat} (ho : o + n ≤ 320) (hle : 320 + N' ≤ basisWEvalStack) :
    Readable st (base m0 320 + BitVec.ofNat 64 o) n ∧
      OffStack st (base m0 320 + BitVec.ofNat 64 o) n N' := by
  have hN := h.hN
  obtain ⟨hmap, hnw⟩ := frame_of h hf
  have e1 := base_toNat (m0 := m0) (F := 320) (by omega)
  have := m0.regs.SP.toNat_lt
  refine ⟨⟨fun i hi ↦ by rw [NativeRustcVm.addr_add_add]; exact hmap _ (by omega),
    NativeRustcVm.NoWrap.sub hnw (by omega)⟩, ?_⟩
  unfold OffStack Apart
  rw [stackBelow_eq hf.sp (by omega), base_toNat (by omega),
    NativeRustcVm.toNat_add_ofNat (by omega), e1]
  omega

/-- The elements of an input read as at the entry. -/
theorem slice_of (h : In m0 ba b v) (hf : Fr m0 320 basisWEvalStack sl [] (fun _ ↦ False) st)
    {a : BitVec 64} {n N : Nat} (ha : WhirIn m0 a N basisWEvalStack) (hn : 24 * n ≤ N) :
    NativeRustcVm.ewsOf st.dmem a n = NativeRustcVm.ewsOf m0.dmem a n :=
  NativeRustcVm.ewsOf_congr fun i hi ↦ same_of h.hN hf ha i (by omega)

/-- The point, as at the entry. -/
theorem In.xpt_eq (h : In m0 ba b v) (hf : Fr m0 320 basisWEvalStack sl [] (fun _ ↦ False) st)
    {a n : UInt64} (ha : a = m0.regs.X2) (hn : n = m0.regs.X3) : slice st a n = xpt m0 := by
  subst ha hn
  unfold slice xpt slice
  rw [slice_of h hf h.point le_rfl]

theorem WhirIn.mono {m : MachineData} {a : BitVec 64} {N n S : Nat} (h : WhirIn m a N S)
    (hle : n ≤ N) : WhirIn m a n S :=
  ⟨⟨NativeRustcVm.Mapped.mono h.1.1 hle, NativeRustcVm.NoWrap.mono h.1.2 hle⟩,
    NativeRustcVm.Apart.mono h.2 (Nat.le_refl _) (by omega) (Nat.le_refl _) (Nat.le_refl _)⟩

/-- A count below its cap, as the executor compares it. -/
theorem count_ult {n N : Nat} (h : n ≤ N) (hN : N + 1 < 2 ^ 64) :
    (n.toUInt64.toBitVec).ult (BitVec.ofNat 64 (N + 1)) = true := by
  rw [toBitVec_ult_ofNat hN, natCast_toUInt64_toNat (by omega)]
  simp
  omega

/-- The frame's environment for `frameS`. -/
theorem frame_env [Kraken.Labels] (h : In m0 ba b v)
    (hf : Fr m0 320 basisWEvalStack sl [] (fun _ ↦ False) st) :
    (Env.ofMachine st [(base m0 320, 320)]).WF ∧
      Match (Env.ofMachine st [(base m0 320, 320)]) frameS st := by
  obtain ⟨hmap, hnw⟩ := frame_of h hf
  refine ⟨Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _),
    match_ofMachine ⟨rfl, fun _ ↦ Ring.frame_aligned h.stackOk stack_le.2.2.2.2.2 rfl, trivial⟩
      (by rw [hf.sp]; simp [Sym.eval]) trivial trivial trivial trivial⟩

end

variable [Host] {k : Nat}

/-- Execute a block writing only unslotted frame bytes in the indicated interval. -/
theorem body {sl : List (Nat × XReg)} {st : MachineState} {rs : List (BitVec 64 × Nat)}
    {ds : List Directive} {i lo n : Nat} {S T : SState} {x : Exit} {R : MachineState → Prop}
    (hp : Placed code k) (hin : ds.IsInfixAt code i) (hne : ds ≠ []) (hx : exec ds S = some (T, x))
    (hpc : st.pc = Host.addrOf (k + i)) (h : In m0 ba b v)
    (hf : Fr m0 320 basisWEvalStack sl [] (fun _ ↦ False) st.data)
    (hsl : ∀ p ∈ sl, p.1 + 8 ≤ 320)
    (hwf : (Env.ofMachine st.data ((base m0 320, 320) :: rs)).WF)
    (hm : Match (Env.ofMachine st.data ((base m0 320, 320) :: rs)) S st.data)
    (hsp : T.sp = S.sp) (hbound : lo + n ≤ 320) (hw : frameWrites T 320 sl [] = true)
    (hw' : ∀ w ∈ T.mem, w.r = 0 ∧ lo ≤ w.off ∧ w.off + w.n ≤ lo + n)
    (cont : ∀ s, Fr m0 320 basisWEvalStack sl [] (fun _ ↦ False) s.data →
      Match (Env.ofMachine st.data ((base m0 320, 320) :: rs)) T s.data →
      PcOk (Env.ofMachine st.data ((base m0 320, 320) :: rs)) x (Host.addrOf (k + i + ds.length)) s →
      SameOutside st.data.dmem s.data.dmem (InRange (base m0 320 + BitVec.ofNat 64 lo) n) →
      Eventually (step1 Host.exe) R s) : Eventually (step1 Host.exe) R st := by
  refine exec_at (inf hp hin hne) hx hwf hpc hm fun s ms ps ↦ cont s
    (Fr.ofBlockW hf hm ms hwf rfl hsp (fun _ h ↦ False.elim (List.not_mem_nil h)) rfl
      stack_le.2.2.2.2.2 h.hN hsl (writeOk_of ms hw (fun _ h ↦ False.elim (List.not_mem_nil h)))) ms ps ?_
  intro p hnot
  refine ms.get?_mem0 hwf fun hw ↦ ?_
  obtain ⟨w, hw, a, sz, ha, hlo, hhi⟩ := hw
  obtain ⟨hr, hlo', hhi'⟩ := hw' w hw
  rw [hr] at ha
  cases ha
  apply hnot
  have hs : (base m0 320).toNat = m0.regs.SP.toNat - 320 :=
    base_toNat (by have := h.hN; have := stack_le; omega)
  have := m0.regs.SP.toNat_lt
  have ha : (base m0 320 + BitVec.ofNat 64 lo).toNat = (base m0 320).toNat + lo :=
    NativeRustcVm.toNat_add_ofNat (by omega)
  rw [Sym.inRange_iff (by rw [ha]; omega), ha]
  omega

omit [Host] in
/-- A previously written extension element survives disjoint frame writes. -/
theorem scratch_keep {m s t : MachineData} {o lo n : Nat} {a : EW}
    (hS : 320 ≤ m.regs.SP.toNat) (ho : o + 24 ≤ 320) (hn : lo + n ≤ 320)
    (ha : o + 24 ≤ lo ∨ lo + n ≤ o) (he : EWAt s.dmem (base m 320 + BitVec.ofNat 64 o) a)
    (hs : SameOutside s.dmem t.dmem (InRange (base m 320 + BitVec.ofNat 64 lo) n)) :
    EWAt t.dmem (base m 320 + BitVec.ofNat 64 o) a := by
  have h := base_noWrap hS
  refine NativeRustcVm.BytesAt.of_sameOutside_apart he hs ?_ ?_ (NativeRustcVm.NoWrap.sub h hn)
  · simp only [NativeRustcVm.length_ewBytes]
    exact NativeRustcVm.apart_of_le h ho hn ha
  · simpa only [NativeRustcVm.length_ewBytes] using NativeRustcVm.NoWrap.sub h ho

omit [Host] in
/-- A scratch element survives a call into disjoint bytes of this frame and below SP. -/
theorem call_keep {m s t : MachineData} {S o lo n : Nat} {a : EW}
    (hN : 320 + S ≤ m.regs.SP.toNat) (hsp : s.regs.SP.toBitVec = base m 320)
    (ho : o + 24 ≤ 320) (hn : lo + n ≤ 320) (ha : o + 24 ≤ lo ∨ lo + n ≤ o)
    (he : EWAt s.dmem (base m 320 + BitVec.ofNat 64 o) a)
    (hs : SameOutside s.dmem t.dmem (fun p ↦
      InRange (base m 320 + BitVec.ofNat 64 lo) n p ∨ InRange (stackBelow s S) S p)) :
    EWAt t.dmem (base m 320 + BitVec.ofNat 64 o) a := by
  have hw := base_noWrap (m0 := m) (F := 320) (by omega)
  have hap := NativeRustcVm.apart_of_le hw ho hn ha
  have hno : NativeRustcVm.NoWrap (base m 320 + BitVec.ofNat 64 o) 24 :=
    NativeRustcVm.NoWrap.sub hw ho
  refine NativeRustcVm.BytesAt.of_sameOutside he hs fun i hi h ↦ ?_
  simp only [NativeRustcVm.length_ewBytes] at hi
  rcases h with h | h
  · exact hap.not_inRange_add hno (NativeRustcVm.NoWrap.sub hw hn) hi h
  · rw [stackBelow_eq hsp hN] at h
    have hb := base_toNat (m0 := m) (F := 320 + S) hN
    have he := base_toNat (m0 := m) (F := 320) (by omega)
    have hp : (base m 320 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (base m 320).toNat + (o + i) := by
      rw [addr_add_add, NativeRustcVm.toNat_add_ofNat (by have := m.regs.SP.toNat_lt; omega)]
    rw [Sym.inRange_iff (NativeRustcVm.NoWrap.mono (base_noWrap hN) (by omega : S ≤ 320 + S)),
      hb, hp, he] at h
    omega

/-- Call `EW::mul` with three 24-byte slots in the caller's frame. -/
theorem mul_call (h : In m0 ba b v) {sl : List (Nat × XReg)} {s : MachineState}
    {o l r : Nat} {next : Int64} {R : MachineState → Prop} {a b' : EW}
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hf : Fr m0 320 basisWEvalStack sl [] (fun _ ↦ False) s.data)
    (hpc : s.pc = Kraken.Labels.label! NativeRustcVmArm.Vm.EWMul.entryLabel ∧ retOf s.data = next)
    (ho : o + 24 ≤ 320) (hl : l + 24 ≤ 320) (hr : r + 24 ≤ 320)
    (hsl : ∀ p ∈ sl, p.1 + 8 ≤ 320 ∧ (p.1 + 8 ≤ o ∨ o + 24 ≤ p.1))
    (h0 : s.data.regs.X0.toBitVec = base m0 320 + BitVec.ofNat 64 o)
    (h1 : s.data.regs.X1.toBitVec = base m0 320 + BitVec.ofNat 64 l)
    (h2 : s.data.regs.X2.toBitVec = base m0 320 + BitVec.ofNat 64 r)
    (ha : EWAt s.data.dmem (base m0 320 + BitVec.ofNat 64 l) a)
    (hb : EWAt s.data.dmem (base m0 320 + BitVec.ofNat 64 r) b')
    (cont : ∀ t, Fr m0 320 basisWEvalStack sl [] (fun _ ↦ False) t →
      EWAt t.dmem (base m0 320 + BitVec.ofNat 64 o) (a * b') →
      (∀ r, calleeSaved r = true → t.regs.getXReg r = s.data.regs.getXReg r) →
      SameOutside s.data.dmem t.dmem (fun p ↦
        InRange (base m0 320 + BitVec.ofNat 64 o) 24 p ∨ InRange (stackBelow s.data ewMulStack) ewMulStack p) →
      Eventually (step1 Host.exe) R ⟨t, next⟩) : Eventually (step1 Host.exe) R s := by
  have hw := stack_le.1
  have hpre : EWMulPre s.data := by
    refine ⟨hf.stackOk h.stackOk rfl hw, ?_⟩
    rw [h0, h1, h2]
    obtain ⟨ha, ha'⟩ := frame_arg h hf ho hw
    obtain ⟨hb, hb'⟩ := frame_arg h hf hl hw
    obtain ⟨hc, hc'⟩ := frame_arg h hf hr hw
    exact ⟨ha, ha', hb, hb', hc, hc'⟩
  refine Fr.leafIn hf h.hN hw ho (fun _ h ↦ False.elim (List.not_mem_nil h)) hsl (fun _ h ↦ h.elim)
    hmul hpc hpre (fun _ hq ↦ ⟨?_, hq.2.2⟩) fun t hft hq hk ↦ ?_
  · exact NativeRustcVm.SameOutside.mono hq.2.1 fun p hp ↦ by
      rw [h0] at hp; exact hp.elim (fun h ↦ .inr (.inl h)) Or.inl
  · obtain ⟨he, hc, -⟩ := hq
    rw [h0] at he hc
    exact cont t hft (he a b' (by rwa [h1]) (by rwa [h2])) hk hc

end

end NativeRustcVmArm.Whir.BasisWEval
