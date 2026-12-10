module

public import NativeRustcVmArm.Field.EqKernelScaled.Basic
public import NativeRustcVmArm.Field.Norm

/-!
# `eq_kernel_scaled` on AArch64: a level's pairs

rustc unrolled the levels past the eighth; each has its own copy of the pair loop, with its own
registers: `P` the low entry's address plus 8, `Q` the high entry's, `C` the pairs left. `pairs`:
for any copy whose head (`ldp x1, x2, [P, #-8]`, `bl Scaled::mul`) and tail (the stores, `P`, `Q`
on, `C` down, `b.ne` back) do what `hdOk`, `tlOk` check, the loop over `N` pairs from `out`
(`O`) writes `out[N + j] = r·K[j]` and `out[j] = K[j] + r·K[j]`, keeping SP, the other
callee-saved registers and every byte outside `out`'s `2N` entries (`PInv`, `PDone`).
-/

namespace NativeRustcVmArm.Field.EqKernelScaled

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVm (ewsOf ewOf EWsAt EWAt WordAt)

@[expose] public section

/-- The loop's fixed data: `out` (`O`), the `Scaled` (`S`), the frame (`F`), the pair count `N`,
the low half's map `f` and the high's `g`, the kernel `K`. -/
structure LoopCtx where
  O : BitVec 64
  S : BitVec 64
  F : BitVec 64
  N : Nat
  r : EW
  K : List EW

/-- The low half's map. -/
abbrev LoopCtx.f (c : LoopCtx) : EW → EW := fL c.r
/-- The high half's map. -/
abbrev LoopCtx.g (c : LoopCtx) : EW → EW := (Scaled.fill c.r).mul

/-- **At a pair's head**, `j` pairs done, against the loop's start `s0`. -/
structure PInv (c : LoopCtx) (s0 : MachineData) (P Q C : XReg) (j : Nat) (s : MachineData) :
    Prop where
  jlt : j < c.N
  sp : s.regs.SP = s0.regs.SP
  regs : ∀ r, calleeSaved r = true → r ≠ P → r ≠ Q → r ≠ C → s.regs.getXReg r = s0.regs.getXReg r
  same : ∀ p, ¬InRange c.O (32 * c.N) p → s.dmem.get? p = s0.dmem.get? p
  kept : Kept s0.dmem s.dmem
  rP : (s.regs.getXReg P).toBitVec = c.O + BitVec.ofNat 64 (16 * j + 8)
  rQ : (s.regs.getXReg Q).toBitVec = c.O + BitVec.ofNat 64 (16 * (c.N + j) + 8)
  rC : (s.regs.getXReg C).toBitVec = BitVec.ofNat 64 (c.N - j)
  low : EWsAt s.dmem c.O (halfF c.f c.K j)
  high : EWsAt s.dmem (c.O + BitVec.ofNat 64 (16 * c.N)) ((c.K.take j).map c.g)

/-- **The pairs done.** -/
structure PDone (c : LoopCtx) (s0 : MachineData) (P Q C : XReg) (s : MachineData) : Prop where
  sp : s.regs.SP = s0.regs.SP
  regs : ∀ r, calleeSaved r = true → r ≠ P → r ≠ Q → r ≠ C → s.regs.getXReg r = s0.regs.getXReg r
  same : ∀ p, ¬InRange c.O (32 * c.N) p → s.dmem.get? p = s0.dmem.get? p
  kept : Kept s0.dmem s.dmem
  low : EWsAt s.dmem c.O (c.K.map c.f)
  high : EWsAt s.dmem (c.O + BitVec.ofNat 64 (16 * c.N)) (c.K.map c.g)

/-- The loop's numbers and the start's memory. -/
structure LoopOk (c : LoopCtx) (s0 : MachineData) : Prop where
  len : c.K.length = c.N
  pos : 0 < c.N
  small : c.N < 2 ^ 58
  ow : c.O.toNat + 32 * c.N ≤ 2 ^ 64
  fw : c.F.toNat + 112 ≤ 2 ^ 64
  fal : c.F.toNat % 16 = 0
  sw : c.S.toNat + 22528 ≤ 2 ^ 64
  oF : c.O.toNat + 32 * c.N ≤ c.F.toNat ∨ c.F.toNat + 112 ≤ c.O.toNat
  oS : c.O.toNat + 32 * c.N ≤ c.S.toNat ∨ c.S.toNat + 22528 ≤ c.O.toNat
  sp : s0.regs.SP.toBitVec = c.F
  mO : Mapped s0.dmem c.O (32 * c.N)
  mF : Mapped s0.dmem c.F 112
  mS : Mapped s0.dmem c.S 22528
  x20 : s0.regs.X20.toBitVec = c.S
  scl : NativeRustcVm.Field.ScaledAt s0.dmem c.S (Scaled.fill c.r)

end

public section

/-- **Two stored words** are an element. -/
theorem ewAt_of_writes [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r sz : Nat} {b : BitVec 64} (hb : env.regions[r]? = some (b, sz)) (hle : 16 ≤ sz)
    {v0 v1 : Sym} (h0 : ∀ i < 8, findWrite r (0 + i) S.mem = some (v0, i))
    (h1 : ∀ i < 8, findWrite r (8 + i) S.mem = some (v1, i)) :
    EWAt m.dmem b ⟨UInt64.ofBitVec (v0.eval env), UInt64.ofBitVec (v1.eval env)⟩ := by
  have a0 := hm.bytesAt_write hb (by omega) h0
  have a1 := hm.bytesAt_write hb (by omega) h1
  rw [show v0.eval env = (UInt64.ofBitVec (v0.eval env)).toBitVec from rfl, byteOf_wordBytes,
    add_ofNat_zero] at a0
  rw [show v1.eval env = (UInt64.ofBitVec (v1.eval env)).toBitVec from rfl, byteOf_wordBytes] at a1
  exact NativeRustcVm.ewAt_iff.mpr ⟨a0, a1⟩

theorem tlOk_spec {P Q C : XReg} {S : SState} (h : tlOk P Q C S = true) :
    S.sp = .ptr 0 0 ∧ S.reg P = some (.ptr 1 24) ∧ S.reg Q = some (.ptr 2 24) ∧
      S.reg C = some (.bin .sub .W64 (.reg C) (.lit 1)) ∧
      (∀ r ∈ calleeRegs, r = P ∨ r = Q ∨ r = C ∨ S.reg r = some (.reg r)) ∧
      (∀ w ∈ S.mem, (w.r = 1 ∨ w.r = 2) ∧ w.off + w.n ≤ 16) ∧
      (∀ i < 8, findWrite 2 (0 + i) S.mem = some (.reg .X0, i)) ∧
      (∀ i < 8, findWrite 2 (8 + i) S.mem = some (.reg .X1, i)) ∧
      (∀ i < 8, findWrite 1 (0 + i) S.mem = some (.bin .eor .W64 (.load 1 0 8) (.reg .X0), i)) ∧
      (∀ i < 8, findWrite 1 (8 + i) S.mem = some (.bin .eor .W64 (.load 1 8 8) (.reg .X1), i)) := by
  simp only [tlOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨hsp, hP⟩, hQ⟩, hC⟩, hr⟩, hw⟩, hf⟩ := h
  refine ⟨hsp, hP, hQ, hC, fun r hr' ↦ ?_, fun w hw' ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_,
    fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rcases hr r hr' with ((h | h) | h) | h
    · exact .inl (XReg.eq_of_beq h)
    · exact .inr (.inl (XReg.eq_of_beq h))
    · exact .inr (.inr (.inl (XReg.eq_of_beq h)))
    · exact .inr (.inr (.inr h))
  · have := hw w hw'
    omega
  · rw [Nat.zero_add]; exact (hf i hi).1.1.1
  · exact (hf i hi).1.1.2
  · rw [Nat.zero_add]; exact (hf i hi).1.2
  · exact (hf i hi).2

theorem hdOk_spec {P : XReg} {S : SState} (hP : P ∈ calleeRegs) (h : hdOk P S = true) :
    S.reg .X0 = some (.reg .X20) ∧ S.reg .X1 = some (.load 1 0 8) ∧
      S.reg .X2 = some (.load 1 8 8) ∧ S.mem = [] ∧ S.sp = .ptr 0 0 ∧
      S.reg P = some (.ptr 1 8) ∧ ∀ r ∈ calleeRegs, r ≠ P → S.reg r = some (.reg r) := by
  simp only [hdOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, hm⟩, hsp⟩, hr⟩ := h
  refine ⟨h0, h1, h2, hm, hsp, ?_, fun r hr' hne ↦ ?_⟩
  · have := hr P hP
    have hb : (P == P) = true := by cases P <;> rfl
    simp only [hb, ↓reduceIte] at this
    exact beq_iff_eq.mp this
  · have := hr r hr'
    have hb : (r == P) = false := Bool.eq_false_iff.mpr fun h ↦ hne (XReg.eq_of_beq h)
    simp only [hb, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at this
    exact this

end

public section
variable [Host]

omit [Host] in
theorem callee_of_mem {r : XReg} (h : r ∈ calleeRegs) : calleeSaved r = true := by
  cases r <;> simp_all [calleeSaved, calleeRegs]

omit [Host] in
theorem not_inRange_of_toNat {a p : BitVec 64} {n : Nat} (ha : a.toNat + n ≤ 2 ^ 64)
    (h : p.toNat < a.toNat ∨ a.toNat + n ≤ p.toNat) : ¬InRange a n p := by
  rw [Sym.inRange_iff ha]; omega

/-- **A pair**: from its head, `out[N + j] = r·K[j]`, `out[j] = K[j] + r·K[j]`; back at the head
or the pairs done. -/
theorem pair_step {P Q C : XReg} {hd tl : List Directive} {kh : Nat} {lm lb : Label}
    {S1 S2 : SState} (hP : P ∈ calleeRegs) (hQ : Q ∈ calleeRegs) (hC : C ∈ calleeRegs)
    (hPQ : P ≠ Q) (hPC : P ≠ C) (hP20 : P ≠ .X20) (hQ20 : Q ≠ .X20)
    (hC20 : C ≠ .X20)
    (hhd : hd.IsInfixAt Host.prog kh) (htl : tl.IsInfixAt Host.prog (kh + hd.length))
    (hlb : Labels.label lb = Host.addrOf kh)
    (hmul : Spec (Labels.label lm) ScaledMulPre ScaledMulPost)
    (hhx : exec hd (hdS P) = some (S1, .call lm)) (hhf : hdOk P S1 = true)
    (htx : exec tl (tlS P Q) = some (S2, .cond (.not (.cmp .eq .W64 (.reg C) (.lit 1))) lb))
    (htf : tlOk P Q C S2 = true)
    {c : LoopCtx} {s0 : MachineData} (hok : LoopOk c s0) {j : Nat} {s : MachineState}
    (hpc : s.pc = Host.addrOf kh) (hI : PInv c s0 P Q C j s.data) :
    Eventually (step1 Host.exe) (fun s' ↦
      (s'.pc = Host.addrOf kh ∧ PInv c s0 P Q C (j + 1) s'.data) ∨
      (s'.pc = Host.addrOf (kh + hd.length + tl.length) ∧ PDone c s0 P Q C s'.data)) s := by
  have hjN := hI.jlt
  have hKl := hok.len
  have hNs := hok.small
  have how := hok.ow; have hfw := hok.fw; have hsw := hok.sw; have hoF := hok.oF
  have hoS := hok.oS
  have hjK : j < c.K.length := by omega
  set a1 := c.O + BitVec.ofNat 64 (16 * j) with ha1
  set a2 := c.O + BitVec.ofNat 64 (16 * (c.N + j)) with ha2
  have hA1 : a1.toNat = c.O.toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
  have hA2 : a2.toNat = c.O.toNat + 16 * (c.N + j) := toNat_add_ofNat _ _ (by omega)
  have hOt : ∀ x, x < 32 * c.N → (c.O + BitVec.ofNat 64 x).toNat = c.O.toNat + x :=
    fun x hx ↦ toNat_add_ofNat _ _ (by omega)
  have hspF : s.data.regs.SP.toBitVec = c.F := by rw [hI.sp, hok.sp]
  have h20 : s.data.regs.X20 = s0.regs.X20 := hI.regs .X20 rfl (Ne.symm hP20) (Ne.symm hQ20)
    (Ne.symm hC20)
  -- the low entry, split
  have lA : ((c.K.take j).map c.f).length = j := by
    simp only [List.length_map, List.length_take]; omega
  have lB : ((c.K.take j).map c.g).length = j := by
    simp only [List.length_map, List.length_take]; omega
  have hlo := hI.low
  rw [halfF_split _ _ hjK, NativeRustcVm.ewsAt_append, NativeRustcVm.ewsAt_append,
    NativeRustcVm.ewsAt_singleton, lA, List.length_singleton, NativeRustcVm.addr_add] at hlo
  obtain ⟨hloA, hloB, hloC⟩ := hlo
  -- the head
  let E1 := Env.ofMachine s.data [(c.F, 112), (a1, 16)]
  have hwf1 : E1.WF := by
    refine Env.wf_of ⟨⟨fun i hi ↦ hI.kept _ (hok.mF i hi), by show c.F.toNat + 112 ≤ _; omega⟩,
      ⟨fun i hi ↦ ?_, by show a1.toNat + 16 ≤ _; omega⟩, trivial⟩
      (List.pairwise_pair.mpr (by
        show c.F.toNat + 112 ≤ a1.toNat ∨ a1.toNat + 16 ≤ c.F.toNat
        omega))
    rw [addr_add]; exact hI.kept _ (hok.mO _ (by omega))
  have hm1 : Match E1 (hdS P) s.data := by
    refine match_ofMachine ⟨rfl, fun _ ↦ hok.fal, rfl, fun h ↦ absurd h Bool.false_ne_true, trivial⟩
      ?_ ⟨?_, trivial⟩ trivial trivial trivial
    · show s.data.regs.SP.toBitVec = c.F + BitVec.ofInt 64 0
      rw [hspF]; simp
    · show (s.data.regs.getXReg P).toBitVec = a1 + BitVec.ofInt 64 8
      rw [hI.rP, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, addr_add]
  obtain ⟨h0, h1, h2, hmem1, hsp1, hP1, hr1⟩ := hdOk_spec hP hhf
  refine exec_at hhd hhx hwf1 hpc hm1 fun st1 hm1' hpc1 ↦ ?_
  have hd1 : st1.data.dmem = s.data.dmem := hm1'.dmem_eq hwf1 hmem1
  have hX0 : st1.data.regs.X0.toBitVec = c.S := by
    show (st1.data.regs.getXReg .X0).toBitVec = _
    rw [hm1'.regs .X0 _ h0]
    show s.data.regs.X20.toBitVec = _
    rw [h20, hok.x20]
  have hsclS : ∀ {d : DataMem}, (∀ p, ¬InRange c.O (32 * c.N) p → d.get? p = s0.dmem.get? p) →
      NativeRustcVm.Field.ScaledAt d c.S (Scaled.fill c.r) := fun {d} hd ↦
    scaledAt_congr hok.scl fun x hx ↦ hd _ (not_inRange_of_toNat (by omega) (by
      rw [toNat_add_ofNat _ _ (by omega)]; omega))
  have hscl1 : NativeRustcVm.Field.ScaledAt st1.data.dmem c.S (Scaled.fill c.r) :=
    hsclS fun p hp ↦ by rw [hd1]; exact hI.same p hp
  have hpre1 : ScaledMulPre st1.data := by
    unfold ScaledMulPre
    rw [hX0]
    refine ⟨fun x hx ↦ ?_, by unfold NoWrap; rw [NativeRustcVm.Field.scaledBytes_val]; exact hsw⟩
    rw [hd1]
    exact hI.kept _ (hok.mS x (by rw [NativeRustcVm.Field.scaledBytes_val] at hx; exact hx))
  refine call_then hpc1 hmul hpre1 fun st2 hpc2 hq ↦ ?_
  obtain ⟨hprod, hso2, hsv2⟩ := hq
  have hKj : (⟨st1.data.regs.X1, st1.data.regs.X2⟩ : EW) = c.K[j] := by
    have e := ewOf_loads E1 1 0
    have eb : E1.base 1 = a1 := rfl
    rw [eb, add_ofNat_zero] at e
    have e1 : st1.data.regs.X1 = UInt64.ofBitVec (E1.load 1 0 8) :=
      UInt64.toBitVec_inj.mp (hm1'.regs .X1 _ h1)
    have e2 : st1.data.regs.X2 = UInt64.ofBitVec (E1.load 1 (0 + 8) 8) :=
      UInt64.toBitVec_inj.mp (hm1'.regs .X2 _ h2)
    rw [e1, e2, ← e]
    exact NativeRustcVm.ewOf_of_ewAt hloB
  obtain ⟨hax, hdx⟩ := hprod _ (hX0 ▸ hscl1)
  have hmulv : (⟨st2.data.regs.X0, st2.data.regs.X1⟩ : EW) = c.g c.K[j] := by
    rw [← hKj, hax, hdx]
  have hs2 : ∀ p, st2.data.dmem.get? p = s.data.dmem.get? p := fun p ↦ by
    rw [hso2 p fun h ↦ by unfold InRange at h; simp only [scaledMulStack] at h; omega, hd1]
  have er : ∀ r, calleeSaved r = true → r ≠ P → st2.data.regs.getXReg r = s.data.regs.getXReg r :=
    fun r hr hne ↦ (hsv2.1 r hr).trans
      (UInt64.toBitVec_inj.mp (hm1'.regs r _ (hr1 r (mem_calleeRegs hr) hne)))
  have hP2 : (st2.data.regs.getXReg P).toBitVec = a1 + BitVec.ofNat 64 8 := by
    rw [hsv2.1 P (callee_of_mem hP), hm1'.regs P _ hP1]
    show a1 + BitVec.ofInt 64 8 = _
    rfl
  -- the tail
  have hk2 : Kept s0.dmem st2.data.dmem := fun p h ↦ hsv2.2.2 p (by rw [hd1]; exact hI.kept p h)
  let E2 := Env.ofMachine st2.data [(c.F, 112), (a1, 16), (a2, 16)]
  have hwf2 : E2.WF := by
    refine Env.wf_of ⟨⟨fun i hi ↦ hk2 _ (hok.mF i hi), by show c.F.toNat + 112 ≤ _; omega⟩,
      ⟨fun i hi ↦ ?_, by show a1.toNat + 16 ≤ _; omega⟩,
      ⟨fun i hi ↦ ?_, by show a2.toNat + 16 ≤ _; omega⟩, trivial⟩ ?_
    · rw [addr_add]; exact hk2 _ (hok.mO _ (by omega))
    · rw [addr_add]; exact hk2 _ (hok.mO _ (by omega))
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons nofun .nil))
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · show c.F.toNat + 112 ≤ a1.toNat ∨ a1.toNat + 16 ≤ c.F.toNat; omega
        · show c.F.toNat + 112 ≤ a2.toNat ∨ a2.toNat + 16 ≤ c.F.toNat; omega
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        show a1.toNat + 16 ≤ a2.toNat ∨ a2.toNat + 16 ≤ a1.toNat; omega
  have hm2 : Match E2 (tlS P Q) st2.data := by
    refine match_ofMachine ⟨rfl, fun _ ↦ hok.fal, rfl, fun h ↦ absurd h Bool.false_ne_true, rfl,
      fun h ↦ absurd h Bool.false_ne_true, trivial⟩ ?_ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show st2.data.regs.SP.toBitVec = c.F + BitVec.ofInt 64 0
      rw [hsv2.2.1, Match.sp_eq hm1 hm1' (by rw [hsp1]; rfl), hspF]; simp
    · show (st2.data.regs.getXReg P).toBitVec = a1 + BitVec.ofInt 64 8
      rw [hP2]; rfl
    · show (st2.data.regs.getXReg Q).toBitVec = a2 + BitVec.ofInt 64 8
      rw [er Q (callee_of_mem hQ) (Ne.symm hPQ), hI.rQ,
        show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, addr_add]
  obtain ⟨hsp3, hP3, hQ3, hC3, hr3, hw3, w2a, w2b, w1a, w1b⟩ := tlOk_spec htf
  refine exec_at htl htx hwf2 (by rw [hpc2]) hm2 fun st3 hm3 hpc3 ↦ ?_
  -- memory
  have hs3 : ∀ p, ¬InRange a1 16 p → ¬InRange a2 16 p → st3.data.dmem.get? p = s.data.dmem.get? p :=
    fun p hp1 hp2 ↦ by
      rw [← hs2 p]
      refine hm3.get?_mem0 hwf2 fun ⟨w, hw', b, sz, hb', hlo', hhi'⟩ ↦ ?_
      obtain ⟨hr, hoff⟩ := hw3 w hw'
      rcases hr with hr | hr <;> rw [hr] at hb'
      · change some (a1, 16) = some (b, sz) at hb'
        cases hb'
        exact hp1 (by rw [Sym.inRange_iff (by omega)]; omega)
      · change some (a2, 16) = some (b, sz) at hb'
        cases hb'
        exact hp2 (by rw [Sym.inRange_iff (by omega)]; omega)
  have hnot1 : ∀ x, x < 32 * c.N → (x < 16 * j ∨ 16 * j + 16 ≤ x) →
      ¬InRange a1 16 (c.O + BitVec.ofNat 64 x) := fun x hx h ↦
    not_inRange_of_toNat (by omega) (by rw [hA1, hOt _ hx]; omega)
  have hnot2 : ∀ x, x < 32 * c.N → (x < 16 * (c.N + j) ∨ 16 * (c.N + j) + 16 ≤ x) →
      ¬InRange a2 16 (c.O + BitVec.ofNat 64 x) := fun x hx h ↦
    not_inRange_of_toNat (by omega) (by rw [hA2, hOt _ hx]; omega)
  have hsame : ∀ p, ¬InRange c.O (32 * c.N) p → st3.data.dmem.get? p = s0.dmem.get? p :=
    fun p hp ↦ by
      rw [hs3 p (fun h ↦ hp (inRange_mono (c := 16 * j) (by rwa [← ha1]) (by omega)))
        (fun h ↦ hp (inRange_mono (c := 16 * (c.N + j)) (by rwa [← ha2]) (by omega)))]
      exact hI.same p hp
  have hkept : Kept s0.dmem st3.data.dmem := fun p h ↦ hm3.kept hwf2 p (hk2 p h)
  -- the new entries
  have hL0 : (Sym.load 1 0 8).eval E2 = c.K[j].c0.toBitVec := by
    show E2.load 1 0 8 = _
    rw [load8_eq]
    show (NativeRustcVm.wordOf st2.data.dmem (a1 + BitVec.ofNat 64 0)).toBitVec = _
    rw [add_ofNat_zero]
    refine congrArg UInt64.toBitVec (NativeRustcVm.wordOf_of_wordAt ?_)
    exact bytesAt_congr (NativeRustcVm.ewAt_iff.mp hloB).1 fun x _ ↦ hs2 _
  have hL8 : (Sym.load 1 8 8).eval E2 = c.K[j].c1.toBitVec := by
    show E2.load 1 8 8 = _
    rw [load8_eq]
    show (NativeRustcVm.wordOf st2.data.dmem (a1 + BitVec.ofNat 64 8)).toBitVec = _
    refine congrArg UInt64.toBitVec (NativeRustcVm.wordOf_of_wordAt ?_)
    exact bytesAt_congr (NativeRustcVm.ewAt_iff.mp hloB).2 fun x _ ↦ hs2 _
  have newlo : EWAt st3.data.dmem a1 (c.f c.K[j]) := by
    have a := ewAt_of_writes hm3 (r := 1) rfl (le_refl _) w1a w1b
    have e0 : (Sym.bin .eor .W64 (.load 1 0 8) (.reg .X0)).eval E2 =
        (c.K[j].c0 ^^^ st2.data.regs.X0).toBitVec := by
      show BinOp.apply .eor .W64 ((Sym.load 1 0 8).eval E2) (st2.data.regs.getXReg .X0).toBitVec = _
      rw [NativeRustcVmArm.Field.eor_apply, hL0]; rfl
    have e1 : (Sym.bin .eor .W64 (.load 1 8 8) (.reg .X1)).eval E2 =
        (c.K[j].c1 ^^^ st2.data.regs.X1).toBitVec := by
      show BinOp.apply .eor .W64 ((Sym.load 1 8 8).eval E2) (st2.data.regs.getXReg .X1).toBitVec = _
      rw [NativeRustcVmArm.Field.eor_apply, hL8]; rfl
    rw [e0, e1, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec] at a
    have : c.f c.K[j] = ⟨c.K[j].c0 ^^^ st2.data.regs.X0, c.K[j].c1 ^^^ st2.data.regs.X1⟩ := by
      show c.K[j] + c.g c.K[j] = _
      rw [← hmulv]; rfl
    rw [this]; exact a
  have newhi : EWAt st3.data.dmem a2 (c.g c.K[j]) := by
    have a := ewAt_of_writes hm3 (r := 2) rfl (le_refl _) w2a w2b
    rw [← hmulv]; exact a
  have hlow : EWsAt st3.data.dmem c.O (halfF c.f c.K (j + 1)) := by
    rw [halfF_succ_split _ _ hjK, NativeRustcVm.ewsAt_append, NativeRustcVm.ewsAt_append,
      NativeRustcVm.ewsAt_singleton, lA, List.length_singleton, NativeRustcVm.addr_add]
    refine ⟨ewsAt_congr' hloA fun x hx ↦ ?_, newlo, ?_⟩
    · rw [lA] at hx
      exact hs3 _ (hnot1 x (by omega) (by omega)) (hnot2 x (by omega) (by omega))
    · refine ewsAt_congr' hloC fun x hx ↦ ?_
      simp only [List.length_drop] at hx
      rw [addr_add]
      exact hs3 _ (hnot1 _ (by omega) (by omega)) (hnot2 _ (by omega) (by omega))
  have hhigh : EWsAt st3.data.dmem (c.O + BitVec.ofNat 64 (16 * c.N))
      ((c.K.take (j + 1)).map c.g) := by
    rw [List.take_add_one, List.getElem?_eq_getElem hjK, Option.toList_some, List.map_append,
      List.map_singleton, NativeRustcVm.ewsAt_append, NativeRustcVm.ewsAt_singleton, lB,
      NativeRustcVm.addr_add]
    refine ⟨ewsAt_congr' hI.high fun x hx ↦ ?_, ?_⟩
    · rw [lB] at hx
      rw [addr_add]
      exact hs3 _ (hnot1 _ (by omega) (by omega)) (hnot2 _ (by omega) (by omega))
    · rw [show 16 * c.N + 16 * j = 16 * (c.N + j) by ring]; exact newhi
  -- registers
  have hsp' : st3.data.regs.SP = s0.regs.SP := by
    apply UInt64.toBitVec_inj.mp
    rw [hm3.sp, hsp3, hok.sp]
    show c.F + BitVec.ofInt 64 0 = _
    simp
  have hregs : ∀ r, calleeSaved r = true → r ≠ P → r ≠ Q → r ≠ C →
      st3.data.regs.getXReg r = s0.regs.getXReg r := fun r hr h1' h2' h3' ↦ by
    rcases hr3 r (mem_calleeRegs hr) with h | h | h | h
    · exact absurd h h1'
    · exact absurd h h2'
    · exact absurd h h3'
    · rw [UInt64.toBitVec_inj.mp (hm3.regs r _ h), show ((Sym.reg r).eval E2) =
        (st2.data.regs.getXReg r).toBitVec from rfl, UInt64.ofBitVec_toBitVec, er r hr h1']
      exact hI.regs r hr h1' h2' h3'
  have hCv : (st2.data.regs.getXReg C).toBitVec = BitVec.ofNat 64 (c.N - j) := by
    rw [er C (callee_of_mem hC) (Ne.symm hPC)]; exact hI.rC
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64] at hpc3
  have hc : ((Sym.reg C).eval E2 == (Sym.lit 1).eval E2) = decide (j + 1 = c.N) := by
    show ((st2.data.regs.getXReg C).toBitVec == BitVec.ofNat 64 1) = _
    rw [hCv, ofNat_beq (by omega) (by decide)]
    simp only [decide_eq_decide]; omega
  rw [hc] at hpc3
  by_cases hlast : j + 1 = c.N
  · rw [decide_eq_true hlast] at hpc3
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc3
    refine .done _ (Or.inr ⟨hpc3, ⟨hsp', hregs, hsame, hkept, ?_, ?_⟩⟩)
    · rw [← halfF_len, hKl, ← hlast]; exact hlow
    · rw [← List.take_of_length_le (l := c.K) (i := j + 1) (by omega)]; exact hhigh
  · rw [decide_eq_false hlast] at hpc3
    simp only [Bool.not_false, ↓reduceIte] at hpc3
    refine .done _ (Or.inl ⟨hpc3.trans hlb, ⟨by omega, hsp', hregs, hsame, hkept, ?_, ?_, ?_, hlow,
      hhigh⟩⟩)
    · rw [hm3.regs P _ hP3]
      show a1 + BitVec.ofInt 64 24 = _
      rw [show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl, addr_add]
      exact congrArg (c.O + BitVec.ofNat 64 ·) (by omega)
    · rw [hm3.regs Q _ hQ3]
      show a2 + BitVec.ofInt 64 24 = _
      rw [show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl, addr_add]
      exact congrArg (c.O + BitVec.ofNat 64 ·) (by omega)
    · rw [hm3.regs C _ hC3]
      show BinOp.apply .sub .W64 (st2.data.regs.getXReg C).toBitVec (BitVec.ofNat 64 1) = _
      have e : BinOp.apply .sub .W64 (st2.data.regs.getXReg C).toBitVec (BitVec.ofNat 64 1) =
          (st2.data.regs.getXReg C).toBitVec - BitVec.ofNat 64 1 := by
        simp only [BinOp.apply, low_W64, ext_W64]
      rw [e, hCv]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show c.N - j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by decide),
        Nat.mod_eq_of_lt (show c.N - (j + 1) < 2 ^ 64 by omega)]
      omega

/-- **The pairs**: from the head with none done, all done past the tail. -/
theorem pairs {P Q C : XReg} {hd tl : List Directive} {kh : Nat} {lm lb : Label}
    {S1 S2 : SState} (hP : P ∈ calleeRegs) (hQ : Q ∈ calleeRegs) (hC : C ∈ calleeRegs)
    (hPQ : P ≠ Q) (hPC : P ≠ C) (hP20 : P ≠ .X20) (hQ20 : Q ≠ .X20)
    (hC20 : C ≠ .X20)
    (hhd : hd.IsInfixAt Host.prog kh) (htl : tl.IsInfixAt Host.prog (kh + hd.length))
    (hlb : Labels.label lb = Host.addrOf kh)
    (hmul : Spec (Labels.label lm) ScaledMulPre ScaledMulPost)
    (hhx : exec hd (hdS P) = some (S1, .call lm)) (hhf : hdOk P S1 = true)
    (htx : exec tl (tlS P Q) = some (S2, .cond (.not (.cmp .eq .W64 (.reg C) (.lit 1))) lb))
    (htf : tlOk P Q C S2 = true)
    {c : LoopCtx} {s0 : MachineData} (hok : LoopOk c s0) {s : MachineState}
    (hpc : s.pc = Host.addrOf kh) (hI : PInv c s0 P Q C 0 s.data) :
    Eventually (step1 Host.exe) (fun s' ↦
      s'.pc = Host.addrOf (kh + hd.length + tl.length) ∧ PDone c s0 P Q C s'.data) s := by
  refine Sym.loop (fun n s ↦ ∃ j, c.N - j = n ∧ s.pc = Host.addrOf kh ∧ PInv c s0 P Q C j s.data)
    (fun n s ⟨j, hn, hpc, hI⟩ ↦ ?_) ⟨0, rfl, hpc, hI⟩
  refine Eventually.mono (pair_step hP hQ hC hPQ hPC hP20 hQ20 hC20 hhd htl hlb hmul hhx hhf
    htx htf hok hpc hI) fun s' h ↦ ?_
  rcases h with ⟨hpc', hI'⟩ | ⟨hpc', hD⟩
  · exact Or.inr ⟨c.N - (j + 1), by have := hI.jlt; have := hI'.jlt; omega, j + 1, rfl, hpc', hI'⟩
  · exact Or.inl ⟨hpc', hD⟩

end

end NativeRustcVmArm.Field.EqKernelScaled
