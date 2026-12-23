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

/-- The caller-owned scratch slot for `Scaled::mul`. -/
abbrev LoopCtx.tmp (c : LoopCtx) : BitVec 64 := c.F + 8#64

/-- Addresses writable during this level's pair loop. -/
abbrev LoopCtx.writes (c : LoopCtx) (p : BitVec 64) : Prop :=
  InRange c.O (48 * c.N) p ∨ InRange c.tmp 24 p

/-- **At a pair's head**, `j` pairs done, against the loop's start `s0`. -/
structure PInv (c : LoopCtx) (s0 : MachineData) (P Q C : XReg) (j : Nat) (s : MachineData) :
    Prop where
  jlt : j < c.N
  sp : s.regs.SP = s0.regs.SP
  regs : ∀ r, calleeSaved r = true → r ≠ P → r ≠ Q → r ≠ C → s.regs.getXReg r = s0.regs.getXReg r
  same : ∀ p, ¬c.writes p → s.dmem.get? p = s0.dmem.get? p
  kept : Kept s0.dmem s.dmem
  rP : (s.regs.getXReg P).toBitVec = c.O + BitVec.ofNat 64 (24 * j)
  rQ : (s.regs.getXReg Q).toBitVec = c.O + BitVec.ofNat 64 (24 * (c.N + j))
  rC : (s.regs.getXReg C).toBitVec = BitVec.ofNat 64 (c.N - j)
  low : EWsAt s.dmem c.O (halfF c.f c.K j)
  high : EWsAt s.dmem (c.O + BitVec.ofNat 64 (24 * c.N)) ((c.K.take j).map c.g)

/-- **The pairs done.** -/
structure PDone (c : LoopCtx) (s0 : MachineData) (P Q C : XReg) (s : MachineData) : Prop where
  sp : s.regs.SP = s0.regs.SP
  regs : ∀ r, calleeSaved r = true → r ≠ P → r ≠ Q → r ≠ C → s.regs.getXReg r = s0.regs.getXReg r
  same : ∀ p, ¬c.writes p → s.dmem.get? p = s0.dmem.get? p
  kept : Kept s0.dmem s.dmem
  low : EWsAt s.dmem c.O (c.K.map c.f)
  high : EWsAt s.dmem (c.O + BitVec.ofNat 64 (24 * c.N)) (c.K.map c.g)

/-- The loop's numbers and the start's memory. -/
structure LoopOk (c : LoopCtx) (s0 : MachineData) : Prop where
  len : c.K.length = c.N
  pos : 0 < c.N
  small : c.N < 2 ^ 58
  ow : c.O.toNat + 48 * c.N ≤ 2 ^ 64
  fw : c.F.toNat + 128 ≤ 2 ^ 64
  fal : c.F.toNat % 16 = 0
  sw : c.S.toNat + 50688 ≤ 2 ^ 64
  oF : c.O.toNat + 48 * c.N ≤ c.F.toNat ∨ c.F.toNat + 128 ≤ c.O.toNat
  oS : c.O.toNat + 48 * c.N ≤ c.S.toNat ∨ c.S.toNat + 50688 ≤ c.O.toNat
  sF : c.S.toNat + 50688 ≤ c.F.toNat ∨ c.F.toNat + 128 ≤ c.S.toNat
  sp : s0.regs.SP.toBitVec = c.F
  mO : Mapped s0.dmem c.O (48 * c.N)
  mF : Mapped s0.dmem c.F 128
  mS : Mapped s0.dmem c.S 50688
  x20 : s0.regs.X20.toBitVec = c.S
  scl : NativeRustcVm.Field.ScaledAt s0.dmem c.S (Scaled.fill c.r)

end

public section

/-- The tail writes exactly three limbs to each entry. -/
theorem ewAt_of_writes [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r sz : Nat} {b : BitVec 64} (hb : env.regions[r]? = some (b, sz)) (hle : 24 ≤ sz)
    {v : Nat → Sym} (hw : ∀ o ∈ ([0, 8, 16] : List Nat), ∀ i < 8,
      findWrite r (o + i) S.mem = some (v o, i)) :
    EWAt m.dmem b ⟨UInt64.ofBitVec ((v 0).eval env), UInt64.ofBitVec ((v 8).eval env),
      UInt64.ofBitVec ((v 16).eval env)⟩ := by
  have atWord (o : Nat) (ho : o + 8 ≤ sz) (hm' : o ∈ ([0, 8, 16] : List Nat)) :
      WordAt m.dmem (b + BitVec.ofNat 64 o) (UInt64.ofBitVec ((v o).eval env)) :=
    by
      have h := hm.bytesAt_write hb ho (hw o hm')
      rw [show (v o).eval env = (UInt64.ofBitVec ((v o).eval env)).toBitVec from rfl, byteOf_wordBytes] at h
      exact h
  refine NativeRustcVm.ewAt_iff.mpr ⟨?_, atWord 8 (by omega) (by simp), atWord 16 hle (by simp)⟩
  rw [← add_ofNat_zero b]
  exact atWord 0 (by omega) (by simp)

theorem tlOk_spec {P Q C : XReg} {S : SState} (h : tlOk P Q C S = true) :
    S.sp = .ptr 0 0 ∧ S.reg P = some (.ptr 1 24) ∧ S.reg Q = some (.ptr 2 24) ∧
      S.reg C = some (.bin .sub .W64 (.reg C) (.lit 1)) ∧
      (∀ r ∈ calleeRegs, r = P ∨ r = Q ∨ r = C ∨ S.reg r = some (.reg r)) ∧
      (∀ w ∈ S.mem, (w.r = 1 ∨ w.r = 2) ∧ w.off + w.n ≤ 24) ∧
      (∀ o ∈ ([0, 8, 16] : List Nat), ∀ i < 8,
        findWrite 2 (o + i) S.mem = some (productWord o, i) ∧
        findWrite 1 (o + i) S.mem = some (lowWord o, i)) := by
  simp only [tlOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨hsp, hP⟩, hQ⟩, hC⟩, hr⟩, hw⟩, hf⟩ := h
  exact ⟨hsp, hP, hQ, hC, fun r hr' ↦ by
    rcases hr r hr' with ((h | h) | h) | h
    · exact .inl (XReg.eq_of_beq h)
    · exact .inr (.inl (XReg.eq_of_beq h))
    · exact .inr (.inr (.inl (XReg.eq_of_beq h)))
    · exact .inr (.inr (.inr h)), hw, hf⟩

theorem hdOk_spec {P : XReg} {S : SState} (hP : P ∈ calleeRegs) (h : hdOk P S = true) :
    S.reg .X0 = some (.ptr 0 8) ∧ S.reg .X1 = some (.reg .X20) ∧ S.reg .X2 = some (.ptr 1 0) ∧
      S.mem = [] ∧ S.sp = .ptr 0 0 ∧
      S.reg P = some (.ptr 1 0) ∧ ∀ r ∈ calleeRegs, r ≠ P → S.reg r = some (.reg r) := by
  simp only [hdOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, hm⟩, hsp⟩, hr⟩ := h
  refine ⟨h0, h1, h2, hm, hsp, ?_, fun r hr' hne ↦ ?_⟩
  · have := hr P hP
    have hself : (P == P) = true := by cases P <;> rfl
    simpa only [hself, ↓reduceIte, beq_iff_eq] using this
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
  set a1 := c.O + BitVec.ofNat 64 (24 * j) with ha1
  set a2 := c.O + BitVec.ofNat 64 (24 * (c.N + j)) with ha2
  have hA1 : a1.toNat = c.O.toNat + 24 * j := toNat_add_ofNat _ _ (by omega)
  have hA2 : a2.toNat = c.O.toNat + 24 * (c.N + j) := toNat_add_ofNat _ _ (by omega)
  have hOt : ∀ x, x < 48 * c.N → (c.O + BitVec.ofNat 64 x).toNat = c.O.toNat + x :=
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
  let E1 := Env.ofMachine s.data [(c.F, 128), (a1, 24)]
  have hwf1 : E1.WF := by
    refine Env.wf_of ⟨⟨fun i hi ↦ hI.kept _ (hok.mF i hi), by show c.F.toNat + 128 ≤ _; omega⟩,
      ⟨fun i hi ↦ ?_, by show a1.toNat + 24 ≤ _; omega⟩, trivial⟩
      (List.pairwise_pair.mpr (by
        show c.F.toNat + 128 ≤ a1.toNat ∨ a1.toNat + 24 ≤ c.F.toNat
        omega))
    rw [addr_add]; exact hI.kept _ (hok.mO _ (by omega))
  have hm1 : Match E1 (hdS P) s.data := by
    refine match_ofMachine ⟨rfl, fun _ ↦ hok.fal, rfl, fun h ↦ absurd h Bool.false_ne_true, trivial⟩
      ?_ ⟨?_, trivial⟩ trivial trivial trivial
    · show s.data.regs.SP.toBitVec = c.F + BitVec.ofInt 64 0
      rw [hspF]; simp
    · show (s.data.regs.getXReg P).toBitVec = a1 + BitVec.ofInt 64 0
      rw [hI.rP]; simp [ha1]
  obtain ⟨h0, h1, h2, hmem1, hsp1, hP1, hr1⟩ := hdOk_spec hP hhf
  refine exec_at hhd hhx hwf1 hpc hm1 fun st1 hm1' hpc1 ↦ ?_
  have hd1 : st1.data.dmem = s.data.dmem := hm1'.dmem_eq hwf1 hmem1
  have hX0 : st1.data.regs.X0.toBitVec = c.tmp := hm1'.regs .X0 _ h0
  have hX1 : st1.data.regs.X1.toBitVec = c.S := by
    rw [show st1.data.regs.X1 = st1.data.regs.getXReg .X1 from rfl, hm1'.regs .X1 _ h1]
    show s.data.regs.X20.toBitVec = _
    rw [h20, hok.x20]
  have hX2 : st1.data.regs.X2.toBitVec = a1 := by
    rw [show st1.data.regs.X2 = st1.data.regs.getXReg .X2 from rfl, hm1'.regs .X2 _ h2]
    show a1 + BitVec.ofInt 64 0 = _
    simp
  have htNat : c.tmp.toNat = c.F.toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have htW : c.tmp.toNat + 24 ≤ 2 ^ 64 := by omega
  have hs_not (x : Nat) (hx : x < 50688) : ¬c.writes (c.S + BitVec.ofNat 64 x) := by
    intro h
    rcases h with h | h
    · rw [Sym.inRange_iff how, toNat_add_ofNat _ _ (by omega)] at h; omega
    · rw [Sym.inRange_iff htW, htNat, toNat_add_ofNat _ _ (by omega)] at h
      have := hok.sF
      omega
  have hscl1 : NativeRustcVm.Field.ScaledAt st1.data.dmem c.S (Scaled.fill c.r) := by
    rw [hd1]
    exact scaledAt_congr hok.scl fun x hx ↦ hI.same _ (hs_not x hx)
  have hpre1 : ScaledMulPre st1.data := by
    rw [ScaledMulPre, hX0, hX1, hX2, Readable, Readable, Readable, hd1]
    refine ⟨⟨fun i hi ↦ ?_, htW⟩, ⟨fun i hi ↦ hI.kept _ (hok.mS i hi), hsw⟩,
      ⟨fun i hi ↦ ?_, by show a1.toNat + 24 ≤ 2 ^ 64; omega⟩⟩
    · rw [LoopCtx.tmp, show (8#64) = BitVec.ofNat 64 8 from rfl, addr_add]
      exact hI.kept _ (hok.mF _ (by omega))
    · rw [addr_add]
      exact hI.kept _ (hok.mO _ (by omega))
  refine call_then hpc1 hmul hpre1 fun st2 hpc2 hq ↦ ?_
  obtain ⟨hprod, hso2, hsv2⟩ := hq
  have hmulv : EWAt st2.data.dmem c.tmp (c.g c.K[j]) := by
    rw [hX0] at hprod
    exact hprod _ _ (hX1 ▸ hscl1) (hX2 ▸ hd1.symm ▸ hloB)
  have hs2 : ∀ p, ¬InRange c.tmp 24 p → st2.data.dmem.get? p = s.data.dmem.get? p := fun p hp ↦ by
    rw [hso2 p (by rw [hX0]; rintro (h | h); exact hp h; simp [scaledMulStack, InRange] at h), hd1]
  have er : ∀ r, calleeSaved r = true → r ≠ P → st2.data.regs.getXReg r = s.data.regs.getXReg r :=
    fun r hr hne ↦ (hsv2.1 r hr).trans
      (UInt64.toBitVec_inj.mp (hm1'.regs r _ (hr1 r (mem_calleeRegs hr) hne)))
  have hP2 : (st2.data.regs.getXReg P).toBitVec = a1 := by
    rw [hsv2.1 P (callee_of_mem hP), hm1'.regs P _ hP1]
    show a1 + BitVec.ofInt 64 0 = _
    simp
  -- the tail
  have hk2 : Kept s0.dmem st2.data.dmem := fun p h ↦ hsv2.2.2 p (by rw [hd1]; exact hI.kept p h)
  let E2 := Env.ofMachine st2.data [(c.F, 128), (a1, 24), (a2, 24)]
  have hwf2 : E2.WF := by
    refine Env.wf_of ⟨⟨fun i hi ↦ hk2 _ (hok.mF i hi), by show c.F.toNat + 128 ≤ _; omega⟩,
      ⟨fun i hi ↦ ?_, by show a1.toNat + 24 ≤ _; omega⟩,
      ⟨fun i hi ↦ ?_, by show a2.toNat + 24 ≤ _; omega⟩, trivial⟩ ?_
    · rw [addr_add]; exact hk2 _ (hok.mO _ (by omega))
    · rw [addr_add]; exact hk2 _ (hok.mO _ (by omega))
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons nofun .nil))
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · show c.F.toNat + 128 ≤ a1.toNat ∨ a1.toNat + 24 ≤ c.F.toNat; omega
        · show c.F.toNat + 128 ≤ a2.toNat ∨ a2.toNat + 24 ≤ c.F.toNat; omega
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        show a1.toNat + 24 ≤ a2.toNat ∨ a2.toNat + 24 ≤ a1.toNat; omega
  have hm2 : Match E2 (tlS P Q) st2.data := by
    refine match_ofMachine ⟨rfl, fun _ ↦ hok.fal, rfl, fun h ↦ absurd h Bool.false_ne_true, rfl,
      fun h ↦ absurd h Bool.false_ne_true, trivial⟩ ?_ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show st2.data.regs.SP.toBitVec = c.F + BitVec.ofInt 64 0
      rw [hsv2.2.1, Match.sp_eq hm1 hm1' (by rw [hsp1]; rfl), hspF]; simp
    · show (st2.data.regs.getXReg P).toBitVec = a1 + BitVec.ofInt 64 0
      rw [hP2]; simp
    · show (st2.data.regs.getXReg Q).toBitVec = a2 + BitVec.ofInt 64 0
      rw [er Q (callee_of_mem hQ) (Ne.symm hPQ), hI.rQ]
      simp [ha2]
  obtain ⟨hsp3, hP3, hQ3, hC3, hr3, hw3, w3⟩ := tlOk_spec htf
  refine exec_at htl htx hwf2 (by rw [hpc2]) hm2 fun st3 hm3 hpc3 ↦ ?_
  -- memory
  have hs3 : ∀ p, ¬InRange a1 24 p → ¬InRange a2 24 p → ¬InRange c.tmp 24 p →
      st3.data.dmem.get? p = s.data.dmem.get? p := fun p hp1 hp2 hpt ↦ by
      rw [← hs2 p hpt]
      refine hm3.get?_mem0 hwf2 fun ⟨w, hw', b, sz, hb', hlo', hhi'⟩ ↦ ?_
      obtain ⟨hr, hoff⟩ := hw3 w hw'
      rcases hr with hr | hr <;> rw [hr] at hb'
      · change some (a1, 24) = some (b, sz) at hb'
        cases hb'
        exact hp1 (by rw [Sym.inRange_iff (by omega)]; omega)
      · change some (a2, 24) = some (b, sz) at hb'
        cases hb'
        exact hp2 (by rw [Sym.inRange_iff (by omega)]; omega)
  have hnot1 : ∀ x, x < 48 * c.N → (x < 24 * j ∨ 24 * j + 24 ≤ x) →
      ¬InRange a1 24 (c.O + BitVec.ofNat 64 x) := fun x hx h ↦
    not_inRange_of_toNat (by omega) (by rw [hA1, hOt _ hx]; omega)
  have hnot2 : ∀ x, x < 48 * c.N → (x < 24 * (c.N + j) ∨ 24 * (c.N + j) + 24 ≤ x) →
      ¬InRange a2 24 (c.O + BitVec.ofNat 64 x) := fun x hx h ↦
    not_inRange_of_toNat (by omega) (by rw [hA2, hOt _ hx]; omega)
  have hsame : ∀ p, ¬c.writes p → st3.data.dmem.get? p = s0.dmem.get? p :=
    fun p hp ↦ by
      rw [hs3 p (fun h ↦ hp (Or.inl (inRange_mono (c := 24 * j) (by rwa [← ha1]) (by omega))))
        (fun h ↦ hp (Or.inl (inRange_mono (c := 24 * (c.N + j)) (by rwa [← ha2]) (by omega))))
        (fun h ↦ hp (Or.inr h))]
      exact hI.same p hp
  have hkept : Kept s0.dmem st3.data.dmem := fun p h ↦ hm3.kept hwf2 p (hk2 p h)
  have out_not_tmp (x : Nat) (hx : x < 48 * c.N) :
      ¬InRange c.tmp 24 (c.O + BitVec.ofNat 64 x) := by
    rw [Sym.inRange_iff htW, htNat, hOt _ hx]
    omega
  have hL : EWAt st2.data.dmem a1 c.K[j] := by
    refine bytesAt_congr hloB fun i hi ↦ hs2 _ ?_
    have hi' : i < 24 := hi
    rw [ha1, addr_add]
    exact out_not_tmp _ (by omega)
  have readLow : ∀ o ∈ ([0, 8, 16] : List Nat),
      (Sym.load 1 o 8).eval E2 =
        (if o = 0 then c.K[j].c0 else if o = 8 then c.K[j].c1 else c.K[j].c2).toBitVec := by
    have hl := NativeRustcVm.ewAt_iff.mp hL
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · rw [show (Sym.load 1 0 8).eval E2 = E2.load 1 0 8 from rfl, load8_eq]
      change (NativeRustcVm.wordOf st2.data.dmem (a1 + BitVec.ofNat 64 0)).toBitVec = _
      rw [add_ofNat_zero, NativeRustcVm.wordOf_of_wordAt hl.1]; rfl
    · rw [show (Sym.load 1 8 8).eval E2 = E2.load 1 8 8 from rfl, load8_eq]
      change (NativeRustcVm.wordOf st2.data.dmem (a1 + 8#64)).toBitVec = _
      rw [NativeRustcVm.wordOf_of_wordAt hl.2.1]; rfl
    · rw [show (Sym.load 1 16 8).eval E2 = E2.load 1 16 8 from rfl, load8_eq]
      change (NativeRustcVm.wordOf st2.data.dmem (a1 + 16#64)).toBitVec = _
      rw [NativeRustcVm.wordOf_of_wordAt hl.2.2]; rfl
  have readProd : ∀ o ∈ ([0, 8, 16] : List Nat), (productWord o).eval E2 =
      (if o = 0 then (c.g c.K[j]).c0 else if o = 8 then (c.g c.K[j]).c1 else (c.g c.K[j]).c2).toBitVec := by
    have hl := NativeRustcVm.ewAt_iff.mp hmulv
    intro o ho
    rw [productWord, show (Sym.load 0 (8 + o) 8).eval E2 = E2.load 0 (8 + o) 8 from rfl, load8_eq]
    change (NativeRustcVm.wordOf st2.data.dmem (c.F + BitVec.ofNat 64 (8 + o))).toBitVec = _
    rw [← addr_add]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · rw [add_ofNat_zero, NativeRustcVm.wordOf_of_wordAt hl.1]; rfl
    · rw [NativeRustcVm.wordOf_of_wordAt hl.2.1]; rfl
    · rw [NativeRustcVm.wordOf_of_wordAt hl.2.2]; rfl
  have newlo : EWAt st3.data.dmem a1 (c.f c.K[j]) := by
    have a := ewAt_of_writes hm3 (r := 1) rfl (le_refl _) (fun o ho i hi ↦ (w3 o ho i hi).2)
    simp only [lowWord, show ∀ x y, (Sym.bin .eor .W64 x y).eval E2 =
      x.eval E2 ^^^ y.eval E2 from fun x y ↦ NativeRustcVmArm.Field.eor_apply _ _,
      readProd 0 (by simp), readProd 8 (by simp), readProd 16 (by simp),
      readLow 0 (by simp), readLow 8 (by simp), readLow 16 (by simp),
      show ¬ (8 : Nat) = 0 by native_decide, show ¬ (16 : Nat) = 0 by native_decide, show ¬ (16 : Nat) = 8 by native_decide,
      ↓reduceIte, UInt64.ofBitVec_xor, UInt64.ofBitVec_toBitVec] at a
    change EWAt _ _ ⟨c.K[j].c0 ^^^ (c.g c.K[j]).c0, c.K[j].c1 ^^^ (c.g c.K[j]).c1,
      c.K[j].c2 ^^^ (c.g c.K[j]).c2⟩
    simpa only [UInt64.xor_comm ((c.g c.K[j]).c0), UInt64.xor_comm ((c.g c.K[j]).c1),
      UInt64.xor_comm ((c.g c.K[j]).c2)] using a
  have newhi : EWAt st3.data.dmem a2 (c.g c.K[j]) := by
    have a := ewAt_of_writes hm3 (r := 2) rfl (le_refl _) (fun o ho i hi ↦ (w3 o ho i hi).1)
    simp only [readProd 0 (by simp), readProd 8 (by simp), readProd 16 (by simp),
      show ¬ (8 : Nat) = 0 by native_decide, show ¬ (16 : Nat) = 0 by native_decide, show ¬ (16 : Nat) = 8 by native_decide,
      ↓reduceIte, UInt64.ofBitVec_toBitVec] at a
    exact a
  have hlow : EWsAt st3.data.dmem c.O (halfF c.f c.K (j + 1)) := by
    rw [halfF_succ_split _ _ hjK, NativeRustcVm.ewsAt_append, NativeRustcVm.ewsAt_append,
      NativeRustcVm.ewsAt_singleton, lA, List.length_singleton, NativeRustcVm.addr_add]
    refine ⟨ewsAt_congr' hloA fun x hx ↦ ?_, newlo, ?_⟩
    · rw [lA] at hx
      exact hs3 _ (hnot1 x (by omega) (by omega)) (hnot2 x (by omega) (by omega)) (out_not_tmp _ (by omega))
    · refine ewsAt_congr' hloC fun x hx ↦ ?_
      simp only [List.length_drop] at hx
      rw [addr_add]
      exact hs3 _ (hnot1 _ (by omega) (by omega)) (hnot2 _ (by omega) (by omega)) (out_not_tmp _ (by omega))
  have hhigh : EWsAt st3.data.dmem (c.O + BitVec.ofNat 64 (24 * c.N))
      ((c.K.take (j + 1)).map c.g) := by
    rw [List.take_add_one, List.getElem?_eq_getElem hjK, Option.toList_some, List.map_append,
      List.map_singleton, NativeRustcVm.ewsAt_append, NativeRustcVm.ewsAt_singleton, lB,
      NativeRustcVm.addr_add]
    refine ⟨ewsAt_congr' hI.high fun x hx ↦ ?_, ?_⟩
    · rw [lB] at hx
      rw [addr_add]
      exact hs3 _ (hnot1 _ (by omega) (by omega)) (hnot2 _ (by omega) (by omega)) (out_not_tmp _ (by omega))
    · rw [show 24 * c.N + 24 * j = 24 * (c.N + j) by ring]; exact newhi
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
    rw [hCv, ofNat_beq (by omega) (by native_decide)]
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
        Nat.mod_eq_of_lt (show c.N - j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by native_decide),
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
