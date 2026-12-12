module

public import NativeRustcVmX64.Field.EqKernelScaled.Basic

/-!
# `eq_kernel_scaled` on x86-64: the levels past the eighth

A level `i` (`OInv i` at `NativeRustcVmX64.Vm.FieldEqKernelScaled.label_5`): `Scaled::fill` of
coordinate `i` and the pair count `2^i` (`fill_step`: `b9`, the call, `b10`-`b12`), its pairs
(`pair`: `b13`, `Scaled::mul`, `b14`; `IInv i j`), its end (`level_end`: `b15`, `b8`): the next
level or the last done (`DInv`).
-/

namespace NativeRustcVmX64.Field.EqKernelScaled

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Vm.FieldEqKernelScaled
  NativeRustcVmX64.Field NativeRustcVmX64.Arrays
open NativeRustcVm (ewsOf ewOf EWsAt EWAt WordAt)

@[expose] public section

/-- Coordinate `i`. -/
abbrev rr (m : MachineData) (i : Nat) : EW := (pts m).getD i 0

/-- A level's low entry: `lo + r·lo`. -/
abbrev fL (r : EW) (lo : EW) : EW := lo + (Scaled.fill r).mul lo

/-- **A level's head** (`label_5`), `i` coordinates done. -/
structure OInv (m0 : MachineData) (i : Nat) (s : MachineData) : Prop where
  body : BK m0 s
  rsp : rspOf s = fb m0 + BitVec.ofInt 64 8
  loc : LocK m0 s.dmem
  lo : 8 ≤ i
  lt : i < np m0
  rbx : reg s .rbx = sc m0
  rbp : reg s .rbp = pt m0 + BitVec.ofNat 64 (16 * i)
  r14 : reg s .r14 = BitVec.ofNat 64 (2 ^ i)
  r12 : reg s .r12 = reg m0 .rcx
  ker : EWsAt s.dmem (out m0) (KS m0 i).toList

/-- **A pair's head** (`label_9`), `j` pairs of level `i` done. -/
structure IInv (m0 : MachineData) (i j : Nat) (s : MachineData) : Prop where
  body : BK m0 s
  rsp : rspOf s = fb m0 + BitVec.ofInt 64 8
  loc : LocK m0 s.dmem
  lo : 8 ≤ i
  lt : i < np m0
  jlt : j < 2 ^ i
  rbx : reg s .rbx = sc m0
  rbp : reg s .rbp = pt m0 + BitVec.ofNat 64 (16 * i)
  r14 : reg s .r14 = BitVec.ofNat 64 (2 ^ i)
  r12 : reg s .r12 = BitVec.ofNat 64 (16 * 2 ^ i)
  r13 : reg s .r13 = out m0 + BitVec.ofNat 64 (16 * j + 8)
  r15 : reg s .r15 = BitVec.ofNat 64 (2 ^ i - j)
  scl : NativeRustcVm.Field.ScaledAt s.dmem (sc m0) (Scaled.fill (rr m0 i))
  low : EWsAt s.dmem (out m0) (halfF (fL (rr m0 i)) (KS m0 i).toList j)
  high : EWsAt s.dmem (out m0 + BitVec.ofNat 64 (16 * 2 ^ i))
    (((KS m0 i).toList.take j).map (Scaled.fill (rr m0 i)).mul)

/-- **A level done**, at `b15`. -/
structure RInv (m0 : MachineData) (i : Nat) (s : MachineData) : Prop where
  body : BK m0 s
  rsp : rspOf s = fb m0 + BitVec.ofInt 64 8
  loc : LocK m0 s.dmem
  lo : 8 ≤ i
  lt : i < np m0
  rbx : reg s .rbx = sc m0
  rbp : reg s .rbp = pt m0 + BitVec.ofNat 64 (16 * i)
  r14 : reg s .r14 = BitVec.ofNat 64 (2 ^ i)
  ker : EWsAt s.dmem (out m0) (KS m0 (i + 1)).toList

/-- **The last level done**, at `label_11`. -/
structure DInv (m0 : MachineData) (s : MachineData) : Prop where
  body : BK m0 s
  rsp : rspOf s = fb m0 + BitVec.ofInt 64 8
  loc : LocK m0 s.dmem
  ker : EWsAt s.dmem (out m0) (KS m0 (np m0)).toList

end

public section

theorem rr_eq (m : MachineData) {i : Nat} (h : i < np m) :
    rr m i = (pts m)[i]'(by simp; exact h) := by
  simp only [rr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (pts m).length by
    simp; exact h), Option.getD_some]

theorem length_KS (m : MachineData) {i : Nat} (h1 : 8 ≤ i) (h2 : i < np m) :
    (KS m i).toList.length = 2 ^ i := by
  rw [Array.length_toList, size_KS m (by simp only [plain]; omega) (by omega)]

theorem pow_facts {m0 : MachineData} (hle : 2 ^ np m0 ≤ len m0) {i : Nat} (h : i < np m0) :
    0 < 2 ^ i ∧ 2 * 2 ^ i ≤ len m0 := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show i + 1 ≤ np m0 from h)
  rw [Nat.pow_succ] at this
  exact ⟨Nat.two_pow_pos i, by omega⟩

/-- The frame's environment matches `midS 96` where RSP is at the frame's offset `8`. -/
theorem mid_match [Labels] {m0 st : MachineData} (h : rspOf st = fb m0 + BitVec.ofInt 64 8) :
    Match (frameEnv m0 st 96) (midS 96) st :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨h, trivial⟩ trivial trivial trivial

theorem stack96 {m0 : MachineData} (hpre : EqKernelScaledPre m0) : StackOk m0 96 :=
  stackOk_mono hpre.1 (by rw [eqKernelScaledStack_eq]; omega)

theorem mid_wf {m0 st : MachineData} (hpre : EqKernelScaledPre m0) (hb : BK m0 st) :
    (frameEnv m0 st 96).WF :=
  frame_wf (stack96 hpre) hb.kept

/-- The `Scaled` where its bytes are unchanged. -/
theorem scaledAt_congr {d d' : DataMem} {p : BitVec 64} {s : Scaled}
    (h : NativeRustcVm.Field.ScaledAt d p s)
    (he : ∀ x < 22528, d'.get? (p + BitVec.ofNat 64 x) = d.get? (p + BitVec.ofNat 64 x)) :
    NativeRustcVm.Field.ScaledAt d' p s := by
  refine ⟨h.1, fun k hk ↦ ⟨(h.2 k hk).1, ewsAt_congr (h.2 k hk).2 fun j hj ↦ ?_⟩⟩
  have hk' : k < 22 := by have := h.1; rw [this] at hk; exact hk
  rw [Array.length_toList, (h.2 k hk).1] at hj
  show d'.get? (p + BitVec.ofNat 64 (1024 * k) + BitVec.ofNat 64 j) =
    d.get? (p + BitVec.ofNat 64 (1024 * k) + BitVec.ofNat 64 j)
  rw [addr_add]
  change j < 16 * 64 at hj
  exact he (1024 * k + j) (by omega)

/-- Bytes kept by a `SameOutside` whose region they miss. -/
theorem ews_keep {d d' : DataMem} {Q : BitVec 64 → Prop} (h : SameOutside d d' Q) {a : BitVec 64}
    {xs : List EW} (hx : ∀ x < 16 * xs.length, ¬Q (a + BitVec.ofNat 64 x)) (he : EWsAt d a xs) :
    EWsAt d' a xs :=
  ewsAt_congr he fun x hx' ↦ h _ (hx x hx')

end

/-! ## A pair -/

public section

/-- Bytes no write covers, the writes in regions `1` and `2` only. -/
theorem same12' [Labels] {st m : MachineData} {a0 a1 a2 : BitVec 64} {n0 n1 n2 : Nat} {S : SState}
    (hm : Match (Env.ofMachine st [(a0, n0), (a1, n1), (a2, n2)]) S m)
    (hwf : (Env.ofMachine st [(a0, n0), (a1, n1), (a2, n2)]).WF)
    (hw : ∀ w ∈ S.mem, (w.r = 1 ∧ w.off + w.n ≤ n1) ∨ (w.r = 2 ∧ w.off + w.n ≤ n2)) :
    ∀ p, ¬InRange a1 n1 p → ¬InRange a2 n2 p → m.dmem.get? p = st.dmem.get? p :=
  fun p hp1 hp2 ↦ hm.get?_mem0 hwf fun ⟨w, hw', b, sz, hb', h1, h2⟩ ↦ by
    have hn1 := hwf.noWrap 1 _ _ rfl
    have hn2 := hwf.noWrap 2 _ _ rfl
    rcases hw w hw' with ⟨hr, hoff⟩ | ⟨hr, hoff⟩
    · rw [hr] at hb'
      change some (a1, n1) = some (b, sz) at hb'
      cases hb'
      exact hp1 (by rw [Sym.inRange_iff (by omega)]; omega)
    · rw [hr] at hb'
      change some (a2, n2) = some (b, sz) at hb'
      cases hb'
      exact hp2 (by rw [Sym.inRange_iff (by omega)]; omega)

/-- Frame bytes from `L`, kept by a block writing region 0 below `L`. -/
theorem frame_low [Labels] {st m : MachineData} {a0 : BitVec 64} {n0 : Nat}
    {rs : List (BitVec 64 × Nat)} {S : SState} {ret : BitVec 64}
    (hm : Match (Env.ofMachine st ((a0, n0) :: rs) (fun _ ↦ 0) ret) S m)
    (hwf : (Env.ofMachine st ((a0, n0) :: rs) (fun _ ↦ 0) ret).WF) {L : Nat}
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ L) :
    ∀ p, ¬(a0.toNat ≤ p.toNat ∧ p.toNat < a0.toNat + L) → m.dmem.get? p = st.dmem.get? p :=
  fun p hp ↦ hm.get?_mem0 hwf fun ⟨w, hw', b, sz, hb', h1, h2⟩ ↦ by
    obtain ⟨hr, hoff⟩ := hw w hw'
    rw [hr] at hb'
    change some (a0, n0) = some (b, sz) at hb'
    cases hb'
    exact hp ⟨by omega, by omega⟩

variable [Host] {k : Nat}

theorem hb13 (hp : Placed code k) : b13.IsInfixAt Host.prog (k + b13Offset) :=
  b13_in_code.trans hp.1 (by simp [b13])
theorem hb14 (hp : Placed code k) : b14.IsInfixAt Host.prog (k + b14Offset) :=
  b14_in_code.trans hp.1 (by simp [b14])

/-- **A pair** (`b13`, `Scaled::mul`, `b14`): `out[2^i + j] = r·K[j]`, `out[j] = K[j] + r·K[j]`;
back at the pair's head or the level done. -/
theorem pair (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    {m0 : MachineData} (hpre : EqKernelScaledPre m0) (hle : 2 ^ np m0 ≤ len m0) {i j : Nat}
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b13Offset)) (hI : IInv m0 i j s.data) :
    Eventually (step1 Host.exe) (fun s' ↦
      (s'.pc = Host.addrOf (k + b13Offset) ∧ IInv m0 i (j + 1) s'.data) ∨
      (s'.pc = Host.addrOf (k + b15Offset) ∧ RInv m0 i s'.data)) s := by
  have hn := nums hpre
  have eL : len m0 = (NativeRustcX64.reg m0 .rcx).toNat := rfl
  have eO : (out m0).toNat = (NativeRustcX64.reg m0 .rdx).toNat := rfl
  have eC : (sc m0).toNat = (NativeRustcX64.reg m0 .r8).toNat := rfl
  have eB : NativeRustcVm.Field.scaledBytes = 22528 := NativeRustcVm.Field.scaledBytes_val
  obtain ⟨hpos, hpow⟩ := pow_facts hle hI.lt
  have hfb := hn.fbv; have hrsp0 := hn.rsp; have htop := hn.top; have how := hn.ow
  have hos := hn.os; have hcs := hn.cs; have hco := hn.co; have hcw := hn.cw
  have hjl := hI.jlt
  have hilt := hI.lt
  have hilo := hI.lo
  have hKl : (KS m0 i).toList.length = 2 ^ i := length_KS m0 hI.lo hI.lt
  have hjK : j < (KS m0 i).toList.length := by omega
  have hpi : 2 ^ i < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by have := hn.np64; omega)
  have hOt : ∀ x, x < 16 * len m0 → (out m0 + BitVec.ofNat 64 x).toNat = (out m0).toNat + x :=
    fun x hx ↦ toNat_add_ofNat _ _ (by omega)
  have hFt : ∀ x, x < 104 → (fb m0 + BitVec.ofNat 64 x).toNat = (fb m0).toNat + x :=
    fun x hx ↦ toNat_add_ofNat _ _ (by omega)
  set K := (KS m0 i).toList with hKdef
  set r := rr m0 i with hrdef
  have lA : ((K.take j).map (fL r)).length = j := by simp only [List.length_map, List.length_take]; omega
  have lB : ((K.take j).map (Scaled.fill r).mul).length = j := by
    simp only [List.length_map, List.length_take]; omega
  have hlo := hI.low
  rw [halfF_split _ _ hjK, NativeRustcVm.ewsAt_append, NativeRustcVm.ewsAt_append,
    NativeRustcVm.ewsAt_singleton, lA, List.length_singleton, NativeRustcVm.addr_add] at hlo
  obtain ⟨hloA, hloB, hloC⟩ := hlo
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, x13, x14, -, -, -, -⟩ := exits
  -- `b13`: `out[j]` into RSI, RDX; `Scaled::mul`
  set a1 := out m0 + BitVec.ofNat 64 (16 * j) with ha1
  have hA1 : (a1).toNat = (out m0).toNat + 16 * j := hOt _ (by omega)
  have hwf13 : (Env.ofMachine s.data [(fb m0, 96 + 8), (a1, 16)] (fun _ ↦ 0)
      (Host.addrOf (k + b14Offset)).toBitVec).WF := by
    refine wf_two (stack96 hpre) hI.body.kept ⟨fun x hx ↦ ?_, by show a1.toNat + 16 ≤ _; omega⟩ ?_
    · rw [addr_add]; exact hI.body.kept _ (hpre.2.2.2.1.1.1 _ (by omega))
    · show (fb m0).toNat + (96 + 8) ≤ a1.toNat ∨ a1.toNat + 16 ≤ (fb m0).toNat; omega
  have hm13 : Match (Env.ofMachine s.data [(fb m0, 96 + 8), (a1, 16)] (fun _ ↦ 0)
      (Host.addrOf (k + b14Offset)).toBitVec) (elemS 96 (.reg .r13) 8) s.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hI.rsp, trivial⟩ trivial trivial ⟨?_, trivial⟩
    show reg s.data .r13 = a1 + BitVec.ofInt 64 ((8 : Nat) : Int)
    rw [hI.r13, BitVec.ofInt_natCast, addr_add]
  refine exec_at (hb13 hp) k13.run hwf13 (fun _ _ ↦ rfl) hpc hm13 fun s1 hm1 hpc1 ↦ ?_
  rw [x13] at hpc1
  obtain ⟨hw13, hsp13, hdi13, hsi13, hdx13, hk13⟩ := k13_facts
  have e13 := regs_eq_of hm13 hm1 hk13
  have hrsp1 : rspOf s1.data = fb m0 := by
    show s1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hsp13]; show fb m0 + BitVec.ofInt 64 0 = _; simp
  have hs1 : ∀ p, ¬((fb m0).toNat ≤ p.toNat ∧ p.toNat < (fb m0).toNat + 8) →
      s1.data.dmem.get? p = s.data.dmem.get? p := frame_low hm1 hwf13 hw13
  have hk1 : Kept m0.dmem s1.data.dmem := fun p h ↦ hm1.kept hwf13 p (hI.body.kept p h)
  have hscl1 : NativeRustcVm.Field.ScaledAt s1.data.dmem (sc m0) (Scaled.fill r) :=
    scaledAt_congr hI.scl fun x hx ↦ hs1 _ (by
      rw [toNat_add_ofNat _ _ (by omega)]; omega)
  have hdi : reg s1.data .rdi = sc m0 := (hm1.regs .rdi _ hdi13).trans hI.rbx
  have hpre1 : ScaledMulPre s1.data := by
    unfold ScaledMulPre
    rw [hdi]
    refine ⟨stackOk_call hn hpre.1 hk1 hrsp1 (by decide), fun x hx ↦ hk1 _ ?_, hpre.2.2.2.2.2.1.2,
      ?_⟩
    · exact hpre.2.2.2.2.2.1.1 x hx
    · show _ ∨ _
      rw [eB, show (stackBelow s1.data scaledMulStack).toNat = (fb m0).toNat by
          show (rspOf s1.data - BitVec.ofNat 64 0).toNat = _; rw [hrsp1]; simp]
      simp only [scaledMulStack]
      omega
  refine call_then hpc1 hmul hpre1 fun s2 hpc2 hrsp2 hq ↦ ?_
  obtain ⟨hprod, hso2, hsv2⟩ := hq
  have hKj : ewArg (reg s1.data .rsi) (reg s1.data .rdx) = K[j] := by
    rw [ew_of_loads hm1 hsi13 hdx13]
    show ewOf s.data.dmem (a1 + BitVec.ofNat 64 0) = _
    rw [add_ofNat_zero]
    exact NativeRustcVm.ewOf_of_ewAt hloB
  obtain ⟨hax, hdx⟩ := hprod _ (hdi ▸ hscl1)
  have hmulv : ewArg (reg s2.data .rax) (reg s2.data .rdx) = (Scaled.fill r).mul K[j] := by
    rw [← hKj]
    show ewArg _ _ = (Scaled.fill r).mul ⟨UInt64.ofBitVec (reg s1.data .rsi),
      UInt64.ofBitVec (reg s1.data .rdx)⟩
    rw [hax, hdx]
    rfl
  have hs2 : ∀ p, s2.data.dmem.get? p = s1.data.dmem.get? p := fun p ↦ hso2 p fun h ↦ by
    unfold InRange at h; simp only [scaledMulStack] at h; omega
  have er : ∀ x ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg s2.data x = reg s.data x := by
    intro x hx
    have hc : calleeSaved x = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    exact (hsv2.1 x hc).trans (e13 x hx)
  -- `b14`: the stores
  set a2 := out m0 + BitVec.ofNat 64 (16 * (2 ^ i + j)) with ha2
  have hA2 : (a2).toNat = (out m0).toNat + 16 * (2 ^ i + j) := hOt _ (by omega)
  have hk2 : Kept m0.dmem s2.data.dmem := fun p h ↦ hsv2.2 p (hk1 p h)
  have ap1 : Apart (fb m0) 104 a1 16 := by unfold Apart; omega
  have ap2 : Apart (fb m0) 104 a2 16 := by unfold Apart; omega
  have ap12 : Apart a1 16 a2 16 := by unfold Apart; omega
  have hwf14 : (Env.ofMachine s2.data [(fb m0, 104), (a1, 16), (a2, 16)]).WF := by
    refine Env.wf_of ⟨⟨fun x hx ↦ hk2 _ ((stack96 hpre).2.2 x hx), frame_noWrap (stack96 hpre)⟩,
      ⟨fun x hx ↦ ?_, by show a1.toNat + 16 ≤ _; omega⟩,
      ⟨fun x hx ↦ ?_, by show a2.toNat + 16 ≤ _; omega⟩, trivial⟩ ?_
    · rw [addr_add]; exact hk2 _ (hpre.2.2.2.1.1.1 _ (by omega))
    · rw [addr_add]; exact hk2 _ (hpre.2.2.2.1.1.1 _ (by omega))
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons nofun .nil))
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ap1
        · exact ap2
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        exact ap12
  have hrsp2' : rspOf s2.data = fb m0 + BitVec.ofInt 64 8 := by
    rw [hrsp2, hrsp1]; rfl
  have hm14 : Match (Env.ofMachine s2.data [(fb m0, 104), (a1, 16), (a2, 16)]) pairS s2.data := by
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hrsp2', trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show reg s2.data .r13 = a1 + BitVec.ofInt 64 8
      rw [er .r13 (by simp), hI.r13, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, addr_add]
    · show reg s2.data .r13 + reg s2.data .r12 = a2 + BitVec.ofInt 64 8
      rw [er .r13 (by simp), er .r12 (by simp), hI.r13, hI.r12,
        show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
        addr_add]
      exact addr_eq (by omega)
  refine exec_at (hb14 hp) k14.run hwf14 (by rw [x14]; nofun)
    (by rw [hpc2, Nat.add_assoc, b13_next]) hm14 fun s3 hm3 hpc3 ↦ ?_
  obtain ⟨hw14, hsp14, hr13, hr15, hw1a, hw1b, hw2a, hw2b, hk14⟩ := k14_facts
  have e14 := regs_eq_of hm14 hm3 hk14
  have hs3 := same12' hm3 hwf14 hw14
  -- memory of `s3` against `s`
  have hmem : ∀ p, ¬InRange a1 16 p → ¬InRange a2 16 p →
      ¬((fb m0).toNat ≤ p.toNat ∧ p.toNat < (fb m0).toNat + 8) →
      s3.data.dmem.get? p = s.data.dmem.get? p := fun p h1 h2 h3 ↦ by
    rw [hs3 p h1 h2, hs2, hs1 p h3]
  have hnot1 : ∀ x, x < 16 * len m0 → (x < 16 * j ∨ 16 * j + 16 ≤ x) →
      ¬InRange a1 16 (out m0 + BitVec.ofNat 64 x) := fun x hx h ↦ by
    rw [Sym.inRange_iff (by omega), hA1, hOt _ (by omega)]; omega
  have hnot2 : ∀ x, x < 16 * len m0 → (x < 16 * (2 ^ i + j) ∨ 16 * (2 ^ i + j) + 16 ≤ x) →
      ¬InRange a2 16 (out m0 + BitVec.ofNat 64 x) := fun x hx h ↦ by
    rw [Sym.inRange_iff (by omega), hA2, hOt _ (by omega)]; omega
  have hnotF : ∀ x, x < 16 * len m0 →
      ¬((fb m0).toNat ≤ (out m0 + BitVec.ofNat 64 x).toNat ∧
        (out m0 + BitVec.ofNat 64 x).toNat < (fb m0).toNat + 8) := fun x hx ↦ by
    rw [hOt _ (by omega)]; omega
  have hframe : ∀ x, 16 ≤ x → x < 104 → s3.data.dmem.get? (fb m0 + BitVec.ofNat 64 x) =
      s.data.dmem.get? (fb m0 + BitVec.ofNat 64 x) := fun x h1 h2 ↦
    hmem _ (by rw [Sym.inRange_iff (by omega), hA1, hFt _ h2]; omega)
      (by rw [Sym.inRange_iff (by omega), hA2, hFt _ h2]; omega) (by rw [hFt _ h2]; omega)
  have hbody : BK m0 s3.data := hI.body.step (fun x h1 h2 ↦ hframe x (by omega) (by omega))
    (fun p hp ↦ hmem p (fun h ↦ hp (Or.inl (inRange_sub how (by omega) h)))
      (fun h ↦ hp (Or.inl (inRange_sub how (by omega) h)))
      fun h ↦ hp (out_stack hn (by omega) (by omega)))
    (fun p h ↦ hm3.kept hwf14 p (hsv2.2 p (hm1.kept hwf13 p h)))
  have hloc : LocK m0 s3.data.dmem := hI.loc.congr fun x h1 h2 ↦ hframe x h1 (by omega)
  have hscl : NativeRustcVm.Field.ScaledAt s3.data.dmem (sc m0) (Scaled.fill r) :=
    scaledAt_congr hI.scl fun x hx ↦ by
      have e := toNat_add_ofNat (sc m0) x (by omega)
      refine hmem _ ?_ ?_ ?_
      · rw [Sym.inRange_iff (by omega), hA1, e]; omega
      · rw [Sym.inRange_iff (by omega), hA2, e]; omega
      · rw [e]; omega
  -- the new elements
  have hL : ewArg ((Env.ofMachine s2.data [(fb m0, 104), (a1, 16), (a2, 16)]).load 1 0 8)
      ((Env.ofMachine s2.data [(fb m0, 104), (a1, 16), (a2, 16)]).load 1 (0 + 8) 8) = K[j] := by
    rw [← ewOf_loads]
    show ewOf s2.data.dmem (a1 + BitVec.ofNat 64 0) = _
    rw [add_ofNat_zero, NativeRustcVm.ewOf_congr fun x hx ↦ (hs2 _).trans (hs1 _ (by
      rw [toNat_add_ofNat _ _ (by omega), hA1]; omega))]
    exact NativeRustcVm.ewOf_of_ewAt hloB
  have newlo : EWAt s3.data.dmem a1 (fL r K[j]) := by
    have a := ewAt_of_writes hm3 (r := 1) (o := 0) rfl (by decide) hw1a hw1b
    rw [add_ofNat_zero, eval_xor, eval_xor, eval_load, eval_load, eval_reg, eval_reg,
      ewArg_xor, hL] at a
    rwa [show ewArg ((Env.ofMachine s2.data [(fb m0, 104), (a1, 16), (a2, 16)]).regs .rax)
      ((Env.ofMachine s2.data [(fb m0, 104), (a1, 16), (a2, 16)]).regs .rdx) =
        (Scaled.fill r).mul K[j] from hmulv] at a
  have newhi : EWAt s3.data.dmem a2 ((Scaled.fill r).mul K[j]) := by
    have a := ewAt_of_writes hm3 (r := 2) (o := 0) rfl (by decide) hw2a hw2b
    rw [add_ofNat_zero, eval_reg, eval_reg] at a
    exact hmulv ▸ a
  have hlow : EWsAt s3.data.dmem (out m0) (halfF (fL r) K (j + 1)) := by
    rw [halfF_succ_split _ _ hjK, NativeRustcVm.ewsAt_append, NativeRustcVm.ewsAt_append,
      NativeRustcVm.ewsAt_singleton, lA, List.length_singleton, NativeRustcVm.addr_add]
    refine ⟨ewsAt_congr hloA fun x hx ↦ ?_, newlo, ?_⟩
    · rw [lA] at hx
      exact hmem _ (hnot1 x (by omega) (by omega)) (hnot2 x (by omega) (by omega)) (hnotF x (by omega))
    · refine ewsAt_congr hloC fun x hx ↦ ?_
      simp only [List.length_drop] at hx
      rw [addr_add]
      exact hmem _ (hnot1 _ (by omega) (by omega)) (hnot2 _ (by omega) (by omega))
        (hnotF _ (by omega))
  have hhigh : EWsAt s3.data.dmem (out m0 + BitVec.ofNat 64 (16 * 2 ^ i))
      ((K.take (j + 1)).map (Scaled.fill r).mul) := by
    rw [List.take_add_one, List.getElem?_eq_getElem hjK, Option.toList_some, List.map_append,
      List.map_singleton, NativeRustcVm.ewsAt_append, NativeRustcVm.ewsAt_singleton, lB,
      NativeRustcVm.addr_add]
    refine ⟨ewsAt_congr hI.high fun x hx ↦ ?_, ?_⟩
    · rw [lB] at hx
      rw [addr_add]
      exact hmem _ (hnot1 _ (by omega) (by omega)) (hnot2 _ (by omega) (by omega))
        (hnotF _ (by omega))
    · rw [show 16 * 2 ^ i + 16 * j = 16 * (2 ^ i + j) by ring]; exact newhi
  -- registers and the exit
  have hr15' : reg s3.data .r15 = BitVec.ofNat 64 (2 ^ i - j) - BitVec.ofNat 64 1 := by
    show s3.data.regs.get64 .r15 = _
    rw [hm3.regs .r15 _ hr15]
    show reg s2.data .r15 - BitVec.ofNat 64 1 = _
    rw [er .r15 (by simp), hI.r15]
  have hsub : BitVec.ofNat 64 (2 ^ i - j) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (2 ^ i - (j + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 2 ^ i - j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by decide),
      Nat.mod_eq_of_lt (show 2 ^ i - (j + 1) < 2 ^ 64 by omega)]
    omega
  rw [x14] at hpc3
  simp only [PcOk] at hpc3
  rw [eval_not, eval_cmp_eq] at hpc3
  have hc : ((Sym.bin .sub .W64 (.reg .r15) (.lit 1)).eval
      (Env.ofMachine s2.data [(fb m0, 104), (a1, 16), (a2, 16)]) == (Sym.lit 0).eval
        (Env.ofMachine s2.data [(fb m0, 104), (a1, 16), (a2, 16)])) = decide (j + 1 = 2 ^ i) := by
    show (reg s2.data .r15 - BitVec.ofNat 64 1 == BitVec.ofNat 64 0) = _
    rw [er .r15 (by simp), hI.r15, hsub, ofNat_beq (by omega) (by decide)]
    simp only [decide_eq_decide]; omega
  rw [hc] at hpc3
  have common : ∀ x ∈ [Reg64.rbx, .rbp, .r14], reg s3.data x = reg s.data x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;>
      exact (e14 _ (by simp)).trans (er _ (by simp))
  by_cases hlast : j + 1 = 2 ^ i
  · rw [decide_eq_true hlast] at hpc3
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc3
    refine .done _ (Or.inr ⟨by rw [hpc3, Nat.add_assoc, b14_next], hbody, ?_, hloc, hI.lo, hI.lt,
      (common .rbx (by simp)).trans hI.rbx, (common .rbp (by simp)).trans hI.rbp,
      (common .r14 (by simp)).trans hI.r14, ?_⟩)
    · show s3.data.regs.get64 .rsp = _
      rw [hm3.regs .rsp _ hsp14]; rfl
    · rw [KS_succ m0 (by simp only [plain]; omega) hI.lt, ← rr_eq m0 hI.lt, stepK,
        Array.toList_append, Array.toList_map, Array.toList_map, NativeRustcVm.ewsAt_append,
        List.length_map]
      have h1 := hlow
      rw [hlast, ← hKl, halfF_len] at h1
      have h2 := hhigh
      rw [hlast, ← hKl, List.take_of_length_le (le_refl _)] at h2
      rw [hKl] at h2
      rw [hKl]
      exact ⟨h1, h2⟩
  · rw [decide_eq_false hlast] at hpc3
    simp only [Bool.not_false, ↓reduceIte] at hpc3
    refine .done _ (Or.inl ⟨hpc3.trans (hp.label label_9_at), hbody, ?_, hloc, hI.lo, hI.lt,
      by omega, (common .rbx (by simp)).trans hI.rbx, (common .rbp (by simp)).trans hI.rbp,
      (common .r14 (by simp)).trans hI.r14, ?_, ?_, ?_, hscl, hlow, hhigh⟩)
    · show s3.data.regs.get64 .rsp = _
      rw [hm3.regs .rsp _ hsp14]; rfl
    · rw [e14 .r12 (by simp), er .r12 (by simp)]; exact hI.r12
    · show s3.data.regs.get64 .r13 = _
      rw [hm3.regs .r13 _ hr13]
      show BitVec.ofNat 64 16 + reg s2.data .r13 = _
      rw [er .r13 (by simp), hI.r13, BitVec.add_comm, addr_add]
      exact addr_eq (by omega)
    · rw [hr15', hsub]

end

/-! ## A level -/

public section

section
variable [Labels] {env : Env}

theorem eval_cmp_ult (a b : Sym) :
    (SBool.cmp .ult .W64 a b).eval env = decide ((a.eval env).toNat < (b.eval env).toNat) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  rfl

theorem eval_sub (a b : Sym) : (Sym.bin .sub .W64 a b).eval env = a.eval env - b.eval env := by
  simp [Sym.eval, BinOp.apply]

end

theorem BK.of_mem {m0 st st' : MachineData} (hb : BK m0 st) (h : st'.dmem = st.dmem) : BK m0 st' :=
  ⟨by rw [h]; exact hb.frame, fun p hp ↦ by rw [h]; exact hb.same p hp,
    fun p hp ↦ by rw [h]; exact hb.kept p hp⟩

variable [Host] {k : Nat}

theorem hb8 (hp : Placed code k) : b8.IsInfixAt Host.prog (k + b8Offset) :=
  b8_in_code.trans hp.1 (by simp [b8])
theorem hb9 (hp : Placed code k) : b9.IsInfixAt Host.prog (k + b9Offset) :=
  b9_in_code.trans hp.1 (by simp [b9])
theorem hb10 (hp : Placed code k) : b10.IsInfixAt Host.prog (k + b10Offset) :=
  b10_in_code.trans hp.1 (by simp [b10])
theorem hb11 (hp : Placed code k) : b11.IsInfixAt Host.prog (k + b11Offset) :=
  b11_in_code.trans hp.1 (by simp [b11])
theorem hb12 (hp : Placed code k) : b12.IsInfixAt Host.prog (k + b12Offset) :=
  b12_in_code.trans hp.1 (by simp [b12])
theorem hb15 (hp : Placed code k) : b15.IsInfixAt Host.prog (k + b15Offset) :=
  b15_in_code.trans hp.1 (by simp [b15])

/-- **A level's set-up** (`b9`, `Scaled::fill`, `b10`-`b12`): the `Scaled` of coordinate `i`,
`2^i` pairs. -/
theorem fill_step (hp : Placed code k)
    (hfill : Spec (Labels.label NativeRustcVmX64.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    {m0 : MachineData} (hpre : EqKernelScaledPre m0) (hle : 2 ^ np m0 ≤ len m0) {i : Nat}
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b9Offset)) (hI : OInv m0 i s.data) :
    Eventually (step1 Host.exe)
      (fun s' ↦ s'.pc = Host.addrOf (k + b13Offset) ∧ IInv m0 i 0 s'.data) s := by
  have hn := nums hpre
  have eL : len m0 = (NativeRustcX64.reg m0 .rcx).toNat := rfl
  have eN : np m0 = (NativeRustcX64.reg m0 .rsi).toNat := rfl
  have eB : NativeRustcVm.Field.scaledBytes = 22528 := NativeRustcVm.Field.scaledBytes_val
  have hcxl := (NativeRustcX64.reg m0 .rcx).isLt
  obtain ⟨hpos, hpow⟩ := pow_facts hle hI.lt
  have hilt := hI.lt
  have hilo := hI.lo
  have hfb := hn.fbv; have hrsp0 := hn.rsp; have htop := hn.top; have hpw := hn.pw
  have hps := hn.ps; have hcs := hn.cs; have hcw := hn.cw; have how := hn.ow; have hos := hn.os
  have hpi : 2 ^ i < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by have := hn.np64; omega)
  obtain ⟨-, -, -, -, -, -, -, -, x9, x10, x11, x12, -, -, -, -, -, -⟩ := exits
  set a := pt m0 + BitVec.ofNat 64 (16 * i) with ha
  have hA : a.toNat = (pt m0).toNat + 16 * i := toNat_add_ofNat _ _ (by omega)
  have hwf9 : (Env.ofMachine s.data [(fb m0, 96 + 8), (a, 16)] (fun _ ↦ 0)
      (Host.addrOf (k + b10Offset)).toBitVec).WF := by
    refine wf_two (stack96 hpre) hI.body.kept ⟨fun x hx ↦ ?_, by show a.toNat + 16 ≤ _; omega⟩ ?_
    · rw [addr_add]; exact hI.body.kept _ (hpre.2.2.1.1.1 _ (by omega))
    · show (fb m0).toNat + (96 + 8) ≤ a.toNat ∨ a.toNat + 16 ≤ (fb m0).toNat; omega
  have hm9 : Match (Env.ofMachine s.data [(fb m0, 96 + 8), (a, 16)] (fun _ ↦ 0)
      (Host.addrOf (k + b10Offset)).toBitVec) (elemS 96 (.reg .rbp) 0) s.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hI.rsp, trivial⟩ trivial trivial ⟨?_, trivial⟩
    show reg s.data .rbp = a + BitVec.ofInt 64 ((0 : Nat) : Int)
    rw [hI.rbp, BitVec.ofInt_natCast, add_ofNat_zero]
  refine exec_at (hb9 hp) k9.run hwf9 (fun _ _ ↦ rfl) hpc hm9 fun s1 hm1 hpc1 ↦ ?_
  rw [x9] at hpc1
  obtain ⟨hw9, hsp9, hdi9, hsi9, hdx9, hk9⟩ := k9_facts
  have e9 := regs_eq_of hm9 hm1 hk9
  have hrsp1 : rspOf s1.data = fb m0 := by
    show s1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hsp9]; show fb m0 + BitVec.ofInt 64 0 = _; simp
  have hs1 := frame_low hm1 hwf9 hw9
  have hk1 : Kept m0.dmem s1.data.dmem := fun p h ↦ hm1.kept hwf9 p (hI.body.kept p h)
  have hb1 : BK m0 s1.data := hI.body.step
    (fun x h1 h2 ↦ hs1 _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega))
    (fun p hp ↦ hs1 p fun h ↦ hp (out_stack hn (by omega) (by omega))) (fun p h ↦ hm1.kept hwf9 p h)
  have hdi : reg s1.data .rdi = sc m0 := (hm1.regs .rdi _ hdi9).trans hI.rbx
  have hr : ewArg (reg s1.data .rsi) (reg s1.data .rdx) = rr m0 i := by
    rw [ew_of_loads hm1 hsi9 hdx9, rr_eq m0 hI.lt, ← hI.body.coord hn hI.lt]
    show ewOf s.data.dmem (a + BitVec.ofNat 64 0) = _
    rw [add_ofNat_zero]
  have hpre1 : ScaledFillPre s1.data := by
    unfold ScaledFillPre
    rw [hdi]
    refine ⟨stackOk_call hn hpre.1 hk1 hrsp1 (by decide), ⟨fun x hx ↦ hk1 _ (hpre.2.2.2.2.2.1.1 x hx),
      hpre.2.2.2.2.2.1.2⟩, ?_⟩
    show _ ∨ _
    rw [eB, show (stackBelow s1.data scaledFillStack).toNat = (fb m0).toNat - 176 by
      show (stackBelow s1.data 176).toNat = _
      rw [stackBelow_toNat (by rw [hrsp1]; omega), hrsp1]]
    simp only [scaledFillStack]
    omega
  refine call_then hpc1 hfill hpre1 fun s2 hpc2 hrsp2 hq ↦ ?_
  obtain ⟨hsc, hch, hsv⟩ := hq
  rw [hdi, hr] at hsc
  obtain ⟨hb2, hfr2⟩ := BK.call hn hb1 hrsp1 (Sc := scaledFillStack) (by decide)
    (R := InRange (sc m0) NativeRustcVm.Field.scaledBytes) (fun p h ↦ Or.inr h)
    (by rw [hdi] at hch; exact hch) hsv.2
  have er : ∀ x ∈ [Reg64.rbx, .rbp, .r12, .r14], reg s2.data x = reg s.data x := by
    intro x hx
    have hc : calleeSaved x = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> rfl
    refine (hsv.1 x hc).trans (e9 x ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  have hrsp2' : rspOf s2.data = fb m0 + BitVec.ofInt 64 8 := by rw [hrsp2, hrsp1]; rfl
  have hker2 : EWsAt s2.data.dmem (out m0) (KS m0 i).toList := by
    refine ewsAt_congr (ewsAt_congr hI.ker fun x hx ↦ hs1 _ ?_) fun x hx ↦ hch _ ?_
    · rw [length_KS m0 hI.lo hI.lt] at hx
      rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [length_KS m0 hI.lo hI.lt] at hx
      have e := toNat_add_ofNat (out m0) x (by omega)
      rintro (h | h)
      · rw [hdi, eB, Sym.inRange_iff (by omega), e] at h
        have := hn.co; omega
      · have := callee_range hn hrsp1 (by decide) h
        rw [e] at this; omega
  have hloc2 : LocK m0 s2.data.dmem := hI.loc.congr fun x h1 h2 ↦ by
    rw [hfr2 x (by omega)]; exact hs1 _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  -- `b10`-`b12`
  have hwf := mid_wf hpre hb2
  refine exec_at (hb10 hp) k10.run hwf (by rw [x10]; nofun)
    (by rw [hpc2, Nat.add_assoc, b9_next]) (mid_match hrsp2') fun s3 hm3 hpc3 ↦ ?_
  rw [x10] at hpc3
  simp only [PcOk] at hpc3
  rw [eval_cmp_ult] at hpc3
  have h12 : (Sym.reg .r12).eval (frameEnv m0 s2.data 96) = NativeRustcX64.reg m0 .rcx :=
    (er .r12 (by simp)).trans hI.r12
  have h14 : (Sym.reg .r14).eval (frameEnv m0 s2.data 96) = BitVec.ofNat 64 (2 ^ i) :=
    (er .r14 (by simp)).trans hI.r14
  rw [h12, h14, toNat_ofNat_lt hpi] at hpc3
  rw [show decide ((NativeRustcX64.reg m0 .rcx).toNat < 2 ^ i) = false by
    simp only [decide_eq_false_iff_not]; omega] at hpc3
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc3
  refine exec_at (hb11 hp) k11.run hwf (by rw [x11]; nofun)
    (by rw [hpc3, Nat.add_assoc, b10_next]) hm3 fun s4 hm4 hpc4 ↦ ?_
  have hcnt : cntS.eval (frameEnv m0 s2.data 96) = BitVec.ofNat 64 (2 ^ i) := by
    have h12' : (frameEnv m0 s2.data 96).regs .r12 = NativeRustcX64.reg m0 .rcx := h12
    have h14' : (frameEnv m0 s2.data 96).regs .r14 = BitVec.ofNat 64 (2 ^ i) := h14
    have hsub' : BinOp.apply .sub .W64 (NativeRustcX64.reg m0 .rcx) (BitVec.ofNat 64 (2 ^ i)) =
        BitVec.ofNat 64 (len m0 - 2 ^ i) := by
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, toNat_ofNat_lt hpi, toNat_ofNat_lt (by omega),
        show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
      omega
    have hult : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (len m0 - 2 ^ i))
        (BitVec.ofNat 64 (2 ^ i)) = false := by
      show (low .W64 (BitVec.ofNat 64 (len m0 - 2 ^ i))).ult (low .W64 (BitVec.ofNat 64 (2 ^ i))) = false
      rw [low_W64, low_W64, BitVec.ult, toNat_ofNat_lt hpi,
        toNat_ofNat_lt (show len m0 - 2 ^ i < 2 ^ 64 by omega)]
      exact decide_eq_false (by omega)
    simp only [cntS, Sym.eval, SBool.eval, h12', h14', hsub', hult, Bool.not_false, ↓reduceIte]
  rw [x11] at hpc4
  simp only [PcOk] at hpc4
  rw [eval_test, hcnt, ofNat_beq hpi (by decide)] at hpc4
  rw [show decide (2 ^ i = 0) = false by simp only [decide_eq_false_iff_not]; omega] at hpc4
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc4
  refine exec_at (hb12 hp) k12.run hwf (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := exits; rw [h]; nofun)
    (by rw [hpc4, Nat.add_assoc, b11_next]) hm4 fun s5 hm5 hpc5 ↦ ?_
  obtain ⟨hmem12, hsp12, hr15, hr12, hr13, -, -, -, -, hk12⟩ := k12_out
  rw [x12] at hpc5
  simp only [PcOk] at hpc5
  have hdm : s5.data.dmem = s2.data.dmem := hm5.dmem_eq hwf hmem12
  have e12 := regs_eq_of (mid_match hrsp2') hm5 hk12
  refine .done _ ⟨by rw [hpc5, Nat.add_assoc, b12_next], hb2.of_mem hdm, ?_, by rw [hdm]; exact hloc2,
    hI.lo, hI.lt, hpos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show s5.data.regs.get64 .rsp = _
    rw [hm5.regs .rsp _ hsp12]; rfl
  · rw [e12 .rbx (by simp), er .rbx (by simp)]; exact hI.rbx
  · rw [e12 .rbp (by simp), er .rbp (by simp)]; exact hI.rbp
  · rw [e12 .r14 (by simp), er .r14 (by simp)]; exact hI.r14
  · show s5.data.regs.get64 .r12 = _
    rw [hm5.regs .r12 _ hr12, eval_shl_lit _ (by decide), h14]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, toNat_ofNat_lt hpi]
    rw [toNat_ofNat_lt (by omega)]
    omega
  · show s5.data.regs.get64 .r13 = _
    rw [hm5.regs .r13 _ hr13, eval_load, load_word (r := 0) (o := 24) hloc2.outw,
      UInt64.toBitVec_ofBitVec]
  · show s5.data.regs.get64 .r15 = _
    rw [hm5.regs .r15 _ hr15, hcnt]
    rfl
  · rw [hdm]; exact hsc
  · rw [halfF_zero, hdm]; exact hker2
  · simp only [List.take_zero, List.map_nil]; exact NativeRustcVm.ewsAt_nil _ _

/-- **A level's pairs.** -/
theorem inner (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    {m0 : MachineData} (hpre : EqKernelScaledPre m0) (hle : 2 ^ np m0 ≤ len m0) {i : Nat}
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b13Offset)) (hI : IInv m0 i 0 s.data) :
    Eventually (step1 Host.exe)
      (fun s' ↦ s'.pc = Host.addrOf (k + b15Offset) ∧ RInv m0 i s'.data) s := by
  refine Sym.loop (fun n s ↦ ∃ j, 2 ^ i - j = n ∧ s.pc = Host.addrOf (k + b13Offset) ∧
    IInv m0 i j s.data) (fun n s ⟨j, hn, hpc, hI⟩ ↦ ?_) ⟨0, rfl, hpc, hI⟩
  refine Eventually.mono (pair hp hmul hpre hle hpc hI) fun s' h ↦ ?_
  rcases h with ⟨hpc', hI'⟩ | h
  · exact Or.inr ⟨2 ^ i - (j + 1), by have := hI'.jlt; omega, j + 1, rfl, hpc', hI'⟩
  · exact Or.inl h

/-- **A level's end** (`b15`, `b8`): the next level's head, or the last level done. -/
theorem level_end (hp : Placed code k) {m0 : MachineData} (hpre : EqKernelScaledPre m0) {i : Nat}
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b15Offset)) (hI : RInv m0 i s.data) :
    Eventually (step1 Host.exe) (fun s' ↦
      (s'.pc = Host.addrOf (k + b9Offset) ∧ OInv m0 (i + 1) s'.data) ∨
      (s'.pc = Host.addrOf (k + b17Offset) ∧ DInv m0 s'.data)) s := by
  have hn := nums hpre
  have hilt := hI.lt
  have hpw := hn.pw
  have h64 := hn.np64
  have hwf := mid_wf hpre hI.body
  obtain ⟨-, -, -, -, -, -, -, x8, -, -, -, -, -, -, x15, -, -, -⟩ := exits
  obtain ⟨hm15, hsp15, -, -, -, -, -, -, -, -, -, -, -, -, hk15, -, -⟩ := kret_facts
  refine exec_at (hb15 hp) k15.run hwf (by rw [x15]; nofun) hpc (mid_match hI.rsp)
    fun s1 hm1 hpc1 ↦ ?_
  rw [x15] at hpc1
  simp only [PcOk] at hpc1
  rw [hk15] at hm1
  refine exec_at (hb8 hp) k8.run hwf (by rw [x8]; nofun) (hpc1.trans (hp.label label_10_at)) hm1
    fun s2 hm2 hpc2 ↦ ?_
  have hd1 : s1.data.dmem = s.data.dmem := hm1.dmem_eq hwf rfl
  obtain ⟨hmem8, hsp8, hbp8, h128, h138, h148, hk8⟩ := k8_facts
  have hdm : s2.data.dmem = s.data.dmem := hm2.dmem_eq hwf hmem8
  rw [x8] at hpc2
  simp only [PcOk] at hpc2
  have hbp : (Sym.bin .add .W64 (.lit 16) (.reg .rbp)).eval (frameEnv m0 s.data 96) =
      pt m0 + BitVec.ofNat 64 (16 * (i + 1)) := by
    rw [eval_add, eval_lit, eval_reg]
    show _ + reg s.data .rbp = _
    rw [hI.rbp, BitVec.add_comm, addr_add]
    exact addr_eq (by omega)
  rw [eval_cmp_eq, hbp, eval_load, load_word (r := 0) (o := 32) hI.loc.pend, UInt64.toBitVec_ofBitVec,
    beq_add_left, ofNat_beq (by omega) (by omega)] at hpc2
  have hb2 : BK m0 s2.data := hI.body.of_mem hdm
  have hrsp2 : rspOf s2.data = fb m0 + BitVec.ofInt 64 8 := by
    show s2.data.regs.get64 .rsp = _; rw [hm2.regs .rsp _ hsp8]; rfl
  by_cases hlast : i + 1 = np m0
  · rw [decide_eq_true (by omega)] at hpc2
    simp only [↓reduceIte] at hpc2
    refine .done _ (Or.inr ⟨hpc2.trans (hp.label label_11_at), hb2, hrsp2, by rw [hdm]; exact hI.loc,
      by rw [hdm, ← hlast]; exact hI.ker⟩)
  · rw [decide_eq_false (by omega)] at hpc2
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc2
    refine .done _ (Or.inl ⟨by rw [hpc2, Nat.add_assoc, b8_next], hb2, hrsp2, by rw [hdm]; exact hI.loc,
      by have := hI.lo; omega, by omega, ?_, ?_, ?_, ?_, by rw [hdm]; exact hI.ker⟩)
    · show s2.data.regs.get64 .rbx = _
      rw [hm2.regs .rbx (.reg .rbx) (by
        have := List.all_eq_true.mp hk8 .rbx (by simp)
        simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2.trans rfl)]
      exact hI.rbx
    · show s2.data.regs.get64 .rbp = _
      rw [hm2.regs .rbp _ hbp8]; exact hbp
    · show s2.data.regs.get64 .r14 = _
      rw [hm2.regs .r14 _ h148, eval_add, eval_reg]
      show reg s.data .r14 + reg s.data .r14 = _
      rw [hI.r14, ← BitVec.ofNat_add, Nat.pow_succ]
      exact congrArg _ (by omega)
    · show s2.data.regs.get64 .r12 = _
      rw [hm2.regs .r12 _ h128, eval_load, load_word (r := 0) (o := 40) hI.loc.lenw,
        UInt64.toBitVec_ofBitVec]

/-- **The levels past the eighth.** -/
theorem levels (hp : Placed code k)
    (hfill : Spec (Labels.label NativeRustcVmX64.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    {m0 : MachineData} (hpre : EqKernelScaledPre m0) (hle : 2 ^ np m0 ≤ len m0) {i : Nat}
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b9Offset)) (hI : OInv m0 i s.data) :
    Eventually (step1 Host.exe)
      (fun s' ↦ s'.pc = Host.addrOf (k + b17Offset) ∧ DInv m0 s'.data) s := by
  refine Sym.loop (fun n s ↦ ∃ i, np m0 - i = n ∧ s.pc = Host.addrOf (k + b9Offset) ∧
    OInv m0 i s.data) (fun n s ⟨i, hn, hpc, hI⟩ ↦ ?_) ⟨i, rfl, hpc, hI⟩
  refine Eventually.bind (fill_step hp hfill hpre hle hpc hI) fun s1 ⟨hpc1, hI1⟩ ↦
    Eventually.bind (inner hp hmul hpre hle hpc1 hI1) fun s2 ⟨hpc2, hI2⟩ ↦
      Eventually.mono (level_end hp hpre hpc2 hI2) fun s3 h ↦ ?_
  rcases h with ⟨hpc3, hI3⟩ | h
  · exact Or.inr ⟨np m0 - (i + 1), by have := hI.lt; have := hI3.lt; omega, i + 1, rfl, hpc3, hI3⟩
  · exact Or.inl h

end

end NativeRustcVmX64.Field.EqKernelScaled
