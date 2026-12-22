module

public import NativeRustcVmX64.Whir.BasisWEval.Defs

/-!
# `BasisW::eval`: the invariants and the steps they share (x86-64)

`Base m0 ba o d`: the frame (RSP at offset `o`) and the words every later block reads from it:
the output's address (`32`), the point (`40`, `48`), the layout's address (`72`). `Acc W`: the
running sum over the weights `W` at `24`, `64`, the next scale's address R13, the scales' end
RBP.

A block run from a state of the frame (`In.block`) keeps the frame and the words it misses
(`FW.block`); a call keeps the frame's words above its call slot and outside its output
(`FW.call`). The callees' arguments: inputs readable and apart from a callee's stack
(`In.argIn`, `In.argSlice`), the callee's stack (`In.stackOk_at`), the frame's `Option<EW>` at
`80` (`In.optOut`), the two argument words at `8`, `16` (`In.argsOk`, `stackArg_of`).
-/

namespace NativeRustcVmX64.Whir.BasisWEval

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model LeanVM.Parameters
open NativeRustcVmX64.Transcript NativeRustcVm.Whir NativeRustcVm.Layout NativeRustcVm.Ring
open NativeRustcVm.KeccakGkr (KeccakOutAt outBytes)
open NativeRustcVm.Transcript (off off_add off_off off_zero toNat_off bytesAt_congr OptEWAt)
open LeanVM.Protocol.Verifier (qkeccak Placement)

@[expose] public section

/-- **The frame and the words every later block reads.** -/
structure Base (m0 : MachineData) (ba : BasisAddrs) (o : Nat) (d : MachineData) : Prop where
  fr : Fb m0 o d
  w40 : FW m0 d 40 (reg m0 .rdx)
  w48 : FW m0 d 48 (reg m0 .rcx)
  w72 : FW m0 d 72 ba.layout

/-- The state owned by the caller after entering the claims loop. -/
structure Outer (m0 : MachineData) (ba : BasisAddrs) (o : Nat) (d : MachineData) : Prop where
  base : Base m0 ba o d
  w32 : FW m0 d 32 (sA ba ba.count)
  w64 : FW m0 d 64 (reg m0 .rdi)
  w232 : FW m0 d 232 (reg m0 .rsi)

/-- The two saved limbs, the low limb's frame word, and the next scale. -/
structure Acc (m0 : MachineData) (ba : BasisAddrs) (b : BasisW) (W : Array EW) (d : MachineData) : Prop where
  w56 : FW m0 d 56 (dot b.scales W).c0.toBitVec
  r15 : reg d .r15 = (dot b.scales W).c1.toBitVec
  r13 : reg d .r13 = (dot b.scales W).c2.toBitVec
  rbp : reg d .rbp = sA ba (min W.size ba.count)

abbrev FE (m0 d : MachineData) (o : Nat) (x : EW) : Prop :=
  NativeRustcVm.EWAt d.dmem (off (fb m0) o) x

end

public section

variable {m0 : MachineData} {ba : BasisAddrs} {b : BasisW} {v : Vals}

theorem N_ge : 336 ≤ basisWEvalStack := by unfold basisWEvalStack; omega

/-! ## Frame words -/

section
variable {d d' : MachineData} {o : Nat} {w : BitVec 64}

/-- A frame word kept where its bytes are. -/
theorem FW.keep (h : FW m0 d o w)
    (hk : ∀ i < 8, d'.dmem.get? (off (fb m0) (o + i)) = d.dmem.get? (off (fb m0) (o + i))) :
    FW m0 d' o w :=
  bytesAt_congr h fun i hi ↦ by
    have hi' : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
    rw [off_add]
    exact hk i hi'

/-- A frame word kept by a block that misses it. -/
theorem FW.block [Kraken.Labels] {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}
    {o' : Nat} (h : FW m0 d o w) (hwf : (envB m0 d rest ret).WF)
    (hm : Match (envB m0 d rest ret) S d') (hmid : MidOk 336 o' slots S = true)
    (ho : o + 8 ≤ 344) (hmiss : missW o S = true) : FW m0 d' o w :=
  wordAt_block hwf hm (writesIn_of_mid hmid) ho hmiss h

/-- A frame word kept by a call at offset `c ≤ o`, its output at `lo` (`len` bytes) apart. -/
theorem FW.call {c lo len : Nat} (h : FW m0 d o w)
    (hk : ∀ j, c ≤ j → j < 336 + 8 → (j < lo ∨ lo + len ≤ j) →
      d'.dmem.get? (off (fb m0) j) = d.dmem.get? (off (fb m0) j))
    (hc : c ≤ o) (ho : o + 8 ≤ 344) (hl : o + 8 ≤ lo ∨ lo + len ≤ o) : FW m0 d' o w :=
  h.keep fun i hi ↦ hk _ (by omega) (by omega) (by omega)

/-- A frame word a block stored. -/
theorem FW.wrote [Kraken.Labels] {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}
    (hm : Match (envB m0 d rest ret) S d') (ho : o + 8 ≤ 344) {s : Sym}
    (hw : wrote S 0 o s = true) (hv : s.eval (envB m0 d rest ret) = w) : FW m0 d' o w := by
  have := wordAt_wrote hm ho hw
  rwa [hv] at this

/-- A frame word loaded. -/
theorem FW.load [Kraken.Labels] {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} (h : FW m0 d o w) :
    (envB m0 d rest ret).load 0 o 8 = w :=
  load_fw h

/-- A frame word read. -/
theorem FW.wordOf (h : FW m0 d o w) : (NativeRustcVm.wordOf d.dmem (off (fb m0) o)).toBitVec = w := by
  rw [NativeRustcVm.wordOf_of_wordAt h]

end

/-! ## Blocks -/

/-- **A block** from a state of the frame: the frame at the block's end, RSP at `o'`. -/
theorem In.block [Host] (h : In m0 ba b v) {o o' : Nat} {d : MachineData} (hf : Fb m0 o d)
    {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} (hwf : (envB m0 d rest ret).WF)
    {ds : List Directive} {j : Nat} (hk : ds.IsInfixAt Host.prog j) {S S' : SState} {x : Exit}
    (hx : exec ds S = some (S', x))
    (hret : ∀ l, x = .call l → ret = (Host.addrOf (j + ds.length)).toBitVec)
    (hm : Match (envB m0 d rest ret) S d) (hmid : MidOk 336 o' slots S' = true)
    (h0 : ∀ w ∈ S'.mem, w.r = 0) {R : MachineState → Prop}
    (cont : ∀ st : MachineState, Match (envB m0 d rest ret) S' st.data →
      PcOk (envB m0 d rest ret) x (Host.addrOf (j + ds.length)) st → Fb m0 o' st.data →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf j⟩ :=
  exec_then hk hx hwf hret hm fun st hm' hpc ↦
    cont st hm' hpc (hf.block0 h.stackOk N_ge hwf hm' hmid slots_le h0)

/-- The block's `MidOk` gives its writes in region 0. -/
theorem h0_of_nil {S : SState} (h : S.mem = []) : ∀ w ∈ S.mem, w.r = 0 := by
  rw [h]; simp

/-- `Base` after a block that misses its words. -/
theorem Base.block [Kraken.Labels] {o o' : Nat} {d d' : MachineData} {rest : List (BitVec 64 × Nat)}
    {ret : BitVec 64} {S : SState} (hb : Base m0 ba o d) (hf : Fb m0 o' d')
    (hwf : (envB m0 d rest ret).WF) (hm : Match (envB m0 d rest ret) S d')
    (hmid : MidOk 336 o' slots S = true) {ls : List Nat} (hmiss : missWs ls S = true)
    (h40 : 40 ∈ ls) (h48 : 48 ∈ ls) (h72 : 72 ∈ ls) : Base m0 ba o' d' := by
  have hw := missWs_spec hmiss
  exact ⟨hf, hb.w40.block hwf hm hmid (by omega) (hw 40 h40),
    hb.w48.block hwf hm hmid (by omega) (hw 48 h48),
    hb.w72.block hwf hm hmid (by omega) (hw 72 h72)⟩

/-- `Base` after a block without writes. -/
theorem Base.nil [Kraken.Labels] {o o' : Nat} {d d' : MachineData} {rest : List (BitVec 64 × Nat)}
    {ret : BitVec 64} {S : SState} (hb : Base m0 ba o d) (hf : Fb m0 o' d')
    (hwf : (envB m0 d rest ret).WF) (hm : Match (envB m0 d rest ret) S d') (hmem : S.mem = []) :
    Base m0 ba o' d' := by
  have hd : d'.dmem = d.dmem := hm.dmem_eq hwf hmem
  exact ⟨hf, by unfold FW; rw [hd]; exact hb.w40,
    by unfold FW; rw [hd]; exact hb.w48, by unfold FW; rw [hd]; exact hb.w72⟩

/-- A frame word after a block without writes. -/
theorem FW.nil [Kraken.Labels] {o : Nat} {d d' : MachineData} {rest : List (BitVec 64 × Nat)}
    {ret : BitVec 64} {S : SState} {w : BitVec 64} (h : FW m0 d o w)
    (hwf : (envB m0 d rest ret).WF) (hm : Match (envB m0 d rest ret) S d') (hmem : S.mem = []) :
    FW m0 d' o w := by
  unfold FW; rw [hm.dmem_eq hwf hmem]; exact h

/-- `Base` across a call whose result is outside its three frame words. -/
theorem Base.call {o o' c lo len : Nat} {d d' : MachineData} (hb : Base m0 ba o d)
    (hf : Fb m0 o' d')
    (hk : ∀ j, c ≤ j → j < 336 + 8 → (j < lo ∨ lo + len ≤ j) →
      d'.dmem.get? (off (fb m0) j) = d.dmem.get? (off (fb m0) j))
    (hc : c ≤ 40) (hl : 80 ≤ lo ∨ lo + len ≤ 40) : Base m0 ba o' d' :=
  ⟨hf, hb.w40.call hk (by omega) (by omega) (by omega),
    hb.w48.call hk (by omega) (by omega) (by omega),
    hb.w72.call hk (by omega) (by omega) (by omega)⟩

/-! ## Callees -/

section
variable {o : Nat} {d : MachineData}

theorem In.rsp_toNat [Kraken.Labels] (h : In m0 ba b v) (hf : Fb m0 o d) (ho : o < 344) :
    (rspOf d).toNat = (rspOf m0).toNat - 336 + o := by
  rw [hf.frame.sp]
  exact fb_off_toNat (j := o) h.stackOk N_ge ho

/-- RSP at offset `o` is `336 - o` below the entry's. -/
theorem In.rsp_eq [Kraken.Labels] (h : In m0 ba b v) (hf : Fb m0 o d) (ho : o ≤ 336) :
    rspOf d = stackBelow m0 (336 - o) := by
  apply BitVec.eq_of_toNat_eq
  have := h.hN
  have := N_ge
  rw [h.rsp_toNat hf (by omega), stackBelow_toNat (by omega)]
  omega

/-- A callee's stack, RSP at the frame's offset `o`. -/
theorem In.stackOk_at [Kraken.Labels] (h : In m0 ba b v) (hf : Fb m0 o d) (ho : o ≤ 336) {Nc : Nat}
    (hle : 336 - o + Nc ≤ basisWEvalStack) : StackOk d Nc :=
  NativeRustcVmX64.Transcript.stackOk_callee h.stackOk hf.frame.kept (h.rsp_eq hf ho) hle

/-- An input, for a callee called at the frame's offset `o`. -/
theorem In.argIn [Kraken.Labels] (h : In m0 ba b v) (hf : Fb m0 o d) (ho : o ≤ 336) {Nc : Nat}
    (hle : 336 - o + Nc ≤ basisWEvalStack) {a : BitVec 64} {n : Nat}
    (ha : WhirIn m0 a n basisWEvalStack) : WhirIn d a n Nc :=
  whirIn_callee ha h.stackOk hf.frame.kept (h.rsp_eq hf ho) hle

/-- The frame's `Option<EW>` at `200`, for a callee called at the frame's offset `0` with two
argument words. -/
theorem In.optOut [Kraken.Labels] (h : In m0 ba b v) (hf : Fb m0 0 d) {Nc : Nat}
    (hle : 336 + Nc ≤ basisWEvalStack) : OptOutOk d (off (fb m0) 200) Nc 2 := by
  have hS := h.stackOk
  have hN := h.hN
  have e2 := N_ge
  have hfb := stackBelow_toNat (m := m0) (n := 336) (by omega)
  have hsp := h.rsp_toNat hf (by omega)
  have h80 : (off (fb m0) 200).toNat = (rspOf m0).toNat - 336 + 200 :=
    fb_off_toNat hS N_ge (by omega)
  refine ⟨⟨fun i hi ↦ ?_, ?_⟩, ?_, ?_⟩
  · rw [off_add]
    exact h.frame_mapped hf.frame.kept _ (by omega)
  · show (off (fb m0) 200).toNat + 32 ≤ 2 ^ 64
    have := hS.2.1; omega
  · show NativeRustcVm.Apart _ _ _ _
    unfold NativeRustcVm.Apart
    rw [stackBelow_toNat (by omega), hsp, h80]
    omega
  · show NativeRustcVm.Apart _ _ _ _
    unfold NativeRustcVm.Apart
    have e8 : (rspOf d + 8#64).toNat = (rspOf d).toNat + 8 := by
      rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl]
      have := hS.2.1
      omega
    rw [e8, hsp, h80]
    omega

/-- The argument words, for a callee called at the frame's offset `0`. -/
theorem In.argsOk [Kraken.Labels] (h : In m0 ba b v) (hf : Fb m0 0 d) : ArgsOk d 2 := by
  have hS := h.stackOk
  have hN := h.hN
  have e2 := N_ge
  have hsp := h.rsp_toNat hf (by omega)
  have e : rspOf d + 8#64 = off (fb m0) 8 := by
    simp only [hf.frame.sp, off_add, Nat.zero_add]
  refine ⟨fun i hi ↦ ?_, by have := hS.2.1; omega⟩
  rw [e, off_add]
  exact h.frame_mapped hf.frame.kept _ (by omega)

/-- Argument word `i`, at the frame's `8 + 8 i`. -/
theorem stackArg_of (hf : Fb m0 0 d) {i : Nat} {w : BitVec 64} (hw : FW m0 d (8 + 8 * i) w) :
    stackArg d i = w := by
  unfold stackArg
  simp only [hf.frame.sp, off_add, Nat.zero_add]
  exact hw.wordOf

end

/-! ## Callee results -/

theorem FE.words {d : MachineData} {o : Nat} {x : EW} (h : FE m0 d o x) :
    FW m0 d o x.c0.toBitVec ∧ FW m0 d (o + 8) x.c1.toBitVec ∧ FW m0 d (o + 16) x.c2.toBitVec := by
  obtain ⟨h0, h1, h2⟩ := NativeRustcVm.Transcript.ewAt_iff.mp h
  exact ⟨h0, by unfold FW; rwa [← off_off], by unfold FW; rwa [← off_off]⟩

theorem FE.of_words {d : MachineData} {o : Nat} {x : EW} (h0 : FW m0 d o x.c0.toBitVec)
    (h1 : FW m0 d (o + 8) x.c1.toBitVec) (h2 : FW m0 d (o + 16) x.c2.toBitVec) : FE m0 d o x := by
  refine NativeRustcVm.Transcript.ewAt_iff.mpr ⟨h0, ?_, ?_⟩
  · rw [off_off]; exact h1
  · rw [off_off]; exact h2

/-- A successful weight call leaves the cubic element just past the option tag. -/
theorem optSome {d : MachineData} {x : EW} (h : OptEWAt d.dmem (off (fb m0) 200) (some x)) :
    FW m0 d 200 1#64 ∧ FE m0 d 208 x := by
  refine ⟨h.1, ?_⟩
  unfold FE
  rw [← off_off (fb m0) 200 8]; exact h.2

/-- The tag word's low half `1`: `cmpl $1; jne` not taken. -/
theorem tag_false [Kraken.Labels] {d : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    (h : FW m0 d 200 1#64) : cTag.eval (envB m0 d rest ret) = false := by
  have : (envB m0 d rest ret).load 0 200 4 = BitVec.ofNat 64 (1 : UInt64).toNat :=
    load4_of_tag (w := 1) (.inr rfl) (by
      show NativeRustcVm.WordAt d.dmem (off (fb m0) 200) 1
      exact h)
  simp only [cTag, SBool.eval, Sym.eval, this]
  decide
theorem In.cScale [Kraken.Labels] (h : In m0 ba b v) {d : MachineData} {j : Nat}
    (hr : reg d .rbp = sA ba (min j ba.count)) (hc : reg d .rcx = sA ba ba.count) :
    cScale.eval (envB m0 d [] 0) = decide (ba.count ≤ j) := by
  change CmpOp.apply .eq .W64 (reg d .rbp) (reg d .rcx) = _
  simpa only [sA, CmpOp.apply, low_W64, hr, hc] using h.scale_beq j

/-- The weight's sum: the three components are xored independently. -/
theorem xor_eval [Kraken.Labels] {env : Env} {a b : Sym} {x y : UInt64} (ha : a.eval env = x.toBitVec)
    (hb : b.eval env = y.toBitVec) : (Sym.bin .xor .W64 a b).eval env = (x ^^^ y).toBitVec := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ha, hb, UInt64.toBitVec_xor]



/-- Reassemble a field element from the three word stores of a symbolic block. -/
theorem FE.wrote [Kraken.Labels] {d d' : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S : SState} {o : Nat} {x : EW} {a0 a1 a2 : Sym}
    (hm : Match (envB m0 d rest ret) S d') (ho : o + 24 ≤ 344)
    (w0 : wrote S 0 o a0 = true) (w1 : wrote S 0 (o + 8) a1 = true)
    (w2 : wrote S 0 (o + 16) a2 = true)
    (h0 : a0.eval (envB m0 d rest ret) = x.c0.toBitVec)
    (h1 : a1.eval (envB m0 d rest ret) = x.c1.toBitVec)
    (h2 : a2.eval (envB m0 d rest ret) = x.c2.toBitVec) : FE m0 d' o x :=
  FE.of_words (FW.wrote hm (by omega) w0 h0) (FW.wrote hm (by omega) w1 h1)
    (FW.wrote hm (by omega) w2 h2)

theorem FE.block [Kraken.Labels] {d d' : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S : SState} {o o' : Nat} {x : EW} (h : FE m0 d o x) (hwf : (envB m0 d rest ret).WF)
    (hm : Match (envB m0 d rest ret) S d') (hmid : MidOk 336 o' slots S = true)
    (ho : o + 24 ≤ 344) {ls : List Nat} (hmiss : missWs ls S = true)
    (h0 : o ∈ ls) (h1 : o + 8 ∈ ls) (h2 : o + 16 ∈ ls) : FE m0 d' o x := by
  obtain ⟨w0, w1, w2⟩ := h.words
  have hw := missWs_spec hmiss
  exact FE.of_words (w0.block hwf hm hmid (by omega) (hw _ h0))
    (w1.block hwf hm hmid (by omega) (hw _ h1)) (w2.block hwf hm hmid (by omega) (hw _ h2))

theorem FE.call {d d' : MachineData} {c o lo len : Nat} {x : EW} (h : FE m0 d o x)
    (hk : ∀ j, c ≤ j → j < 336 + 8 → (j < lo ∨ lo + len ≤ j) →
      d'.dmem.get? (off (fb m0) j) = d.dmem.get? (off (fb m0) j))
    (hc : c ≤ o) (ho : o + 24 ≤ 344) (hl : o + 24 ≤ lo ∨ lo + len ≤ o) : FE m0 d' o x := by
  obtain ⟨h0, h1, h2⟩ := h.words
  exact FE.of_words (h0.call hk hc (by omega) (by omega)) (h1.call hk (by omega) (by omega) (by omega))
    (h2.call hk (by omega) (by omega) (by omega))

theorem Outer.block [Kraken.Labels] {o o' : Nat} {d d' : MachineData} {rest : List (BitVec 64 × Nat)}
    {ret : BitVec 64} {S : SState} (h : Outer m0 ba o d) (hb : Base m0 ba o' d')
    (hwf : (envB m0 d rest ret).WF) (hm : Match (envB m0 d rest ret) S d')
    (hmid : MidOk 336 o' slots S = true) {ls : List Nat} (hmiss : missWs ls S = true)
    (h32 : 32 ∈ ls) (h64 : 64 ∈ ls) (h232 : 232 ∈ ls) : Outer m0 ba o' d' := by
  have hw := missWs_spec hmiss
  exact ⟨hb, h.w32.block hwf hm hmid (by decide) (hw _ h32),
    h.w64.block hwf hm hmid (by decide) (hw _ h64), h.w232.block hwf hm hmid (by decide) (hw _ h232)⟩

theorem Outer.nil [Kraken.Labels] {o o' : Nat} {d d' : MachineData} {rest : List (BitVec 64 × Nat)}
    {ret : BitVec 64} {S : SState} (h : Outer m0 ba o d) (hf : Fb m0 o' d')
    (hwf : (envB m0 d rest ret).WF) (hm : Match (envB m0 d rest ret) S d')
    (hmem : S.mem = []) : Outer m0 ba o' d' :=
  ⟨h.base.nil hf hwf hm hmem, h.w32.nil hwf hm hmem, h.w64.nil hwf hm hmem, h.w232.nil hwf hm hmem⟩

theorem Outer.call {o o' c lo len : Nat} {d d' : MachineData} (h : Outer m0 ba o d)
    (hf : Fb m0 o' d')
    (hk : ∀ j, c ≤ j → j < 336 + 8 → (j < lo ∨ lo + len ≤ j) →
      d'.dmem.get? (off (fb m0) j) = d.dmem.get? (off (fb m0) j))
    (hc : c ≤ 32) (hlo : 80 ≤ lo) (hhi : lo + len ≤ 232) : Outer m0 ba o' d' :=
  ⟨h.base.call hf hk (by omega) (.inl hlo), h.w32.call hk hc (by decide) (.inl (by omega)),
    h.w64.call hk (by omega) (by decide) (.inl (by omega)), h.w232.call hk (by omega) (by decide) (.inr hhi)⟩

/-- A cubic element at a frame offset above the callee's return word. -/
theorem In.localArg [Kraken.Labels] (h : In m0 ba b v) {d : MachineData} {c o : Nat} (hf : Fb m0 c d)
    {n : Nat} (hc : c + 8 ≤ o) (ho : o + 24 ≤ 344) (hs : 336 - c + n ≤ basisWEvalStack) :
    EWArgOk d (off (fb m0) o) n := by
  have hsp := h.rsp_toNat hf (by omega)
  have he : (off (fb m0) o).toNat = (rspOf m0).toNat - 336 + o := fb_off_toNat h.stackOk N_ge (by omega)
  have hn := (h.stackOk_at hf (by omega) hs).1
  have hfN := h.stackOk.2.1
  refine ⟨?_, ?_, Or.inr ?_⟩
  · intro j hj
    rw [off_add]
    exact h.frame_mapped hf.frame.kept (o + j) (by omega)
  · change (off (fb m0) o).toNat + 24 ≤ 2 ^ 64
    rw [he]; omega
  · rw [stackBelow_toNat hn, hsp, he]; omega

/-- A multiplication of two frame values, into one frame destination. -/
theorem In.mul_call [Host] (h : In m0 ba b v)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} {next : Int64} (hpc : st.pc = Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel ∧
      retOf st.data = next) (hf : Fb m0 16 st.data) {o a b' : Nat} {x y : EW}
    (ho : 24 ≤ o ∧ o + 24 ≤ 288) (ha : 24 ≤ a ∧ a + 24 ≤ 344) (hb : 24 ≤ b' ∧ b' + 24 ≤ 344)
    (hrdi : reg st.data .rdi = off (fb m0) o) (hrsi : reg st.data .rsi = off (fb m0) a)
    (hrdx : reg st.data .rdx = off (fb m0) b') (hx : FE m0 st.data a x) (hy : FE m0 st.data b' y)
    {R : MachineState → Prop}
    (cont : ∀ d', Fb m0 24 d' → FE m0 d' o (x.mul y) →
      (∀ j, 16 ≤ j → j < 344 → (j < o ∨ o + 24 ≤ j) →
        d'.dmem.get? (off (fb m0) j) = st.data.dmem.get? (off (fb m0) j)) →
      (∀ r, calleeSaved r = true → reg d' r = reg st.data r) →
      Eventually (step1 Host.exe) R ⟨d', next⟩) : Eventually (step1 Host.exe) R st := by
  have hle : 336 - 16 + ewMulStack ≤ basisWEvalStack := stack_le.1
  have hP : EWMulPre st.data := by
    unfold EWMulPre
    rw [hrdi, hrsi, hrdx]
    exact ⟨h.stackOk_at hf (by decide) hle, h.localArg hf ho.1 (by omega) hle,
      h.localArg hf ha.1 ha.2 hle, h.localArg hf hb.1 hb.2 hle⟩
  have hslt (p : Nat × Reg64) (hp : p ∈ slots) : 16 ≤ p.1 ∧ o + 24 ≤ p.1 ∧ p.1 + 8 ≤ 336 := by
    have hg := (by decide : ∀ p ∈ slots, 288 ≤ p.1) p hp
    have hl := slots_le p hp
    exact ⟨by omega, by omega, hl⟩
  refine Fr.call (c := 16) (Nc := ewMulStack) (lo := o) (len := 24)
    (X := NativeRustcVm.InRange (off (fb m0) o) 24) h.stackOk N_ge (by decide) hle hslt (by omega)
    (fun _ hx ↦ hx.elim) (fun _ hq ↦ .inr hq) hmul hf hpc hP
    (fun _ hq ↦ ⟨fun q hq' ↦ hq.2.1 q (by
      rw [hrdi]; exact fun hq'' ↦ hq' (hq''.elim Or.inr Or.inl)), hq.2.2⟩)
    fun d' hf' hq hk hs ↦ ?_
  have hp := hq.1
  rw [hrdi, hrsi, hrdx, NativeRustcVm.ewOf_of_ewAt hx, NativeRustcVm.ewOf_of_ewAt hy] at hp
  exact cont d' hf' hp hk hs


end

end NativeRustcVmX64.Whir.BasisWEval
