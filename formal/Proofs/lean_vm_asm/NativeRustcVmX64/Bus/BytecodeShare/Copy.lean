module

public import NativeRustcVmX64.Bus.BytecodeShare.Frame
public import NativeRustcVm.Arrays.ReadLemmas
public import NativeRustcVmX64.Bus.GkrCommon
public meta import NativeRustcVmX64.Bus.BytecodeShare.Exec
public meta import Bridge.NativeRustcVmX64.Code.Vm.BytecodeShare
public meta import NativeRustcVmX64.Sumcheck.Common

/-!
# `bytecode_share`: the point's copy and the result (x86-64)

The copy starts after the claim check at `b14`. The source uses 24-byte elements;
the main loop copies 48 bytes and an odd final element uses a separate block.
The finish block appends the four slot challenges and writes the tagged result.
-/

namespace NativeRustcVmX64.Bus.BytecodeShare

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.BytecodeShare NativeRustcVmX64.Transcript
open NativeRustcVmX64.Sumcheck NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVm.Bus (busPointCap)
open NativeRustcVmX64.Bus.Gkr (at_pc)

set_option linter.concreteInstances false

public section

/-! ## Arithmetic on small lengths -/

theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

theorem stride24 (x : BitVec 64) (h : x.toNat < 64) :
    BinOp.apply .mul .W64 (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x 2#64)) 8#64 =
      BitVec.ofNat 64 (24 * x.toNat) := by
  have check : ∀ j : Fin 64, BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (BitVec.ofNat 64 j.val)
        (BinOp.apply .mul .W64 (BitVec.ofNat 64 j.val) 2#64)) 8#64 =
        BitVec.ofNat 64 (24 * j.val) := by decide +kernel
  simpa only [ofNat_toNat64] using check ⟨x.toNat, h⟩

theorem and1_eq (x : BitVec 64) (h : x.toNat < 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) =
      decide (x.toNat % 2 = 0) := by
  have key : ∀ y : Fin 64, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 y.val)
      (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide (y.val % 2 = 0) := by decide +kernel
  have e := key ⟨x.toNat, h⟩
  simp only [ofNat_toNat64] at e
  exact e

theorem andSelf_eq (x : BitVec 64) (h : x.toNat < 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = decide (x.toNat = 0) := by
  have key : ∀ y : Fin 64, CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 y.val)
      (BitVec.ofNat 64 y.val)) (BitVec.ofNat 64 0) = decide (y.val = 0) := by decide +kernel
  have e := key ⟨x.toNat, h⟩
  simp only [ofNat_toNat64] at e
  exact e

theorem eq1_eq (x : BitVec 64) (h : x.toNat < 64) :
    CmpOp.apply .eq .W64 x (BitVec.ofNat 64 1) = decide (x.toNat = 1) := by
  have key : ∀ y : Fin 64, CmpOp.apply .eq .W64 (BitVec.ofNat 64 y.val) (BitVec.ofNat 64 1) =
      decide (y.val = 1) := by decide +kernel
  have e := key ⟨x.toNat, h⟩
  simp only [ofNat_toNat64] at e
  exact e

theorem and62 (x : BitVec 64) (h : x.toNat < 64) :
    (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 62)).toNat =
      x.toNat - x.toNat % 2 := by
  have key : ∀ y : Fin 64, (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 y.val))
      (BitVec.ofNat 64 62)).toNat = y.val - y.val % 2 := by decide +kernel
  have e := key ⟨x.toNat, h⟩
  simp only [ofNat_toNat64] at e
  exact e

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem eq64 (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = decide (x = y) := by
  simp only [CmpOp.apply, low_W64]
  by_cases h : x = y <;> simp [h]

theorem size4 (x : BitVec 64) : ((x.toNat + 4).toUInt64).toBitVec = x + BitVec.ofNat 64 4 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

/-! ## Copies -/

/-- **A word a block copied**: region `rd`'s eight bytes at `od` are region `rr`'s at `os`. -/
theorem copied [Kraken.Labels] {st st' : MachineData} {rs : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine st rs vars ret) S st') {rd rr od os : Nat} {bd bs : BitVec 64}
    {szd szs : Nat} (hbd : rs[rd]? = some (bd, szd)) (hbs : rs[rr]? = some (bs, szs))
    (hd : od + 8 ≤ szd) (hmap : NativeRustcVm.Mapped st.dmem (off bs os) 8)
    (hw : ∀ t < 8, findWrite rd (od + t) S.mem = some (.load rr os 8, t)) :
    ∀ i < 8, st'.dmem.get? (off bd (od + i)) = st.dmem.get? (off bs (os + i)) := by
  have h2 := NativeRustcVm.wordAt_of_mapped hmap
  have h1 := wordAt_write hm hbd hd hw
  simp only [Sym.eval] at h1
  rw [load_ofMachine hbs h2, UInt64.ofBitVec_toBitVec] at h1
  intro i hi
  have hi' : i < (NativeRustcVm.wordBytes (NativeRustcVm.wordOf st.dmem (off bs os))).length := by
    rw [NativeRustcVm.length_wordBytes]; exact hi
  rw [← off_add, ← off_add, h1 i hi', h2 i hi']

/-- **Words a block copied** (`CopyW`). -/
theorem copied_words [Kraken.Labels] {st st' : MachineData} {rs : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine st rs vars ret) S st') {rd rr od os nw : Nat} {bd bs : BitVec 64}
    {szd szs : Nat} (hbd : rs[rd]? = some (bd, szd)) (hbs : rs[rr]? = some (bs, szs))
    (hd : od + 8 * nw ≤ szd) (hmap : NativeRustcVm.Mapped st.dmem (off bs os) (8 * nw))
    (hw : CopyW S rd od rr os nw) :
    ∀ i < 8 * nw, st'.dmem.get? (off bd (od + i)) = st.dmem.get? (off bs (os + i)) := by
  intro i hi
  have hw8 : i / 8 < nw := by omega
  have e := copied hm (od := od + 8 * (i / 8)) (os := os + 8 * (i / 8)) hbd hbs (by omega)
    (fun t ht ↦ by
      have := hmap (8 * (i / 8) + t) (by omega)
      rw [off_add, ← Nat.add_assoc] at this
      rw [off_add]; exact this) (hw _ hw8) (i % 8) (Nat.mod_lt _ (by omega))
  rwa [show od + 8 * (i / 8) + i % 8 = od + i by omega,
    show os + 8 * (i / 8) + i % 8 = os + i by omega] at e

/-- Bytes moved from `a` to `b` carry the elements there. -/
theorem ewsAt_transfer {d d' : Mem 64} {a b : BitVec 64} {xs : List EW}
    (htr : ∀ i < 24 * xs.length, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (h : NativeRustcVm.EWsAt d a xs) : NativeRustcVm.EWsAt d' b xs := fun i hi ↦ by
  have := hi
  rw [NativeRustcVm.length_ewsBytes] at this
  rw [htr i this]
  exact h i hi

/-- A sub-range of a range that does not wrap. -/
theorem sub_ok {d : Mem 64} {x : BitVec 64} {N o l : Nat} (hm : NativeRustcVm.Mapped d x N)
    (hnw : NativeRustcVm.NoWrap x N) (hol : o + l ≤ N) (hl : 0 < l) :
    NativeRustcVm.Mapped d (off x o) l ∧ NativeRustcVm.NoWrap (off x o) l ∧
      (off x o).toNat = x.toNat + o := by
  unfold NativeRustcVm.NoWrap at hnw
  have e : (off x o).toNat = x.toNat + o := toNat_off (by omega)
  refine ⟨mapped_off hm hol, ?_, e⟩
  unfold NativeRustcVm.NoWrap; rw [e]; omega

/-- A sub-range of a range apart from another is apart from it. -/
theorem apart_sub {x y : BitVec 64} {N M o l : Nat} (hA : NativeRustcVm.Apart x N y M)
    (hnw : NativeRustcVm.NoWrap x N) (hol : o + l ≤ N) (hl : 0 < l) :
    NativeRustcVm.Apart (off x o) l y M := by
  unfold NativeRustcVm.Apart at hA ⊢
  unfold NativeRustcVm.NoWrap at hnw
  rw [toNat_off (by omega)]
  omega

/-- Two sub-ranges of ranges apart are apart. -/
theorem apart_sub2 {x y : BitVec 64} {N M o l o' l' : Nat} (hA : NativeRustcVm.Apart x N y M)
    (hnx : NativeRustcVm.NoWrap x N) (hny : NativeRustcVm.NoWrap y M) (hol : o + l ≤ N)
    (hl : 0 < l) (hol' : o' + l' ≤ M) (hl' : 0 < l') :
    NativeRustcVm.Apart (off x o) l (off y o') l' :=
  Apart.symm' (apart_sub (Apart.symm' (apart_sub hA hnx hol hl)) hny hol' hl')

/-- Bytes of a range at `a` and from `a`, joined. -/
theorem inRange_join {x q : BitVec 64} {N a b : Nat} (hnw : NativeRustcVm.NoWrap x N)
    (hab : a + b ≤ N) (hq : NativeRustcVm.InRange x a q ∨ NativeRustcVm.InRange (off x a) b q) :
    NativeRustcVm.InRange x (a + b) q := by
  unfold NativeRustcVm.NoWrap at hnw
  rw [inRange_iff' (by unfold NativeRustcVm.NoWrap; omega)]
  rcases hq with hq | hq
  · rw [inRange_iff' (by unfold NativeRustcVm.NoWrap; omega)] at hq; omega
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · unfold NativeRustcVm.InRange at hq; omega
    rw [inRange_iff' (by unfold NativeRustcVm.NoWrap; rw [toNat_off (by omega)]; omega),
      toNat_off (by omega)] at hq
    omega

/-- A byte before `a` is not in the range from `a`. -/
theorem not_inRange_off {x : BitVec 64} {N a b i : Nat} (hnw : NativeRustcVm.NoWrap x N)
    (hab : a + b ≤ N) (hi : i < a) : ¬ NativeRustcVm.InRange (off x a) b (x + BitVec.ofNat 64 i) := by
  unfold NativeRustcVm.NoWrap at hnw
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · unfold NativeRustcVm.InRange; omega
  rw [inRange_iff' (by unfold NativeRustcVm.NoWrap; rw [toNat_off (by omega)]; omega),
    toNat_off (by omega), show x + BitVec.ofNat 64 i = off x i from rfl, toNat_off (by omega)]
  omega

/-! ## The copy's invariant -/

/-- The first `j` elements copied, with the three values the final block uses. -/
structure Cp (m0 m : MachineData) (j : Nat) (st : MachineData) : Prop where
  fr : BF m0 (OP m0) 8 st
  rax : reg st .rax = reg m0 .r8 + 4#64
  rcx : reg st .rcx = off (fa m0) 128
  rdx : reg st .rdx = off (pAt m0) (24 * nB m0)
  le : j ≤ nB m0
  cpy : ∀ i < 24 * j, st.dmem.get? (off (pAt m0) i) = m0.dmem.get? (off (bAt m0) i)
  same : NativeRustcVm.SameOutside m.dmem st.dmem (NativeRustcVm.InRange (pAt m0) (24 * j))
  kept : Kept m.dmem st.dmem

section
variable [Kraken.Labels] {a : NativeRustcVm.Region} {s0 : TState} {m0 m : MachineData}

theorem nB_le (h : BytecodeSharePre a s0 m0) : nB m0 ≤ 63 := (pre_parts h).2.2.2.2.2.1

/-- `bytecode_low` readable and apart from the stack. -/
theorem bOk (h : BytecodeSharePre a s0 m0) :
    NativeRustcVm.Mapped m0.dmem (bAt m0) (24 * nB m0) ∧ NativeRustcVm.NoWrap (bAt m0) (24 * nB m0) ∧
      NativeRustcVm.Apart (bAt m0) (24 * nB m0) (stackBelow m0 bytecodeShareStack)
        (bytecodeShareStack + 8) :=
  ⟨(pre_parts h).2.2.2.2.2.2.1.1.1, (pre_parts h).2.2.2.2.2.2.1.1.2,
    (pre_parts h).2.2.2.2.2.2.1.2⟩

/-- **`bytecode_low` kept** while the outputs are the `TState` and the point. -/
theorem b_kept (h : BytecodeSharePre a s0 m0) {O : BitVec 64 → Prop} (hO : ∀ q, O q → OP m0 q)
    {o : Nat} {st : MachineData} (hf : BF m0 O o st) :
    ∀ i < 24 * nB m0, st.dmem.get? (off (bAt m0) i) =
      m0.dmem.get? (off (bAt m0) i) := fun i hi ↦ by
  have c := ctx_of h
  obtain ⟨-, hbnw, hbs⟩ := bOk h
  have hin : NativeRustcVm.InRange (bAt m0) (24 * nB m0) (off (bAt m0) i) :=
    inRange_off_self hi (by unfold NativeRustcVm.NoWrap at hbnw; omega)
  refine hf.same _ fun hq ↦ ?_
  rcases hq with hq | hq
  · rcases hO _ hq with hq | hq
    · exact not_inRange_of_apart (pre_parts h).2.2.2.2.2.2.2.2.2.2.2.2 hbnw c.fp.1.2 hin hq
    · exact not_inRange_of_apart (Apart.symm' (pre_parts h).2.2.2.2.2.2.2.2.2.2.1) hbnw
        (pOk h).2.1 hin hq
  · exact not_inRange_of_apart hbs hbnw c.noWrap_stack hin (inRange_mono hq (by omega))

/-- A byte of the point's first `n` is not one of the frame's. -/
theorem pt_not_frame (h : BytecodeSharePre a s0 m0) {n : Nat} (hn : n ≤ ptBytes) {jj : Nat}
    (hjj : jj < 664) : ¬ NativeRustcVm.InRange (pAt m0) n (off (fa m0) jj) := fun hq ↦ by
  have hfnw := (ctx_of h).noWrap_frame
  unfold NativeRustcVm.NoWrap at hfnw
  exact not_frame h (.inr (.inr (inRange_mono hq hn))) (inRange_off_self hjj (by omega))

/-- A byte of a part of the point is one of the point's. -/
theorem pt_sub (h : BytecodeSharePre a s0 m0) {o l : Nat} (hol : o + l ≤ ptBytes) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (off (pAt m0) o) l q) : NativeRustcVm.InRange (pAt m0) ptBytes q :=
  inRange_of_off (pOk h).2.1 hol hq

abbrev copyRegs : List Reg64 := .rax :: .rcx :: .rdx :: six

/-- Instructions that set up or select a copy path preserve the copy invariant. -/
theorem Cp.ofRun (h : BytecodeSharePre a s0 m0) {j : Nat} {st st' : MachineData} {ret : BitVec 64}
    {S : SState} (hc : Cp m0 m j st) (hm : Match (envB m0 st ret) S st')
    (hmid : MidOk 656 8 slots S = true) (hmem : S.mem = [])
    (hk : KeepsB S copyRegs = true) : Cp m0 m j st' := by
  have wf := wf_envB h hc.fr.frame.kept ret
  have hd := hm.dmem_eq wf hmem
  exact ⟨(BF.block h hc.fr hm hmid (KeepsB.mono hk (by simp [copyRegs, six]))).1,
    (hm.regs .rax _ (KeepsB.reg hk (by simp [copyRegs]))).trans hc.rax,
    (hm.regs .rcx _ (KeepsB.reg hk (by simp [copyRegs]))).trans hc.rcx,
    (hm.regs .rdx _ (KeepsB.reg hk (by simp [copyRegs]))).trans hc.rdx, hc.le,
    fun i hi ↦ by rw [hd]; exact hc.cpy i hi, fun q hq ↦ by rw [hd]; exact hc.same q hq,
    by rw [hd]; exact hc.kept⟩

abbrev copyEnv (m0 d : MachineData) (j n : Nat) : Env :=
  frameEnv m0 d 656 [(off (bAt m0) (24 * j), 24 * n), (off (pAt m0) (24 * j), 24 * n)]
    (fun _ ↦ 0) 0

theorem copyEnv_wf (h : BytecodeSharePre a s0 m0) {j n : Nat} {st : MachineData}
    (hf : BF m0 (OP m0) 8 st) (hj : j + n ≤ nB m0) (hn : 0 < n) :
    (copyEnv m0 st j n).WF := by
  have c := ctx_of h
  have hlen := nB_le h
  obtain ⟨hbm, hbnw, hbs⟩ := bOk h
  have hpo := pOk h
  have hpt : 24 * j + 24 * n ≤ ptBytes := by rw [ptBytes_eq]; omega
  obtain ⟨hmB, hnB, _⟩ := sub_ok (d := st.dmem) (o := 24 * j) (l := 24 * n)
    (Mapped.keeps hbm hf.frame.kept) hbnw (by omega) (by omega)
  obtain ⟨hmP, hnP, _⟩ := sub_ok (d := st.dmem) (o := 24 * j) (l := 24 * n)
    (Mapped.keeps hpo.1 hf.frame.kept) hpo.2.1 hpt (by omega)
  exact frame_wf ⟨c.mapped_frame hf.frame.kept, c.noWrap_frame⟩
    (rest2_ok (x := (off (bAt m0) (24 * j), 24 * n)) (y := (off (pAt m0) (24 * j), 24 * n))
      ⟨hmB, hnB⟩ ⟨hmP, hnP⟩ (fun _ h ↦ h))
    (pairwise3 (Apart.symm' (apart_sub (apart_frame hbs c.spN N_ge) hbnw (by omega) (by omega)))
      (Apart.symm' (apart_sub (apart_frame hpo.2.2.2.2.1 c.spN N_ge) hpo.2.1 hpt (by omega)))
      (apart_sub2 (Apart.symm' (pre_parts h).2.2.2.2.2.2.2.2.2.2.1) hbnw hpo.2.1
        (by omega) (by omega) hpt (by omega)))

/-- Extend the verified prefix by a byte-exact machine copy, with no writes to the source. -/
theorem Cp.extend (h : BytecodeSharePre a s0 m0) {j n : Nat} {st st' : MachineData}
    (hc : Cp m0 m j st) (hj : j + n ≤ nB m0) (hn : 0 < n) {S : SState}
    (hm : Match (copyEnv m0 st j n) S st') (hmid : MidOk 656 8 slots S = true)
    (hk : KeepsB S copyRegs = true) (hw : CopyW S 2 0 1 0 (3 * n))
    (hws : ∀ w ∈ S.mem, w.r = 2 ∧ w.off + w.n ≤ 24 * n) :
    Cp m0 m (j + n) st' := by
  have wf := copyEnv_wf h hc.fr hj hn
  have hl := nB_le h
  have he : 24 * j + 24 * n ≤ ptBytes := by rw [ptBytes_eq]; omega
  have hpo := pOk h
  obtain ⟨hmP, hnP, _⟩ := sub_ok (d := st.dmem) (o := 24 * j) (l := 24 * n)
    (Mapped.keeps hpo.1 hc.fr.frame.kept) hpo.2.1 he (by omega)
  have hs : NativeRustcVm.SameOutside st.dmem st'.dmem
      (NativeRustcVm.InRange (off (pAt m0) (24 * j)) (24 * n)) := fun q hq ↦
    hm.get?_mem0 wf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
      obtain ⟨hr, hle⟩ := hws w hw
      rw [hr] at hb; cases hb
      rw [inRange_iff' hnP]; omega)
  have hmB : NativeRustcVm.Mapped st.dmem (off (off (bAt m0) (24 * j)) 0) (8 * (3 * n)) := by
    rw [off_zero, show 8 * (3 * n) = 24 * n by omega]
    exact mapped_off (Mapped.keeps (bOk h).1 hc.fr.frame.kept) (by omega)
  have hcpy := copied_words hm (rd := 2) (rr := 1) (od := 0) (os := 0) (nw := 3 * n)
    rfl rfl (by omega) hmB hw
  have hreg (r : Reg64) (hr : r ∈ copyRegs) := hm.regs r _ (KeepsB.reg hk hr)
  refine ⟨⟨Frame.of_block hc.fr.frame wf hm hmid slots_le,
      (hc.fr.same.trans hs).mono fun _ hq ↦ hq.elim id fun hq ↦ .inl (.inr (pt_sub h he hq)),
      (hreg .rbx (by simp [copyRegs, six])).trans hc.fr.rbx,
      (hreg .r12 (by simp [copyRegs, six])).trans hc.fr.r12,
      (hreg .r13 (by simp [copyRegs, six])).trans hc.fr.r13,
      (hreg .r14 (by simp [copyRegs, six])).trans hc.fr.r14,
      (hreg .r15 (by simp [copyRegs, six])).trans hc.fr.r15⟩,
    (hreg .rax (by simp [copyRegs])).trans hc.rax, (hreg .rcx (by simp [copyRegs])).trans hc.rcx,
    (hreg .rdx (by simp [copyRegs])).trans hc.rdx, hj, ?_, ?_, kept_trans hc.kept (hm.kept wf)⟩
  · intro i hi
    rcases Nat.lt_or_ge i (24 * j) with hi' | hi'
    · rw [hs _ (not_inRange_off hpo.2.1 he hi'), hc.cpy i hi']
    · have e := hcpy (i - 24 * j) (by omega)
      simp only [Nat.zero_add, off_off] at e
      rw [show 24 * j + (i - 24 * j) = i by omega] at e
      rw [e]
      exact b_kept h (fun _ h ↦ h) hc.fr i (by omega)
  · intro q hq
    have h1 : ¬ NativeRustcVm.InRange (off (pAt m0) (24 * j)) (24 * n) q := fun h' ↦
      hq (by rw [Nat.mul_add]; exact inRange_join hpo.2.1 he (.inr h'))
    have h2 : ¬ NativeRustcVm.InRange (pAt m0) (24 * j) q := fun h' ↦
      hq (inRange_mono h' (by omega))
    rw [hs q h1]
    exact hc.same q h2

end

structure PH (m0 m : MachineData) (j : Nat) (st : MachineData) : Prop where
  cp : Cp m0 m j st
  even : j % 2 = 0
  lt : j + 2 ≤ nB m0 - nB m0 % 2
  rdi : (reg st .rdi).toNat = nB m0 - nB m0 % 2
  rsi : reg st .rsi = BitVec.ofNat 64 j
  r8 : reg st .r8 = BitVec.ofNat 64 (24 * j + 24)

abbrev Fin' [Host] (a : NativeRustcVm.Region) (s0 : TState) (m0 m : MachineData) (k : Nat) : Prop :=
  ∀ st, Cp m0 m (nB m0) st →
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨st, Host.addrOf (k + b23Offset)⟩


@[expose] def finishS : SState :=
  init [664, 64, 96] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.rdx, .ptr 2 0), (.rcx, .ptr 0 128)]

sym_block run_b23 := exec b23 finishS

private theorem exit_b23 : exec b23 finishS = some (after b23 finishS, .jump label_16) :=
  run_b23.trans (by rw [after_eq run_b23])

private theorem ok_b23 :
    let S := after b23 finishS
    MidOk 656 8 slots S = true ∧ KeepsB S [.r12, .r13, .r14, .r15] = true ∧
      S.reg .rbx = some (.ptr 1 0) ∧ WordW 1 0 (.lit 1) S ∧ CopyW S 1 8 0 8 3 ∧
      WordW 1 32 (.reg .rax) S ∧ CopyW S 1 40 0 32 3 ∧ CopyW S 2 0 0 104 12 ∧
      (∀ w ∈ S.mem, w.r = 1 ∧ w.off + w.n ≤ 64 ∨ w.r = 2 ∧ w.off + w.n ≤ 96) := by
  decide +kernel

variable [Host] {a : NativeRustcVm.Region} {s0 s3 : TState} {m0 m : MachineData} {k : Nat}

/-- Append the four slot challenges and write the complete cubic result before returning. -/
theorem finish (hp : Placed code k) (h : BytecodeSharePre a s0 m0) {st : MachineData}
    {sh v : EW} {sp : Array EW} (hcp : Cp m0 m (nB m0) st)
    (hsh : NativeRustcVm.EWAt m.dmem (off (fa m0) 8) sh)
    (hv : NativeRustcVm.EWAt m.dmem (off (fa m0) 32) v)
    (hsp : NativeRustcVm.EWsAt m.dmem (off (fa m0) 104) sp.toList) (hsz : sp.size = 4)
    (hts : TStateAt m.dmem (tAt m0) a s3)
    (hr : res s0 m0 = some ((sh, slice m0 (bAt m0) (reg m0 .r8) ++ sp, v), s3)) :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨st, Host.addrOf (k + b23Offset)⟩ := by
  let tail := off (pAt m0) (24 * nB m0)
  let env := frameEnv m0 st 656 [(oAt m0, 64), (tail, 96)] (fun _ ↦ 0) 0
  have c := ctx_of h
  have hl := nB_le h
  have ho := oOk h
  have hpo := pOk h
  have hpt : 24 * nB m0 + 96 ≤ ptBytes := by rw [ptBytes_eq]; omega
  obtain ⟨hmT, hnT, _⟩ := sub_ok (d := st.dmem) (o := 24 * nB m0) (l := 96)
    (Mapped.keeps hpo.1 hcp.fr.frame.kept) hpo.2.1 hpt (by decide)
  have houtApart : NativeRustcVm.Apart (oAt m0) 64 (pAt m0) ptBytes :=
    (pre_parts h).2.2.2.2.2.2.2.2.2.1
  have wf : env.WF :=
    frame_wf ⟨c.mapped_frame hcp.fr.frame.kept, c.noWrap_frame⟩
      (rest2_ok (x := (oAt m0, 64)) (y := (tail, 96))
        ⟨Mapped.keeps ho.1 hcp.fr.frame.kept, ho.2.1⟩ ⟨hmT, hnT⟩ (fun _ h ↦ h))
      (pairwise3 (Apart.symm' (apart_frame ho.2.2.2.2.1 c.spN N_ge))
        (Apart.symm' (apart_sub (apart_frame hpo.2.2.2.2.1 c.spN N_ge) hpo.2.1 hpt (by decide : 0 < 96)))
        (Apart.symm' (apart_sub (Apart.symm' houtApart) hpo.2.1 hpt (by decide : 0 < 96))))
  have hm : Match env finishS st :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨hcp.fr.frame.rsp_eval, known_ptr rfl hcp.fr.rbx, known_ptr rfl hcp.rdx,
        hcp.rcx.trans (eval_ptr0 128).symm, trivial⟩ trivial trivial trivial
  refine exec_then (infix_of b23_in_code (by simp [b23]) hp) exit_b23 wf nofun hm
    fun st' hm' pc ↦ ?_
  obtain ⟨hmid, hk, hrbx, htag, hshare, hsize, hvalue, hch, hws⟩ := ok_b23
  have hs : NativeRustcVm.SameOutside st.dmem st'.data.dmem (fun q ↦
      NativeRustcVm.InRange (oAt m0) 64 q ∨ NativeRustcVm.InRange tail 96 q) := fun q hq ↦
    hm'.get?_mem0 wf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
      rcases hws w hw with ⟨hr, hle⟩ | ⟨hr, hle⟩
      · rw [hr] at hb; cases hb
        left; rw [inRange_iff' ho.2.1]; omega
      · rw [hr] at hb; cases hb
        right
        have hnT' : NativeRustcVm.NoWrap tail 96 := hnT
        rw [inRange_iff' hnT']
        omega)
  have hf' : BF m0 (OA m0) 8 st'.data :=
    ⟨Frame.of_block hcp.fr.frame wf hm' hmid slots_le,
      (hcp.fr.same.trans hs).mono fun _ hq ↦ by
        rcases hq with (hq | hq) | hq | hq
        · exact .inl (.inr hq)
        · exact .inr hq
        · exact .inl (.inl hq)
        · exact .inl (.inr (.inr (pt_sub h hpt hq))),
      (hm'.regs .rbx _ hrbx).trans (eval_ptr rfl),
      (hm'.regs .r12 _ (KeepsB.reg hk (by simp))).trans hcp.fr.r12,
      (hm'.regs .r13 _ (KeepsB.reg hk (by simp))).trans hcp.fr.r13,
      (hm'.regs .r14 _ (KeepsB.reg hk (by simp))).trans hcp.fr.r14,
      (hm'.regs .r15 _ (KeepsB.reg hk (by simp))).trans hcp.fr.r15⟩
  have kf {o i : Nat} (hi : o + i < 664) :
      st.dmem.get? (off (fa m0) (o + i)) = m.dmem.get? (off (fa m0) (o + i)) :=
    hcp.same _ (pt_not_frame h (by rw [ptBytes_eq]; omega) hi)
  have o0 := wordAt_written hm' (r := 1) (o := 0) rfl (by decide) htag (w := 1) rfl
  have o32 := wordAt_written hm' (r := 1) (o := 32) rfl (by decide) hsize
    (w := ((slice m0 (bAt m0) (reg m0 .r8) ++ sp).size.toUInt64)) (by
      show reg st .rax = _
      rw [hcp.rax, Array.size_append, hsz,
        show (slice m0 (bAt m0) (reg m0 .r8)).size = (reg m0 .r8).toNat by simp [slice], size4])
  have fromFrame {o dest nw : Nat} (hr : dest + 8 * nw ≤ 64) (hf : o + 8 * nw ≤ 664)
      (hw : CopyW (after b23 finishS) 1 dest 0 o nw) :
      ∀ i < 8 * nw, st'.data.dmem.get? (off (oAt m0) (dest + i)) =
        m.dmem.get? (off (fa m0) (o + i)) := fun i hi ↦
    (copied_words hm' rfl rfl hr (mapped_off (c.mapped_frame hcp.fr.frame.kept) hf) hw i hi).trans
      (kf (by omega))
  have oSh : NativeRustcVm.EWAt st'.data.dmem (off (oAt m0) 8) sh := by
    apply (NativeRustcVm.ewsAt_singleton_iff).mp
    refine ewsAt_transfer (fun i hi ↦ ?_) (NativeRustcVm.ewsAt_singleton_iff.mpr hsh)
    rw [off_add, off_add]
    exact fromFrame (by decide) (by decide) hshare i hi
  have oV : NativeRustcVm.EWAt st'.data.dmem (off (oAt m0) 40) v := by
    apply (NativeRustcVm.ewsAt_singleton_iff).mp
    refine ewsAt_transfer (fun i hi ↦ ?_) (NativeRustcVm.ewsAt_singleton_iff.mpr hv)
    rw [off_add, off_add]
    exact fromFrame (by decide) (by decide) hvalue i hi
  have hcpy := copied_words hm' (rd := 2) (rr := 0) (od := 0) (os := 104) (nw := 12) rfl rfl
    (by decide) (mapped_off (c.mapped_frame hcp.fr.frame.kept) (by decide)) hch
  have hblL : (slice m0 (bAt m0) (reg m0 .r8)).toList.length = nB m0 := by simp [slice]
  have hpc : st'.pc = Host.addrOf (k + b18Offset) := pc.trans (hp.label label_16_at)
  refine at_pc hpc (exit18 hp h hf' ?_ fun x s' hx ↦ ?_)
  · rw [hr]
    simpa only [Option.map_some, OptShareAt, off_zero] using And.intro o0 ⟨oSh, o32, oV⟩
  · rw [hr] at hx
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    refine ⟨?_, ?_⟩
    · show NativeRustcVm.EWsAt _ (pAt m0) (slice m0 (bAt m0) (reg m0 .r8) ++ sp).toList
      rw [Array.toList_append]
      refine NativeRustcVm.ewsAt_append_iff.mpr ⟨?_, ?_⟩
      · refine ewsAt_transfer (a := bAt m0) (fun i hi ↦ ?_)
          (NativeRustcVm.ewsAt_of_mapped (d := m0.dmem) (bOk h).1)
        have hi' : i < 24 * nB m0 := hblL ▸ hi
        rw [hs _ fun hq ↦ ?_, hcp.cpy i hi']
        rcases hq with hq | hq
        · exact not_inRange_of_apart (Apart.symm' houtApart) hpo.2.1 ho.2.1
            (inRange_off_self (N := ptBytes) (by omega) (by rw [ptBytes_eq]; omega)) hq
        · exact not_inRange_off hpo.2.1 hpt hi' hq
      · rw [hblL]
        refine ewsAt_transfer (a := off (fa m0) 104) (fun i hi ↦ ?_) hsp
        rw [Array.length_toList, hsz] at hi
        change st'.data.dmem.get? (off tail i) = m.dmem.get? (off (fa m0) 104 + BitVec.ofNat 64 i)
        rw [off_add]
        simpa only [Nat.zero_add] using (hcpy i hi).trans (kf (by omega))
    · exact tstate_keep h (hcp.same.trans hs) (kept_trans hcp.kept (hm'.kept wf)) (fun _ hq ↦ by
        rcases hq with hq | hq | hq
        · exact .inl (inRange_mono hq (by omega))
        · exact .inr (.inl hq)
        · exact .inl (pt_sub h hpt hq)) hts

end

end NativeRustcVmX64.Bus.BytecodeShare
