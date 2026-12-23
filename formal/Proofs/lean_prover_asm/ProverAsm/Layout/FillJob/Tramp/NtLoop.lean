module

public import ProverAsm.Layout.FillJob.Tramp.HeadCopy

/-!
# The fills' trampolines: the streaming loop

The middle of a column's copy (`O.i802`, the template `tLoop`): RBX the destination's 64-byte aligned address `A`,
RCX the source `Sv` plus `32`, RDX the offset `c`, RAX the bound `B`; each iteration copies the 64 bytes at `Sv + c`
to `A + c` by two `vmovups`/`vmovntdq` pairs, adds 64 to RDX and repeats while it is below RAX. As
`ProverAsm.Witness.X64.Tramp.PadLoop`, over the walk `WalksOk.wLoop` of any of the four trampolines.

- `NHead A Sv B c d`: the machine state at the loop's head;
- `ntLoop_spec`: from the head at `0`, `0 < B`, the machine reaches the tail (`O.i745`) with the `B` bytes at `A`
  those at `Sv`, memory written only there, the registers but RDX and RSI and the direction flag kept (`NKeep`).
-/

namespace ProverAsm.Contract.Layout.FillTramp

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Witness.X64.Lanes (Tpl Tpl.match_of Tpl.wf_of align_bound)
open ProverAsm.Witness.X64.Tramp (Copied ntLoop add_ofNat_add toNat_add_ofNat_of)

public section

/-- Every register has a value in the loop's template. -/
theorem tLoop_some : ∀ r ∈ allRegs, (tLoop.S.reg r).isSome = true := by decide +kernel

section
variable [Kraken.Labels]

/-- The loop's regions at offset `c`: the destination's and the source's 64 bytes. -/
@[expose] def nRegions (A Sv : BitVec 64) (c : Nat) : List (BitVec 64 × Nat) :=
  [(A + BitVec.ofNat 64 c, 64), (Sv + BitVec.ofNat 64 c, 64)]

/-- The loop's ghosts. -/
@[expose] def nVars (A Sv : BitVec 64) (B c : Nat) (j : Nat) : BitVec 64 :=
  if j = 70 then A else if j = 71 then BitVec.ofNat 64 c else if j = 72 then Sv + BitVec.ofNat 64 32
  else if j = 61 then BitVec.ofNat 64 B else 0

/-- The loop's environment. -/
@[expose] def nEnv (d : MachineData) (A Sv : BitVec 64) (B c : Nat) : Env :=
  tLoop.env d (nRegions A Sv c) (nVars A Sv B c)

/-- **The loop's head** at offset `c`: RBX, RDX, RCX and RAX; the destination's and the source's `B` bytes
mapped. -/
structure NHead (A Sv : BitVec 64) (B c : Nat) (d : MachineData) : Prop where
  rbx : d.regs.get64 .rbx = A
  rdx : d.regs.get64 .rdx = BitVec.ofNat 64 c
  rcx : d.regs.get64 .rcx = Sv + BitVec.ofNat 64 32
  rax : d.regs.get64 .rax = BitVec.ofNat 64 B
  cmod : c % 64 = 0
  dst : Mapped d.dmem A B
  src : Mapped d.dmem Sv B

/-- What an iteration keeps: the registers but RDX and RSI, and the direction flag. -/
@[expose] def NKeep (d d' : MachineData) : Prop :=
  (∀ r, r ≠ .rdx → r ≠ .rsi → d'.regs.get64 r = d.regs.get64 r) ∧ d'.df = d.df

omit [Kraken.Labels] in
theorem NKeep.trans {a b c : MachineData} (h1 : NKeep a b) (h2 : NKeep b c) : NKeep a c :=
  ⟨fun r h h' ↦ (h2.1 r h h').trans (h1.1 r h h'), h2.2.trans h1.2⟩

/-- The loop's facts that no iteration changes: `A` 64-aligned, the two ranges not wrapping and apart. -/
structure NOk (A Sv : BitVec 64) (B : Nat) : Prop where
  Aal : A.toNat % 64 = 0
  Bmod : B % 64 = 0
  dstNoWrap : NoWrap A B
  srcNoWrap : NoWrap Sv B
  apart : Apart A B Sv B
  Blt : B < 2 ^ 64

end

section
variable [Kraken.Labels] {A Sv : BitVec 64} {B c : Nat} {d : MachineData}

omit [Kraken.Labels] in
theorem toNat_addc {x : BitVec 64} {B c : Nat} (hx : NoWrap x B) (hc : c + 64 ≤ B) :
    (x + BitVec.ofNat 64 c).toNat = x.toNat + c :=
  toNat_add_ofNat_of (by unfold NoWrap at hx; omega)

omit [Kraken.Labels] in
theorem n_wf (hl : NOk A Sv B) (h : NHead A Sv B c d) (hc : c + 64 ≤ B) : (nEnv d A Sv B c).WFRo := by
  have hdw := hl.dstNoWrap
  have hsw := hl.srcNoWrap
  have hap := hl.apart
  have e1 := toNat_addc hdw hc
  have e2 := toNat_addc hsw hc
  unfold NoWrap at hdw hsw
  unfold Apart at hap
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro hne hb hb' ↦ ?_)
  · simp only [nRegions, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨fun i hi ↦ by rw [add_ofNat_add]; exact h.dst _ (by omega),
        show (A + BitVec.ofNat 64 c).toNat + 64 ≤ 2 ^ 64 by omega⟩
    · exact ⟨fun i hi ↦ by rw [add_ofNat_add]; exact h.src _ (by omega),
        show (Sv + BitVec.ofNat 64 c).toNat + 64 ≤ 2 ^ 64 by omega⟩
  · have hr : r = 0 := by
      rcases r with _ | _ | r
      · rfl
      · exact absurd (by simp [tLoop]) hro
      · simp [nRegions] at hb
    subst hr
    rcases r' with _ | _ | r'
    · exact absurd rfl hne
    · simp only [nRegions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb hb'
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨rfl, rfl⟩ := hb'
      unfold Apart
      omega
    · simp [nRegions] at hb'

theorem n_match (hl : NOk A Sv B) (h : NHead A Sv B c d) : Match (nEnv d A Sv B c) tLoop.S d := by
  have hal : (A + BitVec.ofNat 64 c).toNat % 32 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 64),
      Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 64)]
    have := hl.Aal; have := h.cmod; omega
  refine Tpl.match_of (by simp [RegionsOk, nRegions, tLoop]) (fun p hp ↦ ?_) (fun p hp ↦ by
    simp [tLoop] at hp) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun w hw ↦ by simp [tLoop] at hw)
    (fun p hp ↦ by simp [tLoop] at hp)
  · simp only [tLoop, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h.rbx
    · exact h.rdx
    · exact h.rcx
    · exact h.rax
  · simp only [tLoop, List.mem_singleton] at hp
    subst hp
    exact align_bound (r := 0) (k := 5) (by decide) hal
  · simp only [tLoop, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show A + BitVec.ofNat 64 c = (A + BitVec.ofNat 64 c) + BitVec.ofInt 64 0
      simp
    · show BitVec.ofNat 64 32 + (A + BitVec.ofNat 64 c) = (A + BitVec.ofNat 64 c) + BitVec.ofInt 64 32
      rw [BitVec.add_comm]; rfl
    · show (A + BitVec.ofNat 64 c) + BitVec.ofNat 64 32 = (A + BitVec.ofNat 64 c) + BitVec.ofInt 64 32
      rfl
    · show Sv + BitVec.ofNat 64 32 + BitVec.ofNat 64 c = (Sv + BitVec.ofNat 64 c) + BitVec.ofInt 64 32
      rw [show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl, BitVec.add_assoc, BitVec.add_assoc,
        BitVec.add_comm (BitVec.ofNat 64 32)]

variable {O : Offs} {S : SState}

omit [Kraken.Labels] in
theorem chkLoop_bytes (h : chkLoop S = true) :
    ∀ i < 64, findWrite 0 i S.mem = some (.load 1 (8 * (i / 8)) 8, i % 8) := by
  simp only [chkLoop, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h.1.1.1

omit [Kraken.Labels] in
theorem chkLoop_rdx (h : chkLoop S = true) : S.reg .rdx = some (.bin .add .W64 (.lit 64) (.var 71)) := by
  simp only [chkLoop, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h.1.1.2

omit [Kraken.Labels] in
theorem chkLoop_regs (h : chkLoop S = true) : ∀ r ∈ allRegs, r ≠ .rdx → r ≠ .rsi → S.reg r = tLoop.S.reg r := by
  simp only [chkLoop, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  intro r hr h1 h2
  rcases h.1.2 r hr with (h3 | h3) | h3
  · exfalso; revert h1 h3; cases r <;> decide
  · exfalso; revert h2 h3; cases r <;> decide
  · exact h3

omit [Kraken.Labels] in
theorem chkLoop_within (h : chkLoop S = true) : writesWithin S [(0, 0, 64)] = true := by
  simp only [chkLoop, Bool.and_eq_true] at h
  exact h.2

/-- **An iteration's bytes**: the destination chunk is the source chunk. -/
theorem n_bytes (hl : NOk A Sv B) (h : NHead A Sv B c d) (hc : c + 64 ≤ B) {d' : MachineData}
    (hck : chkLoop S = true) (hm : Match (nEnv d A Sv B c) S d') :
    Copied d.dmem d'.dmem (A + BitVec.ofNat 64 c) (Sv + BitVec.ofNat 64 c) 64 := by
  intro i hi
  rw [hm.mem 0 (A + BitVec.ofNat 64 c) 64 rfl i hi]
  unfold memByte
  rw [chkLoop_bytes hck i hi]
  simp only
  rw [show (Sym.load 1 (8 * (i / 8)) 8).eval (nEnv d A Sv B c) =
    (nEnv d A Sv B c).load 1 (8 * (i / 8)) 8 from rfl, byteOf_load (by omega) (by decide)]
  rw [show 8 * (i / 8) + i % 8 = i by omega]
  have hmap : (d.dmem.get? (Sv + BitVec.ofNat 64 c + BitVec.ofNat 64 i)).isSome := by
    rw [add_ofNat_add]; exact h.src _ (by have := hl.srcNoWrap; omega)
  show some (((d.dmem.get? (Sv + BitVec.ofNat 64 c + BitVec.ofNat 64 i))).getD 0) = _
  revert hmap
  cases d.dmem.get? (Sv + BitVec.ofNat 64 c + BitVec.ofNat 64 i) <;> simp

/-- **An iteration writes only its destination chunk.** -/
theorem n_same (hl : NOk A Sv B) (h : NHead A Sv B c d) (hc : c + 64 ≤ B) {d' : MachineData}
    (hck : chkLoop S = true) (hm : Match (nEnv d A Sv B c) S d') :
    SameOutside d.dmem d'.dmem (InRange (A + BitVec.ofNat 64 c) 64) := by
  refine ((hm.sameOutside_within (n_wf hl h hc) (chkLoop_within hck)).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ ↦ ?_)
  simp only [List.mem_singleton] at hp
  subst hp
  have hb' : (A + BitVec.ofNat 64 c, 64) = (b, sz) := Option.some.inj hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hb'
  simp only at h1 h2
  have := hl.dstNoWrap
  have := toNat_addc hl.dstNoWrap hc
  unfold NoWrap at *
  rw [inRange_iff (by omega)]
  omega

/-- **An iteration keeps the registers but RDX and RSI.** -/
theorem n_regs (hl : NOk A Sv B) (h : NHead A Sv B c d) {d' : MachineData} (hck : chkLoop S = true)
    (hm : Match (nEnv d A Sv B c) S d') {r : Reg64} (h1 : r ≠ .rdx) (h2 : r ≠ .rsi) :
    d'.regs.get64 r = d.regs.get64 r := by
  have hr := chkLoop_regs hck r (mem_allRegs r) h1 h2
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (tLoop_some r (mem_allRegs r))
  exact (n_match hl h).reg_eq hm hv (hr.trans hv)

theorem n_cond (hB : B < 2 ^ 64) (hc : c + 64 ≤ B) :
    cL.eval (nEnv d A Sv B c) = decide (c + 64 < B) := by
  simp only [cL, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, nEnv, Tpl.env, Env.ofMachine, nVars]
  simp (config := { decide := true }) only [low_W64, ext_W64, ite_true, ite_false]
  simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_decide,
    show Width.bits .W64 = 64 from rfl]
  omega

end

section
variable [Host] {k : Nat} {O : Offs}

/-- **An iteration**: from the head at `c`, the chunk at `c` copied, then the head at `c + 64` or the tail. -/
theorem n_iter {code : List Directive} (hp : Placed code k) (hw : WalksOk O code (jumpTable code))
    {A Sv : BitVec 64} {B : Nat} (hl : NOk A Sv B) (c : Nat) (d : MachineData) (hc : c + 64 ≤ B)
    (h : NHead A Sv B c d) :
    Eventually (step1 Host.exe) (fun st ↦
      Copied d.dmem st.data.dmem (A + BitVec.ofNat 64 c) (Sv + BitVec.ofNat 64 c) 64 ∧
      SameOutside d.dmem st.data.dmem (InRange (A + BitVec.ofNat 64 c) 64) ∧
      Kept d.dmem st.data.dmem ∧ NKeep d st.data ∧
      (c + 64 < B → st.pc = Host.addrOf (k + O.i802) ∧ NHead A Sv B (c + 64) st.data) ∧
      (B ≤ c + 64 → st.pc = Host.addrOf (k + O.i745))) ⟨d, Host.addrOf (k + O.i802)⟩ := by
  obtain ⟨S, hrun, hck⟩ := hw.wLoop
  have hwf := n_wf hl h hc
  have hB := hl.Blt
  have hcond := n_cond (d := d) (A := A) (Sv := Sv) hB hc
  have done : ∀ st : MachineState, Match (nEnv d A Sv B c) S st.data →
      Copied d.dmem st.data.dmem (A + BitVec.ofNat 64 c) (Sv + BitVec.ofNat 64 c) 64 ∧
      SameOutside d.dmem st.data.dmem (InRange (A + BitVec.ofNat 64 c) 64) ∧
      Kept d.dmem st.data.dmem ∧ NKeep d st.data := fun st hm ↦
    ⟨n_bytes hl h hc hck hm, n_same hl h hc hck hm, hm.kept_ro hwf,
      fun r h1 h2 ↦ n_regs hl h hck hm h1 h2, hm.df⟩
  refine walk_then hp hrun hwf ⟨trivial, trivial, trivial⟩ rfl (n_match hl h)
    ⟨fun st ⟨hm, hc', hpc⟩ ↦ ?_, fun st ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · have hlt : c + 64 < B := by
      have := hc'.1
      simp only at this
      rw [hcond] at this
      simpa using this
    obtain ⟨h1, h2, h3, h4⟩ := done st hm
    refine .done _ ⟨h1, h2, h3, h4, fun _ ↦ ⟨hpc, ?_⟩, fun h' ↦ absurd hlt (by omega)⟩
    refine ⟨(h4.1 _ (by decide) (by decide)).trans h.rbx, ?_,
      (h4.1 _ (by decide) (by decide)).trans h.rcx, (h4.1 _ (by decide) (by decide)).trans h.rax,
      by have := h.cmod; omega, h.dst.of_kept h3, h.src.of_kept h3⟩
    rw [hm.regs .rdx _ (chkLoop_rdx hck)]
    show BitVec.ofNat 64 64 + BitVec.ofNat 64 c = _
    rw [← BitVec.ofNat_add, Nat.add_comm]
  · have hge : B ≤ c + 64 := by
      have := hc'.1
      simp only at this
      rw [hcond] at this
      simpa using this
    obtain ⟨h1, h2, h3, h4⟩ := done st hm
    exact .done _ ⟨h1, h2, h3, h4, fun h' ↦ absurd hge (by omega), fun _ ↦ hpc⟩

/-- **The loop**: from its head at `0`, `0 < B`, the machine reaches the tail with the `B` bytes at `A` those at
`Sv`, memory written only there. -/
theorem ntLoop_spec {code : List Directive} (hp : Placed code k) (hw : WalksOk O code (jumpTable code))
    {A Sv : BitVec 64} {B : Nat} (hl : NOk A Sv B) (hB : 0 < B) {d : MachineData} (h : NHead A Sv B 0 d) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + O.i745) ∧
      Copied d.dmem st.data.dmem A Sv B ∧ SameOutside d.dmem st.data.dmem (InRange A B) ∧
      Kept d.dmem st.data.dmem ∧ NKeep d st.data) ⟨d, Host.addrOf (k + O.i802)⟩ := by
  have := ntLoop (head := Host.addrOf (k + O.i802)) (out := Host.addrOf (k + O.i745))
    (NHead A Sv B) NKeep NKeep.trans hl.dstNoWrap hl.srcNoWrap hl.apart (n_iter hp hw hl)
    (B / 64 - 1) (c := 0) (by have := hl.Bmod; omega) h
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero, Nat.sub_zero] at this
  exact this

end

end

end ProverAsm.Contract.Layout.FillTramp
