module

public import ProverAsm.Witness.X64.Tramp.PadWalks
public meta import ProverAsm.Witness.X64.Tramp.PadWalks
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import ProverAsm.Witness.X64.Tramp.Stream
public import ProverAsm.Witness.X64.Tramp.Interfaces

/-!
# A padding task's loop of non-temporal stores

The middle of a padding task's stream copy (`.LBB213_87`, directive `padLoopAt`): R14 the
destination's 64-byte aligned address `A`, R15 the source's `Sv`, RAX the offset `c`, RBX the bound
`B`; each iteration copies the 64 bytes at `Sv + c` to `A + c` by two `vmovups`/`vmovntdq` pairs,
adds 64 to RAX and repeats while RAX is below RBX.

- `LHead A Sv B c d`: the machine state at the loop's head;
- `padLoop_spec`: from the head at `0` with `B = 64·(n + 1)`, the machine reaches the loop's exit
  (`padLoopOut`) with the `B` bytes at `A` those at `Sv`, memory written only there, and the
  registers but RAX and RCX and the direction flag kept (`LKeep`).
-/

namespace ProverAsm.Witness.X64.Tramp

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0
open ProverAsm.Witness.X64.Lanes (Tpl Tpl.match_of Tpl.wf_of align_bound)

/-- The loop's head, `.LBB213_87`, and its exit. -/
@[expose] public def padLoopAt : Nat := 817
@[expose] public def padLoopOut : Nat := 828

theorem wL_leaves : ∃ c, run code (jumpTable code) [padLoopAt, padLoopOut] padLoopAt lT.S =
    some [⟨[(c, true)], wL.S0, .at padLoopAt⟩, ⟨[(c, false)], wL.S0, .at padLoopOut⟩] ∧
    c = .cmp .ult .W64 (.bin .add .W64 (.lit 64) (.var 71)) (.var 61) :=
  ⟨_, wL, rfl⟩

theorem wL_bytes : ∀ i < 64, findWrite 0 i wL.S0.mem = some (.load 1 (8 * (i / 8)) 8, i % 8) := by
  heavy_decide

theorem wL_regs : wL.S0.reg .rax = some (.bin .add .W64 (.lit 64) (.var 71)) ∧
    ∀ r ∈ allRegs, r ≠ .rax → r ≠ .rcx → wL.S0.reg r = lT.S.reg r := by
  heavy_decide

theorem wL_within : writesWithin wL.S0 [(0, 0, 64)] = true := by heavy_decide

theorem lT_some : ∀ r ∈ allRegs, (lT.S.reg r).isSome = true := by heavy_decide

section
variable [Kraken.Labels]

/-- The loop's regions at offset `c`: the destination's and the source's 64 bytes. -/
@[expose] public def lRegions (A Sv : BitVec 64) (c : Nat) : List (BitVec 64 × Nat) :=
  [(A + BitVec.ofNat 64 c, 64), (Sv + BitVec.ofNat 64 c, 64)]

/-- The loop's ghosts. -/
@[expose] public def lVars (A Sv : BitVec 64) (B c : Nat) (j : Nat) : BitVec 64 :=
  if j = 70 then A else if j = 71 then BitVec.ofNat 64 c else if j = 72 then Sv
  else if j = 61 then BitVec.ofNat 64 B else 0

/-- The loop's environment. -/
@[expose] public def lEnv (d : MachineData) (A Sv : BitVec 64) (B c : Nat) : Env :=
  lT.env d (lRegions A Sv c) (lVars A Sv B c)

/-- **The loop's head** at offset `c`: R14, RAX, R15 and RBX; the destination's and the source's
`B` bytes mapped. -/
public structure LHead (A Sv : BitVec 64) (B c : Nat) (d : MachineData) : Prop where
  r14 : d.regs.get64 .r14 = A
  rax : d.regs.get64 .rax = BitVec.ofNat 64 c
  r15 : d.regs.get64 .r15 = Sv
  rbx : d.regs.get64 .rbx = BitVec.ofNat 64 B
  cmod : c % 64 = 0
  dst : Mapped d.dmem A B
  src : Mapped d.dmem Sv B

/-- What an iteration keeps: the registers but RAX and RCX, and the direction flag. -/
@[expose] public def LKeep (d d' : MachineData) : Prop :=
  (∀ r, r ≠ .rax → r ≠ .rcx → d'.regs.get64 r = d.regs.get64 r) ∧ d'.df = d.df

omit [Kraken.Labels] in
public theorem LKeep.trans {a b c : MachineData} (h1 : LKeep a b) (h2 : LKeep b c) : LKeep a c :=
  ⟨fun r h h' ↦ (h2.1 r h h').trans (h1.1 r h h'), h2.2.trans h1.2⟩

/-- The loop's facts that no iteration changes: `A` 64-aligned, the two ranges not wrapping and
apart. -/
public structure LOk (A Sv : BitVec 64) (B : Nat) : Prop where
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
theorem l_wf (hl : LOk A Sv B) (h : LHead A Sv B c d) (hc : c + 64 ≤ B) : (lEnv d A Sv B c).WFRo := by
  have hdw := hl.dstNoWrap
  have hsw := hl.srcNoWrap
  have hap := hl.apart
  have e1 := toNat_addc hdw hc
  have e2 := toNat_addc hsw hc
  unfold NoWrap at hdw hsw
  unfold Apart at hap
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro hne hb hb' ↦ ?_)
  · simp only [lRegions, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨fun i hi ↦ by rw [add_ofNat_add]; exact h.dst _ (by omega),
        show (A + BitVec.ofNat 64 c).toNat + 64 ≤ 2 ^ 64 by omega⟩
    · exact ⟨fun i hi ↦ by rw [add_ofNat_add]; exact h.src _ (by omega),
        show (Sv + BitVec.ofNat 64 c).toNat + 64 ≤ 2 ^ 64 by omega⟩
  · have hr : r = 0 := by
      rcases r with _ | _ | r
      · rfl
      · exact absurd (by simp [lT]) hro
      · simp [lRegions] at hb
    subst hr
    rcases r' with _ | _ | r'
    · exact absurd rfl hne
    · simp only [lRegions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb hb'
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨rfl, rfl⟩ := hb'
      unfold Apart
      omega
    · simp [lRegions] at hb'

theorem l_match (hl : LOk A Sv B) (h : LHead A Sv B c d) : Match (lEnv d A Sv B c) lT.S d := by
  have hal : (A + BitVec.ofNat 64 c).toNat % 32 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 64),
      Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 64)]
    have := hl.Aal; have := h.cmod; omega
  refine Tpl.match_of (by simp [RegionsOk, lRegions, lT]) (fun p hp ↦ ?_) (fun p hp ↦ by
    simp [lT] at hp) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun w hw ↦ by simp [lT] at hw)
    (fun p hp ↦ by simp [lT] at hp)
  · simp only [lT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h.r14
    · exact h.rax
    · exact h.r15
    · exact h.rbx
  · simp only [lT, List.mem_singleton] at hp
    subst hp
    exact align_bound (r := 0) (k := 5) (by decide) hal
  · simp only [lT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show A + BitVec.ofNat 64 c = (A + BitVec.ofNat 64 c) + BitVec.ofInt 64 0
      simp
    · show BitVec.ofNat 64 32 + (A + BitVec.ofNat 64 c) = (A + BitVec.ofNat 64 c) + BitVec.ofInt 64 32
      rw [BitVec.add_comm]; rfl
    · show Sv + BitVec.ofNat 64 c = (Sv + BitVec.ofNat 64 c) + BitVec.ofInt 64 0
      simp

/-- **An iteration's bytes**: the destination chunk is the source chunk. -/
theorem l_bytes (hl : LOk A Sv B) (h : LHead A Sv B c d) (hc : c + 64 ≤ B) {d' : MachineData}
    (hm : Match (lEnv d A Sv B c) wL.S0 d') :
    Copied d.dmem d'.dmem (A + BitVec.ofNat 64 c) (Sv + BitVec.ofNat 64 c) 64 := by
  intro i hi
  rw [hm.mem 0 (A + BitVec.ofNat 64 c) 64 rfl i hi]
  unfold memByte
  rw [wL_bytes i hi]
  simp only
  rw [show (Sym.load 1 (8 * (i / 8)) 8).eval (lEnv d A Sv B c) =
    (lEnv d A Sv B c).load 1 (8 * (i / 8)) 8 from rfl, byteOf_load (by omega) (by decide)]
  rw [show 8 * (i / 8) + i % 8 = i by omega]
  have hmap : (d.dmem.get? (Sv + BitVec.ofNat 64 c + BitVec.ofNat 64 i)).isSome := by
    rw [add_ofNat_add]; exact h.src _ (by have := hl.srcNoWrap; omega)
  show some (((d.dmem.get? (Sv + BitVec.ofNat 64 c + BitVec.ofNat 64 i))).getD 0) = _
  revert hmap
  cases d.dmem.get? (Sv + BitVec.ofNat 64 c + BitVec.ofNat 64 i) <;> simp

/-- **An iteration writes only its destination chunk.** -/
theorem l_same (hl : LOk A Sv B) (h : LHead A Sv B c d) (hc : c + 64 ≤ B) {d' : MachineData}
    (hm : Match (lEnv d A Sv B c) wL.S0 d') :
    SameOutside d.dmem d'.dmem (InRange (A + BitVec.ofNat 64 c) 64) := by
  refine ((hm.sameOutside_within (l_wf hl h hc) wL_within).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ ↦ ?_)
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

/-- **An iteration keeps the registers but RAX and RCX.** -/
theorem l_regs (hl : LOk A Sv B) (h : LHead A Sv B c d) {d' : MachineData}
    (hm : Match (lEnv d A Sv B c) wL.S0 d') {r : Reg64} (h1 : r ≠ .rax) (h2 : r ≠ .rcx) :
    d'.regs.get64 r = d.regs.get64 r := by
  have hr := wL_regs.2 r (mem_allRegs r) h1 h2
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (lT_some r (mem_allRegs r))
  exact (l_match hl h).reg_eq hm hv (hr.trans hv)

theorem l_cond {c : Nat} (hB : B < 2 ^ 64) (hc : c + 64 ≤ B) :
    (SBool.cmp .ult .W64 (.bin .add .W64 (.lit 64) (.var 71)) (.var 61)).eval (lEnv d A Sv B c) =
      decide (c + 64 < B) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, lEnv, Tpl.env, Env.ofMachine, lVars]
  simp (config := { decide := true }) only [low_W64, ext_W64, ite_true, ite_false]
  simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_decide,
    show Width.W64.bits = 64 from rfl]
  omega

end

section
variable [Host] {k : Nat}

/-- **An iteration**: from the head at `c`, the chunk at `c` copied, then the head at `c + 64` or
the exit. -/
theorem l_iter (hp : Placed code k) {A Sv : BitVec 64} {B : Nat} (hl : LOk A Sv B) (c : Nat)
    (d : MachineData) (hc : c + 64 ≤ B) (h : LHead A Sv B c d) :
    Eventually (step1 Host.exe) (fun st ↦
      Copied d.dmem st.data.dmem (A + BitVec.ofNat 64 c) (Sv + BitVec.ofNat 64 c) 64 ∧
      SameOutside d.dmem st.data.dmem (InRange (A + BitVec.ofNat 64 c) 64) ∧
      Kept d.dmem st.data.dmem ∧ LKeep d st.data ∧
      (c + 64 < B → st.pc = Host.addrOf (k + padLoopAt) ∧ LHead A Sv B (c + 64) st.data) ∧
      (B ≤ c + 64 → st.pc = Host.addrOf (k + padLoopOut))) ⟨d, Host.addrOf (k + padLoopAt)⟩ := by
  obtain ⟨cd, hw, hcd⟩ := wL_leaves
  subst hcd
  have hwf := l_wf hl h hc
  have hB := hl.Blt
  have hcond := l_cond (d := d) (A := A) (Sv := Sv) hB hc
  have done : ∀ st : MachineState, Match (lEnv d A Sv B c) wL.S0 st.data →
      Copied d.dmem st.data.dmem (A + BitVec.ofNat 64 c) (Sv + BitVec.ofNat 64 c) 64 ∧
      SameOutside d.dmem st.data.dmem (InRange (A + BitVec.ofNat 64 c) 64) ∧
      Kept d.dmem st.data.dmem ∧ LKeep d st.data := fun st hm ↦
    ⟨l_bytes hl h hc hm, l_same hl h hc hm, hm.kept_ro hwf,
      fun r h1 h2 ↦ l_regs hl h hm h1 h2, hm.df⟩
  refine walk_then hp hw hwf ⟨trivial, trivial, trivial⟩ rfl (l_match hl h)
    ⟨fun st ⟨hm, hc', hpc⟩ ↦ ?_, fun st ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · have hlt : c + 64 < B := by
      have := hc'.1
      simp only at this
      rw [hcond] at this
      simpa using this
    obtain ⟨h1, h2, h3, h4⟩ := done st hm
    refine .done _ ⟨h1, h2, h3, h4, fun _ ↦ ⟨hpc, ?_⟩, fun h' ↦ absurd hlt (by omega)⟩
    refine ⟨(h4.1 _ (by decide) (by decide)).trans h.r14, ?_,
      (h4.1 _ (by decide) (by decide)).trans h.r15, (h4.1 _ (by decide) (by decide)).trans h.rbx,
      by have := h.cmod; omega, h.dst.of_kept h3, h.src.of_kept h3⟩
    rw [hm.regs .rax _ wL_regs.1]
    show BitVec.ofNat 64 64 + BitVec.ofNat 64 c = _
    rw [← BitVec.ofNat_add, Nat.add_comm]
  · have hge : B ≤ c + 64 := by
      have := hc'.1
      simp only at this
      rw [hcond] at this
      simpa using this
    obtain ⟨h1, h2, h3, h4⟩ := done st hm
    exact .done _ ⟨h1, h2, h3, h4, fun h' ↦ absurd hge (by omega), fun _ ↦ hpc⟩

/-- **The loop**: from its head at `0` with `B = 64·(n + 1)`, the machine reaches its exit with the
`B` bytes at `A` those at `Sv`, memory written only there. -/
public theorem padLoop_spec (hp : Placed code k) {A Sv : BitVec 64} {B : Nat} (hl : LOk A Sv B)
    (hB : 0 < B) {d : MachineData} (h : LHead A Sv B 0 d) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + padLoopOut) ∧
      Copied d.dmem st.data.dmem A Sv B ∧ SameOutside d.dmem st.data.dmem (InRange A B) ∧
      Kept d.dmem st.data.dmem ∧ LKeep d st.data) ⟨d, Host.addrOf (k + padLoopAt)⟩ := by
  have := ntLoop (head := Host.addrOf (k + padLoopAt)) (out := Host.addrOf (k + padLoopOut))
    (LHead A Sv B) LKeep LKeep.trans hl.dstNoWrap hl.srcNoWrap hl.apart (l_iter hp hl)
    (B / 64 - 1) (c := 0) (by have := hl.Bmod; omega) h
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero, Nat.sub_zero] at this
  exact this

end

end ProverAsm.Witness.X64.Tramp
