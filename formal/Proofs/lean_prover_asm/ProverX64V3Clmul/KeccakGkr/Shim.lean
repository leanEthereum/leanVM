module

public import ProverX64V3Clmul.KeccakGkr.Frame
public import NativeRustcX64.KeccakF.Bytes
public import ProverX64V3Clmul.Calib.Run
public meta import ProverX64V3Clmul.Calib.Run
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockShim
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockShim
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockClosure1

/-!
# The `call_once` shim of `skip_sums`' claim closure (x86-64)

`<drain_into_slots::{closure#1} as FnOnce<(usize, usize)>>::call_once`'s vtable shim, ingested as
`ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockShim`: the closure by value, its 16 bytes at RDI, the
claim's range in RSI and RDX. It copies the closure to its frame (`b0`: `subq $24, %rsp`, a 16-byte
load and an aligned store), calls the closure's body `SkipClmulSkipBlockClosure1` on the copy with
the range unchanged, then returns (`b1`).

`shim_spec` proves it from Closure1's contract (`Closure1Spec`, any `SpecOrStop` `P`, `Q` at
Closure1's entry): from a state whose closure words `w0`, `w1` are at RDI (`ShimPre`), and in which
every state the copy leaves (`Copied`) meets `P` and every return of Closure1 from it keeps memory
mapped and the shim's return address, the shim either reaches a stop entry or returns, RSP 8 above,
in the state Closure1 left (`ShimPost`) with RSP restored.
-/

namespace ProverX64V3Clmul.KeccakGkr.Shim

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockShim

@[expose] public section

/-- **Closure1's contract**, `P` and `Q`: from a state meeting `P` at Closure1's entry, it returns
as `Q` says or reaches a stop entry. -/
def Closure1Spec [Host] (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  SpecOrStop (Kraken.label! SkipClmulSkipBlockClosure1.entryLabel) P Q

/-- The closure's 16 bytes at `a`: the words `w0` and `w1`. -/
def EnvAt (d : DataMem) (a w0 w1 : BitVec 64) : Prop :=
  KeccakF.WordAt d a w0 ∧ KeccakF.WordAt d (a + 8#64) w1

/-- **The state the shim calls Closure1 in**, from the shim's entry `m`: RSP 32 lower, at it the
return address into the shim (`b1`), above it the copy of the closure's words, RDI the copy; the
other general registers and the direction flag `m`'s, memory `m`'s but for those 24 bytes. -/
structure Copied [Host] (k : Nat) (w0 w1 : BitVec 64) (m m1 : MachineData) : Prop where
  rsp : rspOf m1 = rspOf m - 32#64
  rdi : reg m1 .rdi = rspOf m - 24#64
  regs : ∀ r, r ≠ .rsp → r ≠ .rdi → reg m1 r = reg m r
  env : EnvAt m1.dmem (rspOf m - 24#64) w0 w1
  ret : retOf m1 = Host.addrOf (k + b1Offset)
  same : SameOutside m.dmem m1.dmem (InRange (rspOf m - 32#64) 24)
  kept : Kept m.dmem m1.dmem
  df : m1.df = m.df

/-- **The shim's precondition**, for Closure1's contract `P`, `Q`: 32 bytes of stack, RSP `8`
modulo `16` (the ABI's, which the aligned store of the copy needs), the closure's words `w0`, `w1`
at RDI, apart from the shim's frame; every state the copy leaves meets `P`, and every return of
Closure1 from it keeps memory mapped and the shim's return address. -/
structure ShimPre [Host] (k : Nat) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop)
    (w0 w1 : BitVec 64) (m : MachineData) : Prop where
  stack : StackOk m 32
  align : (rspOf m).toNat % 16 = 8
  env : EnvAt m.dmem (reg m .rdi) w0 w1
  envWrap : NoWrap (reg m .rdi) 16
  envApart : Apart (stackBelow m 32) 40 (reg m .rdi) 16
  call : ∀ m1, Copied k w0 w1 m m1 → P m1
  back : ∀ m1 m2, Copied k w0 w1 m m1 → Q m1 m2 → Kept m1.dmem m2.dmem ∧
    ∀ j < 8, m2.dmem.get? (rspOf m + BitVec.ofNat 64 j) = m1.dmem.get? (rspOf m + BitVec.ofNat 64 j)

/-- **The shim's postcondition**: Closure1's, from the state the copy left, to a state that the
shim's return leaves as it is but for RSP. -/
def ShimPost [Host] (k : Nat) (Q : MachineData → MachineData → Prop) (w0 w1 : BitVec 64)
    (m m' : MachineData) : Prop :=
  ∃ m1 m2, Copied k w0 w1 m m1 ∧ Q m1 m2 ∧ m'.dmem = m2.dmem ∧
    (∀ r, r ≠ .rsp → reg m' r = reg m2 r) ∧ m'.df = m2.df

/-- The state at entry: region 0 the frame (with the return address), its offset 8 16-aligned,
region 1 the closure. -/
def eS : SState := init [40, 16] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)] [] [alignFactAt 0 8 16]

/-- The state at the return from Closure1: region 0 the frame. -/
def rS : SState := init [40] [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

sym_part q0 := exec b0 eS
sym_part q1 := exec b1 rS

public section

/-- The general registers but RSP and RDI. -/
abbrev others : List Reg64 :=
  [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

theorem q0_exit : q0.exit = .call SkipClmulSkipBlockClosure1.entryLabel := by decide +kernel
theorem q0_mem : q0.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 16, 8, .load 1 8 8⟩, ⟨0, 8, 8, .load 1 0 8⟩] := by
  decide +kernel
theorem q0_find8 : ∀ j < 8, findWrite 0 (8 + j) q0.out.mem = some (.load 1 0 8, j) := by decide +kernel
theorem q0_find16 : ∀ j < 8, findWrite 0 (16 + j) q0.out.mem = some (.load 1 8 8, j) := by
  decide +kernel
theorem q0_written : ∀ w ∈ q0.out.mem, w.r = 0 ∧ w.off + w.n ≤ 24 := by decide +kernel
theorem q0_regs : q0.out.reg .rsp = some (.ptr 0 0) ∧ q0.out.reg .rdi = some (.ptr 0 8) ∧
    ∀ r ∈ others, q0.out.reg r = some (.reg r) := by decide +kernel

theorem q1_exit : q1.exit = .ret (.load 0 32 8) := by decide +kernel
theorem q1_mem : q1.out.mem = [] := by decide +kernel
theorem q1_regs : q1.out.reg .rsp = some (.ptr 0 40) ∧ ∀ r ∈ .rdi :: others, q1.out.reg r = some (.reg r) := by
  decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel

theorem mem_others {r : Reg64} (h1 : r ≠ .rsp) : r = .rdi ∨ r ∈ others := by
  cases r <;> simp_all

/-! ## The environments -/

variable [Host] {k : Nat} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
  {w0 w1 : BitVec 64} {m : MachineData}

/-- The environment at entry. -/
abbrev eEnv (m : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine m [(stackBelow m 32, 40), (reg m .rdi, 16)] (fun _ ↦ 0) ret

omit [Host] in
/-- The closure's bytes are data memory. -/
theorem EnvAt.mapped {d : DataMem} {a : BitVec 64} (h : EnvAt d a w0 w1) : Mapped d a 16 := by
  intro j hj
  by_cases hj8 : j < 8
  · rw [h.1 j (by simpa using hj8)]; rfl
  · have := h.2 (j - 8) (by simp; omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (j - 8) = j by omega] at this
    rw [this]; rfl

theorem ShimPre.wf (V : ShimPre k P Q w0 w1 m) (ret : BitVec 64) : (eEnv m ret).WF := by
  refine Env.wf_of ⟨⟨V.stack.2.2, frame_noWrap V.stack⟩, ⟨V.env.mapped, V.envWrap⟩, trivial⟩
    (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  rw [List.mem_singleton] at he
  subst he
  exact V.envApart

theorem ShimPre.match0 (V : ShimPre k P Q w0 w1 m) (ret : BitVec 64) : Match (eEnv m ret) eS m := by
  refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, (BitVec.add_zero _).symm, trivial⟩ trivial ⟨?_, trivial⟩
    trivial
  · show rspOf m = stackBelow m 32 + BitVec.ofInt 64 32
    unfold stackBelow
    rw [show BitVec.ofInt 64 32 = 32#64 by decide]
    bv_omega
  · -- The copy's slot, 8 above RSP - 32, is 16-aligned.
    have h32 := V.stack.1
    have ha := V.align
    show ((stackBelow m 32 + BitVec.ofInt 64 8) &&& BitVec.ofNat 64 (16 - 1)).toNat < 1
    rw [BitVec.toNat_and, show (16 - 1 : Nat) = 2 ^ 4 - 1 from rfl, BitVec.toNat_ofNat,
      show (2 ^ 4 - 1) % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show BitVec.ofInt 64 8 = 8#64 by decide, BitVec.toNat_add, stackBelow_toNat h32]
    simp only [BitVec.toNat_ofNat]
    have := (rspOf m).isLt
    omega

/-- **The shim meets its contract**, from Closure1's (`P`, `Q`), in a host whose every step keeps
the direction flag (`DfKept`). -/
theorem shim_spec (hp : Placed code k) (hdk : DfKept)
    (hc : Closure1Spec P Q) (w0 w1 : BitVec 64) :
    SpecOrStop (Kraken.label! entryLabel) (ShimPre k P Q w0 w1) (ShimPost k Q w0 w1) := by
  intro m V
  rw [hp.label entry_at, entry_eq]
  have hst := V.stack
  have h32 := hst.1
  have htop := hst.2.1
  have hF : (stackBelow m 32).toNat = (rspOf m).toNat - 32 := stackBelow_toNat h32
  have hb0 : (stackBelow m 32) = rspOf m - 32#64 := rfl
  let ret := (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  have hwf := V.wf ret
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine df_then hdk (exec_then (R := fun st ↦ Match (eEnv m ret) q0.out st.data ∧
      PcOk (eEnv m ret) q0.exit (Host.addrOf (k + b0Offset + b0.length)) st) hk0 q0.run hwf
    (fun _ _ ↦ rfl) (V.match0 ret) fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  rw [q0_exit] at hpc1
  obtain ⟨hpc1, hret1⟩ := hpc1
  obtain ⟨hrsp0, hrdi0, hreg0⟩ := q0_regs
  have hreg0 : ∀ r ∈ others, reg st1.data r = reg m r := fun r hr ↦ by
    show st1.data.regs.get64 r = _
    rw [hm1.regs r _ (hreg0 r hr)]; rfl
  -- The copy's words.
  have hw : ∀ {o : Nat} {w : BitVec 64}, o + 8 ≤ 16 →
      KeccakF.WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 o) w →
      (∀ j < 8, findWrite 0 (8 + o + j) q0.out.mem = some (.load 1 o 8, j)) →
      KeccakF.WordAt st1.data.dmem (rspOf m - 24#64 + BitVec.ofNat 64 o) w := by
    intro o w ho hwo hf
    have hl : (eEnv m ret).load 1 o 8 = w := KeccakF.load_of_wordAt hwo
    have := hm1.bytesAt_write (r := 0) (o := 8 + o) (n := 8) rfl (by omega) hf
    rwa [show (Sym.load 1 o 8).eval (eEnv m ret) = w from hl,
      show stackBelow m 32 + BitVec.ofNat 64 (8 + o) = rspOf m - 24#64 + BitVec.ofNat 64 o by
        rw [hb0]; bv_omega] at this
  have C : Copied k w0 w1 m st1.data := by
    refine ⟨?_, ?_, fun r h1 h2 ↦ ?_, ⟨?_, ?_⟩, ?_, ?_, hm1.kept hwf, hdf1⟩
    · show st1.data.regs.get64 .rsp = _
      rw [hm1.regs .rsp _ hrsp0]
      show stackBelow m 32 + BitVec.ofInt 64 0 = _
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
      exact hb0
    · show st1.data.regs.get64 .rdi = _
      rw [hm1.regs .rdi _ hrdi0]
      show stackBelow m 32 + BitVec.ofInt 64 8 = _
      rw [hb0, show BitVec.ofInt 64 8 = 8#64 by decide]
      bv_omega
    · exact hreg0 r ((mem_others h1).resolve_left h2)
    · have := hw (o := 0) (by omega) (by rw [BitVec.add_zero]; exact V.env.1) q0_find8
      rwa [BitVec.add_zero] at this
    · exact hw (o := 8) (by omega) V.env.2 q0_find16
    · rw [hret1, Nat.add_assoc, b0_next]
    · intro q hq
      refine hm1.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
      obtain ⟨hr, hle⟩ := q0_written w hw'
      rw [hr] at hbs
      cases hbs
      rw [inRange_num (toNat_sub_of_le (by omega)) (by omega)]
      rw [hF] at h1 h2
      omega
  -- Closure1, on the copy.
  obtain ⟨d1, pc1⟩ := st1
  simp only at hpc1
  subst hpc1
  refine Eventually.bind (hc d1 (V.call d1 C)) fun st2 h2 ↦ ?_
  rcases h2 with ⟨hpc2, hrsp2, hQ⟩ | hstop
  · -- The return: `b1`.
    obtain ⟨hk12, hret2⟩ := V.back d1 st2.data C hQ
    have hk2 : Kept m.dmem st2.data.dmem := fun a h ↦ hk12 a (C.kept a h)
    have hwf2 : (frameEnv m st2.data 32 []).WF :=
      Env.wf_of ⟨⟨fun j hj ↦ hk2 _ (hst.2.2 j hj), frame_noWrap hst⟩, trivial⟩ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
    have hm2 : Match (frameEnv m st2.data 32 []) rS st2.data := by
      refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
      show rspOf st2.data = stackBelow m 32 + BitVec.ofInt 64 8
      rw [hrsp2, C.rsp, hb0, show BitVec.ofInt 64 8 = 8#64 by decide]
    have hpc2' : st2.pc = Host.addrOf (k + b1Offset) := hpc2.trans C.ret
    refine df_then hdk (exec_at (R := fun st' ↦ Match (frameEnv m st2.data 32 []) q1.out
        st'.data ∧ PcOk (frameEnv m st2.data 32 []) q1.exit
          (Host.addrOf (k + b1Offset + b1.length)) st') hk1 q1.run hwf2
      (fun _ h ↦ by rw [q1_exit] at h; cases h) hpc2' hm2 fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩)
      fun st3 ⟨hm3, hpc3⟩ hdf3 ↦ .done _ (.inl ⟨?_, ?_, d1, st2.data, C, hQ, ?_, fun r hr ↦ ?_, hdf3⟩)
    · rw [q1_exit] at hpc3
      simp only [PcOk] at hpc3
      rw [hpc3]
      exact load_ret (F := 32) (rest := []) hst fun j hj ↦ (hret2 j hj).trans
        (C.same _ fun h ↦ by
          rw [inRange_num (toNat_sub_of_le (by omega)) (by omega),
            toNat_add_of_lt (by omega)] at h
          omega)
    · show st3.data.regs.get64 .rsp = _
      rw [hm3.regs .rsp _ q1_regs.1]
      exact frame_rsp (rest := []) 32 8
    · exact hm3.dmem_eq hwf2 q1_mem
    · show st3.data.regs.get64 r = st2.data.regs.get64 r
      rw [hm3.regs r _ (q1_regs.2 r (by
        rcases mem_others hr with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ h))]
      rfl
  · exact .done _ (.inr hstop)

end

/-- info: 'ProverX64V3Clmul.KeccakGkr.Shim.shim_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shim_spec

end ProverX64V3Clmul.KeccakGkr.Shim
