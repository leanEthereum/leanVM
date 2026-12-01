module

public import X86.Pilot.PBitsMem
public import X86.Pilot.PBitsWalks

/-!
# `cpu::execute::put_bits`: the model and the contract

`put_bits(m: &mut Mem, base: u32, nbits: u32, v: u128)` (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`):
`m.put(base + j, F128::from((v >> j) & 1))?` for `j` in `0..nbits`. RDI `m`, ESI `base`, EDX `nbits`, RCX:R8 `v`
(low word first); the result in RAX, `0` for `Ok(())`. The binary adds the cell as a `u32` and shifts by `j` modulo
128, as the Rust does in a release build.

`putsF f mw n`: the `put`s of cells and values `f 0, …, f (n - 1)` in order on the model's `Mem` (`PutModel.putE`),
`none` if one is undefined (an index the binary traps on) or fails. The precondition asks the run of `put_bits` to be
defined and to succeed, and `n = cStk + 56` bytes of stack (`MemAt`): its frame and `put`'s. The postcondition: `Ok`,
the model's `Mem` after the run, data memory changed only as a `Mem` callee may with the window as extra writes.
-/

namespace X86.Pilot.PBits

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Pilot.Put X86.Pilot.PBitsWalks

@[expose] public section

/-! ## A run of `put`s -/

/-- One `put`, defined and succeeding. -/
def putOk (m : MemW) (cv : Nat × W2) : Option MemW :=
  match putE m cv.1 cv.2 with
  | some (.ok m') => some m'
  | _ => none

/-- The `put`s of `f 0, …, f (n - 1)` in order: the `Mem` after them, `none` if one is undefined or fails. -/
def putsF (f : Nat → Nat × W2) (mw : MemW) : Nat → Option MemW
  | 0 => some mw
  | j + 1 => (putsF f mw j).bind fun m => putOk m (f j)

theorem putsF_le {f : Nat → Nat × W2} {mw : MemW} {n : Nat} (h : (putsF f mw n).isSome) :
    ∀ {j}, j ≤ n → (putsF f mw j).isSome := by
  induction n with
  | zero => intro j hj; rwa [Nat.le_zero.mp hj]
  | succ n ih =>
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · refine ih ?_ (by omega)
      cases e : putsF f mw n with
      | none => simp [putsF, e] at h
      | some x => rfl
    · exact h

theorem putsF_succ {f : Nat → Nat × W2} {mw m : MemW} {j : Nat} (h : putsF f mw j = some m)
    (h1 : (putsF f mw (j + 1)).isSome) :
    ∃ m', putE m (f j).1 (f j).2 = some (.ok m') ∧ putsF f mw (j + 1) = some m' := by
  simp only [putsF, h, Option.bind_some] at h1 ⊢
  unfold putOk at h1 ⊢
  rcases e : putE m (f j).1 (f j).2 with _ | (x | m')
  · simp [e] at h1
  · simp [e] at h1
  · exact ⟨m', rfl, rfl⟩

/-! ## The contract -/

/-- Bit `j` of `v = hi * 2^64 + lo`, the shift modulo 128. -/
def bitOf (lo hi : BitVec 64) (j : Nat) : Nat := (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ (j % 128) % 2

def MOf (m : MachineData) : BitVec 64 := reg m .rdi
def bOf (m : MachineData) : Nat := (reg m .rsi).toNat % 2 ^ 32
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat % 2 ^ 32
/-- The `j`th `put`: cell `base + j` as a `u32`, the bit as an `F128`. -/
def fOf (m : MachineData) (j : Nat) : Nat × W2 :=
  ((bOf m + j) % 2 ^ 32, (BitVec.ofNat 64 (bitOf (reg m .rcx) (reg m .r8) j), 0#64))

/-- The stack `put_bits` needs: its frame and `put`'s. -/
def N : Nat := cStk + 56

/-- The model's run. -/
def R0 (m : MachineData) : Option MemW := putsF (fOf m) (memOf m.dmem (MOf m)) (nOf m)

section
variable [AllocModel]

/-- The precondition: see the module doc. -/
structure Pre (m : MachineData) : Prop where
  mem : MemAt N m (MOf m)
  fit : (R0 m).isSome

/-- The postcondition: see the module doc. -/
def Post (m m' : MachineData) : Prop :=
  (∀ mw, R0 m = some mw → reg m' .rax = 0 ∧ MemEff m.dmem m'.dmem (MOf m) (WinN N m) mw) ∧ Regs m m'

/-- The frame (the walks' region 0, 72 bytes): `put`'s return slot, the pushes, the return address. -/
def B (m : MachineData) : BitVec 64 := R 64 m

/-- The pushes `put_bits` restores and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(16, reg m .rbx), (24, reg m .r12), (32, reg m .r13), (40, reg m .r14), (48, reg m .r15), (56, reg m .rbp),
    (64, word m.dmem (rspOf m))]

variable [XHostV]

/-- The loop's head with `j` bits written. -/
structure H14 (k : Nat) (m : MachineData) (st : MachineState) (j : Nat) : Prop where
  pc : st.pc = Host.addrOf (k + 14)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rcx : reg st.data .rcx = BitVec.ofNat 64 j
  rbp : reg st.data .rbp = BitVec.ofNat 64 (nOf m)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (bOf m)
  r13 : reg st.data .r13 = MOf m
  r14 : reg st.data .r14 = reg m .r8
  r15 : reg st.data .r15 = reg m .rcx
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  le : j ≤ nOf m
  eff : ∃ mw, putsF (fOf m) (memOf m.dmem (MOf m)) j = some mw ∧
    MemEff m.dmem st.data.dmem (MOf m) (WinN N m) mw

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

section
variable [AllocModel] {m : MachineData}

/-- The stack as numbers. -/
theorem geo (h : MemAt N m (MOf m)) :
    (W N m).toNat = (rspOf m).toNat - (stack + N) ∧ (B m).toNat = (rspOf m).toNat - 64 ∧
      stack + N ≤ (rspOf m).toNat ∧ (W N m).toNat + (stack + N + 8) ≤ 2 ^ 64 := by
  have hs := h.stk
  have hsp := hs.sp
  have w := hs.wNw
  unfold NoWrap at w
  obtain ⟨h1, -⟩ := hs.nat
  have hc : N = 4152 := rfl
  exact ⟨h1, toNat_below (by omega_only [hsp, hc]), hsp, w⟩

/-- A frame byte is a window byte. -/
theorem fr_win (h : MemAt N m (MOf m)) {t : Nat} (ht : t < 72) : WinN N m (B m + BitVec.ofNat 64 t) := by
  obtain ⟨g1, g2, g3, g4⟩ := geo h
  have hc : N = 4152 := rfl
  have e : (B m + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 64 + t :=
    by rw [toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ht, hc]), g2]
  unfold WinN
  rw [X86.Sym.inRange_iff g4, e]
  omega_only [g1, g3, ht, hc]

/-- The frame, data memory at an effect from the entry. -/
theorem fr_map (h : MemAt N m (MOf m)) {d : DataMem} (hk : KeptOut m.dmem d (InMem m.dmem (MOf m))) :
    Mapped d (B m) 72 ∧ NoWrap (B m) 72 := by
  obtain ⟨g1, g2, g3, g4⟩ := geo h
  have hc : N = 4152 := rfl
  exact ⟨mapped_sub (h.winMap hk) h.stk.wNw (by rw [g1, g2]; omega_only [g3, hc])
    (by rw [g1, g2]; omega_only [g3, hc]), by unfold NoWrap; rw [g2]; omega_only [g3, g4, g1, hc]⟩

omit [AllocModel] in
/-- The frame's end. -/
theorem b72 (m : MachineData) : B m + BitVec.ofNat 64 72 = rspOf m + 8#64 := by
  rw [show BitVec.ofNat 64 72 = BitVec.ofNat 64 64 + 8#64 from rfl, ← BitVec.add_assoc]
  unfold B
  rw [r_add 64 m]

omit [AllocModel] in
variable [XHostV] in
/-- **A return restores the caller's registers.** -/
theorem exitR {st st' : MachineState} {S : SState} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hw : WordsAt st.data.dmem (B m) (ws m)) (hdf : st.data.df = m.df) (hFm : Mapped st.data.dmem (B m) 72)
    (hm : Match (Env.ofMachine st.data [(B m, 72)] vars ret) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 72))
    (hpops : popsOk S 0 pops = true)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.load 0 64 8).eval (Env.ofMachine st.data [(B m, 72)] vars ret))) :
    st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Regs m st'.data := by
  refine ⟨exit_ret (r := 0) (sz := 72) (o := 64) rfl hFm (by decide)
      (hw (64, word m.dmem (rspOf m)) (by simp [ws])) hpc,
    exit_rsp hm (r := 0) rfl hrsp (b72 m),
    exit_saved hm (r := 0) rfl hFm hpops (fun p hp => ?_) (fun q hq hn => ?_), hm.df.trans hdf⟩
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hw (16, reg m .rbx) (by simp [ws])⟩
    · exact ⟨by decide, hw (24, reg m .r12) (by simp [ws])⟩
    · exact ⟨by decide, hw (32, reg m .r13) (by simp [ws])⟩
    · exact ⟨by decide, hw (40, reg m .r14) (by simp [ws])⟩
    · exact ⟨by decide, hw (48, reg m .r15) (by simp [ws])⟩
    · exact ⟨by decide, hw (56, reg m .rbp) (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pops]) hn

end

end

end X86.Pilot.PBits
