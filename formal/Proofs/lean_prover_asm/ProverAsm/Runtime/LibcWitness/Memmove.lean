module

public import ProverAsm.Runtime.LibcWitness.MemBlocks
public import NativeRustcX64.Mem.Memcpy
public import Elf.X64.Frame
public import Bridge.ProverAsm.Statement.Runtime.Libc

/-!
# `memmove` meets its contract

`memmove_spec`: the witness's `memmove`, placed anywhere, meets `MemmoveSpec`. With the
destination equal to the source it returns at once. Below the source it copies forward, a byte
loop with RCX the offset (`Fwd`); above, backward, RCX the bytes left (`Bwd`). Either way the
bytes copied so far are a range `[lo, hi)` of the destination (`Copied`), and no source byte yet
to copy is among them: forward the copied bytes are below the source's next byte, backward above
it. The direction flag is kept by every step of a host without `cld` and `std` (`DfKept`).

The shared lemmas: `run0` runs a block without memory accesses; `spec_df` adds the direction
flag to a contract proved without it.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

/-- The `t`th source byte of `memmove(dest, src, n)` entered in `m`. -/
abbrev srcByte (m : MachineData) (t : Nat) : UInt8 :=
  (m.dmem.get? (reg m .rsi + BitVec.ofNat 64 t)).getD 0

/-- The destination's bytes `[lo, hi)` hold the source's, and memory is `m`'s outside them. -/
structure Copied (m : MachineData) (d : DataMem) (lo hi : Nat) : Prop where
  cop : ∀ t, lo ≤ t → t < hi → d.get? (reg m .rdi + BitVec.ofNat 64 t) = some (srcByte m t)
  same : ∀ p : BitVec 64, ¬ ((reg m .rdi).toNat + lo ≤ p.toNat ∧ p.toNat < (reg m .rdi).toNat + hi) →
    d.get? p = m.dmem.get? p

/-- **One byte more**: a write of the source's byte `t0` at the destination's byte `t0` and
nothing else extends the copied range `[lo, hi)` to `[lo', hi')`. -/
theorem Copied.extend {m : MachineData} {d0 d1 : DataMem} {lo hi lo' hi' t0 : Nat}
    (hnw : (reg m .rdi).toNat + (reg m .rdx).toNat ≤ 2 ^ 64) (hn : hi' ≤ (reg m .rdx).toNat)
    (h : Copied m d0 lo hi)
    (hw : d1.get? (reg m .rdi + BitVec.ofNat 64 t0) = some (srcByte m t0))
    (hout : ∀ p : BitVec 64, p.toNat ≠ (reg m .rdi).toNat + t0 → d1.get? p = d0.get? p)
    (hcover : ∀ t, lo' ≤ t → t < hi' → t = t0 ∨ (lo ≤ t ∧ t < hi))
    (hsub : lo' ≤ lo ∧ hi ≤ hi' ∧ lo' ≤ t0 ∧ t0 < hi') : Copied m d1 lo' hi' := by
  refine ⟨fun t h1 h2 => ?_, fun p hp => ?_⟩
  · by_cases ht : t = t0
    · subst ht
      exact hw
    · rcases hcover t h1 h2 with h' | ⟨h3, h4⟩
      · exact absurd h' ht
      · rw [hout _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega)]
        exact h.cop t h3 h4
  · rw [hout _ (by omega)]
    exact h.same p (by omega)

/-- The copied range `[0, n)` is `MemmovePost`'s memory. -/
theorem Copied.post {m : MachineData} {d : DataMem}
    (hnw : (reg m .rdi).toNat + (reg m .rdx).toNat ≤ 2 ^ 64)
    (h : Copied m d 0 (reg m .rdx).toNat) :
    BytesAt d (reg m .rdi) (NativeRustcX64.bytesOf m.dmem (reg m .rsi) (reg m .rdx).toNat) ∧
      SameOutside m.dmem d (InRange (reg m .rdi) (reg m .rdx).toNat) := by
  refine ⟨fun i hi => ?_, fun p hp => h.same p fun h' => hp ((inRange_iff hnw).mpr ⟨by omega, h'.2⟩)⟩
  simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  exact h.cop i (Nat.zero_le _) hi

/-- A copied range with nothing in it. -/
theorem Copied.empty (m : MachineData) (lo : Nat) : Copied m m.dmem lo lo :=
  ⟨fun _ h1 h2 => absurd h2 (by omega), fun _ _ => rfl⟩

/-- The source's bytes are `m`'s where the copied range leaves them. -/
theorem Copied.src {m : MachineData} {d : DataMem} {lo hi t : Nat} (h : Copied m d lo hi)
    (hns : (reg m .rsi).toNat + t < 2 ^ 64)
    (ht : ¬ ((reg m .rdi).toNat + lo ≤ (reg m .rsi).toNat + t ∧
      (reg m .rsi).toNat + t < (reg m .rdi).toNat + hi)) :
    d.get? (reg m .rsi + BitVec.ofNat 64 t) = m.dmem.get? (reg m .rsi + BitVec.ofNat 64 t) :=
  h.same _ (by rw [toNat_add_ofNat _ _ hns]; exact ht)

theorem eval_cmp_eq [Kraken.Labels] (env : Env) (a b : Reg64) :
    (SBool.cmp .eq .W64 (.reg a) (.reg b)).eval env = (env.regs a == env.regs b) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64]

theorem eval_cmp_ult [Kraken.Labels] (env : Env) (a b : Reg64) :
    (SBool.cmp .ult .W64 (.reg a) (.reg b)).eval env =
      decide ((env.regs a).toNat < (env.regs b).toNat) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult]

theorem toNat_sub_one {x : BitVec 64} {j : Nat} (h : x.toNat = j) (hj : 1 ≤ j) :
    (x - 1#64).toNat = j - 1 := by
  bv_omega

/-- A conditional branch's target, its condition `P`. -/
theorem pc_cond [Kraken.Labels] {env : Env} {c : SBool} {l : Label} {next : Int64} {st : MachineState}
    {P : Prop} [Decidable P] (h : PcOk env (.cond c l) next st) (hc : c.eval env = decide P) :
    st.pc = if P then Kraken.label! l else next := by
  simp only [PcOk, hc, decide_eq_true_eq] at h
  exact h

theorem toNat_eq_iff {n : Nat} {x y : BitVec n} : (x == y) = decide (x.toNat = y.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact ⟨fun h => h ▸ rfl, BitVec.eq_of_toNat_eq⟩

section
variable [Host] {k S : Nat}

/-- A block of `libc` without memory accesses, run from `init []`. -/
theorem run0 (hp : Placed libc k) {i : Nat} {b : List Directive} (hb : blocks[i]? = some b)
    (hne : b ≠ []) {S' : SState} {x : Exit} (hx : exec b (init []) = some (S', x))
    (hxc : ∀ l, x ≠ .call l) {st : MachineState} {R : MachineState → Prop}
    (hpc : st.pc = Host.addrOf (k + off i))
    (cont : ∀ st', Match (Env.ofMachine st.data []) S' st'.data →
      PcOk (Env.ofMachine st.data []) x (Host.addrOf (k + off (i + 1))) st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  exec_at (blk hp hb hne) hx (Env.wf_nil _) (fun l h => absurd h (hxc l)) hpc (match_nil _)
    fun st' hm hpc' => cont st' hm (by rwa [nxt hb] at hpc')

/-- A contract proved from the direction flag clear, in a host whose steps keep it, leaves it
clear. -/
theorem spec_df (hdf : DfKept) {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop}
    (h : ∀ m, P m → m.df = false → Eventually (step1 Host.exe)
      (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ⟨m, entry⟩) :
    Spec entry (fun m => P m ∧ m.df = false) (fun m m' => Q m m' ∧ m'.df = false) :=
  fun m ⟨hP, hd⟩ => Eventually.mono ((h m hP hd).dfKept hdf) fun _ ⟨⟨h1, h2, h3⟩, h4⟩ =>
    ⟨h1, h2, h3, h4.trans hd⟩

/-- `spec_df` for a precondition that holds the direction flag clear among other clauses. -/
theorem spec_df' (hdf : DfKept) {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (hP : ∀ m, P m → m.df = false)
    (h : ∀ m, P m → Eventually (step1 Host.exe)
      (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ⟨m, entry⟩) :
    Spec entry P (fun m m' => Q m m' ∧ m'.df = false) :=
  fun m hm => Eventually.mono ((h m hm).dfKept hdf) fun _ ⟨⟨h1, h2, h3⟩, h4⟩ =>
    ⟨h1, h2, h3, h4.trans (hP m hm)⟩

/-! ## `memmove` -/

/-- The registers `memmove`'s loops keep: RAX the destination, RSI the source, RDX the length,
RSP, and the callee-saved registers. -/
structure Regs (m st : MachineData) : Prop where
  rax : reg st .rax = reg m .rdi
  rsi : reg st .rsi = reg m .rsi
  rdx : reg st .rdx = reg m .rdx
  rsp : reg st .rsp = rspOf m
  saved : Saved m st

/-- `memmove`'s postcondition, reached. -/
abbrev MPost (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ MemmovePost m st.data

/-- A block from `init []` that keeps RAX, RSI, RDX, RSP and writes nothing keeps `Regs` and
memory. -/
theorem Regs.run0 {m st st' : MachineData} {S' : SState} (h : Regs m st)
    (hm : Match (Env.ofMachine st []) S' st')
    (hrax : S'.reg .rax = some (.reg .rax)) (hrsi : S'.reg .rsi = some (.reg .rsi))
    (hrdx : S'.reg .rdx = some (.reg .rdx)) (hrsp : S'.reg .rsp = some (.reg .rsp))
    (hmem : S'.mem = []) (hk : keeps (init []) S' = true) :
    Regs m st' ∧ st'.dmem = st.dmem :=
  ⟨⟨(Match.reg_eq (match_nil _) hm rfl hrax).trans h.rax,
    (Match.reg_eq (match_nil _) hm rfl hrsi).trans h.rsi,
    (Match.reg_eq (match_nil _) hm rfl hrdx).trans h.rdx,
    (Match.reg_eq (match_nil _) hm rfl hrsp).trans h.rsp,
    h.saved.trans (Match.saved (match_nil _) hm (Env.wf_nil _) rfl hk)⟩,
    hm.dmem_eq (Env.wf_nil _) hmem⟩

/-- From `libcw_mm_done` with the whole range copied: `retq`. -/
theorem mm_finish (hp : Placed libc k) {m : MachineData} (hpre : MemmovePre S m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + off 8)) (hr : Regs m st.data)
    (hc : Copied m st.data.dmem 0 (reg m .rdx).toNat) :
    Eventually (step1 Host.exe) (MPost m) st := by
  obtain ⟨hstk, -, -, hnd, -, hsp⟩ := hpre
  unfold NoWrap at hnd
  unfold Apart at hsp
  have hslot : ∀ i < 8, st.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi =>
    hc.same _ (by rw [toNat_add_ofNat _ _ (by have := hstk.2.1; omega)]; omega)
  refine Eventually.mono (ret_then (blk hp rfl (by simp [mm8])) e_mm8 rfl rfl rfl (by decide) hpc
    (stackOk_zero hstk) hr.rsp hslot) fun st' ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h4.trans hr.rax, ?_⟩
  obtain ⟨hb, hs⟩ := hc.post hnd
  exact ⟨by rw [h3]; exact hb, fun p hp' => by rw [h3]; exact hs p hp', hr.saved.trans h5⟩

/-- The backward loop's head with `j` bytes left. -/
structure Bwd (m : MachineData) (k j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + off 3)
  regs : Regs m st.data
  rcx : (reg st.data .rcx).toNat = j
  le : j ≤ (reg m .rdx).toNat
  copied : Copied m st.data.dmem j (reg m .rdx).toNat

/-- The forward loop's head after `j` bytes. -/
structure Fwd (m : MachineData) (k j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + off 6)
  regs : Regs m st.data
  rcx : (reg st.data .rcx).toNat = j
  le : j ≤ (reg m .rdx).toNat
  copied : Copied m st.data.dmem 0 j

/-- **One byte backward**. -/
theorem bwd_step (hp : Placed libc k) {m : MachineData} (hpre : MemmovePre S m)
    (hlt : (reg m .rsi).toNat < (reg m .rdi).toNat) {j : Nat} {st : MachineState}
    (hI : Bwd m k j st) :
    Eventually (step1 Host.exe) (fun st' => MPost m st' ∨ ∃ j' < j, Bwd m k j' st') st := by
  have hpre' := hpre
  obtain ⟨-, hmd, -, hnd, hns, -⟩ := hpre'
  unfold NoWrap at hnd hns
  refine run0 hp rfl (by simp [mm3]) e_mm3 (fun _ h => nomatch h) hI.pc fun st1 hm1 hpc1 => ?_
  obtain ⟨hr1, hd1⟩ := hI.regs.run0 hm1 rfl rfl rfl rfl rfl (by decide)
  have hpc1 := pc_cond (P := j = 0) hpc1 (by
    rw [eval_test_self, toNat_eq_iff]
    simp [Sym.eval, hI.rcx])
  by_cases hj : j = 0
  · subst hj
    rw [ite_eq_left rfl, lbl hp (i := 8) rfl] at hpc1
    exact Eventually.mono (mm_finish hp hpre hpc1 hr1 (hd1 ▸ hI.copied)) fun _ h => .inl h
  · rw [ite_eq_right hj] at hpc1
    have hn := hI.le
    have hrcx1 : (st1.data.regs.get64 .rcx).toNat = j :=
      (congrArg BitVec.toNat (Match.reg_eq (r := .rcx) (match_nil _) hm1 rfl rfl)).trans hI.rcx
    let env := Env.ofMachine st1.data
      [(reg m .rdi + BitVec.ofNat 64 (j - 1), 1), (reg m .rsi + BitVec.ofNat 64 (j - 1), 1)]
    have hdi : (reg m .rdi + BitVec.ofNat 64 (j - 1)).toNat = (reg m .rdi).toNat + (j - 1) :=
      toNat_add_ofNat _ _ (by omega)
    have hsi : (reg m .rsi + BitVec.ofNat 64 (j - 1)).toNat = (reg m .rsi).toNat + (j - 1) :=
      toNat_add_ofNat _ _ (by omega)
    have hwf : env.WF := by
      refine Env.wf_of ⟨⟨fun i hi => ?_, ?_⟩, ⟨fun i hi => ?_, ?_⟩, trivial⟩
        (List.pairwise_pair.mpr ?_)
      · rw [Env.ofMachine_mem0, addr_add]
        exact hr1.saved.2 _ (hmd _ (by simp only at hi; omega))
      · show _ + 1 ≤ _
        omega
      · rw [Env.ofMachine_mem0, addr_add]
        exact hr1.saved.2 _ (hpre.2.2.1 _ (by simp only at hi; omega))
      · show _ + 1 ≤ _
        omega
      · show (reg m .rdi + BitVec.ofNat 64 (j - 1)).toNat + 1 ≤ (reg m .rsi + BitVec.ofNat 64 (j - 1)).toNat ∨
          (reg m .rsi + BitVec.ofNat 64 (j - 1)).toNat + 1 ≤ (reg m .rdi + BitVec.ofNat 64 (j - 1)).toNat
        rw [hdi, hsi]
        omega
    have hm : Match env sBwd st1.data := match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial
      ⟨by
        simp only [eval_ix, Env.ofMachine_regs, Env.base_ofMachine_eq, hr1.rax]
        have := ofNat_toNat_eq hrcx1
        simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some]
        rw [this]
        bv_omega,
       by
        simp only [eval_ix, Env.ofMachine_regs, Env.base_ofMachine_eq, hr1.rsi]
        have := ofNat_toNat_eq hrcx1
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.getD_some]
        rw [this]
        bv_omega, trivial⟩
    refine exec_at (blk hp rfl (by simp [mm4])) e_mm4 hwf (fun _ h => nomatch h) hpc1 hm
      fun st2 hm2 hpc2 => .done _ (.inr ⟨j - 1, by omega, ?_⟩)
    simp only [PcOk] at hpc2
    have hrcx2 : (reg st2.data .rcx).toNat = j - 1 := by
      show (st2.data.regs.get64 .rcx).toNat = _
      have h := hm2.regs .rcx _ rfl
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, env] at h
      rw [h]
      exact toNat_sub_one hrcx1 (by omega)
    have hw : st2.data.dmem.get? (reg m .rdi + BitVec.ofNat 64 (j - 1)) =
        some (srcByte m (j - 1)) := by
      have h := hm2.bytesAt_write (r := 0) (o := 0) (n := 1)
        (b := reg m .rdi + BitVec.ofNat 64 (j - 1)) (sz := 1) rfl (by omega)
        (fun i hi => findWrite_head hi) 0 (by simp)
      simp only [List.getElem_map, List.getElem_range, BitVec.add_zero] at h
      rw [h]
      congr 1
      show byteOf (UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 (env.load 1 0 1))) 0 = _
      rw [Memcpy.byteOf_movzb, byteOf_load (by decide) (by decide), Env.base_ofMachine _ _ _ _ rfl,
        Env.ofMachine_mem0, Nat.zero_add, BitVec.add_zero, hd1,
        hI.copied.src (by omega) (by omega)]
    have hout : ∀ p : BitVec 64, p.toNat ≠ (reg m .rdi).toNat + (j - 1) →
        st2.data.dmem.get? p = st.data.dmem.get? p := by
      intro p hp'
      rw [hm2.get?_mem0 hwf, Env.ofMachine_mem0, hd1]
      rintro ⟨w, hw, b, sz, hb, h1, h2⟩
      cases hw with
      | head =>
        cases hb
        dsimp only at h1 h2
        rw [hdi] at h1 h2
        omega
      | tail _ hw => cases hw
    exact ⟨hpc2.trans (lbl hp (i := 3) rfl),
      ⟨(Match.reg_eq hm hm2 rfl rfl).trans hr1.rax, (Match.reg_eq hm hm2 rfl rfl).trans hr1.rsi,
        (Match.reg_eq hm hm2 rfl rfl).trans hr1.rdx, (Match.reg_eq hm hm2 rfl rfl).trans hr1.rsp,
        hr1.saved.trans (Match.saved hm hm2 hwf rfl (by decide))⟩,
      hrcx2, by omega,
      hI.copied.extend hnd (Nat.le_refl _) hw hout (fun t h1 h2 => by omega) (by omega)⟩

/-- **One byte forward**. -/
theorem fwd_step (hp : Placed libc k) {m : MachineData} (hpre : MemmovePre S m)
    (hlt : (reg m .rdi).toNat < (reg m .rsi).toNat) {j : Nat} {st : MachineState}
    (hI : Fwd m k j st) :
    Eventually (step1 Host.exe)
      (fun st' => MPost m st' ∨ ∃ j' < (reg m .rdx).toNat - j, ∃ i, j' = (reg m .rdx).toNat - i ∧
        Fwd m k i st') st := by
  have hpre' := hpre
  obtain ⟨-, hmd, -, hnd, hns, -⟩ := hpre'
  unfold NoWrap at hnd hns
  refine run0 hp rfl (by simp [mm6]) e_mm6 (fun _ h => nomatch h) hI.pc fun st1 hm1 hpc1 => ?_
  obtain ⟨hr1, hd1⟩ := hI.regs.run0 hm1 rfl rfl rfl rfl rfl (by decide)
  have hpc1 := pc_cond (P := j = (reg m .rdx).toNat) hpc1 (by
    rw [eval_cmp_eq, toNat_eq_iff]
    simp [hI.rcx, hI.regs.rdx])
  by_cases hj : j = (reg m .rdx).toNat
  · rw [ite_eq_left hj, lbl hp (i := 8) rfl] at hpc1
    have hc := hI.copied
    rw [hj] at hc
    exact Eventually.mono (mm_finish hp hpre hpc1 hr1 (hd1 ▸ hc)) fun _ h => .inl h
  · rw [ite_eq_right hj] at hpc1
    have hn : j < (reg m .rdx).toNat := by have := hI.le; omega
    have hrcx1 : (st1.data.regs.get64 .rcx).toNat = j :=
      (congrArg BitVec.toNat (Match.reg_eq (r := .rcx) (match_nil _) hm1 rfl rfl)).trans hI.rcx
    let env := Env.ofMachine st1.data
      [(reg m .rdi + BitVec.ofNat 64 j, 1), (reg m .rsi + BitVec.ofNat 64 j, 1)]
    have hdi : (reg m .rdi + BitVec.ofNat 64 j).toNat = (reg m .rdi).toNat + j :=
      toNat_add_ofNat _ _ (by omega)
    have hsi : (reg m .rsi + BitVec.ofNat 64 j).toNat = (reg m .rsi).toNat + j :=
      toNat_add_ofNat _ _ (by omega)
    have hwf : env.WF := by
      refine Env.wf_of ⟨⟨fun i hi => ?_, ?_⟩, ⟨fun i hi => ?_, ?_⟩, trivial⟩
        (List.pairwise_pair.mpr ?_)
      · rw [Env.ofMachine_mem0, addr_add]
        exact hr1.saved.2 _ (hmd _ (by simp only at hi; omega))
      · show _ + 1 ≤ _
        omega
      · rw [Env.ofMachine_mem0, addr_add]
        exact hr1.saved.2 _ (hpre.2.2.1 _ (by simp only at hi; omega))
      · show _ + 1 ≤ _
        omega
      · show (reg m .rdi + BitVec.ofNat 64 j).toNat + 1 ≤ (reg m .rsi + BitVec.ofNat 64 j).toNat ∨
          (reg m .rsi + BitVec.ofNat 64 j).toNat + 1 ≤ (reg m .rdi + BitVec.ofNat 64 j).toNat
        rw [hdi, hsi]
        omega
    have hm : Match env sFwd st1.data := match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial
      ⟨by
        simp only [eval_ix, Env.ofMachine_regs, Env.base_ofMachine_eq, hr1.rax]
        have := ofNat_toNat_eq hrcx1
        simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some]
        rw [this]
        bv_omega,
       by
        simp only [eval_ix, Env.ofMachine_regs, Env.base_ofMachine_eq, hr1.rsi]
        have := ofNat_toNat_eq hrcx1
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.getD_some]
        rw [this]
        bv_omega, trivial⟩
    refine exec_at (blk hp rfl (by simp [mm7])) e_mm7 hwf (fun _ h => nomatch h) hpc1 hm
      fun st2 hm2 hpc2 => .done _ (.inr ⟨_, by omega, j + 1, rfl, ?_⟩)
    simp only [PcOk] at hpc2
    have hrcx2 : (reg st2.data .rcx).toNat = j + 1 := by
      show (st2.data.regs.get64 .rcx).toNat = _
      have h := hm2.regs .rcx _ rfl
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, env] at h
      rw [h]
      exact Memcpy.toNat_add_lit hrcx1 (by omega)
    have hw : st2.data.dmem.get? (reg m .rdi + BitVec.ofNat 64 j) = some (srcByte m j) := by
      have h := hm2.bytesAt_write (r := 0) (o := 0) (n := 1)
        (b := reg m .rdi + BitVec.ofNat 64 j) (sz := 1) rfl (by omega)
        (fun i hi => findWrite_head hi) 0 (by simp)
      simp only [List.getElem_map, List.getElem_range, BitVec.add_zero] at h
      rw [h]
      congr 1
      show byteOf (UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 (env.load 1 0 1))) 0 = _
      rw [Memcpy.byteOf_movzb, byteOf_load (by decide) (by decide), Env.base_ofMachine _ _ _ _ rfl,
        Env.ofMachine_mem0, Nat.zero_add, BitVec.add_zero, hd1,
        hI.copied.src (by omega) (by omega)]
    have hout : ∀ p : BitVec 64, p.toNat ≠ (reg m .rdi).toNat + j →
        st2.data.dmem.get? p = st.data.dmem.get? p := by
      intro p hp'
      rw [hm2.get?_mem0 hwf, Env.ofMachine_mem0, hd1]
      rintro ⟨w, hw, b, sz, hb, h1, h2⟩
      cases hw with
      | head =>
        cases hb
        dsimp only at h1 h2
        rw [hdi] at h1 h2
        omega
      | tail _ hw => cases hw
    exact ⟨hpc2.trans (lbl hp (i := 6) rfl),
      ⟨(Match.reg_eq hm hm2 rfl rfl).trans hr1.rax, (Match.reg_eq hm hm2 rfl rfl).trans hr1.rsi,
        (Match.reg_eq hm hm2 rfl rfl).trans hr1.rdx, (Match.reg_eq hm hm2 rfl rfl).trans hr1.rsp,
        hr1.saved.trans (Match.saved hm hm2 hwf rfl (by decide))⟩,
      hrcx2, by omega,
      hI.copied.extend hnd (by omega) hw hout (fun t h1 h2 => by omega) (by omega)⟩

/-- **`memmove` meets its contract** wherever placed, in a host whose steps keep the direction
flag. -/
theorem memmove_spec (hp : Placed libc k) (hdf : DfKept) : MemmoveSpec S := by
  refine spec_df hdf fun m hpre _ => ?_
  have hpre' := hpre
  obtain ⟨hstk, hmd, -, hnd, hns, -⟩ := hpre'
  unfold NoWrap at hnd hns
  suffices Eventually (step1 Host.exe) (MPost m) ⟨m, Host.addrOf (k + off 0)⟩ by
    rw [lbl hp (i := 0) rfl]
    exact Eventually.mono this fun st ⟨h1, h2, h3⟩ => ⟨h1, h2, upToScratch_of h3 h3.2.2.2.2⟩
  refine run0 hp rfl (by simp [mm0]) e_mm0 (fun _ h => nomatch h) rfl fun st1 hm1 hpc1 => ?_
  have hr1 : Regs m st1.data :=
    ⟨hm1.regs .rax _ rfl, Match.reg_eq (match_nil _) hm1 rfl rfl,
      Match.reg_eq (match_nil _) hm1 rfl rfl, Match.reg_eq (match_nil _) hm1 rfl rfl,
      Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl (by decide)⟩
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq (Env.wf_nil _) rfl
  have hrdi1 : reg st1.data .rdi = reg m .rdi := Match.reg_eq (match_nil _) hm1 rfl rfl
  have hpc1 := pc_cond (P := (reg m .rdi).toNat = (reg m .rsi).toNat) hpc1 (by
    rw [eval_cmp_eq, toNat_eq_iff]
    rfl)
  by_cases heq : (reg m .rdi).toNat = (reg m .rsi).toNat
  · rw [ite_eq_left heq, lbl hp (i := 8) rfl] at hpc1
    refine mm_finish hp hpre hpc1 hr1 ⟨fun t _ ht => ?_, fun p _ => by rw [hd1]⟩
    have hds : reg m .rdi = reg m .rsi := BitVec.eq_of_toNat_eq heq
    rw [hd1, hds]
    have := hmd t ht
    rw [hds] at this
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp this
    simp only [srcByte, hv, Option.getD_some]
  · rw [ite_eq_right heq] at hpc1
    refine run0 hp rfl (by simp [mm1]) e_mm1 (fun _ h => nomatch h) hpc1 fun st2 hm2 hpc2 => ?_
    obtain ⟨hr2, hd2⟩ := hr1.run0 hm2 rfl rfl rfl rfl rfl (by decide)
    have hrdi2 : reg st2.data .rdi = reg m .rdi := (Match.reg_eq (match_nil _) hm2 rfl rfl).trans hrdi1
    have hpc2 := pc_cond (P := (reg m .rdi).toNat < (reg m .rsi).toNat) hpc2 (by
      rw [eval_cmp_ult]
      show decide ((reg st1.data .rdi).toNat < (reg st1.data .rsi).toNat) = _
      rw [hrdi1, hr1.rsi])
    by_cases hlt : (reg m .rdi).toNat < (reg m .rsi).toNat
    · rw [ite_eq_left hlt, lbl hp (i := 5) rfl] at hpc2
      refine run0 hp rfl (by simp [mm5]) e_mm5 (fun _ h => nomatch h) hpc2 fun st3 hm3 hpc3 => ?_
      obtain ⟨hr3, hd3⟩ := hr2.run0 hm3 rfl rfl rfl rfl rfl (by decide)
      have hrcx3 : (reg st3.data .rcx).toNat = 0 := by
        show (st3.data.regs.get64 .rcx).toNat = 0
        rw [hm3.regs .rcx _ rfl]
        rfl
      simp only [PcOk] at hpc3
      have hI : Fwd m k 0 st3 := ⟨hpc3, hr3, hrcx3, Nat.zero_le _,
        by rw [hd3, hd2, hd1]; exact Copied.empty m 0⟩
      exact Sym.loop (fun μ st => ∃ i, μ = (reg m .rdx).toNat - i ∧ Fwd m k i st)
        (fun _ _ ⟨i, hμ, hI⟩ => Eventually.mono (fwd_step hp hpre hlt hI) fun st' h =>
          h.imp_right fun ⟨j', hj', i', h1, h2⟩ => ⟨j', hμ ▸ hj', i', h1, h2⟩) ⟨0, rfl, hI⟩
    · rw [ite_eq_right hlt] at hpc2
      have hgt : (reg m .rsi).toNat < (reg m .rdi).toNat := by omega
      refine run0 hp rfl (by simp [mm2]) e_mm2 (fun _ h => nomatch h) hpc2 fun st3 hm3 hpc3 => ?_
      obtain ⟨hr3, hd3⟩ := hr2.run0 hm3 rfl rfl rfl rfl rfl (by decide)
      have hrcx3 : (reg st3.data .rcx).toNat = (reg m .rdx).toNat := by
        show (st3.data.regs.get64 .rcx).toNat = _
        rw [hm3.regs .rcx _ rfl]
        show (reg st2.data .rdx).toNat = _
        rw [hr2.rdx]
      simp only [PcOk] at hpc3
      have hI : Bwd m k (reg m .rdx).toNat st3 := ⟨hpc3, hr3, hrcx3, Nat.le_refl _,
        by rw [hd3, hd2, hd1]; exact Copied.empty m _⟩
      exact Sym.loop (fun μ st => Bwd m k μ st)
        (fun _ _ hI => bwd_step hp hpre hgt hI) hI

end

end

end ProverAsm.Runtime.LibcWitness
