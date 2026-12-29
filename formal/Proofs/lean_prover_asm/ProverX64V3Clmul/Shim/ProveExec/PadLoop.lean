module

public import ProverX64V3Clmul.Shim.ProveExec.LibRuns
public import ProverX64V3Clmul.Shim.ProveExec.PadChunk
import ProverX64V3Clmul.Shim.Drop.Run
import ProverAsm.Heavy

/-!
# The padding's loop in `cpu::prove_execution`: the whole slice is zeroed (x86-64)

- `pad_loop`, directives 1186 to 1552: from the loop's head at chunk `t`, the run zeroes the slice from that chunk to its end and leaves the loop.
- `pad_inline`, 1178 to 1552: the same from the loop's entry, for the whole slice.

`PadMem` is what the loop needs: the runtime's precondition, the frame's words, the chunks' number in RBX, and that the slice is mapped and apart from the frame,
the call's stack and the runtime. It is a hypothesis, and so is `memset`'s contract. The code from 1050 to 1178 is in `PadTail`.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Shim.Drop.Trace (sl Runs)

@[expose] public section

/-- **What the loop needs before it starts** (1178), for the slice of `n` words at `base`: RBX the number of chunks. -/
structure PadMem [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (base : BitVec 64) (n : Nat) (m : MachineData) : Prop where
  pre : RtPre rt (S + 8) σ m
  al : (rspOf m).toNat % 16 = 0
  df : m.df = false
  fr : NoWrap (rspOf m) 2208
  ptr : ProverAsm.Runtime.WordAt m.dmem (rspOf m + 1344#64) 8 base.toNat
  chunk : ProverAsm.Runtime.WordAt m.dmem (rspOf m + 1352#64) 8 65536
  len : ProverAsm.Runtime.WordAt m.dmem (rspOf m + 1360#64) 8 n
  pair : ProverAsm.Runtime.WordAt m.dmem (rspOf m + 2200#64) 8 (rspOf m + 1344#64).toNat
  rbx : reg m .rbx = BitVec.ofNat 64 ((n + 65535) / 65536)
  map : Mapped m.dmem base (8 * n)
  wrap : NoWrap base (8 * n)
  off : ∀ q, InRange base (8 * n) q → ¬ scratchRet m (S + 8) q ∧ ¬ InRange (rspOf m) 2208 q ∧ ¬ σ.own q
  got : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange base (8 * n) (gotAddr l + BitVec.ofNat 64 i)

/-- **What the loop needs at its head** (1186): with it R14 the pair's address, RBP `memset`'s. -/
structure PadAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (base : BitVec 64) (n : Nat) (m : MachineData) : Prop
    extends PadMem rt S σ base n m where
  r14 : reg m .r14 = rspOf m + 2192#64
  rbp : reg m .rbp = addrOf "memset"

end

public section

/-- `1226`: back to the count. -/
theorem blk1226 : Runs (sl peCode 1226 1) (init []) fun S' x => x = .jump ".LCpuProveExecution_192" ∧ S'.mem = [] ∧
    Keeps [.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15] S' := by
  decide +kernel

/-- `1182` to `1186`: the next chunk's index, and the test for the last. -/
theorem blk1182 : Runs (sl peCode 1182 4) (init []) fun S' x =>
    x = .cond (.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.reg .r15) (.lit 1))) ".LCpuProveExecution_250" ∧ S'.mem = [] ∧
    Keeps [.rsp, .rbx, .rbp, .r12, .r13, .r14] S' ∧ S'.reg .r15 = some (.bin .add .W64 (.reg .r15) (.lit 1)) := by
  decide +kernel

theorem loop_code : peCode[1182]? = some (.label ".LCpuProveExecution_192") ∧ peCode[1552]? = some (.label ".LCpuProveExecution_250") := by
  decide +kernel

section
variable {rt : Runtime} {S n : Nat} {σ : RtState} {base : BitVec 64} {m m' : MachineData}

theorem mem_loop {r : Reg64} (hr : r ∈ [Reg64.rbx, .r12, .r13]) : r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  tauto

theorem add_sub_self (b x : BitVec 64) : b + x - b = x := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

/-- A byte of the frame, from byte 8 on, is off a call's stack. -/
theorem frame_off_stack (h : StackOk m S) (hF : NoWrap (rspOf m) 2208) {o : Nat} (h8 : 8 ≤ o) (ho : o < 2208) :
    ¬ scratchRet m S (rspOf m + BitVec.ofNat 64 o) := fun hx => by
  unfold NoWrap at hF
  have h1 := h.1
  have e : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hx := (Runtime.inRange_iff (by omega)).1 hx
  have : (rspOf m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat + o := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  omega

/-- **The loop's state after writes in the slice and the call's stack.** -/
theorem PadMem.next [Kraken.Labels] (h : PadMem rt S σ base n m) (hr : rspOf m' = rspOf m) (hdf : m'.df = false) (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem fun q => InRange base (8 * n) q ∨ scratchRet m (S + 8) q)
    (hb : reg m' .rbx = reg m .rbx) : PadMem rt S σ base n m' := by
  have w : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 2208 → ProverAsm.Runtime.WordAt m.dmem (rspOf m + BitVec.ofNat 64 o) 8 v →
      ProverAsm.Runtime.WordAt m'.dmem (rspOf m + BitVec.ofNat 64 o) 8 v := fun {o v} h8 ho hw => hw.of_agree fun i hi => by
    refine hs _ fun hx => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx
    · exact (h.off _ hx).2.1 (Runtime.inRange_add (by omega) (by omega))
    · exact frame_off_stack h.pre.1 h.fr (by omega) (by omega) hx
  exact
    { pre := RtPre.of_same h.pre hr hk hs (fun q hq => hq.elim (fun hq => (h.off q hq).2.2) (h.pre.2.2.2.1 q)) fun l hl i hi hq =>
        hq.elim (h.got l hl i hi) (h.pre.2.2.2.2.2 l hl i hi)
      al := by rw [hr]; exact h.al
      df := hdf
      fr := by rw [hr]; exact h.fr
      ptr := by rw [hr]; exact w (by decide) (by decide) h.ptr
      chunk := by rw [hr]; exact w (by decide) (by decide) h.chunk
      len := by rw [hr]; exact w (by decide) (by decide) h.len
      pair := by rw [hr]; exact w (by decide) (by decide) h.pair
      rbx := hb.trans h.rbx
      map := fun i hi => hk _ (h.map i hi)
      wrap := h.wrap
      off := fun q hq => by
        have := h.off q hq
        refine ⟨fun hx => this.1 ?_, by rw [hr]; exact this.2.1, this.2.2⟩
        unfold scratchRet at hx ⊢
        rwa [hr] at hx
      got := h.got }

end

section
variable [Host] {k S n : Nat} {rt : Runtime} {σ : RtState} {base : BitVec 64}

/-- **The loop over the chunks** (1186 to 1552), from chunk `t`, `r` more after it: every byte of the slice from this chunk on is zero, and nothing else changes
but the calls' stack. -/
theorem pad_loop (hp : NativeRustcX64.Placed peCode k) (hspec : MemsetSpec S) : ∀ (r t : Nat) (st : MachineState), t + 1 + r = (n + 65535) / 65536 →
    65536 * t < n → st.pc = Host.addrOf (k + 1186) → PadAt rt S σ base n st.data → reg st.data .r15 = BitVec.ofNat 64 t →
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 1552) ∧ rspOf s.data = rspOf st.data ∧ PadAt rt S σ base n s.data ∧
      (∀ i, 8 * (65536 * t) ≤ i → i < 8 * n → s.data.dmem.get? (base + BitVec.ofNat 64 i) = some 0) ∧ Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (fun q => (∃ i, 8 * (65536 * t) ≤ i ∧ i < 8 * n ∧ q = base + BitVec.ofNat 64 i) ∨ scratchRet st.data (S + 8) q) ∧
      ∀ r ∈ [Reg64.rbx, .r12, .r13], s.data.regs.get64 r = st.data.regs.get64 r) st := by
  intro r
  induction r with
  | zero | succ r ih => ?_
  all_goals
    intro t st hr ht hpc I h15
    have hwr := I.wrap
    unfold NoWrap at hwr
    refine Eventually.bind (pad_chunk (t := t) hp hpc I.pre I.al I.df I.ptr I.chunk I.len I.pair I.r14 (by rw [h15, BitVec.toNat_ofNat]; omega) I.rbp ht I.map
      I.wrap (fun q hq => (I.off q hq).1) hspec) fun s1 ⟨hpc1, hr1, hdf1, hz, hk1, hs1, hg1⟩ => ?_
    obtain ⟨S2, x2, hx2, rfl, hm2, hk2⟩ := blk1226
    refine blkE hp hx2 (by decide) (by decide) nofun (Env.wf_nil _ (fun _ => 0) 0) (match_nil _ 0) hpc1 fun s2 M2 hpc2 => ?_
    obtain ⟨S3, x3, hx3, rfl, hm3, hk3, h153⟩ := blk1182
    refine blkE hp hx3 (by decide) (by decide) nofun (Env.wf_nil _ (fun _ => 0) 0) (match_nil _ 0) (hpc2.trans (hp.label loop_code.1)) fun s3 M3 hpc3 => ?_
    have hd3 : s3.data.dmem = s1.data.dmem := (M3.dmem_eq (Env.wf_nil _ _ _) hm3).trans (M2.dmem_eq (Env.wf_nil _ _ _) hm2)
    have g : ∀ r ∈ [Reg64.rsp, .rbx, .rbp, .r12, .r13, .r14], s3.data.regs.get64 r = s1.data.regs.get64 r := fun r hr =>
      (M3.regs _ _ (hk3 r hr)).trans (M2.regs _ _ (hk2 r (List.mem_append_left [Reg64.r15] hr)))
    have g' : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14], s3.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
      (g r (List.mem_cons_of_mem _ hr)).trans (hg1 r (List.mem_append_left [Reg64.r15] hr))
    have e15 : s2.data.regs.get64 .r15 = BitVec.ofNat 64 t := (M2.regs _ _ (hk2 .r15 (by simp))).trans ((hg1 .r15 (by simp)).trans h15)
    have ebx : s2.data.regs.get64 .rbx = BitVec.ofNat 64 ((n + 65535) / 65536) := (M2.regs _ _ (hk2 .rbx (by simp))).trans ((hg1 .rbx (by simp)).trans I.rbx)
    have e153 : reg s3.data .r15 = BitVec.ofNat 64 (t + 1) := by
      rw [show reg s3.data .r15 = _ from M3.regs _ _ h153]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
      rw [e15, BitVec.ofNat_add]
    have hr3 : rspOf s3.data = rspOf st.data := (g .rsp (by simp)).trans hr1
    -- the chunk is a part of the slice
    have hch : ∀ q, InRange (base + BitVec.ofNat 64 (8 * (65536 * t))) (8 * min 65536 (n - 65536 * t)) q →
        ∃ i, 8 * (65536 * t) ≤ i ∧ i < 8 * min (65536 * (t + 1)) n ∧ q = base + BitVec.ofNat 64 i := fun q hq => by
      refine ⟨8 * (65536 * t) + (q - (base + BitVec.ofNat 64 (8 * (65536 * t)))).toNat, by omega, by unfold InRange at hq; omega, ?_⟩
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← BitVec.add_assoc, BitVec.add_comm, BitVec.sub_add_cancel]
    have hsl : ∀ i, i < 8 * n → InRange base (8 * n) (base + BitVec.ofNat 64 i) := fun i hi => by
      unfold InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
    have hk3' : Kept st.data.dmem s3.data.dmem := by rw [hd3]; exact hk1
    have hz3 : ∀ i, 8 * (65536 * t) ≤ i → i < 8 * min (65536 * (t + 1)) n → s3.data.dmem.get? (base + BitVec.ofNat 64 i) = some 0 := fun i h1 h2 => by
      have := hz (i - 8 * (65536 * t)) (by rw [List.length_replicate]; omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' h1, List.getElem_replicate] at this
      rw [hd3]
      exact this
    have I3 : PadAt rt S σ base n s3.data :=
      { I.toPadMem.next hr3 (M3.df.trans (M2.df.trans hdf1)) hk3'
          (by rw [hd3]; exact hs1.mono fun q hq => hq.imp (fun hq => by obtain ⟨i, _, h2, rfl⟩ := hch q hq; exact hsl i (by omega)) id) (g' .rbx (by simp)) with
        r14 := by rw [hr3]; exact (g' .r14 (by simp)).trans I.r14
        rbp := (g' .rbp (by simp)).trans I.rbp }
    simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, e15, ebx, ← hr] at hpc3
  · -- the last chunk
    simp only [Nat.add_zero, BitVec.ofNat_add, beq_self_eq_true, ↓reduceIte] at hpc3
    refine .done _ ⟨hpc3.trans (hp.label loop_code.2), hr3, I3, fun i h1 h2 => hz3 i h1 (by omega), hk3', ?_, fun r hr => g' r (mem_loop hr)⟩
    rw [hd3]
    exact hs1.mono fun q hq => hq.imp (fun hq => by obtain ⟨i, h1, h2, h3⟩ := hch q hq; exact ⟨i, h1, by omega, h3⟩) id
  · have hne : (BitVec.ofNat 64 (t + 1 + (r + 1)) == BitVec.ofNat 64 t + BitVec.ofNat 64 1) = false := by
      rw [beq_eq_false_iff_ne, ← BitVec.ofNat_add]
      intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hpc3
    refine (ih (t + 1) s3 (by omega) (by omega) hpc3 I3 e153).mono fun s ⟨a1, a2, a3, a4, a5, a6, a7⟩ => ⟨a1, a2.trans hr3, a3, fun i h1 h2 => ?_,
      fun q hq => a5 q (hk3' q hq), fun q hq => ?_, fun r hr => (a7 r hr).trans (g' r (mem_loop hr))⟩
    · by_cases h : 8 * (65536 * (t + 1)) ≤ i
      · exact a4 i h h2
      · refine (a6 _ fun hx => ?_).trans (hz3 i h1 (by omega))
        rcases hx with ⟨j, h3, h4, h5⟩ | hx
        · have := congrArg (fun x => (x - base).toNat) h5
          simp only [add_sub_self, BitVec.toNat_ofNat] at this
          omega
        · exact (I3.off _ (hsl i h2)).1 hx
    · have h1 : ¬ ((∃ i, 8 * (65536 * (t + 1)) ≤ i ∧ i < 8 * n ∧ q = base + BitVec.ofNat 64 i) ∨ scratchRet s3.data (S + 8) q) := fun hx => hq (by
        rcases hx with ⟨j, h3, h4, h5⟩ | hx
        · exact .inl ⟨j, by omega, h4, h5⟩
        · exact .inr (by unfold scratchRet at hx ⊢; rwa [hr3] at hx))
      refine (a6 q h1).trans ?_
      rw [hd3]
      refine hs1 q fun hx => hq ?_
      rcases hx with hx | hx
      · obtain ⟨i, h1, h2, h3⟩ := hch q hx
        exact .inl ⟨i, h1, by omega, h3⟩
      · exact .inr hx

/-- **The padding's loop from its entry** (1178 to 1552): the whole slice is zero, and nothing else changes but the calls' stack. -/
theorem pad_inline (hp : NativeRustcX64.Placed peCode k) (hspec : MemsetSpec S) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 1178)) (hF : FrameOk st.data)
    (hO : FrameOff σ st.data) (I : PadMem rt S σ base n st.data) (h0 : 0 < n)
    (hs : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 320#64) 8 (rspOf st.data + 2192#64).toNat) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 1552) ∧ rspOf s.data = rspOf st.data ∧ PadMem rt S σ base n s.data ∧
      Mapped s.data.dmem base (8 * n) ∧ (∀ i < 8 * n, s.data.dmem.get? (base + BitVec.ofNat 64 i) = some 0) ∧ Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem fun q => (∃ i < 8 * n, q = base + BitVec.ofNat 64 i) ∨ scratchRet st.data (S + 8) q) st := by
  have hfm : "memset" ∈ runtimeSyms := by decide
  have hg := I.pre.2.2.2.2.1.1 "memset" hfm
  have hga : Apart (rspOf st.data) 2208 (gotAddr "memset") 8 := by
    have := Drop.apart_of_off hg.2.1 hF.2 (by decide) (by decide) fun i hi => hO.got "memset" hfm i hi
    unfold Apart at this ⊢
    omega
  refine Eventually.bind (pad_enter hp hpc hF hs hg.1 hg.2.1 hga) fun s1 ⟨hpc1, hd, hdf, hr, hbx, h14, h15, hbp⟩ => ?_
  have I1 : PadAt rt S σ base n s1.data :=
    { I.next hr (hdf.trans I.df) (by rw [hd]; exact fun _ h => h) (fun q _ => by rw [hd]) hbx with
      r14 := by rw [hr]; exact h14
      rbp := hbp }
  refine (pad_loop hp hspec ((n + 65535) / 65536 - 1) 0 s1 (by omega) (by omega) hpc1 I1 h15).mono fun s ⟨a1, a2, a3, a4, a5, a6, _⟩ =>
    ⟨a1, a2.trans hr, a3.toPadMem, a3.map, fun i hi => a4 i (by omega) hi, by rwa [hd] at a5, ?_⟩
  rw [hd] at a6
  refine a6.mono fun q hq => hq.imp (fun ⟨i, _, h2, h3⟩ => ⟨i, h2, h3⟩) fun hq => ?_
  unfold scratchRet at hq ⊢
  rwa [hr] at hq

end

end

#guard_axioms frame_off_stack
#guard_axioms PadMem.next
#guard_axioms pad_loop
#guard_axioms pad_inline

end ProverX64V3Clmul.Shim.ProveExec
