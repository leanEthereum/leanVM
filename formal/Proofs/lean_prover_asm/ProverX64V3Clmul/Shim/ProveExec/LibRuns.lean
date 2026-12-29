module

public import ProverX64V3Clmul.Shim.ProveExec.LibArgs
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# Two library calls of `cpu::prove_execution`, with the code before them (x86-64)

`LibArgs` gives a call's arguments, and `LibCalls` the call from a state with the runtime's precondition (`RtPre`). The blocks before the calls write the frame,
so `RtPre` must pass over these writes: it does if no byte of the frame is the runtime's or in one of its GOT slots (`FrameOff`, `rtPre_frame`).

- `powers_run`, directives 166 to 187: `malloc` gives the block of the table of powers, or the run takes one of the two other branches.
- `copy_run`, 2624 to 2632: the 296 bytes are at the frame's byte 480, and only them, the frame's word at 448 and the call's
stack change.

The state at the first directive is a hypothesis: `RtPre`, `FrameOff`, the frame, and the registers or words that the block reads. So are the contracts.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime

@[expose] public section

/-- **No byte of the frame's first 2208 is the runtime's**, or in a GOT slot of a function that the prover calls. -/
structure FrameOff [Kraken.Labels] (σ : RtState) (m : MachineData) : Prop where
  own : ∀ q, InRange (rspOf m) 2208 q → ¬ σ.own q
  got : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange (rspOf m) 2208 (gotAddr l + BitVec.ofNat 64 i)

end

public section

/-- **The runtime's precondition after writes in the frame.** -/
theorem rtPre_frame [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m m' : MachineData} (h : RtPre rt S σ m) (hO : FrameOff σ m)
    (hr : rspOf m' = rspOf m) (hk : Kept m.dmem m'.dmem) (hs : SameOutside m.dmem m'.dmem (InRange (rspOf m) 2208)) : RtPre rt S σ m' :=
  RtPre.of_same h hr hk hs hO.own hO.got

/-- A byte of the frame, from byte 8 on, is off a call's stack. -/
theorem frame_off_stack {m : MachineData} {S : Nat} (h : StackOk m S) (hF : NoWrap (rspOf m) 2208) {o : Nat} (h8 : 8 ≤ o) (ho : o < 2208) :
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

/-- **The frame after a call that leaves its bytes from 8 on**: still data memory, still not the runtime's. The first 8 bytes belong to the stack that the runtime's
precondition covers. -/
theorem frame_after [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {m m' : MachineData} (hF : FrameOk m) (hO : FrameOff σ m)
    (hr : rspOf m' = rspOf m) (hrt : RtPre rt (S + 8) σ' m')
    (hk : ∀ o, 8 ≤ o → o < 2208 → m'.dmem.get? (rspOf m + BitVec.ofNat 64 o) = m.dmem.get? (rspOf m + BitVec.ofNat 64 o) ∧
      ¬ σ'.own (rspOf m + BitVec.ofNat 64 o)) : FrameOk m' ∧ FrameOff σ' m' := by
  have low : ∀ i < 8, scratchRet m' (S + 8) (rspOf m + BitVec.ofNat 64 i) := fun i hi => by
    unfold scratchRet InRange
    rw [hr, show rspOf m + BitVec.ofNat 64 i = rspOf m - BitVec.ofNat 64 (S + 8) + BitVec.ofNat 64 (S + 8 + i) by
      rw [BitVec.ofNat_add (S + 8) i, ← BitVec.add_assoc, BitVec.sub_add_cancel], BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  refine ⟨⟨fun i hi => ?_, by rw [hr]; exact hF.2⟩, ⟨fun q hq => ?_, by rw [hr]; exact hO.got⟩⟩
  · rw [hr]
    by_cases h8 : 8 ≤ i
    · rw [(hk i h8 hi).1]
      exact hF.1 i hi
    · exact mapped_of_scratchRet hrt.1 (low i (by omega))
  · rw [hr] at hq
    have eq : q = rspOf m + BitVec.ofNat 64 (q - rspOf m).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    unfold InRange at hq
    rw [eq]
    by_cases h8 : 8 ≤ (q - rspOf m).toNat
    · exact (hk _ h8 hq).2
    · exact hrt.2.2.2.1 _ (low _ (by omega))

section
variable [Host] {k S : Nat} {rt : Runtime} {σ : RtState} {st : MachineState}

/-- **The first allocation of the table of powers, from the test of its capacity** (166 to 187): `n` words, `n` the capacity in RSI. The other two ends are the
overflow's branch (176) and the empty table's (191). `c` is the state at `malloc`'s entry. -/
theorem powers_run (hp : NativeRustcX64.Placed peCode k) (hpc : st.pc = Host.addrOf (k + 166)) (hF : FrameOk st.data) (hO : FrameOff σ st.data)
    (hrt : RtPre rt (S + 8) σ st.data) (hdf : st.data.df = false) (hbp : reg st.data .rbp = 2305843009213693951#64)
    (hcx : reg st.data .rcx = 9223372036854775808#64) (hspec : MallocSpec rt S) :
    let n := (reg st.data .rsi).toNat
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 176) ∨ s.pc = Host.addrOf (k + 191) ∨
      s.pc = Host.addrOf (k + 187) ∧ rspOf s.data = rspOf st.data ∧ s.data.df = false ∧ 0 < n ∧ n < 2 ^ 61 ∧
        ∃ σ' c, Allocated rt S σ σ' c s.data (reg s.data .rax) (8 * n) (MallocAligned (8 * n))) st := by
  intro n
  refine Eventually.bind (powers_args hp hpc hF hbp hcx) fun s h => ?_
  rcases h with h | h | ⟨hpc1, hr, hd1, h0, hn, hdi, _, hk, hs⟩
  · exact .done _ (.inl h)
  · exact .done _ (.inr (.inl h))
  refine .step _ _ (powers_alloc (S := S) hp hpc1 (rtPre_frame hrt hO hr hk hs) (hd1.trans hdf) (by omega) hspec) fun c ⟨_, _, _, h⟩ => ?_
  refine h.mono fun s' ⟨h1, h2, h3, σ', h4⟩ => .inr (.inr ⟨h1, h2.trans hr, h3, h0, hn, σ', c.data, ?_⟩)
  rwa [hdi] at h4

/-- **The copy of the 296 bytes, from the load of its source** (2624 to 2632): from `src`, the frame's word 192, to the frame's byte 480. -/
theorem copy_run (hp : NativeRustcX64.Placed peCode k) (hpc : st.pc = Host.addrOf (k + 2624)) (hF : FrameOk st.data) (hO : FrameOff σ st.data)
    (hrt : RtPre rt (S + 8) σ st.data) (hdf : st.data.df = false) {src : BitVec 64}
    (hs : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 192#64) 8 src.toNat) (hm : Mapped st.data.dmem src 296) (hn : NoWrap src 296)
    (ha : Apart (rspOf st.data) 2208 src 296) (hoff : ∀ q, InRange src 296 q → ¬ scratchRet st.data (S + 8) q ∧ ¬ σ.own q) (hspec : MemcpySpec S) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 2632) ∧ rspOf s.data = rspOf st.data ∧ s.data.df = false ∧
      BytesAt s.data.dmem (rspOf st.data + 480#64) (NativeRustcX64.bytesOf st.data.dmem src 296) ∧
      Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (fun q =>
        InRange (rspOf st.data + 448#64) 8 q ∨ InRange (rspOf st.data + 480#64) 296 q ∨ scratchRet st.data (S + 8) q) ∧
      reg s.data .rbp = reg st.data .rbp ∧
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 448#64) 8 (ProverAsm.Runtime.wordOf st.data.dmem (src + 288#64) 8)) st := by
  refine Eventually.bind (copy_args hp hpc hF hs hm hn ha) fun s ⟨hpc1, hr, hd1, hdi, hsi, hdx, m1, m2, w1, a1, hk, hso', hkr, h448⟩ => ?_
  have hso : SameOutside st.data.dmem s.data.dmem (InRange (rspOf st.data) 2208) := hso'.mono fun q hq => frame_part (o := 448) (by decide) (by decide) hq
  have hnw := hF.2
  unfold NoWrap at hnw hn
  have e480 : (rspOf st.data + 480#64).toNat = (rspOf st.data).toNat + 480 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hdst : ∀ q, InRange (rspOf st.data + 480#64) 296 q → ¬ scratchRet st.data (S + 8) q ∧ ¬ σ.own q := fun q hq => by
    have hq' := (Runtime.inRange_iff (by omega)).1 hq
    refine ⟨fun hx => ?_, hO.own q ((Runtime.inRange_iff hnw).2 (by omega))⟩
    have h1 := hrt.1.1
    have h2 := hrt.1.2.1
    have e : (rspOf st.data - BitVec.ofNat 64 (S + 8)).toNat = (rspOf st.data).toNat - (S + 8) := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have := (Runtime.inRange_iff (by omega)).1 hx
    omega
  have hsr : ∀ {q}, scratchRet s.data (S + 8) q → scratchRet st.data (S + 8) q := fun hx => by
    unfold scratchRet at hx ⊢
    rwa [hr] at hx
  have h := build_copy (S := S) hp hpc1 (rtPre_frame hrt hO hr hk hso) (hd1.trans hdf) (by rw [hdx]; decide)
  rw [hdi, hsi, hdx] at h
  refine .step _ _ (h m1 m2 w1 hn a1 (fun q hq => ?_) hspec) fun c ⟨e, _, _, edi, _, edx, h⟩ => ?_
  · rcases hq with hq | hq
    · exact ⟨fun hx => (hdst q hq).1 (hsr hx), (hdst q hq).2⟩
    · exact ⟨fun hx => (hoff q hq).1 (hsr hx), (hoff q hq).2⟩
  refine h.mono fun s' ⟨h1, h2, h3, _, h4, h5⟩ => ?_
  -- what `memcpy` leaves
  have mem : ∀ q, ¬ InRange (rspOf st.data + 480#64) 296 q → ¬ scratchRet st.data (S + 8) q → s'.data.dmem.get? q = s.data.dmem.get? q := fun q hq1 hq2 => by
    have h6 := (h5.1.choose_spec.1.2.2.1 : SameOutside c.data.dmem h5.1.choose (InRange (reg c.data .rdi) (reg c.data .rdx).toNat))
    rw [edi, edx, show (296#64 : BitVec 64).toNat = 296 from rfl] at h6
    have hs' : ¬ scratchRet s.data (S + 8) q := fun hx => hq2 (hsr hx)
    refine (h5.1.choose_spec.2 q fun hx => hs' (e.scratch_in (rtPre_frame hrt hO hr hk hso).1 ?_)).trans ((h6 q hq1).trans
      (e.get (rtPre_frame hrt hO hr hk hso).1 hs'))
    unfold scratch InRange at hx
    unfold scratchRet InRange
    omega
  refine ⟨h1, h2.trans hr, h3, ?_, fun q hq => h5.2 _ (e.kept _ (hk q hq)),
    fun q hq => (mem q (fun hx => hq (.inr (.inl hx))) fun hx => hq (.inr (.inr hx))).trans (hso' q fun hx => hq (.inl hx)), ?_,
    h448.of_agree fun i hi => ?_⟩
  rotate_left
  · exact ((h5.1.choose_spec.1.2.2.2.1 .rbp rfl).trans (e.saved .rbp (by simp))).trans hkr
  · rw [show (448#64 : BitVec 64) = BitVec.ofNat 64 448 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact mem _ (off_part (o' := 480) hF.2 (by decide) (by decide) (by omega) (by omega)) (frame_off_stack hrt.1 hF.2 (by omega) (by omega))
  rwa [show (296#64 : BitVec 64).toNat = 296 from rfl, bytesOf_congr fun i hi => hso _ fun hx => ?_] at h4
  have hx' := (Runtime.inRange_iff hnw).1 hx
  have : (src + BitVec.ofNat 64 i).toNat = src.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold Apart at ha
  omega

end

end

#guard_axioms rtPre_frame
#guard_axioms frame_off_stack
#guard_axioms frame_after
#guard_axioms powers_run
#guard_axioms copy_run

end ProverX64V3Clmul.Shim.ProveExec
