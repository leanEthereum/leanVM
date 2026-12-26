module

public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Runtime.Hole
public import NativeRustcX64.KeccakF.Bytes
public import ProverAsm.Runtime.X64.CallR
public import ProverX64V3Clmul.Calib.Run
public meta import ProverX64V3Clmul.Calib.Run
public import Bridge.ProverX64V3Clmul.Code.Runtime.Register
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.Register

/-!
# `register` at a call site: a thread-local's destructor

`std::sys::thread_local::destructors::linux_like::register`, ingested up to the label that begins its
fallback (`ProverX64V3Clmul.Runtime.Register`, `rustc_prover/ingest/wrappers.py`'s `CUT`), is called
the first time a thread uses a thread-local with a destructor (the NTT's scratch, `ScratchAt`) with the
object in RDI and the destructor in RSI. It saves RBP and the callee-saved registers on the stack (56
bytes below RSP), then, when the GOT slot of `__cxa_thread_atexit_impl` is not null, restores them
and tail-calls it through the slot with the destructor in RDI, the object in RSI and the shared
object's handle in RDX, and ignores the result. The fallback, for a null slot (a C library without
`__cxa_thread_atexit_impl`), is not covered.

`register_spec` proves the function under `CxaThreadAtexitSpec` (`Statement/Runtime/Libc.lean`), the
contract it uses. Its own contract is that one with `register`'s 56 bytes of frame in the budget: the
runtime's precondition for `S + 56` bytes of scratch stack (`RegisterPre`), the direction flag clear, the GOT slot
holding a nonzero address, and, on return, the runtime's postcondition for `S + 56` (`RegisterPost`).

`register_specR` proves it under any step relation with its bytes (`Conf`), for a call whose bytes are within them
(`RegisterR`), under `__cxa_thread_atexit_impl`'s contract in the same form (`CxaThreadAtexitR`). `register`'s own
code writes the 56 bytes below RSP, and reads them, the return address and the GOT slot.
-/

namespace ProverX64V3Clmul.Runtime.Register

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime.Register
open ProverX64V3Clmul.Calib ProverAsm.Runtime.X64

@[expose] public section

/-- The state at entry: region 0 the 56 bytes below RSP and the return address, region 1 the GOT
slot of `__cxa_thread_atexit_impl`, read-only, holding its address. -/
def entryS : SState :=
  (initRo [1] [64, 8] [(.rsp, .ptr 0 56)] [(gotLabel "__cxa_thread_atexit_impl", 1)]).withKnownBytes
    1 0 8 (.label "__cxa_thread_atexit_impl")

/-- The function's precondition, for the runtime `rt` with a stack budget `S` for
`__cxa_thread_atexit_impl` and its state `σ`: the runtime's precondition with 56 more bytes of stack, the
direction flag clear, and the GOT slot of `__cxa_thread_atexit_impl` holding a nonzero address. -/
def RegisterPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RtPre rt (S + 56) σ m ∧ m.df = false ∧ GotAt m (S + 56) [] ["__cxa_thread_atexit_impl"] ∧
    (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0

/-- The postcondition: `__cxa_thread_atexit_impl`'s (`CxaThreadAtexitSpec`) with the frame's 56 bytes in
the scratch stack: the live blocks unchanged, the hole left alone (`HoleKept`). -/
def RegisterPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  (∃ σ', RtPost rt (S + 56) σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧ HoleKept m m') ∧ m'.df = false

/-- **`register`'s contract** (`register_spec` proves it), for every state of the runtime. -/
def RegisterSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! entryLabel) (RegisterPre rt S σ) (RegisterPost rt S σ)

/-- **`register`'s contract under `C.tr`**, for a call whose bytes are within `C.Rd` and `C.Wr`: what
`__cxa_thread_atexit_impl` counts, the stack and the return address; it reads the GOT slot. -/
def RegisterR [Host] (C : X64.Conf) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecR C.tr (Kraken.label! entryLabel)
    (fun m ↦ RegisterPre rt S σ m ∧ CallIn C ["__cxa_thread_atexit_impl"] σ (S + 56) [] m)
    (RegisterPost rt S σ)

end

set_option Elab.async false

sym_part head := exec b0 entryS
sym_part tail := exec b1 head.out

public section

theorem head_exit : head.exit =
    .cond (.cmp .eq .W64 (.label "__cxa_thread_atexit_impl") (.lit 0)) label_2 := by decide +kernel

theorem tail_exit : tail.exit = .jump "__cxa_thread_atexit_impl" := by decide +kernel

theorem head_mem : head.out.mem =
    [⟨0, 0, 8, .reg .rax⟩, ⟨0, 8, 8, .reg .rbx⟩, ⟨0, 16, 8, .reg .r12⟩, ⟨0, 24, 8, .reg .r13⟩,
      ⟨0, 32, 8, .reg .r14⟩, ⟨0, 40, 8, .reg .r15⟩, ⟨0, 48, 8, .reg .rbp⟩] := by decide +kernel

theorem tail_mem : tail.out.mem = head.out.mem := by decide +kernel

theorem tail_regs : tail.out.reg .rsp = some (.ptr 0 56) ∧
    tail.out.reg .rdi = some (.reg .rsi) ∧ tail.out.reg .rsi = some (.reg .rdi) := by decide +kernel

theorem tail_keeps : keeps entryS tail.out = true := by decide +kernel

theorem label_2_eq : label_2Offset = b2Offset := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel

/-- **The runtime's precondition after a frame's writes**: RSP unchanged, the mapped bytes kept, and
memory changed only in the `j` bytes below RSP, which the stack budget gave up. -/
theorem RtPre.of_frame [Kraken.Labels] {rt : Runtime} {S j : Nat} {σ : RtState} {m m' : MachineData}
    (h : RtPre rt (S + j) σ m) (hr : rspOf m' = rspOf m) (hk : Kept m.dmem m'.dmem)
    (hw : SameOutside m.dmem m'.dmem (InRange (rspOf m - BitVec.ofNat 64 j) j)) :
    RtPre rt S σ m' := by
  obtain ⟨⟨hS, hr8, hmap⟩, hinv, hla, hsc, hgs, hgo⟩ := h
  unfold scratchRet at hsc
  have hoff : ∀ p, InRange (rspOf m - BitVec.ofNat 64 j) j p → InRange (rspOf m - BitVec.ofNat 64 (S + j)) (S + j + 8) p :=
    fun p hW ↦ by
      have := (rspOf m).isLt
      clear hinv hla hsc hk hmap hw hgs hgo
      generalize rspOf m = r at *
      unfold InRange at hW ⊢
      bv_omega
  have hsub : ∀ p, scratchRet m' S p → scratchRet m (S + j) p := fun p hp ↦ by
    unfold scratchRet at hp ⊢
    rw [hr] at hp
    have := (rspOf m).isLt
    clear hinv hla hsc hk hmap hw hgs hgo hoff
    generalize rspOf m = r at *
    unfold InRange at hp ⊢
    bv_omega
  refine ⟨?_, rt.inv_frame σ _ _ hinv fun p hp ↦ hw p fun hW ↦ hsc p (hoff p hW) hp,
    ?_, fun p hp ↦ hsc p (hsub p hp), ?_, fun l hl i hi hs ↦ hgo l hl i hi (hsub _ hs)⟩
  · rw [StackOk, hr]
    clear hinv hla hsc hw hgs hgo hoff
    generalize rspOf m = r at *
    refine ⟨by omega, hr8, fun i hi ↦ hk _ ?_⟩
    have := hmap (j + i) (by omega)
    rwa [show r - BitVec.ofNat 64 (S + j) + BitVec.ofNat 64 (j + i) =
      r - BitVec.ofNat 64 S + BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        have := r.isLt
        omega] at this
  · exact ⟨hla.1, hla.2.1, fun b hb ↦ ⟨fun i hi ↦ hk _ ((hla.2.2 b hb).1 i hi), (hla.2.2 b hb).2⟩⟩
  · refine ⟨fun l hl ↦ ?_, hgs.2⟩
    obtain ⟨hwd, hnw, hno⟩ := hgs.1 l hl
    exact ⟨hwd.of_agree fun i hi ↦ hw _ fun hW ↦ hgo l hl i hi (hoff _ hW), hnw, hno⟩

/-- **The runtime's postcondition across a frame**: the call's, from a state that differs from the
entry's by the frame's `j` bytes below RSP, holds for the entry with `j` more bytes of scratch stack. -/
theorem RtPost.of_frame [Kraken.Labels] {rt : Runtime} {S j : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop}
    {m m1 m' : MachineData} (h : RtPost rt S σ σ' G m1 m') (hsv : Saved m m1)
    (_hS : S + j ≤ (rspOf m).toNat) (hr : rspOf m1 = rspOf m)
    (hw : SameOutside m.dmem m1.dmem (InRange (rspOf m - BitVec.ofNat 64 j) j)) :
    RtPost rt (S + j) σ σ' G m m' := by
  obtain ⟨hs, hinv, hla, hso, hown, hgs⟩ := h
  have hnone : ∀ p, (m1.dmem.get? p).isNone → (m.dmem.get? p).isNone := fun p hp ↦ by
    by_contra hc
    have := hsv.2 p (by simpa using hc)
    simp_all
  refine ⟨⟨fun r hr' ↦ (hs.1 r hr').trans (hsv.1 r hr'), fun p hn hp ↦ hs.2 _ hn (hsv.2 _ hp)⟩, hinv, hla,
    fun p hp ↦ ?_, fun p hp ↦ ?_, hgs⟩
  · have hpn : ¬ InRange (rspOf m - BitVec.ofNat 64 j) j p := fun h ↦ hp (.inr (.inl (by
      unfold InRange at h
      unfold scratch InRange
      generalize rspOf m = r at *
      bv_omega)))
    have hm1 : m1.dmem.get? p = m.dmem.get? p := hw p hpn
    refine (hso p fun h ↦ ?_).trans hm1
    rcases h with h | h | h | h
    · exact hp (.inl h)
    · refine hp (.inr (.inl ?_))
      unfold scratch InRange at h ⊢
      rw [hr] at h
      generalize rspOf m = r at *
      bv_omega
    · exact hp (.inr (.inr (.inl h)))
    · exact hp (.inr (.inr (.inr (hnone p h))))
  · rcases hown p hp with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl (hnone p h1))
    · exact .inr (.inr h1)

end

public section

variable [Host] {k : Nat}

/-- **`register` meets its contract under any step relation with its bytes** (`Conf`), using
`__cxa_thread_atexit_impl`'s under it (`CxaThreadAtexitR`). -/
theorem register_specR (hp : Placed code k) {rt : Runtime} {S : Nat} {C : X64.Conf}
    (hcxa : CxaThreadAtexitR C rt S) : RegisterR C rt S := by
  intro σ m ⟨⟨hrt, hdf, hgot, hnz⟩, hin⟩
  rw [hp.label entry_at, entry_eq]
  have hst := hrt.1
  have hS := hst.1
  have hr := (rspOf m).isLt
  have hst56 : StackOk m 56 := Runtime.StackOk.mono hst (by omega)
  have hgl : ("__cxa_thread_atexit_impl" : Label) ∈ ["__cxa_thread_atexit_impl"] :=
    List.mem_singleton_self _
  obtain ⟨-, hgnw, hgs, -⟩ := hgot.1 _ hgl
  have hfnw := frame_noWrap hst56
  have hfb := stackBelow_toNat (m0 := m) (F := 56) hst56.1
  have hrS : (rspOf m - BitVec.ofNat 64 (S + 56)).toNat = (rspOf m).toNat - (S + 56) := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold NoWrap at hgnw hfnw
  unfold Apart at hgs
  rw [hrS] at hgs
  let env : Env := { frameEnv m m 56 [(gotAddr "__cxa_thread_atexit_impl", 8)] with roRegions := [1] }
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨hst56.2.2, hfnw⟩, ⟨hgot.mapped hgl, hgnw⟩, trivial⟩ ?_
    refine .cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
    rw [List.mem_singleton] at he
    subst he
    show Apart (stackBelow m 56) (56 + 8) (gotAddr "__cxa_thread_atexit_impl") 8
    unfold Apart
    rw [hfb]
    omega
  have hm : Match env entryS m := by
    have hb := match_ofMachine_ro (m := m) (ro := [1])
      (regions := [(stackBelow m 56, 56 + 8), (gotAddr "__cxa_thread_atexit_impl", 8)])
      (vars := fun _ ↦ 0) (ret := 0) (sregions := [64, 8])
      (known := [(.rsp, .ptr 0 56)]) (labels := [(gotLabel "__cxa_thread_atexit_impl", 1)]) (bounds := [])
      (aliases := []) ⟨rfl, rfl, trivial⟩
      ⟨((frame_rsp (m := m) 56 0).trans (BitVec.add_zero _)).symm, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    apply hb.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "__cxa_thread_atexit_impl")
    intro i hi
    change m.dmem.get? (gotAddr "__cxa_thread_atexit_impl" + BitVec.ofNat 64 (0 + i)) =
      some (byteOf (Kraken.label! "__cxa_thread_atexit_impl").toBitVec i)
    simpa only [Nat.zero_add] using hgot.byte hgl hi
  -- The walk's bytes are the call's.
  have hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      C.Rd (b + BitVec.ofNat 64 i) ∧ (r ∉ env.roRegions → C.Wr (b + BitVec.ofNat 64 i)) := by
    intro r b n hb i hi
    rcases r with _ | _ | r
    · obtain ⟨rfl, rfl⟩ : stackBelow m 56 = b ∧ 56 + 8 = n := by simpa [env, frameEnv, Env.ofMachine] using hb
      refine (hin.1 _ (.inr (.inl ?_))).imp_right fun h _ ↦ h
      have ht : (stackBelow m 56 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 56 + i := by
        rw [BitVec.toNat_add, hfb, BitVec.toNat_ofNat]; omega
      unfold scratchRet InRange
      rw [BitVec.toNat_sub, hrS, ht]
      omega
    · obtain ⟨rfl, rfl⟩ : gotAddr "__cxa_thread_atexit_impl" = b ∧ 8 = n := by
        simpa [env, frameEnv, Env.ofMachine] using hb
      exact ⟨hin.2 _ hgl i hi, fun h ↦ absurd (List.mem_singleton_self 1) h⟩
    · simp [env, frameEnv, Env.ofMachine] at hb
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine Eventually.thenR C.lift (exec_soundAcc hk0 head.run hwf.toWFRo
    (fun _ h ↦ by rw [head_exit] at h; cases h) hm (fun r b n hb i hi ↦ (hRd r b n hb i hi).1)
    fun r b n hb hr i hi ↦ (hRd r b n hb i hi).2 hr) fun st ⟨hm1, hpc⟩ ↦ ?_
  rw [head_exit] at hpc
  -- The slot is not null: the branch to the fallback is not taken.
  replace hpc : st.pc = Host.addrOf (k + b1Offset) := by
    simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hpc
    have hb : ((Kraken.label! "__cxa_thread_atexit_impl").toBitVec == 0#64) = false := by simpa using hnz
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hpc
    rw [hpc, Nat.add_assoc, b0_next]
  have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  obtain ⟨d1, pc1⟩ := st
  subst hpc
  refine Eventually.thenR C.lift (exec_soundAcc hk1 tail.run hwf.toWFRo
    (fun _ h ↦ by rw [tail_exit] at h; cases h) hm1 (fun r b n hb i hi ↦ (hRd r b n hb i hi).1)
    fun r b n hb hr i hi ↦ (hRd r b n hb i hi).2 hr) fun st2 ⟨hm2, hpc2⟩ ↦ ?_
  rw [tail_exit] at hpc2
  obtain ⟨hrsp, hrdi, hrsi⟩ := tail_regs
  -- What the pushes wrote: the 56 bytes below RSP.
  have hso : SameOutside m.dmem st2.data.dmem (InRange (rspOf m - 56#64) 56) := by
    intro q hq
    refine hm2.get?_mem0 hwf fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [tail_mem, head_mem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hbs <;> unfold InRange <;>
      simp only at h1 h2 <;> bv_omega
  have hsv : Saved m st2.data := hm.saved hm2 hwf rfl tail_keeps
  have hrsp2 : rspOf st2.data = rspOf m := by
    show st2.data.regs.get64 .rsp = _
    rw [hm2.regs .rsp _ hrsp]
    exact ((frame_rsp (m := m) 56 0).trans (BitVec.add_zero _))
  have hpre : RtPre rt S σ st2.data :=
    RtPre.of_frame (j := 56) hrt hrsp2 hsv.2 hso
  have hret : retOf st2.data = retOf m := retOf_congr hrsp2 fun j hj ↦ hso _ fun h ↦ by
    unfold InRange at h
    bv_omega
  -- `__cxa_thread_atexit_impl`'s bytes are the call's: its stack is below `register`'s frame.
  have hin2 : CallIn C [] σ S [] st2.data := by
    refine ⟨fun q hq ↦ hin.1 q ?_, fun l hl ↦ by cases hl⟩
    rcases hq with hq | hq | ⟨r, hr', -⟩
    · exact .inl ((C.back (σ := σ) (B := fun _ ↦ False) (fun p _ h ↦ hsv.2 p h) (fun _ h ↦ .inl h) q hq).resolve_right id)
    · refine .inr (.inl ?_)
      unfold scratchRet InRange at hq ⊢
      rw [hrsp2] at hq
      generalize rspOf m = r at *
      bv_omega
    · cases hr'
  obtain ⟨d2, pc2⟩ := st2
  obtain rfl : pc2 = Kraken.label! "__cxa_thread_atexit_impl" := hpc2
  refine (hcxa σ d2 ⟨⟨hpre, hm2.df.trans hdf⟩, hin2⟩).monoR
    fun st3 ⟨h1, h2, ⟨σ', hpost, hlive, hhk⟩, hdf3⟩ ↦ ⟨?_, ?_, ⟨σ', ?_, hlive, ?_⟩, hdf3⟩
  · rw [h1, hret]
  · rw [h2, hrsp2]
  · exact RtPost.of_frame hpost hsv (by omega) hrsp2 hso
  · -- The pushes wrote the stack, which is data memory.
    exact (HoleKept.of_sameOutside hso fun q hq ↦ hst56.isSome_of_scratch le_rfl hq).trans hhk

/-- **`register` meets its contract**, using `__cxa_thread_atexit_impl`'s (`CxaThreadAtexitSpec`). -/
theorem register_spec (hp : Placed code k) (_hdk : DfKept) {rt : Runtime} {S : Nat}
    (hcxa : CxaThreadAtexitSpec rt S) (σ : RtState) :
    Spec (Kraken.label! entryLabel) (RegisterPre rt S σ) (RegisterPost rt S σ) :=
  fun m hm ↦ register_specR hp (C := X64.Conf.all) hcxa.toR σ m ⟨hm, .all⟩

end

end ProverX64V3Clmul.Runtime.Register
