module

public import ProverAsm.Runtime.LibcWitness.Host
public import ProverAsm.Runtime.LibcWitness.OnceCall
public import Bridge.ProverAsm.Statement.Runtime

/-!
# The runtime's contracts hold together on the witness host

`contracts_hold`: on `host`, with the witness's runtime `wrt`, the thread block `tlsBase`, every
stack budget `S`, every `WORKER_ID` cell and every `@DTPOFF` of `SCRATCH`, all eighteen hypotheses of
`ProverAsm.Runtime.Contracts` hold. `rtPre_inhabited`: the runtime's precondition holds of a
concrete state (`σ0`, `m0`), so the contracts that take it are not vacuous: the witness's invariant
is not `False`.
-/

@[expose] public section

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

/-- `memcpy`'s contract with the scratch stack and the direction flag, from rustc's `memcpy`. -/
theorem memcpy_contract [Host] (hdf : DfKept) {S : Nat}
    (h : Spec (Kraken.label! "memcpy") MemcpyPre MemcpyPost) : MemcpySpec S :=
  spec_df' hdf (fun _ h => h.2.2) fun m hm => Eventually.mono (h m hm.1) fun _ ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, upToScratch_of h3 h3.2.2.2.2⟩

/-- `memset`'s contract with the scratch stack and the direction flag, from rustc's `memset`. -/
theorem memset_contract [Host] (hdf : DfKept) {S : Nat}
    (h : Spec (Kraken.label! "memset") MemsetPre MemsetPost) : MemsetSpec S :=
  spec_df' hdf (fun _ h => h.2.2) fun m hm => Eventually.mono (h m hm.1) fun _ ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, upToScratch_of h3 h3.2.2.2.2⟩

/-- **The runtime's contracts hold on the witness host.** -/
theorem contracts_hold (S : Nat) (cell : BitVec 64) (off : Nat) :
    Contracts wrt S (BitVec.ofNat 64 tlsBase) cell off := by
  obtain ⟨_, hp⟩ := host_libc
  obtain ⟨_, hmc⟩ := host_memcpy
  obtain ⟨_, hms⟩ := host_memset
  have hmemcpy : Spec (Kraken.label! "memcpy") MemcpyPre MemcpyPost := Mem.Memcpy.memcpy_spec hmc
  have hmemset : Spec (Kraken.label! "memset") MemsetPre MemsetPost := Mem.Memset.memset_spec hms
  exact ⟨memcpy_contract host_dfKept hmemcpy, memmove_spec hp host_dfKept,
    memset_contract host_dfKept hmemset, bcmp_spec hp, malloc_spec hp host_dfKept,
    calloc_spec hp host_dfKept hmemset, realloc_spec hp host_dfKept hmemcpy,
    posixMemalign_spec hp host_dfKept, free_spec hp host_dfKept, futexWake_spec hp host_dfKept,
    tlsGetAddr_spec hp host_dfKept wrt, tlsGetAddr_plt hp, log10_spec hp, cxaThreadAtexit_spec hp host_dfKept,
    topologyInit_spec hp host_topo, poolInit_spec hp host_topo host_pool host_panic,
    drain_spec hp host_dfKept, onceCall_spec hp host_dfKept⟩

/-! ## States the runtime's precondition holds of -/

/-- The stack's 24 bytes: 16 of scratch below RSP (`0x40000000`) and the return address. -/
abbrev stk : BitVec 64 := 0x3ffffff0#64

/-- The GOT's bytes from `gotW`: slot `j` holds the address of the `j`-th of `runtimeSyms`. -/
def gotByte (k : Nat) : UInt8 :=
  UInt8.ofNat ((Kraken.label! (runtimeSyms.getD (k / 8) "")).toBitVec.toNat / 256 ^ (k % 8))


/-- A memory: the heap's bytes `hb` from the bump word, the statics' bytes `rb` from `topoW`, the
GOT and the stack. -/
def memOf (rb hb : Nat → UInt8) : DataMem :=
  writeBytes (writeBytes (writeBytes (writeBytes ∅ bumpW hb 0x10000000) topoW rb 0x1808)
    gotW gotByte 104) stk (fun _ ↦ 0) 24

/-- `memOf rb hb` with RSP at `0x40000000`. -/
def machOf (rb hb : Nat → UInt8) : MachineData where
  regs := { rsp := 0x40000000 }
  dmem := memOf rb hb

theorem rsp_machOf (rb hb : Nat → UInt8) : rspOf (machOf rb hb) = 0x40000000#64 := rfl

section
variable (rb hb : Nat → UInt8)

theorem memOf_get (p : BitVec 64) : (memOf rb hb).get? p =
    if (p - stk).toNat < 24 then some 0
    else if (p - gotW).toNat < 104 then some (gotByte (p - gotW).toNat)
    else if (p - topoW).toNat < 0x1808 then some (rb (p - topoW).toNat)
    else if (p - bumpW).toNat < 0x10000000 then some (hb (p - bumpW).toNat)
    else none := by
  unfold memOf
  rw [get?_writeBytes _ _ _ _ _ (by decide), get?_writeBytes _ _ _ _ _ (by decide),
    get?_writeBytes _ _ _ _ _ (by decide), get?_writeBytes _ _ _ _ _ (by decide),
    Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.getElem?_empty]

theorem memOf_stk {p : BitVec 64} (h1 : 0x3ffffff0 ≤ p.toNat) (h2 : p.toNat < 0x40000008) :
    (memOf rb hb).get? p = some 0 := by
  have hs : (p - stk).toNat < 24 := by simp only [stk]; bv_omega
  rw [memOf_get, ite_eq_left hs]

theorem memOf_rsv {p : BitVec 64} (h1 : 0x8000 ≤ p.toNat) (h2 : p.toNat < 0x9808) :
    (memOf rb hb).get? p = some (rb (p.toNat - 0x8000)) := by
  have hs : ¬ (p - stk).toNat < 24 := by simp only [stk]; bv_omega
  have hg : ¬ (p - gotW).toNat < 104 := by simp only [gotW]; bv_omega
  have ht : (p - topoW).toNat = p.toNat - 0x8000 := by simp only [topoW]; bv_omega
  rw [memOf_get, ite_eq_right hs, ite_eq_right hg, ht, ite_eq_left (by omega)]

theorem memOf_heap {p : BitVec 64} (h1 : 0x10000000 ≤ p.toNat) (h2 : p.toNat < 0x20000000) :
    (memOf rb hb).get? p = some (hb (p.toNat - 0x10000000)) := by
  have hs : ¬ (p - stk).toNat < 24 := by simp only [stk]; bv_omega
  have hg : ¬ (p - gotW).toNat < 104 := by simp only [gotW]; bv_omega
  have ht : ¬ (p - topoW).toNat < 0x1808 := by simp only [topoW]; bv_omega
  have hb' : (p - bumpW).toNat = p.toNat - 0x10000000 := by simp only [bumpW, bumpAddr]; bv_omega
  rw [memOf_get, ite_eq_right hs, ite_eq_right hg, ite_eq_right ht, hb', ite_eq_left (by omega)]

theorem memOf_got {p : BitVec 64} (h1 : 0xA000 ≤ p.toNat) (h2 : p.toNat < 0xA068) :
    (memOf rb hb).get? p = some (gotByte (p.toNat - 0xA000)) := by
  have hs : ¬ (p - stk).toNat < 24 := by simp only [stk]; bv_omega
  have hg : (p - gotW).toNat = p.toNat - 0xA000 := by simp only [gotW]; bv_omega
  rw [memOf_get, ite_eq_right hs, hg, ite_eq_left (by omega)]

/-- The statics' bytes are mapped. -/
theorem memOf_rsv_some {a : BitVec 64} {i : Nat} (h1 : 0x8000 ≤ a.toNat) (h2 : a.toNat + i < 0x9808) :
    ((memOf rb hb).get? (a + BitVec.ofNat 64 i)).isSome := by
  have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_rsv (by omega)
  rw [memOf_rsv rb hb (by rw [e]; omega) (by rw [e]; exact h2)]
  rfl

/-- The heap's bytes are mapped. -/
theorem memOf_heap_some {p : BitVec 64} (h1 : 0x10000000 ≤ p.toNat) (h2 : p.toNat < 0x20000000) :
    ((memOf rb hb).get? p).isSome := by
  rw [memOf_heap rb hb h1 h2]
  rfl

/-- **A word in the heap**: the `n` bytes `hb` gives from offset `o` are the digits of `v`. -/
theorem memOf_heapWord {o n v : Nat} (hv : v < 256 ^ n) (hr : 0x10000000 + o + n ≤ 0x20000000)
    (h : ∀ i < n, hb (o + i) = UInt8.ofNat (v / 256 ^ i)) :
    WordAt (memOf rb hb) (bumpW + BitVec.ofNat 64 o) n v :=
  wordAt_of_digits hv fun i hi => by
    have e : (bumpW + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = 0x10000000 + (o + i) := by
      rw [addr_add, toNat_rsv (by rw [show bumpW.toNat = 0x10000000 from rfl]; omega)]; rfl
    rw [memOf_heap rb hb (by rw [e]; omega) (by rw [e]; omega), e, Nat.add_sub_cancel_left, h i hi]

/-- **A word in the statics**: the `n` bytes `rb` gives from offset `o` are the digits of `v`. -/
theorem memOf_rsvWord {o n v : Nat} (hv : v < 256 ^ n) (hr : o + n ≤ 0x1808)
    (h : ∀ i < n, rb (o + i) = UInt8.ofNat (v / 256 ^ i)) :
    WordAt (memOf rb hb) (topoW + BitVec.ofNat 64 o) n v :=
  wordAt_of_digits hv fun i hi => by
    have e : (topoW + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = 0x8000 + (o + i) := by
      rw [addr_add, toNat_rsv (by rw [show topoW.toNat = 0x8000 from rfl]; omega)]; rfl
    rw [memOf_rsv rb hb (by rw [e]; omega) (by rw [e]; omega), e, Nat.add_sub_cancel_left, h i hi]

end

/-- Every runtime symbol has its slot, in the GOT's 13 slots. -/
theorem runtimeSyms_idx : ∀ l ∈ runtimeSyms,
    runtimeSyms.idxOf l < 13 ∧ runtimeSyms.getD (runtimeSyms.idxOf l) "" = l := by
  decide

/-- Byte `i` of runtime symbol `l`'s GOT slot is at `0xA000 + 8 j + i`, `j` its index. -/
theorem gotAddr_toNat {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    (gotAddr l + BitVec.ofNat 64 i).toNat = 0xA000 + 8 * runtimeSyms.idxOf l + i := by
  have := (runtimeSyms_idx l hl).1
  rw [host_got l hl, toNat_rsv (by simp; omega), toNat_rsv (by simp; omega)]
  simp only [gotW, BitVec.toNat_ofNat]

/-- The GOT's bytes, `[0xA000, 0xA068)`. -/
theorem gotAddr_bounds {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    0xA000 ≤ (gotAddr l + BitVec.ofNat 64 i).toNat ∧ (gotAddr l + BitVec.ofNat 64 i).toNat < 0xA068 := by
  have := (runtimeSyms_idx l hl).1
  rw [gotAddr_toNat hl hi]
  omega

/-- The GOT slots hold the runtime's functions, apart from a runtime's memory that leaves them
alone and from the stack. -/
theorem gotSlotsOf (rb hb : Nat → UInt8) {σ : RtState}
    (hown : ∀ p : BitVec 64, σ.own p → p.toNat < 0xA000 ∨ 0xA068 ≤ p.toNat)
    (hlive : ∀ b ∈ σ.live, GotApart b.1 b.2) :
    GotSlots σ (memOf rb hb) ∧ GotOffStack (machOf rb hb) 16 := by
  refine ⟨⟨fun l hl => ⟨wordAt_of_digits (BitVec.isLt _) fun i hi => ?_, ?_, fun i hi ho => ?_⟩,
    hlive, gotPairwise_of (base := 0xA000) fun l hl => by
      simpa using gotAddr_toNat hl (i := 0) (by decide)⟩, fun l hl i hi hs => ?_⟩
  · obtain ⟨hj, hl'⟩ := runtimeSyms_idx l hl
    have e := gotAddr_toNat hl hi
    rw [memOf_got rb hb (by rw [e]; omega) (by rw [e]; omega), e, gotByte,
      show 0xA000 + 8 * runtimeSyms.idxOf l + i - 0xA000 = 8 * runtimeSyms.idxOf l + i by omega,
      show (8 * runtimeSyms.idxOf l + i) / 8 = runtimeSyms.idxOf l by omega,
      show (8 * runtimeSyms.idxOf l + i) % 8 = i by omega, hl']
  · have := (runtimeSyms_idx l hl).1
    unfold NoWrap
    rw [host_got l hl, toNat_rsv (by simp; omega)]
    simp only [gotW, BitVec.toNat_ofNat]
    omega
  · have := gotAddr_bounds hl hi
    have := hown _ ho
    omega
  · change (_ - (rspOf (machOf rb hb) - BitVec.ofNat 64 16)).toNat < 16 + 8 at hs
    have := gotAddr_bounds hl hi
    rw [rsp_machOf] at hs
    bv_omega

/-- **The runtime's precondition**, with a stack of 16 bytes, of a state whose heap is as
`HeapInv` says, whose live blocks are apart, and whose runtime owns neither the stack nor the
GOT. -/
theorem rtPre_of (rb hb : Nat → UInt8) {σ : RtState} {h : Nat} (hheap : HeapInv σ (memOf rb hb) h)
    (hla : LiveApart σ (memOf rb hb))
    (hown : ∀ p : BitVec 64, σ.own p → p.toNat < 0xA000 ∨ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x20000000))
    (hlive : ∀ b ∈ σ.live, GotApart b.1 b.2) : RtPre wrt 16 σ (machOf rb hb) := by
  have hstk : StackOk (machOf rb hb) 16 := by
    refine ⟨by rw [rsp_machOf]; decide, by rw [rsp_machOf]; decide, fun i hi => ?_⟩
    have e : (rspOf (machOf rb hb) - BitVec.ofNat 64 16 + BitVec.ofNat 64 i).toNat = 0x3ffffff0 + i := by
      rw [rsp_machOf]
      bv_omega
    show ((memOf rb hb).get? _).isSome
    rw [memOf_stk rb hb (by rw [e]; omega) (by rw [e]; omega)]
    rfl
  refine ⟨hstk, ⟨h, hheap⟩, hla, fun p hp ho => ?_,
    gotSlotsOf rb hb (fun p ho => by have := hown p ho; omega) hlive⟩
  change (p - (rspOf (machOf rb hb) - BitVec.ofNat 64 16)).toNat < 16 + 8 at hp
  rw [rsp_machOf] at hp
  have := hown p ho
  bv_omega

/-- The heap's bytes from the bump word when nothing is allocated: the bump word holds
`heapStart`, the rest is zero. -/
def heapByte (i : Nat) : UInt8 := UInt8.ofNat (heapStart / 256 ^ i)

/-- The statics' bytes from `topoW`: `TOPOLOGY`'s and `POOL`'s `Once` words `1` (not
initialized), the rest zero (the pool's area unused). -/
def rsvByte (i : Nat) : UInt8 := if i = 16 ∨ i = 0x808 then 1 else 0

/-- The runtime owns the pool's area, its flag, and the heap; nothing is live. -/
def σ0 : RtState := ⟨fun p ↦ Rsv p ∨ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x20000000), []⟩

/-- The memory of `σ0`'s state, RSP at `0x40000000`. -/
abbrev m0 : MachineData := machOf rsvByte heapByte

/-- The pool's area and its flag, owned by a runtime that owns the reserved bytes, all mapped. -/
theorem extInvOf (rb hb : Nat → UInt8) {σ : RtState} (hown : ∀ p, Rsv p → σ.own p) :
    ExtInv σ (memOf rb hb) := by
  have hfa : ∀ i < 8, Rsv (flagW + BitVec.ofNat 64 i) := rsv_flag
  have haa : ∀ i < areaBytes, Rsv (areaW + BitVec.ofNat 64 i) := rsv_area
  refine ⟨fun i hi => ⟨hown _ (hfa i hi), memOf_rsv_some _ _ (by decide) (by simp; omega)⟩,
    fun _ i hi => ⟨hown _ (haa i hi), memOf_rsv_some _ _ (by decide) (by simp [areaBytes] at hi ⊢; omega)⟩⟩

/-- **The runtime's precondition holds** of `σ0` and `m0`, with a stack of 16 bytes. -/
theorem rtPre_inhabited : RtPre wrt 16 σ0 m0 := by
  have hb : bumpW.toNat = 0x10000000 := rfl
  have hheap : HeapInv σ0 (memOf rsvByte heapByte) heapStart := by
    refine ⟨?_, Nat.le_refl _, by decide, by decide, fun i hi => .inr ?_, fun p h1 h2 => ?_,
      (fun _ h => nomatch h), extInvOf _ _ fun _ h => .inl h⟩
    · have := memOf_heapWord rsvByte heapByte (o := 0) (n := 8) (v := heapStart) (by decide)
        (by decide) fun i _ => by rw [Nat.zero_add]; rfl
      simpa using this
    · rw [toNat_rsv (by rw [hb]; omega), hb]
      omega
    · have h1' : 0x10000010 ≤ p.toNat := h1
      have h2' : p.toNat < 0x20000000 := h2
      exact ⟨.inr ⟨by omega, h2'⟩, memOf_heap_some _ _ (by omega) h2'⟩
  refine rtPre_of _ _ hheap ⟨(fun _ h => nomatch h), .nil, (fun _ h => nomatch h)⟩
    (fun p ho => ?_) (fun _ h => nomatch h)
  rcases ho with ho | ho
  · unfold Rsv at ho
    omega
  · exact .inr ho

#guard_axioms contracts_hold
#guard_axioms rtPre_inhabited

end ProverAsm.Runtime.LibcWitness

end
