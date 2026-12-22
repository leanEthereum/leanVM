module

public import ProverAsm.Runtime.LibcWitness.Host
public import ProverAsm.Runtime.LibcWitness.OnceCall
public import Bridge.ProverAsm.Statement.Runtime

/-!
# The runtime's contracts hold together on the witness host

`contracts_hold`: on `host`, with the witness's runtime `wrt`, the thread block `tlsBase`, every
stack budget `S`, every `WORKER_ID` cell and every `@DTPOFF` of `SCRATCH`, all seventeen hypotheses of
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

/-! ## A state the runtime's precondition holds of -/

/-- The stack's 24 bytes: 16 of scratch below RSP (`0x40000000`) and the return address. -/
abbrev stk : BitVec 64 := 0x3ffffff0#64

/-- The heap's bytes from the bump word: the bump word holds `heapStart`, the rest is zero. -/
def heapByte (i : Nat) : UInt8 := UInt8.ofNat (heapStart / 256 ^ i)

/-- The reserved bytes from `topoW`: `TOPOLOGY`'s and `POOL`'s `Once` words `1` (not
initialized), the rest zero. -/
def rsvByte (i : Nat) : UInt8 := if i = 16 ∨ i = 0x808 then 1 else 0

/-- The GOT's bytes from `gotW`: slot `j` holds the address of the `j`-th of `runtimeSyms`. -/
def gotByte (k : Nat) : UInt8 :=
  UInt8.ofNat ((Kraken.label! (runtimeSyms.getD (k / 8) "")).toBitVec.toNat / 256 ^ (k % 8))

/-- The memory: the heap with its bump word, the reserved bytes, the GOT and the stack. -/
def d0 : DataMem :=
  writeBytes (writeBytes (writeBytes (writeBytes ∅ bumpW heapByte 0x10000000) topoW rsvByte 0x1298)
    gotW gotByte 104) stk (fun _ ↦ 0) 24

/-- The runtime owns the reserved bytes and the heap; nothing is live. -/
def σ0 : RtState :=
  ⟨fun p ↦ p.toNat < 0x9298 ∨ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x20000000), []⟩

/-- RSP at `0x40000000`. -/
def m0 : MachineData where
  regs := { rsp := 0x40000000 }
  dmem := d0

theorem rsp_m0 : rspOf m0 = 0x40000000#64 := rfl

theorem d0_get (p : BitVec 64) : d0.get? p =
    if (p - stk).toNat < 24 then some 0
    else if (p - gotW).toNat < 104 then some (gotByte (p - gotW).toNat)
    else if (p - topoW).toNat < 0x1298 then some (rsvByte (p - topoW).toNat)
    else if (p - bumpW).toNat < 0x10000000 then some (heapByte (p - bumpW).toNat)
    else none := by
  unfold d0
  rw [get?_writeBytes _ _ _ _ _ (by decide), get?_writeBytes _ _ _ _ _ (by decide),
    get?_writeBytes _ _ _ _ _ (by decide), get?_writeBytes _ _ _ _ _ (by decide),
    Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.getElem?_empty]

theorem d0_stk {p : BitVec 64} (h1 : 0x3ffffff0 ≤ p.toNat) (h2 : p.toNat < 0x40000008) :
    d0.get? p = some 0 := by
  have hs : (p - stk).toNat < 24 := by simp only [stk]; bv_omega
  rw [d0_get, ite_eq_left hs]

theorem d0_rsv {p : BitVec 64} (h1 : 0x8000 ≤ p.toNat) (h2 : p.toNat < 0x9298) :
    d0.get? p = some (rsvByte (p.toNat - 0x8000)) := by
  have hs : ¬ (p - stk).toNat < 24 := by simp only [stk]; bv_omega
  have hg : ¬ (p - gotW).toNat < 104 := by simp only [gotW]; bv_omega
  have ht : (p - topoW).toNat = p.toNat - 0x8000 := by simp only [topoW]; bv_omega
  rw [d0_get, ite_eq_right hs, ite_eq_right hg, ht, ite_eq_left (by omega)]

theorem d0_heap {p : BitVec 64} (h1 : 0x10000000 ≤ p.toNat) (h2 : p.toNat < 0x20000000) :
    d0.get? p = some (heapByte (p.toNat - 0x10000000)) := by
  have hs : ¬ (p - stk).toNat < 24 := by simp only [stk]; bv_omega
  have hg : ¬ (p - gotW).toNat < 104 := by simp only [gotW]; bv_omega
  have ht : ¬ (p - topoW).toNat < 0x1298 := by simp only [topoW]; bv_omega
  have hb : (p - bumpW).toNat = p.toNat - 0x10000000 := by simp only [bumpW, bumpAddr]; bv_omega
  rw [d0_get, ite_eq_right hs, ite_eq_right hg, ite_eq_right ht, hb, ite_eq_left (by omega)]

theorem d0_got {p : BitVec 64} (h1 : 0xA000 ≤ p.toNat) (h2 : p.toNat < 0xA068) :
    d0.get? p = some (gotByte (p.toNat - 0xA000)) := by
  have hs : ¬ (p - stk).toNat < 24 := by simp only [stk]; bv_omega
  have hg : (p - gotW).toNat = p.toNat - 0xA000 := by simp only [gotW]; bv_omega
  rw [d0_get, ite_eq_right hs, hg, ite_eq_left (by omega)]

/-- Every runtime symbol has its slot, in the GOT's 13 slots. -/
theorem runtimeSyms_idx : ∀ l ∈ runtimeSyms,
    runtimeSyms.idxOf l < 13 ∧ runtimeSyms.getD (runtimeSyms.idxOf l) "" = l := by
  decide

/-- The GOT slots hold the runtime's functions, apart from the runtime's memory and the stack. -/
theorem gotSlots0 : GotSlots σ0 d0 ∧ GotOffStack m0 16 := by
  have e : ∀ l ∈ runtimeSyms, ∀ i < 8, (gotAddr l + BitVec.ofNat 64 i).toNat =
      0xA000 + 8 * runtimeSyms.idxOf l + i := fun l hl i hi => by
    have := (runtimeSyms_idx l hl).1
    rw [host_got l hl, toNat_rsv (by simp; omega), toNat_rsv (by simp; omega)]
    simp only [gotW, BitVec.toNat_ofNat]
  refine ⟨⟨fun l hl => ⟨wordAt_of_digits (BitVec.isLt _) fun i hi => ?_, ?_, fun i hi => ?_⟩,
    fun _ h => (nomatch h), gotPairwise_of (base := 0xA000) fun l hl => by
      simpa using e l hl 0 (by decide)⟩, fun l hl i hi hs => ?_⟩
  · obtain ⟨hj, hl'⟩ := runtimeSyms_idx l hl
    rw [d0_got (by rw [e l hl i hi]; omega) (by rw [e l hl i hi]; omega), e l hl i hi, gotByte,
      show 0xA000 + 8 * runtimeSyms.idxOf l + i - 0xA000 = 8 * runtimeSyms.idxOf l + i by omega,
      show (8 * runtimeSyms.idxOf l + i) / 8 = runtimeSyms.idxOf l by omega,
      show (8 * runtimeSyms.idxOf l + i) % 8 = i by omega, hl']
  · have := (runtimeSyms_idx l hl).1
    unfold NoWrap
    rw [host_got l hl, toNat_rsv (by simp; omega)]
    simp only [gotW, BitVec.toNat_ofNat]
    omega
  · have := e l hl i hi
    have := (runtimeSyms_idx l hl).1
    simp only [σ0]
    omega
  · change (_ - (rspOf m0 - BitVec.ofNat 64 16)).toNat < 16 + 8 at hs
    have := e l hl i hi
    have := (runtimeSyms_idx l hl).1
    rw [rsp_m0] at hs
    bv_omega

/-- **The runtime's precondition holds** of `σ0` and `m0`, with a stack of 16 bytes. -/
theorem rtPre_inhabited : RtPre wrt 16 σ0 m0 := by
  have hb : bumpW.toNat = 0x10000000 := rfl
  have ht : topoW.toNat = 0x8000 := rfl
  have hpw : poolW.toNat = 0x8800 := rfl
  have haw : areaW.toNat = 0x9000 := rfl
  -- The reserved bytes from `topoW` are the runtime's and mapped.
  have rsv : ∀ (a : BitVec 64) (i : Nat), 0x8000 ≤ a.toNat → a.toNat + i < 0x9298 →
      σ0.own (a + BitVec.ofNat 64 i) ∧ (d0.get? (a + BitVec.ofNat 64 i)).isSome := by
    intro a i h1 h2
    have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_rsv (by omega)
    refine ⟨.inl (by rw [e]; exact h2), ?_⟩
    rw [d0_rsv (by rw [e]; omega) (by rw [e]; exact h2)]
    rfl
  have hstk : StackOk m0 16 := by
    refine ⟨by rw [rsp_m0]; decide, by rw [rsp_m0]; decide, fun i hi => ?_⟩
    have e : (rspOf m0 - BitVec.ofNat 64 16 + BitVec.ofNat 64 i).toNat = 0x3ffffff0 + i := by
      rw [rsp_m0]
      bv_omega
    show (d0.get? _).isSome
    rw [d0_stk (by rw [e]; omega) (by rw [e]; omega)]
    rfl
  have hheap : HeapInv σ0 d0 heapStart := by
    refine ⟨wordAt_of_digits (by decide) fun i hi => ?_, Nat.le_refl _, by decide, by decide,
      fun i hi => .inr ?_, fun p h1 h2 => ?_, (fun _ h => nomatch h), ⟨fun i hi => ?_, .inl ?_,
        fun i hi => ?_, fun _ i hi => ?_⟩⟩
    · have e : (bumpW + BitVec.ofNat 64 i).toNat = 0x10000000 + i := by
        rw [toNat_rsv (by rw [hb]; omega), hb]
      rw [d0_heap (by rw [e]; omega) (by rw [e]; omega), e, Nat.add_sub_cancel_left]
      rfl
    · rw [toNat_rsv (by rw [hb]; omega), hb]
      omega
    · have h1' : 0x10000010 ≤ p.toNat := h1
      have h2' : p.toNat < 0x20000000 := h2
      refine ⟨.inr ⟨by omega, h2'⟩, ?_⟩
      rw [d0_heap (by omega) h2']
      rfl
    · exact rsv _ _ (by rw [ht]) (by rw [ht]; omega)
    · refine ⟨1, wordAt_of_digits (by decide) fun i hi => ?_, by decide⟩
      have e : (topoW + 16#64 + BitVec.ofNat 64 i).toNat = 0x8010 + i := by
        rw [addr_add, toNat_rsv (by rw [ht]; omega), ht]; omega
      rw [d0_rsv (by rw [e]; omega) (by rw [e]; omega), e,
        show 0x8010 + i - 0x8000 = 16 + i by omega]
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
    · exact rsv _ _ (by rw [hpw]; omega) (by rw [hpw]; omega)
    · have : i < 664 := hi
      exact rsv _ _ (by rw [haw]; omega) (by rw [haw]; omega)
  refine ⟨hstk, ⟨heapStart, hheap⟩, ⟨(fun _ h => nomatch h), .nil, (fun _ h => nomatch h)⟩,
    fun p hp hown => ?_, gotSlots0⟩
  change (p - (rspOf m0 - BitVec.ofNat 64 16)).toNat < 16 + 8 at hp
  rw [rsp_m0] at hp
  simp only [σ0] at hown
  bv_omega

end ProverAsm.Runtime.LibcWitness

end
