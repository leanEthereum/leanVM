module

public import ProverAsm.Runtime.LibcWitness.Setup
public import ProverAsm.Heavy
public import ProverAsm.Runtime.LibcWitness.States

/-!
# `POOL`'s setup returns with two threads

`setup_returns`: from the concrete fresh entry `mS` the setup returns, with no stop, in a state that meets its post for `T = 2`. The entry
meets the contract's precondition (`setup_pre`): `POOL` is not initialized, `COUNTER` is `1`, nothing is allocated. After it `COUNTER`
is `2`, the late worker's record is live and its words are fresh, and the runtime owns none of the threads' memory.
-/

@[expose] public section

namespace ProverAsm.Runtime.LibcWitness.SetupRun

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

/-- Byte `k` of a function's address. -/
def lw (l : Label) (k : Nat) : UInt8 := UInt8.ofNat ((Kraken.label! l).toBitVec.toNat / 256 ^ k)

/-- The GOT's bytes from `0xA000`: slot `j` holds the address of the `j`-th of `slotSyms`. -/
def slotByte (k : Nat) : UInt8 := lw (slotSyms.getD (k / 8) "") (k % 8)

/-- The loaded image's read-only bytes from `0xB000`: the vtables' words that the code calls, the name's template, `dlsym`'s name, the decimal
digits and the lengths of UTF-8 sequences; the rest is zero (the `tls_index`es among it). -/
def img (i : Nat) : UInt8 :=
  if 0xB020 ≤ i ∧ i < 0xB028 then lw poolOnceClosureLabel (i - 0xB020)
  else if 0xB080 ≤ i ∧ i < 0xB08C then poolNameTemplate.getD (i - 0xB080) 0
  else if 0xB0A0 ≤ i ∧ i < 0xB0B7 then minStackName.getD (i - 0xB0A0) 0
  else if 0xB100 ≤ i ∧ i < 0xB1C8 then topoDigits.getD (i - 0xB100) 0
  else if 0xB200 ≤ i ∧ i < 0xB300 then topoUtf8Widths.getD (i - 0xB200) 0
  else if 0xB318 ≤ i ∧ i < 0xB320 then lw topoWriteStr (i - 0xB318)
  else if 0xB398 ≤ i ∧ i < 0xB3A0 then lw startCallLabel (i - 0xB398)
  else if 0xB3E0 ≤ i ∧ i < 0xB3E8 then lw handleClosureLabel (i - 0xB3E0)
  else 0

/-- The words of the entry's memory: `TOPOLOGY` with two workers, `POOL`'s `Once` word `3`, `COUNTER` `1`, `DLSYM` `1`, `DEVICE` `3`, the
bump word at the heap's start and the state byte of the dispatcher's `SPAWN_HOOKS` `1`. The rest is for the job after the setup (`Two.lean`): the dispatcher's empty scratch, the job's
`Once` word (INCOMPLETE), its closure's code, its vtable's call slot; and the setup's return address is the dispatch site's code. -/
def words : List (Nat × Nat) := [(0x8000, 2), (0x8808, 3), (0x9200, 1), (0x9308, 1), (0x9330, 3), (0x10000000, heapStart), (0x300000D0, 1), (0x30000010, 0x40),
  (0x9010, 3), (0x9040, 0x500000), (0x9128, 0x400000), (0x40000008, 0x600000)]

def byt (i : Nat) : UInt8 :=
  if 0xA000 ≤ i ∧ i < 0xA0E0 then slotByte (i - 0xA000) else if 0xB000 ≤ i ∧ i < 0xB500 then img i else
    match words.find? (fun w => w.1 ≤ i && i < w.1 + 8) with
    | some (o, v) => UInt8.ofNat (v / 256 ^ (i - o))
    | none => 0

/-- All bytes from `0` to `0x40001000`: `words`, the GOT, the image, and zeros. -/
def mem : DataMem := writeBytes ∅ 0#64 byt 0x40001000

theorem mem_get (p : BitVec 64) : mem.get? p = if p.toNat < 0x40001000 then some (byt p.toNat) else none := by
  rw [mem, get?_writeBytes _ _ _ _ _ (by decide), BitVec.sub_zero, Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.getElem?_empty]

theorem mem_some {p : BitVec 64} (h : p.toNat < 0x40001000) : (mem.get? p).isSome := by
  rw [mem_get, ite_eq_left h]; rfl

theorem mapped (A n : Nat) (h : A + n ≤ 0x40001000) : Mapped mem (BitVec.ofNat 64 A) n := fun i hi ↦
  mem_some (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)

theorem word (A n v : Nat) (hv : v < 256 ^ n) (hr : A + n ≤ 0x40001000)
    (h : ∀ i < n, byt (A + i) = UInt8.ofNat (v / 256 ^ i)) : WordAt mem (BitVec.ofNat 64 A) n v :=
  wordAt_of_digits hv fun i hi ↦ by
    have e : (BitVec.ofNat 64 A + BitVec.ofNat 64 i).toNat = A + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rw [mem_get, e, ite_eq_left (by omega), h i hi]

theorem at_ (A i : Nat) (h : A + i < 0x40001000) : mem.get? (BitVec.ofNat 64 A + BitVec.ofNat 64 i) = some (byt (A + i)) := by
  have e : (BitVec.ofNat 64 A + BitVec.ofNat 64 i).toNat = A + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [mem_get, e, ite_eq_left h]

theorem byt_img {i : Nat} (h : 0xB000 ≤ i ∧ i < 0xB500) : byt i = img i := by
  rw [byt, ite_eq_right (by omega), ite_eq_left h]

/-- A function's address in the image. -/
theorem fn_at (A : Nat) (l : Label) (hA : 0xB000 ≤ A ∧ A + 8 ≤ 0xB500) (h : ∀ i < 8, img (A + i) = lw l i) :
    WordAt mem (BitVec.ofNat 64 A) 8 (Kraken.label! l).toBitVec.toNat :=
  wordAt_of_digits (BitVec.isLt _) fun i hi => by rw [at_ A i (by omega), byt_img (by omega), h i hi, lw]

/-- A table in the image. -/
theorem tab_at (A : Nat) (bs : List UInt8) (hA : 0xB000 ≤ A ∧ A + bs.length ≤ 0xB500) (h : ∀ i < bs.length, img (A + i) = bs.getD i 0) :
    BytesAt mem (BitVec.ofNat 64 A) bs := fun i hi => by
  rw [at_ A i (by omega), byt_img (by omega), h i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **Each GOT slot holds its function.** -/
theorem slot_word {l : Label} (hl : l ∈ slotSyms) : WordAt mem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat := by
  obtain ⟨j, hj, h1, h2⟩ := host_slots l hl
  rw [h2]
  refine wordAt_of_digits (BitVec.isLt _) fun i hi => ?_
  rw [at_ _ i (by omega), byt, ite_eq_left (by omega), slotByte, show 0xA000 + 8 * j + i - 0xA000 = 8 * j + i by omega,
    show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega, h1, lw]

theorem slot_rg {l : Label} (hl : l ∈ slotSyms) : NoWrap (gotAddr l) 8 ∧ ∀ q, InRange (gotAddr l) 8 q → 0xA000 ≤ q.toNat ∧ q.toNat < 0xA0E0 := by
  obtain ⟨j, hj, -, h2⟩ := host_slots l hl
  rw [h2]
  refine ⟨by unfold NoWrap; rw [BitVec.toNat_ofNat]; omega, fun q hq => ?_⟩
  have := rgN hq (by omega)
  omega

/-- The setup's entry: RSP at `0x40000008`. The callee-saved registers hold what the dispatch site after it uses (`siteCode`). -/
def mS : MachineData where
  regs := { rsp := 0x40000008, rbx := 0x10000080, r12 := 0x8000000000000000, r13 := 0x9000, r14 := 0x9100, r15 := 2 }
  dmem := mem

theorem heapInvS : HeapInv σ0 mem heapStart := by
  refine ⟨word 0x10000000 8 _ (by decide) (by decide) (by decide), Nat.le_refl _, by decide, by decide,
    fun i hi => .inl (inRange_ofNat hi (by decide)), fun p h1 h2 => ?_, (fun _ h => nomatch h),
    ⟨[], [], 0, .nil, word 0x10000008 8 0 (by decide) (by decide) (by decide), ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩, fun _ => Iff.rfl⟩⟩
  have h2' : p.toNat < 0x20000000 := h2
  exact ⟨.inr (.inl ⟨h1, h2⟩), mem_some (by omega)⟩

theorem scrRet {q : BitVec 64} (h : scratchRet mS 64 q) : 0x3FFFFFC8 ≤ q.toNat ∧ q.toNat < 0x40000010 :=
  rgN (A := 0x3FFFFFC8) (n := 72) h (by decide)

theorem rtPreS : RtPre (wrt 64) 64 σ0 mS := by
  refine ⟨⟨by decide, by decide, mapped 0x3FFFFFC8 72 (by decide)⟩, ⟨_, heapInvS⟩, ⟨(fun _ h => nomatch h), .nil, (fun _ h => nomatch h)⟩,
    fun p hp ho => ?_, ⟨fun l hl => ⟨slot_word (List.mem_append_left _ (List.mem_append_left _ hl)), ?_, fun i hi ho => ?_⟩, (fun _ h => nomatch h),
      gotPairwise_of (base := 0xA000) fun l hl => by simpa using gotAddr_toNat hl (i := 0) (by decide)⟩, fun l hl i hi hs => ?_⟩
  · have := scrRet hp
    have := heapInvS.own_heap ho
    omega
  · have := (runtimeSyms_idx l hl).1
    have e := gotAddr_toNat hl (i := 0) (by decide)
    rw [show gotAddr l + BitVec.ofNat 64 0 = gotAddr l from BitVec.add_zero _] at e
    unfold NoWrap
    omega
  · have := gotAddr_bounds hl hi
    have := heapInvS.own_heap ho
    omega
  · have := gotAddr_bounds hl hi
    have := scrRet hs
    omega

/-- The addresses of the statics that the setup with two threads names. -/
theorem statics_eq : spawnStatics (σ0.tls 0) = [(0x9300#64, 8), (0x9308#64, 8), (0x9310#64, 12), (0x300000C8#64, 16), (0x9200#64, 8),
    (0x9208#64, 16), (0x9218#64, 8), (0x9220#64, 8)] := by
  have h5 : σ0.tls 0 + 0xC8#64 = 0x300000C8#64 := by decide
  rw [spawnStatics, spawnHooksCell, host_starts, host_spawnMin, host_dlsym, host_envLock, host_spawnHooks, h5]
  rfl

/-- A static's byte, by address. -/
theorem static_at {r : BitVec 64 × Nat} (hr : r ∈ spawnStatics (σ0.tls 0)) :
    r.1.toNat + r.2 ≤ 0x300000D8 ∧ ∀ q, InRange r.1 r.2 q →
      (0x9200 ≤ q.toNat ∧ q.toNat < 0x931C) ∨ (0x300000C8 ≤ q.toNat ∧ q.toNat < 0x300000D8) := by
  rw [statics_eq] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, fun q hq => by have := rgN hq (by decide); omega⟩

theorem gotApart_of {a : BitVec 64} {n : Nat} (h : ∀ q, InRange a n q → q.toNat < 0xA000 ∨ 0xA068 ≤ q.toNat) :
    GotApart a n := fun l hl i hi hr => by
  have := gotAddr_bounds hl hi
  have := h _ hr
  omega

/-- **The image is off all that the setup writes**, and off the runtime's memory and the stack. -/
theorem img_off {q : BitVec 64} (h : 0xA000 ≤ q.toNat ∧ q.toNat < 0xB500) :
    ¬ scratchRet mS 64 q ∧ ¬ σ0.own q ∧ ¬ InStatics (spawnStatics (σ0.tls 0)) q ∧ ¬ InRange (addrOf poolLabel) 16 q := by
  refine ⟨fun h' => ?_, fun h' => ?_, fun ⟨r, hr, h'⟩ => ?_, fun h' => ?_⟩
  · have := scrRet h'; omega
  · have := heapInvS.own_heap h'; omega
  · have := (static_at hr).2 q h'; omega
  · rw [host_pool] at h'
    have := rgN (A := 0x8800) (n := 16) h' (by decide); omega

/-- A region of the image. -/
theorem region (A n : Nat) (h : 0xA000 ≤ A ∧ A + n ≤ 0xB500) : Mapped mem (BitVec.ofNat 64 A) n ∧ NoWrap (BitVec.ofNat 64 A) n ∧
    ∀ q, InRange (BitVec.ofNat 64 A) n q → 0xA000 ≤ q.toNat ∧ q.toNat < 0xB500 := by
  refine ⟨mapped A n (by omega), by unfold NoWrap; rw [BitVec.toNat_ofNat]; omega, fun q hq => ?_⟩
  have := rgN hq (by omega)
  omega

theorem mem_slots {l : Label} (h : l ∈ poolLibcSyms ++ workerLibcSyms) : l ∈ slotSyms := by
  revert l; decide

theorem worker_thread : ∀ l ∈ workerLibcSyms, l ∈ threadSyms := by decide

theorem slots_pre : PoolSlots 64 σ0 (σ0.tls 0) mS := fun l hl =>
  ⟨slot_word (mem_slots hl), (slot_rg (mem_slots hl)).1, fun q hq => img_off (by have := (slot_rg (mem_slots hl)).2 q hq; omega)⟩

theorem image_pre : PoolImage 64 σ0 (σ0.tls 0) mS := by
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8, -, h10, -, -⟩ := host_imgs
  unfold PoolImage
  rw [h4, h5, h6, h7, h8, h3, h10]
  refine ⟨fun r hr => ?_, tab_at 0xB080 _ (by decide) fun i hi => ?_, tab_at 0xB0A0 _ (by decide) fun i hi => ?_, tab_at 0xB100 _ (by decide +kernel) fun i hi => ?_,
    tab_at 0xB200 _ (by decide +kernel) fun i hi => ?_, fn_at 0xB318 topoWriteStr (by decide) fun i hi => ?_, by decide, by decide⟩
  · have key : ∃ A, addrOf r.1 = BitVec.ofNat 64 A ∧ 0xA000 ≤ A ∧ A + r.2 ≤ 0xB500 := by
      simp only [poolConsts, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0xB060, h2, by decide, by decide⟩
      · exact ⟨0xB070, h3, by decide, by decide⟩
      · exact ⟨0xB080, h4, by decide, by decide⟩
      · exact ⟨0xB0A0, h5, by decide, by decide⟩
      · exact ⟨0xB100, h6, by decide, by decide⟩
      · exact ⟨0xB200, h7, by decide, by decide⟩
      · exact ⟨0xB300, h8, by decide, by decide⟩
    obtain ⟨A, e, hA⟩ := key
    rw [e]
    obtain ⟨a, b, c⟩ := region A r.2 hA
    exact ⟨a, b, fun q hq => img_off (c q hq)⟩
  · have hi : i < 12 := hi
    rw [img, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · have hi : i < 23 := hi
    rw [img, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · have hi : i < 200 := by have e : topoDigits.length = 200 := by decide +kernel
                            omega
    rw [img, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · have hi : i < 256 := by have e : topoUtf8Widths.length = 256 := by decide +kernel
                            omega
    rw [img, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
  · rw [img, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem worker_pre : WorkerImage 64 σ0 (σ0.tls 0) mS := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, -, -, h12⟩ := host_imgs
  have hreg : ∀ r ∈ workerConsts ++ [(addrOf spawnHooksTlsIndexLabel, 16)], ∃ A, r.1 = BitVec.ofNat 64 A ∧ 0xA068 ≤ A ∧ A + r.2 ≤ 0xB500 := fun r hr => by
    simp only [workerConsts, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0xB340, host_currentIdx, by decide, by decide⟩
    · exact ⟨0xB360, h9, by decide, by decide⟩
    · exact ⟨0xB380, host_startVtable, by decide, by decide⟩
    · exact ⟨0xB3C0, host_handleVtable, by decide, by decide⟩
    · exact ⟨0xA068, host_errnoGot, by decide, by decide⟩
    · exact ⟨0xB040, host_hooksIdx, by decide, by decide⟩
  have hgot : ∀ r ∈ workerConsts ++ [(addrOf spawnHooksTlsIndexLabel, 16)], GotApart r.1 r.2 := fun r hr => by
    obtain ⟨A, e, h1, h2⟩ := hreg r hr
    rw [e]
    exact gotApart_of fun q hq => by have := rgN hq (by omega); omega
  refine ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, slot_word (by decide), fun r hr => ?_, by rw [h12]; decide⟩
  · obtain ⟨A, e, h1, h2⟩ := hreg r (List.mem_append_left _ hr)
    rw [e]
    obtain ⟨a, b, c⟩ := region A r.2 (by omega)
    exact ⟨a, b, fun q hq => img_off (c q hq)⟩
  · rw [host_currentIdx]; exact word 0xB348 8 0 (by decide) (by decide) (by decide)
  · rw [h9]; exact word 0xB368 8 0 (by decide) (by decide) (by decide)
  · rw [host_startVtable]
    exact fn_at 0xB398 startCallLabel (by decide) fun i hi => by
      rw [img, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · rw [host_handleVtable]
    exact fn_at 0xB3E0 handleClosureLabel (by decide) fun i hi => by
      rw [img, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · rcases List.mem_append.mp hr with hr | hr
    · exact hgot r (List.mem_append_left _ hr)
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hgot _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
        obtain ⟨a, h1, h2, h3⟩ := host_threadGot l (worker_thread l hl)
        dsimp only
        rw [h3]
        refine gotApart_of fun q hq => ?_
        have := rgN hq (by omega)
        omega

/-- **The entry meets the setup's precondition** for two threads, the image's facts included. -/
theorem setup_pre : PoolInitPre (wrt 64) 64 (BitVec.ofNat 64 tlsBase) σ0 2 mS := by
  obtain ⟨h1, -, -, -, -, -, -, -, -, -, h11, -⟩ := host_imgs
  have off : ∀ {A n : Nat} {q : BitVec 64}, 0x8000 ≤ A ∧ A + n ≤ 0x9900 → InRange (BitVec.ofNat 64 A) n q → ¬ scratchRet mS 64 q ∧ ¬ σ0.own q :=
    fun {A n q} hA hq => by
      have := rgN hq (by omega)
      exact ⟨fun h => by have := scrRet h; omega, fun h => by have := heapInvS.own_heap h; omega⟩
  have ap : ∀ {A n B k : Nat} {q : BitVec 64}, A + n ≤ B ∨ B + k ≤ A → A + n < 2 ^ 32 → B + k < 2 ^ 32 → InRange (BitVec.ofNat 64 A) n q →
      ¬ InRange (BitVec.ofNat 64 B) k q := fun h hA hB hq hq' => by
    have := rgN hq (by omega)
    have := rgN hq' (by omega)
    omega
  unfold PoolInitPre PoolUninit TopologyAt NoPanic PoolInitSep OnceVtable
  rw [host_pool, host_topo, host_panic, h1]
  refine ⟨rtPreS, rfl, fun i hi => ?_, fun q hq => ?_, ⟨2, 0, word 0x8000 8 2 (by decide) (by decide) (by decide), word 0x8008 8 0 (by decide) (by decide) (by decide),
    word 0x8010 4 0 (by decide) (by decide) (by decide), rfl, by decide⟩, by decide, word 0x8808 4 3 (by decide) (by decide) (by decide),
    word 0x9800 8 0 (by decide) (by decide) (by decide),
    ⟨by unfold NoWrap; decide, fun q hq => ⟨(off (A := 0x8000) (n := 20) (by decide) hq).1, (off (A := 0x8000) (n := 20) (by decide) hq).2,
        ap (A := 0x8000) (n := 20) (B := 0x8800) (k := 12) (by decide) (by decide) (by decide) hq⟩,
      fun q hq => (off (A := 0x8800) (n := 12) (by decide) hq).2,
      fun q hq => ⟨(off (A := 0x9800) (n := 8) (by decide) hq).1, (off (A := 0x9800) (n := 8) (by decide) hq).2,
        ap (A := 0x9800) (n := 8) (B := 0x8800) (k := 12) (by decide) (by decide) (by decide) hq⟩⟩,
    ⟨fn_at 0xB020 poolOnceClosureLabel (by decide) fun i hi => by rw [img, ite_eq_left (by omega), Nat.add_sub_cancel_left], by unfold NoWrap; decide,
      fun q hq => ?_⟩, mapped 0x8800 16 (by decide), by unfold NoWrap; decide, fun p hp => off (A := 0x8800) (n := 16) (by decide) hp,
    gotApart_of fun q hq => ?_, fun _ => ⟨?_, h11.symm, ?_, ⟨fun r hr => ⟨fun i hi => ?_, ?_, ?_⟩, ?_, fun r hr p hp => ?_⟩, ?_, slots_pre, image_pre, worker_pre⟩,
    ?_, ?_, rfl, by decide⟩
  · show wtls 0 i = 0
    rw [wtls, ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  · rw [host_wid] at hq
    have := rgN (A := 0x30000080) (n := 8) hq (by decide)
    refine ⟨mem_some (by omega), fun h => by have := heapInvS.own_heap h; omega, fun l hl h => ?_⟩
    obtain ⟨a, a1, a2, a3⟩ := host_startStatics l hl
    rw [a3] at h
    have := rgN h (by omega)
    omega
  · have := rgN (A := 0xB020) (n := 8) hq (by decide)
    obtain ⟨a, b, -, -⟩ := img_off (q := q) (by omega)
    exact ⟨a, b, ap (A := 0xB020) (n := 8) (B := 0x8808) (k := 4) (by decide) (by decide) (by decide) hq⟩
  · have := rgN (A := 0x8800) (n := 16) hq (by decide); omega
  · -- `__cxa_thread_atexit_impl` is in the program.
    obtain ⟨k, hp⟩ := host_libc
    intro h0
    have e : Kraken.label! "__cxa_thread_atexit_impl" = Host.addrOf (k + LibcWitness.off 56) := lbl hp (i := 56) rfl
    obtain ⟨t, ht⟩ := hp.1
    have hk : k + LibcWitness.off 56 < Host.prog.length := by
      have h2 := congrArg List.length ht
      rw [List.length_append, List.length_drop] at h2
      have : LibcWitness.off 56 < libc.length := by decide +kernel
      omega
    exact host_addr_ne _ hk (Nat.le_trans (by decide +kernel : 8 ≤ LibcWitness.off 56) (Nat.le_add_left _ _)) (e.symm.trans (Int64.toBitVec_inj.mp h0))
  · unfold StdUsable
    unfold spawnHooksCell
    rw [host_envLock, host_dlsym, host_spawnHooks, host_spawnMin, show σ0.tls 0 + 0xC8#64 = BitVec.ofNat 64 0x300000C8 by decide,
      show BitVec.ofNat 64 0x300000C8 + 8#64 = BitVec.ofNat 64 0x300000D0 by decide]
    exact ⟨word 0x9310 4 0 (by decide) (by decide) (by decide), .inl (word 0x9308 8 1 (by decide) (by decide) (by decide)),
      word 0x300000C8 8 0 (by decide) (by decide) (by decide), ⟨1, Nat.le_refl _, word 0x300000D0 1 1 (by decide) (by decide) (by decide)⟩,
      .inl (word 0x9300 8 0 (by decide) (by decide) (by decide))⟩
  · have := (static_at hr).1
    exact mem_some (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  · have := (static_at hr).1
    unfold NoWrap; omega
  · exact gotApart_of fun q hq => by have := (static_at hr).2 q hq; omega
  · rw [statics_eq]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_imp_iff,
      implies_true, List.Pairwise.nil, and_true]
    unfold Apart
    decide
  · have := (static_at hr).2 p hp
    refine ⟨fun h => by have := scrRet h; omega, fun h => by have := heapInvS.own_heap h; omega, fun h => ?_⟩
    rcases h with h | h | h | h
    · have := rgN (A := 0x8800) (n := 16) h (by decide); omega
    · have := rgN (A := 0x8000) (n := 24) h (by decide); omega
    · have := rgN (A := 0x9800) (n := 8) h (by decide); omega
    · have := rgN (A := 0xB020) (n := 8) h (by decide); omega
  · unfold SpawnHooksIndex
    rw [host_hooksIdx]
    obtain ⟨a, b, c⟩ := region 0xB040 16 (by decide)
    exact ⟨a, b, word 0xB048 8 0 (by decide) (by decide) (by decide), fun q hq => img_off (c q hq)⟩
  · refine ⟨?_, ?_, fun i hi h => ?_⟩
    · rw [host_errnoGot]; exact mapped 0xA068 8 (by decide)
    · rw [host_errnoGot]; unfold NoWrap; decide
    · rw [host_errnoGot] at h
      have := scrRet h
      rw [toNat_add_ofNat _ _ (by simp; omega)] at this
      simp at this
      omega
  · rw [host_errnoGot]; unfold Apart; decide

theorem counter_one : WordAt mS.dmem (addrOf threadCounterLabel) 8 1 := by
  rw [host_counter]
  exact word 0x9200 8 1 (by decide) (by decide) (by decide)

/-- **`POOL`'s setup returns with two threads**, with no stop: from `mS`, which meets the contract's precondition, it reaches its return
address with the contract's post for `T = 2`. There `COUNTER` is `2`, the late worker's clauses hold (`PoolLive`, `WorkersFresh`,
`StartApart`), and the runtime owns none of the threads' memory (`WorkerMem`). -/
theorem setup_returns : PoolInitPre (wrt 64) 64 (BitVec.ofNat 64 tlsBase) σ0 2 mS ∧ WordAt mS.dmem (addrOf threadCounterLabel) 8 1 ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf mS ∧ rspOf st.data = rspOf mS + 8#64 ∧
      WordAt st.data.dmem (addrOf threadCounterLabel) 8 2 ∧
      ∃ σ' p wp, (p.toNat % 128 = 0 ∧ At2 (fillσ σ0 heapStart) (alignUp heapStart) mS.dmem σ' p wp st.data.dmem) ∧ PoolPost (wrt 64) 64 0 σ0 2 mS st.data σ' p wp ∧ PoolLive σ' p wp 2 st.data.dmem ∧
        WorkersFresh 64 σ0 σ' p wp 2 σ'.tls 0 mS st.data ∧ StartApart σ' 2 σ'.tls ∧ σ'.tls 1 ≠ 0 ∧
        ∀ q, WorkerMem σ' wp 2 σ'.tls st.data.dmem q → ¬ σ'.own q) ⟨mS, Kraken.label! poolInitLabel⟩ := by
  obtain ⟨_, hp⟩ := host_libc
  refine ⟨setup_pre, counter_one, (pool2_returns hp setup_pre (word 0x8000 8 2 (by decide) (by decide) (by decide)) heapInvS.bump
    (by decide)).mono fun st ⟨h1, h2, ⟨σ', p, wp, ⟨h0, h, hb, ha⟩, h3, h4⟩, h5⟩ => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, pl, wf, ⟨sa, md⟩, -⟩ := id h3
  obtain rfl := WordAt.eq heapInvS.bump hb
  refine ⟨h1, h2, ?_, σ', p, wp, ⟨h0, ha⟩, h3, pl, wf, sa, md 1 (by decide) (by decide), h4⟩
  have := h5 1 (by rw [← host_counter]; exact counter_one)
  rwa [host_counter]

/-- One step of a program that does not fail has a next state. -/
theorem step_state {e : Executable} {st : MachineState} {Q : MachineState → Prop} (h : step1 e st Q) : ∃ st', Q st' := by
  unfold step1 at h
  generalize Executable.step e st .done = E at h
  induction E with
  | done a => exact ⟨a, h⟩
  | @undefined α i ret ih => exact ih (i.from_hash 0) (h _)
  | require_read_access _ _ ih => exact ih () h
  | require_write_access _ _ ih => exact ih () h
  | require_exec_access _ _ ih => exact ih () h
  | _ => exact h.elim

/-- A run that must reach `Q` reaches a state of it. -/
theorem reached {e : Executable} {st : MachineState} {Q : MachineState → Prop} (h : Eventually (step1 e) Q st) : ∃ st', Q st' := by
  induction h with
  | done s hs => exact ⟨s, hs⟩
  | step s Q' hs _ ih =>
    obtain ⟨s', hs'⟩ := step_state hs
    exact ih s' hs'

/-- **The contract's post for two threads holds of a real end**: some memory `m'` that the setup leaves from `mS` meets it, with `COUNTER`
at `2`. -/
theorem setup_end : ∃ (m' : MachineData) (σ' : RtState) (p wp : BitVec 64), WordAt m'.dmem (addrOf threadCounterLabel) 8 2 ∧
    p.toNat % 128 = 0 ∧ PoolPost (wrt 64) 64 0 σ0 2 mS m' σ' p wp ∧ ∀ q, WorkerMem σ' wp 2 σ'.tls m'.dmem q → ¬ σ'.own q := by
  obtain ⟨st, -, -, h1, σ', p, wp, ⟨h0, -⟩, h2, -, -, -, -, h3⟩ := reached setup_returns.2.2
  exact ⟨st.data, σ', p, wp, h1, h0, h2, h3⟩

#guard_axioms setup_returns
#guard_axioms setup_end
#guard_axioms topologyInit_spec
#guard_axioms poolInit_spec

end ProverAsm.Runtime.LibcWitness.SetupRun

end
