module

public import Bridge.ProverAsm.Statement.Keccak.Contracts
public import XmssAsm.Witness.Mem
public import ProverAsm.Runtime.Witness

/-!
# Non-vacuity witness for the contracts of the prover's Keccak entry points

Checks of `formal-statements`' section 3 on `ProverAsm.Statement.Keccak`'s contracts. One entry
memory `mem` holds every table the contracts read at the addresses `labels` gives their labels, the
`memcpy` and `memset` GOT slots, a stack of 64 KiB below `rsp`, a `Direct` and a `Staged` `LeafHasher` with rows
of 8 bytes and a zero state, and zeros elsewhere below 3 MiB. On it, each contract's precondition
holds (`keccakFPre`, `firstNoncePre`, `hashManyPre`, `linearPre`, `leafHashPre` on the `Direct`
hasher, `leafHashPre_staged` on the `Staged` one), for a scratch
stack of `16` bytes where the contract has one: on four rows of 8 bytes for the hashes, a batch of
64 nonces for the search, and two apart sets of 1600 positions for `linear`.

`firstNoncePost_rejects`: `first_nonce`'s postcondition rejects a return that reports a nonce on an
empty range, so it is not met by every final state. The contracts themselves need a host whose code
meets them: that is the machine proofs' witness.
-/

@[expose] public section

namespace ProverAsm.Witness.Keccak

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Keccak XmssAsm.Witness
open ProverAsm.Runtime.Witness (store get?_store get?_store_in get?_store_out wordAt_store_self
  wordAt_store_other)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

/-! ## Labels and lengths -/

/-- The tables' and the callees' addresses, and the GOT slots of `memcpy` (`0x1500`) and `memset`
(`0x1508`). -/
instance (priority := high) labels : Kraken.Labels where
  label? l := some <|
    if l = rcLabel then 0x1000 else if l = ".LCPI202_0" then 0x1100
    else if l = ".LCPI202_1" then 0x1140 else if l = ".LCPI202_2" then 0x1180
    else if l = ".LCPI202_3" then 0x11c0 else if l = ".LCPI203_0" then 0x1200
    else if l = ".LCPI203_1" then 0x1240 else if l = ".LCPI203_2" then 0x1280
    else if l = ".LCPI203_3" then 0x1288 else if l = ".LCPI203_4" then 0x1290
    else if l = (linearTables.getD 0 default).1 then 0x1300
    else if l = (linearTables.getD 1 default).1 then 0x1400
    else if l = gotLabel "memset" then 0x1508 else if l = gotLabel "memcpy" then 0x1500
    else if l = "memset" then 0x9100 else 0x9000

theorem len_wordBytes (w : UInt64) : (wordBytes w).length = 8 := by simp [wordBytes]
theorem len_words (ws : List UInt64) : (wordsBytes ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [wordsBytes, List.flatMap_cons, List.length_append, len_wordBytes] at ih ⊢
    rw [ih, List.length_cons]; omega
theorem len_rc : rcBytes.length = 192 := len_words keccakRC
theorem len_rot8 : rot8Shuffle.length = 32 := by simp [rot8Shuffle]
theorem len_rot56 : rot56Shuffle.length = 32 := by simp [rot56Shuffle]
theorem len_pi : piBytes.length = 200 := by rw [piBytes, len_words]; simp
theorem len_rho : rhoBytes.length = 100 := by
  simp [rhoBytes, keccakRho, List.flatMap_cons, len_wordBytes]
theorem len_got (l : Label) : (Int.toBytes 8 (Kraken.label! l).toBitVec.toInt).length = 8 := Int.toBytes_length _ _

/-! ## The memory -/

/-- The stack's lowest byte: 64 KiB below `rsp`. -/
abbrev rsp : BitVec 64 := 0x70000000#64
abbrev stackLo : BitVec 64 := 0x70000000#64 - 0x10000#64

def z1 : DataMem := store ∅ 0#64 0 0x300000
def z2 : DataMem := store z1 stackLo 0 0x10008
def t1 : DataMem := storeBytes z2 0x1000#64 rcBytes
def t2 : DataMem := storeBytes t1 0x1100#64 (wordsBytes [0, 1, 2, 3])
def t3 : DataMem := storeBytes t2 0x1140#64 rot8Shuffle
def t4 : DataMem := storeBytes t3 0x1180#64 rot56Shuffle
def t5 : DataMem := storeBytes t4 0x11c0#64 (wordsBytes [keccakRC.getD 22 0])
def t6 : DataMem := storeBytes t5 0x1200#64 rot8Shuffle
def t7 : DataMem := storeBytes t6 0x1240#64 rot56Shuffle
def t8 : DataMem := storeBytes t7 0x1280#64 (wordsBytes [0x8000000000000000])
def t9 : DataMem := storeBytes t8 0x1288#64 (wordsBytes [keccakRC.getD 22 0])
def t10 : DataMem := storeBytes t9 0x1290#64 (wordsBytes [keccakRC.getD 23 0])
def t11 : DataMem := storeBytes t10 0x1300#64 piBytes
def t12 : DataMem := storeBytes t11 0x1400#64 rhoBytes
def t13 : DataMem := storeBytes t12 0x1500#64 (Int.toBytes 8 (Kraken.label! "memcpy").toBitVec.toInt)
def t14 : DataMem := storeBytes t13 0x1508#64 (Int.toBytes 8 (Kraken.label! "memset").toBitVec.toInt)
def w1 : DataMem := store t14 0x2008#64 8 8

def w2 : DataMem := store w1 0x2000#64 0 4
def w3 : DataMem := store w2 0x2100#64 1 4
def w4 : DataMem := store w3 0x2108#64 8 8

/-- The entry memory: zeros below 3 MiB and on the stack, the tables, the GOT slots, a `Direct`
`LeafHasher` at `0x2000` (tag `0`, rows of `8` bytes, a zero state at `0x2010`) and a `Staged` one
at `0x2100` (tag `1`, rows of `8` bytes, an image of `16` bytes, a zero state at `0x2118`). -/
def mem : DataMem := store w4 0x2110#64 16 8

/-! ## Reading it back -/

theorem isSome_foldl {α : Type} {p : BitVec 64} (f : DataMem → α → DataMem)
    (hf : ∀ d x, (d.get? p).isSome → ((f d x).get? p).isSome) :
    ∀ (L : List α) (d : DataMem), (d.get? p).isSome → ((L.foldl f d).get? p).isSome
  | [], _, h => h
  | x :: L, d, h => isSome_foldl f hf L (f d x) (hf d x h)

theorem isSome_insert {d : DataMem} {p q : BitVec 64} {b : UInt8} (h : (d.get? p).isSome) :
    ((d.insert q b).get? p).isSome := by
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, ← Std.ExtHashMap.get?_eq_getElem?]
  split <;> simp_all

theorem isSome_storeBytes {d : DataMem} {p base : BitVec 64} {bs : List UInt8}
    (h : (d.get? p).isSome) : ((storeBytes d base bs).get? p).isSome := by
  unfold storeBytes
  exact isSome_foldl _ (fun d x h ↦ by obtain ⟨b, i⟩ := x; exact isSome_insert h) _ _ h

theorem isSome_store {d : DataMem} {p a : BitVec 64} {v n : Nat} (hn : n ≤ 2 ^ 64)
    (h : (d.get? p).isSome) : ((store d a v n).get? p).isSome := by
  rw [get?_store _ _ _ _ _ hn]
  split
  · rfl
  · exact h

/-- Every byte below 3 MiB and of the stack is data memory. -/
theorem mem_isSome {p : BitVec 64} (h : p.toNat < 0x300000 ∨ (p - stackLo).toNat < 0x10008) :
    (mem.get? p).isSome := by
  unfold mem w4 w3 w2 w1
  iterate 5 refine isSome_store (by decide) ?_
  unfold t14 t13 t12 t11 t10 t9 t8 t7 t6 t5 t4 t3 t2 t1
  iterate 14 refine isSome_storeBytes ?_
  unfold z2
  rcases h with h | h
  · refine isSome_store (by decide) ?_
    unfold z1
    rw [get?_store_in (by decide) (by simpa using h)]; rfl
  · rw [get?_store_in (by decide) h]; rfl

theorem holdsAt_store_other {d : DataMem} {a b : BitVec 64} {bs : List UInt8} {v m : Nat}
    (hm : m ≤ 2 ^ 64) (h : HoldsAt d a bs)
    (hab : ∀ i < bs.length, ¬ (a + BitVec.ofNat 64 i - b).toNat < m) : HoldsAt (store d b v m) a bs :=
  fun i hi ↦ by rw [get?_store_out hm (hab i hi)]; exact h i hi

/-- A table below `0x2000` stored at `a` is still there after the hashers' words from `0x2000`. -/
theorem holdsAt_low {a : BitVec 64} {bs : List UInt8} (hlen : a.toNat + bs.length ≤ 0x2000)
    (h : HoldsAt t14 a bs) : HoldsAt mem a bs := by
  unfold mem w4 w3 w2 w1
  iterate 5 refine holdsAt_store_other (by decide) ?_ (fun i hi ↦ by bv_omega)
  exact h

/-- Closes a numeric side condition on the tables' lengths and addresses. -/
macro "lens" : tactic => `(tactic| (simp [len_rc, len_rot8, len_rot56, len_words, len_pi, len_rho, len_got, Int.toBytes_length] <;> omega))

/-- Reads the table stored `k` stores before the last back through the stores after it. -/
macro "table" k:num : tactic => `(tactic| (
  apply holdsAt_low (by lens)
  unfold t14 t13 t12 t11 t10 t9 t8 t7 t6 t5 t4 t3 t2 t1
  iterate $k refine holdsAt_storeBytes_other ?_ (by lens) (by lens) (by lens)
  exact holdsAt_storeBytes _ _ _ (by lens)))

theorem holds_rc : HoldsAt mem 0x1000#64 rcBytes := by table 13
theorem holds_c20 : HoldsAt mem 0x1100#64 (wordsBytes [0, 1, 2, 3]) := by table 12
theorem holds_c21 : HoldsAt mem 0x1140#64 rot8Shuffle := by table 11
theorem holds_c22 : HoldsAt mem 0x1180#64 rot56Shuffle := by table 10
theorem holds_c23 : HoldsAt mem 0x11c0#64 (wordsBytes [keccakRC.getD 22 0]) := by table 9
theorem holds_c30 : HoldsAt mem 0x1200#64 rot8Shuffle := by table 8
theorem holds_c31 : HoldsAt mem 0x1240#64 rot56Shuffle := by table 7
theorem holds_c32 : HoldsAt mem 0x1280#64 (wordsBytes [0x8000000000000000]) := by table 6
theorem holds_c33 : HoldsAt mem 0x1288#64 (wordsBytes [keccakRC.getD 22 0]) := by table 5
theorem holds_c34 : HoldsAt mem 0x1290#64 (wordsBytes [keccakRC.getD 23 0]) := by table 4
theorem holds_pi : HoldsAt mem 0x1300#64 piBytes := by table 3
theorem holds_rho : HoldsAt mem 0x1400#64 rhoBytes := by table 2
theorem holds_gotcpy : HoldsAt mem 0x1500#64 (Int.toBytes 8 (Kraken.label! "memcpy").toBitVec.toInt) := by table 1
theorem holds_gotset : HoldsAt mem 0x1508#64 (Int.toBytes 8 (Kraken.label! "memset").toBitVec.toInt) := by table 0

/-- One of the tables. -/
macro "holds" : tactic => `(tactic| first | exact holds_rc | exact holds_c20 | exact holds_c21 | exact holds_c22 | exact holds_c23 | exact holds_c30 | exact holds_c31 | exact holds_c32 | exact holds_c33 | exact holds_c34 | exact holds_pi | exact holds_rho | exact holds_gotcpy | exact holds_gotset)

set_option linter.unusedSimpArgs false

theorem lab_rc : (Kraken.label! rcLabel).toBitVec = 0x1000#64 := by
  first | (simp [labels, rcLabel, linearTables]; done) | decide
theorem lab_c20 : (Kraken.label! ".LCPI202_0").toBitVec = 0x1100#64 := by
  first | (simp [labels, rcLabel, linearTables]; done) | decide
theorem lab_c21 : (Kraken.label! ".LCPI202_1").toBitVec = 0x1140#64 := by
  first | (simp [labels, rcLabel, linearTables]; done) | decide
theorem lab_c22 : (Kraken.label! ".LCPI202_2").toBitVec = 0x1180#64 := by
  first | (simp [labels, rcLabel, linearTables]; done) | decide
theorem lab_c23 : (Kraken.label! ".LCPI202_3").toBitVec = 0x11c0#64 := by
  first | (simp [labels, rcLabel, linearTables]; done) | decide
theorem lab_c30 : (Kraken.label! ".LCPI203_0").toBitVec = 0x1200#64 := by
  first | (simp [labels, rcLabel, linearTables]; done) | decide
theorem lab_c31 : (Kraken.label! ".LCPI203_1").toBitVec = 0x1240#64 := by
  first | (simp [labels, rcLabel, linearTables]; done) | decide
theorem lab_c32 : (Kraken.label! ".LCPI203_2").toBitVec = 0x1280#64 := by
  first | (simp [labels, rcLabel, linearTables]; done) | decide
theorem lab_c33 : (Kraken.label! ".LCPI203_3").toBitVec = 0x1288#64 := by
  first | (simp [labels, rcLabel, linearTables]; done) | decide
theorem lab_c34 : (Kraken.label! ".LCPI203_4").toBitVec = 0x1290#64 := by
  first | (simp [labels, rcLabel, linearTables]; done) | decide
theorem lab_pi : (Kraken.label! ".Lanon.1c3fde9392cb6b7d548c96c127253740.37").toBitVec = 0x1300#64 := by
  first | (simp [labels, rcLabel, linearTables]; done) | decide
theorem lab_rho : (Kraken.label! ".Lanon.1c3fde9392cb6b7d548c96c127253740.38").toBitVec = 0x1400#64 := by
  first | (simp [labels, rcLabel, linearTables]; done) | decide

/-- The tables' addresses. -/
macro "labs" : tactic => `(tactic| simp only [lab_rc, lab_c20, lab_c21, lab_c22, lab_c23, lab_c30, lab_c31, lab_c32, lab_c33, lab_c34, lab_pi, lab_rho, linearTables, List.getD_cons_zero, List.getD_cons_succ] at *)

theorem got_memset : gotAddr "memset" = 0x1508#64 := rfl
theorem got_memcpy : gotAddr "memcpy" = 0x1500#64 := rfl

/-! ## Entry states -/

/-- An entry state: the memory, RSP at `rsp`, and the argument registers. -/
def entry (rdi rsi rdx rcx r8 r9 : UInt64) : MachineData where
  regs := { rsp := 0x70000000, rdi := rdi, rsi := rsi, rdx := rdx, rcx := rcx, r8 := r8, r9 := r9 }
  dmem := mem

theorem rdi_entry (rdi rsi rdx rcx r8 r9 : UInt64) : reg (entry rdi rsi rdx rcx r8 r9) .rdi = rdi.toBitVec := rfl
theorem rsi_entry (rdi rsi rdx rcx r8 r9 : UInt64) : reg (entry rdi rsi rdx rcx r8 r9) .rsi = rsi.toBitVec := rfl

theorem rsp_entry (rdi rsi rdx rcx r8 r9 : UInt64) : rspOf (entry rdi rsi rdx rcx r8 r9) = rsp := rfl

theorem stackOk_entry (rdi rsi rdx rcx r8 r9 : UInt64) {n : Nat} (hn : n ≤ 0x10000) :
    StackOk (entry rdi rsi rdx rcx r8 r9) n := by
  refine ⟨by rw [rsp_entry]; change n ≤ 0x70000000; omega, by rw [rsp_entry]; decide,
    fun i hi ↦ mem_isSome (.inr ?_)⟩
  rw [rsp_entry]; bv_omega

/-- A buffer below 3 MiB is a buffer of every entry state with at most 64 KiB of stack. -/
theorem bufAt_entry (rdi rsi rdx rcx r8 r9 : UInt64) {n : Nat} (hn : n ≤ 0x10000) {a : BitVec 64}
    {len : Nat} (h : a.toNat + len ≤ 0x300000) : BufAt (entry rdi rsi rdx rcx r8 r9) n a len := by
  refine ⟨fun i hi ↦ mem_isSome (.inl (by bv_omega)), by unfold NoWrap; omega, ?_⟩
  unfold Apart stackOf; rw [rsp_entry]; left; bv_omega

theorem tableAt_entry (rdi rsi rdx rcx r8 r9 : UInt64) {n : Nat} (hn : n ≤ 0x10000)
    {t : Label × List UInt8} (h : HoldsAt mem (Kraken.label! t.1).toBitVec t.2)
    (hlen : (Kraken.label! t.1).toBitVec.toNat + t.2.length ≤ 0x300000)
    (halign : (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0) :
    TableAt (entry rdi rsi rdx rcx r8 r9) n t :=
  ⟨⟨h, halign⟩, bufAt_entry rdi rsi rdx rcx r8 r9 hn hlen⟩

/-- `hash_many_from_state_uninit`'s tables are in the memory. -/
theorem hashManyTables_at : ∀ t ∈ hashManyTables, HoldsAt mem (Kraken.label! t.1).toBitVec t.2 ∧
    (Kraken.label! t.1).toBitVec.toNat + t.2.length ≤ 0x2000 ∧
    (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0 := by
  intro t ht
  simp only [hashManyTables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (labs; refine ⟨by holds, by lens, by decide⟩)

/-! ## The preconditions hold -/

/-- **`keccak_f`'s precondition holds**, on the state at `0x2010`. -/
theorem keccakFPre : KeccakFPre (entry 0x2010 0 0 0 0 0) := by
  have hrc : HoldsAt mem (Kraken.label! rcLabel).toBitVec rcBytes := by labs; holds
  refine ⟨rfl, stackOk_entry _ _ _ _ _ _ (by decide), fun t ht ↦ ?_,
    bufAt_entry _ _ _ _ _ _ (by decide) (by decide), fun t ht ↦ ?_⟩ <;>
    simp only [keccakFTables, List.mem_singleton] at ht <;> subst ht
  · exact tableAt_entry _ _ _ _ _ _ (by decide) hrc (by labs; lens) (by labs; decide)
  · unfold Apart; labs; simp only [rdi_entry]; lens

/-- **`first_nonce`'s precondition holds**, on the template at `0x2010` and the nonces `0..64`. -/
theorem firstNoncePre : FirstNoncePre (entry 0x2010 0 0 64 0xf 0) := by
  refine ⟨rfl, stackOk_entry _ _ _ _ _ _ (by decide), fun t ht ↦ ?_,
    bufAt_entry _ _ _ _ _ _ (by decide) (by decide), by decide⟩
  simp only [firstNonceTables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    refine tableAt_entry _ _ _ _ _ _ (by decide) (by labs; holds) (by labs; lens) (by labs; decide)

/-- The GOT slots hold their labels and are apart from the stack and from `out`. -/
theorem gotAt_entry (rdi rsi rdx rcx r8 r9 : UInt64) {n : Nat} (hn : n ≤ 0x10000) {out : BitVec 64}
    {len : Nat} (hout : 0x2000 ≤ out.toNat) :
    GotAt (entry rdi rsi rdx rcx r8 r9) n [(out, len)] ["memset", "memcpy"] := by
  refine ⟨fun l hl ↦ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    refine ⟨?_, ?_, ?_, fun a ha ↦ ?_⟩
    · rcases hl with rfl | rfl
      · rw [got_memset]; exact holds_gotset
      · rw [got_memcpy]; exact holds_gotcpy
    · rcases hl with rfl | rfl <;> (simp only [got_memset, got_memcpy]; unfold NoWrap; decide)
    · unfold Apart; rw [rsp_entry]; rcases hl with rfl | rfl <;> (simp only [got_memset, got_memcpy]; bv_omega)
    · simp only [List.mem_singleton] at ha
      subst ha
      unfold Apart; left
      rcases hl with rfl | rfl <;> (simp only [got_memset, got_memcpy]; bv_omega)
  · refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h ↦ nomatch h) List.Pairwise.nil)
    intro l' hl'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    subst hl'
    rw [got_memset, got_memcpy]; unfold Apart; decide

/-- `out` written apart from `hash_many_from_state_uninit`'s tables. -/
theorem apartTables {out : BitVec 64} {len : Nat} (h : 0x2000 ≤ out.toNat) :
    ApartTables out len hashManyTables := fun t ht ↦ by
  unfold Apart; right
  have := (hashManyTables_at t ht).2.1
  omega

/-- **`hash_many_from_state_uninit`'s precondition holds**, on four inputs of 8 bytes at `0x3000`,
the state at `0x2010` and four digests at `0x4000`. -/
theorem hashManyPre : HashManyPre 16 (entry 0x3000 32 8 0x2010 0x4000 128) := by
  refine ⟨rfl, stackOk_entry _ _ _ _ _ _ (by decide), fun t ht ↦ ?_, by decide, by decide, by decide,
    bufAt_entry _ _ _ _ _ _ (by decide) (by decide), bufAt_entry _ _ _ _ _ _ (by decide) (by decide),
    bufAt_entry _ _ _ _ _ _ (by decide) (by decide), by unfold Apart; decide,
    by unfold Apart; decide, apartTables (by decide),
    (gotAt_entry _ _ _ _ _ _ (by decide) (by decide)).symbols (by decide)⟩
  have := hashManyTables_at t ht
  exact tableAt_entry _ _ _ _ _ _ (by decide) this.1 (by omega) this.2.2

/-- **`linear`'s precondition holds**, on two apart sets of 1600 positions at `0x100000` and
`0x200000`. -/
theorem linearPre : LinearPre (entry 0x100000 0x200000 0 0 0 0) := by
  refine ⟨rfl, stackOk_entry _ _ _ _ _ _ (by decide), fun t ht ↦ ?_,
    bufAt_entry _ _ _ _ _ _ (by decide) (by decide), bufAt_entry _ _ _ _ _ _ (by decide) (by decide),
    by unfold Apart positionsBytes; decide, fun t ht ↦ ?_⟩
  all_goals simp only [linearTables, List.mem_cons, List.not_mem_nil, or_false] at ht
  · rcases ht with rfl | rfl <;>
      refine tableAt_entry _ _ _ _ _ _ (by decide) (by labs; holds) (by labs; lens) (by labs; decide)
  · rcases ht with rfl | rfl <;> (unfold Apart positionsBytes; labs; simp only [rsi_entry]; lens)

/-- The `LeafHasher` at `0x2000`: `Direct`, rows of 8 bytes. -/
theorem leafHasherAt : LeafHasherAt mem 0x2000#64 false 8 0 := by
  refine ⟨?_, ?_, fun h ↦ nomatch h⟩
  · unfold mem w4 w3 w2
    word_at
  · rw [show 0x2000#64 + 8#64 = 0x2008#64 by decide]
    unfold mem w4 w3 w2 w1
    word_at

/-- **`LeafHasher::hash`'s precondition holds**, on that hasher, four rows of 8 bytes at `0x3000`
and four digests at `0x4000`. -/
theorem leafHashPre : LeafHashPre 16 (entry 0x2000 0x3000 32 0x4000 4 0) := by
  refine ⟨rfl, stackOk_entry _ _ _ _ _ _ (by decide), fun t ht ↦ ?_,
    ⟨false, 8, 0, leafHasherAt, (fun h ↦ nomatch h), by decide⟩, by decide, by decide,
    bufAt_entry _ _ _ _ _ _ (by decide) (by decide), bufAt_entry _ _ _ _ _ _ (by decide) (by decide),
    bufAt_entry _ _ _ _ _ _ (by decide) (by decide), by unfold Apart; decide,
    by unfold Apart; decide, apartTables (by decide),
    gotAt_entry _ _ _ _ _ _ (by decide) (by decide)⟩
  have := hashManyTables_at t ht
  exact tableAt_entry _ _ _ _ _ _ (by decide) this.1 (by omega) this.2.2

/-- The `LeafHasher` at `0x2100`: `Staged`, rows of 8 bytes, an image of 16 bytes. -/
theorem leafHasherAt_staged : LeafHasherAt mem 0x2100#64 true 8 16 := by
  refine ⟨?_, ?_, fun _ ↦ ?_⟩
  · unfold mem w4 w3
    word_at
  · rw [show 0x2100#64 + 8#64 = 0x2108#64 by decide]
    unfold mem w4
    word_at
  · rw [show 0x2100#64 + 16#64 = 0x2110#64 by decide]
    unfold mem
    word_at

/-- **`LeafHasher::hash`'s precondition holds on a `Staged` hasher**, the one at `0x2100`, four rows
of 8 bytes at `0x3000` and four digests at `0x4000`: its bound on `STAGE_TILE_BYTES * row_bytes`
holds with the others. -/
theorem leafHashPre_staged : LeafHashPre 16 (entry 0x2100 0x3000 32 0x4000 4 0) := by
  refine ⟨rfl, stackOk_entry _ _ _ _ _ _ (by decide), fun t ht ↦ ?_,
    ⟨true, 8, 16, leafHasherAt_staged, fun _ ↦ by decide, by decide⟩, by decide, by decide,
    bufAt_entry _ _ _ _ _ _ (by decide) (by decide), bufAt_entry _ _ _ _ _ _ (by decide) (by decide),
    bufAt_entry _ _ _ _ _ _ (by decide) (by decide), by unfold Apart; decide,
    by unfold Apart; decide, apartTables (by decide),
    gotAt_entry _ _ _ _ _ _ (by decide) (by decide)⟩
  have := hashManyTables_at t ht
  exact tableAt_entry _ _ _ _ _ _ (by decide) this.1 (by omega) this.2.2

/-! ## A postcondition rejects -/

/-- On an empty range of nonces, `firstPassing` finds none. -/
theorem firstPassing_empty (template : KeccakState) (pos : Nat) (s mask : UInt64) :
    firstPassing template pos s s mask = none := by
  simp [firstPassing]

/-- `first_nonce` from the template at `0x2010` on the empty range `0..0`. -/
def emptyRange : MachineData := entry 0x2010 0 0 0 0xf 0

/-- **`first_nonce`'s postcondition rejects a return that reports a nonce on an empty range.** -/
theorem firstNoncePost_rejects :
    ¬ FirstNoncePost emptyRange { emptyRange with regs := { emptyRange.regs with rax := 1 } } := by
  intro hp
  have h := hp.1
  rw [show UInt64.ofBitVec (reg emptyRange .rcx) = UInt64.ofBitVec (reg emptyRange .rdx) from rfl,
    firstPassing_empty] at h
  exact absurd h (by decide)

end ProverAsm.Witness.Keccak

end
