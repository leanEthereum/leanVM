module

public import Bridge.ProverAsm.Statement.TranscriptTier.Grind
public import Elf.X64.Sym.Cfg.Call2
public import Native.Keccak.Lanes
public import NativeRustcX64.Hasher.Bytes
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Tactic.FinCases

/-!
# The grind closure's call: its memory

A call of the grind closure (`Call`): the contract's parameters, an entry state that meets
`GrindClaimPre`, and `ClaimFree`, the clause the base statement lacks (the direction flag clear, as
`first_nonce` needs; the closure's stack, its return address too, apart from what it reads, as
`first_nonce`'s template and the cut framework need).

While the closure runs, memory differs from the entry's only on its scratch stack (`Call.Mem`)
until it takes the hit into `best`; then everything it reads is as at the entry (`Call.envAt`,
`Call.bestAt`, `Call.tablesAt`). The words the cuts load are those words (`load8`, `load1`).
-/

namespace ProverAsm.Transcript.X64Tier.GrindClaim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Keccak
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **The clause `GrindClaimPre` lacks**: the direction flag clear (`first_nonce`'s precondition
asks it) and the call's stack, the return address included, apart from each region the closure
reads (`first_nonce`'s frame must not hold the template; the pool's `ClaimPre` in
`prover-fv/a` asks the scratch part). -/
def ClaimFree [Kraken.Labels] (e : GrindEnv) (m : MachineData) : Prop :=
  m.df = false ∧ ∀ r ∈ e.reads (reg m .rdi),
    Apart r.1 r.2 (stackRegion m grindClaimStack).1 (stackRegion m grindClaimStack).2

/-- A call of the closure: the contract's parameters and an entry that meets its precondition. -/
structure Call [Kraken.Labels] where
  e : GrindEnv
  tmpl : KeccakState
  pos : Nat
  bits : Nat
  w : Nat
  b : Nat
  start : Nat
  stop : Nat
  m0 : MachineData
  pre : GrindClaimPre e tmpl pos bits w b start stop m0
  free : ClaimFree e m0

namespace Call

variable [Kraken.Labels] (c : Call)

/-- The environment's address. -/
abbrev data : BitVec 64 := reg c.m0 .rdi

/-- The base of the call's stack. -/
abbrev stk : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 grindClaimStack

/-- Task `i` hits: its batch `w + i` holds a passing nonce. -/
def pred (i : Nat) : Bool := batchHits c.tmpl c.pos (grindMask c.bits) (c.w + i)

/-- What `best` holds at the return. -/
def target : Nat := findScan c.pred (List.range' c.start (c.stop - c.start)) c.b

/-- Memory as at the entry but on the scratch stack. -/
def Mem (d : MachineData) : Prop := SameOutside c.m0.dmem d.dmem (scratch c.m0 grindClaimStack)

theorem mem_refl : c.Mem c.m0 := SameOutside.refl _ _

theorem stk_toNat : c.stk.toNat + grindClaimStack = (rspOf c.m0).toNat := by
  have h2 := c.pre.2.2.1.1
  show (rspOf c.m0 - BitVec.ofNat 64 grindClaimStack).toNat + _ = _
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (rspOf c.m0).isLt
  have hg : grindClaimStack = 2744 := rfl
  omega

theorem stk_nw : c.stk.toNat + (grindClaimStack + 8) ≤ 2 ^ 64 := by
  have := c.pre.2.2.1.2.1
  have := c.stk_toNat
  omega

/-- The regions the closure reads: apart from the stack, not wrapping, apart from `best`. -/
theorem reads_ok {r : BitVec 64 × Nat} (hr : r ∈ c.e.reads c.data) :
    Apart r.1 r.2 c.stk (grindClaimStack + 8) ∧ NoWrap r.1 r.2 ∧ Apart c.e.best 8 r.1 r.2 := by
  have hd := c.pre.2.2.2.2.2.2.2.2.2 r (List.mem_cons_of_mem _ (List.mem_append_right _ hr))
  obtain ⟨hnw, hp⟩ := hd
  refine ⟨c.free.2 r hr, hnw r (by simp), ?_⟩
  simpa using hp

/-- `best`: apart from the stack, not wrapping. -/
theorem best_ok : Apart c.e.best 8 c.stk (grindClaimStack + 8) ∧ NoWrap c.e.best 8 := by
  have hd := c.pre.2.2.2.2.2.2.2.2.2 _ (List.mem_cons_self ..)
  obtain ⟨hnw, hp⟩ := hd
  refine ⟨by simpa [stackRegion] using hp, hnw (c.e.best, 8) (by simp)⟩

/-- A byte of a region apart from the stack is no byte of the scratch stack. -/
theorem notScr {a : BitVec 64} {n : Nat} (hap : Apart a n c.stk (grindClaimStack + 8))
    (hnw : NoWrap a n) {i : Nat} (hi : i < n) :
    ¬scratch c.m0 grindClaimStack (a + BitVec.ofNat 64 i) := by
  have := c.stk_nw
  unfold scratch InRange
  unfold Apart NoWrap at *
  rw [BitVec.toNat_sub, toNat_add_ofNat a i (by omega)]
  show ¬(2 ^ 64 - c.stk.toNat + (a.toNat + i)) % 2 ^ 64 < _
  omega

/-- A word of a region apart from the stack, kept. -/
theorem keepWord {a : BitVec 64} {n : Nat} (hap : Apart a n c.stk (grindClaimStack + 8))
    (hnw : NoWrap a n) {d : MachineData} (hd : c.Mem d) {o len v : Nat}
    (h : WordAt c.m0.dmem (a + BitVec.ofNat 64 o) len v) (hle : o + len ≤ n) :
    WordAt d.dmem (a + BitVec.ofNat 64 o) len v := by
  have hR : ∀ i < len, ¬scratch c.m0 grindClaimStack (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun i hi => by rw [addr_add]; exact c.notScr hap hnw (by omega)
  refine ⟨fun i hi => by rw [hd _ (hR i hi)]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi => by rw [hd _ (hR i (List.mem_range.mp hi))]

/-- A word at the start of a region apart from the stack, kept. -/
theorem keepWord0 {a : BitVec 64} {n : Nat} (hap : Apart a n c.stk (grindClaimStack + 8))
    (hnw : NoWrap a n) {d : MachineData} (hd : c.Mem d) {len v : Nat}
    (h : WordAt c.m0.dmem a len v) (hle : len ≤ n) : WordAt d.dmem a len v := by
  have := c.keepWord hap hnw hd (o := 0)
    (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h) (by omega)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- Bytes of a region apart from the stack, kept. -/
theorem keepBytes {a : BitVec 64} {bs : List UInt8}
    (hap : Apart a bs.length c.stk (grindClaimStack + 8)) (hnw : NoWrap a bs.length)
    {d : MachineData} (hd : c.Mem d) (h : BytesAt c.m0.dmem a bs) : BytesAt d.dmem a bs :=
  fun i hi => (hd _ (c.notScr hap hnw hi)).trans (h i hi)

/-- **What the closure reads**, as at the entry. -/
theorem envAt {d : MachineData} (hd : c.Mem d) :
    GrindEnvAt d.dmem c.data c.e c.tmpl c.pos c.bits c.w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := c.pre.2.2.2.2.1
  have r0 := c.reads_ok (r := (c.data, 16)) (by simp [GrindEnv.reads])
  have r1 := c.reads_ok (r := (c.e.ctx, 16)) (by simp [GrindEnv.reads])
  have r2 := c.reads_ok (r := (c.e.inner, 24)) (by simp [GrindEnv.reads])
  have r3 := c.reads_ok (r := (c.e.window, 8)) (by simp [GrindEnv.reads])
  have r4 := c.reads_ok (r := (c.e.template, 200)) (by simp [GrindEnv.reads])
  have r5 := c.reads_ok (r := (c.e.lane, 8)) (by simp [GrindEnv.reads])
  have r6 := c.reads_ok (r := (c.e.bits, 1)) (by simp [GrindEnv.reads])
  refine ⟨c.keepWord0 r0.1 r0.2.1 hd h1 (by omega), c.keepWord r0.1 r0.2.1 hd h2 (by omega),
    c.keepWord0 r1.1 r1.2.1 hd h3 (by omega), c.keepWord r1.1 r1.2.1 hd h4 (by omega),
    c.keepWord0 r3.1 r3.2.1 hd h5 (by omega),
    c.keepWord0 r2.1 r2.2.1 hd h6 (by omega), c.keepWord r2.1 r2.2.1 hd h7 (by omega),
    c.keepWord r2.1 r2.2.1 hd h8 (by omega), ?_,
    c.keepWord0 r5.1 r5.2.1 hd h10 (by omega), c.keepWord0 r6.1 r6.2.1 hd h11 (by omega)⟩
  have hl : (lanesBytes c.tmpl).length = 200 := by
    simp [lanesBytes, wordBytes]
  exact c.keepBytes (hl ▸ r4.1) (hl ▸ r4.2.1) hd h9

/-- **`best`**, as at the entry. -/
theorem bestAt {d : MachineData} (hd : c.Mem d) : WordAt d.dmem c.e.best 8 c.b :=
  c.keepWord0 c.best_ok.1 c.best_ok.2 hd c.pre.2.2.2.2.2.1 (le_refl _)

end Call

/-! ## Loads -/

/-- `Nat.ofBytes` of `n` bytes is their little-endian sum. -/
theorem ofBytes_range (f : Nat → UInt8) : ∀ n,
    Nat.ofBytes ((List.range n).map f) = ((List.range n).map fun i => (f i).toNat * 256 ^ i).sum
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map,
      List.sum_cons]
    show Nat.ofBytes ((List.range n).map (f ∘ Nat.succ)) * 256 + (f 0).toNat = _
    rw [ofBytes_range (f ∘ Nat.succ) n, Nat.pow_zero, Nat.mul_one, Nat.add_comm, Nat.add_left_cancel_iff,
      ← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, Nat.pow_succ]
    ring

/-- A word the environment loads: the word of its 8 bytes. -/
theorem load_toNat_wordOf [Kraken.Labels] (env : Env) (r off : Nat) :
    (env.load r off 8).toNat = wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) 8 := by
  unfold Env.load wordOf
  rw [ofBytes_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat, ofBytes_range]
  have hlt : ((List.range 8).map fun i =>
      ((env.mem0.get? (env.base r + BitVec.ofNat 64 (off + i))).getD 0).toNat * 256 ^ i).sum < 2 ^ 64 := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
    have := fun i => ((env.mem0.get? (env.base r + BitVec.ofNat 64 (off + i))).getD 0).toNat_lt
    have h0 := this 0; have h1 := this 1; have h2 := this 2; have h3 := this 3
    have h4 := this 4; have h5 := this 5; have h6 := this 6; have h7 := this 7
    omega
  rw [Nat.mod_eq_of_lt hlt]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [addr_add]

/-- **A word in memory, as the environment loads it.** -/
theorem load8 [Kraken.Labels] {env : Env} {r off v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) 8 v) :
    env.load r off 8 = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  rw [load_toNat_wordOf, h.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  rw [← h.2, ← load_toNat_wordOf]
  exact BitVec.isLt _

/-- **A byte in memory, as the environment loads it.** -/
theorem load1 [Kraken.Labels] {env : Env} {r v : Nat} (h : WordAt env.mem0 (env.base r) 1 v) :
    env.load r 0 1 = BitVec.ofNat 64 v := by
  obtain ⟨-, h⟩ := h
  unfold wordOf at h
  unfold Env.load
  rw [ofBytes_natCast, BitVec.ofInt_natCast, ← h]
  simp [Nat.ofBytes]

/-- A word of 8 bytes is below `2^64`. -/
theorem wordAt_lt [Kraken.Labels] {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) :
    v < 2 ^ 64 := by
  let env : Env := Env.ofMachine ({ dmem := d } : MachineData) [(a, 8)]
  have := load_toNat_wordOf env 0 0
  rw [show env.base 0 = a from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  rw [← h.2, show wordOf d a 8 = wordOf env.mem0 a 8 from rfl, ← this]
  exact BitVec.isLt _

/-- **The word of the bytes of a value** is the value. -/
theorem wordAt_of_bytes [Kraken.Labels] {d : DataMem} {a w : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf w i)) : WordAt d a 8 w.toNat := by
  refine ⟨fun i hi => by rw [h i hi]; rfl, ?_⟩
  let env : Env := Env.ofMachine ({ dmem := d } : MachineData) [(a, 8)]
  have hb : env.base 0 = a := rfl
  have := load_toNat_wordOf env 0 0
  rw [hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  show wordOf env.mem0 a 8 = _
  rw [← this]
  unfold Env.load
  congr 1
  rw [← NativeRustcX64.Hasher.ofInt_ofBytes_byteOf w]
  congr 2
  apply List.map_congr_left
  intro i hi
  rw [hb, Nat.zero_add]
  show (d.get? (a + BitVec.ofNat 64 i)).getD 0 = _
  rw [h i (List.mem_range.mp hi)]
  rfl

/-! ## The template's lanes -/

theorem lanesOf_lanesBytes (t : KeccakState) : lanesOf (lanesBytes t) = t := by
  apply Vector.ext
  intro i hi
  simp only [lanesOf, Vector.getElem_ofFn]
  rw [show lanesBytes t = Native.Keccak.wordsBytes t.toList from rfl,
    Native.Keccak.Proof.littleEndianLane_wordsBytes]
  simp [List.getD_eq_getElem?_getD, hi]

end

end ProverAsm.Transcript.X64Tier.GrindClaim
