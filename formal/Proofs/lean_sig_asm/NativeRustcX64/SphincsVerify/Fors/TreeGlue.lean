module

public import NativeRustcX64.SphincsVerify.Calls
public import NativeRustcX64.SphincsVerify.Bswap
public import NativeRustcX64.InlineTh.Final
public import NativeRustcX64.Hasher.Bytes
public import Bridge.NativeRustcX64.Code.Sphincs.SphincsVerify

/-!
# Glue for one FORS tree (x86-64)

Bytes in the frame (`BytesAt.append`, `BytesAt.cat`, `BytesAt.slice`); the bytes a block's writes
leave (`covers`, `bytesAt_write_load`, `bytesAt_write_val`, `frame_write_word`); loaded and stored
words (`load_word`, `bytes_bswap_load32`); registers after a block (`regIs_ptr`, `regIs_lit`,
`regIs_reg`, `RegIs.of_saved`); a block of the function run from its directive (`blk`) and the
exits' pcs (`pc_cond`, `pc_at`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Fors.Tree

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash

public section

/-! ## `BytesAt` -/

theorem addr_add_add (a : BitVec 64) (o i : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem BytesAt.append {d : DataMem} {a : BitVec 64} {bs cs : List UInt8} (h₁ : BytesAt d a bs)
    (h₂ : BytesAt d (a + BitVec.ofNat 64 bs.length) cs) : BytesAt d a (bs ++ cs) := by
  intro i hi
  by_cases h : i < bs.length
  · rw [List.getElem_append_left h]
    exact h₁ i h
  · rw [List.getElem_append_right (by omega)]
    have := h₂ (i - bs.length) (by simp at hi; omega)
    rwa [addr_add_add, show bs.length + (i - bs.length) = i by omega] at this

theorem BytesAt.slice {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (o n : Nat) : BytesAt d (a + BitVec.ofNat 64 o) ((bs.drop o).take n) := by
  intro i hi
  simp only [List.length_take, List.length_drop] at hi
  rw [addr_add_add, h (o + i) (by omega)]
  simp

theorem BytesAt.left {d : DataMem} {a : BitVec 64} {bs cs : List UInt8}
    (h : BytesAt d a (bs ++ cs)) : BytesAt d a bs := fun i hi ↦ by
  rw [h i (by simp; omega), List.getElem_append_left hi]

theorem take_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (n : Nat) : BytesAt d a (bs.take n) :=
  BytesAt.left (cs := bs.drop n) (by rwa [List.take_append_drop])

theorem bytesAt_add_zero {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    BytesAt d (a + BitVec.ofNat 64 0) bs := by
  simpa using h

/-- **Bytes side by side** in the frame. -/
theorem BytesAt.cat {r : Run} {d : DataMem} {o o' : Nat} {a b : List UInt8}
    (h1 : BytesAt d (r.off o) a) (h2 : BytesAt d (r.off o') b) (ho : o' = o + a.length) :
    BytesAt d (r.off o) (a ++ b) :=
  BytesAt.append h1 (by rw [Run.off_add, ← ho]; exact h2)

/-- The bytes `bytesOf` reads where `BytesAt` holds. -/
theorem bytesAt_of_mapped {d : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n) :
    BytesAt d a (bytesOf d a n) :=
  Hasher.bytesAt_bytesOf h

/-! ## Writes -/

/-- The newest write covering each of the `n` bytes at `o` in region `r` is `v`'s, from its byte
0 (decided on a literal state). -/
@[expose] def covers (ws : List Write) (r o n : Nat) (v : Sym) : Bool :=
  (List.range n).all fun i ↦ findWrite r (o + i) ws == some (v, i)

theorem findWrite_of_covers {ws : List Write} {r o n : Nat} {v : Sym}
    (h : covers ws r o n v = true) : ∀ i < n, findWrite r (o + i) ws = some (v, i) := by
  intro i hi
  simp only [covers, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h i hi

section
variable [Kraken.Labels]

/-- **A load written back**: the `n ≤ 8` bytes at `o` in region `r` whose newest write is the
load of the `n` bytes at `o'` of region `r'`, which were `bs`. -/
theorem bytesAt_write_load {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o n : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hle : o + n ≤ sz) {r' o' : Nat} (hw : covers S.mem r o n (.load r' o' n) = true)
    {bs : List UInt8} (hlen : bs.length = n) (hn : n ≤ 8)
    (h : BytesAt env.mem0 (env.base r' + BitVec.ofNat 64 o') bs) :
    BytesAt m.dmem (b + BitVec.ofNat 64 o) bs := by
  have := hm.bytesAt_write hb hle (findWrite_of_covers hw)
  intro i hi
  have h1 := this i (by simp; omega)
  simp only [List.getElem_map, List.getElem_range] at h1
  rw [h1]
  show some (byteOf (env.load r' o' n) i) = _
  rw [byteOf_load (by omega) hn, ← addr_add_add, h i hi]
  rfl

/-- **A value written**: the bytes of the value. -/
theorem bytesAt_write_val {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o n : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hle : o + n ≤ sz) {v : Sym} (hw : covers S.mem r o n v = true) :
    BytesAt m.dmem (b + BitVec.ofNat 64 o) ((List.range n).map (byteOf (v.eval env))) :=
  hm.bytesAt_write hb hle (findWrite_of_covers hw)

/-- **16 bytes copied** between regions by two 8-byte loads and stores. -/
theorem copy16 {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m')
    {k : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[k]? = some (b, sz)) {o : Nat}
    (ho : o + 16 ≤ sz) {k' o' : Nat} (hw1 : covers S.mem k o 8 (.load k' o' 8) = true)
    (hw2 : covers S.mem k (o + 8) 8 (.load k' (o' + 8) 8) = true) {bs : List UInt8}
    (hlen : bs.length = 16) (h : BytesAt env.mem0 (env.base k' + BitVec.ofNat 64 o') bs) :
    BytesAt m'.dmem (b + BitVec.ofNat 64 o) bs := by
  rw [← List.take_append_drop 8 bs]
  have h1 := bytesAt_write_load hm hb (by omega) hw1 (bs := bs.take 8) (by simp [hlen])
    (by decide) (by simpa using BytesAt.slice h 0 8)
  have h2 := bytesAt_write_load hm hb (by omega) hw2 (bs := bs.drop 8) (by simp [hlen])
    (by decide) (by
      have := BytesAt.slice h 8 8
      rwa [addr_add_add, List.take_of_length_le (by simp [hlen])] at this)
  refine BytesAt.append h1 ?_
  rw [List.length_take, Nat.min_eq_left (by omega), addr_add_add]
  exact h2

/-- **A state with a write the memory already holds**: where `S` has no write, the state with
`v`'s low `n` bytes at `o` in region `r` describes `m` too, when `m` has those bytes there. -/
theorem Match.withWrite {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hS : S.mem = []) {r o n : Nat} {v : Sym} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz))
    (hv : ∀ i < n, m.dmem.get? (b + BitVec.ofNat 64 (o + i)) = some (byteOf (v.eval env) i)) :
    Match env { S with mem := [⟨r, o, n, v⟩] } m where
  regs := hm.regs
  flags := hm.flags
  regions := hm.regions
  labels := hm.labels
  bounds := hm.bounds
  aliases := hm.aliases
  outside := hm.outside
  known := hm.known
  mem r' b' n' hb' i hi := by
    have h0 := hm.mem r' b' n' hb' i hi
    rw [hS] at h0
    show _ = memByte env [⟨r, o, n, v⟩] r' b' i
    by_cases hc : r = r' ∧ o ≤ i ∧ i < o + n
    · obtain ⟨rfl, h1, h2⟩ := hc
      rw [hb] at hb'
      cases hb'
      have := hv (i - o) (by omega)
      rw [show o + (i - o) = i by omega] at this
      rw [this]
      simp [memByte, findWrite, h1, h2]
    · rw [h0]
      simp only [memByte, findWrite, hc, ↓reduceIte]

section
variable {r : Run} {env : Env} {S : SState} {m' : MachineData} {n0 : Nat}

theorem frame_write_load (hm : Match env S m')
    (h0 : env.regions[0]? = some (r.base, n0)) {o o' n : Nat}
    (ho : o + n ≤ n0) (hw : covers S.mem 0 o n (.load 0 o' n) = true) {bs : List UInt8}
    (hlen : bs.length = n) (hn : n ≤ 8) (h : BytesAt env.mem0 (r.off o') bs) :
    BytesAt m'.dmem (r.off o) bs := by
  have hb : env.base 0 = r.base := by simp [Sym.Env.base, h0]
  exact bytesAt_write_load hm h0 ho hw hlen hn (by rw [hb]; exact h)

theorem frame_write_val (hm : Match env S m')
    (h0 : env.regions[0]? = some (r.base, n0)) {o n : Nat} (ho : o + n ≤ n0)
    {v : Sym} (hw : covers S.mem 0 o n v = true) :
    BytesAt m'.dmem (r.off o) ((List.range n).map (byteOf (v.eval env))) :=
  bytesAt_write_val hm h0 ho hw

/-- **A word written**: the bytes of its value. -/
theorem frame_write_word (hm : Match env S m')
    (h0 : env.regions[0]? = some (r.base, n0)) {o : Nat} (ho : o + 8 ≤ n0)
    {v : Sym} (hw : covers S.mem 0 o 8 v = true) {w : UInt64} (hv : v.eval env = w.toBitVec) :
    BytesAt m'.dmem (r.off o) (wordBytes w) := by
  have := frame_write_val hm h0 ho hw
  rwa [hv, ← Hasher.wordBytes_ofBitVec] at this

end

end

/-! ## Loaded words -/

/-- A word's bytes loaded: the word. -/
theorem ofInt_ofBytes_wordBytes (v : UInt64) :
    BitVec.ofInt 64 (Int.ofBytes (wordBytes v)) = v.toBitVec := by
  have hw := Hasher.wordBytes_ofBitVec v.toBitVec
  have hb := Sym.ofBytes_byteOf v.toBitVec 0 8
  simp only [Nat.zero_add] at hb
  rw [show UInt64.ofBitVec v.toBitVec = v from rfl] at hw
  rw [hw, hb, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have := v.toBitVec.isLt
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  omega

theorem off_add_ofInt {r : Run} (a : Nat) {c : Int} {b : Nat} (h : (a : Int) + c = b) :
    r.off a + BitVec.ofInt 64 c = r.off b := by
  unfold Run.off
  have ha : BitVec.ofNat 64 a = BitVec.ofInt 64 (a : Int) := by simp
  have hb : BitVec.ofNat 64 b = BitVec.ofInt 64 (b : Int) := by simp
  rw [BitVec.add_assoc, ha, hb, ← BitVec.ofInt_add, h]

theorem off_zero' (r : Run) : r.off 0 = r.base := by simp [Run.off]

/-- **A frame word loaded.** -/
theorem load_word [Kraken.Labels] {env : Env} {o : Nat} {w : UInt64} {n : Nat} {r : Run}
    (hr : env.regions[0]? = some (r.base, n))
    (h : BytesAt env.mem0 (r.base + BitVec.ofNat 64 o) (wordBytes w)) :
    (Sym.load 0 o 8).eval env = w.toBitVec := by
  show Env.load _ 0 o 8 = _
  have hb : env.base 0 = r.base := by simp [Env.base, hr]
  rw [Env.load_of_bytesAt (NativeRustc.length_wordBytes _) (by rw [hb]; exact h),
    ofInt_ofBytes_wordBytes]

theorem leNat_eq_ofBytes (bs : List UInt8) : NativeRustc.leNat bs = Nat.ofBytes bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    show b.toNat + 256 * NativeRustc.leNat bs = Nat.ofBytes bs * 256 + b.toNat
    rw [ih]
    omega

theorem ofBytes_eq_leNat (bs : List UInt8) :
    BitVec.ofInt 64 (Int.ofBytes bs) = BitVec.ofNat 64 (NativeRustc.leNat bs) := by
  rw [Sym.ofBytes_natCast, BitVec.ofInt_natCast, leNat_eq_ofBytes]

/-- A loaded value's number, for at most 8 bytes: the little-endian number. -/
theorem toNat_ofBytes {bs : List UInt8} (h : bs.length ≤ 8) :
    (BitVec.ofInt 64 (Int.ofBytes bs)).toNat = NativeRustc.leNat bs := by
  rw [ofBytes_eq_leNat, BitVec.toNat_ofNat, leNat_eq_ofBytes]
  have := Sym.natOfBytes_lt bs
  have h2 : 2 ^ (8 * bs.length) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.mod_eq_of_lt (by omega)

/-- A swapped 32-bit load stored: the big-endian bytes of the loaded number. -/
theorem bytes_bswap_load32 {env : Env} {r' o' : Nat} {bs : List UInt8} (hlen : bs.length = 4)
    (h : BytesAt env.mem0 (env.base r' + BitVec.ofNat 64 o') bs) :
    (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 (env.load r' o' 4)))) =
      be32 (UInt32.ofNat (NativeRustc.leNat bs)) := by
  have hx : (env.load r' o' 4).toNat = NativeRustc.leNat bs := by
    rw [Env.load_of_bytesAt hlen h, toNat_ofBytes (by omega)]
  rw [show be32 (UInt32.ofNat (NativeRustc.leNat bs)) = be32 (UInt32.ofNat (env.load r' o' 4).toNat)
    by rw [hx], ← bytes_bswap32]
  apply List.map_congr_left
  intro t ht
  have ht' : t < 4 := List.mem_range.mp ht
  simp only [UnOp.apply]
  exact InlineTh.byteOf_ext_low .W32 _ (by simpa using ht')

/-! ## Registers -/

/-- **A callee-saved register after a call.** -/
theorem RegIs.of_saved {m m' : MachineData} (hS : Saved m m') {y : Reg64}
    (hy : calleeSaved y = true) {v : BitVec 64} (h : Run.RegIs m y v) : Run.RegIs m' y v := by
  unfold Run.RegIs reg at *
  rw [hS.1 y hy]
  exact h

section
variable [Kraken.Labels] {r : Run}

/-- **A register a block sets to the frame's byte `o`.** -/
theorem regIs_ptr {m m' : MachineData} {rest : List (BitVec 64 × Nat)} {n : Nat}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine m ((r.base, n) :: rest) vars ret) S m') {y : Reg64} {o : Nat}
    (h : S.reg y = some (.ptr 0 o)) : Run.RegIs m' y (r.off o) := by
  unfold Run.RegIs reg
  rw [hm.regs y _ h]
  show r.base + BitVec.ofInt 64 (o : Int) = r.base + BitVec.ofNat 64 o
  rw [BitVec.ofInt_natCast]

/-- **A register a block sets to a literal.** -/
theorem regIs_lit {env : Env} {m' : MachineData} {S : SState} (hm : Match env S m') {y : Reg64}
    {c : Nat} (h : S.reg y = some (.lit c)) : Run.RegIs m' y (BitVec.ofNat 64 c) := by
  unfold Run.RegIs reg
  rw [hm.regs y _ h]
  rfl

/-- A register holding a raw indirect-call target. -/
theorem regIs_label {env : Env} {m : MachineData} {S : SState} (hm : Match env S m)
    {y : Reg64} {l : Label} (h : S.reg y = some (.label l)) :
    Run.RegIs m y (Kraken.Labels.label! l).toBitVec :=
  hm.regs y _ h

/-- **A register a block keeps.** -/
theorem regIs_reg {m m' : MachineData} {regions : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hm : Match (Env.ofMachine m regions vars ret) S m') {y : Reg64}
    (h : S.reg y = some (.reg y)) {v : BitVec 64} (hv : Run.RegIs m y v) : Run.RegIs m' y v := by
  unfold Run.RegIs reg at *
  rw [hm.regs y _ h]
  exact hv

end

end

/-! ## Blocks -/

public section
variable [Kraken.Labels]

theorem pc_cond {env : Env} {c : SBool} {l : Label} {next : Int64} {st : MachineState}
    (h : PcOk env (.cond c l) next st) : st.pc = if c.eval env then Kraken.Labels.label! l else next := h

theorem pc_true {env : Env} {l : Label} {next : Int64} {st : MachineState}
    (h : PcOk env (.cond (.lit true) l) next st) : st.pc = Kraken.Labels.label! l := h

theorem pc_false {env : Env} {l : Label} {next : Int64} {st : MachineState}
    (h : PcOk env (.cond (.lit false) l) next st) : st.pc = next := h

end

public section
variable [Host]

/-- **A block of the function** run from directive `j`, then `cont` from where it ends. -/
theorem blk (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) {ds : List Directive}
    {j : Nat} (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hne : ds ≠ []) {env : Env}
    {S S' : SState} {x : Exit} (hx : exec ds S = some (S', x)) (hwf : env.WF)
    (hret : ∀ l, x = .call l → env.ret = (r.pc (j + ds.length)).toBitVec) {m : MachineData}
    (hm : Match env S m) {R : MachineState → Prop}
    (cont : ∀ st, Match env S' st.data → PcOk env x (r.pc (j + ds.length)) st →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, r.pc j⟩ :=
  exec_then (hb.trans hp.1 hne) hx hwf
    (fun l h ↦ (hret l h).trans (by rw [Run.pc, Nat.add_assoc])) hm fun st h1 h2 ↦
    cont st h1 (by rw [Run.pc, ← Nat.add_assoc]; exact h2)

/-- A state at a known pc. -/
theorem pc_at {R : MachineState → Prop} {st : MachineState} {a : Int64} (h : st.pc = a)
    (k : Eventually (step1 Host.exe) R ⟨st.data, a⟩) : Eventually (step1 Host.exe) R st := by
  obtain ⟨d, pc⟩ := st
  subst h
  exact k

/-- **A label of the function** is the address of the block it starts. -/
theorem labelAt (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) {b : List Directive}
    {j : Nat} (hb : b.IsInfixAt Sphincs.SphincsVerify.code j) {l : Label} {b' : List Directive}
    (h : b = .label l :: b') : Kraken.Labels.label! l = r.pc j := by
  subst h
  exact hp.label (List.IsInfixAt.cons hb).1

end

end NativeRustcX64.SphincsVerifyProof.Fors.Tree
