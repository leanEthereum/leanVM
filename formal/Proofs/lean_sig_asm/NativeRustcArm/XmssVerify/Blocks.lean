module

public import NativeRustcArm.XmssVerify.Calls
public import NativeRustcArm.Hasher.Bytes

/-!
# Running the function's blocks in the frame

A block of the function at its directive `j` (`blk`), the pc its exit gives (`pc_cond`, `pc_true`,
`pc_false`, `pc_at`), a label of the function as its block's address (`labelAt`); registers after
a block (`regIs_ptr`, `regIs_lit`, `regIs_reg`, `toNat_of_lit`, `x2_eq`, `x1_zero`) and after a call
(`RegIs.of_saved`); known registers for `Run.match_frame` (`known_ptr`, `known_lit`); a literal word
the memory holds put into the symbolic state (`match_withLit`, `Match.withWrite`).

`BytesAt` of concatenations and slices (`BytesAt.append`, `BytesAt.slice`, `BytesAt.left`,
`BytesAt.cat`, `copy_slice`), and the frame's bytes a block writes: of a load (`bytesAt_write_load`,
`frame_write_load`), a literal (`bytesAt_write_lit`, `frame_write_lit`), a value
(`bytesAt_write_val`, `frame_write_val`), zeros (`frame_write_zero`), 16 bytes copied
(`frame_copy16`); the bytes of a register a load set (`carry`); no write in a part of bytes no
write reaches (`noWriteIn_mono`). The bytes of `REV` of a word, `be32` of it (`rev_bytes`), stored
whole (`rev_word_bytes`); a `u32` zero-extended (`wordBytes_u32`).
-/

namespace NativeRustcArm.XmssVerifyProof

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym LeanVM.Protocol.KeccakHash

public section

/-! ## Blocks and their exits -/

section
variable [NativeRustcArm.Host]

/-- **A block of the function** run from directive `j`, then `cont` from where it ends. -/
theorem blk (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) {ds : List Directive}
    {j : Nat} (hb : ds.IsInfixAt Xmss.XmssVerify.code j) (hne : ds ≠ []) {env : Env}
    {S S' : SState} {x : Exit} (hx : exec ds S = some (S', x)) (hwf : env.WF) {m : MachineData}
    (hm : Match env S m) {R : MachineState → Prop}
    (cont : ∀ st, Match env S' st.data → PcOk env x (r.pc (j + ds.length)) st →
      Eventually (step1 NativeRustcArm.Host.exe) R st) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ :=
  exec_then (hb.trans hp.1 hne) hx hwf hm fun st h1 h2 ↦
    cont st h1 (by rw [Run.pc, ← Nat.add_assoc]; exact h2)

/-- A state at a known pc. -/
theorem pc_at {R : MachineState → Prop} {st : MachineState} {a : Int64} (h : st.pc = a)
    (k : Eventually (step1 NativeRustcArm.Host.exe) R ⟨st.data, a⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R st := by
  obtain ⟨d, pc⟩ := st
  subst h
  exact k

/-- **A label of the function** is the address of the block it starts. -/
theorem labelAt (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) {b : List Directive}
    {j : Nat} (hb : b.IsInfixAt Xmss.XmssVerify.code j) {l : Label} {b' : List Directive}
    (h : b = .label l :: b') : Kraken.Labels.label! l = r.pc j := by
  subst h
  exact hp.label (List.IsInfixAt.cons hb).1

end

section
variable [Kraken.Labels]

/-- A conditional exit's pc. -/
theorem pc_cond {env : Env} {c : SBool} {l : Label} {next : Int64} {st : MachineState}
    (h : PcOk env (.cond c l) next st) : st.pc = if c.eval env then Kraken.Labels.label! l else next := h

theorem pc_true {env : Env} {l : Label} {next : Int64} {st : MachineState}
    (h : PcOk env (.cond (.lit true) l) next st) : st.pc = Kraken.Labels.label! l := h

theorem pc_false {env : Env} {l : Label} {next : Int64} {st : MachineState}
    (h : PcOk env (.cond (.lit false) l) next st) : st.pc = next := h

/-! ## Registers -/

variable {r : Run}

theorem eval_ptr0 (m : MachineData) (vars : Nat → BitVec 64) (o : Nat) :
    (Sym.ptr 0 o).eval (r.env m vars) = r.off o := by
  simp only [Sym.eval, Run.off, BitVec.ofInt_natCast]
  rfl

/-- **A register the block sets to the frame's byte `o`.** -/
theorem regIs_ptr {m m' : MachineData} {vars : Nat → BitVec 64} {S : SState}
    (hm : Match (r.env m vars) S m') {y : XReg} {o : Nat} (h : S.reg y = some (.ptr 0 o)) :
    Run.RegIs m' y (r.off o) := by
  unfold Run.RegIs
  rw [hm.regs y _ h, eval_ptr0]

/-- **A register the block sets to a literal.** -/
theorem regIs_lit {env : Env} {m' : MachineData} {S : SState} (hm : Match env S m') {y : XReg}
    {c : Nat} (h : S.reg y = some (.lit c)) : Run.RegIs m' y (BitVec.ofNat 64 c) := by
  unfold Run.RegIs
  rw [hm.regs y _ h]
  rfl

/-- **A register a block keeps.** -/
theorem regIs_reg {m m' : MachineData} {vars : Nat → BitVec 64} {S : SState}
    (hm : Match (r.env m vars) S m') {y : XReg} (h : S.reg y = some (.reg y)) {v : BitVec 64}
    (hv : Run.RegIs m y v) : Run.RegIs m' y v := by
  unfold Run.RegIs at *
  rw [hm.regs y _ h]
  exact hv

/-- A register a block sets to a literal: its number. -/
theorem toNat_of_lit {env : Env} {m' : MachineData} {S : SState} (hm : Match env S m') {y : XReg}
    {c : Nat} (h : S.reg y = some (.lit c)) (hc : c < 2 ^ 64) : (m'.regs.getXReg y).toNat = c := by
  have := hm.regs y _ h
  rw [← UInt64.toNat_toBitVec, this]
  exact Nat.mod_eq_of_lt hc

/-- X2 set to a literal. -/
theorem x2_eq {env : Env} {m' : MachineData} {S : SState} (hm : Match env S m') {c : Nat}
    (h : S.reg .X2 = some (.lit c)) (hc : c < 2 ^ 64) : m'.regs.X2.toNat = c :=
  toNat_of_lit hm h hc

/-- X1 set to `0`. -/
theorem x1_zero {env : Env} {m' : MachineData} {S : SState} (hm : Match env S m')
    (h : S.reg .X1 = some (.lit 0)) : m'.regs.X1.toUInt8 = 0 := by
  have := toNat_of_lit hm h (by decide)
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8]
  exact (congrArg (· % 256) this).trans rfl

omit [Kraken.Labels] in
/-- **A callee-saved register after a call.** -/
theorem RegIs.of_saved {m m' : MachineData} (hS : Saved m m') {y : XReg}
    (hy : calleeSaved y = true) {v : BitVec 64} (h : Run.RegIs m y v) : Run.RegIs m' y v := by
  unfold Run.RegIs at *
  rw [hS.1 y hy]
  exact h

/-- A known register that is the frame's byte `o`. -/
theorem known_ptr {m : MachineData} {vars : Nat → BitVec 64} {y : XReg} {o : Nat}
    (h : Run.RegIs m y (r.off o)) :
    (m.regs.getXReg y).toBitVec = (Sym.ptr 0 o).eval (r.env m vars) := by
  rw [eval_ptr0]
  exact h

/-- A known register that is a literal. -/
theorem known_lit {m : MachineData} {vars : Nat → BitVec 64} {y : XReg} {c : Nat}
    (h : Run.RegIs m y (BitVec.ofNat 64 c)) :
    (m.regs.getXReg y).toBitVec = (Sym.lit c).eval (r.env m vars) := h

omit [Kraken.Labels] in
theorem allOf_append {α : Type} {P : α → Prop} :
    ∀ {a : List α} {b : List α}, AllOf P a → AllOf P b → AllOf P (a ++ b)
  | [], _, _, hb => hb
  | _ :: _, _, ha, hb => ⟨ha.1, allOf_append ha.2 hb⟩

omit [Kraken.Labels] in
/-- No write of `S` in the region-0 bytes `o .. o + n` (`Run.noWriteIn`) is none in a part. -/
theorem noWriteIn_mono {S : SState} {o n o' n' : Nat} (h : Run.noWriteIn S o n = true)
    (h1 : o ≤ o') (h2 : o' + n' ≤ o + n) : Run.noWriteIn S o' n' = true := by
  simp only [Run.noWriteIn, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at h ⊢
  intro w hw
  have := h w hw
  omega

end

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

section
variable {r : Run}

theorem BytesAt.off_zero {d : DataMem} {o : Nat} {bs : List UInt8}
    (h : BytesAt d (r.off o + BitVec.ofNat 64 0) bs) : BytesAt d (r.off o) bs := by
  simpa using h

/-- **Bytes side by side** in the frame. -/
theorem BytesAt.cat {d : DataMem} {o o' : Nat} {a b : List UInt8} (h1 : BytesAt d (r.off o) a)
    (h2 : BytesAt d (r.off o') b) (ho : o' = o + a.length) : BytesAt d (r.off o) (a ++ b) :=
  BytesAt.append h1 (by rw [r.off_add, ← ho]; exact h2)

/-- **A slice of a copy**: bytes `c .. c + t` of a copy of the `n` bytes at `o'` are those at
`o' + c`. -/
theorem copy_slice {d d' : DataMem} {o o' n c : Nat} {bs : List UInt8}
    (hB : BytesAt d' (r.off o) (bytesOf d (r.off o') n)) (hc : c + bs.length ≤ n)
    (h : BytesAt d (r.off (o' + c)) bs) : BytesAt d' (r.off (o + c)) bs := by
  have := BytesAt.slice hB c bs.length
  rw [← Hasher.bytesOf_add _ _ hc, r.off_add, r.off_add, bytesOf_of_bytesAt h] at this
  exact this

end

/-! ## Writes of a block -/

section
variable [Kraken.Labels]

/-- **A state with a write the memory already holds**: where `S` has no write, the state with
`v`'s low `n` bytes at `o` in region `r` describes `m` too, when `m` has those bytes there. -/
theorem Match.withWrite {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hS : S.mem = []) {r o n : Nat} {v : Sym} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz))
    (hv : ∀ i < n, m.dmem.get? (b + BitVec.ofNat 64 (o + i)) = some (byteOf (v.eval env) i)) :
    Match env { S with mem := [⟨r, o, n, v⟩] } m where
  regs := hm.regs
  sp := hm.sp
  flags := hm.flags
  regions := hm.regions
  labels := hm.labels
  bounds := hm.bounds
  aliases := hm.aliases
  outside := hm.outside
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

/-- **A literal word the memory holds**, as a write of the symbolic state. -/
theorem match_withLit {r : Run} {m : MachineData} {vars : Nat → BitVec 64} {S : SState}
    (hm : Match (r.env m vars) S m) (hS : S.mem = []) {o n c : Nat}
    (h : BytesAt m.dmem (r.off o) ((List.range n).map (byteOf (BitVec.ofNat 64 c)))) :
    Match (r.env m vars) { S with mem := [⟨0, o, n, .lit c⟩] } m :=
  Match.withWrite hm hS (b := r.base) (sz := 6608) rfl fun i hi ↦ by
    have := h i (by simp; omega)
    rw [r.off_add] at this
    show m.dmem.get? (r.off (o + i)) = _
    rw [this]
    simp [Sym.eval]

/-- The newest write covering each of the `n` bytes at `o` in region `r` is `v`'s, from its byte
0 (decided on a literal state). -/
@[expose] def covers (ws : List Write) (r o n : Nat) (v : Sym) : Bool :=
  (List.range n).all fun i ↦ findWrite r (o + i) ws == some (v, i)

omit [Kraken.Labels] in
theorem findWrite_of_covers {ws : List Write} {r o n : Nat} {v : Sym}
    (h : covers ws r o n v = true) : ∀ i < n, findWrite r (o + i) ws = some (v, i) := by
  intro i hi
  simp only [covers, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h i hi

/-- **A load written back**: where a block's newest write of the `n ≤ 8` bytes at `o` in region
`r` is the load of the `n` bytes at `o'` of region `r'`, and those were `bs`, they are `bs`. -/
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

/-- **A literal written**: the bytes of the literal `c`. -/
theorem bytesAt_write_lit {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o n : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hle : o + n ≤ sz) {c : Nat} (hw : covers S.mem r o n (.lit c) = true) :
    BytesAt m.dmem (b + BitVec.ofNat 64 o) ((List.range n).map (byteOf (BitVec.ofNat 64 c))) :=
  hm.bytesAt_write hb hle (findWrite_of_covers hw)

/-- **A register a load set**: its low `n` bytes are those the load read. -/
theorem carry {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {x : XReg}
    {r o n : Nat} (h : S.reg x = some (.load r o n)) {bs : List UInt8}
    (hb : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 o) bs) (hl : bs.length = n) (hn : n ≤ 8) :
    (List.range n).map (byteOf (m.regs.getXReg x).toBitVec) = bs := by
  rw [hm.regs x _ h]
  subst hl
  apply List.ext_getElem (by simp)
  intro t h1 h2
  rw [List.getElem_map, List.getElem_range]
  show byteOf (env.load r o bs.length) t = _
  rw [byteOf_load h2 hn, ← addr_add, hb t h2]
  rfl

omit [Kraken.Labels] in
/-- The low 4 bytes of a `u32`'s number are its little-endian bytes. -/
theorem bytes_u32 (x : UInt32) :
    (List.range 4).map (byteOf (BitVec.ofNat 64 x.toNat)) = u32Bytes x := by
  apply List.ext_getElem (by simp [u32Bytes, leBytes])
  intro t h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, u32Bytes, leBytes]
  have hx := x.toNat_lt
  simp only [byteOf, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.pow_mul]

/-- **A value written**: the bytes of the value. -/
theorem bytesAt_write_val {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o n : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hle : o + n ≤ sz) {v : Sym} (hw : covers S.mem r o n v = true) :
    BytesAt m.dmem (b + BitVec.ofNat 64 o) ((List.range n).map (byteOf (v.eval env))) :=
  hm.bytesAt_write hb hle (findWrite_of_covers hw)

/-! ## Bytes a block writes in the frame -/

variable {r : Run}

theorem frame_write_load {m m' : MachineData} {S : SState} (hm : Match (r.env m) S m')
    {o o' n : Nat} (ho : o + n ≤ 6608) (hw : covers S.mem 0 o n (.load 0 o' n) = true)
    {bs : List UInt8} (hlen : bs.length = n) (hn : n ≤ 8) (h : BytesAt m.dmem (r.off o') bs) :
    BytesAt m'.dmem (r.off o) bs :=
  bytesAt_write_load hm (b := r.base) (sz := 6608) rfl ho hw hlen hn h

theorem frame_write_val {m m' : MachineData} {S : SState} (hm : Match (r.env m) S m')
    {o n : Nat} (ho : o + n ≤ 6608) {v : Sym} (hw : covers S.mem 0 o n v = true) :
    BytesAt m'.dmem (r.off o) ((List.range n).map (byteOf (v.eval (r.env m)))) :=
  bytesAt_write_val hm (b := r.base) (sz := 6608) rfl ho hw

theorem frame_write_lit {m m' : MachineData} {S : SState} (hm : Match (r.env m) S m')
    {o n : Nat} (ho : o + n ≤ 6608) {c : Nat} (hw : covers S.mem 0 o n (.lit c) = true) :
    BytesAt m'.dmem (r.off o) ((List.range n).map (byteOf (BitVec.ofNat 64 c))) :=
  bytesAt_write_lit hm (b := r.base) (sz := 6608) rfl ho hw

/-- **16 bytes copied** by two 8-byte loads and stores. -/
theorem frame_copy16 {m m' : MachineData} {S : SState} (hm : Match (r.env m) S m')
    {o o' : Nat} (ho : o + 16 ≤ 6608) (hw1 : covers S.mem 0 o 8 (.load 0 o' 8) = true)
    (hw2 : covers S.mem 0 (o + 8) 8 (.load 0 (o' + 8) 8) = true) {bs : List UInt8}
    (hlen : bs.length = 16) (h : BytesAt m.dmem (r.off o') bs) : BytesAt m'.dmem (r.off o) bs := by
  rw [← List.take_append_drop 8 bs]
  have h1 := frame_write_load hm (by omega) hw1 (bs := bs.take 8) (by simp [hlen]) (by decide)
    (BytesAt.off_zero (by simpa using BytesAt.slice h 0 8))
  have h2 := frame_write_load hm (by omega) hw2 (bs := bs.drop 8) (by simp [hlen]) (by decide)
    (by
      have := BytesAt.slice h 8 8
      rwa [r.off_add, List.take_of_length_le (by simp [hlen])] at this)
  refine BytesAt.append h1 ?_
  rw [List.length_take, Nat.min_eq_left (by omega), r.off_add]
  exact h2

/-- Each of the `n` bytes at `o` in region `r` is a byte of a zero literal's newest write
(decided on a literal state). -/
@[expose] def zeroAt (ws : List Write) (r o n : Nat) : Bool :=
  (List.range n).all fun i ↦ match findWrite r (o + i) ws with
    | some (.lit 0, _) => true
    | _ => false

/-- **Zeros written** in the frame. -/
theorem frame_write_zero {m m' : MachineData} {S : SState} (hm : Match (r.env m) S m')
    {o n : Nat} (ho : o + n ≤ 6608) (hz : zeroAt S.mem 0 o n = true) :
    BytesAt m'.dmem (r.off o) (List.replicate n 0) := by
  intro i hi
  rw [List.length_replicate] at hi
  simp only [zeroAt, List.all_eq_true, List.mem_range] at hz
  have h := hz i hi
  rw [List.getElem_replicate]
  show m'.dmem.get? (r.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = _
  rw [addr_add, hm.mem 0 r.base 6608 rfl (o + i) (by omega)]
  unfold memByte
  revert h
  cases findWrite 0 (o + i) S.mem with
  | none => simp
  | some vt =>
    obtain ⟨v, t⟩ := vt
    cases v <;> simp_all
    rename_i c
    rcases c with _ | c
    · simp [Sym.eval, byteOf]
    · simp at *

end

end

/-! ## Shared by the regions -/

public section

/-- `Nat.ofBytes`, the number a load reads, is the little-endian `leNat`. -/
theorem natOfBytes_eq_leNat : ∀ bs : List UInt8, Nat.ofBytes bs = leNat bs
  | [] => rfl
  | b :: bs => by
    show Nat.ofBytes bs * 256 + b.toNat = b.toNat + 256 * leNat bs
    rw [natOfBytes_eq_leNat bs]
    omega

/-- The parsed signature's 2264 bytes. -/
theorem length_sigMem' (r : Run) : (sigMem r.sig).length = 2264 :=
  SigMemBytes.length_sigMem r.sigB r.hsig

/-- `P`, the public key's first 20 bytes. -/
theorem length_pp (r : Run) : r.pp.length = 20 := by
  simp [Run.pp, Run.pk, PublicKey.fromBytes, r.hpk]

/-- The root, the public key's last 20 bytes. -/
theorem length_root (r : Run) : r.pk.merkleRoot.length = 20 := by
  simp [Run.pk, PublicKey.fromBytes, r.hpk]

/-- The key in rustc's layout: 40 bytes. -/
theorem length_keyMem (r : Run) : r.keyMem.length = 40 := by
  simp [Run.keyMem, length_root, length_pp]

/-- A Keccak-256 digest's 32 bytes. -/
theorem length_hashBytes (a : List UInt8) : (Keccak.hashBytes a).length = 32 := by
  simp [Keccak.hashBytes, digestBytes, length_wordBytes]

/-- `u32::to_be_bytes`: 4 bytes. -/
theorem length_be32 (x : UInt32) : (be32 x).length = 4 := by
  simp [be32, length_u32Bytes]

/-- An address: 22 bytes. -/
theorem length_adrs (typ : UInt8) (keypair word2 word3 : UInt32) :
    (adrs typ keypair word2 word3).length = 22 := by
  simp [adrs, length_be32]

/-- A tweakable hash's 20 bytes. -/
theorem length_th (pp a v : List UInt8) : (th pp a v).length = 20 := by
  rw [th, List.length_take, length_hashBytes]
  rfl

/-- Byte `t` of a value is its bits `8 t .. 8 t + 8`. -/
theorem byteOf_eq_extract (x : BitVec 64) (t : Nat) :
    byteOf x t = UInt8.ofBitVec (x.extractLsb' (8 * t) 8) := by
  apply UInt8.toNat_inj.mp
  simp [byteOf, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat']

/-- `REV` on 32 bits: byte `i` of the result is byte `3 - i` of the word. -/
theorem rev_extract (x : BitVec 64) :
    (UnOp.apply .rev .W32 x).extractLsb' 0 8 = x.extractLsb' 24 8 ∧
    (UnOp.apply .rev .W32 x).extractLsb' 8 8 = x.extractLsb' 16 8 ∧
    (UnOp.apply .rev .W32 x).extractLsb' 16 8 = x.extractLsb' 8 8 ∧
    (UnOp.apply .rev .W32 x).extractLsb' 24 8 = x.extractLsb' 0 8 := by
  have hext : ∀ v : BitVec 32, NativeRustcArm.Sym.ext RegWidth.W32 v = v.zeroExtend 64 :=
    fun _ ↦ rfl
  simp only [UnOp.apply, NativeRustcArm.Sym.low, revW, hext, BitVec.take]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    interval_cases j <;> simp

/-- **`REV` of a word**: its four low bytes in reverse, `be32` of its low 32 bits. -/
theorem rev_bytes (x : BitVec 64) :
    (List.range 4).map (byteOf (UnOp.apply .rev .W32 x)) = be32 (UInt32.ofNat x.toNat) := by
  have e : ∀ i, i < 4 → (UnOp.apply .rev .W32 x).extractLsb' (8 * i) 8 =
      x.extractLsb' (8 * (3 - i)) 8 := by
    intro i hi
    obtain ⟨h0, h1, h2, h3⟩ := rev_extract x
    interval_cases i
    exacts [h0, h1, h2, h3]
  have hb : ∀ i, i < 4 → byteOf (UnOp.apply .rev .W32 x) i =
      UInt8.ofNat (x.toNat % 2 ^ 32 / 256 ^ (3 - i)) := by
    intro i hi
    rw [byteOf_eq_extract, e i hi]
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
      UInt8.toNat_ofNat']
    interval_cases i <;> omega
  simp only [be32, u32Bytes, leBytes, UInt32.toNat_ofNat', List.range_succ, List.range_zero,
    List.map, List.nil_append, List.cons_append, List.reverse_cons, List.reverse_nil]
  rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]

/-- **`REV` of a word, stored whole**: `be32` of its low 32 bits, then four zero bytes. -/
theorem rev_word_bytes (x : BitVec 64) :
    (List.range 8).map (byteOf (UnOp.apply .rev .W32 x)) =
      be32 (UInt32.ofNat x.toNat) ++ [0, 0, 0, 0] := by
  have hext : ∀ v : BitVec 32, NativeRustcArm.Sym.ext RegWidth.W32 v = v.zeroExtend 64 :=
    fun _ ↦ rfl
  have hlt : (UnOp.apply .rev .W32 x).toNat < 2 ^ 32 := by
    simp only [UnOp.apply, hext, BitVec.toNat_setWidth]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)
  rw [show List.range 8 = List.range 4 ++ [4, 5, 6, 7] from rfl, List.map_append, rev_bytes]
  congr 1
  simp only [List.map_cons, List.map_nil, byteOf_eq_extract, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] <;>
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by decide)))] <;> rfl

/-- A `u32` zero-extended to a word: its bytes, then four zero bytes. -/
theorem wordBytes_u32 (e : UInt32) : wordBytes e.toUInt64 = u32Bytes e ++ [0, 0, 0, 0] := by
  have := e.toNat_lt
  simp only [wordBytes_eq_leBytes, u32Bytes, leBytes, UInt32.toNat_toUInt64, List.range_succ,
    List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append,
    List.cons.injEq, and_true, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Nat.div_eq_of_lt (lt_of_lt_of_le this (by decide))] <;> rfl

variable {r : Run}

/-- **The bytes of a load** of the frame's `n ≤ 8` bytes `bs` at `o`. -/
theorem bytes_load {m : MachineData} {vars : Nat → BitVec 64} {o n : Nat} {bs : List UInt8}
    (h : BytesAt m.dmem (r.off o) bs) (hl : bs.length = n) (hn : n ≤ 8) :
    (List.range n).map (byteOf ((r.env m vars).load 0 o n)) = bs := by
  subst hl
  apply List.ext_getElem (by simp)
  intro t h1 h2
  rw [List.getElem_map, List.getElem_range, byteOf_load h2 hn]
  show (m.dmem.get? (r.base + BitVec.ofNat 64 (o + t))).getD 0 = _
  rw [show r.base + BitVec.ofNat 64 (o + t) = r.off o + BitVec.ofNat 64 t by
    rw [Run.off_add]; rfl, h t h2]
  rfl

/-- The public parameter `P`, the key's bytes `0 .. 20`, at `492`, after the root. -/
theorem pp_at {m : MachineData} (h : r.Inputs m) : BytesAt m.dmem (r.off 492) r.pp := by
  have := BytesAt.slice h.1 20 20
  rwa [r.off_add, Run.keyMem, List.drop_left' (length_root r),
    List.take_of_length_le (by simp [length_pp])] at this

/-- `P`, read: the key's first 20 bytes, at `492`. -/
theorem pp_bytes {m : MachineData} (h : r.Inputs m) : bytesOf m.dmem (r.off 492) 20 = r.pp := by
  have := bytesOf_of_bytesAt (pp_at h)
  rwa [length_pp] at this

end

/-- Closes the frame's offset arithmetic with the lengths of literal byte lists. -/
macro "len_tac" : tactic =>
  `(tactic| ((try simp only [List.length_replicate, List.length_map, List.length_range,
    List.length_append]) <;> omega))

end NativeRustcArm.XmssVerifyProof
