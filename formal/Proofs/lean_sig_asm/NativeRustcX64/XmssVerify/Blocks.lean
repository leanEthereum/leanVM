module

public import NativeRustcX64.XmssVerify.Calls
public import NativeRustcX64.XmssVerify.Epilogue

/-!
# Running the function's blocks in the frame (x86-64)

What every region's proof reads its blocks with. `BytesAt` of concatenations and slices
(`BytesAt.append`, `BytesAt.slice`, `BytesAt.cat`, `take_of_bytesAt`); the bytes a block's write
leaves (`covers`): of a load (`bytesAt_write_load`, `frame_write_load`), of a value
(`bytesAt_write_val`, `frame_write_val`, `frame_write_word`), bytes copied by loads and stores of
any widths, `movzwl`/`movw` included (`copiesLoads`, `bytesAt_copiesLoads`, `frame_copiesLoads`);
a slice of a `memcpy`'s copy
(`copy_slice`); a symbolic state that also holds a write the memory already has
(`Match.withWrite`, `match_withLit`); a frame word loaded (`load_word`). The running of a block of
the function (`blk`), its exits' pcs (`pc_cond`, `pc_true`, `pc_false`, `pc_at`), its labels
(`labelAt`), the registers after it (`regIs_reg`, `regIs_ptr`, `regIs_lit`, `regIs_label`,
`toNat_of_lit`) and after a call (`RegIs.of_saved`), and the registers a fresh state knows
(`known_ptr`, `known_lit`). A word byte-swapped by `bswapl` then stored by `movl`: its bytes
reversed (`bswap_reverse`), `be32` of its low 32 bits (`be32_bswap`).
-/

namespace NativeRustcX64.XmssVerifyProof

open NativeRustc NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify LeanVM.Protocol.KeccakHash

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

theorem BytesAt.of_add_zero {d : DataMem} {a : BitVec 64} {bs : List UInt8}
    (h : BytesAt d (a + BitVec.ofNat 64 0) bs) : BytesAt d a bs := by
  simpa using h

/-- **Bytes side by side** in the frame. -/
theorem BytesAt.cat {r : Run} {d : DataMem} {o o' : Nat} {a b : List UInt8}
    (h1 : BytesAt d (r.off o) a) (h2 : BytesAt d (r.off o') b) (ho : o' = o + a.length) :
    BytesAt d (r.off o) (a ++ b) :=
  BytesAt.append h1 (by rw [Run.off_add, ← ho]; exact h2)

/-- **A slice of a copy**: bytes `c .. c + t` of a copy of the `n` bytes at `o'` are those at
`o' + c`. -/
theorem copy_slice {r : Run} {d d' : DataMem} {o o' n c : Nat} {bs : List UInt8}
    (hB : BytesAt d' (r.off o) (bytesOf d (r.off o') n)) (hc : c + bs.length ≤ n)
    (h : BytesAt d (r.off (o' + c)) bs) : BytesAt d' (r.off (o + c)) bs := by
  have := BytesAt.slice hB c bs.length
  rw [← Hasher.bytesOf_add _ _ hc, Run.off_add, Run.off_add, bytesOf_of_bytesAt h] at this
  exact this

/-! ## Writes -/

variable [Kraken.Labels]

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

/-- The load a stored value is: a load, or a 2-byte load through `movzwl` and `movw`. -/
@[expose] def storedLoad : Sym → Option (Nat × Nat × Nat)
  | .load r o k => some (r, o, k)
  | .un .trunc .W16 (.un (.zext .W16) .W32 (.load r o 2)) => some (r, o, 2)
  | _ => none

/-- The newest write of each of the `n` bytes at `o` in region `r` is a stored load
(`storedLoad`) of the byte at `o' + i` of region `r'` (decided on a literal state). -/
@[expose] def copiesLoads (ws : List Write) (r o r' o' n : Nat) : Bool :=
  (List.range n).all fun i =>
    match findWrite r (o + i) ws with
    | some (v, u) =>
      match storedLoad v with
      | some (r'', off, k) => r'' == r' && off + u == o' + i && decide (u < k) && decide (k ≤ 8)
      | none => false
    | none => false

omit [Kraken.Labels] in
/-- `movzwl` then `movw` store a 2-byte load's bytes. -/
theorem byteOf_movw (x : BitVec 64) {u : Nat} (hu : u < 2) :
    byteOf (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16) .W32 x)) u = byteOf x u := by
  have hv : (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16) .W32 x)).toNat = x.toNat % 2 ^ 16 := by
    simp only [UnOp.apply, ext, Sym.low, BitVec.toNat_setWidth]
    show x.toNat % 2 ^ 16 % 2 ^ 32 % 2 ^ 64 % 2 ^ 16 % 2 ^ 64 = _
    omega
  rw [byteOf_mod, byteOf_mod, hv]
  congr 1
  interval_cases u <;> simp only [Nat.reduceMul, Nat.reducePow, Nat.div_one] <;> omega

/-- **A stored load's bytes** (`storedLoad`). -/
theorem byteOf_storedLoad {env : Env} {v : Sym} {r o k : Nat} (h : storedLoad v = some (r, o, k))
    {u : Nat} (hu : u < k) : byteOf (v.eval env) u = byteOf (env.load r o k) u := by
  unfold storedLoad at h
  split at h
  · cases h
    rfl
  · cases h
    exact byteOf_movw _ hu
  · cases h

/-- **Bytes copied by loads and stores** of any widths (`copiesLoads`), between regions. -/
theorem bytesAt_copiesLoads {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o r' o' n : Nat} {B : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (B, sz))
    (hle : o + n ≤ sz) (hc : copiesLoads S.mem r o r' o' n = true) {bs : List UInt8}
    (hl : bs.length = n) (h : BytesAt env.mem0 (env.base r' + BitVec.ofNat 64 o') bs) :
    BytesAt m.dmem (B + BitVec.ofNat 64 o) bs := by
  intro i hi
  have hc := List.all_eq_true.mp hc i (List.mem_range.mpr (hl ▸ hi))
  rw [addr_add, hm.mem r B sz hb (o + i) (by omega)]
  unfold memByte
  split at hc
  · rename_i v u hf
    rw [hf]
    simp only [Option.some.injEq]
    split at hc
    · rename_i r'' off k hv
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨rfl, hoff⟩, hu⟩, hk⟩ := hc
      rw [byteOf_storedLoad hv hu, byteOf_load hu hk, hoff, ← addr_add, h i hi]
      rfl
    · cases hc
  · cases hc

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

end

public section

theorem noWriteIn_mono {S : SState} {o n o' n' : Nat} (h : Run.noWriteIn S o n = true)
    (h1 : o ≤ o') (h2 : o' + n' ≤ o + n) : Run.noWriteIn S o' n' = true := by
  simp only [Run.noWriteIn, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h ⊢
  intro w hw
  rcases h w hw with ⟨h0, h3⟩ | h3
  · exact Or.inl ⟨h0, by omega⟩
  · exact Or.inr h3

theorem allOf_append {α : Type} {P : α → Prop} :
    ∀ {a : List α} {b : List α}, AllOf P a → AllOf P b → AllOf P (a ++ b)
  | [], _, _, hb => hb
  | _ :: _, _, ha, hb => ⟨ha.1, allOf_append ha.2 hb⟩

variable [Kraken.Labels] {r : Run}

theorem eval_ptr0 (m : MachineData) (vars : Nat → BitVec 64) (ret : BitVec 64) (o : Nat) :
    (Sym.ptr 0 o).eval (r.env m vars ret) = r.off o := by
  simp only [Sym.eval, Run.off, BitVec.ofInt_natCast]
  rfl

/-- **A register a block sets to the frame's byte `o`.** -/
theorem regIs_ptr {m m' : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (r.env m vars ret) S m') {y : Reg64} {o : Nat} (h : S.reg y = some (.ptr 0 o)) :
    Run.RegIs m' y (r.off o) := by
  unfold Run.RegIs reg
  rw [hm.regs y _ h, eval_ptr0]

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

omit [Kraken.Labels] in
/-- **A callee-saved register after a call.** -/
theorem RegIs.of_saved {m m' : MachineData} (hS : Saved m m') {y : Reg64}
    (hy : calleeSaved y = true) {v : BitVec 64} (h : Run.RegIs m y v) : Run.RegIs m' y v := by
  unfold Run.RegIs reg at *
  rw [hS.1 y hy]
  exact h

/-- A register set to a literal: its number. -/
theorem toNat_of_lit {env : Env} {m' : MachineData} {S : SState} (hm : Match env S m') {y : Reg64}
    {c : Nat} (h : S.reg y = some (.lit c)) (hc : c < 2 ^ 64) : (reg m' y).toNat = c := by
  have := hm.regs y _ h
  unfold reg
  rw [this]
  exact Nat.mod_eq_of_lt hc

theorem known_ptr {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {y : Reg64} {o : Nat}
    (h : Run.RegIs m y (r.off o)) : m.regs.get64 y = (Sym.ptr 0 o).eval (r.env m vars ret) := by
  rw [eval_ptr0]
  exact h

theorem known_lit {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {y : Reg64} {c : Nat}
    (h : Run.RegIs m y (BitVec.ofNat 64 c)) : m.regs.get64 y = (Sym.lit c).eval (r.env m vars ret) :=
  h

/-- **A literal word the memory holds**, as a write of the symbolic state. -/
theorem match_withLit {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (r.env m vars ret) S m) (hS : S.mem = []) {o n c : Nat}
    (h : BytesAt m.dmem (r.off o) ((List.range n).map (byteOf (BitVec.ofNat 64 c)))) :
    Match (r.env m vars ret) { S with mem := [⟨0, o, n, .lit c⟩] } m :=
  Match.withWrite hm hS (b := r.base) (sz := frameRegion) rfl fun i hi ↦ by
    have := h i (by simp; omega)
    rw [Run.off_add] at this
    show m.dmem.get? (r.off (o + i)) = _
    rw [this]
    simp [Sym.eval]

end

public section

variable [Kraken.Labels] {r : Run}

theorem frame_write_load {m m' : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} (hm : Match (r.env m vars ret) S m') {o o' n : Nat} (ho : o + n ≤ frameRegion)
    (hw : covers S.mem 0 o n (.load 0 o' n) = true) {bs : List UInt8} (hlen : bs.length = n)
    (hn : n ≤ 8) (h : BytesAt m.dmem (r.off o') bs) : BytesAt m'.dmem (r.off o) bs :=
  bytesAt_write_load hm (b := r.base) (sz := frameRegion) rfl ho hw hlen hn h

theorem frame_write_val {m m' : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} (hm : Match (r.env m vars ret) S m') {o n : Nat} (ho : o + n ≤ frameRegion)
    {v : Sym} (hw : covers S.mem 0 o n v = true) :
    BytesAt m'.dmem (r.off o) ((List.range n).map (byteOf (v.eval (r.env m vars ret)))) :=
  bytesAt_write_val hm (b := r.base) (sz := frameRegion) rfl ho hw

/-- **A word written**: the bytes of its value. -/
theorem frame_write_word {m m' : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} (hm : Match (r.env m vars ret) S m') {o : Nat} (ho : o + 8 ≤ frameRegion)
    {v : Sym} (hw : covers S.mem 0 o 8 v = true) {w : UInt64}
    (hv : v.eval (r.env m vars ret) = w.toBitVec) : BytesAt m'.dmem (r.off o) (wordBytes w) := by
  have := frame_write_val hm ho hw
  rwa [hv, ← Hasher.wordBytes_ofBitVec] at this

/-- **Bytes copied by loads and stores** in the frame (`copiesLoads`). -/
theorem frame_copiesLoads {m m' : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} (hm : Match (r.env m vars ret) S m') {o o' n : Nat} (ho : o + n ≤ frameRegion)
    (hc : copiesLoads S.mem 0 o 0 o' n = true) {bs : List UInt8} (hl : bs.length = n)
    (h : BytesAt m.dmem (r.off o') bs) : BytesAt m'.dmem (r.off o) bs :=
  bytesAt_copiesLoads hm (B := r.base) (sz := frameRegion) rfl ho hc hl h

/-- **A frame word loaded.** -/
theorem load_word {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {o : Nat}
    {w : UInt64} (h : BytesAt m.dmem (r.off o) (wordBytes w)) :
    (Sym.load 0 o 8).eval (r.env m vars ret) = w.toBitVec := by
  show Env.load _ 0 o 8 = _
  rw [Env.load_of_bytesAt (NativeRustc.length_wordBytes _) h, ofInt_ofBytes_wordBytes]

omit [Kraken.Labels] in
theorem toBitVec_toUInt64 {n : Nat} : n.toUInt64.toBitVec = BitVec.ofNat 64 n := rfl

end

public section

variable [Kraken.Labels] {r : Run}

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
theorem blk (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) {ds : List Directive}
    {j : Nat} (hb : ds.IsInfixAt Xmss.XmssVerify.code j) (hne : ds ≠ []) {env : Env}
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
theorem labelAt (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) {b : List Directive}
    {j : Nat} (hb : b.IsInfixAt Xmss.XmssVerify.code j) {l : Label} {b' : List Directive}
    (h : b = .label l :: b') : Kraken.Labels.label! l = r.pc j := by
  subst h
  exact hp.label (List.IsInfixAt.cons hb).1

end

/-! ## Shared by the regions -/

section

open NativeRustc.Xmss

/-- A hasher that has absorbed `x` at the frame's byte `a`. -/
@[expose] public def HasherAt (r : Run) (m : MachineData) (a : Nat) (x : List UInt8) : Prop :=
  ∃ h, BytesAt m.dmem (r.off a) h ∧ Keccak.HasherHolds h x

public section

/-- `Nat.ofBytes`, the number a load reads, is the little-endian `leNat`. -/
theorem natOfBytes_eq_leNat : ∀ bs : List UInt8, Nat.ofBytes bs = leNat bs
  | [] => rfl
  | b :: bs => by
    show Nat.ofBytes bs * 256 + b.toNat = b.toNat + 256 * leNat bs
    rw [natOfBytes_eq_leNat bs]
    omega

/-- The signature's 2264 bytes in rustc's layout. -/
theorem length_sigMem (r : Run) : (sigMem r.sig).length = 2264 :=
  SigMemBytes.length_sigMem r.sigB r.hsig

/-- `P`, the public key's first 20 bytes. -/
theorem length_pp (r : Run) : r.pp.length = 20 := by
  simp [Run.pp, Run.pk, PublicKey.fromBytes, r.hpk]

/-- A Keccak-256 digest's 32 bytes. -/
theorem length_hashBytes (a : List UInt8) : (Keccak.hashBytes a).length = 32 := by
  simp [Keccak.hashBytes, digestBytes, length_wordBytes]

/-- A hash call's address: 22 bytes. -/
theorem length_adrs (typ : UInt8) (keypair word2 word3 : UInt32) :
    (adrs typ keypair word2 word3).length = 22 := by
  simp [adrs, be32, length_u32Bytes]

/-- The key's root, 20 bytes. -/
theorem length_root (r : Run) : r.pk.merkleRoot.length = 20 := by
  simp [Run.pk, PublicKey.fromBytes, r.hpk]

/-- The key in rustc's layout: 40 bytes. -/
theorem length_keyMem (r : Run) : r.keyMem.length = 40 := by
  simp [Run.keyMem, length_root, length_pp]

/-- `bswapl` then `movl`: the 4 low bytes reversed. -/
theorem bswap_bytes (y : BitVec 64) :
    ((UnOp.apply .trunc .W32 (bswapW .W32 y)) >>> 0).setWidth 8 = (y >>> 24).setWidth 8 ∧
    ((UnOp.apply .trunc .W32 (bswapW .W32 y)) >>> 8).setWidth 8 = (y >>> 16).setWidth 8 ∧
    ((UnOp.apply .trunc .W32 (bswapW .W32 y)) >>> 16).setWidth 8 = (y >>> 8).setWidth 8 ∧
    ((UnOp.apply .trunc .W32 (bswapW .W32 y)) >>> 24).setWidth 8 = (y >>> 0).setWidth 8 := by
  simp only [UnOp.apply, bswapW, ext, Sym.low, bswap32, BitVec.take, BitVec.drop]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;>
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_ushiftRight] <;> simp [Width.bits]

theorem byte_bswap32 (x : BitVec 64) (t : Nat) (ht : t < 4) :
    (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 x)).toNat / 2 ^ (8 * t) % 256 =
      x.toNat / 2 ^ (8 * (3 - t)) % 256 := by
  obtain ⟨h0, h1, h2, h3⟩ := bswap_bytes x
  have key : ((UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 x)) >>> (8 * t)).setWidth 8 =
      (x >>> (8 * (3 - t))).setWidth 8 := by
    interval_cases t
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have := congrArg BitVec.toNat key
  simpa [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using this

/-- **A word byte-swapped** (`bswapl`, then `movl`): the big-endian bytes of its low 32 bits. -/
theorem be32_bswap (x : BitVec 64) :
    (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 x))) =
      Xmss.be32 (UInt32.ofNat x.toNat) := by
  simp only [Xmss.be32, u32Bytes, leBytes, List.range_succ, List.range_zero, List.map,
    List.nil_append, List.map_append, List.reverse_append, List.reverse_cons, List.reverse_nil]
  have hb : ∀ t, t < 4 → byteOf (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 x)) t =
      UInt8.ofNat ((UInt32.ofNat x.toNat).toNat / 256 ^ (3 - t)) := by
    intro t ht
    apply UInt8.toNat_inj.mp
    simp only [byteOf, UInt8.toNat_ofNat', UInt32.toNat_ofNat']
    rw [show (2 : Nat) ^ 8 = 256 from rfl, byte_bswap32 x t ht]
    interval_cases t <;> simp <;> omega
  rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
  simp

/-- **`bswapl` then `movl`** stores a register's 4 low bytes reversed. -/
theorem bswap_reverse (y : BitVec 64) :
    (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (bswapW .W32 y))) =
      ((List.range 4).map (byteOf y)).reverse := by
  apply List.ext_getElem (by simp)
  intro t ht _
  simp only [List.length_map, List.length_range] at ht
  simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_map,
    List.length_range]
  apply UInt8.toNat_inj.mp
  simp only [byteOf, UInt8.toNat_ofNat']
  rw [show (2 : Nat) ^ 8 = 256 from rfl, show 4 - 1 - t = 3 - t by omega]
  exact byte_bswap32 y t ht

/-- `be32(e)` is the signature's first four bytes. -/
theorem be32_e (r : Run) : be32 r.e = r.sigB.take 4 := by
  rw [be32, Run.e, Run.sig, Signature.fromBytes,
    u32Bytes_u32Of (by simp [r.hsig]), List.reverse_reverse]

variable {r : Run}

/-- The key's root, the first 20 bytes of `Run.keyMem`, at `160`. -/
theorem root_at {m : MachineData} (h : r.Inputs m) : BytesAt m.dmem (r.off 160) r.pk.merkleRoot :=
  BytesAt.left h.1

/-- The public parameter `P`, the last 20 bytes of `Run.keyMem`, at `180`. -/
theorem pp_at {m : MachineData} (h : r.Inputs m) : BytesAt m.dmem (r.off 180) r.pp := by
  have := BytesAt.slice h.1 20 20
  rwa [Run.off_add, Run.keyMem, List.drop_left' (length_root r),
    List.take_of_length_le (by rw [length_pp])] at this

/-- The hasher's 344 bytes, read, are a hasher that has absorbed `x`. -/
theorem HasherAt.holds {m : MachineData} {a : Nat} {x : List UInt8} (h : HasherAt r m a x) :
    Keccak.HasherHolds (bytesOf m.dmem (r.off a) 344) x := by
  obtain ⟨b, hb, hh⟩ := h
  rw [← Keccak.length_of_holds hh, bytesOf_of_bytesAt hb]
  exact hh

/-- The hasher's 344 bytes, read, are a hasher. -/
theorem HasherAt.holds_some {m : MachineData} {a : Nat} {x : List UInt8} (h : HasherAt r m a x) :
    ∃ y, Keccak.HasherHolds (bytesOf m.dmem (r.off a) 344) y :=
  ⟨x, h.holds⟩

/-- A hasher stays where its 344 bytes stay. -/
theorem HasherAt.keep {m m' : MachineData} {a : Nat} {x : List UInt8} (h : HasherAt r m a x)
    (k : ∀ bs : List UInt8, bs.length = 344 → BytesAt m.dmem (r.off a) bs →
      BytesAt m'.dmem (r.off a) bs) : HasherAt r m' a x := by
  obtain ⟨b, hb, hh⟩ := h
  exact ⟨b, k b (Keccak.length_of_holds hh) hb, hh⟩

end

end

/-- Closes the frame's offset arithmetic with the lengths of literal byte lists. -/
macro "len_tac" : tactic =>
  `(tactic| ((try simp only [List.length_replicate, List.length_map, List.length_range,
    List.length_append]) <;> omega))

end NativeRustcX64.XmssVerifyProof
