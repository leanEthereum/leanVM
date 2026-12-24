module

public import Elf.X64.Sym.Flags
public import Elf.X64.Sym.Slots
public import Elf.X64.Sym.Access

open Kraken.X64 (Operation)

/-!
# Operands of instructions

`OpOk env op`: from any state the symbolic step of `op` describes, Kraken's semantics of `op`
(64-bit addresses) ends where the step says, reading only bytes of `env`'s regions and writing only
bytes of its writable regions (`AllEnv`). The operands the executor reads and writes are
Kraken's: register writes of each width (`Match.setR`), register or memory operands
(`Match.readRM`, `Match.readOp`, `Match.writeDst`), loads and stores at an address (`load_All`,
`store_All`, their bytes `Match.loadAt_rd` and `Match.storeAt_wr`), shift counts (`Match.count`).
-/

namespace NativeRustcX64.Sym

public section

/-- **An instruction is sound**: from a state `S` describes, Kraken's semantics of `op` (64-bit
addresses) ends in a state the symbolic step's `S'` describes, at the pc its exit says, its reads
and writes in `env`'s regions (`AllEnv`); a call pushes `env.ret`, which must be the address after
it. -/
@[expose] def OpOk [Kraken.Labels] (env : Env) {w : Width} (op : Operation w) : Prop :=
  ∀ (S S' : SState) (x : Exit) (m : MachineData) (p : Std.Rco Int64), env.WFRo → Match env S m →
    stepOp op S = some (S', x) → (∀ l, x = .call l → env.ret = p.upper.toBitVec) →
    (op.interp p m (fun m' => .done ⟨m', p.upper⟩)
      (fun a m' => .done ⟨m', a⟩)).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st)

/-- A step that falls through to a state matching `m'`. -/
theorem done_fall [Kraken.Labels] {env : Env} {S' : SState} {m' : MachineData} {p : Std.Rco Int64}
    (h : Match env S' m') :
    (Kraken.Effects.done ⟨m', p.upper⟩).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env .fall p.upper st) :=
  ⟨h, rfl⟩

/-- A choice Kraken leaves undefined unless `c`: whatever is chosen, the continuation holds. -/
theorem all_choice {env : Env} {c : Prop} [Decidable c] {b : Bool} {k : Bool → Effects}
    {post : MachineState → Prop} (h : ∀ v, (k v).AllEnv env post) :
    (if c then k b else undefined k).AllEnv env post := by
  split
  · exact h b
  · exact h

theorem ofInt_toNat_low (w : Width) (x : BitVec 64) :
    BitVec.ofInt w.bits (x.toNat : Int) = low w x := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]
  rfl

theorem ext_low_of_lt (w : Width) {x : BitVec 64} (h : x.toNat < 2 ^ (8 * w.bytes)) :
    ext w (low w x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext, toNat_low, bits_eq]
  exact Nat.mod_eq_of_lt h

/-- The bytes Kraken stores for a value of width `w`. -/
theorem store_bytes (w : Width) (y : BitVec 64) :
    ∀ t < w.bytes, (Int.toBytes w.bytes (low w y).toInt)[t]? = some (byteOf y t) := by
  intro t ht
  cases w <;> exact toBytes_setWidth y _ t ht

variable [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}

/-! ## Registers -/

/-- **A register write of width `w` is Kraken's**, of a value already zero-extended. -/
theorem Match.setR (hm : Match env S m) {w : Width} {r : Reg w} {u : Sym} {S' : SState}
    (h : S.setR r u = some S') {x : w.type} (hu : u.eval env = ext w x) :
    Match env S' (m.setReg r x) := by
  cases r with
  | low r w =>
    cases w with
    | W64 =>
      cases h
      exact hm.set64 r fun _ h' => by cases h'; rw [hu, ext_W64]
    | W32 =>
      cases h
      exact hm.set64 r fun _ h' => by cases h'; exact hu
    | W8 =>
      cases h
      refine hm.set64 r fun u' h' => ?_
      obtain ⟨old, hold, rfl⟩ := Option.map_eq_some_iff.mp h'
      rw [eval_mkBin]
      simp only [BinOp.apply]
      rw [← hm.regs r old hold, hu, low_ext]
    | W16 =>
      cases h
      refine hm.set64 r fun u' h' => ?_
      obtain ⟨old, hold, rfl⟩ := Option.map_eq_some_iff.mp h'
      rw [eval_mkBin]
      simp only [BinOp.apply]
      rw [← hm.regs r old hold, hu, low_ext]
  | _ => cases h

/-! ## Memory -/

omit [Kraken.Labels] in
/-- The `n` bytes at offset `o` of a region of size at least `o + n` are bytes of `env`'s regions. -/
theorem rd_of_region {r : Nat} {b : BitVec 64} {sz o n : Nat} (hb : env.regions[r]? = some (b, sz))
    (hle : o + n ≤ sz) : ∀ j < n, env.Rd (b + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
  fun j _ => ⟨r, b, sz, hb, o + j, by omega, addr_add b o j⟩

omit [Kraken.Labels] in
/-- The `n` bytes at offset `o` of a writable region of size at least `o + n` are bytes of `env`'s
writable regions. -/
theorem wr_of_region {r : Nat} {b : BitVec 64} {sz o n : Nat} (hb : env.regions[r]? = some (b, sz))
    (hro : r ∉ env.roRegions) (hle : o + n ≤ sz) :
    ∀ j < n, env.Wr (b + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
  fun j _ => ⟨r, b, sz, hb, hro, o + j, by omega, addr_add b o j⟩

/-- The `n` bytes of an indexed access the executor places as slots are in their region. -/
theorem Match.slots_in (hm : Match env S m) (hwf : env.WFRo) {a x : Sym} {n r o s B : Nat}
    (h : S.slots a n = some (r, o, x, s, B)) :
    ∃ b sz o', env.regions[r]? = some (b, sz) ∧ o' + n ≤ sz ∧
      a.eval env = b + BitVec.ofNat 64 o' := by
  obtain ⟨b, sz, hb, -, -, hle, hX, ha⟩ := hm.slots hwf h
  have hsX : s * (x.eval env).toNat ≤ s * (B - 1) := Nat.mul_le_mul_left _ (by omega)
  exact ⟨b, sz, _, hb, by omega, ha⟩

/-- **The bytes a symbolic load at an unconditional address reads are bytes of `env`'s regions.** -/
theorem Match.loadOne_rd (hm : Match env S m) (hwf : env.WFRo) {a v : Sym} {n : Nat}
    (h : S.loadOne a n = some v) : ∀ j < n, env.Rd (a.eval env + BitVec.ofNat 64 j) := by
  unfold SState.loadOne at h
  cases hacc : S.access a n with
  | some ro =>
    obtain ⟨r, o⟩ := ro
    obtain ⟨b, sz, hb, hle, ha⟩ := hm.access hacc
    rw [ha]
    exact rd_of_region hb hle
  | none =>
    rw [hacc] at h
    cases hidx : S.accessIdx a n with
    | some roi =>
      obtain ⟨r, o, i, M⟩ := roi
      obtain ⟨b, sz, hb, -, hle, ha⟩ := hm.accessIdx hidx
      rw [ha]
      exact rd_of_region hb hle
    | none =>
      rw [hidx] at h
      unfold SState.loadSlots at h
      cases hs : S.slots a n with
      | none => rw [hs] at h; cases h
      | some q =>
        obtain ⟨r, o, x, s, B⟩ := q
        obtain ⟨b, sz, o', hb, hle, ha⟩ := hm.slots_in hwf hs
        rw [ha]
        exact rd_of_region hb hle

/-- **The bytes a symbolic load reads are bytes of `env`'s regions.** -/
theorem Match.loadAt_rd (hm : Match env S m) (hwf : env.WFRo) {a v : Sym} {n : Nat}
    (h : S.loadAt a n = some v) : ∀ j < n, env.Rd (a.eval env + BitVec.ofNat 64 j) := by
  unfold SState.loadAt at h
  cases ha : a.asIte with
  | none =>
    rw [ha] at h
    exact hm.loadOne_rd hwf h
  | some cxy =>
    obtain ⟨c, x, y⟩ := cxy
    rw [ha] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨vx, hx, vy, hy, -⟩ := h
    rw [asIte_eq ha]
    simp only [Sym.eval]
    split
    · exact hm.loadOne_rd hwf hx
    · exact hm.loadOne_rd hwf hy

/-- **The bytes a symbolic store writes are bytes of `env`'s writable regions.** -/
theorem Match.storeAt_wr (hm : Match env S m) (hwf : env.WFRo) {a u : Sym} {n : Nat}
    {S' : SState} (h : S.storeAt a n u = some S') :
    ∀ j < n, env.Wr (a.eval env + BitVec.ofNat 64 j) := by
  unfold SState.storeAt at h
  cases hacc : S.access a n with
  | none =>
    rw [hacc] at h
    cases hs : S.slots a n with
    | none => rw [hs] at h; cases h
    | some q =>
      obtain ⟨r, o, x, s, B⟩ := q
      rw [hs] at h
      by_cases hro : r ∈ S.roRegions
      · simp [hro] at h
      · obtain ⟨b, sz, o', hb, hle, ha⟩ := hm.slots_in hwf hs
        rw [ha]
        exact wr_of_region hb (hm.roRegions ▸ hro) hle
  | some ro =>
    obtain ⟨r, o⟩ := ro
    rw [hacc] at h
    by_cases hro : r ∈ S.roRegions
    · simp [hro] at h
    · obtain ⟨b, sz, hb, hle, ha⟩ := hm.access hacc
      rw [ha]
      exact wr_of_region hb (hm.roRegions ▸ hro) hle

/-- A load Kraken performs where the symbolic executor loads `v`. -/
theorem load_All (hm : Match env S m) (hwf : env.WFRo) {w : Width} {A : BitVec 64} {a v : Sym}
    (hA : a.eval env = A) (hv : S.loadAt a w.bytes = some v)
    {ret : w.type → MachineData → Effects} {post : MachineState → Prop}
    (hret : (v.eval env).toNat < 2 ^ (8 * w.bytes) → (ret (low w (v.eval env)) m).AllEnv env post) :
    (m.load A w ret).AllEnv env post := by
  obtain ⟨hl, hlt⟩ := hm.loadAt hwf hv (bytes_le w)
  have hrd := hm.loadAt_rd hwf hv
  rw [hA] at hl hrd
  unfold MachineData.load
  refine Kraken.Effects.AllAcc.read hrd ?_
  rw [hl]
  show (ret (BitVec.ofInt w.bits ((v.eval env).toNat : Int)) m).AllEnv env post
  rw [ofInt_toNat_low]
  exact hret hlt

/-- A store Kraken performs where the symbolic executor stores `u`. -/
theorem store_All (hm : Match env S m) (hwf : env.WFRo) {w : Width} {A : BitVec 64} {a u : Sym}
    {S' : SState} (hA : a.eval env = A) (hs : S.storeAt a w.bytes u = some S') {x : w.type}
    (hx : low w (u.eval env) = x) {ret : MachineData → Effects} {post : MachineState → Prop}
    (hret : ∀ m', Match env S' m' → (ret m').AllEnv env post) :
    (m.store A x ret).AllEnv env post := by
  obtain ⟨hl, hm'⟩ := hm.storeAt hwf hs (bytes_pos w) (bytes_le w) x.toInt
    (hx ▸ store_bytes w (u.eval env))
  have hwr := hm.storeAt_wr hwf hs
  rw [hA] at hl hm' hwr
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hl
  unfold MachineData.store
  refine Kraken.Effects.AllAcc.write hwr ?_
  rw [hy]
  exact hret _ hm'

omit [Kraken.Labels] in
/-- After a store at a constant offset, a load of the same bytes reads the stored value. -/
theorem SState.storeAt_loadOne {S S' : SState} {a u : Sym} {n : Nat}
    (h : S.storeAt a n u = some S') (hs : S.slots a n = none) (hn : 0 < n) :
    S'.loadOne a n = some (mkBytes u 0 n) := by
  unfold SState.storeAt at h
  cases hacc : S.access a n with
  | none => rw [hacc, hs] at h; cases h
  | some ro =>
    obtain ⟨r, o⟩ := ro
    rw [hacc] at h
    by_cases hro : r ∈ S.roRegions
    · simp [hro] at h
    · simp only [hro, ↓reduceIte, Option.some.injEq] at h
      subst h
      have : (S.store r o n u).access a n = some (r, o) := hacc
      unfold SState.loadOne
      rw [this]
      show some (loadSym (⟨r, o, n, u⟩ :: _) r o n) = _
      unfold loadSym
      rw [firstOverlap_cons, ite_pos ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩]
      simp

/-! ## Operands -/

/-- **A register or memory operand is Kraken's**: its value is the low `w` bits of the symbolic
value read. -/
theorem Match.readRM (hm : Match env S m) (hwf : env.WFRo) {w : Width} {o : RegOrMem w} {v : Sym}
    (h : S.readRM o = some v) (p : Std.Rco Int64) {ret : w.type → MachineData → Effects}
    {post : MachineState → Prop} (hret : (ret (low w (v.eval env)) m).AllEnv env post) :
    (o.interp m p ret).AllEnv env post := by
  cases o with
  | reg r =>
    show (ret (m.regs.get r) m).AllEnv env post
    rw [hm.getR h]
    exact hret
  | mem a =>
    simp only [SState.readRM, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨xa, hxa, hv⟩ := h
    exact load_All hm hwf (hm.addr hxa p).symm hv fun _ => hret

/-- **An operand is Kraken's**: its value is the low `w` bits of the symbolic value read. -/
theorem Match.readOp (hm : Match env S m) (hwf : env.WFRo) {w : Width} {o : Operand w} {v : Sym}
    (h : S.readOp o = some v) (p : Std.Rco Int64) {ret : w.type → MachineData → Effects}
    {post : MachineState → Prop} (hret : (ret (low w (v.eval env)) m).AllEnv env post) :
    (o.interp m p ret).AllEnv env post := by
  cases o with
  | regOrMem o => exact hm.readRM hwf h p hret
  | imm c =>
    have hc := eval_constSym (env := env) h p
    show (ret ((c.interp! p).toBitVec.truncate _) m).AllEnv env post
    rw [← hc]
    exact hret

/-- **A write to a destination is Kraken's**, of a value already zero-extended. -/
theorem Match.writeDst (hm : Match env S m) (hwf : env.WFRo) {w : Width} {d : Dst w} {u : Sym}
    {S' : SState} (h : S.writeDst d u = some S') {x : w.type} (hu : u.eval env = ext w x)
    (p : Std.Rco Int64) {next : MachineData → Effects} {post : MachineState → Prop}
    (hnext : ∀ m', Match env S' m' → (next m').AllEnv env post) :
    (m.set d x p next).AllEnv env post := by
  cases d with
  | reg r => exact hnext _ (hm.setR h hu)
  | mem a =>
    simp only [SState.writeDst, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨xa, hxa, hs⟩ := h
    exact store_All hm hwf (hm.addr hxa p).symm hs (by rw [hu, low_ext]) hnext

/-- **A shift count is Kraken's.** -/
theorem Match.count (hm : Match env S m) {c : ShiftCountExpr} {n : Sym} (h : S.count c = some n)
    (p : Std.Rco Int64) (w : Width) : c.interpMasked m p w = shiftCount w (n.eval env) := by
  have hv : c.interp m p = low .W8 (n.eval env) := by
    cases c with
    | cl =>
      rw [← hm.regs .rcx n h]
      exact take_eq_low .W8 _
    | imm8 v =>
      simp only [SState.count, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨k, hk, rfl⟩ := h
      cases v <;> cases hk
      rw [eval_lit_toNat]
      exact take_eq_low .W8 _
  show (c.interp m p).toNat &&& _ = _
  rw [hv]
  cases w <;> rfl

/-- Bit offsets have Kraken's modulo-width semantics: the offset Kraken reads has the symbolic
offset's value modulo the width, for a register and for an immediate, of which the symbolic offset
keeps the low byte. -/
theorem Match.bitOffset (hm : Match env S m) {w : Width} {o : Operand w} {v : Sym}
    (h : S.bitOffset o = some v) (p : Std.Rco Int64)
    {ret : w.type → MachineData → Effects} {post : MachineState → Prop}
    (hret : ∀ b : w.type, b.toNat % w.bits = (low w (v.eval env)).toNat % w.bits →
      (ret b m).AllEnv env post) :
    (o.interp m p ret).AllEnv env post := by
  cases o with
  | regOrMem o =>
    cases o with
    | reg r =>
      show (ret (m.regs.get r) m).AllEnv env post
      exact hret _ (by rw [hm.getR h])
    | mem a => cases h
  | imm c =>
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    show (ret ((c.interp! p).toBitVec.truncate _) m).AllEnv env post
    refine hret _ ?_
    rw [eval_truncTo, eval_constSym hu p]
    cases w <;> simp only [toNat_low, toNat_ext, Width.bits, BitVec.toNat_setWidth,
      BitVec.truncate_eq_setWidth] <;> omega

end

end NativeRustcX64.Sym
