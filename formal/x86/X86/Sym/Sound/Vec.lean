module

public import X86.Sym.Operand
public import X86.Sym.VecMem
import all Kraken.Mem

/-!
# Vector instructions are sound

`AvxOk` for the vector instructions `stepAvx` follows: the symbolic step's operands and result are Kraken's. A
vector in memory is its 64-bit lanes (`Match.vload`, `Match.vstore`); a vector register holds a value already
zero-extended (`Match.setVReg`).
-/

namespace X86.Sym

public section

variable [Labels] {env : Env} {S : SState} {m : MachineData}

/-! ## Lanes -/

theorem eval_lit8 (k : Nat) (h : k < 2 ^ 64) : ((Sym.lit k).eval env).toNat = k := by
  simp [Sym.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Four lanes' value. -/
theorem toNat_lanes4 (a b c d : Sym) :
    ((VSym.lanes4 a b c d).eval env).toNat = (a.eval env).toNat + 2 ^ 64 * (b.eval env).toNat +
      2 ^ 128 * (c.eval env).toNat + 2 ^ 192 * (d.eval env).toNat := by
  simp only [VSym.eval]
  rw [BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_append_eq_mul_add, BitVec.toNat_append_eq_mul_add,
    BitVec.toNat_append_eq_mul_add]
  omega

omit [Labels] in
theorem toNat_vlow (w : AvxWidth) (x : BitVec 512) : (vlow w x).toNat = x.toNat % 2 ^ w.bits := by
  simp [vlow, BitVec.take]

/-- The low 128 bits of four lanes. -/
theorem vlow128_lanes4 (a b c d : Sym) :
    (vlow .W128 ((VSym.lanes4 a b c d).eval env)).toNat = (a.eval env).toNat + 2 ^ 64 * (b.eval env).toNat := by
  have ha := (a.eval env).isLt
  have hb := (b.eval env).isLt
  rw [toNat_vlow, toNat_lanes4]
  simp only [AvxWidth.bits]
  omega

/-- The low 256 bits of four lanes. -/
theorem vlow256_lanes4 (a b c d : Sym) :
    (vlow .W256 ((VSym.lanes4 a b c d).eval env)).toNat = (a.eval env).toNat + 2 ^ 64 * (b.eval env).toNat +
      2 ^ 128 * ((c.eval env).toNat + 2 ^ 64 * (d.eval env).toNat) := by
  have ha := (a.eval env).isLt
  have hb := (b.eval env).isLt
  have hc := (c.eval env).isLt
  have hd := (d.eval env).isLt
  rw [toNat_vlow, toNat_lanes4]
  simp only [AvxWidth.bits]
  omega

/-! ## Loads -/

/-- A load of 8 bytes the symbolic executor reads as `v`. -/
theorem Match.load8 (hm : Match env S m) (hwf : env.WF) {a v : Sym} (h : S.loadAt a 8 = some v) :
    Mem.loadInt m.dmem (a.eval env) 8 = some ((v.eval env).toNat : Int) :=
  (hm.loadAt hwf h (by decide)).1

/-- **A vector load is Kraken's**: the 16 or 32 bytes at the address are the low bits of the lanes loaded. -/
theorem Match.vload (hm : Match env S m) (hwf : env.WF) {a : Sym} {w : AvxWidth} {v : VSym}
    (h : S.vload a w = some v) :
    Mem.loadInt m.dmem (a.eval env) w.bytes = some ((vlow w (v.eval env)).toNat : Int) := by
  cases w with
  | W128 =>
    simp only [SState.vload, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    have h0 := hm.load8 hwf hx
    have h1 := hm.load8 hwf hy
    rw [eval_mkAdd64] at h1
    have := loadInt_add m.dmem _ 8 8 h0 h1
    rw [vlow128_lanes4]
    simpa [Sym.eval] using this
  | W256 =>
    simp only [SState.vload, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, z, hz, t, ht, rfl⟩ := h
    have h0 := hm.load8 hwf hx
    have h1 := hm.load8 hwf hy
    have h2 := hm.load8 hwf hz
    have h3 := hm.load8 hwf ht
    rw [eval_mkAdd64] at h1 h2 h3
    have h01 := loadInt_add m.dmem _ 8 8 h0 h1
    have h23 := loadInt_add m.dmem _ 8 8 h2
      (by rw [BitVec.add_assoc]; simpa [Sym.eval] using h3)
    have := loadInt_add m.dmem _ 16 16 h01 (by simpa [Sym.eval] using h23)
    rw [vlow256_lanes4]
    simpa [Sym.eval] using this
  | W512 => simp [SState.vload] at h

/-! ## Stores -/

/-- A lane's value. -/
theorem eval_mkVLane (v : VSym) (k : Nat) :
    (mkVLane v k).eval env = (v.eval env).extractLsb' (64 * k) 64 := by
  unfold mkVLane
  split
  all_goals first
    | rfl
    | (rename_i a b c d
       apply BitVec.eq_of_toNat_eq
       have ha := (a.eval env).isLt
       have hb := (b.eval env).isLt
       have hc := (c.eval env).isLt
       have hd := (d.eval env).isLt
       rw [BitVec.extractLsb'_toNat, toNat_lanes4, Nat.shiftRight_eq_div_pow]
       omega)

/-- A store of 8 bytes, of the value the symbolic executor stores. -/
theorem Match.store8 (hm : Match env S m) (hwf : env.WF) {a u : Sym} {S' : SState}
    (h : S.storeAt a 8 u = some S') :
    (Mem.loadInt m.dmem (a.eval env) 8).isSome ∧
      Match env S' { m with dmem := Mem.storeInt m.dmem (a.eval env) 8 ((u.eval env).toNat : Int) } :=
  hm.storeAt hwf h (by decide) (by decide) _ fun t ht => by
    rw [toBytes_getElem? 8 _ t ht, byteOf_mod, ← natCast_div_mod, Int.toNat_natCast]

omit [Labels] in
theorem toBytes_congr {n : Nat} {x y : Int} (h : x % 2 ^ (8 * n) = y % 2 ^ (8 * n)) :
    Int.toBytes n x = Int.toBytes n y := by
  rw [← Int.toBytes_emod n x, ← Int.toBytes_emod n y]
  simp only [Int.take, h]

omit [Labels] in
theorem storeInt_congr (d : DataMem) (a : BitVec 64) (n : Nat) {x y : Int}
    (h : x % 2 ^ (8 * n) = y % 2 ^ (8 * n)) : Mem.storeInt d a n x = Mem.storeInt d a n y := by
  unfold Mem.storeInt
  rw [toBytes_congr h]

omit [Labels] in
theorem toInt_emod {n : Nat} (x : BitVec n) : x.toInt % 2 ^ n = (x.toNat : Int) := by
  have h := congrArg BitVec.toNat (BitVec.ofInt_toInt (x := x))
  rw [BitVec.toNat_ofInt] at h
  have hnn : 0 ≤ x.toInt % ((2 ^ n : Nat) : Int) :=
    Int.emod_nonneg _ (by exact_mod_cast Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos n))
  have := Int.toNat_of_nonneg hnn
  rw [h] at this
  rw [this]
  simp

omit [Labels] in
/-- Kraken stores a vector's signed value: its bytes are its unsigned value's. -/
theorem storeInt_toInt (d : DataMem) (A : BitVec 64) (w : AvxWidth) (x : w.type) :
    Mem.storeInt d A w.bytes x.toInt = Mem.storeInt d A w.bytes (x.toNat : Int) := by
  apply storeInt_congr
  have hw : 8 * w.bytes = w.bits := by cases w <;> rfl
  rw [hw, toInt_emod, Int.emod_eq_of_lt (by omega) (by exact_mod_cast x.isLt)]

omit [Labels] in
theorem add_ofNat_add (A : BitVec 64) (j k : Nat) :
    A + BitVec.ofNat 64 (j + k) = A + BitVec.ofNat 64 j + BitVec.ofNat 64 k := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Labels] in
theorem natCast_emod_64 (x : Nat) : (x : Int) % 2 ^ (8 * 8) = ((x % 2 ^ 64 : Nat) : Int) % 2 ^ (8 * 8) := by
  rw [show (2 : Int) ^ (8 * 8) = ((2 ^ 64 : Nat) : Int) by simp, ← Int.natCast_emod, ← Int.natCast_emod,
    Nat.mod_mod]

omit [Labels] in
/-- A 16-byte store is two of 8 bytes. -/
theorem storeInt_lanes2 (d : DataMem) (A : BitVec 64) (N : Nat) :
    Mem.storeInt d A 16 N = Mem.storeInt (Mem.storeInt d A 8 ((N % 2 ^ 64 : Nat) : Int))
      (A + BitVec.ofNat 64 8) 8 ((N / 2 ^ 64 % 2 ^ 64 : Nat) : Int) := by
  rw [show (16 : Nat) = 8 + 8 from rfl, storeInt_add _ _ 8 8 _ (by decide),
    show (N : Int) / 256 ^ 8 = ((N / 2 ^ 64 : Nat) : Int) by rw [Int.natCast_ediv]; simp,
    storeInt_congr _ _ 8 (natCast_emod_64 N), storeInt_congr _ _ 8 (natCast_emod_64 (N / 2 ^ 64))]

omit [Labels] in
/-- A 32-byte store is four of 8 bytes. -/
theorem storeInt_lanes4 (d : DataMem) (A : BitVec 64) (N : Nat) :
    Mem.storeInt d A 32 N = Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt d A 8
      ((N % 2 ^ 64 : Nat) : Int)) (A + BitVec.ofNat 64 8) 8 ((N / 2 ^ 64 % 2 ^ 64 : Nat) : Int))
      (A + BitVec.ofNat 64 16) 8 ((N / 2 ^ 128 % 2 ^ 64 : Nat) : Int))
      (A + BitVec.ofNat 64 24) 8 ((N / 2 ^ 192 % 2 ^ 64 : Nat) : Int) := by
  rw [show (32 : Nat) = 16 + 16 from rfl, storeInt_add _ _ 16 16 _ (by decide),
    show (N : Int) / 256 ^ 16 = ((N / 2 ^ 128 : Nat) : Int) by rw [Int.natCast_ediv]; simp,
    storeInt_lanes2, storeInt_lanes2, ← add_ofNat_add, Nat.div_div_eq_div_mul]

omit [Labels] in
/-- An 8-byte load at least 8 bytes past an 8-byte store reads what was there. -/
theorem loadInt_past_store8 (d : DataMem) (B : BitVec 64) (k : Nat) (v : Int) (hk : 8 ≤ k) (hk' : k ≤ 32) :
    Mem.loadInt (Mem.storeInt d B 8 v) (B + BitVec.ofNat 64 k) 8 = Mem.loadInt d (B + BitVec.ofNat 64 k) 8 := by
  apply loadInt_congr
  intro i hi
  rw [get?_storeInt _ _ _ _ _ (by decide)]
  have : (B + BitVec.ofNat 64 k + BitVec.ofNat 64 i - B).toNat = k + i := by
    rw [← add_ofNat_add, BitVec.add_comm B, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  simp only [this, show ¬(k + i < 8) by omega, ↓reduceIte]

/-- **A vector store is Kraken's**: the lanes the symbolic executor stores are the bytes of the vector's low bits. -/
theorem Match.vstore (hm : Match env S m) (hwf : env.WF) {a : Sym} {w : AvxWidth} {v : VSym} {S' : SState}
    (h : S.vstore a v w = some S') :
    (Mem.loadInt m.dmem (a.eval env) w.bytes).isSome ∧
      Match env S' { m with dmem := Mem.storeInt m.dmem (a.eval env) w.bytes (vlow w (v.eval env)).toInt } := by
  have hV := (v.eval env).isLt
  have lane : ∀ k, ((mkVLane v k).eval env).toNat = (v.eval env).toNat / 2 ^ (64 * k) % 2 ^ 64 := fun k => by
    rw [eval_mkVLane, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  cases w with
  | W128 =>
    simp only [SState.vstore, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨S1, h1, h2⟩ := h
    obtain ⟨hl0, hm1⟩ := hm.store8 hwf h1
    obtain ⟨hl1, hm2⟩ := hm1.store8 hwf h2
    simp only [eval_mkAdd64, Sym.eval] at hl1 hm2
    rw [loadInt_past_store8 _ _ _ _ (by decide) (by decide)] at hl1
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hl0
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hl1
      rw [show AvxWidth.W128.bytes = 8 + 8 from rfl, loadInt_add _ _ 8 8 hx hy]
      rfl
    · rw [storeInt_toInt, show AvxWidth.W128.bytes = 16 from rfl, storeInt_lanes2, toNat_vlow]
      simp only [AvxWidth.bits]
      rw [show (v.eval env).toNat % 2 ^ 128 % 2 ^ 64 = ((mkVLane v 0).eval env).toNat by rw [lane]; omega,
        show (v.eval env).toNat % 2 ^ 128 / 2 ^ 64 % 2 ^ 64 = ((mkVLane v 1).eval env).toNat by rw [lane]; omega]
      exact hm2
  | W256 =>
    simp only [SState.vstore, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨S1, h1, S2, h2, S3, h3, h4⟩ := h
    obtain ⟨hl0, hm1⟩ := hm.store8 hwf h1
    obtain ⟨hl1, hm2⟩ := hm1.store8 hwf h2
    obtain ⟨hl2, hm3⟩ := hm2.store8 hwf h3
    obtain ⟨hl3, hm4⟩ := hm3.store8 hwf h4
    simp only [eval_mkAdd64, Sym.eval] at hl1 hm2 hl2 hm3 hl3 hm4
    have e16 : a.eval env + BitVec.ofNat 64 16 = a.eval env + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 :=
      add_ofNat_add _ 8 8
    have e24 : a.eval env + BitVec.ofNat 64 24 = a.eval env + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 :=
      add_ofNat_add _ 8 16
    have e24' : a.eval env + BitVec.ofNat 64 24 = a.eval env + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 :=
      add_ofNat_add _ 16 8
    -- Each lane's 8 bytes are unchanged by the stores before it.
    rw [loadInt_past_store8 _ _ _ _ (by decide) (by decide)] at hl1
    rw [e16, loadInt_past_store8 _ _ _ _ (by decide) (by decide), ← e16,
      loadInt_past_store8 _ _ _ _ (by decide) (by decide)] at hl2
    rw [e24', loadInt_past_store8 _ _ _ _ (by decide) (by decide), ← e24', e24,
      loadInt_past_store8 _ _ _ _ (by decide) (by decide), ← e24,
      loadInt_past_store8 _ _ _ _ (by decide) (by decide)] at hl3
    refine ⟨?_, ?_⟩
    · obtain ⟨x0, hx0⟩ := Option.isSome_iff_exists.mp hl0
      obtain ⟨x1, hx1⟩ := Option.isSome_iff_exists.mp hl1
      obtain ⟨x2, hx2⟩ := Option.isSome_iff_exists.mp hl2
      obtain ⟨x3, hx3⟩ := Option.isSome_iff_exists.mp hl3
      have h01 := loadInt_add _ _ 8 8 hx0 hx1
      have h23 := loadInt_add _ _ 8 8 hx2 (by rw [← e24']; exact hx3)
      rw [show AvxWidth.W256.bytes = 16 + 16 from rfl, loadInt_add _ _ 16 16 h01 h23]
      rfl
    · rw [storeInt_toInt, show AvxWidth.W256.bytes = 32 from rfl, storeInt_lanes4, toNat_vlow]
      simp only [AvxWidth.bits]
      rw [show (v.eval env).toNat % 2 ^ 256 % 2 ^ 64 = ((mkVLane v 0).eval env).toNat by rw [lane]; omega,
        show (v.eval env).toNat % 2 ^ 256 / 2 ^ 64 % 2 ^ 64 = ((mkVLane v 1).eval env).toNat by rw [lane]; omega,
        show (v.eval env).toNat % 2 ^ 256 / 2 ^ 128 % 2 ^ 64 = ((mkVLane v 2).eval env).toNat by rw [lane]; omega,
        show (v.eval env).toNat % 2 ^ 256 / 2 ^ 192 % 2 ^ 64 = ((mkVLane v 3).eval env).toNat by rw [lane]; omega]
      exact hm4
  | W512 => simp [SState.vstore] at h

/-! ## Registers -/

/-- The register of an index. -/
def _root_.RegMm.ofIdx (i : Nat) : RegMm := (allMms[i]?).getD .mm0

omit [Labels] in
theorem _root_.RegMm.ofIdx_idx (r : RegMm) : RegMm.ofIdx r.idx = r := by
  cases r <;> rfl

omit [Labels] in
theorem _root_.RegMm.idx_inj {r r' : RegMm} (h : r.idx = r'.idx) : r = r' := by
  rw [← RegMm.ofIdx_idx r, h, RegMm.ofIdx_idx]

omit [Labels] in
theorem _root_.RegMm.idx_lt (r : RegMm) : r.idx < 32 := by
  cases r <;> decide

omit [Labels] in
theorem SState.vreg_setVReg (S : SState) (r r' : RegMm) (v : Option VSym) {u : VSym}
    (h : (S.setVReg r v).vreg r' = some u) : (r' = r ∧ v = some u) ∨ (r' ≠ r ∧ S.vreg r' = some u) := by
  unfold SState.vreg SState.setVReg at h
  dsimp only at h
  rw [List.getElem?_set] at h
  have hl : 32 ≤ (S.vregs ++ List.replicate (32 - S.vregs.length) none).length := by simp; omega
  have hlt := RegMm.idx_lt r
  by_cases hr : r.idx = r'.idx
  · simp only [hr, show r'.idx < (S.vregs ++ List.replicate (32 - S.vregs.length) none).length by
      rw [← hr]; omega, ↓reduceIte, Option.getD_some] at h
    exact Or.inl ⟨(RegMm.idx_inj hr).symm, h⟩
  · simp only [hr, ↓reduceIte] at h
    refine Or.inr ⟨fun he => hr (he ▸ rfl), ?_⟩
    unfold SState.vreg
    rw [List.getElem?_append] at h
    split at h
    · exact h
    · rw [List.getElem?_replicate] at h
      split at h <;> simp at h

omit [Labels] in
theorem vlow_vext (w : AvxWidth) (x : w.type) : vlow w (vext w x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_vlow, vext, BitVec.toNat_setWidth_of_le (by cases w <;> decide), Nat.mod_eq_of_lt x.isLt]

/-- **A vector register write is Kraken's**, of a value already zero-extended. -/
theorem Match.setVReg (hm : Match env S m) {w : AvxWidth} (r : AvxReg w) {u : VSym} {x : w.type}
    (hu : u.eval env = vext w x) : Match env (S.setVReg r.base (some u)) (m.setAvxReg r x) where
  regs := hm.regs
  flags := hm.flags
  regions := hm.regions
  mem := hm.mem
  labels := hm.labels
  bounds := hm.bounds
  aliases := hm.aliases
  outside := hm.outside
  known := hm.known
  aligned := hm.aligned
  vregs r' v' h := by
    rcases S.vreg_setVReg r.base r' (some u) h with ⟨rfl, hv⟩ | ⟨hne, hv⟩
    · cases hv
      show (m.zmms.set r x).get512 r.base = _
      rw [hu]
      cases r with
      | zmm r =>
        show (m.zmms.set512 r x).get512 r = _
        rw [get512_set512_self]
        simp [vext]
      | ymm r => exact get512_set512_self _ _ _
      | xmm r => exact get512_set512_self _ _ _
    · show (m.zmms.set r x).get512 r' = _
      cases r with
      | zmm r => exact (get512_set512_ne _ _ (Ne.symm hne)).trans (hm.vregs r' v' hv)
      | ymm r => exact (get512_set512_ne _ _ (Ne.symm hne)).trans (hm.vregs r' v' hv)
      | xmm r => exact (get512_set512_ne _ _ (Ne.symm hne)).trans (hm.vregs r' v' hv)

/-! ## Operands -/

/-- **A vector register or memory operand is Kraken's** (unaligned): its value is the low `w` bits of the symbolic
value read. -/
theorem Match.vread (hm : Match env S m) (hwf : env.WF) {w : AvxWidth} {o : AvxRegOrMem w} {v : VSym}
    (h : S.vread o = some v) (p : Std.Rco Int64) {ret : w.type → MachineData → Effects}
    {post : MachineState → Prop} (hret : (ret (vlow w (v.eval env)) m).All post) :
    (o.interp m p ret).All post := by
  cases o with
  | avx r =>
    show (ret ((m.zmms.get512 r.base).take w.bits) m).All post
    rw [hm.vregs _ _ h]
    exact hret
  | mem a =>
    simp only [SState.vread, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨xa, hxa, hv⟩ := h
    have hl := hm.vload hwf hv
    show (m.loadAvx _ w ret false).All post
    unfold MachineData.loadAvx
    rw [hm.addr hxa p]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [Effects.All_require_read_access, hl]
    show (ret (BitVec.ofInt w.bits ((vlow w (v.eval env)).toNat : Int)) m).All post
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hret

/-- **A vector write to a destination is Kraken's** (unaligned), of a value already zero-extended. -/
theorem Match.vwrite (hm : Match env S m) (hwf : env.WF) {w : AvxWidth} {d : AvxDst w} {u : VSym}
    {S' : SState} (h : S.vwrite d u = some S') {x : w.type} (hu : u.eval env = vext w x)
    (p : Std.Rco Int64) {next : MachineData → Effects} {post : MachineState → Prop}
    (hnext : ∀ m', Match env S' m' → (next m').All post) :
    (m.setAvx d x p next).All post := by
  cases d with
  | avx r =>
    cases h
    exact hnext _ (hm.setVReg r hu)
  | mem a =>
    simp only [SState.vwrite, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨xa, hxa, hs⟩ := h
    obtain ⟨hl, hm'⟩ := hm.vstore hwf hs
    rw [hu, vlow_vext] at hm'
    show (m.storeAvx _ x next false).All post
    unfold MachineData.storeAvx
    rw [hm.addr hxa p]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [Effects.All_require_write_access]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hl
    rw [hy]
    exact hnext _ hm'

/-! ## Alignment -/

/-- **An alignment the machine state satisfies** may be added. -/
theorem Match.withAlign (hm : Match env S m) {r k : Nat} (h : (env.base r).toNat % 2 ^ k = 0) :
    Match env (S.withAlign r k) m :=
  { hm with
    aligned := fun r' k' hr => by
      rcases List.mem_cons.mp hr with hr | hr
      · cases hr
        exact h
      · exact hm.aligned r' k' hr }

/-- An access the symbolic executor finds aligned is aligned. -/
theorem Match.aligned_ok (hm : Match env S m) (hwf : env.WF) {a : Sym} {n : Nat} (hn : 0 < n)
    (h : S.aligned a n = true) :
    isAligned n (a.eval env) = true := by
  unfold SState.aligned at h
  split at h
  · rename_i r o hacc
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
    obtain ⟨ho, ⟨r', k⟩, hmem, hrk⟩ := h
    obtain ⟨rfl, hk⟩ := hrk
    obtain ⟨b, sz, hb, hle, ha⟩ := hm.access hacc
    have hbase := hm.aligned _ k hmem
    rw [Env.base_eq hb] at hbase
    have hnw := hwf.noWrap _ _ _ hb
    unfold isAligned
    rw [ha, toNat_add_ofNat _ _ (by omega)]
    simp only [beq_iff_eq]
    have hd : n ∣ b.toNat := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hk) (Nat.dvd_of_mod_eq_zero hbase)
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add hd (Nat.dvd_of_mod_eq_zero ho))
  · cases h

/-- **An operand of an aligned move is Kraken's.** -/
theorem Match.vreadA (hm : Match env S m) (hwf : env.WF) {w : AvxWidth} {o : AvxRegOrMem w} {v : VSym}
    (h : S.vreadA o = some v) (p : Std.Rco Int64) {ret : w.type → MachineData → Effects}
    {post : MachineState → Prop} (hret : (ret (vlow w (v.eval env)) m).All post) :
    (o.interp m p ret (checkAlign := true)).All post := by
  cases o with
  | avx r => exact hm.vread hwf (show S.vread (AvxRegOrMem.avx r) = some v from h) p hret
  | mem a =>
    simp only [SState.vreadA, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨xa, hxa, hv⟩ := h
    split at hv
    · rename_i hal
      have hl := hm.vload hwf hv
      show (m.loadAvx _ w ret true).All post
      unfold MachineData.loadAvx
      rw [hm.addr hxa p, hm.aligned_ok hwf (by cases w <;> decide) hal]
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [Effects.All_require_read_access, hl]
      show (ret (BitVec.ofInt w.bits ((vlow w (v.eval env)).toNat : Int)) m).All post
      rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact hret
    · cases hv

/-- **A destination of an aligned move is Kraken's**, of a value already zero-extended. -/
theorem Match.vwriteA (hm : Match env S m) (hwf : env.WF) {w : AvxWidth} {d : AvxDst w} {u : VSym}
    {S' : SState} (h : S.vwriteA d u = some S') {x : w.type} (hu : u.eval env = vext w x)
    (p : Std.Rco Int64) {next : MachineData → Effects} {post : MachineState → Prop}
    (hnext : ∀ m', Match env S' m' → (next m').All post) :
    (m.setAvx d x p next (checkAlign := true)).All post := by
  cases d with
  | avx r =>
    cases h
    exact hnext _ (hm.setVReg r hu)
  | mem a =>
    simp only [SState.vwriteA, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨xa, hxa, hs⟩ := h
    split at hs
    · rename_i hal
      obtain ⟨hl, hm'⟩ := hm.vstore hwf hs
      rw [hu, vlow_vext] at hm'
      show (m.storeAvx _ x next true).All post
      unfold MachineData.storeAvx
      rw [hm.addr hxa p, hm.aligned_ok hwf (by cases w <;> decide) hal]
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [Effects.All_require_write_access]
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hl
      rw [hy]
      exact hnext _ hm'
    · cases hs

/-! ## Instructions -/

/-- **A vector instruction is sound**: where the symbolic executor steps it, the machine reaches a state the
result describes, at the pc it says. -/
@[expose] def AvxOk (env : Env) {w : AvxWidth} (op : AvxOperation w) : Prop :=
  ∀ (S S' : SState) (x : Exit) (m : MachineData) (p : Std.Rco Int64), env.WF → Match env S m →
    stepAvx op S = some (S', x) →
    (op.interp p m (fun m' => .done ⟨m', p.upper⟩)).All
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st)

theorem immByte_spec {c : ConstExpr} {n : Nat} (h : immByte c = some n) (p : Std.Rco Int64) :
    (c.interp p).toBitVec.take 8 = BitVec.ofNat 8 n := by
  cases c <;> simp [immByte, constInt] at h
  subst h
  simp [ConstExpr.interp, BitVec.ofNat_toNat]

omit [Labels] in
theorem immByte_lt {c : ConstExpr} {n : Nat} (h : immByte c = some n) : n < 256 := by
  cases c <;> simp [immByte, constInt] at h
  subst h
  exact BitVec.isLt _

theorem immByte_toNat {c : ConstExpr} {n : Nat} (h : immByte c = some n) (p : Std.Rco Int64) :
    ((c.interp p).toBitVec.take 8).toNat = n := by
  rw [immByte_spec h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (immByte_lt h)]

/-- A move. -/
theorem vmov_ok {w : AvxWidth} (dst : AvxDst w) (src : AvxRegOrMem w) {S S' : SState} {x : Exit}
    {m : MachineData} (p : Std.Rco Int64) (hwf : env.WF) (hm : Match env S m)
    (h : Step.vmov dst src S = some (S', x)) :
    (src.interp m p (fun v m => m.setAvx dst v p (fun m' => .done ⟨m', p.upper⟩))).All
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [Step.vmov, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, S1, hw, hf⟩ := h
  cases hf
  exact hm.vread hwf hv p (hm.vwrite hwf hw rfl p fun _ h' => done_fall h')

/-- An aligned move. -/
theorem vmovA_ok {w : AvxWidth} (dst : AvxDst w) (src : AvxRegOrMem w) {S S' : SState} {x : Exit}
    {m : MachineData} (p : Std.Rco Int64) (hwf : env.WF) (hm : Match env S m)
    (h : Step.vmovA dst src S = some (S', x)) :
    (src.interp m p (checkAlign := true)
      (fun v m => m.setAvx dst v p (checkAlign := true) (fun m' => .done ⟨m', p.upper⟩))).All
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [Step.vmovA, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, S1, hw, hf⟩ := h
  cases hf
  exact hm.vreadA hwf hv p (hm.vwriteA hwf hw rfl p fun _ h' => done_fall h')

/-- A binary operation whose value is `F` of the operands. -/
theorem vbin_ok (op : VBin) {w : AvxWidth} (F : w.type → w.type → w.type)
    (hF : ∀ x y, op.apply w x y = vext w (F (vlow w x) (vlow w y))) (dst : AvxDst w) (a b : AvxRegOrMem w)
    {S S' : SState} {x : Exit} {m : MachineData} (p : Std.Rco Int64) (hwf : env.WF) (hm : Match env S m)
    (h : Step.vbin op dst a b S = some (S', x)) :
    (b.interp m p (fun vb m => a.interp m p (fun va m =>
      m.setAvx dst (F va vb) p (fun m' => .done ⟨m', p.upper⟩)))).All
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [Step.vbin, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨vb, hb, va, ha, S1, hw, hf⟩ := h
  cases hf
  exact hm.vread hwf hb p (hm.vread hwf ha p (hm.vwrite hwf hw (hF _ _) p fun _ h' => done_fall h'))

/-- A unary operation whose value is `F` of the operand. -/
theorem vun_ok (op : VUn) {w : AvxWidth} (F : w.type → w.type)
    (hF : ∀ x, op.apply w x = vext w (F (vlow w x))) (dst : AvxDst w) (a : AvxRegOrMem w)
    {S S' : SState} {x : Exit} {m : MachineData} (p : Std.Rco Int64) (hwf : env.WF) (hm : Match env S m)
    (h : Step.vun op dst a S = some (S', x)) :
    (a.interp m p (fun va m => m.setAvx dst (F va) p (fun m' => .done ⟨m', p.upper⟩))).All
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [Step.vun, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨va, ha, S1, hw, hf⟩ := h
  cases hf
  exact hm.vread hwf ha p (hm.vwrite hwf hw (hF _) p fun _ h' => done_fall h')

omit [Labels] in
theorem get512_foldl_mem (g : BitVec 512 → BitVec 512) (r : RegMm) :
    ∀ (l : List RegMm) (z : RegZmms), l.Nodup → r ∈ l →
      (l.foldl (fun s r => s.set512 r (g (s.get512 r))) z).get512 r = g (z.get512 r)
  | [], _, _, h => nomatch h
  | x :: xs, z, hnd, hr => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hr with rfl | hm
    · rw [get512_foldl_not_mem g r xs _ (List.nodup_cons.mp hnd).1, get512_set512_self]
    · have hne : x ≠ r := fun he => (List.nodup_cons.mp hnd).1 (he ▸ hm)
      rw [get512_foldl_mem g r xs _ (List.nodup_cons.mp hnd).2 hm, get512_set512_ne _ _ hne]
where
  get512_foldl_not_mem (g : BitVec 512 → BitVec 512) (r : RegMm) :
      ∀ (l : List RegMm) (z : RegZmms), r ∉ l →
        (l.foldl (fun s r => s.set512 r (g (s.get512 r))) z).get512 r = z.get512 r
    | [], _, _ => rfl
    | x :: xs, z, hr => by
      rw [List.foldl_cons, get512_foldl_not_mem g r xs _ (fun h => hr (List.mem_cons_of_mem _ h)),
        get512_set512_ne _ _ (fun he => hr (by subst he; exact List.mem_cons_self))]

omit [Labels] in
theorem get512_zeroUpper (z : RegZmms) (r : RegMm) :
    z.zeroUpper.get512 r = if r.idx < 16 then vext .W128 (vlow .W128 (z.get512 r)) else z.get512 r := by
  unfold RegZmms.zeroUpper
  by_cases hr : r.idx < 16
  · have h := get512_foldl_mem (fun x => (x.take 128).zeroExtend 512) r
      [RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13,
        .mm14, .mm15] z (by decide)
      (by cases r <;> first
        | exact absurd hr (by decide)
        | simp only [List.mem_cons, reduceCtorEq, true_or, or_true, false_or])
    rw [h]
    simp only [hr, ↓reduceIte]
    rfl
  · have h := get512_foldl_mem.get512_foldl_not_mem (fun x => (x.take 128).zeroExtend 512) r
      [RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13,
        .mm14, .mm15] z
      (by cases r <;> first
        | exact absurd (by decide) hr
        | simp only [List.mem_cons, reduceCtorEq, or_false, List.not_mem_nil, not_false_eq_true])
    rw [h]
    simp only [hr, ↓reduceIte]

/-- `VZEROUPPER`. -/
theorem ok_vzeroupper {w : AvxWidth} : AvxOk env (w := w) .vzeroupper := by
  intro S S' x m p _ hm h
  cases h
  refine done_fall ?_
  exact { regs := hm.regs, flags := hm.flags, regions := hm.regions, mem := hm.mem, labels := hm.labels,
          bounds := hm.bounds, aliases := hm.aliases, outside := hm.outside, known := hm.known,
          aligned := hm.aligned, vregs := fun r v hv => by
            show m.zmms.zeroUpper.get512 r = _
            rw [get512_zeroUpper]
            unfold SState.vreg at hv
            simp only [List.getElem?_mapIdx] at hv
            cases hl : S.vregs[r.idx]? with
            | none => rw [hl] at hv; cases hv
            | some o =>
              rw [hl] at hv
              have hvo := hm.vregs r
              unfold SState.vreg at hvo
              rw [hl] at hvo
              by_cases hr : r.idx < 16
              · simp only [hr, ↓reduceIte, Option.map_some, Option.getD_some] at hv
                cases o with
                | none => cases hv
                | some u =>
                  cases hv
                  simp only [hr, ↓reduceIte, hvo u rfl]
                  rfl
              · simp only [hr, ↓reduceIte, Option.map_some, Option.getD_some] at hv
                simp only [hr, ↓reduceIte]
                exact hvo v hv }

/-- Every vector instruction the executor steps is sound. -/
theorem avxOp_ok {w : AvxWidth} (op : AvxOperation w) : AvxOk env op := by
  intro S S' x m p hwf hm h
  cases op with
  | vmovdqu dst src => exact vmov_ok dst src p hwf hm h
  | vmovups dst src => exact vmov_ok dst src p hwf hm h
  | vmovdqa dst src => exact vmovA_ok dst src p hwf hm h
  | vmovaps dst src => exact vmovA_ok dst src p hwf hm h
  | vpand dst a b => exact vbin_ok .and (· &&& ·) (fun _ _ => rfl) dst a b p hwf hm h
  | vpandn dst a b => exact vbin_ok .andn (fun x y => ~~~x &&& y) (fun _ _ => rfl) dst a b p hwf hm h
  | vpor dst a b => exact vbin_ok .or (· ||| ·) (fun _ _ => rfl) dst a b p hwf hm h
  | vpxor dst a b => exact vbin_ok .xor (· ^^^ ·) (fun _ _ => rfl) dst a b p hwf hm h
  | vxorps dst a b => exact vbin_ok .xor (· ^^^ ·) (fun _ _ => rfl) dst a b p hwf hm h
  | vpunpcklbw dst a b => exact vbin_ok (.unpack 8 false) _ (fun _ _ => rfl) dst a b p hwf hm h
  | vpunpckhbw dst a b => exact vbin_ok (.unpack 8 true) _ (fun _ _ => rfl) dst a b p hwf hm h
  | vpunpcklwd dst a b => exact vbin_ok (.unpack 16 false) _ (fun _ _ => rfl) dst a b p hwf hm h
  | vpunpckhwd dst a b => exact vbin_ok (.unpack 16 true) _ (fun _ _ => rfl) dst a b p hwf hm h
  | vpunpckldq dst a b => exact vbin_ok (.unpack 32 false) _ (fun _ _ => rfl) dst a b p hwf hm h
  | vpunpckhdq dst a b => exact vbin_ok (.unpack 32 true) _ (fun _ _ => rfl) dst a b p hwf hm h
  | vpunpcklqdq dst a b => exact vbin_ok (.unpack 64 false) _ (fun _ _ => rfl) dst a b p hwf hm h
  | vpunpckhqdq dst a b => exact vbin_ok (.unpack 64 true) _ (fun _ _ => rfl) dst a b p hwf hm h
  | vmovlhps dst a b => exact vbin_ok (.unpack 64 false) _ (fun _ _ => rfl) dst a b p hwf hm h
  | vpaddq dst a b => exact vbin_ok .addq _ (fun _ _ => rfl) dst a b p hwf hm h
  | vpshufb dst a b => exact vbin_ok .shuffleBytes _ (fun _ _ => rfl) dst a b p hwf hm h
  | vperm2i128 dst a b imm =>
    simp only [stepAvx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    exact vbin_ok (.permute128 n) (fun x y => BitVec.permute128 x y ((imm.interp p).toBitVec.take 8))
      (fun _ _ => by simp only [VBin.apply, immByte_spec hn]) dst a b p hwf hm h
  | vpclmulqdq dst a b imm =>
    simp only [stepAvx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    exact vbin_ok (.clmul n) (fun x y => BitVec.clmulLanes x y ((imm.interp p).toBitVec.take 8))
      (fun _ _ => by simp only [VBin.apply, immByte_spec hn]) dst a b p hwf hm h
  | vgf2p8affineqb dst a b imm =>
    simp only [stepAvx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    exact vbin_ok (.gf2p8affine n) (fun x y => BitVec.gf2p8affine x y ((imm.interp p).toBitVec.take 8))
      (fun _ _ => by simp only [VBin.apply, immByte_spec hn]) dst a b p hwf hm h
  | vpblendw dst a b imm =>
    simp only [stepAvx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    exact vbin_ok (.blendWords n) (fun x y => x.blendWords y ((imm.interp p).toBitVec.take 8))
      (fun _ _ => by simp only [VBin.apply, immByte_spec hn]) dst a b p hwf hm h
  | vpsllq dst a imm =>
    simp only [stepAvx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    exact vun_ok (.shlq n) (fun x => x.mapLanes 64 (fun v => if ((imm.interp p).toBitVec.take 8).toNat < 64
      then v <<< ((imm.interp p).toBitVec.take 8).toNat else 0#64))
      (fun _ => by simp only [VUn.apply, immByte_toNat hn]) dst a p hwf hm h
  | vpsrlq dst a imm =>
    simp only [stepAvx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    exact vun_ok (.shrq n) (fun x => x.mapLanes 64 (fun v => if ((imm.interp p).toBitVec.take 8).toNat < 64
      then v >>> ((imm.interp p).toBitVec.take 8).toNat else 0#64))
      (fun _ => by simp only [VUn.apply, immByte_toNat hn]) dst a p hwf hm h
  | vpslldq dst a imm =>
    simp only [stepAvx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    exact vun_ok (.shlBytes n) (fun x => x.shiftBytesLeft ((imm.interp p).toBitVec.take 8).toNat)
      (fun _ => by simp only [VUn.apply, immByte_toNat hn]) dst a p hwf hm h
  | vpshufd dst a imm =>
    simp only [stepAvx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    exact vun_ok (.shuffleDwords n) (fun x => x.shuffleDwords ((imm.interp p).toBitVec.take 8))
      (fun _ => by simp only [VUn.apply, immByte_spec hn]) dst a p hwf hm h
  | vpermq dst a imm =>
    simp only [stepAvx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    exact vun_ok (.permq n) (fun x => BitVec.ofLanes _ 64 fun i => x.lane 64
      ((((imm.interp p).toBitVec.take 8).toNat >>> (2 * i)) % 4))
      (fun _ => by simp only [VUn.apply, immByte_toNat hn]) dst a p hwf hm h
  | vzeroupper => exact ok_vzeroupper S S' x m p hwf hm h
  | _ => cases h

end

end X86.Sym
