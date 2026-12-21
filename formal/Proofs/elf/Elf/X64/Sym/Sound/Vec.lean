module

public import Elf.X64.Sym.Operand
public import Elf.X64.Sym.VecMem

/-!
# Vector instructions are sound

`AvxOk env op`: from any state the symbolic step of the vector instruction `op` describes,
Kraken's semantics of `op` ends where the step says. The vector register file is Kraken's
(`Match.setVReg`, `Match.zeroUpper`), as are the vector operands (`Match.readV`), the VEX writes
that clear the bits above their width (`Match.writeV`) and the legacy SSE writes that keep them
(`Match.writeLegacy`). An instruction of two sources and a VEX write is sound when its lanes are
the executor's (`vex2_ok`); its lanes come from `NativeRustcX64.Sym.Lanes`.
-/

namespace NativeRustcX64.Sym

public section

/-! ## Kraken's vector register file -/

theorem get512_set512 (s : RegZmms) (r r' : RegMm) (v : BitVec 512) :
    (s.set512 r v).get512 r' = if r = r' then v else s.get512 r' := by
  cases r <;> cases r' <;> rfl

/-- The registers a fold of updates of some registers gives, each update idempotent. -/
theorem get512_foldl (g : BitVec 512 → BitVec 512) (hg : ∀ x, g (g x) = g x) (r : RegMm) :
    ∀ (L : List RegMm) (s : RegZmms),
      (L.foldl (fun s r => s.set512 r (g (s.get512 r))) s).get512 r =
        if L.any (fun a => decide (a = r)) then g (s.get512 r) else s.get512 r
  | [], s => rfl
  | a :: L, s => by
    rw [List.foldl_cons, get512_foldl g hg r L, get512_set512, List.any_cons]
    by_cases ha : a = r
    · subst ha
      cases L.any fun b => decide (b = a) <;> simp [hg]
    · simp only [ha, ↓reduceIte, decide_false, Bool.false_or]

theorem low16_eq (r : RegMm) :
    [RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12,
      .mm13, .mm14, .mm15].any (fun a => decide (a = r)) = r.low16 := by
  cases r <;> rfl

theorem get512_zeroUpper (s : RegZmms) (r : RegMm) :
    s.zeroUpper.get512 r =
      if r.low16 then ((s.get512 r).take 128).zeroExtend 512 else s.get512 r := by
  unfold RegZmms.zeroUpper
  rw [get512_foldl (fun x => (x.take 128).zeroExtend 512) (fun x => by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.take, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', Nat.zero_add]
    cases decide (i < 128) <;> simp)]
  rw [low16_eq]

/-! ## The symbolic register file -/

theorem vlookup_filter (r r' : RegMm) (h : r ≠ r') :
    ∀ l : List (RegMm × List Sym), vlookup r' (l.filter fun e => !decide (e.1 = r)) = vlookup r' l
  | [] => rfl
  | (r'', ls) :: l => by
    rw [List.filter_cons]
    by_cases h' : r'' = r
    · simp only [h', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, vlookup, h]
      exact vlookup_filter r r' h l
    · simp only [h', decide_false, Bool.not_false, ↓reduceIte, vlookup]
      split
      · rfl
      · exact vlookup_filter r r' h l

theorem SState.vreg_setVReg (S : SState) (r r' : RegMm) (ls : List Sym) :
    (S.setVReg r ls).vreg r' = if r = r' then some ls else S.vreg r' := by
  unfold SState.vreg SState.setVReg
  simp only [vlookup]
  split
  · rfl
  · rename_i h
    exact vlookup_filter r r' h _

theorem vlookup_map (f : RegMm → List Sym → List Sym) (r : RegMm) :
    ∀ l : List (RegMm × List Sym),
      vlookup r (l.map fun e => (e.1, f e.1 e.2)) = (vlookup r l).map (f r)
  | [] => rfl
  | (r', ls) :: l => by
    simp only [List.map_cons, vlookup]
    split
    · rename_i h
      subst h
      rfl
    · exact vlookup_map f r l

variable [Labels] {env : Env} {S : SState} {m : MachineData}

/-- **A vector register write is Kraken's.** -/
theorem Match.setVReg (hm : Match env S m) (r : RegMm) {ls : List Sym} {x : BitVec 512}
    (hx : VecOk env ls x) : Match env (S.setVReg r ls) { m with zmms := m.zmms.set512 r x } :=
  { hm with
    vregs := fun r' ls' h => by
      rw [SState.vreg_setVReg] at h
      show VecOk env ls' ((m.zmms.set512 r x).get512 r')
      rw [get512_set512]
      by_cases hr : r = r'
      · rw [ite_pos hr] at h ⊢
        cases h
        exact hx
      · rw [ite_neg hr] at h ⊢
        exact hm.vregs r' ls' h }

/-- **A vector register's lanes the machine state has** may be added, e.g. at the start of a block
that reads a register it does not write first. -/
theorem Match.withVReg (hm : Match env S m) (r : RegMm) {ls : List Sym}
    (hx : VecOk env ls (m.zmms.get512 r)) : Match env (S.setVReg r ls) m :=
  { hm with
    vregs := fun r' ls' h => by
      rw [SState.vreg_setVReg] at h
      by_cases hr : r = r'
      · rw [ite_pos hr] at h
        cases h
        subst hr
        exact hx
      · rw [ite_neg hr] at h
        exact hm.vregs r' ls' h }

/-- The environment's register `r` has the atoms `Sym.vreg r j` as its lanes. -/
theorem vecOk_vreg (r : RegMm) : VecOk env (mkLanes 8 (Sym.vreg r)) (env.zmms r) :=
  VecOk.mkLanes 8 rfl fun _ _ => rfl

/-- **`VZEROUPPER` is Kraken's.** -/
theorem Match.zeroUpper (hm : Match env S m) :
    Match env S.zeroUpper { m with zmms := m.zmms.zeroUpper } :=
  { hm with
    vregs := fun r ls h => by
      have hmap := vlookup_map (fun r ls => if r.low16 then ls.take 2 else ls) r S.vregs
      change vlookup r (S.vregs.map fun e => (e.1, if e.1.low16 then e.2.take 2 else e.2)) =
        some ls at h
      rw [hmap] at h
      obtain ⟨ls₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp h
      have hv := hm.vregs r ls₀ h₀
      show VecOk env _ (m.zmms.zeroUpper.get512 r)
      rw [get512_zeroUpper]
      by_cases hr : r.low16 = true
      · rw [ite_pos hr, ite_pos hr]
        intro j hj
        by_cases hj2 : j < 2
        · rw [← show vlaneAt ls₀ j = vlaneAt (ls₀.take 2) j by
            unfold vlaneAt
            simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj2, ↓reduceIte],
            ← hv j hj]
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [getLsbD_lane64, BitVec.take, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
            BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and,
            show 64 * j + i < 128 by omega, show 64 * j + i < 512 by omega]
        · rw [vlaneAt_of_length_le (by simp; omega), eval_lit_zero]
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [getLsbD_lane64, BitVec.take, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
            BitVec.getLsbD_extractLsb', hi, decide_true, BitVec.getLsbD_zero,
            show ¬64 * j + i < 128 by omega, decide_false, Bool.false_and, Bool.and_false]
      · rw [ite_neg hr, ite_neg hr]
        exact hv }

/-! ## Vector operands -/

/-- A vector register's lanes, read at its width. -/
theorem Match.getV (hm : Match env S m) {w : AvxWidth} {r : AvxReg w} {ls : List Sym}
    (h : S.vreg r.base = some ls) : VecOk env ls (m.zmms.get r) :=
  (hm.vregs r.base ls h).take w

/-- **An aligned access is aligned**: an access of `n` bytes, `n` a power of two, that the
executor places aligned (`SState.alignedAt`) is at an address Kraken finds aligned. -/
theorem Match.alignedAt (hm : Match env S m) (hwf : env.WFRo) {a : Sym} {k : Nat}
    (h : S.alignedAt a (2 ^ k) = true) : isAligned (2 ^ k) (a.eval env) = true := by
  unfold SState.alignedAt at h
  cases hacc : S.access a (2 ^ k) with
  | none => rw [hacc] at h; cases h
  | some ro =>
    obtain ⟨r, o⟩ := ro
    rw [hacc] at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨ho, hb⟩ := h
    obtain ⟨b, sz, hbr, hle, hx⟩ := hm.access hacc
    have hbd := hm.bounds _ _ hb
    have hnw := hwf.noWrap r b sz hbr
    have hk : 2 ^ k ≤ 2 ^ 64 := by omega
    have hbase : b.toNat % 2 ^ k = 0 := by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.base_eq hbr,
        BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.toNat_and, BitVec.toNat_ofNat] at hbd
      rw [Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod] at hbd
      omega
    unfold isAligned
    rw [hx, toNat_add_ofNat _ _ (by have := Nat.two_pow_pos k; omega)]
    simp only [beq_iff_eq]
    rw [Nat.add_mod, hbase, ho, Nat.zero_add, Nat.zero_mod]

omit [Labels] in
theorem bytes_pow (w : AvxWidth) : ∃ k, w.bytes = 2 ^ k := by
  cases w
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩

/-- Kraken's alignment check passes on an access the executor allows. -/
theorem check_ok (hm : Match env S m) (hwf : env.WFRo) {w : AvxWidth} {a : Sym} {ca : Bool}
    (h : (!ca || S.alignedAt a w.bytes) = true) :
    (ca && !isAligned w.bytes (a.eval env)) = false := by
  cases ca with
  | false => rfl
  | true =>
    obtain ⟨k, hk⟩ := bytes_pow w
    rw [hk] at h ⊢
    simp only [Bool.not_true, Bool.false_or] at h
    rw [hm.alignedAt hwf h]
    rfl

/-- **A vector operand is Kraken's**: its value has the lanes read. -/
theorem Match.readV (hm : Match env S m) (hwf : env.WFRo) {w : AvxWidth} {o : AvxRegOrMem w}
    {ca : Bool} {ls : List Sym} (h : S.readV o ca = some ls) (p : Std.Rco Int64)
    {ret : w.type → MachineData → Effects} {post : MachineState → Prop}
    (hret : ∀ x : w.type, VecOk env ls x → (ret x m).All post) :
    (o.interp m p ret ca).All post := by
  cases o with
  | avx r => exact hret _ (hm.getV h)
  | mem a =>
    simp only [SState.readV, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨xa, hxa, hl⟩ := h
    split at hl
    · rename_i hc
      obtain ⟨hlen, hld⟩ := hm.loadV hwf hl
      have hA := hm.addr hxa p
      show (m.loadAvx _ w ret ca).All post
      unfold MachineData.loadAvx
      rw [hA, check_ok hm hwf hc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Effects.All_require_read_access, bytes_eq_lanes, hld]
      exact hret _ (vecOk_ofInt (by rw [bits_eq_lanes]; omega) ls)
    · cases hl

/-- The store of a vector's lanes. -/
theorem storeAvx_All (hm : Match env S m) (hwf : env.WFRo) {w : AvxWidth} {a : Sym} {ca : Bool}
    (hc : (!ca || S.alignedAt a w.bytes) = true)
    {ls : List Sym} {S' : SState} (hs : S.storeV a (mkLanes (vlanes w) (vlaneAt ls)) = some S')
    {x : w.type} (hx : VecOk env ls x) {ret : MachineData → Effects} {post : MachineState → Prop}
    (hret : ∀ m', Match env S' m' → (ret m').All post) :
    (m.storeAvx (a.eval env) x ret ca).All post := by
  obtain ⟨hsome, hm'⟩ := Match.storeV hwf hm hs (by rw [length_mkLanes]; cases w <;> decide)
  unfold MachineData.storeAvx
  rw [check_ok hm hwf hc]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Effects.All_require_write_access]
  rw [length_mkLanes] at hsome hm'
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
  rw [bytes_eq_lanes, hy]
  apply hret
  rw [storeInt_toInt _ _ _ (by rw [bits_eq_lanes]; omega) x,
    toNat_of_vecOk (hx.fit (vlanes w) (bits_eq_lanes w)) (by rw [bits_eq_lanes]; omega)
      (by rw [length_mkLanes, bits_eq_lanes]; exact Nat.le_refl _)]
  exact hm'

/-- **A VEX register write is Kraken's**: the bits above the width cleared. -/
theorem Match.setAvxReg (hm : Match env S m) {w : AvxWidth} (r : AvxReg w) {ls : List Sym}
    {v : w.type} (hv : VecOk env ls v) (hl : ls.length ≤ vlanes w) :
    Match env (S.setVReg r.base ls) (m.setAvxReg r v) := by
  cases r with
  | xmm r => exact hm.setVReg r (VecOk.zeroExtend (w := .W128) hv hl)
  | ymm r => exact hm.setVReg r (VecOk.zeroExtend (w := .W256) hv hl)
  | zmm r => exact hm.setVReg r hv

/-- **A VEX write is Kraken's**: a register's bits above the width are cleared. -/
theorem Match.writeV (hm : Match env S m) (hwf : env.WFRo) {w : AvxWidth} {d : AvxDst w}
    {ca : Bool} {ls : List Sym} {S' : SState} (h : S.writeV d ls ca = some S') {x : w.type}
    (hx : VecOk env ls x) (p : Std.Rco Int64) {next : MachineData → Effects}
    {post : MachineState → Prop} (hnext : ∀ m', Match env S' m' → (next m').All post) :
    (m.setAvx d x p next ca).All post := by
  cases d with
  | avx r =>
    cases h
    exact hnext _ (hm.setAvxReg r (hx.fit (vlanes w) (bits_eq_lanes w))
      (by rw [length_mkLanes]; exact Nat.le_refl _))
  | mem a =>
    simp only [SState.writeV, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨xa, hxa, hs⟩ := h
    split at hs
    · rename_i hc
      show (m.storeAvx _ x next ca).All post
      rw [hm.addr hxa p]
      exact storeAvx_All hm hwf hc hs hx hnext
    · cases hs

/-- **A legacy SSE write is Kraken's**: a register's bits above the width are kept. -/
theorem Match.writeLegacy (hm : Match env S m) (hwf : env.WFRo) {w : AvxWidth} {d : AvxDst w}
    {ca : Bool} {ls : List Sym} {S' : SState} (h : S.writeLegacy d ls ca = some S') {x : w.type}
    (hx : VecOk env ls x) (p : Std.Rco Int64) {next : MachineData → Effects}
    {post : MachineState → Prop} (hnext : ∀ m', Match env S' m' → (next m').All post) :
    (m.setAvxLegacy d x p next ca).All post := by
  cases d with
  | avx r =>
    simp only [SState.writeLegacy, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨old, hold, rfl⟩ := h
    apply hnext
    have ho := hm.vregs r.base old hold
    cases r with
    | zmm r =>
      refine hm.setVReg r fun j hj => ?_
      rw [vlaneAt_append_drop _ _ _ (length_mkLanes _ _), ite_pos (by
        show j < 8
        omega)]
      exact hx.fit 8 rfl j hj
    | ymm r => exact hm.setVReg r (VecOk.replaceLow (w := .W256) hx ho)
    | xmm r => exact hm.setVReg r (VecOk.replaceLow (w := .W128) hx ho)
  | mem a =>
    simp only [SState.writeLegacy, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨xa, hxa, hs⟩ := h
    split at hs
    · rename_i hc
      show (m.storeAvx _ x next ca).All post
      rw [hm.addr hxa p]
      exact storeAvx_All hm hwf hc hs hx hnext
    · cases hs

/-! ## Instructions -/

/-- **A vector instruction is sound**: from a state `S` describes, Kraken's semantics of `op`
(64-bit addresses) ends in a state the symbolic step's `S'` describes, at the pc its exit says. -/
@[expose] def AvxOk (env : Env) {w : AvxWidth} (op : AvxOperation w) : Prop :=
  ∀ (S S' : SState) (x : Exit) (m : MachineData) (p : Std.Rco Int64), env.WFRo → Match env S m →
    stepAvx op S = some (S', x) →
    (op.interp p m (fun m' => .done ⟨m', p.upper⟩)).All
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st)

omit [Labels] in
theorem imm8_spec {c : ConstExpr} {k : BitVec 8} (h : imm8 c = some k) :
    ∃ i : Int64, c = .int64 i ∧ k = i.toBitVec.take 8 := by
  cases c <;> simp [imm8, constInt] at h
  exact ⟨_, rfl, h.symm⟩

/-- **An instruction of two sources and a VEX write** (`src2`, then `src1`, then the write) is
sound when the lanes of its value are the executor's. -/
theorem vex2_ok {w : AvxWidth} (f : w.type → w.type → w.type)
    (F : List Sym → List Sym → List Sym)
    (hF : ∀ (la lb : List Sym) (a b : w.type), VecOk env la a → VecOk env lb b →
      VecOk env (F la lb) (f a b))
    {dst : AvxDst w} {src1 src2 : AvxRegOrMem w} {S S' : SState} {x : Exit} {m : MachineData}
    (hwf : env.WFRo) (hm : Match env S m)
    (h : (do
      let b ← S.readV src2
      let a ← S.readV src1
      let S' ← S.writeV dst (F a b)
      fall S') = some (S', x)) (p : Std.Rco Int64) :
    (src2.interp m p (fun b s => src1.interp s p (fun a s =>
      s.setAvx dst (f a b) p (fun m' => .done ⟨m', p.upper⟩)))).All
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨lb, hb, la, ha, S₁, hS, h⟩ := h
  cases h
  exact hm.readV hwf hb p fun b hb' => hm.readV hwf ha p fun a ha' =>
    hm.writeV hwf hS (hF la lb a b ha' hb') p fun _ hm' => done_fall hm'

/-- `VPADDD`'s lanes. -/
theorem vecOk_paddd {k : Nat} (n : Nat) (hn : k = 64 * n) {la lb : List Sym} {a b : BitVec k}
    (ha : VecOk env la a) (hb : VecOk env lb b) :
    VecOk env (zip32 n (mkBin .add .W32) la lb) (BitVec.packedBinOp 32 (· + ·) a b) :=
  VecOk.ofDwords n hn fun k hk => by
    rw [eval_mkBin]
    show (BitVec.packedBinOp 32 (· + ·) a b).extractLsb' (32 * k) 32 = _
    rw [extractLsb'_packedBinOp 32 _ (by decide) _ a b k (by omega)]
    show dw32 a k + dw32 b k = _
    rw [ha.dw32 (by omega), hb.dw32 (by omega)]
    simp only [BinOp.apply, ext, low]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, show i < 64 by omega, hi, decide_true, Bool.true_and]

/-- The lanes of a map of each dword (`BitVec.mapLanes 32`). -/
theorem vecOk_map32 {k : Nat} (n : Nat) (hn : k = 64 * n) (g : BitVec 32 → BitVec 32)
    (f : Sym → Sym) (hf : ∀ u, ((f u).eval env).setWidth 32 = g ((u.eval env).setWidth 32))
    {la : List Sym} {a : BitVec k} (ha : VecOk env la a) :
    VecOk env (map32 n f la) (a.mapLanes 32 g) :=
  VecOk.ofDwords n hn fun k hk => by
    unfold BitVec.mapLanes
    rw [dw32_ofLanes _ _ (by omega), hf, ← ha.dw32 (by omega)]
    rfl

/-- `PSHUFD`'s lanes. -/
theorem vecOk_shuffleDwords {k : Nat} (n : Nat) (hk : k = 64 * n) (hn : n % 2 = 0)
    (imm : BitVec 8) {la : List Sym} {a : BitVec k} (ha : VecOk env la a) :
    VecOk env (ofDwords n fun i => dword la (4 * (i / 4) + (imm.toNat >>> (2 * (i % 4))) % 4))
      (a.shuffleDwords imm) :=
  VecOk.ofDwords n hk fun k hk => by
    unfold BitVec.shuffleDwords
    rw [dw32_ofLanes _ _ (by omega)]
    exact ha.dw32 (by
      have := Nat.mod_lt (imm.toNat >>> (2 * (k % 4))) (show 0 < 4 by decide)
      omega)

theorem ok_vmov {w : AvxWidth} (dst : AvxDst w) (src : AvxRegOrMem w) (S S' : SState) (x : Exit)
    (m : MachineData) (p : Std.Rco Int64) (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.mov dst src S = some (S', x)) :
    (src.interp m p (fun val s => s.setAvx dst val p (fun m' => .done ⟨m', p.upper⟩))).All
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.mov, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, S₁, hS, h⟩ := h
  cases h
  exact hm.readV hwf hv p fun a ha => hm.writeV hwf hS ha p fun _ hm' => done_fall hm'

theorem ok_movL {w : AvxWidth} (dst : AvxDst w) (src : AvxRegOrMem w) (S S' : SState) (x : Exit)
    (m : MachineData) (p : Std.Rco Int64) (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.movL dst src S = some (S', x)) :
    (src.interp m p (fun val s => s.setAvxLegacy dst val p (fun m' => .done ⟨m', p.upper⟩))).All
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.movL, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, S₁, hS, h⟩ := h
  cases h
  exact hm.readV hwf hv p fun a ha => hm.writeLegacy hwf hS ha p fun _ hm' => done_fall hm'

theorem ok_movA {w : AvxWidth} (legacy : Bool) (dst : AvxDst w) (src : AvxRegOrMem w)
    (S S' : SState) (x : Exit) (m : MachineData) (p : Std.Rco Int64) (hwf : env.WFRo)
    (hm : Match env S m) (h : VStep.movA legacy dst src S = some (S', x)) :
    (src.interp m p (checkAlign := true) (fun val s =>
      (if legacy then s.setAvxLegacy dst val p (checkAlign := true) (fun m' => .done ⟨m', p.upper⟩)
       else s.setAvx dst val p (checkAlign := true) (fun m' => .done ⟨m', p.upper⟩)))).All
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  cases legacy <;>
    simp only [VStep.movA, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h ⊢ <;>
    obtain ⟨v, hv, S₁, hS, h⟩ := h <;>
    cases h
  case true =>
    exact hm.readV hwf hv p fun a ha => hm.writeLegacy hwf hS ha p fun _ hm' => done_fall hm'
  case false =>
    exact hm.readV hwf hv p fun a ha => hm.writeV hwf hS ha p fun _ hm' => done_fall hm'

/-- The lanes of a value of at most 64 bits zero-extended into a vector. -/
theorem vecOk_single {k N : Nat} (hk : k ≤ 64) (hN : 64 ≤ N) (y : BitVec k) (v : Sym)
    (hv : v.eval env = y.zeroExtend 64) : VecOk env [v] (y.zeroExtend N) := by
  intro j hj
  cases j with
  | zero =>
    show _ = v.eval env
    rw [hv]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [getLsbD_lane64, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and, Nat.mul_zero, Nat.zero_add]
    rw [decide_eq_true (show i < N by omega), Bool.true_and]
  | succ j =>
    rw [vlaneAt_of_length_le (by simp), eval_lit_zero]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [getLsbD_lane64, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and, BitVec.getLsbD_zero]
    rw [BitVec.getLsbD_of_ge y _ (by omega), Bool.and_false]

theorem ok_movIn {w : AvxWidth} (n : Width) (dst : AvxReg w) (src : RegOrMem n) (S S' : SState)
    (x : Exit) (m : MachineData) (p : Std.Rco Int64) (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.movIn n dst src S = some (S', x)) :
    (src.interp m p (fun v s => .done ⟨s.setAvxReg dst (v.zeroExtend _), p.upper⟩)).All
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.movIn, Option.bind_eq_bind, Option.bind_eq_some_iff, fall, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨v, hv, rfl, rfl⟩ := h
  refine hm.readRM hwf hv p ?_
  exact done_fall (hm.setAvxReg dst
    (vecOk_single (bits_le n) (by cases w <;> decide) _ _ (by rw [eval_truncTo]; rfl))
    (by rw [List.length_singleton]; cases w <;> decide))

theorem ok_movOut {w : AvxWidth} (n : Width) (dst : Dst n) (src : AvxReg w) (S S' : SState)
    (x : Exit) (m : MachineData) (p : Std.Rco Int64) (hwf : env.WFRo) (hm : Match env S m)
    (h : VStep.movOut n dst src S = some (S', x)) :
    (m.set dst ((m.zmms.get src).take n.bits) p (fun m' => .done ⟨m', p.upper⟩)).All
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.movOut, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ls, hls, S₁, hS, h⟩ := h
  cases h
  have h0 := hm.getV hls 0 (by cases w <;> decide)
  refine hm.writeDst hwf hS ?_ p fun _ hm' => done_fall hm'
  rw [eval_truncTo, ← h0]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := bits_le n
  simp only [low, getLsbD_lane64, BitVec.getLsbD_setWidth, BitVec.take,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add,
    show i < 64 by omega]

theorem ok_movq {w : AvxWidth} (dst src : AvxReg w) (S S' : SState) (x : Exit) (m : MachineData)
    (p : Std.Rco Int64) (hm : Match env S m) (h : VStep.movq dst src S = some (S', x)) :
    (Effects.done ⟨m.setAvxReg dst (((m.zmms.get src).take 64).zeroExtend _), p.upper⟩).All
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [VStep.movq, Option.bind_eq_bind, Option.bind_eq_some_iff, fall, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨ls, hls, rfl, rfl⟩ := h
  have h0 := hm.getV hls 0 (by cases w <;> decide)
  refine done_fall (hm.setAvxReg dst
    (vecOk_single (Nat.le_refl 64) (by cases w <;> decide) _ _ ?_)
    (by rw [List.length_singleton]; cases w <;> decide))
  rw [← h0]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_lane64, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.take,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add]

/-- Every vector instruction is sound. -/
theorem stepAvx_ok {w : AvxWidth} (op : AvxOperation w) : AvxOk env op := by
  intro S S' x m p hwf hm h
  cases op with
  | vmovups dst src => exact ok_vmov dst src S S' x m p hwf hm h
  | vmovdqu dst src => exact ok_vmov dst src S S' x m p hwf hm h
  | vmovdqu32 dst src => exact ok_vmov dst src S S' x m p hwf hm h
  | movups dst src => exact ok_movL dst src S S' x m p hwf hm h
  | movdqu dst src => exact ok_movL dst src S S' x m p hwf hm h
  | movaps dst src => exact ok_movA true dst src S S' x m p hwf hm h
  | movdqa dst src => exact ok_movA true dst src S S' x m p hwf hm h
  | vmovdqa32 dst src => exact ok_movA false dst src S S' x m p hwf hm h
  | vmovIn n dst src => exact ok_movIn n dst src S S' x m p hwf hm h
  | vmovOut n dst src => exact ok_movOut n dst src S S' x m p hwf hm h
  | vmovq dst src => exact ok_movq dst src S S' x m p hm h
  | vzeroupper =>
    cases h
    exact done_fall hm.zeroUpper
  | vpternlogd dst src2 src3 imm =>
    dsimp only [AvxOperation.interp]
    change VStep.ternlog dst src2 src3 imm S = some (S', x) at h
    simp only [VStep.ternlog, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨lc, hc, lb, hb, la, ha, k, hk, S₁, hS, h⟩ := h
    cases h
    obtain ⟨i, rfl, rfl⟩ := imm8_spec hk
    have hF : ∀ a b c : w.type, VecOk env la a → VecOk env lb b → VecOk env lc c →
        VecOk env (zip3L (vlanes w) (ternSym (i.toBitVec.take 8)) la lb lc)
          (BitVec.ternaryLogic a b c (i.toBitVec.take 8)) := fun a b c ha hb hc =>
      VecOk.zip3L (vlanes w) (bits_eq_lanes w) (ternSym _)
        (fun a b c => BitVec.ternaryLogic a b c (i.toBitVec.take 8)) (eval_ternSym _)
        (fun j hj => lane64_ternaryLogic a b c _ (by have := bits_eq_lanes w; omega)) ha hb hc
    exact hm.readV hwf hc p fun c hc' => hm.readV hwf hb p fun b hb' => hm.readV hwf ha p
      fun a ha' => hm.writeV hwf hS (hF a b c ha' hb' hc') p fun _ hm' => done_fall hm'
  | vpaddd dst src1 src2 =>
    exact vex2_ok (fun a b => BitVec.packedBinOp 32 (· + ·) a b)
      (zip32 (vlanes w) (mkBin .add .W32))
      (fun la lb a b ha hb => vecOk_paddd (vlanes w) (bits_eq_lanes w) ha hb) hwf hm h p
  | paddd dst src =>
    dsimp only [AvxOperation.interp]
    change VStep.paddd dst src S = some (S', x) at h
    simp only [VStep.paddd, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨la, ha, lb, hb, S₁, hS, h⟩ := h
    cases h
    exact hm.readV hwf ha p fun a ha' => hm.readV hwf hb p fun b hb' =>
      hm.writeLegacy hwf hS (vecOk_paddd (vlanes w) (bits_eq_lanes w) hb' ha') p
        fun _ hm' => done_fall hm'
  | vprord dst src imm =>
    dsimp only [AvxOperation.interp]
    change VStep.vprord dst src imm S = some (S', x) at h
    simp only [VStep.vprord, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨la, ha, k, hk, S₁, hS, h⟩ := h
    cases h
    obtain ⟨i, rfl, rfl⟩ := imm8_spec hk
    refine hm.readV hwf ha p fun a ha' => hm.writeV hwf hS ?_ p fun _ hm' => done_fall hm'
    have hf : ∀ u : Sym, ((mkBin .ror .W32 u (.lit ((i.toBitVec.take 8).toNat % 32))).eval
        env).setWidth 32 = ((u.eval env).setWidth 32).rotateRight
          ((i.toBitVec.take 8).toNat % 32) := by
      intro u
      rw [eval_mkBin]
      simp only [BinOp.apply, ext, low]
      rw [show (Sym.lit ((i.toBitVec.take 8).toNat % 32)).eval env =
        BitVec.ofNat 64 ((i.toBitVec.take 8).toNat % 32) from rfl,
        shiftCount_lit .W32 _ (Nat.mod_lt _ (by decide))]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_setWidth, show j < 64 by omega, hj, decide_true, Bool.true_and]
    exact vecOk_map32 (vlanes w) (bits_eq_lanes w) _ _ hf ha'
  | vpsrld dst src imm =>
    dsimp only [AvxOperation.interp]
    change VStep.vpsrld dst src imm S = some (S', x) at h
    simp only [VStep.vpsrld, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨la, ha, k, hk, S₁, hS, h⟩ := h
    cases h
    obtain ⟨i, rfl, rfl⟩ := imm8_spec hk
    rw [show ConstExpr.interp (ConstExpr.int64 i) p = i from rfl]
    refine hm.readV hwf ha p fun a ha' => hm.writeV hwf hS ?_ p fun _ hm' => done_fall hm'
    split
    · rename_i hlt
      have hf : ∀ u : Sym, ((mkBin .shr .W32 u (.lit (i.toBitVec.take 8).toNat)).eval
          env).setWidth 32 = ((u.eval env).setWidth 32) >>> (i.toBitVec.take 8).toNat := by
        intro u
        rw [eval_mkBin]
        simp only [BinOp.apply, ext, low]
        rw [show (Sym.lit (i.toBitVec.take 8).toNat).eval env =
          BitVec.ofNat 64 (i.toBitVec.take 8).toNat from rfl, shiftCount_lit .W32 _ hlt]
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        simp only [BitVec.getLsbD_setWidth, show j < 64 by omega, hj, decide_true, Bool.true_and]
        rfl
      exact vecOk_map32 (vlanes w) (bits_eq_lanes w) _ _ hf ha'
    · rename_i hlt
      have hz : a.mapLanes 32 (fun _ : BitVec 32 => 0#32) = 0#w.bits := by
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        unfold BitVec.mapLanes
        rw [getLsbD_ofLanes _ _ _ (by decide), BitVec.getLsbD_zero, BitVec.getLsbD_zero,
          Bool.and_false]
      rw [hz]
      exact VecOk.mkLanes (vlanes w) (bits_eq_lanes w) fun j hj => by
        rw [eval_lit_zero]
        apply BitVec.eq_of_getLsbD_eq
        intro i' hi'
        rw [getLsbD_lane64, BitVec.getLsbD_zero, BitVec.getLsbD_zero, Bool.and_false]
  | pshufd dst src imm =>
    dsimp only [AvxOperation.interp]
    change VStep.pshufd dst src imm S = some (S', x) at h
    simp only [VStep.pshufd, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨la, ha, k, hk, S₁, hS, h⟩ := h
    cases h
    obtain ⟨i, rfl, rfl⟩ := imm8_spec hk
    exact hm.readV hwf ha p fun a ha' =>
      hm.writeLegacy hwf hS (vecOk_shuffleDwords (vlanes w) (bits_eq_lanes w)
        (by cases w <;> rfl) _ ha') p
        fun _ hm' => done_fall hm'
  | pshufb dst src =>
    dsimp only [AvxOperation.interp]
    change VStep.pshufb dst src S = some (S', x) at h
    simp only [VStep.pshufb, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨lm, hmk, la, ha, ms, hms, S₁, hS, h⟩ := h
    cases h
    exact hm.readV hwf hmk p fun mm hmm => hm.readV hwf ha p fun a ha' =>
      hm.writeLegacy hwf hS (vecOk_shuffleBytes (vlanes w) (bits_eq_lanes w) (by cases w <;> rfl)
        ha' hmm hms) p fun _ hm' => done_fall hm'
  | _ => cases h

end

end NativeRustcX64.Sym
