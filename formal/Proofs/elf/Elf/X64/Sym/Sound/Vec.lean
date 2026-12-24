module

public import Elf.X64.Sym.Operand
public import Elf.X64.Sym.VecMem

/-!
# Vector registers and operands are sound

The symbolic vector register file is Kraken's (`Match.setVReg`, `Match.zeroUpper`), as are the
vector operands (`Match.readV`, aligned where the executor checks it, `Match.alignedAt`), the VEX
writes that clear the bits above their width (`Match.writeV`, `Match.setAvxReg`) and the legacy SSE
writes that keep them (`Match.writeLegacy`, `Match.setAvxLegacyReg`). The instructions' soundness
is `NativeRustcX64.Sym.Sound.VecOps`.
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

variable [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}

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
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨b, sz, hbr, hle, hx⟩ := hm.access hacc
    have hnw := hwf.noWrap r b sz hbr
    have hk : 2 ^ k ≤ 2 ^ 64 := by omega
    rcases h with ⟨ho, hb⟩ | hb
    · have hbd := hm.bounds _ _ hb
      have hbase : b.toNat % 2 ^ k = 0 := by
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.base_eq hbr,
          BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.toNat_and, BitVec.toNat_ofNat] at hbd
        rw [Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod] at hbd
        omega
      unfold isAligned
      rw [hx, toNat_add_ofNat _ _ (by have := Nat.two_pow_pos k; omega)]
      simp only [beq_iff_eq]
      rw [Nat.add_mod, hbase, ho, Nat.zero_add, Nat.zero_mod]
    · have hbd := hm.bounds _ _ hb
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.base_eq hbr,
        BitVec.ofInt_natCast, BitVec.toNat_and, BitVec.toNat_ofNat] at hbd
      rw [Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod] at hbd
      unfold isAligned
      rw [hx]
      simp only [beq_iff_eq]
      omega

omit [Kraken.Labels] in
theorem bytes_pow (w : AvxWidth) : ∃ k, w.bytes = 2 ^ k := by
  cases w
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩

theorem lane_addr (a : BitVec 64) (j : Nat) :
    a + (Sym.lit 8).eval env + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (8 + j) := by
  rw [show (Sym.lit 8).eval env = BitVec.ofNat 64 8 from rfl, addr_add]

/-- **The bytes a vector load reads are bytes of `env`'s regions.** -/
theorem Match.loadV_rd (hm : Match env S m) (hwf : env.WFRo) :
    ∀ {n : Nat} {a : Sym} {ls : List Sym}, S.loadV a n = some ls →
      ∀ j < 8 * n, env.Rd (a.eval env + BitVec.ofNat 64 j)
  | 0, _, _, _ => fun j hj => absurd hj (by omega)
  | n + 1, a, ls, h => by
    simp only [SState.loadV, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨v, hv, vs, hvs, -⟩ := h
    intro j hj
    by_cases hj8 : j < 8
    · exact hm.loadAt_rd hwf hv j hj8
    · have := hm.loadV_rd hwf hvs (j - 8) (by omega)
      rwa [eval_mkAdd64, lane_addr, show 8 + (j - 8) = j by omega] at this

/-- **The bytes a vector store writes are bytes of `env`'s writable regions.** -/
theorem Match.storeV_wr (hwf : env.WFRo) :
    ∀ {ls : List Sym} {a : Sym} {S S' : SState} {m : MachineData}, Match env S m →
      S.storeV a ls = some S' → ∀ j < 8 * ls.length, env.Wr (a.eval env + BitVec.ofNat 64 j)
  | [], _, _, _, _, _, _ => fun j hj => absurd hj (by simp)
  | u :: us, a, S, S', m, hm, h => by
    simp only [SState.storeV, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨S₁, h1, h2⟩ := h
    obtain ⟨-, hm₁⟩ := hm.storeAt hwf h1 (by decide) (by decide) _ (store_bytes .W64 (u.eval env))
    intro j hj
    by_cases hj8 : j < 8
    · exact hm.storeAt_wr hwf h1 j hj8
    · have := Match.storeV_wr hwf hm₁ h2 (j - 8) (by simp at hj; omega)
      rwa [eval_mkAdd64, lane_addr, show 8 + (j - 8) = j by omega] at this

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
    (hret : ∀ x : w.type, VecOk env ls x → (ret x m).AllEnv env post) :
    (o.interp m p ret ca).AllEnv env post := by
  cases o with
  | avx r => exact hret _ (hm.getV h)
  | mem a =>
    simp only [SState.readV, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨xa, hxa, hl⟩ := h
    split at hl
    · rename_i hc
      obtain ⟨hlen, hld⟩ := hm.loadV hwf hl
      have hrd := hm.loadV_rd hwf hl
      have hA := hm.addr hxa p
      show (m.loadAvx _ w ret ca).AllEnv env post
      unfold MachineData.loadAvx
      rw [hA, check_ok hm hwf hc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [bytes_eq_lanes]
      refine Kraken.Effects.AllAcc.read hrd ?_
      rw [hld]
      exact hret _ (vecOk_ofInt (by rw [bits_eq_lanes]; omega) ls)
    · cases hl

/-- The store of a vector's lanes. -/
theorem storeAvx_All (hm : Match env S m) (hwf : env.WFRo) {w : AvxWidth} {a : Sym} {ca : Bool}
    (hc : (!ca || S.alignedAt a w.bytes) = true)
    {ls : List Sym} {S' : SState} (hs : S.storeV a (mkLanes (vlanes w) (vlaneAt ls)) = some S')
    {x : w.type} (hx : VecOk env ls x) {ret : MachineData → Effects} {post : MachineState → Prop}
    (hret : ∀ m', Match env S' m' → (ret m').AllEnv env post) :
    (m.storeAvx (a.eval env) x ret ca).AllEnv env post := by
  obtain ⟨hsome, hm'⟩ := Match.storeV hwf hm hs (by rw [length_mkLanes]; cases w <;> decide)
  have hwr := Match.storeV_wr hwf hm hs
  unfold MachineData.storeAvx
  rw [check_ok hm hwf hc]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [length_mkLanes] at hsome hm' hwr
  rw [bytes_eq_lanes]
  refine Kraken.Effects.AllAcc.write hwr ?_
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
  rw [hy]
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
    {post : MachineState → Prop} (hnext : ∀ m', Match env S' m' → (next m').AllEnv env post) :
    (m.setAvx d x p next ca).AllEnv env post := by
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
      show (m.storeAvx _ x next ca).AllEnv env post
      rw [hm.addr hxa p]
      exact storeAvx_All hm hwf hc hs hx hnext
    · cases hs

/-- **A legacy SSE register write is Kraken's**: the register's bits above the width kept. -/
theorem Match.setAvxLegacyReg (hm : Match env S m) {w : AvxWidth} (r : AvxReg w) {ls old : List Sym}
    {x : w.type} (hx : VecOk env ls x) (hold : S.vreg r.base = some old) :
    Match env (S.setVReg r.base (mkLanes (vlanes w) (vlaneAt ls) ++ old.drop (vlanes w)))
      (m.setAvxLegacyReg r x) := by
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

/-- **A legacy SSE write is Kraken's**: a register's bits above the width are kept. -/
theorem Match.writeLegacy (hm : Match env S m) (hwf : env.WFRo) {w : AvxWidth} {d : AvxDst w}
    {ca : Bool} {ls : List Sym} {S' : SState} (h : S.writeLegacy d ls ca = some S') {x : w.type}
    (hx : VecOk env ls x) (p : Std.Rco Int64) {next : MachineData → Effects}
    {post : MachineState → Prop} (hnext : ∀ m', Match env S' m' → (next m').AllEnv env post) :
    (m.setAvxLegacy d x p next ca).AllEnv env post := by
  cases d with
  | avx r =>
    simp only [SState.writeLegacy, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨old, hold, rfl⟩ := h
    exact hnext _ (hm.setAvxLegacyReg r hx hold)
  | mem a =>
    simp only [SState.writeLegacy, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨xa, hxa, hs⟩ := h
    split at hs
    · rename_i hc
      show (m.storeAvx _ x next ca).AllEnv env post
      rw [hm.addr hxa p]
      exact storeAvx_All hm hwf hc hs hx hnext
    · cases hs

end

end NativeRustcX64.Sym
