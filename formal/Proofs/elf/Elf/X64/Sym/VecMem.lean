module

public import Elf.X64.Sym.Slots
public import Elf.X64.Sym.Lanes
import all Kraken.Mem

/-!
# Vector loads and stores are sound

The executor loads and stores a vector of 16, 32 or 64 bytes as its 8-byte lanes
(`SState.loadV`, `SState.storeV`). Kraken loads and stores it whole: the integer of the bytes is
the lanes' value (`lanesNat`); a load of `k + m` bytes is a load of `k` then of `m`
(`loadInt_append`), a store of `k + m` bytes a store of `k` then of `m` (`storeInt_append`).
`Match.loadV` and `Match.storeV` are the vector forms of `Match.loadAt` and `Match.storeAt`.
-/

namespace NativeRustcX64.Sym

public section

/-! ## Kraken's memory, in parts -/

theorem get?_storeBytes (d : DataMem) (a k : BitVec 64) (bs : List UInt8)
    (hn : bs.length ≤ 2 ^ 64) :
    (Mem.storeBytes d a bs).get? k =
      if (k - a).toNat < bs.length then bs[(k - a).toNat]? else d.get? k := by
  unfold Mem.storeBytes
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
    get?_At _ _ _ hn, Std.ExtHashMap.get?_eq_getElem?]
  split
  · rename_i h
    rw [List.getElem?_eq_getElem h]
    rfl
  · rename_i h
    rw [List.getElem?_eq_none (by omega)]
    rfl

theorem toBytes_add (k m : Nat) (v : Int) :
    Int.toBytes (k + m) v = Int.toBytes k v ++ Int.toBytes m (v / 256 ^ k) := by
  induction k generalizing v with
  | zero => simp [Int.toBytes]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [Int.toBytes, List.cons_append]
    rw [ih, Int.ediv_ediv_of_nonneg (by decide), Int.pow_succ', Int.mul_comm]

theorem sub_add_toNat (k A : BitVec 64) (n : Nat) (hn : n < 2 ^ 64) :
    (k - (A + BitVec.ofNat 64 n)).toNat = ((k - A).toNat + (2 ^ 64 - n)) % 2 ^ 64 := by
  rw [show k - (A + BitVec.ofNat 64 n) = (k - A) - BitVec.ofNat 64 n by bv_omega,
    BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  omega

/-- A store of `k + m` bytes is a store of `k` bytes then of the next `m`. -/
theorem storeInt_append (d : DataMem) (A : BitVec 64) (k m : Nat) (v : Int)
    (h : k + m < 2 ^ 64) :
    Mem.storeInt d A (k + m) v =
      Mem.storeInt (Mem.storeInt d A k v) (A + BitVec.ofNat 64 k) m (v / 256 ^ k) := by
  apply Std.ExtHashMap.ext_getElem?
  intro key
  rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
  unfold Mem.storeInt
  rw [get?_storeBytes _ _ _ _ (by rw [Int.toBytes_length]; omega),
    get?_storeBytes _ _ _ _ (by rw [Int.toBytes_length]; omega),
    get?_storeBytes _ _ _ _ (by rw [Int.toBytes_length]; omega), sub_add_toNat _ _ _ (by omega),
    toBytes_add]
  simp only [List.length_append, Int.toBytes_length]
  have ht := (key - A).isLt
  generalize (key - A).toNat = t at ht ⊢
  by_cases h1 : t < k
  · rw [ite_pos (by omega), ite_neg (by omega), ite_pos h1,
      List.getElem?_append_left (by rw [Int.toBytes_length]; exact h1)]
  · by_cases h2 : t < k + m
    · rw [ite_pos h2, ite_pos (by omega), List.getElem?_append_right (by rw [Int.toBytes_length]; omega),
        Int.toBytes_length, show (t + (2 ^ 64 - k)) % 2 ^ 64 = t - k by omega]
    · rw [ite_neg h2, ite_neg (by omega), ite_neg h1]

theorem storeInt_zero (d : DataMem) (A : BitVec 64) (v : Int) : Mem.storeInt d A 0 v = d := by
  apply Std.ExtHashMap.ext_getElem?
  intro key
  rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
  unfold Mem.storeInt
  rw [get?_storeBytes _ _ _ _ (by rw [Int.toBytes_length]; omega), Int.toBytes_length,
    ite_neg (by omega)]

theorem mapM_id_length {α : Type} : ∀ {L : List (Option α)} {l : List α},
    L.mapM id = some l → l.length = L.length
  | [], l, h => by cases h; rfl
  | o :: L, l, h => by
    rw [List.mapM_cons] at h
    cases o with
    | none => cases h
    | some x =>
      cases hL : L.mapM id with
      | none => rw [hL] at h; cases h
      | some l' =>
        rw [hL] at h
        cases h
        simp [mapM_id_length hL]

theorem loadBytes_append (d : DataMem) (A : BitVec 64) (k m : Nat) :
    Mem.loadBytes d A (k + m) =
      ((List.range k).map (fun i => d.get? (A + BitVec.ofNat 64 i)) ++
        (List.range m).map (fun i => d.get? (A + BitVec.ofNat 64 k + BitVec.ofNat 64 i))).mapM id := by
  unfold Mem.loadBytes
  rw [List.range_add, List.map_append, List.map_map]
  congr 3
  funext i
  simp only [Function.comp, addr_add]

theorem ofBytes_append (l1 l2 : List UInt8) :
    Int.ofBytes (l1 ++ l2) = Int.ofBytes l1 + 256 ^ l1.length * Int.ofBytes l2 := by
  induction l1 with
  | nil => simp [Int.ofBytes]
  | cons b l ih =>
    rw [List.cons_append, Int.ofBytes_cons, Int.ofBytes_cons, ih, List.length_cons, Int.pow_succ]
    rw [Int.add_mul, Int.mul_comm (256 ^ l.length * _) 256, ← Int.mul_assoc, Int.mul_comm 256]
    omega

/-- A load of `k + m` bytes is a load of `k` bytes then of the next `m`. -/
theorem loadInt_append {d : DataMem} {A : BitVec 64} {k m : Nat} {x y : Int}
    (hx : Mem.loadInt d A k = some x) (hy : Mem.loadInt d (A + BitVec.ofNat 64 k) m = some y) :
    Mem.loadInt d A (k + m) = some (x + 256 ^ k * y) := by
  unfold Mem.loadInt at hx hy ⊢
  rw [loadBytes_append]
  unfold Mem.loadBytes at hx hy
  obtain ⟨lx, hlx, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨ly, hly, rfl⟩ := Option.map_eq_some_iff.mp hy
  have hl := mapM_id_length hlx
  rw [List.mapM_append, hlx, hly]
  simp only [List.length_map, List.length_range] at hl
  show some (Int.ofBytes (lx ++ ly)) = _
  rw [ofBytes_append, hl]

theorem mapM_id_isSome {α : Type} : ∀ {L : List (Option α)} {l : List α},
    L.mapM id = some l → ∀ o ∈ L, o.isSome
  | [], _, _, _, ho => by cases ho
  | o :: L, l, h, o', ho => by
    rw [List.mapM_cons] at h
    cases o with
    | none => cases h
    | some x =>
      cases hL : L.mapM id with
      | none => rw [hL] at h; cases h
      | some l' =>
        rcases List.mem_cons.mp ho with rfl | ho
        · rfl
        · exact mapM_id_isSome hL o' ho

theorem get?_isSome_of_loadInt {d : DataMem} {A : BitVec 64} {n : Nat}
    (h : (Mem.loadInt d A n).isSome) : ∀ i < n, (d.get? (A + BitVec.ofNat 64 i)).isSome := by
  intro i hi
  unfold Mem.loadInt Mem.loadBytes at h
  cases hm : ((List.range n).map fun i => d.get? (A + BitVec.ofNat 64 i)).mapM id with
  | none => rw [hm] at h; cases h
  | some l =>
    exact mapM_id_isSome hm _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

theorem toBytes_toInt {k : Nat} (n : Nat) (hk : k = 8 * n) (x : BitVec k) :
    Int.toBytes n x.toInt = Int.toBytes n (x.toNat : Int) := by
  subst hk
  apply List.ext_getElem?
  intro t
  by_cases ht : t < n
  · rw [toBytes_getElem? n _ t ht, toBytes_getElem? n _ t ht]
    congr 3
    rw [BitVec.toInt_eq_toNat_cond]
    split
    · rfl
    · exact byte_of_cong _ _ (-1) n t ht (by
        rw [Int.natCast_pow, Int.sub_eq_add_neg, Int.neg_one_mul]
        rfl)
  · rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega),
      List.getElem?_eq_none (by rw [Int.toBytes_length]; omega)]

/-- Kraken stores a vector's bytes, those of the number it is. -/
theorem storeInt_toInt (d : DataMem) (A : BitVec 64) {k : Nat} (n : Nat) (hk : k = 8 * n)
    (x : BitVec k) : Mem.storeInt d A n x.toInt = Mem.storeInt d A n (x.toNat : Int) := by
  unfold Mem.storeInt
  rw [toBytes_toInt n hk x]

/-! ## The value of symbolic lanes -/

variable [Kraken.Labels] {env : Env}

/-- The number whose 64-bit digits are the values of the lanes `ls`, lowest first. -/
@[expose] def lanesNat (env : Env) (ls : List Sym) : Nat :=
  ls.foldr (fun v acc => (v.eval env).toNat + 2 ^ 64 * acc) 0

theorem lanesNat_cons (v : Sym) (ls : List Sym) :
    lanesNat env (v :: ls) = (v.eval env).toNat + 2 ^ 64 * lanesNat env ls := rfl

theorem lanesNat_lt (ls : List Sym) : lanesNat env ls < 2 ^ (64 * ls.length) := by
  induction ls with
  | nil => simp [lanesNat]
  | cons v ls ih =>
    rw [lanesNat_cons, List.length_cons, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ _) (2 ^ 64)]
    have := (v.eval env).isLt
    have : 2 ^ 64 * lanesNat env ls + 2 ^ 64 ≤ 2 ^ 64 * 2 ^ (64 * ls.length) := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ ih
    omega

theorem lanesNat_digit (ls : List Sym) (j : Nat) :
    lanesNat env ls / 2 ^ (64 * j) % 2 ^ 64 = ((vlaneAt ls j).eval env).toNat := by
  induction ls generalizing j with
  | nil => simp [lanesNat, vlaneAt]; rfl
  | cons v ls ih =>
    rw [lanesNat_cons]
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, vlaneAt, List.getD_cons_zero]
      have := (v.eval env).isLt
      omega
    | succ j =>
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (64 * j)), ← Nat.div_div_eq_div_mul,
        show ((v.eval env).toNat + 2 ^ 64 * lanesNat env ls) / 2 ^ 64 = lanesNat env ls by
          have := (v.eval env).isLt
          omega, ih]
      rfl

/-- The vector of the lanes `ls` has them as its lanes. -/
theorem lane64_ofNat_lanesNat {n : Nat} (ls : List Sym) {j : Nat} (hj : 64 * j + 64 ≤ n) :
    lane64 (BitVec.ofNat n (lanesNat env ls)) j = (vlaneAt ls j).eval env := by
  apply BitVec.eq_of_toNat_eq
  rw [lane64, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, ← lanesNat_digit ls j,
    Nat.shiftRight_eq_div_pow]
  rw [show n = 64 * j + 64 + (n - (64 * j + 64)) by omega, Nat.pow_add, Nat.pow_add,
    ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]
  · rw [Nat.mod_mul_right_div_self]

/-- A vector whose lanes are `ls` is the number of its lanes. -/
theorem VecOk.eq_ofNat {k : Nat} {ls : List Sym} {x : BitVec k} (h : VecOk env ls x)
    (hk : k % 64 = 0) : x = BitVec.ofNat k (lanesNat env ls) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hl' := h (i / 64) (by omega)
  rw [← lane64_ofNat_lanesNat (n := k) ls (j := i / 64) (by omega)] at hl'
  have := congrArg (fun y => y.getLsbD (i % 64)) hl'
  simp only [getLsbD_lane64, show i % 64 < 64 by omega, decide_true, Bool.true_and,
    show 64 * (i / 64) + i % 64 = i by omega] at this
  exact this

theorem toNat_of_vecOk {k : Nat} {ls : List Sym} {x : BitVec k} (h : VecOk env ls x)
    (hk : k % 64 = 0) (hl : 64 * ls.length ≤ k) : x.toNat = lanesNat env ls := by
  rw [h.eq_ofNat hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le (lanesNat_lt ls) (Nat.pow_le_pow_right (by decide) hl)

/-- The lanes of a loaded integer of their value. -/
theorem vecOk_ofInt {k : Nat} (hk : k % 64 = 0) (ls : List Sym) :
    VecOk env ls (BitVec.ofInt k (lanesNat env ls : Int)) := by
  intro j hj
  rw [BitVec.ofInt_natCast]
  exact lane64_ofNat_lanesNat ls (by omega)

/-! ## Loads and stores of lanes -/

variable {S : SState} {m : MachineData}

/-- **A vector load is Kraken's**: the `8 n` bytes at the address hold the value of the lanes. -/
theorem Match.loadV (hm : Match env S m) (hwf : env.WFRo) :
    ∀ {n : Nat} {a : Sym} {ls : List Sym}, S.loadV a n = some ls →
      ls.length = n ∧ Mem.loadInt m.dmem (a.eval env) (8 * n) = some (lanesNat env ls : Int)
  | 0, a, ls, h => by
    cases h
    exact ⟨rfl, rfl⟩
  | n + 1, a, ls, h => by
    simp only [SState.loadV, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨v, hv, vs, hvs, rfl⟩ := h
    obtain ⟨hl, hld⟩ := hm.loadV hwf hvs
    obtain ⟨h1, -⟩ := hm.loadAt hwf hv (by decide)
    rw [eval_mkAdd64] at hld
    refine ⟨by simp [hl], ?_⟩
    rw [show 8 * (n + 1) = 8 + 8 * n by omega, loadInt_append h1 hld, lanesNat_cons]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    rfl

/-- **A vector store is Kraken's**: the bytes are mapped, and the state after the lane stores
matches the machine after Kraken's store of the lanes' value. -/
theorem Match.storeV (hwf : env.WFRo) :
    ∀ {ls : List Sym} {a : Sym} {S S' : SState} {m : MachineData}, Match env S m →
      S.storeV a ls = some S' → ls.length ≤ 8 →
      (Mem.loadInt m.dmem (a.eval env) (8 * ls.length)).isSome ∧
        Match env S' { m with
          dmem := Mem.storeInt m.dmem (a.eval env) (8 * ls.length) (lanesNat env ls) }
  | [], a, S, S', m, hm, h, _ => by
    cases h
    refine ⟨rfl, ?_⟩
    simp only [List.length_nil, Nat.mul_zero, storeInt_zero]
    exact hm
  | u :: us, a, S, S', m, hm, h, hlen => by
    simp only [SState.storeV, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨S₁, h1, h2⟩ := h
    have hu := (u.eval env).isLt
    have hval : ∀ t < 8, (Int.toBytes 8 (lanesNat env (u :: us) : Int))[t]? =
        some (byteOf (u.eval env) t) := by
      intro t ht
      rw [toBytes_getElem? 8 _ t ht, byteOf_mod, lanesNat_cons,
        byte_of_cong _ ((u.eval env).toNat : Int) (lanesNat env us : Int) 8 t ht (by
          simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
          rw [Int.mul_comm]
          rfl), ← natCast_div_mod, Int.toNat_natCast]
    obtain ⟨hs1, hm₁⟩ := hm.storeAt hwf h1 (by decide) (by decide) _ hval
    obtain ⟨hs2, hm₂⟩ := Match.storeV hwf hm₁ h2 (by simp at hlen; omega)
    rw [eval_mkAdd64] at hs2 hm₂
    have hdiv : (lanesNat env (u :: us) : Int) / 256 ^ 8 = (lanesNat env us : Int) := by
      rw [lanesNat_cons]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
      omega
    refine ⟨?_, ?_⟩
    · apply loadInt_isSome_of_get?
      intro i hi
      by_cases hi8 : i < 8
      · exact get?_isSome_of_loadInt hs1 i hi8
      · have := get?_isSome_of_loadInt hs2 (i - 8) (by simp at hi; omega)
        rw [show a.eval env + (Sym.lit 8).eval env + BitVec.ofNat 64 (i - 8) =
          a.eval env + BitVec.ofNat 64 i by
            rw [show (Sym.lit 8).eval env = BitVec.ofNat 64 8 from rfl, addr_add]
            congr 2
            omega] at this
        rw [get?_storeInt _ _ _ _ _ (by decide)] at this
        rw [ite_neg (by
          rw [show a.eval env + BitVec.ofNat 64 i - a.eval env = BitVec.ofNat 64 i by bv_omega,
            BitVec.toNat_ofNat]
          simp at hlen hi
          omega)] at this
        exact this
    · rw [show 8 * (u :: us).length = 8 + 8 * us.length by simp; omega,
        storeInt_append _ _ _ _ _ (by simp at hlen; omega), hdiv]
      rw [show (Sym.lit 8).eval env = BitVec.ofNat 64 8 from rfl] at hm₂
      exact hm₂

end

end NativeRustcX64.Sym
