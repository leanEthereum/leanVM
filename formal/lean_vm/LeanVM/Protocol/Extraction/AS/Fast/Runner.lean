module

public import LeanVM.Protocol.Extraction.AS.Fast.Keys
public import LeanVM.Ram.Tables.Pow
public import LeanVM.Protocol.Extraction.Fast.RunVec
import LeanVM.Protocol.Extraction.Run
import LeanVM.Semantics.Lemmas

/-!
# The candidate run, on the dictionary

`candidateRunner` (`Fast/RunVec.lean`) with its address tables in the dictionary: table `tagMem`
maps the lane of `g^i` to `i + 1` for the memory's `2^κ` indices, table `tagCode` likewise for the
bytecode's (`powTableD`), so a lookup is one read (`gLogD`, the statement's `addressIndex?`:
`gLogD_powTableD`). The step is written first-order, the dictionary read and never captured
(`readD`, `execD`, `stepD`), a `KECCAK` step moving on as the statement's does (its row's
checks are the `KECCAK` table's); the halting loop is `haltLoopD`.

**`candidateD_eq`**: from a dictionary whose two tables are empty, the run is `candidateRunner`'s;
the other tables are kept.
-/

namespace LeanVM.Extraction.AS.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Halting
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Ram LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Address tables -/

/-- `addressIndex?` from table `t`. -/
def gLogD (d : Dict) (t κ : ℕ) (a : K) : Option (Fin (2 ^ κ)) :=
  let v := d.get (tagKey t a.lane.toNat)
  if h : 0 < v ∧ v - 1 < 2 ^ κ then some ⟨v - 1, h.2⟩ else none

theorem gLogD_congr {d d' : Dict} {t : ℕ} (h : ∀ k, d'.get (tagKey t k) = d.get (tagKey t k))
    (κ : ℕ) (a : K) : gLogD d' t κ a = gLogD d t κ a := by
  simp only [gLogD, h]

theorem keeps_powTableD {t : ℕ} (ht : t < 256) :
    ∀ (d : Dict) (n i : ℕ) (x : K), Keeps [t] d (powTableD t d n i x)
  | _, 0, _, _ => Keeps.refl _ _
  | d, n + 1, _, _ => (Keeps.set ht List.mem_cons_self d _ _).trans (keeps_powTableD ht _ n _ _)

theorem addressOfIndex_mul_g (i : ℕ) : addressOfIndex i * g = addressOfIndex (i + 1) :=
  (pow_succ g i).symm

theorem powTableD_get_of_ne {t : ℕ} (ht : t < 256) {k : ℕ} :
    ∀ (n : ℕ) (d : Dict) (i : ℕ), (∀ j < n, (addressOfIndex (i + j)).lane.toNat ≠ k) →
      (powTableD t d n i (addressOfIndex i)).get (tagKey t k) = d.get (tagKey t k)
  | 0, _, _, _ => rfl
  | n + 1, d, i, h => by
    rw [powTableD, addressOfIndex_mul_g,
      powTableD_get_of_ne ht n _ (i + 1) fun j hj ↦ by
        rw [Nat.add_right_comm, Nat.add_assoc]; exact h (j + 1) (by omega)]
    refine Dict.get_set_of_ne _ _ fun hk ↦ h 0 (Nat.succ_pos _) ?_
    exact ((tagKey_inj ht ht).1 hk).2.symm

theorem lane_toNat_inj {i j : ℕ} (hi : i < 2 ^ 64 - 1) (hj : j < 2 ^ 64 - 1)
    (h : (addressOfIndex i).lane.toNat = (addressOfIndex j).lane.toNat) : i = j :=
  lane_gpow_inj hi hj (UInt64.toNat_inj.1 h)

theorem powTableD_get {t : ℕ} (ht : t < 256) :
    ∀ (n : ℕ) (d : Dict) (i j : ℕ), i + n ≤ 2 ^ 64 - 1 → i ≤ j → j < i + n →
      (powTableD t d n i (addressOfIndex i)).get (tagKey t (addressOfIndex j).lane.toNat) = j + 1
  | 0, _, _, _, _, h, h' => absurd h' (by omega)
  | n + 1, d, i, j, hn, hij, hj => by
    rw [powTableD, addressOfIndex_mul_g]
    rcases hij.lt_or_eq with hij | rfl
    · exact powTableD_get ht n _ (i + 1) j (by omega) hij (by omega)
    · rw [powTableD_get_of_ne ht n _ (i + 1) fun j' hj' h ↦ by
        have := lane_toNat_inj (by omega) (by omega) h
        omega]
      exact Dict.get_set_self _ _ _

/-- **The table answers as `addressIndex?`**, from an empty table, on at most `2^63` words. -/
theorem gLogD_powTableD {t : ℕ} (ht : t < 256) {κ : ℕ} (hκ : κ < 64) {d : Dict}
    (hd : Fresh d t) (a : K) :
    gLogD (powTableD t d (2 ^ κ) 0 1) t κ a = addressIndex? κ a := by
  have hb : 2 ^ κ ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : addressOfIndex 0 = 1 := pow_zero g
  by_cases h : ∃ i : Fin (2 ^ κ), a = addressOfIndex i
  · obtain ⟨i, rfl⟩ := h
    have hv := powTableD_get ht (2 ^ κ) d 0 i (by omega) (Nat.zero_le _) (by simp)
    rw [h1] at hv
    rw [(gLog?_spec hκ).mpr rfl]
    simp [gLogD, hv]
  · have hv := powTableD_get_of_ne ht (2 ^ κ) d 0 fun j hj hl ↦ h ⟨⟨j, by simpa using hj⟩, by
      rw [Nat.zero_add] at hl
      exact (K.lane_injective (UInt64.toNat_inj.1 hl)).symm⟩
    rw [h1] at hv
    rw [gLog?_eq_none_iff.mpr fun i hi ↦ h ⟨i, hi⟩]
    simp [gLogD, hv, hd _]

/-! ## The step -/

/-- The memory word at address `a`: its index from table `tagMem`, then the vector. -/
def readD (d : Dict) (κ : ℕ) (mem : Vector E (2 ^ κ)) (a : K) : Option E :=
  match gLogD d tagMem κ a with
  | some i => some (mem.get i)
  | none => none

/-- The address a `DEREF` reads through the pointer `p`. -/
def derefAddr (p : E) (o : K) : K := p.limb 0 * o

/-- `executeWith` reading through `readD`. -/
def execD (d : Dict) (κ : ℕ) (mem : Vector E (2 ^ κ)) (r : Registers K) :
    LeanIsaInstruction → Option (Registers K)
  | .xor oA oB oC =>
    match readD d κ mem (r.fp * oA), readD d κ mem (r.fp * oB), readD d κ mem (r.fp * oC) with
    | some vA, some vB, some vC => if vC = vA + vB then some r.next else none
    | _, _, _ => none
  | .mulNative oA oB oC =>
    match readD d κ mem (r.fp * oA), readD d κ mem (r.fp * oB), readD d κ mem (r.fp * oC) with
    | some vA, some vB, some vC => if vC = vA * vB then some r.next else none
    | _, _, _ => none
  | .setConstant o k =>
    match readD d κ mem (r.fp * o) with
    | some v => if v = k then some r.next else none
    | none => none
  | .deref o1 o2 o3 mode =>
    match readD d κ mem (r.fp * o1) with
    | some p =>
      if IsInK p then
        match readD d κ mem (r.fp * o3) with
        | some v3 =>
          match readD d κ mem (derefAddr p o2) with
          | some v2 => if v2 = derefSource mode r v3 then some r.next else none
          | none => none
        | none => none
      else none
    | none => none
  | .jump oc od of =>
    match readD d κ mem (r.fp * oc), readD d κ mem (r.fp * od), readD d κ mem (r.fp * of) with
    | some c, some e, some f =>
      if IsInK c ∧ IsInK e ∧ IsInK f then
        some (if c = 0 then r.next else ⟨e.limb 0, f.limb 0⟩)
      else none
    | _, _, _ => none
  | .keccak .. => some r.next

private theorem guard_bind {p : Prop} [Decidable p] {α : Type} (a : α) :
    ((guard p : Option Unit).bind fun _ ↦ some a) = if p then some a else none := by
  by_cases h : p <;> simp [h]

theorem execD_eq (d : Dict) (κ : ℕ) (mem : Vector E (2 ^ κ)) (r : Registers K)
    (i : LeanIsaInstruction) : execD d κ mem r i = executeWith (readD d κ mem) r i := by
  cases i with
  | xor oA oB oC =>
    simp only [execD, executeWith]
    cases readD d κ mem (r.fp * oA) <;> cases readD d κ mem (r.fp * oB) <;>
      cases readD d κ mem (r.fp * oC) <;> simp [guard_bind]
  | mulNative oA oB oC =>
    simp only [execD, executeWith]
    cases readD d κ mem (r.fp * oA) <;> cases readD d κ mem (r.fp * oB) <;>
      cases readD d κ mem (r.fp * oC) <;> simp [guard_bind]
  | setConstant o k =>
    simp only [execD, executeWith]
    cases readD d κ mem (r.fp * o) <;> simp [guard_bind]
  | deref o1 o2 o3 mode =>
    simp only [execD, executeWith, derefAddr]
    cases readD d κ mem (r.fp * o1) with
    | none => rfl
    | some p =>
      by_cases hp : IsInK p
      · cases readD d κ mem (r.fp * o3) with
        | none => simp [hp]
        | some v3 =>
          rcases h : readD d κ mem (p.limb 0 * o2) with _ | v2 <;> simp [h, hp, guard_bind]
      · simp [hp]
  | jump oc od of =>
    simp only [execD, executeWith]
    cases readD d κ mem (r.fp * oc) <;> cases readD d κ mem (r.fp * od) <;>
      cases readD d κ mem (r.fp * of) <;> simp [guard_bind]
  | keccak om orun ob8 otok oout imm flags => rfl

/-- `stepVec` on the tables `tagMem`, `tagCode`. -/
def stepD (d : Dict) (prog : LeanIsaProgram) (κ : ℕ) (mem : Vector E (2 ^ κ))
    (r : Registers K) : Option (Registers K) :=
  match gLogD d tagCode prog.logSize r.pc with
  | some i => execD d κ mem r (prog.instructions i)
  | none => none

/-- `haltLoopVec` on the tables `tagMem`, `tagCode`. -/
def haltLoopD (d : Dict) (prog : LeanIsaProgram) (κ : ℕ) (mem : Vector E (2 ^ κ))
    (fin : Registers K) : ℕ → ℕ → Registers K → Option ℕ
  | 0, n, r => if r = fin then some n else none
  | fuel + 1, n, r =>
    if r = fin then some n
    else
      match stepD d prog κ mem r with
      | none => none
      | some r' => haltLoopD d prog κ mem fin fuel (n + 1) r'

theorem stepD_eq {d : Dict} {prog : LeanIsaProgram} {κ : ℕ} (hκ : κ < 64)
    (hm : ∀ a, gLogD d tagMem κ a = addressIndex? κ a)
    (hc : ∀ a, gLogD d tagCode prog.logSize a = addressIndex? prog.logSize a)
    (mem : Vector E (2 ^ κ)) (r : Registers K) :
    stepD d prog κ mem r = stepVec (powTable κ) (powTable prog.logSize) prog mem r := by
  have hr : readD d κ mem = fun a ↦ (gLogTable (powTable κ) κ a).map mem.get := by
    funext a
    rw [readD, hm, gLogTable_eq hκ, gLogIn_powIndex hκ]
    cases addressIndex? κ a <;> rfl
  rw [stepD, stepVec, hc, gLogTable_eq (logSize_lt prog), gLogIn_powIndex (logSize_lt prog)]
  cases addressIndex? prog.logSize r.pc with
  | none => rfl
  | some i => exact (execD_eq d κ mem r _).trans (by rw [hr]; rfl)

theorem haltLoopD_eq {d : Dict} {prog : LeanIsaProgram} {κ : ℕ} (hκ : κ < 64)
    (hm : ∀ a, gLogD d tagMem κ a = addressIndex? κ a)
    (hc : ∀ a, gLogD d tagCode prog.logSize a = addressIndex? prog.logSize a)
    (mem : Vector E (2 ^ κ)) (fin : Registers K) : ∀ fuel n r,
    haltLoopD d prog κ mem fin fuel n r =
      haltLoopVec (powTable κ) (powTable prog.logSize) prog mem fin fuel n r
  | 0, _, _ => rfl
  | fuel + 1, n, r => by
    rw [haltLoopD, haltLoopVec, stepD_eq hκ hm hc]
    split
    · rfl
    · cases stepVec (powTable κ) (powTable prog.logSize) prog mem r with
      | none => rfl
      | some r' => exact haltLoopD_eq hκ hm hc mem fin fuel (n + 1) r'

/-! ## The `KECCAK` table -/

/-- Byte `i` of row `x`'s input lanes, the lanes' stack offsets `inAt`. -/
def laneByteD {μ : ℕ} (q : Vector K (2 ^ μ)) (inAt : Array ℕ) (x i : ℕ) : UInt8 :=
  ((q.getD (inAt.getD (i / 8) 0 + x) 0).lane >>> (8 * (i % 8)).toUInt64).toUInt8

/-- Row `x` of the `KECCAK` table: its `pc`, `fp` and flag word at the stack offsets `pcAt`,
`fpAt`, `fAt`, its input lanes at `inAt`. -/
def keccakRowD {μ : ℕ} (q : Vector K (2 ^ μ)) (pcAt fpAt fAt : ℕ) (inAt : Array ℕ) (x : ℕ) :
    Registers K × Vector UInt8 18 :=
  let o := hintedOffset (q.getD (fAt + x) 0).lane
  (⟨q.getD (pcAt + x) 0, q.getD (fpAt + x) 0⟩, Vector.ofFn fun b ↦ laneByteD q inAt x (o + b.val))

/-- `keccakRowsLite`, the columns' stack offsets computed once. -/
def keccakRowsD (layout : LayoutLite) {μ : ℕ} (q : Vector K (2 ^ μ)) :
    List (Registers K × Vector UInt8 18) :=
  let base := globalColumnBases.getD opKeccak 0
  let inAt := Array.ofFn fun l : Fin 25 ↦ (layout.placement (base + keccakIn + l.val)).index
  (List.range layout.keccakRows).map (keccakRowD q (layout.placement base).index
    (layout.placement (base + 1)).index (layout.placement (base + keccakFlagColumn)).index inAt)

theorem hintedOffset_le (flags : UInt64) : hintedOffset flags ≤ 58 := by
  unfold hintedOffset
  dsimp only
  split
  · omega
  · split <;> omega

theorem keccakRowsD_eq (layout : LayoutLite) {μ : ℕ} (q : Vector K (2 ^ μ)) :
    keccakRowsD layout q = keccakRowsLite layout q := by
  unfold keccakRowsD keccakRowsLite
  refine List.map_congr_left fun x _ ↦ ?_
  unfold keccakStackRow keccakRowD hintedValueOf
  dsimp only
  generalize globalColumnBases.getD opKeccak 0 = base
  generalize hO : hintedOffset _ = o
  have ho : o ≤ 58 := hO ▸ hintedOffset_le _
  refine Prod.ext rfl (Vector.ext fun b hb ↦ ?_)
  simp only [Vector.getElem_ofFn, laneByte, laneByteD]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left (by omega)]
  rfl

/-! ## A stack's execution -/

/-- **`candidateRunner` on the dictionary**: the boundary checked first, then the two address
tables built and the halting loop run. -/
def candidateD (d : Dict) (prog : LeanIsaProgram) (input : PublicInput)
    (layout : LayoutLite) (q : Vector K (2 ^ layout.stackLog)) : Dict × Option (Execution prog) :=
  if layout.logMemory < 64 then
    if boundaryOfStack input layout q then
      let d := powTableD tagMem d (2 ^ layout.logMemory) 0 1
      let d := powTableD tagCode d (2 ^ prog.logSize) 0 1
      let mem := memoryVec layout q
      match haltLoopD d prog layout.logMemory mem (Registers.final prog) (stepCapLite layout) 0
          Registers.initial with
      | some n => (d, some ⟨layout.logMemory, mem.get, n, keccakRowsD layout q⟩)
      | none => (d, none)
    else (d, none)
  else (d, none)

/-- **The run on the dictionary is `candidateRunner`'s**, from empty tables `tagMem`,
`tagCode`. -/
theorem candidateD_eq {d : Dict} (hm : Fresh d tagMem) (hc : Fresh d tagCode)
    (prog : LeanIsaProgram) (input : PublicInput) (layout : LayoutLite)
    (q : Vector K (2 ^ layout.stackLog)) :
    (candidateD d prog input layout q).2 = candidateRunner prog input layout q := by
  unfold candidateD candidateRunner
  by_cases hκ : layout.logMemory < 64
  · simp only [hκ, ↓reduceIte, candidateExecutionVec]
    split
    · have hm' : ∀ a, gLogD (powTableD tagCode (powTableD tagMem d (2 ^ layout.logMemory) 0 1)
          (2 ^ prog.logSize) 0 1) tagMem layout.logMemory a = addressIndex? layout.logMemory a :=
        fun a ↦ by
          rw [← gLogD_powTableD (by decide) hκ hm a]
          exact gLogD_congr (keeps_powTableD (t := tagCode) (by decide) _ _ _ _ tagMem (by decide)
            (by simp)) _ _
      have hc' : ∀ a, gLogD (powTableD tagCode (powTableD tagMem d (2 ^ layout.logMemory) 0 1)
          (2 ^ prog.logSize) 0 1) tagCode prog.logSize a = addressIndex? prog.logSize a :=
        gLogD_powTableD (by decide) (logSize_lt prog)
          ((keeps_powTableD (by decide) _ _ _ _).fresh (by decide) (by simp) hc)
      rw [haltLoopD_eq hκ hm' hc', keccakRowsD_eq]
      cases haltLoopVec _ _ _ _ _ _ _ _ <;> rfl
    · rfl
  · simp [hκ]

end

end LeanVM.Extraction.AS.Direct
