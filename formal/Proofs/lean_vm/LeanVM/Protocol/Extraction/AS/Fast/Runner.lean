module

public import LeanVM.Protocol.Extraction.AS.Fast.Keys
public import LeanVM.Ram.Tables.Pow
public import LeanVM.Protocol.Extraction.AS.Fast.Keccak
public import LeanVM.Protocol.Extraction.Fast.RunVec
import LeanVM.Protocol.Extraction.Run
import LeanVM.Semantics.Lemmas

/-!
# The candidate run, on the dictionary

`candidateRunner` (`Fast/RunVec.lean`) with its address tables in the dictionary: table `tagMem`
maps the lane of `g^i` to `i + 1` for the memory's `2^κ` indices, table `tagCode` likewise for the
bytecode's (`powTableD`), so a lookup is one read (`gLogD`, the statement's `addressIndex?`:
`gLogD_powTableD`). The step is written first-order, the dictionary read and never captured
(`readD`, `readCellsD`, `execD`, `stepD`), a `KECCAK` step computing its input and Keccak-f once,
without array updates (`keccakInputD`, `keccakFD`, `Keccak.lean`), then checking its output's
cells (`keccakOutD`); the halting loop is `haltLoopD`.

**`candidateD_eq`**: from a dictionary whose two tables are empty, the run is `candidateRunner`'s;
the other tables are kept.
-/

namespace LeanVM.Extraction.AS.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Halting
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Ram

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

/-- The step's constant tables, built once: Keccak-f's round constants, ρπ's sources and
rotations, the cells. -/
structure KConsts where
  /-- The round constants (`keccakRC`). -/
  rc : List UInt64
  /-- Each lane's source under π (`piTable`). -/
  pi : Array ℕ
  /-- Each lane's rotation (`rhoTable`). -/
  rho : Array ℕ
  /-- The seventeen cells a step reads (`List.finRange 17`). -/
  cells : List (Fin 17)
  /-- The thirteen output cells (`List.finRange 13`). -/
  outs : List (Fin 13)

/-- The tables. -/
def KConsts.std : KConsts := ⟨keccakRC, piTable, rhoTable, List.finRange 17, List.finRange 13⟩

/-- The memory word at address `a`: its index from table `tagMem`, then the vector. -/
def readD (d : Dict) (κ : ℕ) (mem : Vector E (2 ^ κ)) (a : K) : Option E :=
  match gLogD d tagMem κ a with
  | some i => some (mem.get i)
  | none => none

/-- `readCells`, from `readD`, over the cells `cs`. -/
def readCellsD (d : Dict) (κ : ℕ) (mem : Vector E (2 ^ κ)) (fp : K) (offset : Fin 17 → K) :
    List (Fin 17) → Option (Fin 17 → E)
  | [] => some fun _ ↦ 0
  | c :: cs =>
    match readD d κ mem (fp * offset c), readCellsD d κ mem fp offset cs with
    | some v, some rest => some fun c' ↦ if c' = c then v else rest c'
    | _, _ => none

theorem readCellsD_foldr (d : Dict) (κ : ℕ) (mem : Vector E (2 ^ κ)) (fp : K)
    (offset : Fin 17 → K) : ∀ cs : List (Fin 17),
    readCellsD d κ mem fp offset cs =
      cs.foldr (fun c (acc : Option (Fin 17 → E)) ↦ do
        let v ← readD d κ mem (fp * offset c)
        let rest ← acc
        pure fun c' ↦ if c' = c then v else rest c') (some fun _ ↦ 0)
  | [] => rfl
  | c :: cs => by
    rw [readCellsD, List.foldr_cons, ← readCellsD_foldr d κ mem fp offset cs]
    cases readD d κ mem (fp * offset c) <;> cases readCellsD d κ mem fp offset cs <;> rfl

theorem readCellsD_eq (d : Dict) (κ : ℕ) (mem : Vector E (2 ^ κ)) (fp : K)
    (offset : Fin 17 → K) :
    readCellsD d κ mem fp offset KConsts.std.cells = readCells (readD d κ mem) fp offset :=
  readCellsD_foldr d κ mem fp offset _

/-- The first `count` of the thirteen cells at `[g^c · o_out]` hold the state `s` in the layout
`outOdd`, on the cells `cs`. -/
def stateAgreeD (d : Dict) (κ : ℕ) (mem : Vector E (2 ^ κ)) (fp oout : K) (s : KeccakState)
    (outOdd : Bool) (count : ℕ) : List (Fin 13) → Bool
  | [] => true
  | c :: cs =>
    (!decide (c.val < count) ||
      decide (readD d κ mem (fp * (g ^ c.val * oout)) = some (cellsOfState s outOdd c))) &&
      stateAgreeD d κ mem fp oout s outOdd count cs

theorem stateAgreeD_iff (d : Dict) (κ : ℕ) (mem : Vector E (2 ^ κ)) (fp oout : K)
    (s : KeccakState) (outOdd : Bool) (count : ℕ) : ∀ cs : List (Fin 13),
    stateAgreeD d κ mem fp oout s outOdd count cs = true ↔
      ∀ c ∈ cs, c.val < count →
        readD d κ mem (fp * (g ^ c.val * oout)) = some (cellsOfState s outOdd c)
  | [] => by simp [stateAgreeD]
  | c :: cs => by
    rw [stateAgreeD, Bool.and_eq_true, stateAgreeD_iff d κ mem fp oout s outOdd count cs,
      List.forall_mem_cons]
    by_cases hc : c.val < count <;> simp [hc]

/-- The `n` words at `[g^i · o_out]`, `[g^(i+1) · o_out]`, …, in a list: `none` if one is not read. -/
def readFromD (d : Dict) (κ : ℕ) (mem : Vector E (2 ^ κ)) (fp oout : K) (i : ℕ) :
    ℕ → Option (List E)
  | 0 => some []
  | n + 1 =>
    match readD d κ mem (fp * (g ^ i * oout)), readFromD d κ mem fp oout (i + 1) n with
    | some a, some l => some (a :: l)
    | _, _ => none

theorem readFromD_eq (d : Dict) (κ : ℕ) (mem : Vector E (2 ^ κ)) (fp oout : K) :
    ∀ (n i : ℕ), readFromD d κ mem fp oout i n =
      (List.range' i n).mapM fun k ↦ readD d κ mem (fp * (g ^ k * oout))
  | 0, i => rfl
  | n + 1, i => by
    rw [readFromD, readFromD_eq d κ mem fp oout n (i + 1), List.range'_succ, List.mapM_cons]
    cases readD d κ mem (fp * (g ^ i * oout)) <;>
      cases (List.range' (i + 1) n).mapM fun k ↦ readD d κ mem (fp * (g ^ k * oout)) <;> rfl

/-- The cells `xs` have a zero limb `2`. -/
def limbTwoZeroL : List E → Bool
  | [] => true
  | x :: xs => x.limb 2 == 0 && limbTwoZeroL xs

theorem limbTwoZeroL_iff : ∀ xs : List E, limbTwoZeroL xs = true ↔ ∀ x ∈ xs, x.limb 2 = 0
  | [] => by simp [limbTwoZeroL]
  | x :: xs => by simp [limbTwoZeroL, limbTwoZeroL_iff xs]

/-- **A `KECCAK` step's output check**, its output `s`: under a placed write at byte `2c` its
value is bytes `2c` to `2c + 19` of the `placedCells c` cells from `o_out`; otherwise the first
`written` cells from `o_out` hold it. -/
def keccakOutD (d : Dict) (kc : KConsts) (κ : ℕ) (mem : Vector E (2 ^ κ)) (fp oout : K)
    (f : KeccakFlags) (s : KeccakState) : Bool :=
  match f.place with
  | some c =>
    match readFromD d κ mem fp oout 0 (placedCells c) with
    | some written => limbTwoZeroL written && decide (placedBytes c written = outputValue s)
    | none => false
  | none => stateAgreeD d κ mem fp oout s f.outOdd f.written kc.outs

/-- The address a `DEREF` reads through the pointer `p`. -/
def derefAddr (p : E) (o : K) : K := p.limb 0 * o

/-- `executeWith` reading through `readD`. -/
def execD (d : Dict) (kc : KConsts) (κ : ℕ) (mem : Vector E (2 ^ κ)) (r : Registers K) :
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
  | .keccak om otail ob8 ocap oout ox f =>
    match readCellsD d κ mem r.fp (keccakInputCellOffset om otail ob8 ocap ox) kc.cells with
    | some cells =>
      match keccakInputD f cells kc.cells with
      | some input =>
        if keccakOutD d kc κ mem r.fp oout f (keccakFD kc.pi kc.rho kc.rc input) then some r.next
        else none
      | none => none
    | none => none

theorem execD_eq (d : Dict) (κ : ℕ) (mem : Vector E (2 ^ κ)) (r : Registers K)
    (i : LeanIsaInstruction) : execD d KConsts.std κ mem r i = executeWith (readD d κ mem) r i := by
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
  | keccak om otail ob8 ocap oout ox f =>
    simp only [execD, executeWith, readCellsD_eq, Option.bind_eq_bind]
    simp only [KConsts.std, ← keccakInputD_eq]
    cases readCells (readD d κ mem) r.fp (keccakInputCellOffset om otail ob8 ocap ox) with
    | none => rfl
    | some cells =>
      simp only [Option.bind_some]
      cases keccakInputD f cells (List.finRange 17) with
      | none => rfl
      | some input =>
        simp only [Option.bind_some, keccakFD_eq, keccakOutD]
        generalize keccakF1600 input = s
        rcases f.place with _ | c
        · have h := stateAgreeD_iff d κ mem r.fp oout s f.outOdd f.written (List.finRange 13)
          simp only [List.mem_finRange, true_implies] at h
          by_cases hc : ∀ c : Fin 13, c.val < f.written →
              readD d κ mem (r.fp * (g ^ c.val * oout)) = some (cellsOfState s f.outOdd c)
          · simpa [h.mpr hc, guard_bind] using hc
          · simp [hc, mt h.mp hc]
        · dsimp only
          simp only [readFromD_eq, List.range_eq_range']
          rcases (List.range' 0 (placedCells c)).mapM
            (fun k ↦ readD d κ mem (r.fp * (g ^ k * oout))) with _ | w
          · rfl
          · simp [guard_bind, limbTwoZeroL_iff]

/-- `stepVec` on the tables `tagMem`, `tagCode`. -/
def stepD (d : Dict) (kc : KConsts) (prog : LeanIsaProgram) (κ : ℕ) (mem : Vector E (2 ^ κ))
    (r : Registers K) : Option (Registers K) :=
  match gLogD d tagCode prog.logSize r.pc with
  | some i => execD d kc κ mem r (prog.instructions i)
  | none => none

/-- `haltLoopVec` on the tables `tagMem`, `tagCode`. -/
def haltLoopD (d : Dict) (kc : KConsts) (prog : LeanIsaProgram) (κ : ℕ) (mem : Vector E (2 ^ κ))
    (fin : Registers K) : ℕ → ℕ → Registers K → Option ℕ
  | 0, n, r => if r = fin then some n else none
  | fuel + 1, n, r =>
    if r = fin then some n
    else
      match stepD d kc prog κ mem r with
      | none => none
      | some r' => haltLoopD d kc prog κ mem fin fuel (n + 1) r'

theorem stepD_eq {d : Dict} {prog : LeanIsaProgram} {κ : ℕ} (hκ : κ < 64)
    (hm : ∀ a, gLogD d tagMem κ a = addressIndex? κ a)
    (hc : ∀ a, gLogD d tagCode prog.logSize a = addressIndex? prog.logSize a)
    (mem : Vector E (2 ^ κ)) (r : Registers K) :
    stepD d KConsts.std prog κ mem r = stepVec (powTable κ) (powTable prog.logSize) prog mem r := by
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
    haltLoopD d KConsts.std prog κ mem fin fuel n r =
      haltLoopVec (powTable κ) (powTable prog.logSize) prog mem fin fuel n r
  | 0, _, _ => rfl
  | fuel + 1, n, r => by
    rw [haltLoopD, haltLoopVec, stepD_eq hκ hm hc]
    split
    · rfl
    · cases stepVec (powTable κ) (powTable prog.logSize) prog mem r with
      | none => rfl
      | some r' => exact haltLoopD_eq hκ hm hc mem fin fuel (n + 1) r'

/-! ## A stack's execution -/

/-- **`candidateRunner` on the dictionary**: the boundary checked first, then the two address
tables built and the halting loop run. -/
def candidateD (d : Dict) (kc : KConsts) (prog : LeanIsaProgram) (input : PublicInput)
    (layout : LayoutLite) (q : Vector K (2 ^ layout.stackLog)) : Dict × Option (Execution prog) :=
  if layout.logMemory < 64 then
    if boundaryOfStack input layout q then
      let d := powTableD tagMem d (2 ^ layout.logMemory) 0 1
      let d := powTableD tagCode d (2 ^ prog.logSize) 0 1
      let mem := memoryVec layout q
      match haltLoopD d kc prog layout.logMemory mem (Registers.final prog) (stepCapLite layout) 0
          Registers.initial with
      | some n => (d, some ⟨layout.logMemory, mem.get, n⟩)
      | none => (d, none)
    else (d, none)
  else (d, none)

/-- **The run on the dictionary is `candidateRunner`'s**, from empty tables `tagMem`,
`tagCode`. -/
theorem candidateD_eq {d : Dict} (hm : Fresh d tagMem) (hc : Fresh d tagCode)
    (prog : LeanIsaProgram) (input : PublicInput) (layout : LayoutLite)
    (q : Vector K (2 ^ layout.stackLog)) :
    (candidateD d KConsts.std prog input layout q).2 = candidateRunner prog input layout q := by
  unfold candidateD candidateRunner
  by_cases hκ : layout.logMemory < 64
  · simp only [hκ, ↓reduceIte, candidateExecutionVec]
    split
    · have hm' : ∀ a, gLogD (powTableD tagCode (powTableD tagMem d (2 ^ layout.logMemory) 0 1)
          (2 ^ prog.logSize) 0 1) tagMem layout.logMemory a = addressIndex? layout.logMemory a :=
        fun a ↦ by
          rw [← gLogD_powTableD (by native_decide) hκ hm a]
          exact gLogD_congr (keeps_powTableD (t := tagCode) (by native_decide) _ _ _ _ tagMem (by native_decide)
            (by simp)) _ _
      have hc' : ∀ a, gLogD (powTableD tagCode (powTableD tagMem d (2 ^ layout.logMemory) 0 1)
          (2 ^ prog.logSize) 0 1) tagCode prog.logSize a = addressIndex? prog.logSize a :=
        gLogD_powTableD (by native_decide) (logSize_lt prog)
          ((keeps_powTableD (by native_decide) _ _ _ _).fresh (by native_decide) (by simp) hc)
      rw [haltLoopD_eq hκ hm' hc']
      cases haltLoopVec _ _ _ _ _ _ _ _ <;> rfl
    · rfl
  · simp [hκ]

end

end LeanVM.Extraction.AS.Direct
