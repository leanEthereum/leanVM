module

public import LeanVM.Protocol.Extraction.AS.Fast.Keys
public import LeanVM.Ram.Tables.Pow
public import LeanVM.Protocol.Extraction.AS.Fast.Keccak
public import LeanVM.Protocol.Extraction.Fast.RunVec
import LeanVM.Protocol.Extraction.Run
import LeanVM.Semantics.Lemmas
import LeanVM.Semantics.KeccakCells

/-!
# The candidate run, on the dictionary

`candidateRunner` (`Fast/RunVec.lean`) with its address tables in the dictionary: table `tagMem`
maps the lane of `g^i` to `i + 1` for the memory's `2^κ` indices, table `tagCode` likewise for the
bytecode's (`powTableD`), so a lookup is one read (`gLogD`, the statement's `addressIndex?`:
`gLogD_powTableD`). The step is written first-order, the dictionary read and never captured
(`readD`, `readCellsD`, `execD`, `stepD`), a `KECCAK` step computing Keccak-f once, without
array updates, and a window's limbs by shifts (`keccakCellsOK`, `Keccak.lean`); the halting loop is
`haltLoopD`.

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
  /-- The thirteen cells (`List.finRange 13`). -/
  cells : List (Fin 13)

/-- The tables. -/
def KConsts.std : KConsts := ⟨keccakRC, piTable, rhoTable, List.finRange 13⟩

/-- The memory word at address `a`: its index from table `tagMem`, then the vector. -/
def readD (d : Dict) (κ : ℕ) (mem : Vector E (2 ^ κ)) (a : K) : Option E :=
  match gLogD d tagMem κ a with
  | some i => some (mem.get i)
  | none => none

/-- `readFirstCells`, from `readD`, over the cells `cs`. -/
def readCellsD (d : Dict) (κ : ℕ) (mem : Vector E (2 ^ κ)) (fp : K) (offset : Fin 13 → K)
    (count : ℕ) : List (Fin 13) → Option (Fin 13 → E)
  | [] => some fun _ ↦ 0
  | c :: cs =>
    if c.val < count then
      match readD d κ mem (fp * offset c), readCellsD d κ mem fp offset count cs with
      | some v, some rest => some fun c' ↦ if c' = c then v else rest c'
      | _, _ => none
    else readCellsD d κ mem fp offset count cs

theorem readCellsD_foldr (d : Dict) (κ : ℕ) (mem : Vector E (2 ^ κ)) (fp : K)
    (offset : Fin 13 → K) (count : ℕ) : ∀ cs : List (Fin 13),
    readCellsD d κ mem fp offset count cs =
      cs.foldr (fun c (acc : Option (Fin 13 → E)) ↦ if c.val < count then do
        let v ← readD d κ mem (fp * offset c)
        let rest ← acc
        pure fun c' ↦ if c' = c then v else rest c' else acc) (some fun _ ↦ 0)
  | [] => rfl
  | c :: cs => by
    rw [readCellsD, List.foldr_cons, ← readCellsD_foldr d κ mem fp offset count cs]
    split
    · cases readD d κ mem (fp * offset c) <;> cases readCellsD d κ mem fp offset count cs <;> rfl
    · rfl

theorem readCellsD_eq (d : Dict) (κ : ℕ) (mem : Vector E (2 ^ κ)) (fp : K)
    (offset : Fin 13 → K) (count : ℕ) :
    readCellsD d κ mem fp offset count KConsts.std.cells =
      readFirstCells (readD d κ mem) fp offset count :=
  readCellsD_foldr d κ mem fp offset count _

/-- The output cells of a `KECCAK` step agree with Keccak-f of its input on cells `cs`. -/
def cellsAgree (s : KeccakState) (outOdd : Bool) (output : Fin 13 → E) (count : ℕ) :
    List (Fin 13) → Bool
  | [] => true
  | c :: cs =>
    (!decide (c.val < count) || decide (output c = cellsOfState s outOdd c)) &&
      cellsAgree s outOdd output count cs

/-- The value and the place in its pair of cell `c` (`keccakValueOfCell`), by arithmetic: cells
`0 … 7` are pairs `0 … 3`, cell `8` none, cells `9 … 12` pairs `4` and `5`. -/
def valueOfCellD (c : ℕ) : Option (ℕ × ℕ) :=
  if c < 8 then some (c / 2, c % 2)
  else if c = 8 then none
  else some ((c - 1) / 2, (c - 1) % 2)

/-- `windowValue s v`, by shifts: the lanes from `l`, value `v`'s first (`4v`, or `4v + 1` past
cell `8`). -/
def windowValueD (s : KeccakState) (l : ℕ) : ℕ :=
  (Keccak.lane s l).toNat + ((Keccak.lane s (l + 1)).toNat <<< 64) +
    (((Keccak.lane s (l + 2)).toNat % 2 ^ 16) <<< 128)

/-- The number whose four 64-bit limbs are value `v`'s window `w` of `s`, by shifts: the value
from bit `16k`, the padding byte at bit `16k + 144` with `pad`. -/
def windowNumD (k : ℕ) (pad : Bool) (s : KeccakState) (v : ℕ) : ℕ :=
  (windowValueD s (if v < 4 then 4 * v else 4 * v + 1) <<< (16 * k)) +
    (pad.toNat <<< (16 * k + 144))

/-- Limb `t` of a window's number, by a shift. -/
def windowLimbD (x t : ℕ) : K := K.ofBits (x >>> (64 * t))

/-- Cell `c` of the windows `w` of `s` (`windowCells`), by shifts. -/
def windowCellD (k : ℕ) (pad : Bool) (s : KeccakState) (c : Fin 13) : E :=
  match valueOfCellD c.val with
  | some (v, h) =>
    let x := windowNumD k pad s v
    E.ofLimbs (windowLimbD x (2 * h)) (windowLimbD x (2 * h + 1))
  | none => cellsOfState s false c

/-- The output cells of a `KECCAK` step agree with the windows of `s` on cells `cs`. -/
def windowsAgree (k : ℕ) (pad : Bool) (s : KeccakState) (output : Fin 13 → E) (count : ℕ) :
    List (Fin 13) → Bool
  | [] => true
  | c :: cs =>
    (!decide (c.val < count) || decide (output c = windowCellD k pad s c)) &&
      windowsAgree k pad s output count cs

/-- A window's byte offset, halved (`KeccakWindow.k`), as a number. -/
def windowKD : KeccakWindow → ℕ
  | .plain k => k.val
  | .padded k => k.val

/-- Whether a window holds the padding byte (`KeccakWindow.pad`). -/
def windowPadD : KeccakWindow → Bool
  | .plain _ => false
  | .padded _ => true

theorem windowKD_eq (w : KeccakWindow) : windowKD w = w.k.val := by cases w <;> rfl

theorem windowPadD_eq (w : KeccakWindow) : windowPadD w = w.pad := by cases w <;> rfl

/-- The cells a window mode writes, `13` wide, else `2`. -/
def wideCount (wide : Bool) : ℕ := if wide then 13 else 2

/-- `KeccakCellsRelation`, Keccak-f computed once: the cells written in a layout, or the windows
of the output, or in place mode of the state read. -/
def keccakCellsOK (kc : KConsts) (input output : Fin 13 → E) : KeccakMode → Bool
  | .cells inOdd outOdd outCells =>
    cellsAgree (keccakFD kc.pi kc.rho kc.rc (stateOfCellsD input inOdd)) outOdd output
      outCells.cellCount kc.cells
  | .window inOdd wide w =>
    windowsAgree (windowKD w) (windowPadD w) (keccakFD kc.pi kc.rho kc.rc (stateOfCellsD input inOdd))
      output (wideCount wide) kc.cells
  | .place wide w =>
    windowsAgree (windowKD w) (windowPadD w) (stateOfCellsD input false) output (wideCount wide)
      kc.cells

theorem cellsAgree_iff (s : KeccakState) (outOdd : Bool) (output : Fin 13 → E) (count : ℕ) :
    ∀ cs : List (Fin 13), cellsAgree s outOdd output count cs = true ↔
      ∀ c ∈ cs, c.val < count → output c = cellsOfState s outOdd c
  | [] => by simp [cellsAgree]
  | c :: cs => by
    rw [cellsAgree, Bool.and_eq_true, cellsAgree_iff s outOdd output count cs, List.forall_mem_cons]
    by_cases hc : c.val < count <;> simp [hc]

theorem valueOfCellD_eq : ∀ c : Fin 13, valueOfCellD c.val = keccakValueOfCell c.val := by
  decide

theorem windowValueD_eq (s : KeccakState) (v : ℕ) (hv : v < 6) :
    windowValueD s (if v < 4 then 4 * v else 4 * v + 1) = windowValue s v := by
  have hl : (if v < 4 then 4 * v else 4 * v + 1) = keccakValueOffsets.getD v 0 / 8 := by
    interval_cases v <;> rfl
  rw [hl]
  unfold windowValueD windowValue
  rw [Nat.shiftLeft_eq _ 64, Nat.shiftLeft_eq _ 128, Nat.mul_comm _ (2 ^ 64),
    Nat.mul_comm _ (2 ^ 128)]

theorem windowCellD_eq (w : KeccakWindow) (s : KeccakState) (c : Fin 13) :
    windowCellD w.k.val w.pad s c = windowCells w s c := by
  have hc := LeanVM.Semantics.keccakValueOfCell_cases c
  unfold windowCellD windowCells
  rw [valueOfCellD_eq]
  rcases he : keccakValueOfCell c.val with _ | ⟨v, h⟩
  · rfl
  rw [he] at hc
  dsimp only at hc ⊢
  rw [windowNumD, windowValueD_eq s v hc.1,
    show 16 * w.k.val + 144 = 8 * (2 * w.k.val + 18) by ring]
  simp only [windowLimbD, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]

theorem windowsAgree_iff (w : KeccakWindow) (s : KeccakState) (output : Fin 13 → E) (count : ℕ) :
    ∀ cs : List (Fin 13), windowsAgree w.k.val w.pad s output count cs = true ↔
      ∀ c ∈ cs, c.val < count → output c = windowCells w s c
  | [] => by simp [windowsAgree]
  | c :: cs => by
    rw [windowsAgree, Bool.and_eq_true, windowsAgree_iff w s output count cs, List.forall_mem_cons,
      windowCellD_eq]
    by_cases hc : c.val < count <;> simp [hc]

theorem keccakCellsOK_iff (input output : Fin 13 → E) (mode : KeccakMode) :
    keccakCellsOK KConsts.std input output mode = true ↔
      KeccakCellsRelation input output mode := by
  have hpi : KConsts.std.pi = piTable := rfl
  have hrho : KConsts.std.rho = rhoTable := rfl
  have hrc : KConsts.std.rc = keccakRC := rfl
  have hcs : KConsts.std.cells = List.finRange 13 := rfl
  have hw : ∀ wide, wideCount wide = (if wide then 13 else 2) := fun _ ↦ rfl
  cases mode with
  | cells inOdd outOdd outCells =>
    rw [keccakCellsOK, hpi, hrho, hrc, hcs, keccakFD_eq, stateOfCellsD_eq, cellsAgree_iff,
      KeccakCellsRelation]
    simp [KeccakMode.cellCount, keccakWrittenCells]
  | window inOdd wide w =>
    rw [keccakCellsOK, hpi, hrho, hrc, hcs, keccakFD_eq, stateOfCellsD_eq, windowKD_eq,
      windowPadD_eq, windowsAgree_iff, KeccakCellsRelation, hw]
    simp [KeccakMode.cellCount, keccakWrittenCells]
  | place wide w =>
    rw [keccakCellsOK, hcs, stateOfCellsD_eq, windowKD_eq, windowPadD_eq, windowsAgree_iff,
      KeccakCellsRelation, hw]
    simp [KeccakMode.cellCount, keccakWrittenCells]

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
  | .keccak om otail ob8 ocap oout mode =>
    match readCellsD d κ mem r.fp (keccakInputCellOffset om otail ob8 ocap) 13 kc.cells,
      readCellsD d κ mem r.fp (fun c ↦ g ^ c.val * oout) mode.cellCount kc.cells with
    | some input, some output =>
      if keccakCellsOK kc input output mode then some r.next else none
    | _, _ => none

private theorem guard_bind {p : Prop} [Decidable p] {α : Type} (a : α) :
    ((guard p : Option Unit).bind fun _ ↦ some a) = if p then some a else none := by
  by_cases h : p <;> simp [h]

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
  | keccak om otail ob8 ocap oout mode =>
    simp only [execD, executeWith, ← readCellsD_eq]
    cases readCellsD d κ mem r.fp (keccakInputCellOffset om otail ob8 ocap) 13
        KConsts.std.cells <;>
      cases readCellsD d κ mem r.fp (fun c ↦ g ^ c.val * oout) mode.cellCount
        KConsts.std.cells <;>
      simp [guard_bind, ← keccakCellsOK_iff]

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
          rw [← gLogD_powTableD (by decide) hκ hm a]
          exact gLogD_congr (keeps_powTableD (t := tagCode) (by decide) _ _ _ _ tagMem (by decide)
            (by simp)) _ _
      have hc' : ∀ a, gLogD (powTableD tagCode (powTableD tagMem d (2 ^ layout.logMemory) 0 1)
          (2 ^ prog.logSize) 0 1) tagCode prog.logSize a = addressIndex? prog.logSize a :=
        gLogD_powTableD (by decide) (logSize_lt prog)
          ((keeps_powTableD (by decide) _ _ _ _).fresh (by decide) (by simp) hc)
      rw [haltLoopD_eq hκ hm' hc']
      cases haltLoopVec _ _ _ _ _ _ _ _ <;> rfl
    · rfl
  · simp [hκ]

end

end LeanVM.Extraction.AS.Direct
