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
`gLogD_powTableD`). Table `tagFree` holds the hinted values, the first row's at each registers'
key (`fileFree`), so a `KECCAK` step reads its value with one read (`freeD`, the statement's
`keccakFreeAt`: `freeD_fileFree`). The step is written first-order, the dictionary read and never
captured (`readD`, `readCellsD`, `execD`, `stepD`), a `KECCAK` step computing its input stage by
stage and Keccak-f once, without array updates (`keccakInputD`, `keccakFD`, `Keccak.lean`), then
checking its output's cells (`keccakOutD`); the halting loop is `haltLoopD`.

**`candidateD_eq`**: from a dictionary whose three tables are empty, the run is
`candidateRunner`'s; the other tables are kept.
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

/-! ## The hinted values -/

/-- The hinted values' key of the registers `r`: their lanes, `pc`'s the low digit. -/
def freeKey (r : Registers K) : ℕ := tagKey tagFree (r.pc.lane.toNat + 2 ^ 64 * r.fp.lane.toNat)

theorem freeKey_inj {r r' : Registers K} (h : freeKey r = freeKey r') : r = r' := by
  have h := ((tagKey_inj (by decide) (by decide)).mp h).2
  have h1 : r.pc.lane.toNat < 2 ^ 64 := UInt64.toNat_lt_size _
  have h2 : r'.pc.lane.toNat < 2 ^ 64 := UInt64.toNat_lt_size _
  have hp : r.pc.lane.toNat = r'.pc.lane.toNat := by omega
  have hf : r.fp.lane.toNat = r'.fp.lane.toNat := by omega
  exact regs_ext (K.lane_injective (UInt64.toNat_inj.mp hp))
    (K.lane_injective (UInt64.toNat_inj.mp hf))

theorem freeKey_ne_tag {t : ℕ} (ht : t < 256) (h : t ≠ tagFree) (r : Registers K) (k : ℕ) :
    freeKey r ≠ tagKey t k := fun hk ↦ h ((tagKey_inj (by decide) ht).mp hk).1.symm

/-- Bytes packed in base `256`, the first the lowest digit, a top digit `1` closing them, so never
`0`. -/
def packFree : List UInt8 → ℕ
  | [] => 1
  | b :: bs => b.toNat + 256 * packFree bs

/-- `n` bytes of `c`, the lowest digit first. -/
def unpackFree : ℕ → ℕ → List UInt8
  | 0, _ => []
  | n + 1, c => UInt8.ofNat (c % 256) :: unpackFree n (c / 256)

theorem packFree_ne_zero : ∀ bs : List UInt8, packFree bs ≠ 0
  | [] => by decide
  | b :: bs => by have := packFree_ne_zero bs; rw [packFree]; omega

theorem unpackFree_packFree : ∀ bs : List UInt8, unpackFree bs.length (packFree bs) = bs
  | [] => rfl
  | b :: bs => by
    have hb : b.toNat < 256 := b.toNat_lt
    rw [packFree, List.length_cons, unpackFree,
      show (b.toNat + 256 * packFree bs) % 256 = b.toNat by omega,
      show (b.toNat + 256 * packFree bs) / 256 = packFree bs by omega, unpackFree_packFree bs,
      UInt8.ofNat_toNat]

/-- **The hinted values' index**: each row's value packed at its registers' key, the first row's
where several rows share their registers. -/
def fileFree : Dict → List (Registers K × Vector UInt8 18) → Dict
  | d, [] => d
  | d, (r, v) :: R =>
    fileFree (if d.get (freeKey r) = 0 then d.set (freeKey r) (packFree v.toList) else d) R

/-- **The hinted value of the registers `r`**, off the index: eighteen zeros if none. -/
def freeD (d : Dict) (r : Registers K) : List UInt8 :=
  if d.get (freeKey r) = 0 then List.replicate 18 0 else unpackFree 18 (d.get (freeKey r))

/-- The packed value of the first row at `r`, `0` if none. -/
def firstFree (R : List (Registers K × Vector UInt8 18)) (r : Registers K) : ℕ :=
  match R.find? (·.1 = r) with
  | some e => packFree e.2.toList
  | none => 0

/-- The index files the first row: where `d` held nothing, the first row's packed value. -/
theorem get_fileFree : ∀ (R : List (Registers K × Vector UInt8 18)) (d : Dict) (r : Registers K),
    (fileFree d R).get (freeKey r) =
      if d.get (freeKey r) = 0 then firstFree R r else d.get (freeKey r)
  | [], d, r => by simp [fileFree, firstFree]
  | (r', v) :: R, d, r => by
    rw [fileFree, get_fileFree R]
    by_cases hr : r' = r
    · subst hr
      have hf : firstFree ((r', v) :: R) r' = packFree v.toList := by simp [firstFree]
      rw [hf]
      by_cases h0 : d.get (freeKey r') = 0
      · simp [h0, packFree_ne_zero]
      · simp [h0]
    · have hk : freeKey r' ≠ freeKey r := fun h ↦ hr (freeKey_inj h)
      have hf : firstFree ((r', v) :: R) r = firstFree R r := by simp [firstFree, hr]
      rw [hf]
      split <;> simp [Dict.get_set_of_ne _ _ hk.symm]

/-- The index keeps every other table. -/
theorem keeps_fileFree : ∀ (R : List (Registers K × Vector UInt8 18)) (d : Dict),
    Keeps [tagFree] d (fileFree d R)
  | [], d => Keeps.refl _ d
  | (r, v) :: R, d => by
    refine Keeps.trans ?_ (keeps_fileFree R _)
    split
    · exact fun t ht hn k ↦ Dict.get_set_of_ne _ _
        (freeKey_ne_tag ht (fun h ↦ hn (h ▸ List.mem_cons_self)) r k).symm
    · exact Keeps.refl _ d

/-- **Off a fresh index, the hinted value read is `freeAt`'s.** -/
theorem freeD_fileFree {d : Dict} (hd : Fresh d tagFree) (R : List (Registers K × Vector UInt8 18))
    (r : Registers K) : freeD (fileFree d R) r = (freeAt R r).toList := by
  have h0 : d.get (freeKey r) = 0 := hd _
  rw [freeD, get_fileFree, h0, ite_eq_left rfl, freeAt]
  unfold firstFree
  split
  · rename_i e he
    rw [ite_eq_right (packFree_ne_zero _), he, Option.map_some, Option.getD_some]
    simpa using unpackFree_packFree e.2.toList
  · rename_i he
    rw [ite_eq_left rfl, he]
    rfl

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

/-- Cell `c` of a `KECCAK` step: `0` if unread, else the word at `fp · offset c`. -/
def readCellD (d : Dict) (κ : ℕ) (mem : Vector E (2 ^ κ)) (fp : K) (offset : Fin 13 → K)
    (unread : Fin 13 → Bool) (c : Fin 13) : Option E :=
  if unread c then some 0 else readD d κ mem (fp * offset c)

/-- `readCells`, from `readD`, over the cells `cs`. -/
def readCellsD (d : Dict) (κ : ℕ) (mem : Vector E (2 ^ κ)) (fp : K) (offset : Fin 13 → K)
    (unread : Fin 13 → Bool) : List (Fin 13) → Option (Fin 13 → E)
  | [] => some fun _ ↦ 0
  | c :: cs =>
    match readCellD d κ mem fp offset unread c, readCellsD d κ mem fp offset unread cs with
    | some v, some rest => some fun c' ↦ if c' = c then v else rest c'
    | _, _ => none

theorem readCellsD_foldr (d : Dict) (κ : ℕ) (mem : Vector E (2 ^ κ)) (fp : K)
    (offset : Fin 13 → K) (unread : Fin 13 → Bool) : ∀ cs : List (Fin 13),
    readCellsD d κ mem fp offset unread cs =
      cs.foldr (fun c (acc : Option (Fin 13 → E)) ↦ do
        let v ← if unread c then pure 0 else readD d κ mem (fp * offset c)
        let rest ← acc
        pure fun c' ↦ if c' = c then v else rest c') (some fun _ ↦ 0)
  | [] => rfl
  | c :: cs => by
    rw [readCellsD, List.foldr_cons, ← readCellsD_foldr d κ mem fp offset unread cs, readCellD]
    cases unread c <;> cases readD d κ mem (fp * offset c) <;>
      cases readCellsD d κ mem fp offset unread cs <;> rfl

theorem readCellsD_eq (d : Dict) (κ : ℕ) (mem : Vector E (2 ^ κ)) (fp : K)
    (offset : Fin 13 → K) (unread : Fin 13 → Bool) :
    readCellsD d κ mem fp offset unread KConsts.std.cells =
      readCells (readD d κ mem) fp offset unread :=
  readCellsD_foldr d κ mem fp offset unread _

/-- The thirteen cells at `[g^c · o_out]` hold the state `s` in the layout `outOdd`, on the cells
`cs`. -/
def stateAgreeD (d : Dict) (κ : ℕ) (mem : Vector E (2 ^ κ)) (fp oout : K) (s : KeccakState)
    (outOdd : Bool) : List (Fin 13) → Bool
  | [] => true
  | c :: cs =>
    decide (readD d κ mem (fp * (g ^ c.val * oout)) = some (cellsOfState s outOdd c)) &&
      stateAgreeD d κ mem fp oout s outOdd cs

theorem stateAgreeD_iff (d : Dict) (κ : ℕ) (mem : Vector E (2 ^ κ)) (fp oout : K)
    (s : KeccakState) (outOdd : Bool) : ∀ cs : List (Fin 13),
    stateAgreeD d κ mem fp oout s outOdd cs = true ↔
      ∀ c ∈ cs, readD d κ mem (fp * (g ^ c.val * oout)) = some (cellsOfState s outOdd c)
  | [] => by simp [stateAgreeD]
  | c :: cs => by
    rw [stateAgreeD, Bool.and_eq_true, stateAgreeD_iff d κ mem fp oout s outOdd cs,
      List.forall_mem_cons, decide_eq_true_iff]

/-- **A `KECCAK` step's output check**, its output `s`: under `st` the thirteen cells from `o_out`
hold it; under a stream write its value is the window of the two cells at `o_out`; otherwise the
first output cell under `w0` and the second under `w1`. -/
def keccakOutD (d : Dict) (kc : KConsts) (κ : ℕ) (mem : Vector E (2 ^ κ)) (fp oout : K)
    (f : KeccakFlags) (s : KeccakState) : Bool :=
  if f.st then stateAgreeD d κ mem fp oout s f.outOdd kc.cells
  else
    match f.sw with
    | some c =>
      match readD d κ mem (fp * oout), readD d κ mem (fp * (g * oout)) with
      | some a, some b => decide (streamWindow c a b = outputValue s)
      | _, _ => false
    | none =>
      (!f.w0 || decide (readD d κ mem (fp * oout) = some (firstOutputCell s))) &&
        (!f.w1 || decide (readD d κ mem (fp * (g * oout)) = some (secondOutputCell f.trunc s)))

/-- The address a `DEREF` reads through the pointer `p`. -/
def derefAddr (p : E) (o : K) : K := p.limb 0 * o

/-- `executeWith` reading through `readD`, the hinted value of the step's registers `freeD`. -/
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
  | .keccak om orun ob8 ocap oout imm f =>
    match readCellsD d κ mem r.fp (keccakCellOffset om orun ob8 ocap) f.unread kc.cells with
    | some cells =>
      match keccakInputD f cells imm (freeD d r) with
      | some input =>
        if keccakOutD d kc κ mem r.fp oout f (keccakFD kc.pi kc.rho kc.rc input) then some r.next
        else none
      | none => none
    | none => none

theorem execD_eq (d : Dict) (κ : ℕ) (mem : Vector E (2 ^ κ)) {free : Registers K → Vector UInt8 18}
    (r : Registers K) (hf : freeD d r = (free r).toList) (i : LeanIsaInstruction) :
    execD d KConsts.std κ mem r i = executeWith (readD d κ mem) free r i := by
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
  | keccak om orun ob8 ocap oout imm f =>
    have hv : (freeD d r).length ≤ 18 := by rw [hf]; simp
    simp only [execD, executeWith, readCellsD_eq, ← hf, ← keccakInputD_eq _ _ _ hv,
      Option.bind_eq_bind]
    cases readCells (readD d κ mem) r.fp (keccakCellOffset om orun ob8 ocap) f.unread with
    | none => rfl
    | some cells =>
      simp only [Option.bind_some]
      cases keccakInputD f cells imm (freeD d r) with
      | none => rfl
      | some input =>
        simp only [Option.bind_some, KConsts.std, keccakFD_eq, keccakOutD]
        generalize keccakF1600 input = s
        by_cases hst : f.st
        · have h := stateAgreeD_iff d κ mem r.fp oout s f.outOdd (List.finRange 13)
          simp only [List.mem_finRange, true_implies] at h
          by_cases hc : ∀ c : Fin 13,
              readD d κ mem (r.fp * (g ^ c.val * oout)) = some (cellsOfState s f.outOdd c)
          · simp [hst, h.mpr hc, hc]
          · simp [hst, hc, mt h.mp hc]
        · simp only [hst, Bool.false_eq_true, ↓reduceIte]
          rcases f.sw with _ | c
          · cases f.w0 <;> cases f.w1 <;> simp [guard_bind, ite_and]
          · cases readD d κ mem (r.fp * oout) <;> cases readD d κ mem (r.fp * (g * oout)) <;>
              simp [guard_bind]

/-- `stepVec` on the tables `tagMem`, `tagCode`, `tagFree`. -/
def stepD (d : Dict) (kc : KConsts) (prog : LeanIsaProgram) (κ : ℕ) (mem : Vector E (2 ^ κ))
    (r : Registers K) : Option (Registers K) :=
  match gLogD d tagCode prog.logSize r.pc with
  | some i => execD d kc κ mem r (prog.instructions i)
  | none => none

/-- `haltLoopVec` on the tables `tagMem`, `tagCode`, `tagFree`. -/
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
    {free : Registers K → Vector UInt8 18} (hf : ∀ r, freeD d r = (free r).toList)
    (mem : Vector E (2 ^ κ)) (r : Registers K) :
    stepD d KConsts.std prog κ mem r =
      stepVec (powTable κ) (powTable prog.logSize) prog mem free r := by
  have hr : readD d κ mem = fun a ↦ (gLogTable (powTable κ) κ a).map mem.get := by
    funext a
    rw [readD, hm, gLogTable_eq hκ, gLogIn_powIndex hκ]
    cases addressIndex? κ a <;> rfl
  rw [stepD, stepVec, hc, gLogTable_eq (logSize_lt prog), gLogIn_powIndex (logSize_lt prog)]
  cases addressIndex? prog.logSize r.pc with
  | none => rfl
  | some i => exact (execD_eq d κ mem r (hf r) _).trans (by rw [hr]; rfl)

theorem haltLoopD_eq {d : Dict} {prog : LeanIsaProgram} {κ : ℕ} (hκ : κ < 64)
    (hm : ∀ a, gLogD d tagMem κ a = addressIndex? κ a)
    (hc : ∀ a, gLogD d tagCode prog.logSize a = addressIndex? prog.logSize a)
    {free : Registers K → Vector UInt8 18} (hf : ∀ r, freeD d r = (free r).toList)
    (mem : Vector E (2 ^ κ)) (fin : Registers K) : ∀ fuel n r,
    haltLoopD d KConsts.std prog κ mem fin fuel n r =
      haltLoopVec (powTable κ) (powTable prog.logSize) prog mem free fin fuel n r
  | 0, _, _ => rfl
  | fuel + 1, n, r => by
    rw [haltLoopD, haltLoopVec, stepD_eq hκ hm hc hf]
    split
    · rfl
    · cases stepVec (powTable κ) (powTable prog.logSize) prog mem free r with
      | none => rfl
      | some r' => exact haltLoopD_eq hκ hm hc hf mem fin fuel (n + 1) r'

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

/-- `keccakFreeLite`, the columns' stack offsets computed once. -/
def keccakRowsD (layout : LayoutLite) {μ : ℕ} (q : Vector K (2 ^ μ)) :
    List (Registers K × Vector UInt8 18) :=
  let base := globalColumnBases.getD opKeccak 0
  let inAt := Array.ofFn fun l : Fin 25 ↦ (layout.placement (base + keccakIn + l.val)).index
  (List.range layout.keccakRows).map (keccakRowD q (layout.placement base).index
    (layout.placement (base + 1)).index (layout.placement (base + keccakFlagColumn)).index inAt)

theorem keccakRowsD_eq (layout : LayoutLite) {μ : ℕ} (q : Vector K (2 ^ μ)) :
    keccakRowsD layout q = keccakFreeLite layout q := by
  unfold keccakRowsD keccakFreeLite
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
tables and the hinted values' index built and the halting loop run. -/
def candidateD (d : Dict) (kc : KConsts) (prog : LeanIsaProgram) (input : PublicInput)
    (layout : LayoutLite) (q : Vector K (2 ^ layout.stackLog)) : Dict × Option (Execution prog) :=
  if layout.logMemory < 64 then
    if boundaryOfStack input layout q then
      let rows := keccakRowsD layout q
      let d := powTableD tagMem d (2 ^ layout.logMemory) 0 1
      let d := powTableD tagCode d (2 ^ prog.logSize) 0 1
      let d := fileFree d rows
      let mem := memoryVec layout q
      match haltLoopD d kc prog layout.logMemory mem (Registers.final prog) (stepCapLite layout)
          0 Registers.initial with
      | some n => (d, some ⟨layout.logMemory, mem.get, n, rows⟩)
      | none => (d, none)
    else (d, none)
  else (d, none)

/-- **The run on the dictionary is `candidateRunner`'s**, from empty tables `tagMem`, `tagCode`,
`tagFree`. -/
theorem candidateD_eq {d : Dict} (hm : Fresh d tagMem) (hc : Fresh d tagCode)
    (hf : Fresh d tagFree) (prog : LeanIsaProgram) (input : PublicInput) (layout : LayoutLite)
    (q : Vector K (2 ^ layout.stackLog)) :
    (candidateD d KConsts.std prog input layout q).2 = candidateRunner prog input layout q := by
  unfold candidateD candidateRunner
  by_cases hκ : layout.logMemory < 64
  · simp only [hκ, ↓reduceIte, candidateExecutionVec]
    split
    · let d₁ := powTableD tagCode (powTableD tagMem d (2 ^ layout.logMemory) 0 1)
        (2 ^ prog.logSize) 0 1
      have hk₁ : Keeps [tagCode] (powTableD tagMem d (2 ^ layout.logMemory) 0 1) d₁ :=
        keeps_powTableD (by decide) _ _ _ _
      have hk₀ : Keeps [tagMem] d (powTableD tagMem d (2 ^ layout.logMemory) 0 1) :=
        keeps_powTableD (by decide) _ _ _ _
      have hk₂ := keeps_fileFree (keccakRowsD layout q) d₁
      have hm' : ∀ a, gLogD (fileFree d₁ (keccakRowsD layout q)) tagMem layout.logMemory a =
          addressIndex? layout.logMemory a := fun a ↦ by
        rw [← gLogD_powTableD (by decide) hκ hm a]
        exact gLogD_congr (fun k ↦ (hk₂ tagMem (by decide) (by decide) k).trans
          (hk₁ tagMem (by decide) (by decide) k)) _ _
      have hc' : ∀ a, gLogD (fileFree d₁ (keccakRowsD layout q)) tagCode prog.logSize a =
          addressIndex? prog.logSize a := fun a ↦ by
        rw [← gLogD_powTableD (by decide) (logSize_lt prog)
          (hk₀.fresh (by decide) (by decide) hc) a]
        exact gLogD_congr (fun k ↦ hk₂ tagCode (by decide) (by decide) k) _ _
      have hf' : Fresh d₁ tagFree :=
        hk₁.fresh (by decide) (by decide) (hk₀.fresh (by decide) (by decide) hf)
      rw [haltLoopD_eq hκ hm' hc' (freeD_fileFree hf' _), keccakRowsD_eq]
      cases haltLoopVec _ _ _ _ _ _ _ _ _ <;> rfl
    · rfl
  · simp [hκ]

end

end LeanVM.Extraction.AS.Direct
