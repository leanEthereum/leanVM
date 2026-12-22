module

public import LeanVM.Prover.ExecuteOp
public import LeanVM.Prover.ExecutePlaced
import Mathlib.Data.List.Forall2
import LeanVM.Prover.ExecuteCompleteHint

/-!
# The executor's `KECCAK`

`keccak_ok` takes a successful `KECCAK` step apart, and `keccak_spec` makes it a step of the ISA:
on a final memory extending the state after it, the step reads the seventeen cells the executor
read, forms the same input, and reads back the output cells it wrote. The permutation's value is
never evaluated.
-/

namespace LeanVM.Prover.Exec

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

theorem exMapM_ok {ε α β : Type} (f : α → Except ε β) :
    ∀ (l : List α) (l' : List β), l.mapM f = .ok l' → List.Forall₂ (fun a b ↦ f a = .ok b) l l'
  | [], l', h => by simp only [List.mapM_nil, pure_ok] at h; subst h; exact .nil
  | a :: l, l', h => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact .cons hb (exMapM_ok f l bs hbs)

theorem exMapM_eq {ε α β : Type} {f : α → Except ε β} {h : α → β} :
    ∀ l : List α, (∀ x ∈ l, f x = .ok (h x)) → l.mapM f = .ok (l.map h)
  | [], _ => rfl
  | x :: l, H => by
    rw [List.mapM_cons, H x (List.mem_cons_self ..), ok_bind,
      exMapM_eq l fun y hy ↦ H y (List.mem_cons_of_mem _ hy), ok_bind]
    rfl

theorem optMapM_eq {α β : Type} {f : α → Option β} {h : α → β} :
    ∀ l : List α, (∀ x ∈ l, f x = some (h x)) → l.mapM f = some (l.map h)
  | [], _ => rfl
  | x :: l, H => by
    simp only [List.mapM_cons, H x (List.mem_cons_self ..),
      optMapM_eq l fun y hy ↦ H y (List.mem_cons_of_mem _ hy), Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, List.map_cons]

theorem forall₂_getElem {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {i : ℕ} (h₁ : i < l₁.length) (h₂ : i < l₂.length) :
    R l₁[i] l₂[i] := by
  have := (List.forall₂_iff_get.mp h).2 i h₁ h₂
  simp only [List.get_eq_getElem] at this
  exact this

/-- A list related entry by entry to the images of `l` is their list. -/
theorem forall₂_eq_map {α β : Type} {f : α → β} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ (fun a b ↦ b = f a) l l' → l' = l.map f
  | _, _, .nil => rfl
  | _, _, .cons h t => by rw [List.map_cons, h, forall₂_eq_map t]

theorem guard_some {p : Prop} [Decidable p] (hp : p) : guard p = some () := by
  simp [guard, hp]

/-- A `KECCAK`'s cell `c`, at `fp`. -/
def kCell (fp : ℕ) (ins : Array ℕ) (c : Fin 17) : ℕ := fp + ins.getD c.val 0

/-- The cells a `KECCAK` at `fp` reads. -/
def kReads (fp : ℕ) (ins : Array ℕ) : List ℕ := ins.toList.map (fp + ·)

/-- A `KECCAK`'s output, from its cells' words and flags; `none` where `keccakInput` refuses
them. -/
def kOutput (cells : Fin 17 → E) (f : KeccakFlags) : Option KeccakState :=
  (keccakInput f cells).map keccakF1600

/-- The cells a placed write at byte `2c` writes at `fp + out`, with their words, `m` the memory it
runs on: the output's value at its byte of the cells' limbs `0` and `1`, their other bytes `m`'s. -/
def kPlaced (m : Mem) (fp out : ℕ) (c : Fin 8) (output : KeccakState) : List (ℕ × E) :=
  let addresses := (List.range (placedCells c)).map fun k ↦ fp + (out + k)
  let bytes := addresses.flatMap fun a ↦ lowBytes (m.peek a)
  let bytes := bytes.take (2 * c.val) ++ outputValue output ++
    bytes.drop (2 * c.val + keccakValueBytes)
  let word (i : Nat) : K := K.ofLane (Protocol.KeccakHash.littleEndianLane bytes i)
  addresses.zipIdx.map fun (a, k) ↦ (a, E.ofLimbs (word (2 * k)) (word (2 * k + 1)) 0)

/-- The cells a `KECCAK` at `fp` writes its output to, with their words, `m` the memory it runs
on: under a placed write its `placedCells` cells, their other bytes `m`'s; otherwise its first
`written` cells in the layout `outOdd`. -/
def kWrites (m : Mem) (fp out : ℕ) (f : KeccakFlags) (output : KeccakState) : List (ℕ × E) :=
  match f.place with
  | some c => kPlaced m fp out c output
  | none => (List.range f.written).map fun k ↦
    (fp + (out + k), cellsOfState output f.outOdd ⟨k % 13, Nat.mod_lt _ (by native_decide)⟩)

theorem kWritten_le (f : KeccakFlags) : f.written ≤ 13 := by
  unfold KeccakFlagBits.written
  split
  · rename_i c _
    have := c.isLt
    simp only [placedCells, placedCellsAt, keccakValueBytes]
    omega
  · split_ifs <;> omega

/-- A placed write's cells, with their words, are its addresses paired with `placedWrite`. -/
theorem kPlaced_eq (m : Mem) (fp out : ℕ) (c : Fin 8) (output : KeccakState) :
    kPlaced m fp out c output =
      ((List.range (placedCells c)).map fun k ↦ fp + (out + k)).zip
        (placedWrite c ((List.range (placedCells c)).map fun k ↦ m.peek (fp + (out + k)))
          (outputValue output)) := by
  apply List.ext_getElem (by simp [kPlaced, placedWrite])
  intro i h1 h2
  simp [kPlaced, placedWrite, List.getElem_zipIdx, List.getElem_zip, List.flatMap_map]

theorem kPlaced_fst (m : Mem) (fp out : ℕ) (c : Fin 8) (output : KeccakState) :
    (kPlaced m fp out c output).map (·.1) = (List.range (placedCells c)).map fun k ↦ fp + (out + k) := by
  rw [kPlaced_eq, List.map_fst_zip]
  simp [placedWrite_length]

/-! ## The pieces of a step -/

/-- The writes of a `KECCAK` without a placed write, each cell found by `cellAt`, are `kWrites`'
when the cells lie below `maxCells`. -/
theorem foldlM_cellAt_eq {fp out : ℕ} {v : ℕ → E} :
    ∀ (l : List ℕ) (m : Mem), (∀ k ∈ l, fp + (out + k) < maxCells) →
      l.foldlM (fun m k ↦ do m.put (← cellAt fp (out + k)) (v k)) m =
        (l.map fun k ↦ (fp + (out + k), v k)).foldlM (fun m x ↦ m.put x.1 x.2) m
  | [], _, _ => rfl
  | k :: l, m, h => by
    simp only [List.foldlM_cons, List.map_cons, cellAt_eq (h k (List.mem_cons_self ..)), ok_bind]
    congr 1
    funext m1
    exact foldlM_cellAt_eq l m1 fun k hk ↦ h k (List.mem_cons_of_mem _ hk)

/-- A successful run of such writes finds each cell below `maxCells`. -/
theorem foldlM_cellAt_lt {fp out : ℕ} {v : ℕ → E} :
    ∀ (l : List ℕ) (m m' : Mem),
      l.foldlM (fun m k ↦ do m.put (← cellAt fp (out + k)) (v k)) m = .ok m' →
        ∀ k ∈ l, fp + (out + k) < maxCells
  | [], _, _, _ => by simp
  | k :: l, m, m', e => by
    rw [List.foldlM_cons, bind_ok] at e
    obtain ⟨m1, e1, e⟩ := e
    rw [bind_ok] at e1
    obtain ⟨c, hc, -⟩ := e1
    obtain ⟨rfl, hlt⟩ := cellAt_ok hc
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hlt
    · exact foldlM_cellAt_lt l m1 m' e j hj

/-- The two writes of a placed write, as a fold. -/
theorem foldlM_pair (m : Mem) (a b : ℕ × E) :
    [a, b].foldlM (fun m x ↦ m.put x.1 x.2) m = (do (← m.put a.1 a.2).put b.1 b.2) := by
  simp only [List.foldlM_cons, List.foldlM_nil]
  cases m.put a.1 a.2 with
  | error => rfl
  | ok m1 =>
    show (m1.put b.1 b.2 >>= pure) = m1.put b.1 b.2
    cases m1.put b.1 b.2 <;> rfl

/-- The executor's memory step of a `KECCAK` (`runOp`'s), its writes' cells below `maxCells`: the
writes `kWrites`, then the read cells covered. -/
theorem keccakMem_eq {s : St} {out base : ℕ} {f : KeccakFlags} {output : KeccakState}
    {cells : List ℕ} (_hbase : base = s.fp + out)
    (hall : ∀ c ∈ (kWrites s.mem s.fp out f output).map (·.1), c < maxCells) :
    (do
      let m ← match f.place with
        | some c => do
          let addresses ← (List.range (placedCells c)).mapM fun k ↦ cellAt s.fp (out + k)
          let low (v : E) : List UInt8 := K.toBytes (v.limb 0) ++ K.toBytes (v.limb 1)
          let bytes := addresses.flatMap fun a ↦ low (s.mem.peek a)
          let bytes := bytes.take (2 * c.val) ++ outputValue output ++
            bytes.drop (2 * c.val + keccakValueBytes)
          let word (i : Nat) : K := K.ofLane (Protocol.KeccakHash.littleEndianLane bytes i)
          addresses.zipIdx.foldlM (fun m (a, k) ↦
            m.put a (E.ofLimbs (word (2 * k)) (word (2 * k + 1)) 0)) s.mem
        | none => (List.range f.written).foldlM (fun m k ↦ do
            m.put (← cellAt s.fp (out + k)) (cellsOfState output f.outOdd ⟨k % 13,
              Nat.mod_lt _ (by native_decide)⟩)) s.mem
      return cells.foldl Mem.ensure m : Except Fault Mem) =
      ((kWrites s.mem s.fp out f output).foldlM (fun m x ↦ m.put x.1 x.2) s.mem >>= fun m ↦
        pure (cells.foldl Mem.ensure m)) := by
  subst _hbase
  unfold kWrites at hall ⊢
  rcases hp : f.place with _ | c <;> simp only [hp] at hall ⊢
  · rw [foldlM_cellAt_eq _ _ fun k hk ↦
      hall _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨k, hk, rfl⟩, rfl⟩)]
  · rw [kPlaced_fst] at hall
    have hadd : ((List.range (placedCells c)).mapM fun k ↦ cellAt s.fp (out + k)) =
        .ok ((List.range (placedCells c)).map fun k ↦ s.fp + (out + k)) :=
      exMapM_eq _ fun k hk ↦ cellAt_eq (hall _ (List.mem_map.mpr ⟨k, hk, rfl⟩))
    rw [hadd, ok_bind]
    simp only [kPlaced, List.foldlM_map]
    rfl

/-- The executor's memory step of a `KECCAK` that succeeds finds its writes' cells below
`maxCells`. -/
theorem keccakMem_lt {s : St} {out base : ℕ} {f : KeccakFlags} {output : KeccakState}
    {cells : List ℕ} {m1 : Mem} (hbase : cellAt s.fp out = .ok base)
    (e : (do
      let m ← match f.place with
        | some c => do
          let addresses ← (List.range (placedCells c)).mapM fun k ↦ cellAt s.fp (out + k)
          let low (v : E) : List UInt8 := K.toBytes (v.limb 0) ++ K.toBytes (v.limb 1)
          let bytes := addresses.flatMap fun a ↦ low (s.mem.peek a)
          let bytes := bytes.take (2 * c.val) ++ outputValue output ++
            bytes.drop (2 * c.val + keccakValueBytes)
          let word (i : Nat) : K := K.ofLane (Protocol.KeccakHash.littleEndianLane bytes i)
          addresses.zipIdx.foldlM (fun m (a, k) ↦
            m.put a (E.ofLimbs (word (2 * k)) (word (2 * k + 1)) 0)) s.mem
        | none => (List.range f.written).foldlM (fun m k ↦ do
            m.put (← cellAt s.fp (out + k)) (cellsOfState output f.outOdd ⟨k % 13,
              Nat.mod_lt _ (by native_decide)⟩)) s.mem
      return cells.foldl Mem.ensure m : Except Fault Mem) = .ok m1) :
    ∀ c ∈ (kWrites s.mem s.fp out f output).map (·.1), c < maxCells := by
  obtain ⟨rfl, hb⟩ := cellAt_ok hbase
  unfold kWrites
  rcases hp : f.place with _ | c <;> simp only [hp] at e ⊢ <;> rw [bind_ok] at e
  · obtain ⟨m2, e, -⟩ := e
    intro c hc'
    simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at hc'
    obtain ⟨k, hk, rfl⟩ := hc'
    exact foldlM_cellAt_lt _ _ _ e k (List.mem_range.mpr hk)
  · obtain ⟨addresses, hadd, -⟩ := e
    have h := exMapM_ok _ _ _ hadd
    rw [kPlaced_fst]
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have hlen := h.length_eq
    simp only [List.length_range] at hlen
    have hk' := List.mem_range.mp hk
    have := cellAt_ok (forall₂_getElem h (i := k) (by simpa using hk') (by omega))
    rw [List.getElem_range] at this
    rw [← this.1]
    exact this.2

/-- **A successful `KECCAK` step**, taken apart: its cells, their words `cells` (`0` past the
operands), its output and its writes. -/
theorem keccak_ok {C : Ctx} {s s' : St} {ins : Array ℕ} {out : ℕ} {f : KeccakFlags}
    (e : runOp C s (.keccak ins out f) = .ok s') :
    ∃ (cells : Fin 17 → E) (output : KeccakState) (m1 : Mem),
      (∀ c ∈ kReads s.fp ins, c < maxCells) ∧
      (∀ c : Fin 17, c.val < ins.size → s.mem.get (kCell s.fp ins c) = some (cells c)) ∧
      (∀ c : Fin 17, ins.size ≤ c.val → cells c = 0) ∧
      kOutput cells f = some output ∧
      (∀ c ∈ (kWrites s.mem s.fp out f output).map (·.1), c < maxCells) ∧
      s.fp + out < maxCells ∧
      (kWrites s.mem s.fp out f output).foldlM (fun m x ↦ m.put x.1 x.2) s.mem = .ok m1 ∧
      s' = { s with mem := (kReads s.fp ins).foldl Mem.ensure m1, pc := s.pc + 1 } := by
  simp only [runOp, bind_ok] at e
  obtain ⟨cells, hcells, words, hwords, e⟩ := e
  split at e
  on_goal 2 => cases e
  rename_i inp hinp
  simp only [bind_ok, pure_ok] at e
  obtain ⟨base, hbase, s2, hs2, rfl⟩ := e
  obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs2
  have hall := keccakMem_lt hbase hm
  obtain ⟨rfl, hb⟩ := cellAt_ok hbase
  have hm := (keccakMem_eq (s := s) (output := keccakF1600 inp) (cells := cells) rfl hall).symm.trans hm
  rw [bind_ok] at hm
  obtain ⟨m1, hm1, hm⟩ := hm
  rw [pure_ok] at hm
  subst hm
  have hc := exMapM_ok _ _ _ hcells
  have hw := exMapM_ok _ _ _ hwords
  have hceq : cells = kReads s.fp ins :=
    forall₂_eq_map (hc.imp fun _ _ h ↦ (cellAt_ok h).1)
  subst hceq
  have hlc : (kReads s.fp ins).length = ins.size := by simp [kReads]
  have hlw : words.length = ins.size := by rw [← hw.length_eq, hlc]
  refine ⟨fun c ↦ words.getD c.val 0, keccakF1600 inp, m1, fun c hc' ↦ ?_, fun c hc' ↦ ?_,
    fun c hc' ↦ ?_, by rw [kOutput, hinp]; rfl, hall, hb, hm1, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    have h := forall₂_getElem hc hj (by simpa [kReads] using hj)
    simpa [kReads] using (cellAt_ok h).2
  · have h := forall₂_getElem hw (i := c.val) (by rw [hlc]; exact hc') (by rw [hlw]; exact hc')
    have h' := Mem.read_ok h
    show _ = some (words.getD c.val 0)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlw]; exact hc'),
      Option.getD_some]
    simpa [kCell, kReads, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hc'] using h'
  · show words.getD c.val 0 = 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlw]; exact hc')]
    rfl

/-! ## The step -/

/-- What the output cells a `KECCAK` at `fp` reads back hold on `rd`, its output `output`: under
a placed write its value at its byte of the `placedCells` cells, otherwise its first `written`
cells in the layout `outOdd`. -/
def KOut (rd : K → Option E) (fp out : ℕ) (f : KeccakFlags) (output : KeccakState) : Prop :=
  match f.place with
  | some c => ∃ cells : List E, cells.length = placedCells c ∧
      (∀ k (hk : k < cells.length), rd (g ^ (fp + (out + k))) = some cells[k]) ∧
      (∀ x ∈ cells, x.limb 2 = 0) ∧ placedBytes c cells = outputValue output
  | none => ∀ c : Fin 13, c.val < f.written →
      rd (g ^ (fp + (out + c.val))) = some (cellsOfState output f.outOdd c)

theorem outputValue_length (output : KeccakState) : (outputValue output).length = keccakValueBytes := by
  simp [outputValue, Protocol.KeccakHash.wordBytes, keccakValueBytes]

/-- A reader that reads a `KECCAK`'s writes reads its output back. -/
theorem kOut_of_writes {rd : K → Option E} {m : Mem} {fp out : ℕ} {f : KeccakFlags}
    {output : KeccakState} (hw : ∀ x ∈ kWrites m fp out f output, rd (g ^ x.1) = some x.2) :
    KOut rd fp out f output := by
  unfold KOut
  unfold kWrites at hw
  split
  · rename_i c hc
    simp only [hc, kPlaced_eq] at hw
    have hn : 2 * c.val + keccakValueBytes ≤ 16 * placedCells c := by
      have := c.isLt
      simp only [placedCells, placedCellsAt, keccakValueBytes]
      omega
    refine ⟨placedWrite c ((List.range (placedCells c)).map fun k ↦ m.peek (fp + (out + k)))
      (outputValue output), by simp [placedWrite_length], fun k hk ↦ ?_, placedWrite_limb_two c _ _,
      placedBytes_placedWrite c _ (outputValue_length output) (by simpa using hn)⟩
    have hk' : k < placedCells c := by simpa [placedWrite_length] using hk
    have hlt : k < (((List.range (placedCells c)).map fun k ↦ fp + (out + k)).zip
        (placedWrite c ((List.range (placedCells c)).map fun k ↦ m.peek (fp + (out + k)))
          (outputValue output))).length := by
      simp [placedWrite_length]; omega
    have := hw _ (List.getElem_mem hlt)
    simp only [List.getElem_zip] at this
    simpa using this
  · rename_i hc
    simp only [hc] at hw
    intro c hcw
    have := hw _ (List.mem_map.mpr ⟨c.val, List.mem_range.mpr hcw, rfl⟩)
    rwa [show (⟨c.val % 13, Nat.mod_lt _ (by native_decide)⟩ : Fin 13) = c from
      Fin.ext (Nat.mod_eq_of_lt c.isLt)] at this

/-- Reading the seventeen cells, each reading its word. -/
theorem readCells_eq {read : K → Option E} {fp : K} {offset : Fin 17 → K} {f : Fin 17 → E}
    (h : ∀ c, read (fp * offset c) = some (f c)) : readCells read fp offset = some f := by
  have key : ∀ l : List (Fin 17), l.foldr (fun (c : Fin 17) (acc : Option (Fin 17 → E)) ↦ do
      let v ← read (fp * offset c)
      let rest ← acc
      pure fun c' ↦ if c' = c then v else rest c') (some fun _ ↦ (0 : E)) =
        some fun c' ↦ if c' ∈ l then f c' else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      rw [List.foldr_cons, ih]
      simp only [h c, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
      funext c'
      by_cases hc : c' = c
      · subst hc; simp
      · simp [hc]
  unfold readCells
  rw [key]
  congr 1; funext c; simp

/-- **A `KECCAK` is a step of the ISA** on a reader that reads its cells' words `cells`, which
form an input, and that reads its output back. -/
theorem keccak_exec {rd : K → Option E} {pc fp out : ℕ} {om : Fin 4 → K} {otail ob8 ocap : K}
    {ox : Fin 2 → K} {f : KeccakFlags} {cells : Fin 17 → E} {output : KeccakState}
    (hc : readCells rd (g ^ fp) (keccakInputCellOffset om otail ob8 ocap ox) = some cells)
    (hin : kOutput cells f = some output) (hout : KOut rd fp out f output) :
    executeWith rd ⟨g ^ pc, g ^ fp⟩ (.keccak om otail ob8 ocap (g ^ out) ox f) =
      some ⟨g ^ (pc + 1), g ^ fp⟩ := by
  obtain ⟨input, hinput, rfl⟩ := Option.map_eq_some_iff.mp hin
  unfold KOut at hout
  simp only [executeWith, hc, hinput, Option.bind_eq_bind, Option.bind_some, Registers.next,
    ← pow_succ']
  split
  · rename_i c hp
    simp only [hp] at hout
    obtain ⟨cells, hcl, hrd, h2, hb⟩ := hout
    have hmap : (List.range (placedCells c)).mapM (fun k ↦ rd (g ^ fp * (g ^ k * g ^ out))) =
        some cells := by
      have hl : (List.range (placedCells c)).map (fun k ↦ cells.getD k 0) = cells := by
        apply List.ext_getElem (by simp [hcl])
        intro i h1 h2
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < cells.length by omega)]
      rw [← hl]
      refine optMapM_eq _ fun k hk ↦ ?_
      have hk' : k < cells.length := by rw [hcl]; exact List.mem_range.mp hk
      rw [← pow_add, ← pow_add, Nat.add_comm k out, hrd k hk',
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    simp only [hmap, Option.bind_some, Option.pure_def]
    simp only [guard, hb, and_true, eq_true h2, ↓reduceIte]
    rfl
  · rename_i hp
    simp only [hp] at hout
    have h : ∀ c : Fin 13, c.val < f.written →
        rd (g ^ fp * (g ^ c.val * g ^ out)) = some (cellsOfState (keccakF1600 input) f.outOdd c) :=
      fun c hcw ↦ by rw [← pow_add, ← pow_add, Nat.add_comm c.val out]; exact hout c hcw
    simp only [guard_some h, Option.bind_some, Option.pure_def]

/-- A `KECCAK` step moves to the next instruction. -/
theorem executeWith_keccak_next {rd : K → Option E} {r r' : Registers K} {om : Fin 4 → K}
    {otail ob8 ocap oout : K} {ox : Fin 2 → K} {f : KeccakFlags}
    (h : executeWith rd r (.keccak om otail ob8 ocap oout ox f) = some r') : r' = r.next := by
  unfold executeWith at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨_, -, _, -, h⟩ := h
  split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, h⟩ := h
    exact (Option.some.inj h).symm
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h
    exact (Option.some.inj h).symm

/-- A successful `KECCAK` extends the memory and keeps it well formed, every write landing. -/
theorem keccak_mem {C : Ctx} {s s' : St} {ins : Array ℕ} {out : ℕ} {f : KeccakFlags}
    (hs : s.Good) (e : runOp C s (.keccak ins out f) = .ok s') :
    ∃ (cells : Fin 17 → E) (output : KeccakState),
      s.mem ≤ s'.mem ∧ s'.Good ∧
      (∀ c : Fin 17, c.val < ins.size → s.mem.get (kCell s.fp ins c) = some (cells c)) ∧
      kOutput cells f = some output ∧
      (∀ x ∈ kWrites s.mem s.fp out f output, s'.mem.get x.1 = some x.2) ∧
      s'.pc = s.pc + 1 ∧ s'.fp = s.fp ∧ s'.steps = s.steps := by
  obtain ⟨cells, output, m1, -, hget, -, hout, -, -, hm1, rfl⟩ := keccak_ok e
  have hW := Mem.foldlM_ok (fun m (x : ℕ × E) ↦ m.put x.1 x.2)
    (fun x m ↦ m.get x.1 = some x.2) (fun _ _ _ h hle ↦ hle.get _ _ h)
    (fun _ _ _ hm e ↦ Mem.put_ok hm e) _ _ _ hs.wf hm1
  obtain ⟨hle2, hwf2⟩ := Mem.foldl_ensure _ m1 hW.2.1
  exact ⟨cells, output, Mem.le_trans hW.1 hle2, ⟨hwf2, hs.dl⟩, hget, hout,
    fun x hx ↦ hle2.get _ _ (hW.2.2 x hx), rfl, rfl, rfl⟩

/-- **A successful `KECCAK` is a step of the ISA.** -/
theorem keccak_spec {C : Ctx} {s s' : St} {out : ℕ} {f : KeccakFlags} {om : Fin 4 → K}
    {otail ob8 ocap : K} {ox : Fin 2 → K} {l : List ℕ}
    (hl : List.Forall₂ (fun c k ↦ g ^ k = keccakInputCellOffset om otail ob8 ocap ox c)
      (List.finRange 17) l)
    (hs : s.Good) (hfp : s.fp < maxCells) (hpc : s.pc < C.ops.size)
    (e : runOp C s (.keccak l.toArray out f) = .ok s') :
    OpSpec (.keccak om otail ob8 ocap (g ^ out) ox f) C.ops.size s s' := by
  obtain ⟨cells, output, hle, hgood, hget, hout, hw, hpc', hfp', hst⟩ := keccak_mem hs e
  refine ⟨hgood, hle, hst, by omega, by omega, fun M rd hM hF ↦ ?_⟩
  have hll : l.length = 17 := by rw [← hl.length_eq, List.length_finRange]
  rw [hpc', hfp']
  refine keccak_exec (cells := cells) (readCells_eq fun c ↦ ?_) hout
    (kOut_of_writes (m := s.mem) fun x hx ↦ hF.get hM (hw x hx))
  have hk := forall₂_getElem hl (i := c.val) (by simp) (by rw [hll]; exact c.isLt)
  simp only [List.getElem_finRange, Fin.cast_mk] at hk
  rw [← hk, ← pow_add]
  have := hF.get (Mem.le_trans hle hM) (hget c (by simp [hll]))
  simpa [kCell, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hll]; exact c.isLt)]
    using this

end

end LeanVM.Prover.Exec
