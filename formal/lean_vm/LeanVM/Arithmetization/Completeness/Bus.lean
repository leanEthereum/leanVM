/-
  LeanVM.Arithmetization.Completeness.Bus

  What a row sends on each of the six channels, and the counts the reads of a sequence of rows
  get.
-/

module

public import LeanVM.Arithmetization.Completeness.Rows
public import LeanVM.Arithmetization.Completeness.Balance
public import LeanVM.Arithmetization.Completeness.Skeletons

@[expose] public section

/-!
# Rows with their counts

A row of the witness is a skeleton (`Completeness.Skeletons`: a state and the instruction fetched
there) together with the numbers of its reads: `PRow`. The `j`-th memory read of a row has count
`g^(exps j)` and its bytecode read `g^bc`. `mkRows` writes the rows of a list of skeletons,
threading two counters through it: how many times each memory cell and each bytecode slot has been
read so far, so the numbers a cell's reads get are `0, 1, 2, …` in the order of the list
(`Completeness.Balance`).

`nextOf` is the state a skeleton steps to, `SkelOk` says a skeleton is the instruction fetched at
its counter and executes, and for a row of such a skeleton `PRow.sends` is what it sends
(`Completeness.Rows`). Its memory pulls and pushes are the messages `memMsg a e` of the cells it
reads, with the number `e` and `e + 1`, so that the pulls and pushes of all the rows are the
sequences the chain lemma takes (`mkRows_memPulls`, `mkRows_memPushes`), and besides them a
row's cancelled pairs (`skipsOf`: a `KECCAK`'s unwritten output cells, pulled and pushed as one
tuple), the same on both sides; the same for the bytecode (`mkRows_bcPulls`, `mkRows_bcPushes`).

## Wrong readings excluded

* The number of a read counts the reads of its own cell, not of the table: a cell read by two
  tables is numbered across both, which is why the rows of all six tables are numbered as one
  sequence.
* The pushed count is `g · count`, which is `g^(e + 1)` for the pulled `g^e` (`pow_succ'`), never
  `g^e + 1`.
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics

/-! ## Rows with counts -/

/-- A row of the witness: a skeleton, the numbers of its memory reads in the circuit's order, and of
its bytecode read. -/
structure PRow where
  /-- The state the row is stepped from and the instruction fetched there. -/
  sk : Skel
  /-- The number of each memory read: the count of the `j`-th read is `g^(exps j)`. -/
  exps : List ℕ
  /-- The number of the bytecode read: its count is `g^bc`. -/
  bc : ℕ

/-- The count of the `j`-th memory read of a row. -/
noncomputable def PRow.cnt (r : PRow) (j : ℕ) : K := g ^ r.exps.getD j 0

/-- The state a skeleton steps to over the image `img`: the successor `execute` computes, the
state itself if the instruction fails. -/
noncomputable def nextOf {κ : ℕ} (img : MemoryImage κ) (sk : Skel) : Registers K :=
  (execute img sk.regs sk.ins).getD sk.regs

/-- A skeleton is sound for the program and the image: the program fetches its instruction at its
counter, the instruction executes from its state, and a `KECCAK` holds at its position after its
previous state. -/
def SkelOk {κ : ℕ} (prog : LeanIsaProgram) (img : MemoryImage κ) (sk : Skel) : Prop :=
  prog.fetch sk.pc = some sk.ins ∧ (∃ next, execute img sk.regs sk.ins = some next) ∧
    sk.KeccakHolds prog img

/-- The raw row of a row of the witness, in the table of its instruction's opcode. -/
noncomputable def PRow.raw {κ : ℕ} (img : MemoryImage κ) (r : PRow) : Array K :=
  rowOf img r.sk r.cnt (g ^ r.bc)

/-- What a row of the witness sends, up to the order on each channel (`canonSends`): its reads and
its cancelled pairs (`skipsOf`, a `KECCAK`'s gated cells its flags leave off). -/
noncomputable def PRow.sends {κ : ℕ} (img : MemoryImage κ) (r : PRow) : List (String × Array K) :=
  canonSends img r.sk (nextOf img r.sk) r.cnt (g ^ r.bc)

/-- The messages of a row of the witness on a channel other than the memory pair are those of its
reads' `sendsOf`. -/
theorem PRow.sends_filter_of_ne {κ : ℕ} (img : MemoryImage κ) (r : PRow) {n : String}
    (h1 : n ≠ MemPull.name) (h2 : n ≠ MemPush.name) :
    ((r.sends img).filter (·.1 = n)).map (·.2) =
      ((sendsOf r.sk.pc r.sk.fp (nextOf img r.sk) (g ^ r.bc) (busEntry r.sk.ins)
        (readsOf img r.sk.fp r.cnt r.sk.ins)).filter (·.1 = n)).map (·.2) := by
  rw [PRow.sends, canonSends, List.filter_append, List.map_append,
    skipSends_filter_eq_nil _ h1 h2, List.append_nil]

/-- The cancelled pairs of a row, as memory messages. -/
noncomputable def PRow.skipMsgs {κ : ℕ} (img : MemoryImage κ) (r : PRow) : List (Array K) :=
  (skipsOf img r.sk r.cnt).map fun x ↦ memMsgOf x.1 x.2.1 x.2.2

/-- The row circuit of a row of a sound skeleton sends what `PRow.sends` says, on every channel up
to order. -/
theorem PRow.rowSends_raw {κ : ℕ} {prog : LeanIsaProgram} {img : MemoryImage κ} {r : PRow}
    (h : SkelOk prog img r.sk) (data : ProverData K) (n : String) :
    (chanOf n (rowSends (opComponent r.sk.ins.opcode) (Environment.fromArray (r.raw img) data))).Perm
      (chanOf n (r.sends img)) := by
  obtain ⟨hf, ⟨next, hn⟩, hk⟩ := h
  have := rowOf_sends hf hn hk r.cnt (g ^ r.bc) data n
  rw [PRow.raw, PRow.sends]
  simpa [nextOf, hn] using this

/-- The rows of a list of skeletons, threading the counters of the memory cells and of the bytecode
slots read so far through it. -/
noncomputable def mkRows {κ : ℕ} (img : MemoryImage κ) :
    (K → ℕ) → (K → ℕ) → List Skel → List PRow
  | _, _, [] => []
  | sm, sb, sk :: rest =>
      ⟨sk, readExps sm (readAddrs img sk.fp sk.ins), sb sk.pc⟩ ::
        mkRows img (readBump sm (readAddrs img sk.fp sk.ins)) (readBump sb [sk.pc]) rest

/-- The skeletons of the rows are the skeletons. -/
theorem mkRows_sk {κ : ℕ} (img : MemoryImage κ) (sm sb : K → ℕ) (S : List Skel) :
    (mkRows img sm sb S).map (·.sk) = S := by
  induction S generalizing sm sb with
  | nil => rfl
  | cons sk S ih => simp [mkRows, ih]

/-! ## The messages of the memory and bytecode pairs -/

/-- The message of the memory cell `a` with the number `e`: `(a, g^e, v)` for the word the image
holds at `a`. -/
noncomputable def memMsg {κ : ℕ} (img : MemoryImage κ) (a : K) (e : ℕ) : Array K :=
  memMsgOf a (g ^ e) (img.limbsAt a)

/-- The entry the program holds at the counter `pc`, `0` where it holds none. -/
noncomputable def entryAt (prog : LeanIsaProgram) (pc : K) : Vector K 13 :=
  match prog.fetch pc with
  | some ins => busEntry ins
  | none => 0

/-- The message of the bytecode slot at `pc` with the number `e`. -/
noncomputable def bcMsg (prog : LeanIsaProgram) (pc : K) (e : ℕ) : Array K :=
  bcMsgOf pc (g ^ e) (entryAt prog pc)

/-- A row's memory pulls are the messages of the cells it reads, numbered as its row says, then its
cancelled pairs. -/
theorem PRow.memPulls_eq {κ : ℕ} (img : MemoryImage κ) (r : PRow)
    (h : r.exps.length = (readAddrs img r.sk.fp r.sk.ins).length) :
    ((r.sends img).filter (·.1 = MemPull.name)).map (·.2) =
      List.zipWith (fun a e ↦ memMsg img a e) (readAddrs img r.sk.fp r.sk.ins) r.exps ++
        r.skipMsgs img := by
  rw [PRow.sends, canonSends, List.filter_append, List.map_append, skipSends_memPull,
    sendsOf_memPull, readsOf]
  congr 1
  have := mapIdx_eq_zipWith (fun a e ↦ ((a, g ^ e, img.limbsAt a) : K × K × Vector K 2)) r.exps
    (readAddrs img r.sk.fp r.sk.ins) h
  simp only [PRow.cnt] at *
  rw [this, List.map_zipWith]
  rfl

/-- A row's memory pushes are the messages of the cells it reads, numbered one higher, then its
cancelled pairs. -/
theorem PRow.memPushes_eq {κ : ℕ} (img : MemoryImage κ) (r : PRow)
    (h : r.exps.length = (readAddrs img r.sk.fp r.sk.ins).length) :
    ((r.sends img).filter (·.1 = MemPush.name)).map (·.2) =
      List.zipWith (fun a e ↦ memMsg img a (e + 1)) (readAddrs img r.sk.fp r.sk.ins) r.exps ++
        r.skipMsgs img := by
  rw [PRow.sends, canonSends, List.filter_append, List.map_append, skipSends_memPush,
    sendsOf_memPush, readsOf]
  congr 1
  have := mapIdx_eq_zipWith (fun a e ↦ ((a, g ^ e, img.limbsAt a) : K × K × Vector K 2)) r.exps
    (readAddrs img r.sk.fp r.sk.ins) h
  simp only [PRow.cnt] at *
  rw [this, List.map_zipWith]
  congr 1
  funext a e
  simp only [memMsg, pow_succ']

/-- The memory pulls of the rows of a list of skeletons are, up to order, the messages of its
reads, numbered by the chain: the reads of the list, in order, with the numbers from the counters
`sm`; then the rows' cancelled pairs. -/
theorem mkRows_memPulls {κ : ℕ} (img : MemoryImage κ) (sm sb : K → ℕ) (S : List Skel) :
    ((mkRows img sm sb S).flatMap
        (fun r ↦ ((r.sends img).filter (·.1 = MemPull.name)).map (·.2))).Perm
      (List.zipWith (fun a e ↦ memMsg img a e) (S.flatMap fun sk ↦ readAddrs img sk.fp sk.ins)
        (readExps sm (S.flatMap fun sk ↦ readAddrs img sk.fp sk.ins)) ++
        (mkRows img sm sb S).flatMap (PRow.skipMsgs img)) := by
  induction S generalizing sm sb with
  | nil => simp [mkRows, readExps]
  | cons sk S ih =>
    simp only [mkRows, List.flatMap_cons]
    rw [readExps_append, List.zipWith_append (by rw [readExps_length]),
      PRow.memPulls_eq img ⟨sk, readExps sm (readAddrs img sk.fp sk.ins), sb sk.pc⟩
        (readExps_length _ _)]
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine (List.Perm.append_left _ (ih _ _)).trans ?_
    simp only [← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

/-- The memory pushes of the rows of a list of skeletons, likewise. -/
theorem mkRows_memPushes {κ : ℕ} (img : MemoryImage κ) (sm sb : K → ℕ) (S : List Skel) :
    ((mkRows img sm sb S).flatMap
        (fun r ↦ ((r.sends img).filter (·.1 = MemPush.name)).map (·.2))).Perm
      (List.zipWith (fun a e ↦ memMsg img a (e + 1))
        (S.flatMap fun sk ↦ readAddrs img sk.fp sk.ins)
        (readExps sm (S.flatMap fun sk ↦ readAddrs img sk.fp sk.ins)) ++
        (mkRows img sm sb S).flatMap (PRow.skipMsgs img)) := by
  induction S generalizing sm sb with
  | nil => simp [mkRows, readExps]
  | cons sk S ih =>
    simp only [mkRows, List.flatMap_cons]
    rw [readExps_append, List.zipWith_append (by rw [readExps_length]),
      PRow.memPushes_eq img ⟨sk, readExps sm (readAddrs img sk.fp sk.ins), sb sk.pc⟩
        (readExps_length _ _)]
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine (List.Perm.append_left _ (ih _ _)).trans ?_
    simp only [← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

/-- A row of a skeleton the program fetches pulls the bytecode entry at its counter with its
number. -/
theorem PRow.bcPulls_eq {κ : ℕ} {prog : LeanIsaProgram} (img : MemoryImage κ) (r : PRow)
    (h : prog.fetch r.sk.pc = some r.sk.ins) :
    ((r.sends img).filter (·.1 = BytecodePull.name)).map (·.2) = [bcMsg prog r.sk.pc r.bc] := by
  rw [PRow.sends_filter_of_ne img r (by simp [BytecodePull, MemPull])
    (by simp [BytecodePull, MemPush]), sendsOf_bcPull, bcMsg, entryAt, h]

/-- … and pushes it with the next. -/
theorem PRow.bcPushes_eq {κ : ℕ} {prog : LeanIsaProgram} (img : MemoryImage κ) (r : PRow)
    (h : prog.fetch r.sk.pc = some r.sk.ins) :
    ((r.sends img).filter (·.1 = BytecodePush.name)).map (·.2) =
      [bcMsg prog r.sk.pc (r.bc + 1)] := by
  rw [PRow.sends_filter_of_ne img r (by simp [BytecodePush, MemPull])
    (by simp [BytecodePush, MemPush]), sendsOf_bcPush, bcMsg, entryAt, h, pow_succ']

/-- The bytecode pulls of the rows of a list of fetched skeletons are the messages of their
counters, numbered by the chain over the counters. -/
theorem mkRows_bcPulls {κ : ℕ} {prog : LeanIsaProgram} (img : MemoryImage κ) (sm sb : K → ℕ)
    (S : List Skel) (hS : ∀ sk ∈ S, prog.fetch sk.pc = some sk.ins) :
    (mkRows img sm sb S).flatMap
        (fun r ↦ ((r.sends img).filter (·.1 = BytecodePull.name)).map (·.2)) =
      List.zipWith (fun pc e ↦ bcMsg prog pc e) (S.map (·.pc)) (readExps sb (S.map (·.pc))) := by
  induction S generalizing sm sb with
  | nil => simp [mkRows, readExps]
  | cons sk S ih =>
    simp only [mkRows, List.flatMap_cons, List.map_cons, readExps, List.zipWith_cons_cons]
    rw [PRow.bcPulls_eq img _ (hS sk List.mem_cons_self)]
    simp only [List.singleton_append]
    congr 1
    exact ih _ _ fun sk' h ↦ hS sk' (List.mem_cons_of_mem _ h)

/-- The bytecode pushes of the rows of a list of fetched skeletons, likewise. -/
theorem mkRows_bcPushes {κ : ℕ} {prog : LeanIsaProgram} (img : MemoryImage κ) (sm sb : K → ℕ)
    (S : List Skel) (hS : ∀ sk ∈ S, prog.fetch sk.pc = some sk.ins) :
    (mkRows img sm sb S).flatMap
        (fun r ↦ ((r.sends img).filter (·.1 = BytecodePush.name)).map (·.2)) =
      List.zipWith (fun pc e ↦ bcMsg prog pc (e + 1)) (S.map (·.pc))
        (readExps sb (S.map (·.pc))) := by
  induction S generalizing sm sb with
  | nil => simp [mkRows, readExps]
  | cons sk S ih =>
    simp only [mkRows, List.flatMap_cons, List.map_cons, readExps, List.zipWith_cons_cons]
    rw [PRow.bcPushes_eq img _ (hS sk List.mem_cons_self)]
    simp only [List.singleton_append]
    congr 1
    exact ih _ _ fun sk' h ↦ hS sk' (List.mem_cons_of_mem _ h)

/-- The state pulls of the rows are the states of the skeletons. -/
theorem mkRows_statePulls {κ : ℕ} (img : MemoryImage κ) (sm sb : K → ℕ) (S : List Skel) :
    (mkRows img sm sb S).flatMap
        (fun r ↦ ((r.sends img).filter (·.1 = StatePull.name)).map (·.2)) =
      S.map fun sk ↦ #[sk.pc, sk.fp] := by
  have h : ∀ r : PRow, ((r.sends img).filter (·.1 = StatePull.name)).map (·.2) =
      [#[r.sk.pc, r.sk.fp]] := fun r ↦ by
    rw [PRow.sends_filter_of_ne img r (by simp [StatePull, MemPull]) (by simp [StatePull, MemPush])]
    exact sendsOf_statePull _ _ _ _ _ _
  simp only [h]
  rw [flatMap_singleton_eq_map]
  calc (mkRows img sm sb S).map (fun r ↦ #[r.sk.pc, r.sk.fp])
      = ((mkRows img sm sb S).map (·.sk)).map (fun sk ↦ #[sk.pc, sk.fp]) := by
        rw [List.map_map]; rfl
    _ = S.map (fun sk ↦ #[sk.pc, sk.fp]) := by rw [mkRows_sk]

/-- The state pushes of the rows are the successors of the skeletons. -/
theorem mkRows_statePushes {κ : ℕ} (img : MemoryImage κ) (sm sb : K → ℕ) (S : List Skel) :
    (mkRows img sm sb S).flatMap
        (fun r ↦ ((r.sends img).filter (·.1 = StatePush.name)).map (·.2)) =
      S.map fun sk ↦ #[(nextOf img sk).pc, (nextOf img sk).fp] := by
  have h : ∀ r : PRow, ((r.sends img).filter (·.1 = StatePush.name)).map (·.2) =
      [#[(nextOf img r.sk).pc, (nextOf img r.sk).fp]] := fun r ↦ by
    rw [PRow.sends_filter_of_ne img r (by simp [StatePush, MemPull]) (by simp [StatePush, MemPush])]
    exact sendsOf_statePush _ _ _ _ _ _
  simp only [h]
  rw [flatMap_singleton_eq_map]
  calc (mkRows img sm sb S).map (fun r ↦ #[(nextOf img r.sk).pc, (nextOf img r.sk).fp])
      = ((mkRows img sm sb S).map (·.sk)).map
          (fun sk ↦ #[(nextOf img sk).pc, (nextOf img sk).fp]) := by
        rw [List.map_map]; rfl
    _ = S.map (fun sk ↦ #[(nextOf img sk).pc, (nextOf img sk).fp]) := by rw [mkRows_sk]

/-! ## Every cell a sound skeleton reads is an address -/

/-- Every cell a sound skeleton's instruction reads is an address of the image: for a `KECCAK`, the
cells its flags make it read, which its row reads. -/
theorem readAddrs_valid_of_ok {κ : ℕ} {prog : LeanIsaProgram} {img : MemoryImage κ} {sk : Skel}
    (h : SkelOk prog img sk) : ∀ a ∈ readAddrs img sk.fp sk.ins, ∃ w, img.read a = some w := by
  obtain ⟨hf, ⟨next, hn⟩, hk⟩ := h
  obtain ⟨pc, fp, ins, p, prev, v⟩ := sk
  simp only [Skel.regs] at hn hf
  by_cases hop : ins.opcode = .keccak
  · cases ins with
    | keccak om orun ob8 otok oout imm f =>
      obtain ⟨out, hrow⟩ := hk rfl
      obtain ⟨cells, input, hcells, -, -, htok, hsw, hw0, hw1, hmore⟩ := keccakRow?_facts hf hrow
      have hread := (readMessage_eq_some_iff _ _ _ _ _).mp hcells
      have hcell : ∀ c : Fin 9, f.skips c = false →
          ∃ w, img.read (fp * keccakMessageOffset om orun ob8 c) = some w := fun c hc ↦
        ⟨_, by simpa [hc] using hread c⟩
      have hout : f.w0 = true → ∃ w, img.read (fp * oout) = some w := fun hb ↦ by
        cases hs : f.sw with
        | none => exact ⟨_, hw0 hs hb⟩
        | some c => obtain ⟨-, a, b, ha, -⟩ := hsw c hs; exact ⟨a, ha⟩
      have hout1 : f.w1 = true → ∃ w, img.read (fp * (g * oout)) = some w := fun hb ↦ by
        cases hs : f.sw with
        | none => exact ⟨_, hw1 hs hb⟩
        | some c => obtain ⟨-, a, b, -, hb', -⟩ := hsw c hs; exact ⟨b, hb'⟩
      intro a ha
      obtain ⟨⟨b, a'⟩, hm, rfl⟩ := List.mem_map.mp ha
      obtain ⟨hz, hb⟩ := List.mem_filter.mp hm
      simp only [keccakGates, keccakAddrs, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        Prod.mk.injEq, List.not_mem_nil, or_false] at hz
      rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcell 0 (by simpa [KeccakFlagBits.skips] using hb)
      · exact hcell 1 (by simp [KeccakFlagBits.skips])
      · exact hcell 2 (by simp [KeccakFlagBits.skips])
      · exact hcell 3 (by simpa [KeccakFlagBits.skips] using hb)
      · exact hcell 4 (by simpa [KeccakFlagBits.skips] using hb)
      · exact hcell 5 (by simp [KeccakFlagBits.skips])
      · exact hcell 6 (by simp [KeccakFlagBits.skips])
      · exact hcell 7 (by simp [KeccakFlagBits.skips])
      · exact hcell 8 (by simp [KeccakFlagBits.skips])
      · exact ⟨_, htok hb⟩
      · exact hout hb
      · exact hout1 hb
      · exact ⟨_, hmore hb⟩
    | _ => simp [LeanIsaInstruction.opcode] at hop
  · exact readAddrs_valid_of_exec hop hn

end LeanVM.Arithmetization
