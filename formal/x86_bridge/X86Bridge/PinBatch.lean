module

public import X86Bridge.WitBatch
public import X86Bridge.BatchADPost
public import X86Bridge.FieldGPow
public import X86.Model.Aggregation.Node
public import X86.Pilot.BatchHADImg

/-!
# The batching's pin: the Rust model is `formal/`'s `aggregateDeferredClaims`

`Deferred.aggregateDeferredClaims cnt` (`X86.Model.Aggregation.Deferred`, the model the binary's contract states) is
`formal/`'s `LeanVM.FvEntry.Batch.aggregateDeferredClaims` on `Wit.BatchShape` (the arguments are `formal/`'s) and
`Wit.BatchDims` (the node's dimensions), where the count's model `cnt` is `g^n` (`CntOk`):

- `inAt_of_shape`: the model's input (`Deferred.inOf`) holds `formal/`'s arguments (`BatchAD.InAt`);
- `dims_of_shape`: the model's guard holds;
- `agg_none`: where no batching nonce below `u64::MAX` passes, `formal/` returns nothing;
- `batchPin_model`: the pin, the nonce's two cases (`BatchAD.aggregateDeferredClaims_eq` where it passes);
  `batchPin_ofModels`: `Wit.BatchPin` of the node's models.
-/

@[expose] public section

namespace X86Bridge.Pin

open X86 X86.Model LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Guest.Prover
open LeanVM.Protocol.Verifier (gpow)
open LeanVM.FvEntry.Batch (aggregateDeferredClaims observe fromLabel)
open X86.Pilot.NodeAggModel (Fns Defer)
open X86.Pilot.ADModel (In IsNonce lamBits f1 cells run)
open X86.Model.Aggregation
open X86Bridge.BatchAD (vE InAt ChildrenAt ARel)
open X86Bridge.Wit (BatchShape BatchDims BatchPin eV strmE pushStrm)

/-- The count's model is `g^n` (`cells::count`). -/
def CntOk (cnt : Nat → V) : Prop := ∀ n, vE (cnt n) = gpow n

/-- `formal/`'s count, as `WitPinned.pinned` takes it. -/
def cntF (n : Nat) : V := X86.Pilot.ADModel.ofW (addressOfIndex n).toBitVec

theorem cntOk_cntF : CntOk cntF := fun n => by
  unfold cntF
  rw [BatchAD.vE_ofW]
  unfold X86Bridge.Hash.eOf
  rw [ofLimbs_eq, show BF64.ofBitVec (addressOfIndex n).toBitVec = addressOfIndex n from rfl,
    X86Bridge.Field.ofK_addressOfIndex, show BF64.ofBitVec (0 : BitVec 64) = (0 : K) from rfl, ofK_zero, zero_mul,
    add_zero]

/-- **`g_pow` in a loaded image is `cntF`** (`BatchHAD.ImgVals.cnt` of the pinned count). -/
theorem cntF_image {hHost : X86.XHost} {m : MachineData} (h : X86.Code.ImageLoaded m) (n : Nat) (hn : n < 2 ^ 32) :
    X86.Pilot.ADModel.ofW (X86.Pilot.ADDefs.gpowAt m n) = cntF n := by
  have hg := X86Bridge.Field.gpowM_eq_of_image (m := { m with regs := m.regs.set64 .rdi (BitVec.ofNat 64 n) }) h
  have he : X86.Pilot.GPow.eOf { m with regs := m.regs.set64 .rdi (BitVec.ofNat 64 n) } = n := by
    unfold X86.Pilot.GPow.eOf
    rw [X86.Sym.get64_set64_self, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide), Nat.mod_eq_of_lt hn]
  rw [he] at hg
  have e := congrArg BF64.toBitVec hg
  rw [BF64.toBitVec_ofBitVec] at e
  unfold cntF X86.Pilot.ADDefs.gpowAt
  rw [e]

/-! ## Lists -/

/-- Entries `2 i` and `2 i + 1` of a list of pairs flattened. -/
theorem flatMap_pair {α β : Type} (f g : α → β) : ∀ (l : List α) (i : Nat) (h : i < l.length),
    (l.flatMap fun a => [f a, g a])[2 * i]? = some (f l[i]) ∧
      (l.flatMap fun a => [f a, g a])[2 * i + 1]? = some (g l[i])
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: l, 0, _ => ⟨rfl, rfl⟩
  | a :: l, i + 1, h => by
    have ih := flatMap_pair f g l i (by simpa using h)
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 from by omega]
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem?_cons_succ]
    exact ih

theorem foldl_append_toList {α : Type} : ∀ (l : List (Array α)) (acc : Array α),
    (l.foldl (· ++ ·) acc).toList = acc.toList ++ l.flatMap Array.toList
  | [], acc => by simp
  | a :: l, acc => by
    rw [List.foldl_cons, foldl_append_toList l, Array.toList_append, List.flatMap_cons, List.append_assoc]

/-- A list's entry from its image's. -/
theorem getD_of_map {α β : Type} {f : α → β} {l : List α} {i : Nat} {b : β} (d : α)
    (h : (l.map f)[i]? = some b) : ∃ a, l[i]? = some a ∧ l.getD i d = a ∧ f a = b := by
  rw [List.getElem?_map] at h
  cases ha : l[i]? with
  | none => rw [ha] at h; cases h
  | some a =>
    rw [ha] at h
    exact ⟨a, rfl, by rw [List.getD_eq_getElem?_getD, ha, Option.getD_some], Option.some.inj h⟩

theorem pair_of_map {l : List V} {x y : E} (h : l.map vE = [x, y]) : vE (l.getD 0 0) = x ∧ vE (l.getD 1 0) = y := by
  match l, h with
  | [a, b], h =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    exact h

/-! ## The input -/

variable {table : Array K} {children : List ChildClaims} {sums : List (Array E)} {pis : List (List V)}
  {claims : List Defer} {ss : List V}

theorem lens (hs : BatchShape children sums pis claims ss) :
    pis.length = children.length ∧ claims.length = 2 * children.length := by
  have h1 := congrArg List.length hs.pis
  have h2 := congrArg List.length hs.claims
  simp only [List.length_map] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2, List.length_flatMap]
  simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

theorem childrenAt (cnt : Nat → V) (hs : BatchShape children sums pis claims ss) :
    ChildrenAt (Deferred.inOf cnt (table.toList.map (·.toBitVec)) pis claims ss) children where
  len := (lens hs).1.symm
  pi i h := by
    have e : (pis.map eV)[i]? = some (digestCells children[i].publicInput) := by
      rw [hs.pis, List.getElem?_map, List.getElem?_eq_getElem h]
      rfl
    obtain ⟨l, -, hl, hv⟩ := getD_of_map [] e
    have hp := pair_of_map hv
    show _ = (vE ((pis.getD i []).getD 0 0), vE ((pis.getD i []).getD 1 0))
    rw [hl, hp.1, hp.2]
  fresh i h := by
    have e := (flatMap_pair (fun c : ChildClaims => (c.freshClaim.bytecodePoint, c.freshClaim.bytecodeValue))
      (fun c => (c.carriedClaim.bytecodePoint, c.carriedClaim.bytecodeValue)) children i h).1
    rw [← hs.claims] at e
    obtain ⟨d, -, hd, hv⟩ := getD_of_map ([], 0) e
    show _ = (⟨(claims.getD (2 * i) ([], 0)).1.map vE, vE (claims.getD (2 * i) ([], 0)).2⟩ : DeferredBytecodeClaim)
    rw [hd]
    simp only [Prod.mk.injEq] at hv
    rw [hv.1, hv.2]
  carried i h := by
    have e := (flatMap_pair (fun c : ChildClaims => (c.freshClaim.bytecodePoint, c.freshClaim.bytecodeValue))
      (fun c => (c.carriedClaim.bytecodePoint, c.carriedClaim.bytecodeValue)) children i h).2
    rw [← hs.claims] at e
    obtain ⟨d, -, hd, hv⟩ := getD_of_map ([], 0) e
    show _ = (⟨(claims.getD (2 * i + 1) ([], 0)).1.map vE, vE (claims.getD (2 * i + 1) ([], 0)).2⟩ :
      DeferredBytecodeClaim)
    rw [hd]
    simp only [Prod.mk.injEq] at hv
    rw [hv.1, hv.2]

theorem pt_len (cnt : Nat → V) (hd : BatchDims table claims ss) (i : Nat) (hi : i < claims.length) :
    ((Deferred.inOf cnt (table.toList.map (·.toBitVec)) pis claims ss).pt i).length = Nat.log2 table.size := by
  show (claims.getD i ([], 0)).1.length = _
  rw [List.getD_eq_getElem _ _ hi]
  exact hd.pts _ (List.getElem_mem hi)

theorem nW_eq (cnt : Nat → V) :
    (Deferred.inOf cnt (table.toList.map (·.toBitVec)) pis claims ss).nW = table.size := by
  show (table.toList.map (·.toBitVec)).length = _
  rw [List.length_map, Array.length_toList]

/-- **The model's input holds `formal/`'s arguments.** -/
theorem inAt_of_shape {cnt : Nat → V} (hcnt : CntOk cnt) (hs : BatchShape children sums pis claims ss)
    (hd : BatchDims table claims ss) :
    InAt (Deferred.inOf cnt (table.toList.map (·.toBitVec)) pis claims ss) table children sums where
  children := childrenAt cnt hs
  nc := by
    show claims.length = 2 * pis.length
    rw [(lens hs).1, (lens hs).2]
  cnt := hcnt _
  label _ _ := rfl
  size := (nW_eq cnt).symm
  table j hj := by
    rw [nW_eq] at hj
    show _ = BF64.ofBitVec ((table.toList.map (·.toBitVec)).getD j 0)
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, Array.getElem_toList,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]
    rfl
  sums := by
    show _ = ss.map vE
    rw [foldl_append_toList, hs.sums]
    rfl
  sumsLen := hd.sums
  pow2 := by rw [nW_eq]; exact hd.pow
  v10 := by rw [nW_eq]; exact Nat.le_trans (by decide) hd.lo
  ptLen i hi := by rw [nW_eq]; exact pt_len cnt hd i hi

/-- **The model's guard holds.** -/
theorem dims_of_shape (cnt : Nat → V) (hs : BatchShape children sums pis claims ss)
    (hd : BatchDims table claims ss) :
    Deferred.Dims (Deferred.inOf cnt (table.toList.map (·.toBitVec)) pis claims ss) := by
  have hn := nW_eq (table := table) (pis := pis) (claims := claims) (ss := ss) cnt
  obtain ⟨l1, l2⟩ := lens hs
  refine ⟨?_, hd.sums, hd.pos, ?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · show claims.length = 2 * pis.length
    rw [l1, l2]
  · show pis.length < _
    have := hd.few
    omega
  · rw [hn]; exact hd.pow
  · rw [hn]; exact hd.lo
  · rw [hn]; exact hd.hi
  · rw [hn]; exact pt_len cnt hd i hi

/-! ## The pin -/

/-- **No passing nonce, no batching**: `formal/` returns nothing. -/
theorem agg_none {I : In} (hI : InAt I table children sums)
    (hno : ¬∃ n, IsNonce (f1 I) lamBits n ∧ n + 1 < 2 ^ 64) :
    aggregateDeferredClaims table children sums = none := by
  obtain ⟨hc, -, hcnt, hh, -⟩ := hI
  have hf0 := BatchAD.obsAll_rel (cells I) (BatchAD.fsNew_label I.h hh)
    (show (fromLabel batchingLabel).pending.length ≤ 4 from Nat.zero_le _)
  rw [BatchAD.cells_eq hc hcnt] at hf0
  change X86Bridge.Hash.FsRel (f1 I) _ ∧ _ at hf0
  have hfind : Id.run (LeanVM.Prover.findNonceM X86Bridge.Hash.kf lamBits false
      ((LeanVM.Guest.Batch.cellsBeforeChallenge children).foldl observe (fromLabel batchingLabel)) (2 ^ 64 - 1)) =
      none := by
    cases e : Id.run (LeanVM.Prover.findNonceM X86Bridge.Hash.kf lamBits false
      ((LeanVM.Guest.Batch.cellsBeforeChallenge children).foldl observe (fromLabel batchingLabel)) (2 ^ 64 - 1)) with
    | none => rfl
    | some x =>
      exfalso
      obtain ⟨n, hn, hok, hmin, -⟩ := (LeanVM.FvEntry.Phases.findNonce_eq_some_iff _ _ _ _ _ _).1 e
      refine hno ⟨n, ⟨by omega, ?_, fun j hj => ?_⟩, by omega⟩
      · rw [BatchAD.nonceOk_eq hf0.1 hf0.2] at hok
        have hp := of_decide_eq_true hok
        exact hp
      · have := hmin j hj
        rw [BatchAD.nonceOk_eq hf0.1 hf0.2] at this
        have hp := of_decide_eq_false this
        exact hp
  have hgr : LeanVM.FvEntry.Batch.grind LeanVM.Guest.Batch.batchLambdaGrindBits
      ((LeanVM.Guest.Batch.cellsBeforeChallenge children).foldl observe (fromLabel batchingLabel)) = none := by
    have h2 : lamBits ≠ 0 := by decide
    simp only [LeanVM.FvEntry.Batch.grind, BatchAD.lamBits_eq, h2, ↓reduceIte, BatchAD.kf_eq, hfind]
  unfold aggregateDeferredClaims
  simp only [hgr, Option.bind_eq_bind, Option.bind_none]

/-- **The batching's pin**: the Rust model, over a count's model that is `g^n`, is `formal/`'s batching on the
node's shape and dimensions. -/
theorem batchPin_model {cnt : Nat → V} (hcnt : CntOk cnt) (table : Array K) (children : List ChildClaims)
    (sums : List (Array E)) (pis : List (List V)) (claims : List Defer) (ss : List V)
    (hs : BatchShape children sums pis claims ss) (hd : BatchDims table claims ss) :
    (Deferred.aggregateDeferredClaims cnt (table.toList.map (·.toBitVec)) pis claims ss).map
        (fun r => (strmE r.1, r.2.1.map vE, vE r.2.2)) =
      (aggregateDeferredClaims table children sums).map
        fun r => (pushStrm (batchPushes r.1), r.2.bytecodePoint, r.2.bytecodeValue) := by
  have hI := inAt_of_shape hcnt hs hd
  have hD := dims_of_shape cnt hs hd
  unfold Deferred.aggregateDeferredClaims
  simp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hD)]
  cases hn : Deferred.nonce (f1 (Deferred.inOf cnt (table.toList.map (·.toBitVec)) pis claims ss)) lamBits with
  | some n =>
    obtain ⟨hN, hlt⟩ := Deferred.nonce_isNonce hn
    obtain ⟨msgs, h1, h2⟩ := BatchAD.aggregateDeferredClaims_eq hI hN hlt
    rw [h1]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    rw [Wit.strmE_hPush, Wit.strmE_hPush, h2]
    rfl
  | none =>
    rw [agg_none hI (Deferred.nonce_none hn)]
    rfl

/-- **`BatchPin` of the node's models**, where the record's count is `g^n`. -/
theorem batchPin_ofModels {_ : X86.XHost} {D : X86.Model.LeanVmCore.Prover.Deps} {G : Fns} (hcnt : CntOk G.count) :
    BatchPin (X86.Model.Aggregation.Node.ofModels D G) :=
  batchPin_model hcnt

end X86Bridge.Pin

end
