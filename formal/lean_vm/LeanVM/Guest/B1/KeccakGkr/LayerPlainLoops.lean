/-
  LeanVM.Guest.B1.KeccakGkr.LayerPlainLoops

  `keccak_layer`'s two loops read, but by their token loads, only the caller's words, their records' cursor and
  claim columns and the challenges.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerLoopsKS
public import LeanVM.Guest.B1.KeccakGkr.LayerPlainChk
public import LeanVM.Guest.B1.Common.PlainKid
import LeanVM.Guest.B1.KeccakGkr.PackFree
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Memory.Straight
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The layer's loops' plain reads

The layer places its buffers from `b`: the challenges at `b` (`y` words), the records at `b + y` (`33` words, the
tokens in the first `11`). An iteration of a loop reads, but by its token loads, its record's cursor and claim
words (`b + y + 11 ..< b + y + 33`), its point and stream words (the caller's, `layerLin`) and its challenges
(`b ..< b + y`): `loopReg`. `pack8_node_reads`, `rem_node_reads`: by the kernel's `pack8_atomsOk`, `rem_atomsOk`, at
the iteration's pointers (`Pk8V`, `RemV`, which every node of a loop's tree has: `pack8_everyV`, `rem_everyV`).
`pack8_readsIn`, `rem_readsIn`: the re-chosen trees read in `loopReg`. `layerKids_completeKP`: the loops complete
by trees of `LoopsKS` reading in `loopReg` for the base their pointers name (`LayerData.LoopIn`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.EndExec LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-! ## The caller's words -/

/-- A layout's words depend only on its entries' bases and lengths. -/
theorem regionL_eq_of_map {L L' : Main.Layout}
    (h : L.map (fun q ↦ (q.1, q.2.length)) = L'.map (fun q ↦ (q.1, q.2.length))) : RegionL L = RegionL L' := by
  have key : ∀ (M : Main.Layout) (i : ℕ), RegionL M i ↔
      ∃ q ∈ M.map (fun q ↦ (q.1, q.2.length)), q.1 ≤ i ∧ i < q.1 + q.2 := fun M i ↦ by
    simp [RegionL]
  funext i
  exact propext ((key L i).trans (h ▸ (key L' i).symm))

/-- **The caller's words do not depend on the layer's buffers' base.** -/
theorem regionL_layerLin {D : LayerData} {first : ℕ} {CL : ClaimLay} {bcur bout tbE : ℕ} (b b' : ℕ) :
    RegionL (layerLin D first CL bcur bout tbE b) = RegionL (layerLin D first CL bcur bout tbE b') :=
  regionL_eq_of_map (by simp [layerLin, LayerData.outW])

/-- **A loop's reads**, the layer's buffers from `b`: the caller's words, the records' cursor and claim columns,
the challenges. -/
def LayerData.loopReg (D : LayerData) (first : ℕ) (CL : ClaimLay) (bcur bout tbE b i : ℕ) : Prop :=
  RegionL (layerLin D first CL bcur bout tbE 0) i ∨ (b + D.y + 11 ≤ i ∧ i < b + D.y + 33) ∨
    (b ≤ i ∧ i < b + D.y)

/-! ## The eight-round loop -/

/-- The eight-round loop's pointers: the record (`6`), the point (`10`), the challenges (`14`). -/
theorem pack8_ptrs {name : FnId} {rd : Reader} {σ : Val} {es : List Memory.Ev} {vs : List V}
    (hw : walk σ (pack8T name) = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) :
    σ (.n 6) = σ (.n 2) * σ (.n 0) ∧ σ (.n 10) = σ (.n 3) * σ (.n 0) ^ 8 ∧
      σ (.n 14) = σ (.n 4) * σ (.n 0) ^ 8 := by
  have hbody : Stmt.HoldsList (fun _ _ _ => True) rd σ (pack8T name) False (fun _ => True) :=
    holdsList_of_walk _ (by rw [hw]; exact ⟨fun e he => ⟨hes e he, fun _ _ _ _ => trivial⟩, trivial⟩)
  rw [pack8T, holdsList_append] at hbody
  obtain ⟨H, -⟩ := (holdsList_atoms (allAtoms_of_all pack8Pre_atoms) _ _).1 hbody
  have HH : ∀ a, Stmt.atom a ∈ pk8Head → a.Holds rd σ := fun a ha ↦
    H a (List.mem_append_left _ (List.mem_append_left _ ha))
  simp only [pk8Head, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, Atom.Holds,
    Stmt.atom.injEq, forall_eq] at HH
  obtain ⟨e6, e7, e8, e9, e10, e11, e12, e13, e14, -⟩ := HH
  exact ⟨e6, by rw [e10, e9, e8, e7]; ring, by rw [e14, e13, e12, e11]; ring⟩

/-- **An iteration of the eight-round loop**, the layer's buffers from `b`: iteration `j`, its record `j` (`6`),
its point and challenges from word `8 j` (`10`, `14`), its stream from its record's cursor (`16`). -/
def Pk8V (D : LayerData) (first : ℕ) (CL : ClaimLay) (bcur b : ℕ) (g : FnId) (σ : Val) : Prop :=
  g = packLoopName first ∧ ∃ j < D.y / 8, σ (.n 6) = ptr (b + D.y) * gen ^ j ∧
    σ (.n 10) = ptr CL.bpp * gen ^ (8 * j) ∧ σ (.n 14) = ptr b * gen ^ (8 * j) ∧
    σ (.n 16) = ptr bcur * gen ^ (48 + 2 * (8 * j))

/-- **Every iteration of the eight-round loop has its pointers**, from iteration `j` on, `d + 1` left. -/
theorem pack8_everyV {first : ℕ} (hf : first < 2) {D : LayerData} {iota : E} (hD : D.Ok first iota)
    {rd : Reader} {CL : ClaimLay} {bcur b : ℕ} {tb : E}
    (hrec : ReadsAt rd (ptr (b + D.y)) (D.recWords first (ptr bcur) fun _ ↦ 0)) :
    ∀ (d j : ℕ) (t : Tree) {rets : List E}, j + d + 1 = D.y / 8 → t.name = packLoopName first →
      t.Valid coreProgram rd [gen ^ j, gen ^ (D.y / 8), ptr (b + D.y), ptr CL.bpp, ptr b, tb] rets →
      t.Every (Pk8V D first CL bcur b) := by
  have hy := hD.y_lt
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j t rets hjd hn hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    obtain ⟨fn, hfn, hp, es, vs, hw, -, hes, hk⟩ := hv
    simp only [Tree.name] at hn
    subst hn
    obtain ⟨fn', hf', hb, hpp⟩ := find_pack8 hf
    rw [hf', Option.some.injEq] at hfn
    subst hfn
    rw [hpp] at hp
    simp only [loopParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hp
    rw [hb] at hw
    obtain ⟨l16, -, e161, e163⟩ := pack8_facts hw hes
    obtain ⟨e6, e10, e14⟩ := pack8_ptrs hw hes
    have hk0 : D.recK j = 8 * j := by unfold LayerData.recK; split <;> omega
    have r := LayerData.recWords_rec hrec (j := j) (by omega)
    rw [hk0] at r
    rw [p2, p0] at l16
    have v16 : σ (.n 16) = ptr bcur * gen ^ (48 + 2 * (8 * j)) :=
      loadHolds_unique l16 (by simpa [krCap] using r.2.1)
    have hq : Pk8V D first CL bcur b (packLoopName first) σ :=
      ⟨rfl, j, by omega, by rw [e6, p2, p0], by rw [e10, p3, p0, ← pow_mul, mul_comm j 8],
        by rw [e14, p4, p0, ← pow_mul, mul_comm j 8], v16⟩
    have hw' := hw
    rw [pack8T_eq, walk_straight σ [] _ (pack8_straight _), Out.ret.injEq] at hw'
    obtain ⟨rfl, -⟩ := hw'
    rw [(straight_parts σ _ (pack8_straight _)).2.2.2, List.filterMap_append, pack8Pre_callS] at hk
    simp only [List.nil_append, pack8Call, Stmt.callS, List.filterMap_cons, List.filterMap_nil, List.map_cons,
      List.map_nil, mkCall] at hk
    rw [Tree.every_node]
    refine ⟨hq, ?_⟩
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      rw [Tree.EveryKids, Tree.EveryKids]
      refine ⟨?_, trivial⟩
      by_cases h161 : σ (.n 161) = 0
      · first
          | (exfalso
             rw [e161, p0, p1, ← pow_succ] at h161
             have := Digest.gen_pow_inj' (a := j + 1) (b := D.y / 8) (by omega) (by omega)
               (Value.e_add_eq_zero_iff.mp h161)
             omega)
          | (simp only [h161, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
             obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
             exact Tree.every_phantom)
      · simp only [h161, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
        rw [e163, p0, ← pow_succ, p1, p2, p3, p4, p5] at hkv
        first
          | exact ih (j + 1) k (by omega) hkn hkv
          | (exfalso
             exact h161 (by rw [e161, p0, p1]; exact loop_last (by omega)))
    · exact hk.2.2.elim

/-- **An iteration of the eight-round loop reads in `loopReg`**, its events by kind. -/
theorem pack8_node_reads {first : ℕ} (hf : first < 2) {D : LayerData} (hy : D.y < 32) {CL : ClaimLay}
    (hpt : D.c.point.length = D.y) (hxl : D.xs.length = 48 + 2 * D.y + 36) {bcur bout tbE b : ℕ} {σ : Val}
    (hq : Pk8V D first CL bcur b (packLoopName first) σ)
    (hsh : ∀ e ∈ (Memory.Tree.node (packLoopName first) σ [] []).events coreProgram,
      e.PlainShaped (guestTk (packLoopName first)) σ) :
    ∀ e ∈ (Memory.Tree.node (packLoopName first) σ [] []).events coreProgram,
      ∀ A ∈ e.plainAddrs (guestTk (packLoopName first)) σ, ∃ i, A = addressOfIndex i ∧
        D.loopReg first CL bcur bout tbE b i := by
  obtain ⟨-, j, hj, h6, h10, h14, h16⟩ := hq
  obtain ⟨fnP, hfP, hbP, -⟩ := find_pack8 hf
  have hw : walk σ fnP.body = .ret ((pack8Pre ++ [pack8Call (packLoopName first)]).flatMap (Main.slEvs σ)) [] := by
    rw [hbP, pack8T_eq, walk_straight σ [] _ (pack8_straight _)]
  have hat : ∀ a, Ev.atom a ∈ (pack8Pre ++ [pack8Call (packLoopName first)]).flatMap (Main.slEvs σ) →
      pack8AtomOk (guestTk (packLoopName first)) a = true := fun a ha ↦
    List.all_eq_true.mp (pack8_atomsOk hf) a (B2C.walk_atoms _ (by rw [← hbP, hw]; exact ha))
  rw [Memory.events_node hfP hw]
  intro e he A hA
  have hat' : ∀ a, e = .atom a → _ := fun a ha ↦ hat a (by subst ha; exact he)
  rcases hsh e (by rwa [Memory.events_node hfP hw]) A hA with hl | hh | ⟨p, r, rs, hr, -⟩
  · cases e with
    | atom a =>
      cases a with
      | load d p off =>
        have hd : guestTk (packLoopName first) d = false := by
          cases hd' : guestTk (packLoopName first) d
          · rfl
          · simp [Ev.plainAddrs, hd'] at hA
        simp only [Ev.loadAddr?, Option.toList_some, List.mem_singleton] at hl
        subst hl
        have hc := hat' _ rfl
        simp only [pack8AtomOk, hd, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
          Nat.blt_eq] at hc
        rcases hc with (((⟨rfl, ho⟩ | ⟨rfl, ho⟩) | ⟨rfl, ho⟩) | ⟨rfl, ho⟩)
        · rw [h6, ptr_mul_gen_limb]
          exact ⟨_, rfl, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
        · rw [h10, ptr_mul_gen_limb]
          exact ⟨_, rfl, Or.inl ⟨(CL.bpp, D.c.point), by simp [layerLin, ClaimLay.L], by dsimp only; omega,
            by dsimp only; omega⟩⟩
        · rw [h14, ptr_mul_gen_limb]
          exact ⟨_, rfl, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
        · rw [h16, ptr_mul_gen_limb]
          exact ⟨_, rfl, Or.inl ⟨(bcur, D.xs), by simp [layerLin], by dsimp only; omega, by dsimp only; omega⟩⟩
      | _ => simp [Ev.loadAddr?] at hl
    | _ => simp [Ev.loadAddr?] at hl
  · cases e with
    | atom a =>
      cases a with
      | hint h => exact absurd (hat' _ rfl) (by simp [pack8AtomOk])
      | _ => simp [Ev.hintAddrs] at hh
    | _ => simp [Ev.hintAddrs] at hh
  · simp only [List.mem_singleton] at hr
    exact absurd (hat' _ hr.symm) (by simp [pack8AtomOk])

/-- The eight-round loop's re-choice keeps its pointers. -/
theorem pack8U_ptrs {first : ℕ} : ∀ v ∈ [V.n 2, .n 4, .n 6, .n 10, .n 14, .n 16],
    v ∉ pack8U first (packLoopName first) := by
  simp only [pack8U, ↓reduceIte]
  decide

/-- **The eight-round loop's re-chosen tree reads in `loopReg`**, entered at `1` over the records from
`b + y`, the point at `CL.bpp`, the challenges at `b`. -/
theorem pack8_readsIn {first : ℕ} (hf : first < 2) {D : LayerData} {iota : E} (hD : D.Ok first iota)
    {CL : ClaimLay} (hCL : CL.Ok first D.c D.y) {rd : Reader} (hfree : rd.free = true) {bcur bout tbE b : ℕ}
    {tb : E} (hrec : ReadsAt rd (ptr (b + D.y)) (D.recWords first (ptr bcur) fun _ ↦ 0)) (hm0 : 0 < D.y / 8)
    {t : Tree} {rets : List E} (hn : t.name = packLoopName first)
    (hv : t.Valid coreProgram rd [1, gen ^ (D.y / 8), ptr (b + D.y), ptr CL.bpp, ptr b, tb] rets) :
    ∀ A ∈ (t.reout (pack8U first) (pack8Nu D first)).plainAddrs coreProgram guestTk, ∃ i, A = addressOfIndex i ∧
      D.loopReg first CL bcur bout tbE b i := by
  replace hv : t.Valid coreProgram rd [gen ^ 0, gen ^ (D.y / 8), ptr (b + D.y), ptr CL.bpp, ptr b, tb] rets := by
    rw [pow_zero]; exact hv
  have hE := pack8_everyV hf hD (CL := CL) (tb := tb) hrec (D.y / 8 - 1) 0 t (by omega) hn hv
  have hE' : (t.reout (pack8U first) (pack8Nu D first)).Every (Pk8V D first CL bcur b) :=
    every_reout t hE fun g σ ⟨hg, j, hj, h6, h10, h14, h16⟩ ↦ by
      subst hg
      have hk : ∀ v ∈ [V.n 2, .n 4, .n 6, .n 10, .n 14, .n 16],
          reoutVal (pack8U first) (pack8Nu D first) (packLoopName first) σ v = σ v :=
        fun v hv ↦ reoutVal_eq (pack8U_ptrs v hv)
      exact ⟨rfl, j, hj, by rw [hk _ (by simp), h6], by rw [hk _ (by simp), h10], by rw [hk _ (by simp), h14],
        by rw [hk _ (by simp), h16]⟩
  have hv' := valid_reout (ν := pack8Nu D first) (pack8U_outOnly hf) hfree t hv
  have hxl := LayerData.xs_length hD.product_len hD.pack_len hD.local_len
  exact readsIn_of_every _ ((hE'.and (plainShapedAll guestTk rd _ _ _ hv')).mono fun f _ h ↦ by
    obtain ⟨hq, hs⟩ := h
    have hf' := hq.1
    subst hf'
    exact pack8_node_reads hf hD.y_lt hCL.2.2.1 hxl hq hs)

/-! ## The one-round loop -/

/-- The one-round loop's pointers: the record (`6`), the point (`7`), the challenges (`23`). -/
theorem rem_ptrs {name : FnId} {rd : Reader} {σ : Val} {es : List Memory.Ev} {vs : List V}
    (hw : walk σ (packRemT name) = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) :
    σ (.n 6) = σ (.n 2) * σ (.n 0) ∧ σ (.n 7) = σ (.n 3) * σ (.n 0) ∧ σ (.n 23) = σ (.n 5) * σ (.n 0) := by
  have hbody : Stmt.HoldsList (fun _ _ _ => True) rd σ (packRemT name) False (fun _ => True) :=
    holdsList_of_walk _ (by rw [hw]; exact ⟨fun e he => ⟨hes e he, fun _ _ _ _ => trivial⟩, trivial⟩)
  rw [packRemT, holdsList_append] at hbody
  obtain ⟨H, -⟩ := (holdsList_atoms (allAtoms_of_all packRemPre_atoms) _ _).1 hbody
  exact ⟨H (.mul (.n 6) (.n 2) (.n 0)) (by simp [packRemPre]), H (.mul (.n 7) (.n 3) (.n 0)) (by simp [packRemPre]),
    H (.mul (.n 23) (.n 5) (.n 0)) (by simp [packRemPre])⟩

/-- **An iteration of the one-round loop**, the layer's buffers from `b`: iteration `i`, its record
`⌊y/8⌋ + i` (`6`), its point and challenge word `8 ⌊y/8⌋ + i` (`7`, `23`), its stream from its record's cursor
(`10`). -/
def RemV (D : LayerData) (first : ℕ) (CL : ClaimLay) (bcur b : ℕ) (g : FnId) (σ : Val) : Prop :=
  g = remLoopName first ∧ ∃ i < D.y % 8, σ (.n 6) = ptr (b + D.y) * gen ^ (D.y / 8 + i) ∧
    σ (.n 7) = ptr CL.bpp * gen ^ (8 * (D.y / 8) + i) ∧ σ (.n 23) = ptr b * gen ^ (8 * (D.y / 8) + i) ∧
    σ (.n 10) = ptr bcur * gen ^ (48 + 2 * (8 * (D.y / 8) + i))

/-- **Every iteration of the one-round loop has its pointers**, from iteration `i` on, `d + 1` left. -/
theorem rem_everyV {first : ℕ} (hf : first < 2) {D : LayerData} {iota : E} (hD : D.Ok first iota)
    {rd : Reader} {CL : ClaimLay} {bcur b : ℕ} {tb : E}
    (hrec : ReadsAt rd (ptr (b + D.y)) (D.recWords first (ptr bcur) fun _ ↦ 0)) :
    ∀ (d i : ℕ) (t : Tree) {rets : List E}, i + d + 1 = D.y % 8 → t.name = remLoopName first →
      t.Valid coreProgram rd [gen ^ i, gen ^ (D.y % 8), ptr (b + D.y) * gen ^ (D.y / 8),
        ptr CL.bpp * (gen ^ (D.y / 8)) ^ 8, tb, ptr b * (gen ^ (D.y / 8)) ^ 8] rets →
      t.Every (RemV D first CL bcur b) := by
  have hy := hD.y_lt
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro i t rets hid hn hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    obtain ⟨fn, hfn, hp, es, vs, hw, -, hes, hk⟩ := hv
    simp only [Tree.name] at hn
    subst hn
    obtain ⟨fn', hf', hb, hpp⟩ := find_packRem hf
    rw [hf', Option.some.injEq] at hfn
    subst hfn
    rw [hpp] at hp
    simp only [loopParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hp
    rw [hb] at hw
    obtain ⟨l10, -, -, -, e36, e38⟩ := rem_facts hw hes
    obtain ⟨e6, e7, e23⟩ := rem_ptrs hw hes
    have hk0 : D.recK (D.y / 8 + i) = 8 * (D.y / 8) + i := by unfold LayerData.recK; split <;> omega
    have r := LayerData.recWords_rec hrec (j := D.y / 8 + i) (by omega)
    rw [hk0] at r
    rw [p2, p0, mul_assoc, ← pow_add] at l10
    have v10 : σ (.n 10) = ptr bcur * gen ^ (48 + 2 * (8 * (D.y / 8) + i)) :=
      loadHolds_unique l10 (by simpa [krCap] using r.2.1)
    have hq : RemV D first CL bcur b (remLoopName first) σ :=
      ⟨rfl, i, by omega, by rw [e6, p2, p0, mul_assoc, ← pow_add], by rw [e7, p3, p0]; ring,
        by rw [e23, p5, p0]; ring, v10⟩
    have hw' := hw
    rw [packRemT_eq, walk_straight σ [] _ (rem_straight _), Out.ret.injEq] at hw'
    obtain ⟨rfl, -⟩ := hw'
    rw [(straight_parts σ _ (rem_straight _)).2.2.2, List.filterMap_append, packRemPre_callS] at hk
    simp only [List.nil_append, remCall, Stmt.callS, List.filterMap_cons, List.filterMap_nil, List.map_cons,
      List.map_nil, mkCall] at hk
    rw [Tree.every_node]
    refine ⟨hq, ?_⟩
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      rw [Tree.EveryKids, Tree.EveryKids]
      refine ⟨?_, trivial⟩
      by_cases h36 : σ (.n 36) = 0
      · first
          | (exfalso
             rw [e36, p0, p1, ← pow_succ] at h36
             have := Digest.gen_pow_inj' (a := i + 1) (b := D.y % 8) (by omega) (by omega)
               (Value.e_add_eq_zero_iff.mp h36)
             omega)
          | (simp only [h36, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
             obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
             exact Tree.every_phantom)
      · simp only [h36, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
        rw [e38, p0, ← pow_succ, p1, p2, p3, p4, p5] at hkv
        first
          | exact ih (i + 1) k (by omega) hkn hkv
          | (exfalso
             exact h36 (by rw [e36, p0, p1]; exact loop_last (by omega)))
    · exact hk.2.2.elim

/-- **An iteration of the one-round loop reads in `loopReg`**, its events by kind. -/
theorem rem_node_reads {first : ℕ} (hf : first < 2) {D : LayerData} (hy : D.y < 32) {CL : ClaimLay}
    (hpt : D.c.point.length = D.y) (hxl : D.xs.length = 48 + 2 * D.y + 36) {bcur bout tbE b : ℕ} {σ : Val}
    (hq : RemV D first CL bcur b (remLoopName first) σ)
    (hsh : ∀ e ∈ (Memory.Tree.node (remLoopName first) σ [] []).events coreProgram,
      e.PlainShaped (guestTk (remLoopName first)) σ) :
    ∀ e ∈ (Memory.Tree.node (remLoopName first) σ [] []).events coreProgram,
      ∀ A ∈ e.plainAddrs (guestTk (remLoopName first)) σ, ∃ i, A = addressOfIndex i ∧
        D.loopReg first CL bcur bout tbE b i := by
  obtain ⟨-, j, hj, h6, h7, h23, h10⟩ := hq
  obtain ⟨fnR, hfR, hbR, -⟩ := find_packRem hf
  have hw : walk σ fnR.body = .ret ((packRemPre ++ [remCall (remLoopName first)]).flatMap (Main.slEvs σ)) [] := by
    rw [hbR, packRemT_eq, walk_straight σ [] _ (rem_straight _)]
  have hat : ∀ a, Ev.atom a ∈ (packRemPre ++ [remCall (remLoopName first)]).flatMap (Main.slEvs σ) →
      remAtomOk (guestTk (remLoopName first)) a = true := fun a ha ↦
    List.all_eq_true.mp (rem_atomsOk hf) a (B2C.walk_atoms _ (by rw [← hbR, hw]; exact ha))
  rw [Memory.events_node hfR hw]
  intro e he A hA
  have hat' : ∀ a, e = .atom a → _ := fun a ha ↦ hat a (by subst ha; exact he)
  rcases hsh e (by rwa [Memory.events_node hfR hw]) A hA with hl | hh | ⟨p, r, rs, hr, -⟩
  · cases e with
    | atom a =>
      cases a with
      | load d p off =>
        have hd : guestTk (remLoopName first) d = false := by
          cases hd' : guestTk (remLoopName first) d
          · rfl
          · simp [Ev.plainAddrs, hd'] at hA
        simp only [Ev.loadAddr?, Option.toList_some, List.mem_singleton] at hl
        subst hl
        have hc := hat' _ rfl
        simp only [remAtomOk, hd, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
          Nat.blt_eq] at hc
        rcases hc with (((⟨rfl, ho⟩ | ⟨rfl, ho⟩) | ⟨rfl, ho⟩) | ⟨rfl, ho⟩)
        · rw [h6, ptr_mul_gen_limb]
          exact ⟨_, rfl, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
        · rw [h7, ptr_mul_gen_limb]
          exact ⟨_, rfl, Or.inl ⟨(CL.bpp, D.c.point), by simp [layerLin, ClaimLay.L], by dsimp only; omega,
            by dsimp only; omega⟩⟩
        · rw [h23, ptr_mul_gen_limb]
          exact ⟨_, rfl, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
        · rw [h10, ptr_mul_gen_limb]
          exact ⟨_, rfl, Or.inl ⟨(bcur, D.xs), by simp [layerLin], by dsimp only; omega, by dsimp only; omega⟩⟩
      | _ => simp [Ev.loadAddr?] at hl
    | _ => simp [Ev.loadAddr?] at hl
  · cases e with
    | atom a =>
      cases a with
      | hint h => exact absurd (hat' _ rfl) (by simp [remAtomOk])
      | _ => simp [Ev.hintAddrs] at hh
    | _ => simp [Ev.hintAddrs] at hh
  · simp only [List.mem_singleton] at hr
    exact absurd (hat' _ hr.symm) (by simp [remAtomOk])

/-- The one-round loop's re-choice keeps its pointers. -/
theorem remU_ptrs {first : ℕ} : ∀ v ∈ [V.n 2, .n 5, .n 6, .n 7, .n 10, .n 23],
    v ∉ remU first (remLoopName first) := by
  simp only [remU, ↓reduceIte]
  decide

/-- **The one-round loop's re-chosen tree reads in `loopReg`**, entered at `1` over the records from
`b + y + ⌊y/8⌋`. -/
theorem rem_readsIn {first : ℕ} (hf : first < 2) {D : LayerData} {iota : E} (hD : D.Ok first iota)
    {CL : ClaimLay} (hCL : CL.Ok first D.c D.y) {rd : Reader} (hfree : rd.free = true) {bcur bout tbE b : ℕ}
    {tb : E} (hrec : ReadsAt rd (ptr (b + D.y)) (D.recWords first (ptr bcur) fun _ ↦ 0)) (hm0 : 0 < D.y % 8)
    {t : Tree} {rets : List E} (hn : t.name = remLoopName first)
    (hv : t.Valid coreProgram rd [1, gen ^ (D.y % 8), ptr (b + D.y) * gen ^ (D.y / 8),
      ptr CL.bpp * (gen ^ (D.y / 8)) ^ 8, tb, ptr b * (gen ^ (D.y / 8)) ^ 8] rets) :
    ∀ A ∈ (t.reout (remU first) (remNu D first)).plainAddrs coreProgram guestTk, ∃ i, A = addressOfIndex i ∧
      D.loopReg first CL bcur bout tbE b i := by
  replace hv : t.Valid coreProgram rd [gen ^ 0, gen ^ (D.y % 8), ptr (b + D.y) * gen ^ (D.y / 8),
      ptr CL.bpp * (gen ^ (D.y / 8)) ^ 8, tb, ptr b * (gen ^ (D.y / 8)) ^ 8] rets := by
    rw [pow_zero]; exact hv
  have hE := rem_everyV hf hD (CL := CL) (tb := tb) hrec (D.y % 8 - 1) 0 t (by omega) hn hv
  have hE' : (t.reout (remU first) (remNu D first)).Every (RemV D first CL bcur b) :=
    every_reout t hE fun g σ ⟨hg, i, hi, h6, h7, h23, h10⟩ ↦ by
      subst hg
      have hk : ∀ v ∈ [V.n 2, .n 5, .n 6, .n 7, .n 10, .n 23],
          reoutVal (remU first) (remNu D first) (remLoopName first) σ v = σ v :=
        fun v hv ↦ reoutVal_eq (remU_ptrs v hv)
      exact ⟨rfl, i, hi, by rw [hk _ (by simp), h6], by rw [hk _ (by simp), h7], by rw [hk _ (by simp), h23],
        by rw [hk _ (by simp), h10]⟩
  have hv' := valid_reout (ν := remNu D first) (remU_outOnly hf) hfree t hv
  have hxl := LayerData.xs_length hD.product_len hD.pack_len hD.local_len
  exact readsIn_of_every _ ((hE'.and (plainShapedAll guestTk rd _ _ _ hv')).mono fun f _ h ↦ by
    obtain ⟨hq, hs⟩ := h
    have hf' := hq.1
    subst hf'
    exact rem_node_reads hf hD.y_lt hCL.2.2.1 hxl hq hs)

/-! ## The loops complete, reading in `loopReg` -/

/-- A loop node's parameter `k` is its argument's. -/
theorem valK_of_valid {g : FnId} {k : ℕ} (hk : k < 6) {t : Tree} {rd : Reader} {args rets : List E}
    (hn : t.name = g) {fn : Fn} (hf : coreProgram.find? g = some fn) (hp : fn.params = loopParams)
    (hv : t.Valid coreProgram rd args rets) : t.val (.n k) = args.getD k 0 := by
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs kids =>
    obtain ⟨fn', hf', hpm, -⟩ := hv
    simp only [Tree.name] at hn
    subst hn
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    rw [hp] at hpm
    show σ (.n k) = _
    rw [← hpm]
    interval_cases k <;> rfl

/-- A re-chosen loop node's parameter `k` is its argument's. -/
theorem valK_reout {U : FnId → List V} {ν : FnId → Val → V → E} {g : FnId} {k : ℕ} (hk : k < 6)
    (hU : V.n k ∉ U g) {t : Tree} {rd : Reader} {args rets : List E} (hn : t.name = g) {fn : Fn}
    (hf : coreProgram.find? g = some fn) (hp : fn.params = loopParams)
    (hv : t.Valid coreProgram rd args rets) : (t.reout U ν).val (.n k) = args.getD k 0 := by
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs kids =>
    obtain ⟨fn', hf', hpm, -⟩ := hv
    simp only [Tree.name] at hn
    subst hn
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    rw [hp] at hpm
    rw [reout_node']
    refine (reoutVal_eq hU).trans ?_
    rw [← hpm]
    interval_cases k <;> rfl

/-- **A loop of the layer reads in `loopReg`** at the base its record and challenge pointers name. -/
def LayerData.LoopIn (D : LayerData) (first : ℕ) (CL : ClaimLay) (bcur bout tbE : ℕ) (t : Tree) : Prop :=
  ∃ b, (t.name = packLoopName first → t.val (.n 2) = ptr (b + D.y) ∧ t.val (.n 4) = ptr b) ∧
    (t.name = remLoopName first →
      t.val (.n 2) = ptr (b + D.y) * gen ^ (D.y / 8) ∧ t.val (.n 5) = ptr b * (gen ^ (D.y / 8)) ^ 8) ∧
    ∀ A ∈ t.plainAddrs coreProgram guestTk, ∃ i, A = addressOfIndex i ∧ D.loopReg first CL bcur bout tbE b i

/-- **The layer's loops' trees**: `LoopsKS`, reading in `loopReg`. -/
def LoopsKP (D : LayerData) (first : ℕ) (CL : ClaimLay) (bcur bout tbE : ℕ) (rd : Reader) (t : Tree) : Prop :=
  LoopsKS D first rd t ∧ D.LoopIn first CL bcur bout tbE t

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **The layer's loops, complete where it places them** (`layerKids_completeKS`), by trees of `LoopsKP`. -/
theorem layerKids_completeKP {first : ℕ} (hf : first < 2) {κ : ℕ} (D : LayerData) {iota : E}
    (hD : D.Ok first iota) (CL : ClaimLay) (hCL : CL.Ok first D.c D.y) (bcur bout tbE b : ℕ)
    {KP KR : ℕ}
    (hP : TotalLeOn coreProgram fs (packLoopName first) LoopPre
      (fun a ↦ logG (a.getD 1 0) * KP + fs (packLoopName first)))
    (hR : TotalLeOn coreProgram fs (remLoopName first) LoopPre
      (fun a ↦ logG (a.getD 1 0) * KR + fs (remLoopName first))) :
    ∀ k ∈ layerKids D first CL bcur bout tbE b, k.taken = true →
      CompleteAtDTBR fs cert κ k.f k.Lin k.args k.Out (LoopsKP D first CL bcur bout tbE)
        (if k.f = packLoopName first then D.y / 8 * KP + fs (packLoopName first)
          else D.y % 8 * KR + fs (remLoopName first)) := by
  have hpm := hD.pack_len
  have hpl := hD.product_len
  have hrd : ∀ rd : Reader, MemL rd (layerLin D first CL bcur bout tbE b ++
      layerBufs D first (ptr bcur) b) →
      ReadsAt rd (ptr (b + D.y)) (D.recWords first (ptr bcur) (fun _ ↦ 0)) ∧
      ReadsAt rd (ptr bcur * gen ^ 48) (D.packMsgs.flatMap fun m ↦ [m.1, m.2]) ∧
      ReadsAt rd (ptr b) (D.chs first) := fun rd hm ↦
    ⟨memL_entry hm (by simp [layerBufs_eq]),
      (LayerData.xs_split hpl hpm (memL_entry hm (by simp [layerLin]))).2.2.1,
      memL_entry hm (by simp [layerBufs_eq])⟩
  have hne := loopNames_ne hf
  obtain ⟨fnP, hfP, -, hpP⟩ := find_pack8 hf
  obtain ⟨fnR, hfR, -, hpR⟩ := find_packRem hf
  intro k hk ht
  have H := layerKids_complete (cert := cert) (κ := κ) hf D hD CL hCL bcur bout tbE b hP hR k hk ht
  simp only [layerKids, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · refine H.reout (U := pack8U first) (ν := pack8Nu D first) (pack8U_outOnly hf)
      fun rd t rets hl hm hn hv hT ↦ ?_
    obtain ⟨r1, r2, r3⟩ := hrd rd hm
    refine ⟨pack8_loopsKS hf hD hl.free_eq r1 r2 r3 (pos_of_taken ht) hn hv hT, b, fun _ ↦ ⟨?_, ?_⟩,
      fun h ↦ by rw [name_reout, hn] at h; exact absurd h hne,
      pack8_readsIn hf hD hCL hl.free_eq r1 (pos_of_taken ht) hn hv⟩
    · exact valK_reout (by norm_num) (pack8U_ptrs _ (by simp)) hn hfP hpP hv
    · exact valK_reout (by norm_num) (pack8U_ptrs _ (by simp)) hn hfP hpP hv
  · refine H.reout (U := remU first) (ν := remNu D first) (remU_outOnly hf)
      fun rd t rets hl hm hn hv hT ↦ ?_
    obtain ⟨r1, r2, r3⟩ := hrd rd hm
    refine ⟨rem_loopsKS hf hD hl.free_eq r1 r2 r3 (pos_of_taken ht) hn hv hT, b,
      fun h ↦ by rw [name_reout, hn] at h; exact absurd h.symm hne, fun _ ↦ ⟨?_, ?_⟩,
      rem_readsIn hf hD hCL hl.free_eq r1 (pos_of_taken ht) hn hv⟩
    · exact valK_reout (by norm_num) (remU_ptrs _ (by simp)) hn hfR hpR hv
    · exact valK_reout (by norm_num) (remU_ptrs _ (by simp)) hn hfR hpR hv

end
end LeanVM.Guest.B1.VerifySub
