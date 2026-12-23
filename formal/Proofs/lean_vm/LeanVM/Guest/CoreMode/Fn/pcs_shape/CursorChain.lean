/-
  LeanVM.Guest.CoreMode.Fn.pcs_shape.CursorChain

  The stream cursor of a leanPCS opening on the reference memory: the chain's records at an honest
  instance of `pcs_open` hold its stream moved on by the earlier levels' reads (`open_chain`).
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_shape.ShapeQ
public import LeanVM.Guest.CoreMode.Fn.pcs_shape.CursorDefs
public import LeanVM.Guest.CoreMode.Fn.pcs_shape.CursorBody
import LeanVM.Guest.CoreMode.Fn.pcs_shape.Rows
import LeanVM.Guest.CoreMode.Fam.LoopCtr
import LeanVM.Guest.CoreMode.Fam.ResT
import LeanVM.Guest.Memory.LoopPath
import LeanVM.Guest.EndExecW
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.pcs_open
import LeanVM.Guest.Data.ValNames.«pcs_level__L»
import LeanVM.Guest.Data.ValNames.pcs_final
import LeanVM.Guest.Data.Source
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.Ring

/-!
# The stream cursor along the chain

`pcs_open` hints its stream whole and stores it as the cursor of its chain's first record. Each
level loads the cursor from its record, reads its words through it and stores the cursor past them
in the next record.

* `levelReads n l`, `streamCursorAt n l`: the words level `l` of an opening of `2^n` words reads,
  and the cursor's offset at its start, in the verifier's numbers (`curOff_eq`: the tables'
  `curOff`). `cursor_room`: a level's reads end within `PCS_STREAM_CAP`, from the tables' one check
  (`curCheck_ok`).
* `ChainAt rd chain M n`: record `i` of the chain holds the cursor `M · g^(streamCursorAt n i)`, for
  every level `i`.
* `open_chain`: at an honest instance of `pcs_open` the chain's records hold its stream's cursors.
  Record `0` is `pcs_open`'s own store; a level's valid tree moves the cursor on by its reads
  (`level_adv`), level `0`'s by its call in `pcs_open`, the others' by induction along the loop's
  valid tree (`loop_adv`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Pcs LeanPcs
open LeanVM.Guest.B1 (loadHolds_unique loadHolds_mul_gen_pow)
open LeanVM.Guest.Value (gen_pow_inj gen_pow_eq_ofK)
open LeanVM.Guest.CoreMode.Own.pcs_shape
    (field readsOf curOff curCheck curCheck_ok roundReads foldsOf tailOf)
open LeanVM.Guest.Res (scanCall)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **The words level `l` of an opening of `2^n` words reads from the stream**: its fold rounds'
words, two a round, three where it grinds; then, before the final level, the next root's two words,
the out-of-domain value and the query nonce, and at the final level the final polynomial, the query
nonce and the closing rounds' words. -/
def levelReads (n l : ℕ) : ℕ :=
  (if levelFoldGrind n l = 0 then 2 else 3) * levelFold l +
    if l + 1 = levelCount n then 2 ^ residualVars n + 1 + 2 * residualVars n else 4

/-- **The cursor's offset in the stream at level `l`**: the earlier levels' reads. -/
def streamCursorAt (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => streamCursorAt n l + levelReads n l

/-- **The chain's records hold the stream's cursors**: record `i` the stream `M` moved on to level
`i`. -/
def ChainAt (rd : Reader) (chain M : E) (n : ℕ) : Prop :=
  ∀ i < levelCount n,
      LoadHolds rd (chain * gen ^ (pcsLv * i)) lvCursor (M * gen ^ streamCursorAt n i)

/-! ## The call sites -/

/-- `pcs_open`'s values `stream`, `chain` and its last level `g^(levels - 1)`. -/
abbrev openStream : V := .n (val% «pcs_open» "stream")
abbrev openChain : V := .n (val% «pcs_open» "chain")
abbrev openLast : V := .n (val% «pcs_open» "final[0]")

/-- `pcs_open` passes its chain to level `0` and to the levels' loop, and the chain's last record to
the final level. -/
noncomputable def openChainB (f : FnId) (args : List V) : Bool :=
  (f != fn_idx% «pcs_level__L1_L6» || match args[param% pcs_level "lv"]? with
    | some a => Memory.vBeq a openChain
    | none => false) &&
  (f != fn_idx% «pcs_open_loop0» || match args[2]? with
    | some a => Memory.vBeq a openChain
    | none => false) &&
  (f != fn_idx% «pcs_final» || match args[param% pcs_final "lv"]? with
    | some a => prodLoadIs openAtoms a openChain openShape shMid pcsLv pcsLv
    | none => false)

/-- The guard of `pcs_open`'s call of the levels' loop: `g + last`. -/
noncomputable def openGuardB (c : V) (f : FnId) : Bool :=
  f == fn_idx% «pcs_open_loop0» && openAtoms.any fun
    | .add d a b => Memory.vBeq d c && constIs openAtoms a 1 && Memory.vBeq b openLast
    | _ => false

/-- The levels' loop passes its level the record `chain · xl^PCS_LV`. -/
noncomputable def loopChainB (args : List V) : Bool :=
  match args[param% pcs_level "lv"]? with
  | some a => prodIs (Res.topAtoms (fn% «pcs_open_loop0»).body) a (.n 2) (.n 0) pcsLv 0
  | none => false

end

public section

/-! ## The counts -/

theorem roundReads_eq (b : ℕ) : roundReads b = if b = 0 then 2 else 3 := by
  cases b <;> rfl

theorem foldsOf_eq : ∀ l, foldsOf l = levelFold l
  | 0 => constTables.2.2.2.2.1
  | k + 1 => by
    have h : pcsFold = levelFold 1 := constTables.2.2.2.2.2.1
    have e : levelFold (k + 1) = levelFold 1 := by simp [levelFold]
    rw [e, ← h]
    rfl

/-- **A level's reads, as the tables count them.** -/
theorem readsOf_eq {n l : ℕ} (h16 : pcsMinVars ≤ n) (h32 : n ≤ pcsMaxVars) (hl : l < levelCount n) :
    readsOf n l = levelReads n l := by
  obtain ⟨-, -, -, -, -, hg, -⟩ := field_level h16 h32 hl
  obtain ⟨-, -, -, -, -, -, -, -, hy⟩ := field_size h16 h32 l
  have ht : tailOf n l = if l + 1 = levelCount n then 2 ^ residualVars n + 1 + 2 *
      residualVars n else 4 := by
    unfold tailOf
    rw [levelsOf_eq h16 h32, hy]
    cases hb : Nat.beq (Nat.succ l) (levelCount n) with
    | true => rw [ite_eq_left (Nat.eq_of_beq_eq_true hb)]; rfl
    | false => rw [ite_eq_right (Nat.ne_of_beq_eq_false hb)]; rfl
  show roundReads (field n l 5) * foldsOf l + tailOf n l = _
  rw [roundReads_eq, foldsOf_eq, ht, hg, levelReads]

theorem curOff_succ (n l : ℕ) : curOff n (l + 1) = curOff n l + readsOf n l := rfl

/-- **The cursor's offset, as the tables count it.** -/
theorem curOff_eq {n : ℕ} (h16 : pcsMinVars ≤ n) (h32 : n ≤ pcsMaxVars) :
    ∀ l, l ≤ levelCount n → curOff n l = streamCursorAt n l
  | 0, _ => rfl
  | l + 1, hl => by
    rw [curOff_succ, curOff_eq h16 h32 l (by omega), readsOf_eq h16 h32 (by omega), streamCursorAt]

theorem streamCursorAt_mono (n : ℕ) {a b : ℕ} (h : a ≤ b) :
    streamCursorAt n a ≤ streamCursorAt n b := by
  induction b with
  | zero => rw [Nat.le_zero.mp h]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega)).trans (Nat.le_add_right _ _)

/-- **A level's reads end within the stream**, at every size the guest opens. -/
theorem cursor_room {n l : ℕ} (h16 : pcsMinVars ≤ n) (h32 : n ≤ pcsMaxVars)
    (hl : l < levelCount n) :
    streamCursorAt n l + levelReads n l ≤ pcsStreamCap := by
  have hc := curCheck_ok
  unfold curCheck at hc
  have h16' : 16 ≤ n := h16
  have h32' : n ≤ 32 := h32
  have hn :=
      List.all_eq_true.mp hc n (List.mem_range'_1.mpr ⟨h16, by show n < 16 + (33 - 16); omega⟩)
  have hle : curOff n (levelCount n) ≤ pcsStreamCap := by
    rw [← levelsOf_eq h16 h32]
    exact Nat.le_of_ble_eq_true hn
  rw [curOff_eq h16 h32 _ le_rfl] at hle
  exact (streamCursorAt_mono n (show l + 1 ≤ levelCount n from hl)).trans hle

/-! ## The bodies -/

theorem level1_cur :
    (foldDispB (fn% «pcs_level__L1_L6») (param% pcs_level "lv") (param% pcs_level "ls")
      (valf% «pcs_level» "cursor@1") (valf% «pcs_level» "cursor@2") (valf% «pcs_level» "grind_g")
          pcsFold0 = true ∧
    nextCurB (fn% «pcs_level__L1_L6») (param% pcs_level "lv")
    (valf% «pcs_level» "cursor@2") 4 = true) ∧
    (fn% «pcs_level__L1_L6»).params[param% pcs_level "lv"]? =
        some (.n (param% pcs_level "lv")) := by
  decide +kernel

theorem level0_cur :
    (foldDispB (fn% «pcs_level__L0_L5») (param% pcs_level "lv") (param% pcs_level "ls")
      (valf% «pcs_level» "cursor@1") (valf% «pcs_level» "cursor@2") (valf% «pcs_level» "grind_g")
          pcsFold = true ∧
    nextCurB (fn% «pcs_level__L0_L5») (param% pcs_level "lv")
    (valf% «pcs_level» "cursor@2") 4 = true) ∧
    (fn% «pcs_level__L0_L5»).params[param% pcs_level "lv"]? =
        some (.n (param% pcs_level "lv")) := by
  decide +kernel

theorem final_cur : (foldDispB (fn% «pcs_final») (param% pcs_final "lv") (param% pcs_final "ls")
      (val% «pcs_final» "cursor@1") (val% «pcs_final» "cursor@2") (val% «pcs_final» "grind_g")
          pcsFold = true ∧
    msgDispB (fn% «pcs_final») (param% pcs_final "yrsel") (val% «pcs_final» "cursor@2")
      (val% «pcs_final» "cursor@3") = true) ∧
    (fn% «pcs_final»).params[param% pcs_final "lv"]? = some (.n (param% pcs_final "lv")) := by
  decide +kernel

/-- `pcs_open`: its stream stored as the first record's cursor, its last level, its chain passed on,
level `0` called, the loop behind its guard. -/
theorem open_cur : loadIs openAtoms openStream openChain lvCursor = true ∧
    loadMulIs openAtoms openLast openShape shMid 1 = true ∧
    Res.sitesB (fun f args _ ↦ openChainB f args) (fn% «pcs_open»).body = true ∧
    scanCall (fun f _ _ ↦ f == fn_idx% «pcs_level__L1_L6») (fn% «pcs_open»).body = true ∧
    scanCallIf (fun c f _ ↦ openGuardB c f) (fn% «pcs_open»).body = true := by
  decide +kernel

/-- The levels' loop: its level called on the record at its counter. -/
theorem loop0_cur : Res.sitesB (fun f args _ ↦ f != fn_idx% «pcs_level__L0_L5» || loopChainB args)
      (fn% «pcs_open_loop0»).body = true ∧
    scanCall (fun f _ _ ↦ f == fn_idx% «pcs_level__L0_L5») (fn% «pcs_open_loop0»).body = true := by
  decide +kernel

/-! ## A level's advance -/

section

variable {rd : Reader}

/-- **A level moves its record's cursor on**: from a record `lv` holding the cursor `c` and a shape
`ls` holding the grind `g^b`, the next record holds `c` past the level's fold rounds' words and its
four words after them. -/
def Adv (rd : Reader) (F : ℕ) (lv ls : E) : Prop :=
  ∀ (c : E) (b : ℕ), b < 2 ^ 32 → LoadHolds rd lv lvCursor c → LoadHolds rd ls lsGrind (gen ^ b) →
    LoadHolds rd (lv * gen ^ pcsLv) lvCursor (c * gen ^ ((if b = 0 then 2 else 3) * F + 4))

/-- **One iteration of the levels' loop**: its level moves its record's cursor on, and unless the
next counter is the bound its tail is a valid tree of the loop one level up. -/
theorem loop_iter {l m : ℕ} (hm32 : m < 2 ^ 32) {t : Tree} {args rets : List E} {chain levels : E}
    (hname : t.name = fn_idx% «pcs_open_loop0») (hv : t.Valid coreProgram rd args rets)
    (h0 : args[0]? = some (gen ^ l)) (h1 : args[1]? = some (gen ^ m)) (h2 : args[2]? = some chain)
    (h3 : args[3]? = some levels) :
    Adv rd pcsFold (chain * gen ^ (pcsLv * l)) (levels * gen ^ (pcsLs * l)) ∧
      (l + 1 < m → ∃ (k : Tree) (args' rets' : List E), k.name = fn_idx% «pcs_open_loop0» ∧
        k.Valid coreProgram rd args' rets' ∧ args'[0]? = some (gen ^ (l + 1)) ∧ args'[1]? =
            some (gen ^ m) ∧
        args'[2]? = some chain ∧ args'[3]? = some levels) := by
  cases t with
  | phantom f σ' => exact hv.elim
  | node f σ bufs kids =>
    obtain rfl : f = fn_idx% «pcs_open_loop0» := hname
    obtain ⟨fn, hf, hp, es, vs, hw, -, hh, hk⟩ := hv
    obtain rfl : fn = fn% «pcs_open_loop0» :=
        Option.some.inj (hf.symm.trans (find% «pcs_open_loop0»))
    obtain ⟨⟨hl0, he0, hp0, -⟩, -⟩ := open_loops
    have e0 : σ (.n 0) = gen ^ l :=
        Option.some.inj ((param_word hp (k := 0) (by rw [hp0]; rfl)).symm.trans h0)
    have e1 : σ (.n 1) = gen ^ m :=
        Option.some.inj ((param_word hp (k := 1) (by rw [hp0]; rfl)).symm.trans h1)
    have e2 : σ (.n 2) = chain :=
        Option.some.inj ((param_word hp (k := 2) (by rw [hp0]; rfl)).symm.trans h2)
    have e3 : σ (.n 3) = levels :=
        Option.some.inj ((param_word hp (k := 3) (by rw [hp0]; rfl)).symm.trans h3)
    have hat := atoms_hold hw hh
    refine ⟨?_, fun hlm ↦ ?_⟩
    · -- this iteration's level
      obtain ⟨hsite, hcall⟩ := loop0_cur
      obtain ⟨g, as, rs, hg, hev⟩ := scanCall_sound hcall hw
      obtain rfl : g = fn_idx% «pcs_level__L0_L5» := beq_iff_eq.mp hg
      have hc := mem_calls_of_call hev
      have hs1 := Res.calls_sites hsite hw _ hc
      have hs2 := Res.calls_sites loop0_sites hw _ hc
      simp only [bne_self_eq_false, Bool.false_or] at hs1 hs2
      obtain ⟨k, -, hkn, hkv⟩ := kids_valid σ kids (calls es) hk _ hc rfl
      obtain ⟨⟨hd, hnx⟩, hplv⟩ := level0_cur
      obtain ⟨-, ⟨-, hpls, -⟩, -⟩ := shape_params
      unfold loopChainB at hs1
      unfold loopLevelB at hs2
      split at hs1
      · rename_i a ha
        split at hs2
        · rename_i a' ha'
          have ea : σ a = chain * gen ^ (pcsLv * l) := by
            rw [prodIs_sound hs1 hat, e2, e0, pow_zero, mul_one, ← pow_mul, Nat.mul_comm]
          have ea' : σ a' = levels * gen ^ (pcsLs * l) := by
            rw [prodIs_sound hs2 hat, e3, e0, pow_zero, mul_one, ← pow_mul, Nat.mul_comm]
          intro c b hb hc0 hg0
          have := level_adv hd hnx hplv hpls hkv (by rw [hkn]; exact find% «pcs_level__L0_L5»)
            (lvw := σ a) (lsw := σ a') (by rw [List.getElem?_map, ha]; rfl)
            (by rw [List.getElem?_map, ha']; rfl) hb (by rw [ea]; exact hc0)
                (by rw [ea']; exact hg0)
          rw [ea] at this
          exact this
        · cases hs2
      · cases hs1
    · -- the tail
      obtain ⟨-, e, he', hs, -⟩ := progOk_guest.loop _ _ (find% «pcs_open_loop0») hl0
      obtain rfl : e = none := Option.some.inj (he'.symm.trans he0)
      obtain ⟨p0, prest, c, i', es1, hps, -, hes, hi', hc⟩ := Res.loop_path hs hw hh
      rw [hp0] at hps
      obtain ⟨rfl, rfl⟩ := List.cons.inj hps
      have hend : Res.endVal σ (fn% «pcs_open_loop0») none = σ (.n 1) := by
        simp only [Res.endVal, hp0]
      rw [hend, e0, e1, ← gen_pow_eq_ofK, pow_one, ← pow_succ] at hc
      rw [e0, ← gen_pow_eq_ofK, pow_one, ← pow_succ] at hi'
      have hne : σ c ≠ 0 := by
        intro hz
        rw [hc] at hz
        have := gen_pow_inj (by omega) (by omega) (Res.char2_eq hz)
        omega
      have hev :
          Ev.call (fn% «pcs_open_loop0»).id (i' :: [.n 1, .n 2, .n 3, .n 4, .n 5]) [] ∈ es := by
        rw [hes]
        exact List.mem_append_right _ (by simp [hne])
      obtain ⟨k, -, hkn, hkv⟩ := kids_valid σ kids (calls es) hk _ (mem_calls_of_call hev) rfl
      refine ⟨k, _, _, hkn.trans (Program.id_of_find? (find% «pcs_open_loop0»)), hkv,
          ?_, ?_, ?_, ?_⟩
      · show (List.map σ (i' :: [.n 1, .n 2, .n 3, .n 4, .n 5]))[0]? = _
        rw [List.map_cons, List.getElem?_cons_zero, hi']
      · show (List.map σ (i' :: [.n 1, .n 2, .n 3, .n 4, .n 5]))[1]? = _
        simp [e1]
      · show (List.map σ (i' :: [.n 1, .n 2, .n 3, .n 4, .n 5]))[2]? = _
        simp [e2]
      · show (List.map σ (i' :: [.n 1, .n 2, .n 3, .n 4, .n 5]))[3]? = _
        simp [e3]

/-- **The levels' loop moves every record's cursor on**, from its counter `g^l` to below its bound
`g^m`. -/
theorem loop_adv {m : ℕ} (hm32 : m < 2 ^ 32) {chain levels : E} : ∀ (d l : ℕ), m = l + d + 1 →
    ∀ {t : Tree} {args rets : List E}, t.name = fn_idx% «pcs_open_loop0» →
        t.Valid coreProgram rd args rets →
      args[0]? = some (gen ^ l) → args[1]? = some (gen ^ m) → args[2]? = some chain →
          args[3]? = some levels →
      ∀ i, l ≤ i → i < m → Adv rd pcsFold (chain * gen ^ (pcsLv * i)) (levels * gen ^ (pcsLs * i))
  | 0, l, hm, t, args, rets, hn, hv, h0, h1, h2, h3, i, hli, him => by
    obtain rfl : i = l := by omega
    exact (loop_iter hm32 hn hv h0 h1 h2 h3).1
  | d + 1, l, hm, t, args, rets, hn, hv, h0, h1, h2, h3, i, hli, him => by
    obtain ⟨ha, hk⟩ := loop_iter hm32 hn hv h0 h1 h2 h3
    rcases Nat.eq_or_lt_of_le hli with rfl | hlt
    · exact ha
    · obtain ⟨k, args', rets', hkn, hkv, g0, g1, g2, g3⟩ := hk (by omega)
      exact loop_adv hm32 d (l + 1) (by omega) hkn hkv g0 g1 g2 g3 i hlt him

end

/-! ## The chain at `pcs_open` -/

variable {r : Ref}

/-- **`pcs_open`'s chain holds its stream's cursors**, at an honest instance of it. -/
theorem open_chain (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    {σ : Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node fn_idx% «pcs_open» σ bufs kids)
    {n : ℕ} (hsz : SizeAt r.img.read (σ openShape) n) :
    ChainAt r.img.read (σ openChain) (σ openStream) n := by
  obtain ⟨args, rets, fn, hf, -, es, vs, hw, -, hh, hk⟩ := inst_valid' hr hI ht
  obtain rfl : fn = fn% «pcs_open» := Option.some.inj (hf.symm.trans (find% «pcs_open»))
  have hat : ∀ a ∈ openAtoms, a.Holds r.img.read σ := atoms_hold hw hh
  obtain ⟨hstore, hlast, hsites, hcall, hguard⟩ := open_cur
  obtain ⟨h16, h32, ⟨hmid, -, -⟩, hrows⟩ := hsz
  have hlv := levelCount_bounds h16 h32
  have hgr : ∀ i < levelCount n,
      LoadHolds r.img.read (σ openShape * gen ^ pcsHead * gen ^ (pcsLs * i)) lsGrind
      (gen ^ levelFoldGrind n i) := by
    intro i hi
    obtain ⟨-, -, -, -, hg, -⟩ := hrows i hi
    rwa [levelShapePtr, pow_add, ← mul_assoc] at hg
  have hgb : ∀ i < levelCount n, levelFoldGrind n i < 2 ^ 32 := fun i hi ↦ by
    have := (level_bounds h16 h32 hi).2.2.1
    omega
  -- level `0`
  have hA0 : Adv r.img.read pcsFold0 (σ openChain) (σ openShape * gen ^ pcsHead) := by
    obtain ⟨g, as, rs, hg, hev⟩ := scanCall_sound hcall hw
    obtain rfl : g = fn_idx% «pcs_level__L1_L6» := beq_iff_eq.mp hg
    have hc := mem_calls_of_call hev
    have hs1 := Res.calls_sites hsites hw _ hc
    have hs2 := Res.calls_sites open_sites hw _ hc
    simp only [openChainB, Bool.and_eq_true, bne_self_eq_false, Bool.false_or] at hs1 hs2
    obtain ⟨⟨hs1, -⟩, -⟩ := hs1
    obtain ⟨⟨⟨hs2, -⟩, -⟩, -⟩ := hs2
    obtain ⟨k, -, hkn, hkv⟩ := kids_valid σ kids (calls es) hk _ hc rfl
    obtain ⟨⟨hd, hnx⟩, hplv⟩ := level1_cur
    obtain ⟨-, ⟨hpls, -⟩, -⟩ := shape_params
    unfold openLevelB at hs2
    split at hs1
    · rename_i a ha
      split at hs2
      · rename_i a' ha'
        have ea : σ a = σ openChain := congrArg σ (Memory.vBeq_iff.mp hs1)
        have ea' : σ a' = σ openShape * gen ^ pcsHead := by
          rw [prodIs_sound hs2 hat, pow_zero, mul_one]
        intro c b hb hc0 hg0
        have := level_adv hd hnx hplv hpls hkv (by rw [hkn]; exact find% «pcs_level__L1_L6»)
          (lvw := σ a) (lsw := σ a') (by rw [List.getElem?_map, ha]; rfl)
          (by rw [List.getElem?_map, ha']; rfl) hb (by rw [ea]; exact hc0) (by rw [ea']; exact hg0)
        rw [ea] at this
        exact this
      · cases hs2
    · cases hs1
  -- the levels between, along the loop
  have hAL : ∀ i, 1 ≤ i → i + 1 < levelCount n →
      Adv r.img.read pcsFold (σ openChain * gen ^ (pcsLv * i))
        (σ openShape * gen ^ pcsHead * gen ^ (pcsLs * i)) := by
    intro i hi1 hi
    obtain ⟨c, f, as, hp, hor⟩ := scanCallIf_sound hguard hw
    simp only [openGuardB, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hp
    obtain ⟨rfl, a, ha, hadd⟩ := hp
    have hlastv : σ openLast = gen ^ (levelCount n - 1) := by
      obtain ⟨w, hw1, hw2⟩ := loadMulIs_sound hlast hat
      rw [hw2, loadHolds_unique hw1 hmid, ← pow_add, show levelCount n - 2 + 1 =
          levelCount n - 1 by omega]
    cases a with
    | add d x y =>
      simp only [Bool.and_eq_true] at hadd
      obtain ⟨⟨hd, hx⟩, hy⟩ := hadd
      obtain rfl := Memory.vBeq_iff.mp hd
      obtain rfl := Memory.vBeq_iff.mp hy
      have hcv : σ d = gen ^ 1 + gen ^ (levelCount n - 1) := by
        rw [show σ d = σ x + σ openLast from hat _ ha, constIs_sound hx hat, hlastv]
      rcases hor with hz | hev
      · rw [hcv] at hz
        have := gen_pow_inj (by omega) (by omega) (Res.char2_eq hz)
        omega
      · have hc := mem_calls_of_call hev
        have hs1 := Res.calls_sites hsites hw _ hc
        have hs2 := Res.calls_sites open_sites hw _ hc
        simp only [openChainB, Bool.and_eq_true, bne_self_eq_false, Bool.false_or] at hs1 hs2
        obtain ⟨⟨-, hs1⟩, -⟩ := hs1
        obtain ⟨⟨⟨-, hs2⟩, -⟩, -⟩ := hs2
        obtain ⟨k, -, hkn, hkv⟩ := kids_valid σ kids (calls es) hk _ hc rfl
        unfold openLoopB at hs2
        split at hs1
        · rename_i a2 ha2
          split at hs2
          · rename_i a0 a1 a3 ha0 ha1 ha3
            simp only [Bool.and_eq_true] at hs2
            obtain ⟨⟨hc0, hc1⟩, hc3⟩ := hs2
            obtain ⟨w, hw1, hw2⟩ := loadMulIs_sound hc1 hat
            have e1 : σ a1 = gen ^ (levelCount n - 1) := by
              rw [hw2, loadHolds_unique hw1 hmid, ← pow_add,
                show levelCount n - 2 + 1 = levelCount n - 1 by omega]
            obtain ⟨d', hd'⟩ : ∃ d', levelCount n - 1 = 1 + d' + 1 := ⟨levelCount n - 3, by omega⟩
            exact loop_adv (m := levelCount n - 1) (by omega) d' 1 hd' hkn hkv
              (by rw [List.getElem?_map, ha0, Option.map_some, constIs_sound hc0 hat])
              (by rw [List.getElem?_map, ha1, Option.map_some, e1])
              (by rw [List.getElem?_map, ha2, Option.map_some,
                show σ a2 = σ openChain from congrArg σ (Memory.vBeq_iff.mp hs1)])
              (by rw [List.getElem?_map, ha3, Option.map_some, prodIs_sound hc3 hat, pow_zero,
                  mul_one]) i hi1
              (by omega)
          · cases hs2
        · cases hs1
    | _ => cases hadd
  -- the records in order
  intro i
  induction i with
  | zero =>
    intro _
    have h0 := loadIs_sound hstore hat
    rw [Nat.mul_zero, pow_zero, mul_one]
    show LoadHolds _ _ _ (σ openStream * gen ^ 0)
    rwa [pow_zero, mul_one]
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have hne : ¬ i + 1 = levelCount n := by omega
    have hadv : LoadHolds r.img.read (σ openChain * gen ^ (pcsLv * i) * gen ^ pcsLv) lvCursor
        (σ openStream * gen ^ streamCursorAt n i * gen ^ levelReads n i) := by
      rw [levelReads, ite_eq_right hne]
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [Nat.mul_zero, pow_zero, mul_one] at hprev ⊢
        have hg0 := hgr 0 (by omega)
        rw [Nat.mul_zero, pow_zero, mul_one] at hg0
        have := hA0 _ _ (hgb 0 (by omega)) hprev hg0
        rwa [show pcsFold0 = levelFold 0 from constTables.2.2.2.2.1] at this
      · have := hAL i hpos hi _ _ (hgb i (by omega)) hprev (hgr i (by omega))
        have e : levelFold i = levelFold 1 := by
          have : i ≠ 0 := by omega
          simp [levelFold, this]
        rwa [show pcsFold = levelFold 1 from constTables.2.2.2.2.2.1, ← e] at this
    rw [Nat.mul_succ, pow_add, ← mul_assoc]
    show LoadHolds _ _ _ (σ openStream * gen ^ (streamCursorAt n i + levelReads n i))
    rw [pow_add, ← mul_assoc]
    exact hadv

end

end LeanVM.Guest.EndExec
