/-
  LeanVM.Guest.B1.KeccakGkr.LayerPlainK

  `keccak_layer` complete by trees reading, but by their token loads, only the caller's words or their data off their
  token cells, with the claim's and the next claim's record pointers in memory.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerKS
public import LeanVM.Guest.B1.KeccakGkr.LayerPlainLoops
public import LeanVM.Guest.Memory.RetokPlainOwner
import LeanVM.Guest.B1.KeccakGkr.LayerCLift1
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Bridge.Pair
import LeanVM.Guest.B1.Tables.FlatAt
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.B1.Common.KSpecLocal
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Value.Bits
import LeanVM.Parameters.Generator
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The layer's plain reads

The layer places its buffers from `b`: the challenges (`y` words), the records (`33`, their tokens in the first
`11`), the local point, the next claim's lanes and flips (`b + y + 33 ..< b + y + 76`). Its token stores are the
records' first words (`layer_accs`). By `plainIn_owner`, its tree reads, but by its token loads, only the caller's
words (`layerLin`) or its data off the records' first eleven words (`layer_layP`):
* its own loads: through its records' pointers at offsets `11 ..< 23` (`layer_atomsOk`), or in the caller's words or
  its buffers past the records (`LayerLoadsK`); it has no heap hint and no `frameAddr` run;
* its loops: in `loopReg` (`LayerData.LoopIn`), for the base their record and challenge pointers name.

`layer_completeAtFBKP`: the layer complete and placed within `layerWords`, by trees decorated from `D.S` to
`layerOut` (`KSpecOwnC`), owning their accesses, with `LayerData.LayP`: the plain reads, the claim's record pointers
in memory (`ClaimLay.At`), the next claim's record pointing to the layer's buffers off its token stores
(`LayerData.OutOff`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.EndExec LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-! ## The statement's parts -/

/-- The claim record's pointers, in memory: the point and the lanes, and for a later claim the local point and the
flips. -/
def ClaimLay.At (CL : ClaimLay) (first : ℕ) (rd : Reader) : Prop :=
  rd.read ((ptr CL.bclaim).limb 0 * addressOfIndex 2) = some (ptr CL.bpp) ∧
  rd.read ((ptr CL.bclaim).limb 0 * addressOfIndex 3) = some (ptr CL.blp) ∧
  (first ≠ 1 → rd.read ((ptr CL.bclaim).limb 0 * addressOfIndex 4) = some (ptr CL.blc) ∧
    rd.read ((ptr CL.bclaim).limb 0 * addressOfIndex 5) = some (ptr CL.bfl))

/-- The next claim's record's four pointers, in memory, into `t`'s data off its token stores: its point at `b`
(`y` words), its lanes at `b + y + 44`, its local point at `b + y + 33` and its flips at `b + y + 69`, the words
`b + y + 33 ..< b + y + 76`. -/
def LayerData.OutOff (D : LayerData) (bout : ℕ) (rd : Reader) (t : Tree) : Prop :=
  ∃ b, rd.read ((ptr bout).limb 0 * addressOfIndex 2) = some (ptr b) ∧
    rd.read ((ptr bout).limb 0 * addressOfIndex 3) = some (ptr (b + D.y + 44)) ∧
    rd.read ((ptr bout).limb 0 * addressOfIndex 4) = some (ptr (b + D.y + 33)) ∧
    rd.read ((ptr bout).limb 0 * addressOfIndex 5) = some (ptr (b + D.y + 69)) ∧
    ∀ j, (j < D.y ∨ (D.y + 33 ≤ j ∧ j < D.y + 76)) →
      t.DataAddrs coreProgram (addressOfIndex (b + j)) ∧ (true, addressOfIndex (b + j)) ∉ t.accs coreProgram guestTk

/-- **The layer's tree's plain reads and pointers**: but by its token loads it reads the caller's words or its data
off its token stores; the claim's record pointers in memory; the next claim's record pointing to its data. -/
def LayerData.LayP (D : LayerData) (first : ℕ) (CL : ClaimLay) (bcur bout tbE : ℕ) (rd : Reader) (t : Tree) :
    Prop :=
  t.PlainIn coreProgram guestTk (RegionL (layerLin D first CL bcur bout tbE 0)) ∧ CL.At first rd ∧
    D.OutOff bout rd t

/-- **The layer's honest valuation's placement facts**: the claim's record pointers in memory, and for its buffers'
base `b`, its buffers' pointers, its loads but through its records' pointers off the records, the next claim's
record's pointers in memory. -/
def LayerData.LayQ (D : LayerData) (first : ℕ) (CL : ClaimLay) (bcur bout tbE : ℕ) (rd : Reader) (σ : Val) :
    Prop :=
  CL.At first rd ∧ ∃ b, (((layerPre first).filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
      (bases b (layerSizes D)).map (fun b ↦ ptr b) ∧ LayerLoadsK D first CL bcur bout tbE b σ ∧
    rd.read ((ptr bout).limb 0 * addressOfIndex 2) = some (ptr b) ∧
    rd.read ((ptr bout).limb 0 * addressOfIndex 3) = some (ptr (b + D.y + 44)) ∧
    rd.read ((ptr bout).limb 0 * addressOfIndex 4) = some (ptr (b + D.y + 33)) ∧
    rd.read ((ptr bout).limb 0 * addressOfIndex 5) = some (ptr (b + D.y + 69))

/-! ## Memory -/

/-- **A memory holding the claim's layout holds its record's pointers.** -/
theorem ClaimLay.at_of {CL : ClaimLay} {first : ℕ} {c : KeccakClaim} {y : ℕ} (h : CL.Ok first c y) {rd : Reader}
    (hm : MemL rd (CL.L first c)) : CL.At first rd := by
  obtain ⟨hl, -, -, -, -, h2, h3, -, hw⟩ := h
  have hcw := memL_entry hm (b := CL.bclaim) (ws := CL.cw) (by simp [ClaimLay.L])
  have w : ∀ k, k < 22 → rd.read ((ptr CL.bclaim).limb 0 * addressOfIndex k) = some (CL.cw.getD k 0) :=
    fun k hk ↦ (ClaimLay.getD_load hcw (by omega)).2
  refine ⟨by rw [w 2 (by norm_num), h2], by rw [w 3 (by norm_num), h3], fun hf ↦ ?_⟩
  simp only [hf, ↓reduceIte] at hw
  obtain ⟨-, h4, h5, -⟩ := hw
  exact ⟨by rw [w 4 (by norm_num), h4], by rw [w 5 (by norm_num), h5]⟩

/-- **A memory holding the caller's words holds the next claim's record's pointers.** -/
theorem LayerData.out_of {D : LayerData} {first : ℕ} {CL : ClaimLay} {bcur bout tbE b : ℕ} {rd : Reader}
    (hm : MemL rd (layerLin D first CL bcur bout tbE b)) :
    rd.read ((ptr bout).limb 0 * addressOfIndex 2) = some (ptr b) ∧
    rd.read ((ptr bout).limb 0 * addressOfIndex 3) = some (ptr (b + D.y + 44)) ∧
    rd.read ((ptr bout).limb 0 * addressOfIndex 4) = some (ptr (b + D.y + 33)) ∧
    rd.read ((ptr bout).limb 0 * addressOfIndex 5) = some (ptr (b + D.y + 69)) := by
  have ho := memL_entry hm (b := bout) (ws := D.outW first (ptr b) (ptr (b + D.y + 44)) (ptr (b + D.y + 33))
    (ptr (b + D.y + 69))) (by simp [layerLin])
  have w : ∀ k, k < 6 → rd.read ((ptr bout).limb 0 * addressOfIndex k) =
      some ((D.outW first (ptr b) (ptr (b + D.y + 44)) (ptr (b + D.y + 33)) (ptr (b + D.y + 69))).getD k 0) :=
    fun k hk ↦ (ClaimLay.getD_load ho (by simp [LayerData.outW]; omega)).2
  exact ⟨w 2 (by norm_num), w 3 (by norm_num), w 4 (by norm_num), w 5 (by norm_num)⟩

/-! ## The node -/

/-- An atom event of a flat body loading through `p` at `off`: one of its loads. -/
theorem load_mem_loadS {σ : Val} {pre : List Stmt} (hnl : pre.all noLoadIte = true) {d p : V} {off : ℕ}
    (h : Ev.atom (.load d p off) ∈ pre.flatMap (flEvs σ)) : (p, off) ∈ pre.filterMap Stmt.loadS := by
  obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp h
  have hn := List.all_eq_true.mp hnl s hs
  cases s with
  | atom b =>
    have : Ev.atom (.load d p off) ∈ [Ev.atom b] := he
    simp only [List.mem_singleton, Ev.atom.injEq] at this
    exact List.mem_filterMap.mpr ⟨_, hs, by rw [← this]; rfl⟩
  | ite c z n =>
    simp only [flEvs, List.mem_cons, reduceCtorEq, false_or] at he
    have hm : ∀ m : List Stmt, Ev.atom (.load d p off) ∈ atomsOf m → Stmt.atom (.load d p off) ∈ m := by
      intro m hm
      obtain ⟨t, ht, e⟩ := List.mem_filterMap.mp hm
      cases t <;> simp_all
    simp only [noLoadIte, List.all_eq_true] at hn
    split at he
    · exact absurd (hn _ (List.mem_append_left _ (hm z he))) (by simp)
    · exact absurd (hn _ (List.mem_append_right _ (hm n he))) (by simp)
  | callIf c g args =>
    simp only [flEvs, Main.slEvs, List.mem_cons, reduceCtorEq, false_or, List.not_mem_nil, or_false] at he
    split at he <;> cases he
  | dispatch => simp [flEvs] at he
  | call => simp [flEvs, Main.slEvs] at he
  | match_ => simp [flEvs, Main.slEvs] at he
  | ret => simp [flEvs, Main.slEvs] at he

/-- Callees' trees under weaker predicates. -/
theorem kidsT_map_imp {T' : Tree → Prop} : ∀ (cs : List Call) (Ts : List (Tree → Prop)) (ks : List Tree),
    (∀ T ∈ Ts, ∀ t, T t → T' t) → KidsT cs Ts ks → KidsT cs (Ts.map fun _ ↦ T') ks
  | _ :: cs, T :: Ts, k :: ks, h, ⟨h1, h2⟩ =>
    ⟨fun ht ↦ h T List.mem_cons_self k (h1 ht),
      kidsT_map_imp cs Ts ks (fun T hT ↦ h T (List.mem_cons_of_mem _ hT)) h2⟩
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, _, _ => trivial
  | _ :: _, _ :: _, [], _, _ => trivial

/-- A pointer's limb is nonzero. -/
theorem ptr_limb_ne (c : ℕ) : (ptr c).limb 0 ≠ 0 := by
  show (ofK (addressOfIndex c)).limb 0 ≠ 0
  rw [limb_ofK]; exact gpow_ne_zero c

/-- A pointer's word `k`. -/
theorem ptr_limb_addr (c k : ℕ) : (ptr c).limb 0 * addressOfIndex k = addressOfIndex (c + k) := Main.addr_ofK c k

/-- A word `c + k` off the first eleven words of the records at `c + y`, `k` below `y` or past `y + 11`. -/
theorem addr_not_rec {y c k : ℕ} {r : E} (e : r = ptr (c + y)) (hk : k < 2 ^ 64 - 1) (hk' : k < y ∨ y + 11 ≤ k)
    (hy : y < 32) : ¬ ∃ j < 11, addressOfIndex (c + k) = r.limb 0 * addressOfIndex j := by
  rintro ⟨j, hj, h⟩
  have e2 : r.limb 0 * addressOfIndex j = (ptr c).limb 0 * addressOfIndex (y + j) := by
    rw [e, ptr_limb_addr, ptr_limb_addr, Nat.add_assoc]
  have := idx_eq_of_addr (ptr_limb_ne c) hk (by omega) ((ptr_limb_addr c k).trans (h.trans e2))
  omega

/-- A word of the records past their first eleven is not one of those. -/
theorem rec_not_rec {r : E} (h0 : r.limb 0 ≠ 0) {k : ℕ} (hk : 11 ≤ k) (hk' : k < 2 ^ 64 - 1) :
    ¬ ∃ j < 11, r.limb 0 * addressOfIndex k = r.limb 0 * addressOfIndex j := by
  rintro ⟨j, hj, h⟩
  have := idx_eq_of_addr h0 hk' (by omega) h
  omega

/-- **Where a loop's reads lie at the layer's node**: the records at `r58 = b' + y` and the challenges at
`r57 = b'` among the node's data `Data`, a word of `loopReg b'` is the caller's, or a data word off the records'
first eleven. -/
theorem loopReg_loc {D : LayerData} {first : ℕ} {CL : ClaimLay} {bcur bout tbE b' : ℕ} (hy : D.y < 32)
    {r57 r58 : E} {Data : K → Prop} (e58 : r58 = ptr (b' + D.y)) (e57 : r57 = ptr b')
    (d58 : ∀ k < 33, Data (r58.limb 0 * addressOfIndex k)) (d57 : ∀ k < D.y, Data (r57.limb 0 * addressOfIndex k)) :
    ∀ i, D.loopReg first CL bcur bout tbE b' i →
      (∃ j, addressOfIndex i = addressOfIndex j ∧ RegionL (layerLin D first CL bcur bout tbE 0) j) ∨
        (Data (addressOfIndex i) ∧ ¬ ∃ j < 11, addressOfIndex i = r58.limb 0 * addressOfIndex j) := by
  have h0 : r58.limb 0 ≠ 0 := by rw [e58]; exact ptr_limb_ne _
  rintro i (hi | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inl ⟨i, rfl, hi⟩
  · have ei : addressOfIndex i = r58.limb 0 * addressOfIndex (i - (b' + D.y)) := by
      rw [e58, ptr_limb_addr]; congr 1; omega
    rw [ei]
    exact Or.inr ⟨d58 _ (by omega), rec_not_rec h0 (by omega) (by omega)⟩
  · have ei : addressOfIndex i = addressOfIndex (b' + (i - b')) := by congr 1; omega
    have hd := d57 (i - b') (by omega)
    rw [e57, ptr_limb_addr, ← ei] at hd
    refine Or.inr ⟨hd, ?_⟩
    rw [ei]
    exact addr_not_rec e58 (by omega) (Or.inl (by omega)) hy

/-- **Where the layer's own reads lie**: the records at `b + y` (pointer `layOff + 658`, the last one's
`layOff + 676`), the buffers past them among its data `Data`, a word an event of its body reads but as a token
load is the caller's, or a data word off the records' first eleven. -/
theorem layer_ownLoc {first : ℕ} (hf : first < 2) {D : LayerData} (hy : D.y < 32) {CL : ClaimLay}
    {bcur bout tbE b : ℕ} {σ : Val} {Data : K → Prop} (a658 : σ (.n (layOff first + 658)) = ptr (b + D.y))
    (e676 : σ (.n (layOff first + 676)) = σ (.n (layOff first + 658)) * gen ^ (D.y / 8 + D.y % 8))
    (hLd : LayerLoadsK D first CL bcur bout tbE b σ)
    (d58 : ∀ k < 33, Data ((σ (.n (layOff first + 658))).limb 0 * addressOfIndex k))
    (d3 : ∀ i, b + D.y + 33 ≤ i → i < b + D.y + 76 → Data (addressOfIndex i))
    {e : Memory.Ev} (he : e ∈ (layerPre first).flatMap (flEvs σ))
    (hat : ∀ a, e = .atom a → layerAtomOk first a = true)
    (hsh : e.PlainShaped (guestTk (layerName first)) σ) :
    ∀ A ∈ e.plainAddrs (guestTk (layerName first)) σ,
      (∃ i, A = addressOfIndex i ∧ RegionL (layerLin D first CL bcur bout tbE 0) i) ∨
        (Data A ∧ ¬ ∃ j < 11, A = (σ (.n (layOff first + 658))).limb 0 * addressOfIndex j) := by
  have h0 : (σ (.n (layOff first + 658))).limb 0 ≠ 0 := by rw [a658]; exact ptr_limb_ne _
  intro A hA
  rcases hsh A hA with hl | hh | ⟨p, r, rs, hr, -⟩
  · cases e with
    | atom a =>
      cases a with
      | load d p off =>
        have hd : guestTk (layerName first) d = false := by
          cases hd' : guestTk (layerName first) d
          · rfl
          · simp [Ev.plainAddrs, hd'] at hA
        simp only [Ev.loadAddr?, Option.toList_some, List.mem_singleton] at hl
        subst hl
        have hc := hat _ rfl
        simp only [layerAtomOk, hd, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          beq_eq_false_iff_ne, ne_eq, Nat.ble_eq, Nat.blt_eq] at hc
        by_cases hp : p = .n (layOff first + 658) ∨ p = .n (layOff first + 676)
        · have ho : 11 ≤ off ∧ off < 23 := hc.resolve_left fun h ↦ hp.elim h.1 h.2
          rcases hp with rfl | rfl
          · exact Or.inr ⟨d58 off (by omega), rec_not_rec h0 (by omega) (by omega)⟩
          · rw [e676, addr_mul_gen_pow]
            exact Or.inr ⟨d58 _ (by omega), rec_not_rec h0 (by omega) (by omega)⟩
        · obtain ⟨i, ei, hi⟩ := hLd _ (load_mem_loadS (layerPre_noLoadIte hf) he) (fun h ↦ hp (Or.inl h))
            (fun h ↦ hp (Or.inr h))
          dsimp only at ei
          rw [ei]
          rcases hi with hi | ⟨h1, h2⟩
          · exact Or.inl ⟨i, rfl, by rwa [regionL_layerLin b 0] at hi⟩
          · refine Or.inr ⟨d3 i h1 h2, ?_⟩
            rw [show i = b + (i - b) by omega]
            exact addr_not_rec a658 (by omega) (Or.inr (by omega)) hy
      | _ => simp [Ev.loadAddr?] at hl
    | _ => simp [Ev.loadAddr?] at hl
  · cases e with
    | atom a =>
      cases a with
      | hint h =>
        have hc := hat _ rfl
        simp only [layerAtomOk, Option.isNone_iff_eq_none] at hc
        simp [Ev.hintAddrs, hc] at hh
      | _ => simp [Ev.hintAddrs] at hh
    | _ => simp [Ev.hintAddrs] at hh
  · simp only [List.mem_singleton] at hr
    subst hr
    exact absurd (hat _ rfl) (by simp [layerAtomOk])

-- The linter puts each named binder's type in weak head normal form: here the layer's body.
set_option linter.constructorNameAsVariable false in
/-- **The layer's tree reads, but by its token loads, the caller's words or its data off its records' first eleven
words**, the claim's and the next claim's record pointers in memory. -/
theorem layer_layP {first : ℕ} (hf : first < 2) {D : LayerData} {iota : E} (hD : D.Ok first iota)
    {CL : ClaimLay} {bcur bout tbE : ℕ} {σ : Val} {bufs : List ℕ} {ks : List Tree} {rd : Reader}
    {args rets : List E} (hv : (Memory.Tree.node (layerName first) σ bufs ks).Valid coreProgram rd args rets)
    (hb : bufs = allocs σ ((Memory.Tree.node (layerName first) σ bufs ks).events coreProgram))
    (h4 : σ (.n 4) = gen ^ D.y) (h5 : σ (.n 5) = gen ^ (D.y / 8)) (h6 : σ (.n 6) = gen ^ (D.y % 8))
    {es : List Memory.Ev} {vs : List V} (hw : walk σ (layerT first) = .ret es vs)
    {Ts : List (Tree → Prop)} (hT : ∀ T ∈ Ts, T = LoopsKP D first CL bcur bout tbE rd)
    (hl : (calls es).length ≤ Ts.length) (hK : KidsT (calls es) Ts ks)
    (hQ : D.LayQ first CL bcur bout tbE rd σ) :
    D.LayP first CL bcur bout tbE rd (Memory.Tree.node (layerName first) σ bufs ks) := by
  have hy := hD.y_lt
  obtain ⟨hAt, b, hbase, hLd, ho2, ho3, ho4, ho5⟩ := hQ
  obtain ⟨fnL, hfL, hbL, -⟩ := layer_fn hf
  obtain ⟨hflat, -, hsz, -, -, -⟩ := layerPre_kernel hf
  obtain ⟨fnP, hfP, -, hpP⟩ := find_pack8 hf
  obtain ⟨fnR, hfR, -, hpR⟩ := find_packRem hf
  have hwf := walk_flat σ (layerVs first) (layerPre first) hflat (layerPre_disp hf σ)
  rw [← layerT_pre, hw, Out.ret.injEq] at hwf
  have hesE := hwf.1
  obtain ⟨hal1, hal2, -, hcl, -⟩ := flat_parts σ _ hflat
  have hev : ∀ (bs : List ℕ) (ks' : List Tree),
      (Memory.Tree.node (layerName first) σ bs ks').events coreProgram = (layerPre first).flatMap (flEvs σ) :=
    fun _ _ ↦ by rw [Memory.events_node hfL (by rw [hbL]; exact hw), hesE]
  -- the valuation's facts: its events hold, its callees valid
  obtain ⟨fn', hf', -, es', vs', hw', -, hes, hkv⟩ := id hv
  rw [hfL, Option.some.injEq] at hf'
  subst hf'
  rw [hbL, hw, Out.ret.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  have hA : ∀ a ∈ layerPtrAtoms first, a.Holds rd σ := fun a ha ↦
    hes (.atom a) (Bridge.spine_on_path _ hw a (List.contains_iff_mem.mp
      (List.all_eq_true.mp (layer_ptrAtoms hf) a ha)))
  have e664 : σ (.n (layOff first + 664)) = σ (.n (layOff first + 658)) * σ (.n 5) :=
    hA (.mul (.n (layOff first + 664)) (.n (layOff first + 658)) (.n 5)) (by simp [layerPtrAtoms])
  have e676 : σ (.n (layOff first + 676)) = σ (.n (layOff first + 664)) * σ (.n 6) :=
    hA (.mul (.n (layOff first + 676)) (.n (layOff first + 664)) (.n 6)) (by simp [layerPtrAtoms])
  have e669 : σ (.n (layOff first + 669)) = σ (.n 5) * σ (.n 5) :=
    hA (.mul (.n (layOff first + 669)) (.n 5) (.n 5)) (by simp [layerPtrAtoms])
  have e670 : σ (.n (layOff first + 670)) = σ (.n (layOff first + 669)) * σ (.n (layOff first + 669)) :=
    hA (.mul (.n (layOff first + 670)) (.n (layOff first + 669)) (.n (layOff first + 669)))
      (by simp [layerPtrAtoms])
  have e671 : σ (.n (layOff first + 671)) = σ (.n (layOff first + 670)) * σ (.n (layOff first + 670)) :=
    hA (.mul (.n (layOff first + 671)) (.n (layOff first + 670)) (.n (layOff first + 670)))
      (by simp [layerPtrAtoms])
  have e672 : σ (.n (layOff first + 672)) = σ (.n (layOff first + 657)) * σ (.n (layOff first + 671)) :=
    hA (.mul (.n (layOff first + 672)) (.n (layOff first + 657)) (.n (layOff first + 671)))
      (by simp [layerPtrAtoms])
  -- the buffers' pointers and sizes
  rw [hsz] at hbase
  simp only [List.map_cons, List.map_nil, layerSizes, bases, List.cons.injEq, and_true] at hbase
  obtain ⟨a657, a658, a680, a12, afl⟩ := hbase
  have a657' : σ (.n (layOff first + 657)) = ptr b := a657
  have a658' : σ (.n (layOff first + 658)) = ptr (b + D.y) := a658
  have a680' : σ (.n (layOff first + 680)) = ptr (b + D.y + 33) := a680.trans (congrArg ptr (by omega))
  have a12' : σ (.n (weightEnd first (layOff first) + 12)) = ptr (b + D.y + 44) :=
    a12.trans (congrArg ptr (by omega))
  have afl' : σ (.n (topV (weightEnd first (layOff first)) + 3)) = ptr (b + D.y + 69) :=
    afl.trans (congrArg ptr (by omega))
  have hbufs : bufs = [D.y, 33, 11, 25, 7] := by
    rw [hev, hal2, hsz] at hb
    simp only [List.map_cons, List.map_nil, Sum.elim_inl, Sum.elim_inr, id] at hb
    rw [hb, h4, Memory.logG_gen_pow (by omega)]
  -- the buffers' words: data cells
  have hdat : ∀ v n k, (v, n) ∈ [(V.n (layOff first + 657), D.y), (.n (layOff first + 658), 33),
      (.n (layOff first + 680), 11), (.n (weightEnd first (layOff first) + 12), 25),
      (.n (topV (weightEnd first (layOff first)) + 3), 7)] → k < n →
      (Memory.Tree.node (layerName first) σ bufs ks).DataAddrs coreProgram ((σ v).limb 0 * addressOfIndex k) := by
    intro v n k hvn hk
    refine Or.inl (bufAddrs_node.mpr (Or.inl ⟨(v, n), ?_, k, hk, rfl⟩))
    rw [hev, hal1, hsz, hbufs]
    simpa using hvn
  have d57 := fun k (hk : k < D.y) ↦ hdat _ _ k List.mem_cons_self hk
  have d58 := fun k (hk : k < 33) ↦ hdat _ _ k (List.mem_cons_of_mem _ List.mem_cons_self) hk
  have d680 := fun k (hk : k < 11) ↦
    hdat _ _ k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hk
  have d12 := fun k (hk : k < 25) ↦
    hdat _ _ k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hk
  have dfl := fun k (hk : k < 7) ↦ hdat _ _ k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hk
  have dat3 : ∀ i, b + D.y + 33 ≤ i → i < b + D.y + 76 →
      (Memory.Tree.node (layerName first) σ bufs ks).DataAddrs coreProgram (addressOfIndex i) := by
    intro i h1 h2
    rcases (show i < b + D.y + 44 ∨ (b + D.y + 44 ≤ i ∧ i < b + D.y + 69) ∨ b + D.y + 69 ≤ i by omega)
      with h | h | h
    · have := d680 (i - (b + D.y + 33)) (by omega)
      rwa [a680', ptr_limb_addr, show b + D.y + 33 + (i - (b + D.y + 33)) = i by omega] at this
    · have := d12 (i - (b + D.y + 44)) (by omega)
      rwa [a12', ptr_limb_addr, show b + D.y + 44 + (i - (b + D.y + 44)) = i by omega] at this
    · have := dfl (i - (b + D.y + 69)) (by omega)
      rwa [afl', ptr_limb_addr, show b + D.y + 69 + (i - (b + D.y + 69)) = i by omega] at this
  -- the callees
  have hcalls : calls es = (layerCalls first).map (Main.mkCall σ) := by rw [hesE, hcl, layerPre_callSF hf σ]
  rw [hcalls] at hkv hK hl
  simp only [layerCalls, List.map_cons, List.map_nil, List.length_cons, List.length_nil] at hkv hK hl
  obtain _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, ks'⟩⟩⟩ := ks
  · exact hkv.elim
  · exact hkv.2.2.elim
  pick_goal 2
  · exact hkv.2.2.2.2.elim
  obtain _ | ⟨T1, _ | ⟨T2, Ts'⟩⟩ := Ts
  · simp at hl
  · simp at hl
  obtain ⟨hn1, hv1, hn2, hv2, -⟩ := hkv
  obtain ⟨hK1, hK2, -⟩ := hK
  have hT1 := hT T1 (by simp)
  have hT2 := hT T2 (by simp)
  subst hT1 hT2
  -- the token stores: the records' first words
  have hacc := layer_accs (D := D) hf hy hv h5 h6 hw (Ts := [LoopsKS D first rd, LoopsKS D first rd])
    (by simp) (by rw [hcalls]; simp [layerCalls]) (by
      rw [hcalls]
      simp only [layerCalls, List.map_cons, List.map_nil, KidsT]
      exact ⟨fun ht ↦ (hK1 ht).1, fun ht ↦ (hK2 ht).1, trivial⟩)
  have htok : ∀ A, (true, A) ∈ (Memory.Tree.node (layerName first) σ bufs [k1, k2]).accs coreProgram guestTk →
      ∃ j < 11, A = (σ (.n (layOff first + 658))).limb 0 * addressOfIndex j := fun A hA ↦ by
    rw [hacc] at hA
    obtain ⟨i, hi, e⟩ := chainAccs_addr hA
    exact ⟨i, by omega, e⟩
  refine ⟨plainIn_owner (fun A ↦ ∃ j < 11, A = (σ (.n (layOff first + 658))).limb 0 * addressOfIndex j) htok
    ?_ ?_, hAt, b, ho2, ho3, ho4, ho5, fun j hj ↦ ⟨?_, fun hA ↦ ?_⟩⟩
  · -- its own reads
    intro e he A hA
    have hsh0 := (Memory.Tree.every_node.mp (plainShapedAll guestTk rd _ args rets hv)).1 e
      (by rw [hev]; rw [hev] at he; exact he)
    rw [hev] at he
    have heE : e ∈ es := by rw [hesE]; exact he
    exact layer_ownLoc (Data := (Memory.Tree.node (layerName first) σ bufs [k1, k2]).DataAddrs coreProgram) hf hy
      a658' (by rw [e676, e664, h5, h6, mul_assoc, ← pow_add]) hLd d58 dat3 he
      (fun a ha ↦ List.all_eq_true.mp (layer_atomsOk hf) a (B2C.walk_atoms (layerT first)
        (by rw [hw]; rw [ha] at heE; exact heE))) hsh0 A hA
  · -- its loops
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · -- the eight-round loop
      by_cases h0 : σ (.n (layOff first + 662)) = 0
      · have htk : decide (σ (.n (layOff first + 662)) ≠ 0) = false := decide_eq_false (not_not.mpr h0)
        simp only [Main.mkCall, htk, Bool.false_eq_true, ↓reduceIte] at hv1
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hv1
        exact ⟨fun _ ↦ False, fun A hA ↦ by rw [plainAddrs_phantom] at hA; exact absurd hA List.not_mem_nil,
          fun _ h ↦ h.elim⟩
      · have htk : decide (σ (.n (layOff first + 662)) ≠ 0) = true := decide_eq_true h0
        simp only [Main.mkCall, htk, ↓reduceIte, List.map_cons, List.map_nil] at hv1 hK1
        obtain ⟨-, b', hpk, -, hrd⟩ := hK1 trivial
        obtain ⟨p2, p4⟩ := hpk hn1
        have e58 : σ (.n (layOff first + 658)) = ptr (b' + D.y) :=
          (valK_of_valid (k := 2) (by norm_num) hn1 hfP hpP hv1).symm.trans p2
        have e57 : σ (.n (layOff first + 657)) = ptr b' :=
          (valK_of_valid (k := 4) (by norm_num) hn1 hfP hpP hv1).symm.trans p4
        exact ⟨_, fun A hA ↦ Or.inl (hrd A hA),
          loopReg_loc (Data := Memory.Tree.DataAddrs coreProgram _) hy
            e58 e57 d58 d57⟩
    · -- the one-round loop
      by_cases h0 : σ (.n (layOff first + 674)) = 0
      · have htk : decide (σ (.n (layOff first + 674)) ≠ 0) = false := decide_eq_false (not_not.mpr h0)
        simp only [Main.mkCall, htk, Bool.false_eq_true, ↓reduceIte] at hv2
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hv2
        exact ⟨fun _ ↦ False, fun A hA ↦ by rw [plainAddrs_phantom] at hA; exact absurd hA List.not_mem_nil,
          fun _ h ↦ h.elim⟩
      · have htk : decide (σ (.n (layOff first + 674)) ≠ 0) = true := decide_eq_true h0
        simp only [Main.mkCall, htk, ↓reduceIte, List.map_cons, List.map_nil] at hv2 hK2
        obtain ⟨-, b', -, hpk, hrd⟩ := hK2 trivial
        obtain ⟨p2, p5⟩ := hpk hn2
        have v2 : σ (.n (layOff first + 664)) = ptr (b' + D.y) * gen ^ (D.y / 8) :=
          (valK_of_valid (k := 2) (by norm_num) hn2 hfR hpR hv2).symm.trans p2
        have v5 : σ (.n (layOff first + 672)) = ptr b' * (gen ^ (D.y / 8)) ^ 8 :=
          (valK_of_valid (k := 5) (by norm_num) hn2 hfR hpR hv2).symm.trans p5
        have hg : gen ^ (D.y / 8) ≠ 0 := gen_pow_ne_zero _
        have e58 : σ (.n (layOff first + 658)) = ptr (b' + D.y) := by
          rw [e664, h5] at v2
          exact mul_right_cancel₀ hg v2
        have e57 : σ (.n (layOff first + 657)) = ptr b' := by
          rw [e672, e671, e670, e669, h5] at v5
          exact mul_right_cancel₀ (pow_ne_zero 8 hg) (by rw [← v5]; ring)
        exact ⟨_, fun A hA ↦ Or.inl (hrd A hA),
          loopReg_loc (Data := Memory.Tree.DataAddrs coreProgram _) hy
            e58 e57 d58 d57⟩
  · -- the next claim's record's buffers: data cells
    rcases hj with hj | ⟨h1, h2⟩
    · have := d57 j hj
      rwa [a657', ptr_limb_addr] at this
    · exact dat3 (b + j) (by omega) (by omega)
  · -- off the token stores
    exact addr_not_rec a658' (by omega) (hj.imp_right fun h ↦ by omega) hy (htok _ hA)

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **The layer complete and placed within `layerWords`**, by trees decorated and owning their accesses, also
reading, but by their token loads, only the caller's words or their data off their token stores, with the claim's
record's pointers and the next claim's record pointing into their data (`LayerData.LayP`). -/
theorem layer_completeAtFBKP {first : ℕ} (hf : first < 2) {κ : ℕ} (hκ : 11 ≤ κ) (D : LayerData)
    (CL : ClaimLay) (bcur bout tbE : ℕ) {fs0 p0 p1 iota st t' : E} {KP KR : ℕ}
    (hP : TotalLeOn coreProgram fs (packLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * KP + fs (packLoopName first))
    (hR : TotalLeOn coreProgram fs (remLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * KR + fs (remLoopName first))
    (hD : D.Ok first iota) (hCL : CL.Ok first D.c D.y) (htk : ∀ f, fs (tailKey f) ≤ fs f)
    (hg : ((D.s0 first).absorbAll D.product dsObserve).GrindOk sGrindBits D.nonce)
    (hw0 : first = 1 → p0 = D.w0 ∧ p1 = word 0 dsObserve) :
    CompleteAtFBT fs cert κ (layerName first)
      (fun fp ↦ layerLin D first CL bcur bout tbE (fp + fs (layerName first)))
      [fs0, p0, p1, ptr bcur, gen ^ D.y, gen ^ (D.y / 8), gen ^ (D.y % 8), ptr CL.bclaim,
        ptr bout, iota, ptr tbE, st]
      (fun fp rets Lout ↦ rets = [t', ptr bcur * gen ^ D.xs.length] ∧
        Lout = layerBufs D first (ptr bcur) (fp + fs (layerName first)))
      (fun rd t ↦ exKT rd t ∧ KSpecOwnC (fun ins outs ↦ ins 0 = D.S ∧ outs 0 = D.layerOut first) t ∧
        t.TokOwn coreProgram guestTk ∧ D.LayP first CL bcur bout tbE rd t)
      (layerWords fs first D.y KP KR) := by
  obtain ⟨fn, hfind, hbody, hparams⟩ := layer_fn hf
  obtain ⟨hflat, haddrs, -, -, -, -⟩ := layerPre_kernel hf
  have hgl : ((powCell (D.nonceSt first)).limb 0).lane.toNat % 2 ^ 3 = 0 := by
    have := (grindOk_iff (by rw [sGrindBits_eq]; decide) _).mp hg
    rwa [sGrindBits_eq] at this
  set Q : Reader → Val → Prop := fun rd σ ↦ KD (layerName first) σ ∧
    (ChainsData σ (fun k ↦ if k = 0 then D.S else D.S1 first) [chain0 first, chain1 first] ∧
      (chain0 first).map (PermSpec.pend σ) = msgChunks (D.ps0 first) ∧
      (chain1 first).map (PermSpec.pend σ) = D.ps1 ∧ (first = 1 → σ (.n 2) = word 0 dsObserve)) ∧
    D.LayQ first CL bcur bout tbE rd σ with hQ
  refine CompleteAtFBT.monoP (CompleteAtFBT.monoTB (completeAt_flatOutFBEQk (fs := fs) (cert := cert) hfind
    (layer_loop hf) κ _ _ (fun _ ↦ [t', ptr bcur * gen ^ D.xs.length]) _ (hbody.trans (layerT_pre first)) hflat
    haddrs (layerPre_noLoadIte hf) (layerSizes D) (fun _ ↦ layerOwn D first (ptr bcur))
    (fun _ ↦ layerOwn_fit hD.pack_len hD.local_len _) (fun _ ↦ ⟨rfl, rfl⟩)
    (fun fp ↦ layerKids D first CL bcur bout tbE (fp + fs (layerName first)))
    (layerKidBd fs first D.y KP KR)
    (fs (packLoopName first) + D.y / 8 * KP + (fs (remLoopName first) + D.y % 8 * KR))
    (Tk := LoopsKP D first CL bcur bout tbE) (fun _ _ h ↦ h.1.1.1) Q
    (fun fp ↦ layerKids_completeKP hf D hD CL hCL bcur bout tbE _ hP hR)
    (fun fp ↦ layerKids_bound fs D first CL bcur bout tbE _ KP KR htk) ?_ ?_ ?_) ?_ (fun _ _ h ↦ h)) ?_
  · intro fp k hk _ i hi
    rw [layerKids_lin k hk] at hi
    obtain ⟨q, hq, h1, h2⟩ := hi
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl ⟨q, hq, h1, h2⟩
    · exact Or.inr ⟨q, hq, h1, h2⟩
  · intro fp rd hB hLin k hk
    rw [layerKids_lin k hk]
    exact Main.memL_append.mpr ⟨hLin, hB⟩
  · intro fp outs hout rd hlow hB hLin
    rw [hparams, hbody]
    obtain ⟨σ, h1, h2, h3, h4, h5, h6, h7, h8, hG, hV, hLd⟩ := layer_oblW hf hκ D CL bcur bout tbE (fs0 := fs0)
      (p0 := p0) (p1 := p1) (st := st) hD hCL _ outs hout rd hlow hB hLin
      (layerOrcK D first t' (fp + fs (layerName first))) (layerOrcK_ok hf hD t' _) hgl
    have e1 : σ (.n 1) = p0 := by
      have := congrArg (fun l ↦ l.getD 1 0) h1
      simpa using this
    have e2 : σ (.n 2) = p1 := by
      have := congrArg (fun l ↦ l.getD 2 0) h1
      simpa using this
    have hCLm : MemL rd (CL.L first D.c) := fun q hq ↦ hLin q (by simp [layerLin, hq])
    exact ⟨σ, by rw [List.map_map] at h1 ⊢; exact h1, h2, h3, h4, h5, h6, h7, h8,
      layer_kd hf hD hw0 hG hV e1 e2, layer_cd hf hD hw0 hG hV e1 e2,
      ClaimLay.at_of hCL hCLm, _, h5, hLd, LayerData.out_of hLin⟩
  · simp only [layerSizes, layerWords, List.sum_cons, List.sum_nil]; omega
  · intro rd fp t rets _ _ hv hbo hpl _ _
      ⟨hex, σ, bufs, ks, es, vs, ht, hw, ⟨hkd, ⟨hcd, hp0, hp1, hx⟩, hLQ⟩, Ts, hTs, hl, hK⟩
    subst ht
    have hpm := hD.pack_len
    have hy := hD.y_lt
    have hpv := hv
    obtain ⟨fn', hf', hpar, -⟩ := hpv
    rw [hfind, Option.some.injEq] at hf'
    subst hf'
    rw [hparams] at hpar
    have h4 : σ (.n 4) = gen ^ D.y := by
      have := congrArg (fun l ↦ l.getD 4 0) hpar
      simpa using this
    have h5 : σ (.n 5) = gen ^ (D.y / 8) := by
      have := congrArg (fun l ↦ l.getD 5 0) hpar
      simpa using this
    have h6 : σ (.n 6) = gen ^ (D.y % 8) := by
      have := congrArg (fun l ↦ l.getD 6 0) hpar
      simpa using this
    rw [hbody] at hw
    have hTs' : ∀ T ∈ Ts.map (fun _ ↦ LoopsKS D first rd), T = LoopsKS D first rd := fun T hT ↦ by
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hT
      rfl
    have hl' : (calls es).length ≤ (Ts.map (fun _ ↦ LoopsKS D first rd)).length := by
      rw [List.length_map]; exact hl
    have hK' := kidsT_map_imp (T' := LoopsKS D first rd) _ Ts ks (fun T hT t h ↦ by
      rw [hTs T hT] at h; exact h.1) hK
    have hrec0 : (σ (.n (layOff first + 658))).limb 0 ≠ 0 := by
      have hwf := walk_flat σ (layerVs first) (layerPre first) hflat (layerPre_disp hf σ)
      rw [← layerT_pre, hw, Out.ret.injEq] at hwf
      obtain ⟨hal1, -⟩ := flat_parts σ _ hflat
      obtain ⟨-, -, hsz, -, -, -⟩ := layerPre_kernel hf
      rw [placed_node] at hpl
      obtain ⟨b, hb⟩ := ptr_of_nodeAt hpl.1 (d := .n (layOff first + 658)) (by
        rw [Memory.events_node hfind (by rw [hbody]; exact hw), hwf.1, hal1, hsz]
        simp)
      rw [hb, limb_ofK]
      exact gpow_ne_zero b
    refine ⟨⟨hex, Tree.every_node.mpr ⟨hkd, ?_⟩⟩,
      layer_kspec hf hpm (by omega) hv h5 h6 hrec0 hcd hp0 hp1 hx hw hTs' hl' hK',
      layer_tokOwn hf hy hv (by rw [Tree.BufsOk] at hbo; exact hbo.1) hrec0
        (layer_accs hf hy hv h5 h6 hw hTs' hl' hK'),
      layer_layP hf hD hv (by rw [Tree.BufsOk] at hbo; exact hbo.1) h4 h5 h6 hw hTs hl hK hLQ⟩
    obtain ⟨fn2, hf2, -, es2, vs2, hw2, -, -, hkv⟩ := hv
    rw [hfind, Option.some.injEq] at hf2
    subst hf2
    rw [hbody, hw, Out.ret.injEq] at hw2
    obtain ⟨rfl, rfl⟩ := hw2
    exact everyKids_of_kidsT_ex _ Ts ks hl hkv hK fun T hT k _ _ hTk _ ↦ by
      rw [hTs T hT] at hTk
      exact hTk.1.1.2

end
end LeanVM.Guest.B1.VerifySub
