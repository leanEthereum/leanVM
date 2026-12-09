/-
  LeanVM.Guest.B1.KeccakGkr.LayerKS

  `keccak_layer` complete by trees decorated over every heap holding the Spec's states at its records' token cells,
  from the state its token parameter names to the one its returned token names.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerPlacedK
public import LeanVM.Guest.B1.KeccakGkr.LayerLoopsKS
public import LeanVM.Guest.B1.KeccakGkr.FlatGBEKs
import LeanVM.Guest.B1.KeccakGkr.LayerCLift1
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Bridge.Pair
import Mathlib.Tactic.IntervalCases
import LeanVM.Guest.B1.Tables.FlatAt
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.Ring
import LeanVM.Parameters.Generator
import LeanVM.Guest.B1.Common.KSpecLocal
public import LeanVM.Guest.B1.Common.StaticAccs
public import LeanVM.Guest.B1.Common.MonoP
public import LeanVM.Guest.Memory.RetokOwnParts

/-!
# The layer, decorated

The layer's node continues its token parameter (`V.n 0`) through its product's chain (`chain0`, from `D.S` to the
nonce's state), stores the last token in record `0` of its records (`rec`, value `layOff + 658`), runs its loops
over the records, reads record `⌊y/8⌋ + y%8`'s token (`layOff + 677`), at the state the pack rounds leave
(`D.S1`), continues it through the position rounds' chain (`chain1`) and returns a copy of the last token, at
`layerOut`. `layer_kernel`: these facts of the body, checked by the kernel.

The layer owns its records: its token accesses are their chain (`layer_accs`), at distinct cells of its records'
`HeapBuf` (`layer_tokOwn`), and the records' states agree where their cells meet (`KSpecOwnC`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.EndExec LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-- The state the layer's returned token names: the position rounds' and `β`'s chain's last. -/
noncomputable def LayerData.layerOut (D : LayerData) (first : ℕ) : KeccakState := chainLast (D.S1 first) D.ps1

/-- **Decorated over every heap holding a list of states agreeing with itself**, at cells `t` accesses as tokens:
the hypothesis of `Tree.KSpecOwn.toOnIO`. -/
def KSpecOwnC (IO : (ℕ → KeccakState) → (ℕ → KeccakState) → Prop) (t : Tree) : Prop :=
  ∃ L : List (K × KeccakState), (∀ q ∈ L, ∃ b, (b, q.1) ∈ t.accs coreProgram guestTk) ∧
    t.KSpecHs coreProgram guestTk L IO ∧ ∀ q ∈ L, ∀ q' ∈ L, q.1 = q'.1 → q.2 = q'.2

/-- Words `i` and `i'` past a nonzero pointer, both below `2^64 - 1`, at one address are one word. -/
theorem idx_eq_of_addr {r : K} (hr : r ≠ 0) {i i' : ℕ} (hi : i < 2 ^ 64 - 1) (hi' : i' < 2 ^ 64 - 1)
    (h : r * addressOfIndex i = r * addressOfIndex i') : i = i' :=
  gpow_injOn (show i ∈ Set.Iio (2 ^ 64 - 1) from hi) (show i' ∈ Set.Iio (2 ^ 64 - 1) from hi')
    (mul_left_cancel₀ hr h)

/-- **The records' states agree where their cells meet**, their pointer nonzero. -/
theorem LayerData.recCells_agree {D : LayerData} {first : ℕ} {r : E} (hr : r.limb 0 ≠ 0) {base n : ℕ}
    (hn : n < 2 ^ 64 - 1) :
    ∀ q ∈ D.recCells first r base n, ∀ q' ∈ D.recCells first r base n, q.1 = q'.1 → q.2 = q'.2 := by
  intro q hq q' hq' e
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hq'
  have hi := List.mem_range.mp hi
  have hi' := List.mem_range.mp hi'
  dsimp only at e ⊢
  rw [idx_eq_of_addr hr (by omega) (by omega) e]

/-- The atoms of the layer's spine its decoration reads: the records' pointers, the loops' guards, the stores. -/
def layerAtoms (first : ℕ) : List Atom :=
  [.mul (.n (layOff first + 664)) (.n (layOff first + 658)) (.n 5),
    .mul (.n (layOff first + 676)) (.n (layOff first + 664)) (.n 6),
    .const (.n (layOff first + 661)) (word 1 0), .add (.n (layOff first + 662)) (.n (layOff first + 661)) (.n 5),
    .const (.n (layOff first + 673)) (word 1 0), .add (.n (layOff first + 674)) (.n (layOff first + 673)) (.n 6),
    .load (.n (layOff first + 418)) (.n (layOff first + 658)) 0]

/-- **The layer's body against its decoration**, checked by the kernel: its chains' atoms on the spine, their data
values and tokens, the returned token, its parameters' and returned values' kinds, its token loads and copies, the
spine atoms it reads, its chains' ends, its caller's tag value. -/
theorem layer_kernel {first : ℕ} (hf : first < 2) :
    (∀ p ∈ chain0 first ++ chain1 first, p.atom ∈ Bridge.spine (layerT first)) ∧
    (∀ v ∈ chainKeep [chain0 first, chain1 first], guestTk (layerName first) v = false) ∧
    (∀ v ∈ chainsToks [chain0 first, chain1 first], guestTk (layerName first) v = true) ∧
    (chainsToks [chain0 first, chain1 first]).Nodup ∧
    (layerVs first).headD default ∉ chainsToks [chain0 first, chain1 first] ∧
    (∀ i ∈ List.range 12, i ≠ 0 → guestTk (layerName first) (.n i) = false) ∧
    guestTk (layerName first) ((layerVs first).getD 1 default) = false ∧
    tokLoads (guestTk (layerName first)) (layerT first) =
      [(.n (layOff first + 418), .n (layOff first + 658), 0), (.n (layOff first + 677), .n (layOff first + 676), 0)] ∧
    tokCopies (guestTk (layerName first)) (layerT first) =
      [((layerVs first).headD default, ((chain1 first).map PermSpec.t').getLastD default)] ∧
    (layerAtoms first).all (fun a ↦ (Bridge.spine (layerT first)).contains a) = true ∧
    (chain0 first).head?.map PermSpec.tok = some (.n 0) ∧
    (chain1 first).head?.map PermSpec.tok = some (.n (layOff first + 677)) ∧
    (chain0 first).getLast?.map PermSpec.t' = some (.n (layOff first + 418)) ∧ chain1 first ≠ [] ∧
    guestTk (layerName first) (.n 2) = false ∧ guestTk (layerName first) (.n (layOff first + 418)) = true := by
  interval_cases first <;> decide +kernel

theorem layer_notFree {first : ℕ} (hf : first < 2) : layerName first ∉ freeFns := by
  interval_cases first <;> decide +kernel

/-- A loop node's record pointer is its argument's. -/
theorem val2_of_valid {g : FnId} {t : Tree} {rd : Reader} {a0 a1 a2 a3 a4 a5 : E} {rets : List E} (hn : t.name = g)
    {fn : Fn} (hf : coreProgram.find? g = some fn) (hp : fn.params = loopParams)
    (hv : t.Valid coreProgram rd [a0, a1, a2, a3, a4, a5] rets) : t.val (.n 2) = a2 := by
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs kids =>
    obtain ⟨fn', hf', hpm, -⟩ := hv
    simp only [Tree.name] at hn
    subst hn
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    rw [hp] at hpm
    simp only [loopParams, List.map_cons, List.map_nil, List.cons.injEq] at hpm
    exact hpm.2.2.1

theorem one_add_gen_pow_ne {m : ℕ} (hm : 0 < m) (hm' : m < 2 ^ 34) : word 1 0 + gen ^ m ≠ 0 := by
  rw [word_one]
  intro h
  have := Digest.gen_pow_inj' (a := 0) (b := m) (by omega) hm' (by rw [pow_zero]; exact Value.e_add_eq_zero_iff.mp h)
  omega

namespace LayerData

variable {D : LayerData} {first : ℕ}

theorem packSt_zero : D.packSt first 0 = D.nonceSt first := by simp [packSt, chainLast, chainOuts]

theorem packSt_y (hpm : D.packMsgs.length = D.y) : D.packSt first D.y = D.S1 first := by
  rw [S1_eq hpm, packSt, ← hpm, List.take_length]

theorem recK_end : D.recK (D.y / 8 + D.y % 8) = D.y := by
  unfold recK
  split <;> omega

end LayerData

/-- **The layer's node, decorated over every heap holding its records' Spec states**: its chains writing their
sponges' words from `D.S` and `D.S1`, absorbing the Spec's scalars, its loops' trees `LoopsKS`, from `D.S` at its
token parameter to `layerOut` at its returned token. -/
theorem layer_kspec {D : LayerData} {first : ℕ} (hf : first < 2) (hpm : D.packMsgs.length = D.y) (hy : D.y < 2 ^ 34)
    {σ : Val} {bufs : List ℕ} {ks : List Tree} {rd : Reader} {args rets : List E}
    (hv : (Memory.Tree.node (layerName first) σ bufs ks).Valid coreProgram rd args rets)
    (h5 : σ (.n 5) = gen ^ (D.y / 8)) (h6 : σ (.n 6) = gen ^ (D.y % 8))
    (hrec0 : (σ (.n (layOff first + 658))).limb 0 ≠ 0)
    (hcd : ChainsData σ (fun k ↦ if k = 0 then D.S else D.S1 first) [chain0 first, chain1 first])
    (hp0 : (chain0 first).map (PermSpec.pend σ) = msgChunks (D.ps0 first))
    (hp1 : (chain1 first).map (PermSpec.pend σ) = D.ps1) (hx : first = 1 → σ (.n 2) = word 0 dsObserve)
    {Ts : List (Tree → Prop)} {es : List Memory.Ev} {vs : List V} (hw : walk σ (layerT first) = .ret es vs)
    (hT : ∀ T ∈ Ts, T = LoopsKS D first rd) (hl : (calls es).length ≤ Ts.length) (hK : KidsT (calls es) Ts ks) :
    KSpecOwnC (fun ins outs ↦ ins 0 = D.S ∧ outs 0 = D.layerOut first)
      (Memory.Tree.node (layerName first) σ bufs ks) := by
  obtain ⟨hspn, hkeep, htok, hnd, hret, hpar, hr1, hld, hcp, hat, h0tok, h1tok, h0last, h1ne, htk2, htkst⟩ :=
    layer_kernel hf
  obtain ⟨fnL, hfL, hbL, hpL⟩ := layer_fn hf
  obtain ⟨hflat, -, -, -, -, -⟩ := layerPre_kernel hf
  obtain ⟨fn', hf', -, es', vs', hw', -, hes, hkv⟩ := id hv
  rw [hfL, Option.some.injEq] at hf'
  subst hf'
  rw [hbL, hw, Out.ret.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  -- the spine atoms it reads
  have hA : ∀ a ∈ layerAtoms first, a.Holds rd σ := fun a ha ↦
    hes (.atom a) (Bridge.spine_on_path _ hw a (List.contains_iff_mem.mp (List.all_eq_true.mp hat a ha)))
  have e664 : σ (.n (layOff first + 664)) = σ (.n (layOff first + 658)) * σ (.n 5) :=
    hA (.mul (.n (layOff first + 664)) (.n (layOff first + 658)) (.n 5)) (by simp [layerAtoms])
  have e676 : σ (.n (layOff first + 676)) = σ (.n (layOff first + 664)) * σ (.n 6) :=
    hA (.mul (.n (layOff first + 676)) (.n (layOff first + 664)) (.n 6)) (by simp [layerAtoms])
  have e661 : σ (.n (layOff first + 661)) = word 1 0 :=
    hA (.const (.n (layOff first + 661)) (word 1 0)) (by simp [layerAtoms])
  have e662 : σ (.n (layOff first + 662)) = σ (.n (layOff first + 661)) + σ (.n 5) :=
    hA (.add (.n (layOff first + 662)) (.n (layOff first + 661)) (.n 5)) (by simp [layerAtoms])
  have e673 : σ (.n (layOff first + 673)) = word 1 0 :=
    hA (.const (.n (layOff first + 673)) (word 1 0)) (by simp [layerAtoms])
  have e674 : σ (.n (layOff first + 674)) = σ (.n (layOff first + 673)) + σ (.n 6) :=
    hA (.add (.n (layOff first + 674)) (.n (layOff first + 673)) (.n 6)) (by simp [layerAtoms])
  set rec := σ (.n (layOff first + 658)) with hrec
  -- its calls
  have hcalls : calls es = (layerCalls first).map (Main.mkCall σ) := by
    have hwf := walk_flat σ (layerVs first) (layerPre first) hflat (layerPre_disp hf σ)
    rw [← layerT_pre, hw, Out.ret.injEq] at hwf
    rw [hwf.1, (flat_parts σ _ hflat).2.2.2.1]
    rw [layerPre_callSF hf σ]
  have hne := loopNames_ne hf
  have hy8 : D.y / 8 < 2 ^ 34 := by omega
  -- the records' list
  have hrecK0 : ∀ i, D.recK (0 + i) = D.recK i := fun i ↦ by rw [Nat.zero_add]
  set L := D.recCells first rec 0 (D.y / 8 + D.y % 8) with hL
  have hLmem : ∀ i, i ≤ D.y / 8 + D.y % 8 → (rec.limb 0 * addressOfIndex i, D.packSt first (D.recK i)) ∈ L :=
    fun i hi ↦ List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), by rw [hrecK0]⟩
  -- the callees
  have hc1 : ∀ c ∈ calls es, (c.f = packLoopName first ∧ c.args.map σ =
        [σ (.n (layOff first + 663)), σ (.n 5), rec, σ (.n (layOff first + 656)), σ (.n (layOff first + 657)),
          σ (.n 10)] ∧ c.taken = decide (σ (.n (layOff first + 662)) ≠ 0)) ∨
      (c.f = remLoopName first ∧ c.args.map σ =
        [σ (.n (layOff first + 675)), σ (.n 6), σ (.n (layOff first + 664)), σ (.n (layOff first + 668)),
          σ (.n 10), σ (.n (layOff first + 672))] ∧ c.taken = decide (σ (.n (layOff first + 674)) ≠ 0)) := by
    intro c hc
    rw [hcalls] at hc
    simp only [layerCalls, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · left
      refine ⟨rfl, ?_, rfl⟩
      simp [Main.mkCall, hrec]
    · right
      refine ⟨rfl, ?_, rfl⟩
      simp [Main.mkCall]
  -- the callees' trees over a heap holding the records
  have hkids : ∀ H : K → KeccakState, (∀ q ∈ L, H q.1 = q.2) →
      ∃ ds, ∀ sp, Tree.KSpecKids coreProgram guestTk H sp (calls es) ks ds := by
    intro H hH
    refine kspecKids_of_kidsT (calls es) Ts ks hkv hK hl hT fun c hc _ k hkn hkv' hk ↦ ?_
    obtain ⟨-, hP, hR⟩ := hk
    rcases hc1 c hc with ⟨hcf, hca, -⟩ | ⟨hcf, hca, -⟩
    · obtain ⟨fnP, hfP, -, hpP⟩ := find_pack8 hf
      rw [hca] at hkv'
      have hval := val2_of_valid (hkn.trans hcf) hfP hpP hkv'
      obtain ⟨hks, -⟩ := hP (hkn.trans hcf)
      rw [hval] at hks
      obtain ⟨d, hd⟩ := hks H fun q hq ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
        simpa only [Nat.zero_add] using hH _ (hLmem i (by simp at hi; omega))
      exact ⟨d, fun ins outs ↦ hd ins outs trivial⟩
    · obtain ⟨fnR, hfR, -, hpR⟩ := find_packRem hf
      rw [hca] at hkv'
      have hval := val2_of_valid (hkn.trans hcf) hfR hpR hkv'
      obtain ⟨hks, -⟩ := hR (hkn.trans hcf)
      rw [hval, e664, h5] at hks
      obtain ⟨d, hd⟩ := hks H fun q hq ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
        have := hH _ (hLmem (D.y / 8 + i) (by simp at hi; omega))
        rw [addr_mul_gen_pow]
        exact this
      exact ⟨d, fun ins outs ↦ hd ins outs trivial⟩
  -- the decoration
  obtain ⟨q, hq, hqf, hqc, hqe⟩ := exists_chainFn (g := layerName first) (by rw [(kChains_layer hf).1]; simp)
  rw [(kChains_layer hf).1] at hqc
  rw [(kChains_layer hf).2] at hqe
  have hqfn : q.fn = fnL := Option.some.inj (((vkChainFns_spec q hq).1.symm.trans (by rw [hqf, hfL])))
  set S : ℕ → KeccakState := fun k ↦ if k = 0 then D.S else D.S1 first with hSd
  set base : V → KeccakState := fun v ↦ if v = (layerVs first).headD default then D.layerOut first else zeroState
    with hbase
  have hspd := chainsSp_spOf (σ := σ) (S := S) hnd base
  set sp := spOf (chainsSpL σ S 0 [chain0 first, chain1 first]) base with hspdef
  have hkn : KNode coreProgram guestTk q.f σ sp [] := by
    refine KNode.of_chainFn hq (hqf ▸ layer_notFree hf) (by rw [hqc, hqfn, hbL]; simpa using hspn)
      (by rw [hqc, hqf]; exact hkeep) (by rw [hqc, hqf]; exact htok) ?_ ?_ (by rw [hqc]; exact hcd)
      (by rw [hqc]; exact hspd)
    · rw [hqe, hqf]
      intro a ha v hv
      split at ha
      · simp only [List.mem_singleton] at ha
        subst ha
        simp only [atomUses, atomTmps, List.append_nil, List.mem_singleton] at hv
        subst hv
        exact ⟨htk2, not_temps_of_param coreProgram_fresh hfL (by rw [hpL]; simp)⟩
      · simp at ha
    · rw [hqe]
      intro _ a ha
      split at ha
      · rename_i h1
        simp only [List.mem_singleton] at ha
        subst ha
        exact hx h1
      · simp at ha
  rw [hqf] at hkn
  have hc0 := hspd 0 (by simp)
  have hc1 := hspd 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hc0 hc1
  have hS0 : S 0 = D.S := by simp [hSd]
  have hS1 : S 1 = D.S1 first := by simp [hSd]
  have hs0 : sp (.n 0) = D.S := by
    obtain ⟨p, hp, hpt⟩ := Option.map_eq_some_iff.mp h0tok
    rw [← hpt, ← hS0]; exact hc0.1 p hp
  have hsr : sp (.n (layOff first + 677)) = D.S1 first := by
    obtain ⟨p, hp, hpt⟩ := Option.map_eq_some_iff.mp h1tok
    rw [← hpt, ← hS1]; exact hc1.1 p hp
  have hsst : sp (.n (layOff first + 418)) = D.packSt first 0 := by
    obtain ⟨p, hp, hpt⟩ := Option.map_eq_some_iff.mp h0last
    have hne : chain0 first ≠ [] := fun h ↦ by simp [h] at hp
    have hl0 : (chain0 first).getLast hne = p := Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hp)
    have h := chainSp_last (ps := (chain0 first).dropLast) (p := (chain0 first).getLast hne)
      (by rw [List.dropLast_append_getLast]; exact hc0.2)
    rw [List.dropLast_append_getLast, hp0, hS0, LayerData.chainLast_ps0, hl0, hpt] at h
    rw [h, LayerData.packSt_zero]
  have hslast : sp (((chain1 first).map PermSpec.t').getLastD default) = D.layerOut first := by
    have hne := h1ne
    have h := chainSp_last (ps := (chain1 first).dropLast) (p := (chain1 first).getLast hne)
      (by rw [List.dropLast_append_getLast]; exact hc1.2)
    rw [List.dropLast_append_getLast, hp1, hS1] at h
    rw [List.getLastD_eq_getLast?, List.getLast?_map, List.getLast?_eq_some_getLast hne]
    exact h
  have hsret : sp ((layerVs first).headD default) = D.layerOut first := by
    rw [hspdef, spOf_base (by rw [chainsSpL_keys]; exact hret)]
    simp [hbase]
  -- the records' cells it stores and reads
  have hvs : vs = layerVs first := by
    have hwf := walk_flat σ (layerVs first) (layerPre first) hflat (layerPre_disp hf σ)
    rw [← layerT_pre, hw, Out.ret.injEq] at hwf
    exact hwf.2
  have hlast : σ (.n (layOff first + 676)) = rec * gen ^ (D.y / 8 + D.y % 8) := by
    rw [e676, e664, h5, h6, mul_assoc, ← pow_add]
  have hend : D.packSt first (D.recK (D.y / 8 + D.y % 8)) = D.S1 first := by
    rw [LayerData.recK_end, LayerData.packSt_y hpm]
  have hk0 : D.recK 0 = 0 := by unfold LayerData.recK; simp
  refine ⟨L, fun q hq ↦ ?_, fun H hH ↦ ?_, LayerData.recCells_agree hrec0 (by omega)⟩
  · -- each record's cell is accessed: record 0 by the node, the others by the loops
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi' := List.mem_range.mp hi
    show ∃ b, (b, rec.limb 0 * addressOfIndex i) ∈ _
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have hst : (Bridge.spine fnL.body).contains (.load (.n (layOff first + 418)) (.n (layOff first + 658)) 0) =
          true := by
        rw [hbL]; exact List.all_eq_true.mp hat _ (by simp [layerAtoms])
      exact mem_accs_of_spine hv hfL hst htkst
    · rw [hcalls] at hkv hK hl
      simp only [layerCalls, List.map_cons, List.map_nil, List.length_cons, List.length_nil] at hkv hK hl
      obtain _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, ks'⟩⟩⟩ := ks
      · exact hkv.elim
      · exact hkv.2.2.elim
      · obtain _ | ⟨T1, _ | ⟨T2, Ts'⟩⟩ := Ts
        · simp at hl
        · simp at hl
        obtain ⟨hn1, hv1, hn2, hv2, -⟩ := hkv
        obtain ⟨hK1, hK2, -⟩ := hK
        have hT1 := hT T1 (by simp)
        have hT2 := hT T2 (by simp)
        subst hT1 hT2
        have hsub : ∀ k ∈ [k1, k2], ∀ A, (∃ b, (b, A) ∈ k.accs coreProgram guestTk) →
            ∃ b, (b, A) ∈ (Memory.Tree.node (layerName first) σ bufs [k1, k2]).accs coreProgram guestTk := by
          intro k hk A ⟨b, hb⟩
          obtain ⟨L1, L2, e⟩ := accs_sub (P := coreProgram) (tk := guestTk) (Tree.Sub.kid hk .refl) hv
          exact ⟨b, by rw [e]; exact List.mem_append_left _ (List.mem_append_right _ hb)⟩
        rcases Nat.lt_or_ge (D.y / 8) i with hlt | hle
        · -- a one-round loop's record
          have htk : decide (σ (.n (layOff first + 674)) ≠ 0) = true := by
            rw [e674, e673, h6]; exact decide_eq_true (one_add_gen_pow_ne (by omega) (by omega))
          simp only [Main.mkCall, htk, ↓reduceIte, List.map_cons, List.map_nil] at hv2 hK2
          obtain ⟨fnR, hfR, -, hpR⟩ := find_packRem hf
          have hval := val2_of_valid (t := k2) hn2 hfR hpR hv2
          obtain ⟨-, -, hR⟩ := hK2 trivial
          obtain ⟨-, hacc, -⟩ := hR hn2
          obtain ⟨b, hb⟩ := hacc (i - D.y / 8 - 1) (by omega)
          rw [hval, e664, h5, addr_mul_gen_pow, show D.y / 8 + (i - D.y / 8 - 1 + 1) = i by omega] at hb
          exact hsub k2 (by simp) _ ⟨b, hb⟩
        · -- an eight-round loop's record
          have htk : decide (σ (.n (layOff first + 662)) ≠ 0) = true := by
            rw [e662, e661, h5]; exact decide_eq_true (one_add_gen_pow_ne (by omega) (by omega))
          simp only [Main.mkCall, htk, ↓reduceIte, List.map_cons, List.map_nil] at hv1 hK1
          obtain ⟨fnP, hfP, -, hpP⟩ := find_pack8 hf
          have hval := val2_of_valid (t := k1) hn1 hfP hpP hv1
          obtain ⟨-, hP, -⟩ := hK1 trivial
          obtain ⟨-, hacc, -⟩ := hP hn1
          obtain ⟨b, hb⟩ := hacc (i - 1) (by omega)
          rw [hval, show i - 1 + 1 = i by omega] at hb
          exact hsub k1 (by simp) _ ⟨b, hb⟩
      · exact hkv.2.2.2.2.elim
  · obtain ⟨ds, hds⟩ := hkids H hH
    refine ⟨.node sp [] ds, fun ins outs ⟨hi, ho⟩ ↦ ?_⟩
    rw [Tree.KSpec]
    refine ⟨hkn, fnL, es, vs, hfL, by rw [hbL]; exact hw, fun i p hip ht ↦ ?_, fun i p hip ht ↦ ?_,
      fun x y hx ht ↦ ?_, fun x p off hx ht ↦ ?_, hds sp⟩
    · rw [hpL] at hip
      rw [List.getElem?_map] at hip
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hip
      obtain ⟨hlt, hjeq⟩ := List.getElem?_eq_some_iff.mp hj
      rw [List.getElem_range] at hjeq
      subst hjeq
      rw [List.length_range] at hlt
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [hs0, hi]
      · rw [hpar i (List.mem_range.mpr hlt) (by omega)] at ht
        cases ht
    · rw [hvs] at hip
      simp only [layerVs] at hip
      match i, hip with
      | 0, hip =>
        cases Option.some.inj hip
        exact hsret.trans ho.symm
      | 1, hip =>
        cases Option.some.inj hip
        have h1 : guestTk (layerName first) (.n (topV (weightEnd first (layOff first)) + 308)) = false := hr1
        rw [h1] at ht
        cases ht
      | _ + 2, hip => simp at hip
    · have := mem_tokCopies hw hx ht
      rw [hcp, List.mem_singleton, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rw [hsret, hslast]
    · have := mem_tokLoads hw hx ht
      rw [hld] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
      rcases this with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · subst e2 e3
        rw [e1, hsst, ← hrec]
        have := hH _ (hLmem 0 (by omega))
        rw [hk0] at this
        rw [show rec.limb 0 * addressOfIndex 0 = rec.limb 0 * addressOfIndex 0 from rfl, this]
      · subst e2 e3
        rw [e1, hsr, hlast, addr_mul_gen_pow, Nat.add_zero, hH _ (hLmem _ le_rfl), hend]

/-! ## The layer's token accesses -/

/-- The layer's body is a flat run whose token accesses are: the store of record `0`, its two loops', the read of
its last record. -/
theorem layer_sItems {first : ℕ} (hf : first < 2) :
    (layerPre first).all sFlat = true ∧
      sItems (guestTk (layerName first)) (((List.range 12).map V.n).filter (guestTk (layerName first)))
        (layerPre first) = [.ld true (.n (layOff first + 418)) (.n (layOff first + 658)) 0, .kid, .kid,
          .ld false (.n (layOff first + 677)) (.n (layOff first + 676)) 0] := by
  interval_cases first <;> decide +kernel

/-- A loop's accesses over the records from `rec·g^b`: the records from `rec`, from record `b`. -/
theorem rndAccs_gen_pow (rec : E) (b j m : ℕ) :
    rndAccs (fun i ↦ (rec * gen ^ b).limb 0 * addressOfIndex i) j m =
      rndAccs (fun i ↦ rec.limb 0 * addressOfIndex i) (b + j) m := by
  rw [← rndAccs_shift (fun i ↦ rec.limb 0 * addressOfIndex i) b m j]
  exact congrArg (fun a ↦ rndAccs a j m) (funext fun i ↦ addr_mul_gen_pow rec b i)

/-- **The layer's accesses**: it stores record `0`, its loops read each record from `0` and store the next, it reads
record `⌊y/8⌋ + y%8`: the chain of its records from its record pointer. -/
theorem layer_accs {D : LayerData} {first : ℕ} (hf : first < 2) (hy : D.y < 32)
    {σ : Val} {bufs : List ℕ} {ks : List Tree} {rd : Reader} {args rets : List E}
    (hv : (Memory.Tree.node (layerName first) σ bufs ks).Valid coreProgram rd args rets)
    (h5 : σ (.n 5) = gen ^ (D.y / 8)) (h6 : σ (.n 6) = gen ^ (D.y % 8))
    {Ts : List (Tree → Prop)} {es : List Memory.Ev} {vs : List V} (hw : walk σ (layerT first) = .ret es vs)
    (hT : ∀ T ∈ Ts, T = LoopsKS D first rd) (hl : (calls es).length ≤ Ts.length) (hK : KidsT (calls es) Ts ks) :
    (Memory.Tree.node (layerName first) σ bufs ks).accs coreProgram guestTk =
      chainAccs (fun i ↦ (σ (.n (layOff first + 658))).limb 0 * addressOfIndex i) (D.y / 8 + D.y % 8) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hat, -, -, -, -, -, -⟩ := layer_kernel hf
  obtain ⟨fnL, hfL, hbL, hpL⟩ := layer_fn hf
  obtain ⟨hflat, -, -, -, -, -⟩ := layerPre_kernel hf
  obtain ⟨hsf, hsi⟩ := layer_sItems hf
  obtain ⟨fn', hf', -, es', vs', hw', -, hes, hkv⟩ := id hv
  rw [hfL, Option.some.injEq] at hf'
  subst hf'
  rw [hbL, hw, Out.ret.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  have hA : ∀ a ∈ layerAtoms first, a.Holds rd σ := fun a ha ↦
    hes (.atom a) (Bridge.spine_on_path _ hw a (List.contains_iff_mem.mp (List.all_eq_true.mp hat a ha)))
  have e664 : σ (.n (layOff first + 664)) = σ (.n (layOff first + 658)) * σ (.n 5) :=
    hA (.mul (.n (layOff first + 664)) (.n (layOff first + 658)) (.n 5)) (by simp [layerAtoms])
  have e676 : σ (.n (layOff first + 676)) = σ (.n (layOff first + 664)) * σ (.n 6) :=
    hA (.mul (.n (layOff first + 676)) (.n (layOff first + 664)) (.n 6)) (by simp [layerAtoms])
  have e661 : σ (.n (layOff first + 661)) = word 1 0 :=
    hA (.const (.n (layOff first + 661)) (word 1 0)) (by simp [layerAtoms])
  have e662 : σ (.n (layOff first + 662)) = σ (.n (layOff first + 661)) + σ (.n 5) :=
    hA (.add (.n (layOff first + 662)) (.n (layOff first + 661)) (.n 5)) (by simp [layerAtoms])
  have e673 : σ (.n (layOff first + 673)) = word 1 0 :=
    hA (.const (.n (layOff first + 673)) (word 1 0)) (by simp [layerAtoms])
  have e674 : σ (.n (layOff first + 674)) = σ (.n (layOff first + 673)) + σ (.n 6) :=
    hA (.add (.n (layOff first + 674)) (.n (layOff first + 673)) (.n 6)) (by simp [layerAtoms])
  set rec := σ (.n (layOff first + 658)) with hrec
  have hwf := walk_flat σ (layerVs first) (layerPre first) hflat (layerPre_disp hf σ)
  rw [← layerT_pre, hw, Out.ret.injEq] at hwf
  have hcalls : calls es = (layerCalls first).map (Main.mkCall σ) := by
    rw [hwf.1, (flat_parts σ _ hflat).2.2.2.1, layerPre_callSF hf σ]
  rw [accs_node hfL (by rw [hbL]; exact hw), hwf.1, hpL, evAccs_flat _ _ _ hsf, hsi]
  rw [hcalls] at hkv hK hl
  simp only [layerCalls, List.map_cons, List.map_nil, List.length_cons, List.length_nil] at hkv hK hl
  obtain _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, ks'⟩⟩⟩ := ks
  · exact hkv.elim
  · exact hkv.2.2.elim
  · obtain _ | ⟨T1, _ | ⟨T2, Ts'⟩⟩ := Ts
    · simp at hl
    · simp at hl
    obtain ⟨hn1, hv1, hn2, hv2, -⟩ := hkv
    obtain ⟨hK1, hK2, -⟩ := hK
    have hT1 := hT T1 (by simp)
    have hT2 := hT T2 (by simp)
    subst hT1 hT2
    -- the eight-round loop's accesses
    have hk1 : k1.accs coreProgram guestTk = rndAccs (fun i ↦ rec.limb 0 * addressOfIndex i) 0 (D.y / 8) := by
      by_cases h0 : D.y / 8 = 0
      · have htk : decide (σ (.n (layOff first + 662)) ≠ 0) = false := by
          rw [e662, e661, h5, h0, pow_zero, word_one]
          exact decide_eq_false (not_not.mpr (e_add_self 1))
        simp only [Main.mkCall, htk, Bool.false_eq_true, ↓reduceIte] at hv1
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hv1
        rw [accs_phantom, h0]
        rfl
      · have htk : decide (σ (.n (layOff first + 662)) ≠ 0) = true := by
          rw [e662, e661, h5]; exact decide_eq_true (one_add_gen_pow_ne (by omega) (by omega))
        simp only [Main.mkCall, htk, ↓reduceIte, List.map_cons, List.map_nil] at hv1 hK1
        obtain ⟨fnP, hfP, -, hpP⟩ := find_pack8 hf
        have hval := val2_of_valid (t := k1) hn1 hfP hpP hv1
        obtain ⟨-, hP, -⟩ := hK1 trivial
        obtain ⟨-, -, hacc⟩ := hP hn1
        rw [hacc, hval]
    -- the one-round loop's accesses
    have hk2 : k2.accs coreProgram guestTk =
        rndAccs (fun i ↦ rec.limb 0 * addressOfIndex i) (D.y / 8) (D.y % 8) := by
      by_cases h0 : D.y % 8 = 0
      · have htk : decide (σ (.n (layOff first + 674)) ≠ 0) = false := by
          rw [e674, e673, h6, h0, pow_zero, word_one]
          exact decide_eq_false (not_not.mpr (e_add_self 1))
        simp only [Main.mkCall, htk, Bool.false_eq_true, ↓reduceIte] at hv2
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hv2
        rw [accs_phantom, h0]
        rfl
      · have htk : decide (σ (.n (layOff first + 674)) ≠ 0) = true := by
          rw [e674, e673, h6]; exact decide_eq_true (one_add_gen_pow_ne (by omega) (by omega))
        simp only [Main.mkCall, htk, ↓reduceIte, List.map_cons, List.map_nil] at hv2 hK2
        obtain ⟨fnR, hfR, -, hpR⟩ := find_packRem hf
        have hval := val2_of_valid (t := k2) hn2 hfR hpR hv2
        obtain ⟨-, -, hR⟩ := hK2 trivial
        obtain ⟨-, -, hacc⟩ := hR hn2
        rw [hacc, hval, e664, h5, rndAccs_gen_pow, Nat.add_zero]
    have happ := rndAccs_append (fun i ↦ rec.limb 0 * addressOfIndex i) (D.y / 8) (D.y % 8) 0
    rw [Nat.zero_add] at happ
    rw [accsKids_cons, accsKids_cons, Tree.accsKids]
    simp only [realize, ldAddr, hk1, hk2]
    rw [e676, e664, h5, h6, mul_assoc, ← pow_add, addr_mul_gen_pow, Nat.add_zero, chainAccs, ← List.append_assoc,
      happ]
    rfl
  · exact hkv.2.2.2.2.elim

/-- **The layer owns its accesses**: its records' chain, at distinct cells of its records' `HeapBuf`, its record
pointer nonzero. -/
theorem layer_tokOwn {D : LayerData} {first : ℕ} (hf : first < 2) (hy : D.y < 32)
    {σ : Val} {bufs : List ℕ} {ks : List Tree} {rd : Reader} {args rets : List E}
    (hv : (Memory.Tree.node (layerName first) σ bufs ks).Valid coreProgram rd args rets)
    (hb : bufs = allocs σ ((Memory.Tree.node (layerName first) σ bufs ks).events coreProgram))
    (hrec0 : (σ (.n (layOff first + 658))).limb 0 ≠ 0)
    (hacc : (Memory.Tree.node (layerName first) σ bufs ks).accs coreProgram guestTk =
      chainAccs (fun i ↦ (σ (.n (layOff first + 658))).limb 0 * addressOfIndex i) (D.y / 8 + D.y % 8)) :
    (Memory.Tree.node (layerName first) σ bufs ks).TokOwn coreProgram guestTk := by
  have hinj : ∀ i ≤ D.y / 8 + D.y % 8, ∀ i' ≤ D.y / 8 + D.y % 8,
      (σ (.n (layOff first + 658))).limb 0 * addressOfIndex i =
        (σ (.n (layOff first + 658))).limb 0 * addressOfIndex i' → i = i' :=
    fun i hi i' hi' e ↦ idx_eq_of_addr hrec0 (by omega) (by omega) e
  refine ⟨fun x hx ↦ ?_, hacc ▸ (chainAccs_ok hinj).1, hacc ▸ (chainAccs_ok hinj).2⟩
  rw [hacc] at hx
  obtain ⟨i, hi, e⟩ := chainAccs_addr hx
  rw [e, bufAddrs_node]
  left
  obtain ⟨fnL, hfL, hbL, -⟩ := layer_fn hf
  obtain ⟨hflat, -, hsz, -, -, -⟩ := layerPre_kernel hf
  obtain ⟨fn', hf', -, es, vs, hw, -⟩ := hv
  rw [hfL, Option.some.injEq] at hf'
  subst hf'
  have hwf := walk_flat σ (layerVs first) (layerPre first) hflat (layerPre_disp hf σ)
  rw [← layerT_pre, ← hbL, hw, Out.ret.injEq] at hwf
  obtain ⟨hal1, hal2, -⟩ := flat_parts σ _ hflat
  refine ⟨(.n (layOff first + 658), 33), ?_, i, by omega, rfl⟩
  rw [Memory.events_node hfL hw] at hb
  rw [Memory.events_node hfL hw, hb, hwf.1, hal1, hal2, hsz]
  simp

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- `CompleteAtFBT.monoTB` with the trees' validity. -/
theorem CompleteAtFBT.monoTV {k : ℕ} {f : FnId} {Lin : ℕ → Main.Layout} {args : List E}
    {Out : ℕ → List E → Main.Layout → Prop} {T T' : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtFBT fs cert k f Lin args Out T B)
    (hT : ∀ rd t rets, t.Valid coreProgram rd args rets → T rd t → T' rd t) :
    CompleteAtFBT fs cert k f Lin args Out T' B :=
  fun fp ↦ let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
    ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm ↦
      let ⟨t, ht, hTt⟩ := hr rd hl hm
      ⟨t, ht, hT rd t rets ht.2.1 hTt⟩⟩

/-- **The layer complete and placed within `layerWords`** (`layer_completeAtFBK`), by a tree of `exKT` decorated
over every heap holding the Spec's states at its records' token cells, from `D.S` at its token parameter to
`layerOut` at its returned token. -/
theorem layer_completeAtFBKS {first : ℕ} (hf : first < 2) {κ : ℕ} (hκ : 11 ≤ κ) (D : LayerData)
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
        t.TokOwn coreProgram guestTk)
      (layerWords fs first D.y KP KR) := by
  obtain ⟨fn, hfind, hbody, hparams⟩ := layer_fn hf
  obtain ⟨hflat, haddrs, -, -, -, -⟩ := layerPre_kernel hf
  have hgl : ((powCell (D.nonceSt first)).limb 0).lane.toNat % 2 ^ 3 = 0 := by
    have := (grindOk_iff (by rw [sGrindBits_eq]; decide) _).mp hg
    rwa [sGrindBits_eq] at this
  set Q : Reader → Val → Prop := fun _ σ ↦ KD (layerName first) σ ∧
    (ChainsData σ (fun k ↦ if k = 0 then D.S else D.S1 first) [chain0 first, chain1 first] ∧
      (chain0 first).map (PermSpec.pend σ) = msgChunks (D.ps0 first) ∧
      (chain1 first).map (PermSpec.pend σ) = D.ps1 ∧ (first = 1 → σ (.n 2) = word 0 dsObserve)) with hQ
  refine CompleteAtFBT.monoP (CompleteAtFBT.monoTB (completeAt_flatOutFBEQk (fs := fs) (cert := cert) hfind
    (layer_loop hf) κ _ _ (fun _ ↦ [t', ptr bcur * gen ^ D.xs.length]) _ (hbody.trans (layerT_pre first)) hflat
    haddrs (layerPre_noLoadIte hf) (layerSizes D) (fun _ ↦ layerOwn D first (ptr bcur))
    (fun _ ↦ layerOwn_fit hD.pack_len hD.local_len _) (fun _ ↦ ⟨rfl, rfl⟩)
    (fun fp ↦ layerKids D first CL bcur bout tbE (fp + fs (layerName first)))
    (layerKidBd fs first D.y KP KR)
    (fs (packLoopName first) + D.y / 8 * KP + (fs (remLoopName first) + D.y % 8 * KR))
    (Tk := LoopsKS D first) (fun _ _ h ↦ h.1.1) Q
    (fun fp ↦ layerKids_completeKS hf D hD CL hCL bcur bout tbE _ hP hR)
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
    obtain ⟨σ, h1, h2, h3, h4, h5, h6, h7, h8, hG, hV⟩ := layer_oblW hf hκ D CL bcur bout tbE (fs0 := fs0)
      (p0 := p0) (p1 := p1) (st := st) hD hCL _ outs hout rd hlow hB hLin
      (layerOrcK D first t' (fp + fs (layerName first))) (layerOrcK_ok hf hD t' _) hgl
    have e1 : σ (.n 1) = p0 := by
      have := congrArg (fun l ↦ l.getD 1 0) h1
      simpa using this
    have e2 : σ (.n 2) = p1 := by
      have := congrArg (fun l ↦ l.getD 2 0) h1
      simpa using this
    exact ⟨σ, by rw [List.map_map] at h1 ⊢; exact h1, h2, h3, h4, h5, h6, h7, h8,
      layer_kd hf hD hw0 hG hV e1 e2, layer_cd hf hD hw0 hG hV e1 e2⟩
  · simp only [layerSizes, layerWords, List.sum_cons, List.sum_nil]; omega
  · intro rd fp t rets _ _ hv hbo hpl _ _ ⟨hex, σ, bufs, ks, es, vs, ht, hw, ⟨hkd, hcd, hp0, hp1, hx⟩, Ts, hTs, hl, hK⟩
    subst ht
    have hpm := hD.pack_len
    have hy := hD.y_lt
    have hpv := hv
    obtain ⟨fn', hf', hpar, -⟩ := hpv
    rw [hfind, Option.some.injEq] at hf'
    subst hf'
    rw [hparams] at hpar
    have h5 : σ (.n 5) = gen ^ (D.y / 8) := by
      have := congrArg (fun l ↦ l.getD 5 0) hpar
      simpa using this
    have h6 : σ (.n 6) = gen ^ (D.y % 8) := by
      have := congrArg (fun l ↦ l.getD 6 0) hpar
      simpa using this
    rw [hbody] at hw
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
      layer_kspec hf hpm (by omega) hv h5 h6 hrec0 hcd hp0 hp1 hx hw hTs hl hK,
      layer_tokOwn hf hy hv (by rw [Tree.BufsOk] at hbo; exact hbo.1) hrec0 (layer_accs hf hy hv h5 h6 hw hTs hl hK)⟩
    obtain ⟨fn2, hf2, -, es2, vs2, hw2, -, -, hkv⟩ := hv
    rw [hfind, Option.some.injEq] at hf2
    subst hf2
    rw [hbody, hw, Out.ret.injEq] at hw2
    obtain ⟨rfl, rfl⟩ := hw2
    exact everyKids_of_kidsT_ex _ Ts ks hl hkv hK fun T hT k _ _ hTk _ ↦ by
      rw [hTs T hT] at hTk
      exact hTk.1.2

end
end LeanVM.Guest.B1.VerifySub
