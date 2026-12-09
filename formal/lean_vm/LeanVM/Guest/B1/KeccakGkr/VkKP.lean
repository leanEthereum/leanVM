/-
  LeanVM.Guest.B1.KeccakGkr.VkKP

  `verify_keccak` complete by trees that also read, but by their token loads, only in its caller's words or off their
  token cells.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkKS
public import LeanVM.Guest.B1.KeccakGkr.VkPlainLoop
public import LeanVM.Guest.B1.KeccakGkr.VkPlainK
public import LeanVM.Guest.B1.KeccakGkr.LayerPlainK
public import LeanVM.Guest.Memory.RetokPlainOwnerWin
public import LeanVM.Guest.Memory.RetokPlainData
public import LeanVM.Guest.CoreMode.Fam.RefPlain
import LeanVM.Guest.B1.Main.PlainKids
public import LeanVM.Guest.Memory.GuestHints
import LeanVM.Guest.B1.Common.KSlot
import LeanVM.Guest.B1.Common.PlainKid
import LeanVM.Guest.B1.KeccakGkr.VkBody
import LeanVM.Guest.B1.KeccakGkr.VkPHead
import LeanVM.Guest.B1.KeccakGkr.VkPSlices
import LeanVM.Guest.B1.KeccakGkr.VkObl
import LeanVM.Guest.B1.KeccakGkr.VkPOpen
import LeanVM.Guest.B1.KeccakGkr.VkPSteps
import LeanVM.Guest.B1.KeccakGkr.VkPFin
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Bridge.Pair
import Mathlib.Tactic.IntervalCases

/-!
# `verify_keccak`'s plain reads

The callees' trees read where `vkTX` says: a layer in the caller's words, in the claims' records and the opening's
records off their tokens (`VkOwnI`), or past the previous layer's out pointers (`OutCells`), its own out pointers in
memory (`LayerData.OutOff`, from `layer_completeAtFBKP`'s trees' `LayerData.LayP`); the opening's loop in the
caller's words, the records off their tokens or the last layer's point (`lp0Reg`); the plain rounds in the caller's
words (`CompleteAtDTBR.andPlain`). `vk_node_plainIn`: then the node reads only in the caller's words or off its
token cells (`plainIn_owner_winA`), its own loads by their pointers (`vk_ldsOk`). `verify_keccak_completeAtBKP_of`:
`verify_keccak_completeAtBKT_of` with that conjunct.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.EndExec LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-! ## Generic facts -/

/-- A word below the sum of a node's `HeapBuf` sizes is its own data. -/
theorem ownData_heap {cert : FnId → V → ℕ} {fp : ℕ} {f : FnId} {es : List Memory.Ev} :
    ∀ (bufs : List ℕ) (b c : ℕ), c < bufs.sum → ownData cert fp b f bufs es (b + c)
  | [], _, _, h => by simp at h
  | s :: ss, b, c, h => by
    by_cases hc : c < s
    · exact Or.inl ⟨(s, b), by simp [bases], by simp only; omega, by simp only; omega⟩
    · rw [show b + c = b + s + (c - s) by omega]
      rcases ownData_heap ss (b + s) (c - s) (by simp at h; omega) with ⟨q, hq, h1, h2⟩ | h'
      · exact Or.inl ⟨q, by simp only [bases, List.zip_cons_cons, List.mem_cons]; exact Or.inr hq, h1, h2⟩
      · exact Or.inr h'

theorem ptr_inj {a b : ℕ} (h : ptr a = ptr b) : addressOfIndex a = addressOfIndex b := by
  have := congrArg (fun x : E => x.limb 0 * addressOfIndex 0) h
  simpa only [Main.addr_ofK, Nat.add_zero] using this

/-- The words past a layer's out pointer `w` that are its data off its token stores. -/
def OutW (y w t : ℕ) : Prop := (w = 2 ∧ t < y) ∨ (w = 3 ∧ t < 32) ∨ (w = 4 ∧ t < 11) ∨ (w = 5 ∧ t < 7)

/-- **A word read past a pointer the out record at `bout` holds** is the layer's data off its token stores. -/
theorem LayerData.OutOff.read {D : LayerData} {bout : ℕ} {rd : Reader} {t : Tree} (hO : D.OutOff bout rd t)
    {w : ℕ} {x : E} (hr : rd.read ((ptr bout).limb 0 * addressOfIndex w) = some x) {off : ℕ} (hw : OutW D.y w off) :
    ∃ i, x.limb 0 * addressOfIndex off = addressOfIndex i ∧ t.DataAddrs coreProgram (addressOfIndex i) ∧
      (true, addressOfIndex i) ∉ t.accs coreProgram guestTk := by
  obtain ⟨b, h2, h3, h4, h5, hd⟩ := hO
  rcases hw with ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩
  · obtain rfl := Option.some.inj (hr.symm.trans h2)
    exact ⟨b + off, Main.addr_ofK _ _, hd off (Or.inl ho)⟩
  · obtain rfl := Option.some.inj (hr.symm.trans h3)
    refine ⟨b + (D.y + 44 + off), by rw [Main.addr_ofK]; congr 1; omega, hd _ (Or.inr ⟨by omega, by omega⟩)⟩
  · obtain rfl := Option.some.inj (hr.symm.trans h4)
    refine ⟨b + (D.y + 33 + off), by rw [Main.addr_ofK]; congr 1; omega, hd _ (Or.inr ⟨by omega, by omega⟩)⟩
  · obtain rfl := Option.some.inj (hr.symm.trans h5)
    refine ⟨b + (D.y + 69 + off), by rw [Main.addr_ofK]; congr 1; omega, hd _ (Or.inr ⟨by omega, by omega⟩)⟩

/-- **Words past the pointers a claim record at `B` holds**, within `OutW`. -/
def OutCells (rd : Reader) (B y : ℕ) (i : ℕ) : Prop :=
  ∃ w b t, rd.read ((ptr B).limb 0 * addressOfIndex w) = some (ptr b) ∧ i = b + t ∧ OutW y w t

theorem LayerData.OutOff.cells {D : LayerData} {bout : ℕ} {rd : Reader} {t : Tree} (hO : D.OutOff bout rd t)
    {i : ℕ} (hi : OutCells rd bout D.y i) :
    t.DataAddrs coreProgram (addressOfIndex i) ∧ (true, addressOfIndex i) ∉ t.accs coreProgram guestTk := by
  obtain ⟨w, b, t', hr, rfl, hw⟩ := hi
  obtain ⟨j, hj, hd⟩ := hO.read hr hw
  rw [Main.addr_ofK] at hj
  rw [hj]; exact hd

/-! ## The callees' reads -/

namespace VkData

variable {D : VkData}

/-- **Words of `verify_keccak`'s own buffers but the opening's records' tokens**, from `OB`. -/
def VkOwnI (D : VkData) (OB i : ℕ) : Prop :=
  ∃ c, i = OB + c ∧ c < 5 * (D.τ - 3) + 318 ∧ (c < 5 * (D.τ - 3) → c % 5 ≠ 0)

/-- **Where callee `i` reads besides its predicate `vkTk`**: a layer in the caller's words, `verify_keccak`'s
buffers off the records' tokens or past the previous layer's out pointers, its out pointers in memory; the opening's
loop in the caller's words, the buffers off the records' tokens or the last layer's point; the plain rounds in the
caller's words. -/
noncomputable def vkTX (D : VkData) (curE rhoE wtsE zvE slE tbE OB : ℕ) (i : ℕ) : Reader → Tree → Prop :=
  if i < 12 then fun rd t ↦ (D.layer i).OutOff (OB + 5 * (D.τ - 3) + 22 * (i + 1)) rd t ∧
    t.PlainIn coreProgram guestTk (fun j ↦ RegionL (D.lin curE rhoE wtsE zvE slE tbE) j ∨ D.VkOwnI OB j ∨
      (0 < i ∧ OutCells rd (OB + 5 * (D.τ - 3) + 22 * i) (D.τ - 3) j))
  else if i = 13 then fun _ t ↦ ∃ LB, t.val (.n 5) = ptr LB ∧
    t.PlainIn coreProgram guestTk (fun j ↦ RegionL (D.lin curE rhoE wtsE zvE slE tbE) j ∨ D.VkOwnI OB j ∨
      ∃ jj < D.τ - 4, j = LB + jj)
  else fun _ t ↦ t.PlainIn coreProgram guestTk (RegionL (D.lin curE rhoE wtsE zvE slE tbE))

/-- Callee `i`'s predicate: `vkTk` and `vkTX`. -/
noncomputable def vkTP (D : VkData) (curE rhoE wtsE zvE slE tbE OB : ℕ) (i : ℕ) : Reader → Tree → Prop :=
  fun rd t ↦ D.vkTk OB i rd t ∧ D.vkTX curE rhoE wtsE zvE slE tbE OB i rd t

/-- The callees' predicates, in call order. -/
noncomputable def vkTsP (D : VkData) (curE rhoE wtsE zvE slE tbE OB : ℕ) : List (Reader → Tree → Prop) :=
  (List.range 15).map (D.vkTP curE rhoE wtsE zvE slE tbE OB)

theorem kidsT_fst {A B : ℕ → Tree → Prop} : ∀ (l : List ℕ) {cs : List Call} {ks : List Tree},
    KidsT cs (l.map fun i t ↦ A i t ∧ B i t) ks → KidsT cs (l.map A) ks
  | [], _, _, _ => by cases ‹List Call› <;> trivial
  | _ :: _, [], _, _ => trivial
  | _ :: _, _ :: _, [], _ => trivial
  | _ :: l, _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨fun ht ↦ (h1 ht).1, kidsT_fst l h2⟩

/-- **Layer `i`'s words**, its claim record's pointers in memory: in the caller's words, the claims' records, or past
the previous layer's out pointers. -/
theorem layLin_reg (h : D.Ok) {i : ℕ} (hi : i < 12) (fs : FnId → ℕ) {OB curE rhoE wtsE zvE slE tbE pp : ℕ}
    {rd : Reader} (hAt : (D.CLk fs (OB + 5 * (D.τ - 3)) rhoE wtsE i pp).At (firstOf i) rd) {j : ℕ}
    (hj : RegionL (layerLin (D.layer i) (firstOf i) (D.CLk fs (OB + 5 * (D.τ - 3)) rhoE wtsE i pp)
      (curE + D.lcur i) (OB + 5 * (D.τ - 3) + 22 * (i + 1)) tbE 0) j) :
    RegionL (D.lin curE rhoE wtsE zvE slE tbE) j ∨ D.VkOwnI OB j ∨
      (0 < i ∧ OutCells rd (OB + 5 * (D.τ - 3) + 22 * i) (D.τ - 3) j) := by
  have hτ := h.1
  have hy := D.layer_y h hi.le
  have hok := CLk_ok h fs (OB + 5 * (D.τ - 3)) rhoE wtsE hi pp
  obtain ⟨q, hq, h1, h2⟩ := hj
  have hlin : ∀ {b : ℕ} {ws : List E}, (b, ws) ∈ D.lin curE rhoE wtsE zvE slE tbE → ∀ c, b ≤ c → c < b + ws.length →
      RegionL (D.lin curE rhoE wtsE zvE slE tbE) c := fun hb c h1 h2 ↦ ⟨_, hb, h1, h2⟩
  have hown : ∀ c, c < 5 * (D.τ - 3) + 318 → (c < 5 * (D.τ - 3) → c % 5 ≠ 0) → D.VkOwnI OB (OB + c) :=
    fun c h1 h2 ↦ ⟨c, rfl, h1, h2⟩
  simp only [layerLin, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with ((rfl | rfl) | hq) | rfl
  · -- the next claim's record
    have hl : ((D.layer i).outW (firstOf i) (ptr 0) (ptr (0 + (D.layer i).y + 44)) (ptr (0 + (D.layer i).y + 33))
        (ptr (0 + (D.layer i).y + 69))).length = 22 := by
      simp [LayerData.outW, LayerData.next, layerClaim, keccakInstanceWeights_length]
    simp only [hl] at h1 h2
    obtain ⟨c, rfl⟩ : ∃ c, j = OB + c := ⟨j - OB, by omega⟩
    exact Or.inr (Or.inl (hown c (by omega) (fun _ ↦ by omega)))
  · -- the stream
    obtain ⟨A, C, he, hA⟩ := xs_layer h hi
    refine Or.inl (hlin (b := curE) (ws := D.xs) (by simp [VkData.lin]) j (by simp only at h1; omega) ?_)
    have := congrArg List.length he
    simp only [List.length_append] at this
    simp only at h1 h2
    omega
  · -- the claim's layout
    rcases i with _ | k
    · simp only [CLk, ClaimLay.L, firstOf, ↓reduceIte, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      have hpl := hok.2.2.1
      rcases hq with rfl | rfl | rfl
      · simp only [cw0_length D h] at h1 h2
        obtain ⟨c, rfl⟩ : ∃ c, j = OB + c := ⟨j - OB, by omega⟩
        exact Or.inr (Or.inl (hown c (by omega) (fun _ ↦ by omega)))
      · have hil := inst_length h
        have hql : D.q.1.length = 1 := by simp [q, Fs.squeezeN]
        refine Or.inl (hlin (b := rhoE) (ws := D.inst ++ D.q.1) (by simp [VkData.lin]) j (by simp only at h1; omega)
          ?_)
        simp only [List.length_append, hil, hql] at h2 ⊢
        rw [hpl, hy] at h2
        omega
      · refine Or.inl (hlin (b := wtsE) (ws := D.cs ++ D.es) (by simp [VkData.lin]) j h1 ?_)
        simp only [List.length_append] at h2 ⊢
        omega
    · have hk : k < 12 := by omega
      have hf : firstOf (k + 1) = 0 := rfl
      have hAt' := hAt
      simp only [hf] at hAt'
      obtain ⟨a2, a3, a45⟩ := hAt'
      obtain ⟨a4, a5⟩ := a45 (by decide)
      simp only [CLk] at a2 a3 a4 a5
      have hcells : ∀ (w b t : ℕ), rd.read ((ptr (OB + 5 * (D.τ - 3) + 22 * (k + 1))).limb 0 * addressOfIndex w) =
          some (ptr b) → OutW (D.τ - 3) w t → j = b + t →
          RegionL (D.lin curE rhoE wtsE zvE slE tbE) j ∨ D.VkOwnI OB j ∨
            (0 < k + 1 ∧ OutCells rd (OB + 5 * (D.τ - 3) + 22 * (k + 1)) (D.τ - 3) j) :=
        fun w b t hr hw he ↦ Or.inr (Or.inr ⟨by omega, w, b, t, hr, he, hw⟩)
      have hpl := hok.2.2.1
      have hw5 := hok.2.2.2.2.2.2.2.2
      simp only [hf, show (0 : ℕ) = 1 ↔ False by decide, ↓reduceIte] at hw5
      obtain ⟨hlanes, -, -, hloc, -⟩ := hw5
      simp only [CLk] at hpl hlanes hloc
      simp only [CLk, ClaimLay.L, hf, show (0 : ℕ) = 1 ↔ False by decide, ↓reduceIte, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with (rfl | rfl | rfl) | rfl | rfl
      · simp only [outRec_length] at h1 h2
        obtain ⟨c, rfl⟩ : ∃ c, j = OB + c := ⟨j - OB, by omega⟩
        exact Or.inr (Or.inl (hown c (by omega) (fun _ ↦ by omega)))
      · simp only at h1 h2
        rw [hpl, hy] at h2
        exact hcells 2 _ (j - lb fs k pp) a2 (Or.inl ⟨rfl, by omega⟩) (by omega)
      · simp only at h1 h2
        rw [hlanes] at h2
        exact hcells 3 _ (j - (lb fs k pp + (D.τ - 3) + 44)) a3 (Or.inr (Or.inl ⟨rfl, by omega⟩)) (by omega)
      · simp only at h1 h2
        rw [hloc] at h2
        exact hcells 4 _ (j - (lb fs k pp + (D.τ - 3) + 33)) a4
          (Or.inr (Or.inr (Or.inl ⟨rfl, by simp only [keccakLocalBits] at h2; omega⟩))) (by omega)
      · simp only [flipsOf, List.length_map, List.length_range] at h1 h2
        exact hcells 5 _ (j - (lb fs k pp + (D.τ - 3) + 69)) a5 (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)))
          (by omega)
  · exact Or.inl (hlin (by simp [VkData.lin]) j h1 h2)

/-! ## The node -/

/-- **The honest valuation's pointers** the node's reads go through: `g^(τ - 4)`, the opening's records, the
segment's place, the claims' records and the equality tables, the opening's last record, the slot's point, the
slot rounds' cursor, and the first claim's point pointer in memory. -/
def VkPtrs (D : VkData) (OB curE rhoE zvE : ℕ) (rd : Reader) (σ : Val) : Prop :=
  σ (.n 12) = gen ^ (D.τ - 4) ∧ σ (.n 54) = ptr OB ∧ σ (.n 59) = ptr (rhoE + D.τ) ∧
    σ (.n 69) = ptr (OB + 5 * (D.τ - 3)) ∧ σ (.n 73) = ptr (OB + 5 * (D.τ - 3) + 286) ∧
    σ (.n 144) = ptr (OB + 5 * (D.τ - 3) + 316) ∧ σ (.n 682) = ptr OB * gen ^ (5 * (D.τ - 4)) ∧
    σ (.n 683) = ptr zvE * gen ^ D.τ ∧ σ (.n 688) = ptr (curE + D.lcur 12 + 8 + 2 * (D.τ - 4)) * gen ^ 12 ∧
    LoadHolds rd.read (ptr (OB + 5 * (D.τ - 3))) 2 (ptr (rhoE + 4))

theorem vk_ptrs (h : D.Ok) {P : VkPlace} {rd : Reader} (hm : MemL rd (D.VL P)) (hs : D.SecsOk P rd) :
    D.VkPtrs P.OB P.curE P.rhoE P.zvE rd (D.val P rd) := by
  obtain ⟨hd, fi, -, op, -, -⟩ := hs
  have hr := ClaimLay.getD_load (memL_entry hm mem_rec) (k := 2) (by rw [recW_length h]; norm_num)
  rw [recW_getD0 h (by norm_num)] at hr
  have hc := (CLk_ok h P.fs (D.recB P) P.rhoE P.wtsE (k := 0) (by norm_num) 0).2.2.2.2.2.1
  simp only [CLk] at hc
  rw [hc] at hr
  exact ⟨hd.v12, hd.v54, hd.v59, fi.v69, fi.v73, fi.v144, op.v682, op.v683,
    (v688_689 (D := D) (P := P) (rd := rd)).1.trans (orc_688 D P), hr⟩

/-- An atom event of `verify_keccak`'s path is a statement of its body. -/
theorem vk_atom_mem {σ : Val} {a : Atom} (h : Memory.Ev.atom a ∈ vkPre.flatMap (flEvs σ)) : Stmt.atom a ∈ vkPre := by
  obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp h
  have hk := List.all_eq_true.mp vkPre_kinds s hs
  cases s with
  | atom b =>
    have : Memory.Ev.atom a ∈ [Memory.Ev.atom b] := he
    simp only [List.mem_singleton, Memory.Ev.atom.injEq] at this
    exact this ▸ hs
  | call => simp [flEvs, Main.slEvs] at he
  | callIf c g args =>
    simp only [flEvs, Main.slEvs, List.mem_cons, reduceCtorEq, false_or, List.not_mem_nil, or_false] at he
    split at he <;> cases he
  | _ => simp [vkKindB] at hk

/-- **`verify_keccak`'s accesses**: its first thirteen callees', each an owner, and its records' chain. -/
theorem vk_accsE {OB : ℕ} {σ : Val} {bufs : List ℕ} {ks : List Tree} {rd : Reader} {args rets : List E}
    (hv : (Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).Valid coreProgram rd args rets)
    (h682 : σ (.n 682) = σ (.n 54) * gen ^ (5 * (D.τ - 4))) (h673 : σ (.n 673) ≠ 0) (h54 : σ (.n 54) = ptr OB)
    {es : List Memory.Ev} {vs : List V} (hw : walk σ vkT = .ret es vs)
    (hK : KidsT (calls es) ((D.vkTs OB).map fun T ↦ T rd) ks) :
    (Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).accs coreProgram guestTk =
        ((ks.take 13).map (Tree.accs coreProgram guestTk)).flatten ++
          chainAccs (fun j ↦ addressOfIndex (OB + 5 * j)) (D.τ - 4) ∧
      ∀ k ∈ ks.take 13, k ∈ ks ∧ k.TokOwn coreProgram guestTk := by
  have hwf := walk_flat σ vkVs vkPre vkPre_flat.1 (vkPre_disp σ)
  rw [← vkT_pre, hw, Out.ret.injEq] at hwf
  have hcalls : calls es = vkCalls.map (Main.mkCall σ) := vk_calls_es hw
  obtain ⟨fn', hf', -, es', vs', hw', -, -, hkv⟩ := id hv
  rw [find_vkO, Option.some.injEq] at hf'
  subst hf'
  rw [vk_body, hw, Out.ret.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  have hTs : ∀ i < 15, ((D.vkTs OB).map fun T ↦ T rd)[i]? = some (D.vkTk OB i rd) := fun i hi ↦ by
    simp [vkTs, List.getElem?_range hi]
  have hcs : ∀ i (hi : i < 15), (calls es)[i]? = some (Main.mkCall σ (vkCalls[i]'(by
      rw [vkCalls_length]; exact hi))) := fun i hi ↦ by
    rw [hcalls, List.getElem?_map, List.getElem?_eq_getElem (by rw [vkCalls_length]; exact hi)]
    rfl
  obtain ⟨k13, hk13, -, -, hT13⟩ := kids_get (calls es) _ ks 13 _ _ hkv hK (hcs 13 (by norm_num))
    (hTs 13 (by norm_num)) (by rw [vkCalls_13]; simpa [Main.mkCall] using h673)
  simp only [vkTk, show ¬ (13 < 12) by omega, show (13 : ℕ) ≠ 12 by omega, ↓reduceIte] at hT13
  obtain ⟨-, -, -, -, hacc13E⟩ := hT13
  have hlen : ks.length = 15 := by
    rw [LeanVM.Guest.Memory.kidsValid_length hkv, hcalls, List.length_map, vkCalls_length]
  obtain ⟨k14, hk14, -, -, hT14⟩ := kids_get (calls es) _ ks 14 _ _ hkv hK (hcs 14 (by norm_num))
    (hTs 14 (by norm_num)) (by rw [vkCalls_14]; rfl)
  simp only [vkTk, show ¬ (14 < 12) by omega, show (14 : ℕ) ≠ 12 by omega, show (14 : ℕ) ≠ 13 by omega,
    ↓reduceIte] at hT14
  have hkidOwn : ∀ i < 13, ∀ k, ks[i]? = some k → k.TokOwn coreProgram guestTk := by
    intro i hi k hk
    have htk : (Main.mkCall σ (vkCalls[i]'(by rw [vkCalls_length]; omega))).taken = true := by
      rcases Nat.lt_or_ge i 12 with hs | hs
      · rw [vkCalls_lay hs]; rfl
      · obtain rfl : i = 12 := by omega
        rw [vkCalls_12]; rfl
    obtain ⟨k', hk', -, -, hT'⟩ := kids_get (calls es) _ ks i _ _ hkv hK (hcs i (by omega)) (hTs i (by omega)) htk
    obtain rfl : k = k' := Option.some.inj (hk.symm.trans hk')
    rcases Nat.lt_or_ge i 12 with hs | hs
    · simp only [vkTk, hs, ↓reduceIte] at hT'
      exact hT'.2.2
    · obtain rfl : i = 12 := by omega
      simp only [vkTk, show ¬ (12 < 12) by omega, ↓reduceIte] at hT'
      exact tokOwn_of_nil hT'.2.2
  have hmem13 : ∀ k ∈ ks.take 13, k ∈ ks ∧ k.TokOwn coreProgram guestTk := fun k hk ↦ by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hk
    rw [List.getElem?_take] at hi
    split_ifs at hi with hi13
    exact ⟨List.mem_of_getElem? hi, hkidOwn i hi13 k hi⟩
  have hdrop : ks.drop 13 = [k13, k14] := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_drop]
    match i with
    | 0 => exact hk13
    | 1 => exact hk14
    | i + 2 => exact (List.getElem?_eq_none (by omega)).trans rfl
  have hks : ks.map (Tree.accs coreProgram guestTk) = (ks.take 13).map (Tree.accs coreProgram guestTk) ++
      [k13.accs coreProgram guestTk, k14.accs coreProgram guestTk] := by
    conv_lhs => rw [← List.take_append_drop 13 ks]
    simp only [List.map_append, hdrop, List.map_cons, List.map_nil]
  refine ⟨?_, hmem13⟩
  rw [accs_node find_vkO (by rw [vk_body]; exact hw), hwf.1,
    show (fn% «verify_keccak»).params = (List.range 11).map V.n from rfl, evAccs_flat _ _ _ vk_sItems.1,
    vk_sItems.2, accsKids_eq_map, hks, realize_kids σ _ _ _ 13 (by simp [hlen])]
  simp only [realize, ldAddr, hacc13E, hT14.2.2, h682, h54, Main.addr_ofK, ptr_addr, chainAccs, List.append_nil]
  rfl

/-- Callees' trees by their calls, entered. -/
theorem kid_of_calls {rd : Reader} {σ : Val} {curE rhoE wtsE zvE slE tbE OB : ℕ} {es : List Memory.Ev}
    {ks : List Tree} (hcalls : calls es = vkCalls.map (Main.mkCall σ)) (h673 : σ (.n 673) ≠ 0)
    (hkv : Tree.KidsValid coreProgram rd σ (calls es) ks)
    (hK : KidsT (calls es) ((D.vkTsP curE rhoE wtsE zvE slE tbE OB).map fun T ↦ T rd) ks) (i : ℕ) (hi : i < 15) :
    ∃ k, ks[i]? = some k ∧ k.name = (Main.mkCall σ (vkCalls[i]'(by rw [vkCalls_length]; exact hi))).f ∧
      k.Valid coreProgram rd ((Main.mkCall σ (vkCalls[i]'(by rw [vkCalls_length]; exact hi))).args.map σ)
        ((Main.mkCall σ (vkCalls[i]'(by rw [vkCalls_length]; exact hi))).rets.map σ) ∧
      D.vkTP curE rhoE wtsE zvE slE tbE OB i rd k := by
  have htk : (Main.mkCall σ (vkCalls[i]'(by rw [vkCalls_length]; exact hi))).taken = true := by
    rcases Nat.lt_or_ge i 12 with hs | hs
    · rw [vkCalls_lay hs]; rfl
    · obtain rfl | rfl | rfl : i = 12 ∨ i = 13 ∨ i = 14 := by omega
      · rw [vkCalls_12]; rfl
      · rw [vkCalls_13]; simpa [Main.mkCall] using h673
      · rw [vkCalls_14]; rfl
  exact kids_get (calls es) _ ks i _ _ hkv hK
    (by rw [hcalls, List.getElem?_map, List.getElem?_eq_getElem (by rw [vkCalls_length]; exact hi)]; rfl)
    (by simp [vkTsP, List.getElem?_range hi]) htk

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`verify_keccak`'s node reads only in its caller's words or off its token cells**: its own loads by their
pointers (`vk_ldsOk`), the opening's records' tokens its own cells `Own`, its callees by `vkTX`. -/
theorem vk_node_plainIn (h : D.Ok) (hrf : Lift.RunsFit fs cert) {fp OB curE rhoE wtsE zvE slE tbE : ℕ}
    {fs0 stream : E} {rd : Reader} {σ : Val} {bufs : List ℕ} {ks : List Tree} {rets : List E}
    (hv : (Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).Valid coreProgram rd
      (D.args fs0 stream curE rhoE wtsE zvE slE tbE) rets)
    (hbo : (Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).BufsOk coreProgram)
    (hpl : (Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).Placed coreProgram fs cert
      (fp, fp + (Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).block fs coreProgram.loop))
    (htot : (Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).total fs ≤ 2 ^ 64 - 1)
    (hQ : D.VkQ σ) (hP : D.VkPtrs OB curE rhoE zvE rd σ) {es : List Memory.Ev} {vs : List V}
    (hw : walk σ vkT = .ret es vs)
    (hK : KidsT (calls es) ((D.vkTsP curE rhoE wtsE zvE slE tbE OB).map fun T ↦ T rd) ks) :
    (Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).PlainIn coreProgram guestTk
      (RegionL (D.lin curE rhoE wtsE zvE slE tbE)) := by
  have hτ := h.1
  have hτ2 := h.2.1
  obtain ⟨-, -, -, h682, h673, h53⟩ := hQ
  obtain ⟨v12, v54, v59, v69, v73, v144, v682, v683, v688, l151⟩ := hP
  have hev : ∀ (bs : List ℕ) (ks' : List Tree),
      (Memory.Tree.node fn_idx% «verify_keccak» σ bs ks').events coreProgram = es :=
    fun _ _ ↦ Memory.events_node find_vkO (by rw [vk_body]; exact hw)
  have hwf := walk_flat σ vkVs vkPre vkPre_flat.1 (vkPre_disp σ)
  rw [← vkT_pre, hw, Out.ret.injEq] at hwf
  have hcalls : calls es = vkCalls.map (Main.mkCall σ) := vk_calls_es hw
  have hv0 := hv
  obtain ⟨fn', hf', hpar, es', vs', hw', -, hes, hkv⟩ := hv0
  rw [find_vkO, Option.some.injEq] at hf'
  subst hf'
  rw [vk_body, hw, Out.ret.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  rw [show (fn% «verify_keccak»).params = (List.range 11).map V.n from rfl] at hpar
  simp only [VkData.args, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true] at hpar
  obtain ⟨-, p1, -, p3, p4, -, -, p7, p8, -, -⟩ := hpar
  -- the buffers, their base
  obtain ⟨hal1, hal2, -⟩ := flat_parts σ vkPre vkPre_flat.1
  have hbo' := hbo
  rw [Tree.BufsOk] at hbo'
  have hbufs : bufs = [5 * (D.τ - 3), 286, 30, 2] := by
    rw [hbo'.1, hev, hwf.1, hal2, vk_allocs]
    simp only [List.map_cons, List.map_nil, Sum.elim_inl, Sum.elim_inr, id_eq]
    rw [h53, logG_gen_pow (by omega)]
  set q2 := fp + (Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).block fs coreProgram.loop with hq2
  have hn := (placed_node.mp hpl).1.1
  rw [hev, hwf.1, hal1, vk_allocs, hbufs] at hn
  simp only [List.map_cons, List.map_nil, bases, List.cons.injEq] at hn
  have hOB : addressOfIndex OB = addressOfIndex q2 := ptr_inj (v54.symm.trans hn.1)
  have haddr : ∀ c, addressOfIndex (OB + c) = addressOfIndex (q2 + c) := fun c ↦ by
    rw [← Main.addr_ofK OB c, ← Main.addr_ofK q2 c, hOB]
  have hsum : bufs.sum = 5 * (D.τ - 3) + 318 := by
    rw [hbufs]; simp only [List.sum_cons, List.sum_nil]; omega
  -- the accesses
  have hKs : KidsT (calls es) ((D.vkTs OB).map fun T ↦ T rd) ks := by
    have := kidsT_fst (A := fun i ↦ D.vkTk OB i rd) (B := fun i ↦ D.vkTX curE rhoE wtsE zvE slE tbE OB i rd)
      (List.range 15) (by simp only [vkTsP, List.map_map] at hK; exact hK)
    rw [vkTs, List.map_map]; exact this
  obtain ⟨hacc, hmem13⟩ := vk_accsE (rd := rd) hv h682 h673 v54 hw
    hKs
  -- the callees
  have hkid := fun i hi ↦ kid_of_calls (D := D) hcalls h673 hkv hK i hi
  let Own : ℕ → Prop := fun j ↦ q2 ≤ j ∧ j < q2 + 5 * (D.τ - 3) ∧ (j - q2) % 5 = 0
  have hOwnC : ∀ c, c < 5 * (D.τ - 3) + 318 → (c < 5 * (D.τ - 3) → c % 5 ≠ 0) →
      OwnerLocA coreProgram guestTk cert fn_idx% «verify_keccak» bufs ks
        ((Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).events coreProgram) (fp, q2)
        (RegionL (D.lin curE rhoE wtsE zvE slE tbE)) Own (OB + c) := fun c h1 h2 ↦
    Or.inr (Or.inr ⟨q2 + c, haddr c, ownData_heap bufs q2 c (by omega), fun hO ↦ by
      obtain ⟨-, h3, h4⟩ := hO
      have : c < 5 * (D.τ - 3) := by omega
      have := h2 this
      omega⟩)
  have hOwnL : ∀ i, OB ≤ i → i < OB + 5 * (D.τ - 3) + 318 → (i < OB + 5 * (D.τ - 3) → (i - OB) % 5 ≠ 0) →
      OwnerLocA coreProgram guestTk cert fn_idx% «verify_keccak» bufs ks
        ((Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).events coreProgram) (fp, q2)
        (RegionL (D.lin curE rhoE wtsE zvE slE tbE)) Own i := fun i h0 h1 h2 ↦ by
    obtain ⟨c, rfl⟩ : ∃ c, i = OB + c := ⟨i - OB, by omega⟩
    exact hOwnC c (by omega) fun h ↦ by have := h2 (by omega); simpa using this
  have hLin : ∀ b ws, (b, ws) ∈ D.lin curE rhoE wtsE zvE slE tbE → ∀ i, b ≤ i → i < b + ws.length →
      OwnerLocA coreProgram guestTk cert fn_idx% «verify_keccak» bufs ks
        ((Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).events coreProgram) (fp, q2)
        (RegionL (D.lin curE rhoE wtsE zvE slE tbE)) Own i := fun b ws hq i h1 h2 ↦
    Or.inl ⟨(b, ws), hq, h1, h2⟩
  -- a load through a pointer layer `k`'s out record holds
  have hOut : ∀ k (hk : k < 12) (w : ℕ) (x : E), rd.read (addressOfIndex (OB + 5 * (D.τ - 3) + (22 * (k + 1) + w))) =
      some x → ∀ off, OutW (D.τ - 3) w off → ∃ i, x.limb 0 * addressOfIndex off = addressOfIndex i ∧
        ∃ t ∈ ks, t.DataAddrs coreProgram (addressOfIndex i) ∧
          (true, addressOfIndex i) ∉ t.accs coreProgram guestTk := by
    intro k hk w x hr off hw
    obtain ⟨t, ht, -, -, -, hT⟩ := hkid k (by omega)
    simp only [vkTX, hk, ↓reduceIte] at hT
    rw [show OB + 5 * (D.τ - 3) + (22 * (k + 1) + w) = OB + 5 * (D.τ - 3) + 22 * (k + 1) + w by omega,
      ← Main.addr_ofK] at hr
    have hy := D.layer_y h hk.le
    obtain ⟨i, hi, hd⟩ := hT.1.read hr (by rw [hy]; exact hw)
    exact ⟨i, hi, t, List.mem_of_getElem? ht, hd⟩
  -- an atom of the path holds
  have hat : ∀ a ∈ Bridge.spine vkT, a.Holds rd σ := fun a ha ↦
    hes (.atom a) (Bridge.spine_on_path _ hw a ha)
  have hrec : ∀ (x c : ℕ), Atom.load (.n x) (.n 69) c ∈ Bridge.spine vkT →
      rd.read (addressOfIndex (OB + 5 * (D.τ - 3) + c)) = some (σ (.n x)) := fun x c hc ↦ by
    have := (hat _ hc).2
    rwa [v69, Main.addr_ofK] at this
  refine plainIn_owner_winA (a := fp) Own hv hbo hpl le_rfl (by omega) (fun i hi ↦ inReg_win htot hi)
    (every_runsFitAt hrf _) (fun A hA ↦ ?_) (fun i hi ↦ ⟨hi.1, by rw [hsum]; omega⟩) (fun e he A hA ↦ ?_)
    (fun k q hx _ _ _ _ _ ↦ ?_)
  · -- its token stores: its owners' or its records'
    rw [hacc] at hA
    rcases List.mem_append.mp hA with hA | hA
    · obtain ⟨l, hl, hAl⟩ := List.mem_flatten.mp hA
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
      exact Or.inl ⟨k, (hmem13 k hk).1, tokCover_of_tokOwn (hmem13 k hk).2, hAl⟩
    · obtain ⟨j, hj, he⟩ := chainAccs_addr hA
      exact Or.inr ⟨q2 + 5 * j, by simp only at he; rw [he, haddr], by omega, by omega, by simp⟩
  · -- its own reads
    have hsh := (Memory.Tree.every_node.mp (plainShapedAll guestTk rd _ _ _ hv)).1 e
      (by rw [hev]; rw [hev] at he; exact he)
    rw [hev, hwf.1] at he
    rcases hsh A hA with hl | hh | ⟨p, r, rs, hr, -⟩
    · cases e with
      | atom a =>
        cases a with
        | load d p off =>
          have hd : guestTk fn_idx% «verify_keccak» d = false := by
            cases hd' : guestTk fn_idx% «verify_keccak» d
            · rfl
            · simp [Memory.Ev.plainAddrs, hd'] at hA
          simp only [Memory.Ev.loadAddr?, Option.toList_some, List.mem_singleton] at hl
          subst hl
          have hc := List.all_eq_true.mp vk_ldsOk _ (vk_atom_mem he)
          simp only [vkLdOk, vkBaseB, hd, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
            Nat.blt_eq, Nat.ble_eq, List.any_eq_true, or_assoc, and_assoc] at hc
          rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, rfl⟩ |
            ⟨q, hq, rfl, ho⟩ | ⟨q, hq, rfl, rfl⟩
          · exact ⟨curE + 0, by rw [p1]; exact Main.addr_ofK _ _,
              hLin curE D.xs (by simp [VkData.lin]) _ (by omega) (by rw [xs_length h]; omega)⟩
          · have hl : (D.inst ++ D.q.1).length = D.τ + 1 := by
              simp [inst_length h, q, Fs.squeezeN]
            exact ⟨rhoE + off, by rw [p3]; exact Main.addr_ofK _ _,
              hLin rhoE (D.inst ++ D.q.1) (by simp [VkData.lin]) _ (by omega) (by rw [hl]; omega)⟩
          · have hl : (D.cs ++ D.es).length = 74 := by
              rw [List.length_append, h.2.2.2.1, h.2.2.2.2.1]; decide
            exact ⟨wtsE + off, by rw [p4]; exact Main.addr_ofK _ _,
              hLin wtsE (D.cs ++ D.es) (by simp [VkData.lin]) _ (by omega) (by rw [hl]; omega)⟩
          · exact ⟨zvE + off, by rw [p7]; exact Main.addr_ofK _ _,
              hLin zvE D.point (by simp [VkData.lin]) _ (by omega) (by rw [point_length h]; omega)⟩
          · have hl : D.slices.length = 64 := h.2.2.2.2.2.2.2.1
            exact ⟨slE + off, by rw [p8]; exact Main.addr_ofK _ _,
              hLin slE D.slices (by simp [VkData.lin]) _ (by omega) (by rw [hl]; omega)⟩
          · exact ⟨OB + off, by rw [v54]; exact Main.addr_ofK _ _, hOwnC off (by omega) (fun _ ↦ by omega)⟩
          · have hl : (D.inst ++ D.q.1).length = D.τ + 1 := by
              simp [inst_length h, q, Fs.squeezeN]
            exact ⟨rhoE + D.τ + 0, by rw [v59]; exact Main.addr_ofK _ _,
              hLin rhoE (D.inst ++ D.q.1) (by simp [VkData.lin]) _ (by omega) (by rw [hl]; omega)⟩
          · exact ⟨OB + 5 * (D.τ - 3) + off, by rw [v69]; exact Main.addr_ofK _ _,
              hOwnL _ (by omega) (by omega) (fun _ ↦ by omega)⟩
          · exact ⟨OB + 5 * (D.τ - 3) + 286 + off, by rw [v73]; exact Main.addr_ofK _ _,
              hOwnL _ (by omega) (by omega) (fun _ ↦ by omega)⟩
          · exact ⟨OB + 5 * (D.τ - 3) + 316 + off, by rw [v144]; exact Main.addr_ofK _ _,
              hOwnL _ (by omega) (by omega) (fun _ ↦ by omega)⟩
          · exact ⟨OB + 5 * (D.τ - 4) + off, by rw [v682, ptr_addr],
              hOwnL _ (by omega) (by omega) (fun _ ↦ by omega)⟩
          · exact ⟨zvE + D.τ + off, by rw [v683, ptr_addr],
              hLin zvE D.point (by simp [VkData.lin]) _ (by omega) (by rw [point_length h]; omega)⟩
          · exact ⟨curE + D.lcur 12 + 8 + 2 * (D.τ - 4) + 12 + off, by rw [v688, ptr_addr],
              hLin curE D.xs (by simp [VkData.lin]) _ (by omega) (by rw [xs_length h]; omega)⟩
          · have e152 : σ (.n 152) = σ (.n 151) * σ (.n 12) := hat _ vk_ld152_mem.1
            have l : LoadHolds rd.read (σ (.n 69)) 2 (σ (.n 151)) := hat _ vk_ld152_mem.2
            rw [v69] at l
            have e151 : σ (.n 151) = ptr (rhoE + 4) := loadHolds_unique l l151
            have hl : (D.inst ++ D.q.1).length = D.τ + 1 := by
              simp [inst_length h, q, Fs.squeezeN]
            exact ⟨rhoE + 4 + (D.τ - 4) + 0, by rw [e152, e151, v12, ptr_addr],
              hLin rhoE (D.inst ++ D.q.1) (by simp [VkData.lin]) _ (by omega) (by rw [hl]; omega)⟩
          · obtain ⟨x, k, w⟩ := q
            obtain ⟨hk, hw3, hw5⟩ := vk_recLds_k _ hq
            dsimp only at hk hw3 hw5 ho
            have hr := hrec _ _ (vk_recLds_mem' _ hq)
            have hw' : OutW (D.τ - 3) w off := by
              unfold vkOutB at ho
              rcases (show w = 3 ∨ w = 4 ∨ w = 5 by omega) with rfl | rfl | rfl
              · exact Or.inr (Or.inl ⟨rfl, by simpa using ho⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨rfl, by simpa using ho⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨rfl, by simpa using ho⟩))
            obtain ⟨i, hi, hk'⟩ := hOut k hk w _ hr off hw'
            exact ⟨i, hi, Or.inr (Or.inl hk')⟩
          · obtain ⟨y, x, k⟩ := q
            have hk := vk_recMuls_k _ hq
            dsimp only at hk
            obtain ⟨hmul, hld⟩ := vk_recMuls_mem' _ hq
            have ey : σ (.n y) = σ (.n x) * σ (.n 12) := hat _ hmul
            have hr := hrec _ _ hld
            rw [ey, v12, addr_mul_gen_pow]
            obtain ⟨i, hi, hk'⟩ := hOut k hk 2 _ hr (D.τ - 4 + 0) (Or.inl ⟨rfl, by omega⟩)
            exact ⟨i, hi, Or.inr (Or.inl hk')⟩
        | _ => simp [Memory.Ev.loadAddr?] at hl
      | _ => simp [Memory.Ev.loadAddr?] at hl
    · cases e with
      | atom a =>
        cases a with
        | hint hh' =>
          have hc := List.all_eq_true.mp vk_ldsOk _ (vk_atom_mem he)
          simp only [vkLdOk, Option.isNone_iff_eq_none] at hc
          simp [Memory.Ev.hintAddrs, hc] at hh
        | _ => simp [Memory.Ev.hintAddrs] at hh
      | _ => simp [Memory.Ev.hintAddrs] at hh
    · simp only [List.mem_singleton] at hr
      subst hr
      have hc := List.all_eq_true.mp vk_ldsOk _ (vk_atom_mem he)
      simp [vkLdOk] at hc
  · -- its callees
    have hk := (List.of_mem_zip hx).1
    obtain ⟨i, hik⟩ := List.mem_iff_getElem?.mp hk
    have hlen : ks.length = 15 := by
      rw [LeanVM.Guest.Memory.kidsValid_length hkv, hcalls, List.length_map, vkCalls_length]
    have hi : i < 15 := by have := (List.getElem?_eq_some_iff.mp hik).1; omega
    obtain ⟨k', hk', hn', hv', hT⟩ := hkid i hi
    obtain rfl : k = k' := Option.some.inj (hik.symm.trans hk')
    rcases Nat.lt_or_ge i 12 with hs | hs
    · simp only [vkTP, vkTX, hs, ↓reduceIte] at hT
      refine ⟨_, hT.2.2, fun j hj ↦ ?_⟩
      rcases hj with hj | ⟨c, rfl, h1, h2⟩ | ⟨hpos, w, b, t, hr, rfl, hw⟩
      · exact Or.inl hj
      · exact hOwnC c h1 h2
      · obtain ⟨i', hi', hd⟩ := hOut (i - 1) (by omega) w (ptr b)
          (by rw [show 22 * (i - 1 + 1) + w = 22 * i + w by omega, ← Nat.add_assoc, ← Main.addr_ofK]; exact hr) t hw
        rw [Main.addr_ofK] at hi'
        exact Or.inr (Or.inl (by rw [hi']; exact hd))
    · obtain rfl | rfl | rfl : i = 12 ∨ i = 13 ∨ i = 14 := by omega
      · simp only [vkTP, vkTX, show ¬ (12 < 12) by omega, show (12 : ℕ) ≠ 13 by omega, ↓reduceIte] at hT
        exact ⟨_, hT.2, fun j hj ↦ Or.inl hj⟩
      · simp only [vkTP, vkTX, show ¬ (13 < 12) by omega, ↓reduceIte] at hT
        obtain ⟨LB, hLB, hPl⟩ := hT.2
        rw [vkCalls_13] at hn' hv'
        have e5 : k.val (.n 5) = σ (.n 670) :=
          val_of_valid_param hv' hn' find_openLoop (j := 5) rfl (by simp [Main.mkCall])
        have hr := hrec _ _ vk_ld670_mem
        rw [← e5, hLB] at hr
        refine ⟨_, hPl, fun j hj ↦ ?_⟩
        rcases hj with hj | ⟨c, rfl, h1, h2⟩ | ⟨jj, hjj, rfl⟩
        · exact Or.inl hj
        · exact hOwnC c h1 h2
        · obtain ⟨i', hi', hd⟩ := hOut 11 (by norm_num) 2 _ hr jj (Or.inl ⟨rfl, by omega⟩)
          rw [Main.addr_ofK] at hi'
          exact Or.inr (Or.inl (by rw [hi']; exact hd))
      · simp only [vkTP, vkTX, show ¬ (14 < 12) by omega, show (14 : ℕ) ≠ 13 by omega, ↓reduceIte] at hT
        exact ⟨_, hT.2, fun j hj ↦ Or.inl hj⟩

/-- **The opening's loop's reads**: in the caller's words, the records off their tokens, or the last layer's point. -/
theorem lp0_reg (h : D.Ok) {OB curE rhoE wtsE zvE slE tbE LB j : ℕ} (hj : D.lp0Reg OB curE zvE LB rhoE j) :
    RegionL (D.lin curE rhoE wtsE zvE slE tbE) j ∨ D.VkOwnI OB j ∨ ∃ jj < D.τ - 4, j = LB + jj := by
  have hτ := h.1
  obtain ⟨i, hi, ⟨off, hoff, rfl⟩ | ⟨off, hoff, rfl⟩ | rfl | rfl | rfl⟩ := hj
  · exact Or.inr (Or.inl ⟨5 * i + off, by ring, by omega, fun _ ↦ by omega⟩)
  · exact Or.inl ⟨(curE, D.xs), by simp [VkData.lin], by omega, by rw [xs_length h]; omega⟩
  · exact Or.inl ⟨(zvE, D.point), by simp [VkData.lin], by omega, by rw [point_length h]; omega⟩
  · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
  · have hl : (D.inst ++ D.q.1).length = D.τ + 1 := by simp [inst_length h, q, Fs.squeezeN]
    exact Or.inl ⟨(rhoE, D.inst ++ D.q.1), by simp [VkData.lin], by omega, by rw [hl]; omega⟩

theorem plain_hintsS : HintsS (plainName 4) ∧ HintsS (plainName 6) :=
  ⟨⟨not_mem_hintsX (by decide +kernel), by decide +kernel⟩, ⟨not_mem_hintsX (by decide +kernel), by decide +kernel⟩⟩

/-- **`verify_keccak`'s calls, complete where it places them**, each by `vkTP` (`kids_completeKS`). -/
theorem kids_completeKP (h : D.Ok) {κ : ℕ} (hκ : 11 ≤ κ) {KP KR KC K4 K6 : ℕ}
    (hP : ∀ first < 2, TotalLeOn coreProgram fs (packLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * KP + fs (packLoopName first))
    (hR : ∀ first < 2, TotalLeOn coreProgram fs (remLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * KR + fs (remLoopName first))
    (hC : TotalLeOn coreProgram fs fn_idx% «verify_keccak_loop0» LoopPre
      fun a ↦ logG (a.getD 1 0) * KC + fs fn_idx% «verify_keccak_loop0»)
    (h4 : TotalLe coreProgram fs (plainName 4) fun _ ↦ K4)
    (h6 : TotalLe coreProgram fs (plainName 6) fun _ ↦ K6) (htk : ∀ f, fs (tailKey f) ≤ fs f)
    (OB curE rhoE wtsE zvE slE tbE : ℕ) (stream : E) :
    KidsGBTs fs cert κ (D.vkTsP curE rhoE wtsE zvE slE tbE OB) (D.kids fs OB curE rhoE wtsE zvE slE tbE stream)
      (vkKidsB fs D.τ KP KR KC K4 K6) := by
  have hτ := h.1
  refine kidsGBTs_of_get _ _ _ fun i k hk _ ps ↦ ?_
  have hi : i < 15 := by
    have := (List.getElem?_eq_some_iff.mp hk).1
    simp [kids] at this
    omega
  have hT : (D.vkTsP curE rhoE wtsE zvE slE tbE OB).getD i (fun _ _ ↦ True) =
      D.vkTP curE rhoE wtsE zvE slE tbE OB i := by
    simp [vkTsP, List.getD_eq_getElem?_getD, List.getElem?_range hi]
  rw [hT]
  rcases Nat.lt_or_ge i 12 with hs | hs
  · -- layer `i`
    have hkk : k = D.layKid fs (OB + 5 * (D.τ - 3)) rhoE wtsE curE tbE stream i := by
      rw [kids, List.getElem?_append_left (by simpa using hs), List.getElem?_map, List.getElem?_range hs] at hk
      exact (Option.some.inj hk).symm
    have hB : (vkKidsB fs D.τ KP KR KC K4 K6).getD i 0 = layerWords fs (firstOf i) (D.τ - 3) KP KR := by
      rw [vkKidsB, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hs), List.getElem?_map,
        List.getElem?_range hs]
      rfl
    rw [hB, hkk]
    have hy := D.layer_y h (k := i) (by omega)
    have hf2 : firstOf i < 2 := by unfold firstOf; split <;> omega
    have H := layer_completeAtFBKP (cert := cert) hf2 hκ (D.layer i)
      (D.CLk fs (OB + 5 * (D.τ - 3)) rhoE wtsE i (ps.getLast?.getD 0)) (curE + D.lcur i)
      (OB + 5 * (D.τ - 3) + 22 * (i + 1)) tbE (fs0 := 0)
      (p0 := if i = 0 then D.committed else 0) (p1 := if i = 0 then word 0 dsObserve else 0)
      (iota := keccakIota D.τ i (D.layer i).c) (st := stream) (t' := 0) (hP _ hf2) (hR _ hf2)
      (D.layer_ok h hs) (CLk_ok h fs _ rhoE wtsE hs _) htk (D.layer_grind h hs)
      (fun h1 ↦ by
        have hs0 : i = 0 := by unfold firstOf at h1; split at h1 <;> omega
        subst hs0
        exact ⟨rfl, rfl⟩)
    have hb : (D.CLk fs (OB + 5 * (D.τ - 3)) rhoE wtsE i (ps.getLast?.getD 0)).bclaim =
        OB + 5 * (D.τ - 3) + 22 * i := by
      cases i <;> rfl
    have H' := H.monoP (T' := D.vkTP curE rhoE wtsE zvE slE tbE OB i)
      fun rd _ t _ _ _ _ _ _ _ _ hT ↦ by
        obtain ⟨h1, h2, h3, hPl, hAt, hO⟩ := hT
        simp only [vkTP, vkTk, vkTX, hs, ↓reduceIte]
        exact ⟨⟨h1, h2, h3⟩, hO, hPl.mono fun j hj ↦ layLin_reg h hs fs hAt hj⟩
    rw [hb, hy] at H'
    simp only [layKid, List.dropLast_concat, List.getLast?_concat, Option.getD_some, lb]
    exact H'
  · obtain rfl | rfl | rfl : i = 12 ∨ i = 13 ∨ i = 14 := by omega
    · have hkk : k = D.plain4K curE rhoE wtsE zvE slE tbE := by simpa [kids] using hk.symm
      subst hkk
      refine CompleteAtDTBR.toFBT ((plain4_completeKSH (cert := cert) h h4 κ curE rhoE wtsE zvE slE tbE).monoP
        fun rd _ t _ _ hn hv hb hp _ hli hT ↦ ?_)
      simp only [vkTP, vkTk, vkTX, show ¬ (12 < 12) by omega, show (12 : ℕ) ≠ 13 by omega, ↓reduceIte]
      exact ⟨hT, Main.plainIn_of_relAt hv hb hp hli (hn ▸ plain_hintsS.1) hT.2.2⟩
    · have hkk : k = D.loop0K fs OB curE rhoE zvE tbE := by simpa [kids] using hk.symm
      subst hkk
      have H := CompleteAtDTBR.toFBT ((loop0_completeKP (cert := cert) h hC κ OB curE rhoE zvE tbE
        (lb fs 11 (ps.getD 11 0))).monoP (T' := D.vkTP curE rhoE wtsE zvE slE tbE OB 13)
          fun rd _ t _ _ hn hv _ _ _ _ hT ↦ by
            simp only [vkTP, vkTk, vkTX, show ¬ (13 < 12) by omega, show (13 : ℕ) ≠ 12 by omega, ↓reduceIte]
            exact ⟨hT.1, _, val_of_valid_param hv hn find_openLoop (j := 5) rfl rfl,
              hT.2.mono fun j hj ↦ lp0_reg (wtsE := wtsE) (slE := slE) (tbE := tbE) h hj⟩)
      simp only [loop0K, List.dropLast_concat]
      exact H
    · have hkk : k = D.plain6K curE rhoE wtsE zvE slE tbE := by simpa [kids] using hk.symm
      subst hkk
      refine CompleteAtDTBR.toFBT ((plain6_completeKSH (cert := cert) h h6 κ curE rhoE wtsE zvE slE tbE).monoP
        fun rd _ t _ _ hn hv hb hp _ hli hT ↦ ?_)
      simp only [vkTP, vkTk, vkTX, show ¬ (14 < 12) by omega, show (14 : ℕ) ≠ 12 by omega,
        show (14 : ℕ) ≠ 13 by omega, ↓reduceIte]
      exact ⟨hT, Main.plainIn_of_relAt hv hb hp hli (hn ▸ plain_hintsS.2) hT.2.2⟩

end VkData

/-- **`verify_keccak`, placed, within `Bvk` words** (`VkCompleteAtBKT`), its trees also reading, but by their token
loads, only in its caller's words or off their token cells. -/
def VkCompleteAtBKP (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ Bvk : ℕ) : Prop :=
  ∀ (τ : ℕ) (S : KeccakState) (chis cs es xs pt slices : List E) (outv inv fs0 tok stream : E)
    (s' : Fs) (curE rhoE wtsE zvE slE tbE : ℕ), 9 ≤ τ → τ ≤ 28 → τ ≤ chis.length →
    cs.length = keccakOutputWords → es.length = keccakInputWords →
    (∃ sp, (⟨S, [(inv, dsObserve)]⟩ : Fs).Carries sp) →
    RunsTo (verifyKeccak τ (chis.take τ) (keccakOutputWeights cs, outv) (es, inv))
      ⟨S, [(inv, dsObserve)]⟩ xs (pt, slices) s' →
    CompleteAtDTBR fs cert κ fn_idx% «verify_keccak»
      [(curE, xs), (rhoE, chis.take τ ++ ((⟨S, [(inv, dsObserve)]⟩ : Fs).squeezeN 1).1),
        (wtsE, cs ++ es), (zvE, pt), (slE, slices), (tbE, winTabWords)]
      [fs0, ptr curE, gen ^ τ, ptr rhoE, ptr wtsE, inv, outv, ptr zvE, ptr slE, ptr tbE, stream]
      (Returns [tok, ptr curE * gen ^ xs.length])
      (fun rd t ↦ exKT rd t ∧ VkKT S s'.perm t ∧ t.PlainIn coreProgram guestTk (RegionL
        [(curE, xs), (rhoE, chis.take τ ++ ((⟨S, [(inv, dsObserve)]⟩ : Fs).squeezeN 1).1),
          (wtsE, cs ++ es), (zvE, pt), (slE, slices), (tbE, winTabWords)])) Bvk

open VkData in
/-- **`verify_keccak` is complete, placed, within `vkBound` words at `B2C.fs`, decorated, owning its accesses and
reading only in its caller's words or off its token cells**, given its sections' facts on every honest run and its
callees complete by `vkTP`. -/
theorem verify_keccak_completeAtBKP_of {cert : FnId → V → ℕ} {κ : ℕ} (hrf : Lift.RunsFit LeanVM.Guest.B2C.fs cert)
    (hS : ∀ D : VkData, D.Ok → ∀ (P : VkPlace) (rd : Reader), rd.free = true →
      MemL rd (D.VL P) → D.SecsOk P rd)
    (hK : ∀ D : VkData, D.Ok → ∀ (OB curE rhoE wtsE zvE slE tbE : ℕ) (stream : E),
      KidsGBTs LeanVM.Guest.B2C.fs cert κ (D.vkTsP curE rhoE wtsE zvE slE tbE OB)
        (D.kids LeanVM.Guest.B2C.fs OB curE rhoE wtsE zvE slE tbE stream)
        (vkKidsB LeanVM.Guest.B2C.fs D.τ 148 40 50 62 86)) :
    VkCompleteAtBKP LeanVM.Guest.B2C.fs cert κ vkBound := by
  intro τ S chis cs es xs pt slices outv inv fs0 tok stream s' curE rhoE wtsE zvE slE tbE hτ1 hτ2
    hchis hcs hes hc hrun
  obtain ⟨D, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h, rfl, rfl, rfl⟩ :=
    vkData_of_run hτ1 hτ2 hchis hcs hes hc hrun
  have hB64 : vkBound < 2 ^ 64 - 1 := by
    have h30 := LeanVM.Guest.B2C.fs_lt fn_idx% «verify_keccak»
    unfold vkBound
    generalize LeanVM.Guest.B2C.fs fn_idx% «verify_keccak» = x at h30 ⊢
    omega
  refine CompleteAtDTBR.monoP ((completeAt_flatGBEQs (fs := LeanVM.Guest.B2C.fs) (cert := cert) find_vkO vk_loopF
    vk_pathExact κ (D.lin curE rhoE wtsE zvE slE tbE) (D.args fs0 stream curE rhoE wtsE zvE slE tbE)
    [tok, ptr curE * gen ^ D.xs.length] (vk_body.trans vkT_pre) vkPre_flat.1 vkPre_addrs
    vkPre_noLoadIte D.sizes (fun _ fps ↦ D.own LeanVM.Guest.B2C.fs curE rhoE wtsE fps)
    (fun _ fps ↦ own_fit D h _ _ _ _ fps)
    (fun fp ↦ D.kids LeanVM.Guest.B2C.fs (fp + LeanVM.Guest.B2C.fs fn_idx% «verify_keccak») curE rhoE
      wtsE zvE slE tbE stream)
    (vkKidsB LeanVM.Guest.B2C.fs D.τ 148 40 50 62 86)
    (vkKidsB LeanVM.Guest.B2C.fs D.τ 148 40 50 62 86).sum
    (fun fp ↦ D.vkTsP curE rhoE wtsE zvE slE tbE (fp + LeanVM.Guest.B2C.fs fn_idx% «verify_keccak»))
    (fun _ ↦ by simp [vkTsP, kids]) (fun _ _ T hT t ht ↦ by
      simp only [vkTsP, List.mem_map] at hT
      obtain ⟨i, -, rfl⟩ := hT
      exact (vkTk_exKT ht.1).1)
    (fun fp rd σ ↦ D.VkQ σ ∧ D.VkPtrs (fp + LeanVM.Guest.B2C.fs fn_idx% «verify_keccak») curE rhoE zvE rd σ)
    (fun _ ↦ hK D h _ curE rhoE wtsE zvE slE tbE stream)
    (fun _ ↦ kids_bound _ _ curE rhoE wtsE zvE slE tbE stream 148 40 50 62 86)
    (fun fp fps outs hlen _ hout rd hlow hB hLin hto ↦
      vk_oblP h ⟨LeanVM.Guest.B2C.fs, fp + LeanVM.Guest.B2C.fs fn_idx% «verify_keccak», curE, rhoE, wtsE, zvE,
        slE, tbE, fs0, stream, tok, fps⟩ outs hlen hout rd hlow.free_eq hB hLin hto (hS D h _ rd hlow.free_eq)
        (Q := fun σ ↦ D.VkQ σ ∧ D.VkPtrs (fp + LeanVM.Guest.B2C.fs fn_idx% «verify_keccak») curE rhoE zvE rd σ)
        (fun hm hs ↦ ⟨vk_q h hm hs, vk_ptrs h hm hs⟩))).monoV ?_ fun _ _ _ _ h ↦ h)
    fun rd fp' t rets _ _ hv hbo hpl htot _ ⟨hx, fp, σ, bufs, ks, fn, es, vs, ht, hf, hw, hQ, hK'⟩ ↦ ?_
  · have h1 := vkKidsB_le D.τ
    have h2 := vkWords_le h.1 h.2.1
    rw [sizes_sum D]
    unfold vkBound
    unfold vkBufW at h2
    omega
  subst ht
  rw [find_vkO, Option.some.injEq] at hf
  subst hf
  rw [vk_body] at hw
  obtain ⟨hQ, hPt⟩ := hQ
  have hQ' := hQ
  obtain ⟨hcd, hkd, hpd, h682, h673, h53⟩ := hQ'
  set OB := fp + LeanVM.Guest.B2C.fs fn_idx% «verify_keccak» with hOB
  have hKs : KidsT (calls es) ((D.vkTs OB).map fun T ↦ T rd) ks := by
    have := kidsT_fst (A := fun i ↦ D.vkTk OB i rd) (B := fun i ↦ D.vkTX curE rhoE wtsE zvE slE tbE OB i rd)
      (List.range 15) (by simp only [vkTsP, List.map_map] at hK'; exact hK')
    rw [vkTs, List.map_map]; exact this
  have hl : (calls es).length ≤ ((D.vkTs OB).map fun T ↦ T rd).length := by
    rw [vk_calls_es hw]; simp [vkTs, vkCalls_length]
  have hbd : (Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).total LeanVM.Guest.B2C.fs ≤ 2 ^ 64 - 1 +
      (Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).block LeanVM.Guest.B2C.fs coreProgram.loop := by
    omega
  obtain ⟨⟨L, hs, hKs', hc⟩, hown⟩ := vk_kt h hv hcd hpd h682 h673 h53 (by rw [Tree.BufsOk] at hbo; exact hbo.1)
    (kids_bufAddrs_pairwise_win hpl hbo le_rfl hbd) (own_kids_bufAddrs_apart_win hpl hbo le_rfl hbd) hw hl hKs
  refine ⟨⟨hx, Tree.every_node.mpr ⟨hkd, ?_⟩⟩, ⟨Tree.KSpecOwn.toOnIO ⟨L, hs, hKs', hc⟩, hown⟩,
    vk_node_plainIn h hrf hv hbo hpl (by omega) hQ hPt hw hK'⟩
  obtain ⟨fn2, hf2, -, es2, vs2, hw2, -, -, hkv⟩ := hv
  rw [find_vkO, Option.some.injEq] at hf2
  subst hf2
  rw [vk_body, hw, Out.ret.injEq] at hw2
  obtain ⟨rfl, rfl⟩ := hw2
  exact everyKids_of_kidsT_ex _ _ ks hl hkv hKs fun T hT k _ _ hTk _ ↦ by
    simp only [vkTs, List.map_map, List.mem_map] at hT
    obtain ⟨i, -, rfl⟩ := hT
    exact (vkTk_exKT (OB := OB) (i := i) (rd := rd) (t := k) hTk).2

open VkData in
/-- **`verify_keccak` is complete at `B2C.fs`, reading only in its caller's words or off its token cells.** -/
theorem verify_keccak_completeAtBKP_fs {cert : FnId → V → ℕ} {κ : ℕ} (hκ : 11 ≤ κ)
    (hrf : Lift.RunsFit LeanVM.Guest.B2C.fs cert) :
    VkCompleteAtBKP LeanVM.Guest.B2C.fs cert κ vkBound :=
  verify_keccak_completeAtBKP_of hrf
    (fun _ h _ _ hf hm ↦
      have hd := head_ok h hf hm
      have fi := first_ok h hf hm hd
      have op := open_ok h hf hm hd fi
      have sl := slices_ok h hf hm hd op
      ⟨hd, fi, steps_ok h hf hm hd fi, op, sl, fin_ok h hf hm hd fi op sl⟩)
    fun D h OB curE rhoE wtsE zvE slE tbE stream ↦
      D.kids_completeKP h hκ
        (fun first hf ↦ (packLoop_totalLeOn_fs _ (by interval_cases first <;> simp [packLoopName])).1)
        (fun first hf ↦ (remLoop_totalLeOn_fs _ (by interval_cases first <;> simp [remLoopName])).1)
        vkLoop_totalLeOn_fs plain4_totalLe_fs plain6_totalLe_fs LeanVM.Guest.B2C.fs_tailKey_le OB curE rhoE wtsE
        zvE slE tbE stream

end
end LeanVM.Guest.B1.VerifySub
