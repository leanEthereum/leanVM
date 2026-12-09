/-
  LeanVM.Guest.B1.Sig.XmssKeccakF

  `main_loop2`'s free `KECCAK`s take, in order, the randomizer's entry, each chain's value's whose digit is below
  `3`, and the path's siblings' (`KeccakExactAtF`).
-/

module

public import LeanVM.Guest.B1.Sig.XmssKeccak
import LeanVM.Guest.B1.Sig.XmssLinks5
import LeanVM.Guest.B1.Common.Find
import Mathlib.Tactic.IntervalCases

/-!
# `main_loop2`'s hinted values

`main_loop2`'s free `KECCAK`s are the digest's row (the randomizer `R`), the `start` row of each chain whose digit
is below `3` (its value), and the path's `32` nodes (the siblings). The key commands give them their entries
(`xmss_cmds_okF`, `xEss`): the digest's row `eR`, a group's arm its chains' `start` rows' (`lxGroup_okF`), a
window's arm its eight nodes' (`xWindow_okF`). Flattened they are `xFe` (`xEss_flatten`), the entries
`main_loop2`'s free atoms take in event order (`main_loop2_keccakExactF`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak
open LeanVM.Prover.Exec (hintedValue)

@[expose] public section

local macro "flg" : tactic =>
  `(tactic| simp [KeccakFlags.ofBits, KeccakFlagBits.valid, KeccakFlagBits.linked, KeccakFlagBits.free])

/-! ## Lists -/

theorem forall₂_flatMap {α β γ : Type} {R : β → γ → Prop} {f : α → List β} {g : α → List γ} :
    ∀ {l : List α}, (∀ x ∈ l, List.Forall₂ R (f x) (g x)) → List.Forall₂ R (l.flatMap f) (l.flatMap g)
  | [], _ => .nil
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.rel_append (h x List.mem_cons_self) (forall₂_flatMap fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem forall₂_map {α β γ : Type} {R : β → γ → Prop} {f : α → β} {g : α → γ} :
    ∀ {l : List α}, (∀ x ∈ l, R (f x) (g x)) → List.Forall₂ R (l.map f) (l.map g)
  | [], _ => .nil
  | x :: _, h => .cons (h x List.mem_cons_self) (forall₂_map fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem flatten_flatMap' {α β : Type} (f : α → List (List β)) :
    ∀ l : List α, (l.flatMap f).flatten = l.flatMap fun x => (f x).flatten
  | [] => rfl
  | x :: l => by rw [List.flatMap_cons, List.flatten_append, List.flatMap_cons, flatten_flatMap' f l]

theorem flatMap_congr' {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      flatMap_congr' fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem flatMap_range_mul {α : Type} (b : ℕ) (f : ℕ → List α) : ∀ a : ℕ,
    (List.range a).flatMap (fun g => (List.range b).flatMap fun j => f (b * g + j)) = (List.range (b * a)).flatMap f
  | 0 => by simp
  | a + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_range_mul b f a, Nat.mul_succ, List.range_add,
      List.flatMap_append, List.flatMap_map]
    simp

/-! ## The chains -/

/-- The entries of a chain's rows from digit `d`: its `start` row's `e`, none for its `chain` rows; no row at
digit `3`. -/
def chainEnts (d : ℕ) (e : List E) : List (List (List E)) :=
  if d < 3 then [e] :: List.replicate (2 - d) [] else []

theorem flatten_chainEnts (d : ℕ) (e : List E) : (chainEnts d e).flatten = if d < 3 then [e] else [] := by
  unfold chainEnts
  split
  · rw [List.flatten_cons]
    induction 2 - d with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.flatten_cons, List.nil_append]; exact ih
  · rfl

variable {rd : Reader} {ρ : XName → E}

/-- **A chain's rows give their entries**: its `start` row the entry `e` of its value `x`. -/
theorem lxChain_okF {g v t i d : ℕ} (hd : d < 4) {pre : ℕ → List UInt8} (hpre : ChainPre ρ i pre)
    (hc0 : (ρ (.c 0)).limb 0 = 0) (x : Vector UInt8 18)
    (htok : ∀ k, d + k < 2 → rd.TokenOf (ρ (.ctk g v (t + 2 + k))) (kstate (pre (d + k)) (cval pre d x.toList k)))
    (hend : d < 3 → xEnd ρ i = kWalk pre d x.toList) {e : List E}
    (he : hintedValue (e.getD 0 0) (e.getD 1 0) 18 = some x) :
    List.Forall₂ (KOkF rd ρ) ((lxChain g v t i d).filter cmdKey) (chainEnts d e) := by
  have tk : ∀ {a b : ℕ} {S : KeccakState}, rd.TokenOf (ρ (.ctk g v a)) S → a = b →
      rd.TokenOf (Tm.eval ρ (.v (.ctk g v b))) S := fun h e => e ▸ h
  have hst : ∀ {f : KeccakFlags} {j : ℕ} {os : List (Tm XName)} {tm : Tm XName}, f.start = true →
      f.kp = true → f.shift = none → f.dig = false → f.nodeL = false → f.enc = false → j < 3 →
      KOutOk rd f (ρ (.c 0)) (os.map (Tm.eval ρ)) (kstate (pre j) x.toList) →
      KOkF rd ρ (.keccak chainMsgs tm os (chainImm i j) f) [e] :=
    fun hs hk hsh hdg hl hen hj hout =>
      kOkF_of_v18 (by simp [KeccakFlagBits.free, hs]) hen he (lxStart_okV hpre x hs hk hsh hdg hl hj _ _ hout)
  interval_cases d
  · simp only [lxChain, show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte,
      show List.range' (0 + 1) (2 - 0) = [1, 2] from rfl, List.map_cons, List.map_nil,
      show (1 : ℕ) ≠ 2 by decide, List.filter_cons, cmdKey, List.filter_nil, chainEnts,
      show (0 : ℕ) < 3 by decide, show 2 - 0 = 2 from rfl, List.replicate]
    exact .cons (hst (by flg) (by flg) (by flg) (by flg) (by flg) (by flg) (by decide)
        (kOutOk_more (by flg) (by flg) (by flg) (tk (htok 0 (by decide)) rfl)))
      (.cons (kOkF_nonfree (by flg)) (.cons (kOkF_nonfree (by flg)) .nil))
  · simp only [lxChain, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
      show List.range' (1 + 1) (2 - 1) = [2] from rfl, List.map_cons, List.map_nil,
      List.filter_cons, cmdKey, List.filter_nil, chainEnts, show (1 : ℕ) < 3 by decide,
      show 2 - 1 = 1 from rfl, List.replicate]
    exact .cons (hst (by flg) (by flg) (by flg) (by flg) (by flg) (by flg) (by decide)
        (kOutOk_more (by flg) (by flg) (by flg) (tk (htok 0 (by decide)) rfl)))
      (.cons (kOkF_nonfree (by flg)) .nil)
  · simp only [lxChain, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, List.filter_cons, cmdKey, List.filter_nil,
      chainEnts, show (2 : ℕ) < 3 by decide, show 2 - 2 = 0 from rfl, List.replicate]
    exact .cons (hst (by flg) (by flg) (by flg) (by flg) (by flg) (by flg) (by decide)
      (kOutOk_end (by flg) hc0 (hend (by decide)))) .nil
  · simp [lxChain, chainEnts]

/-- The entries of group `g`'s chains at the names' digits: each chain's value's, when it has a row. -/
noncomputable def gEnts (ρ : XName → E) (eV : ℕ → List E) (g : ℕ) : List (List E) :=
  (List.range 4).flatMap fun c => if xDigit ρ (4 * g + c) < 3 then [eV (4 * g + c)] else []

/-- **A digit group's `match` gives its chains' entries**, at the arm its byte takes. -/
theorem lxGroup_okF {pre : ℕ → ℕ → List UInt8} (hpre : ∀ i < 72, ChainPre ρ i (pre i))
    (hc0 : (ρ (.c 0)).limb 0 = 0) {vals : ℕ → Vector UInt8 18}
    (htok : ∀ i < 72, ∀ k, xDigit ρ i + k < 2 →
      rd.TokenOf (ρ (.ctk (i / 4) (xArm ρ (i / 4)) (tokStart (xArm ρ (i / 4)) (i % 4) + 2 + k)))
        (kstate (pre i (xDigit ρ i + k)) (cval (pre i) (xDigit ρ i) (vals i).toList k)))
    (hend : ∀ i < 72, xDigit ρ i < 3 → xEnd ρ i = kWalk (pre i) (xDigit ρ i) (vals i).toList)
    {eV : ℕ → List E} (hV : ∀ i < 72, hintedValue ((eV i).getD 0 0) ((eV i).getD 1 0) 18 = some (vals i))
    {g : ℕ} (hg : g < 18) :
    COkF rd ρ (.match_ (.v (.grp g)) ((List.range 256).map (lxGroup g))) (gEnts ρ eV g) := by
  simp only [COkF]
  intro j hj hx
  have hj' : j < 256 := by simpa using hj
  have harm : xArm ρ g = j := logG_eq hj' (by norm_num) hx
  have hdig : ∀ c < 4, xDigit ρ (4 * g + c) = byteDigit j c := fun c hc => by
    rw [xDigit, show (4 * g + c) / 4 = g by omega, show (4 * g + c) % 4 = c by omega, harm]
  rw [getElem_map_range]
  refine ⟨(List.range' 0 4).flatMap fun c => chainEnts (byteDigit j c) (eV (4 * g + c)), ?_, ?_⟩
  · rw [lxGroup, unroll_def, List.filter_append, List.filter_flatMap,
      show [Cmd.eq (.v (XName.prod g)) (prodTerm g j), .eq (.v (.enc g)) (encTerm g j)].filter cmdKey = [] from rfl,
      List.append_nil]
    refine forall₂_flatMap fun c hc => ?_
    have hc4 : c < 4 := by simpa using (List.mem_range'_1.mp hc).2
    have e4 : (4 * g + c) / 4 = g ∧ (4 * g + c) % 4 = c := by omega
    have hi : 4 * g + c < 72 := by omega
    have hd := hdig c hc4
    refine lxChain_okF (byteDigit_lt _ _) (hpre _ hi) hc0 (vals (4 * g + c)) (fun k hk => ?_)
      (fun hk => by rw [← hd]; exact hend _ hi (by rw [hd]; exact hk)) (hV _ hi)
    have t := htok _ hi k (by rw [hd]; exact hk)
    rwa [e4.1, e4.2, harm, hd] at t
  · rw [flatten_flatMap', gEnts, List.range_eq_range']
    refine flatMap_congr' fun c hc => ?_
    rw [flatten_chainEnts, hdig c (by simpa using (List.mem_range'_1.mp hc).2)]

/-! ## The path -/

theorem nodeFlags_free (w b r : ℕ) : (KeccakFlags.ofBits (nodeBits w b r)).free = true := by
  rw [show (KeccakFlags.ofBits (nodeBits w b r)).free = (nodeBits w b r).free from
    nodeFlags_field KeccakFlagBits.free]
  unfold nodeBits
  split <;> simp [KeccakFlagBits.free]

theorem nodeFlags_enc (w b r : ℕ) : (KeccakFlags.ofBits (nodeBits w b r)).enc = false := by
  rw [show (KeccakFlags.ofBits (nodeBits w b r)).enc = (nodeBits w b r).enc from nodeFlags_field (·.enc)]
  unfold nodeBits
  split <;> rfl

theorem flatten_map_single {α β : Type} (f : α → β) : ∀ l : List α, (l.map fun x => [f x]).flatten = l.map f
  | [] => rfl
  | x :: l => by rw [List.map_cons, List.flatten_cons, flatten_map_single f l]; rfl

variable {rdm : Reader} {pk : LeanXmss.PublicKey} {m : HashSig.Message} {R : Vector UInt8 18}
  {vals sib : ℕ → Vector UInt8 18}

/-- **A window's `match` gives its eight nodes' siblings' entries**, at the arm its byte takes. -/
theorem xWindow_okF (hS : XSetup rdm ρ pk) (h : XmssK rd ρ pk m R vals sib) {eS : ℕ → List E}
    (hsib : ∀ z < 32, hintedValue ((eS z).getD 0 0) ((eS z).getD 1 0) 18 = some (sib z)) {w : ℕ} (hw : w < 4) :
    COkF rd ρ (.match_ (.v (.win w)) ((List.range 256).map (xWindowArm w)))
      ((List.range 8).map fun r => eS (8 * w + r)) := by
  simp only [COkF]
  intro j hj hx
  have hj' : j < 256 := by simpa using hj
  have hwj : xWin ρ w = j := logG_eq hj' (by norm_num) hx
  subst hwj
  rw [getElem_map_range]
  refine ⟨(List.range' 0 8).map fun r => [eS (8 * w + r)], ?_, ?_⟩
  · have hk : ∀ r, [xNode w (xWin ρ w) r].filter cmdKey = [xNode w (xWin ρ w) r] := fun r => by
      rw [xNode_eq]; rfl
    rw [xWindowArm, unroll_def, List.filter_append, List.filter_flatMap,
      show [Cmd.eq (.v (XName.his w)) (hisTerm w (xWin ρ w))].filter cmdKey = [] from rfl, List.append_nil]
    simp only [hk, flatMap_single]
    refine forall₂_map fun r hr => ?_
    have hr8 : r < 8 := by simpa using (List.mem_range'_1.mp hr).2
    have hn := xNode_okV hS.P hS.c00 hS.idx hS.win hS.cell sib hw hr8 (h.prev (by omega))
      (fun hz => h.nodeTok _ hz) (fun _ => h.root)
    rw [xNode_eq] at hn ⊢
    exact kOkF_of_v18 (nodeFlags_free _ _ _) (nodeFlags_enc _ _ _) (hsib _ (by omega)) hn
  · rw [flatten_map_single, List.range_eq_range']

/-! ## `verify_lean_xmss` -/

/-- **The entries of `verify_lean_xmss`'s key commands**: none for the claim's hash, `eR` for the digest's row,
each group's chains', none for the key's rows, each window's siblings'. -/
noncomputable def xEss (ρ : XName → E) (eR : List E) (eV eS : ℕ → List E) : List (List (List E)) :=
  [[], [eR]] ++ (List.range' 0 18).map (gEnts ρ eV) ++ xLeaf.map (fun _ => []) ++
    (List.range' 0 4).map fun w => (List.range 8).map fun r => eS (8 * w + r)

/-- **The entries `main_loop2`'s free `KECCAK`s take**, in event order: the randomizer's `eR`, each chain's
value's whose digit is below `3`, the path's siblings'. -/
noncomputable def xFe (ρ : XName → E) (eR : List E) (eV eS : ℕ → List E) : List (List E) :=
  [eR] ++ (List.range 72).flatMap (fun i => if xDigit ρ i < 3 then [eV i] else []) ++ (List.range 32).map eS

theorem flatten_map_eq {α β : Type} (f : α → List β) : ∀ l : List α, (l.map f).flatten = l.flatMap f
  | [] => rfl
  | x :: l => by rw [List.map_cons, List.flatten_cons, List.flatMap_cons, flatten_map_eq f l]

theorem map_eq_flatMap {α β : Type} (f : α → β) : ∀ l : List α, l.map f = l.flatMap fun x => [f x]
  | [] => rfl
  | x :: l => by rw [List.map_cons, List.flatMap_cons, map_eq_flatMap f l]; rfl

theorem flatten_map_nil {α β : Type} : ∀ l : List α, (l.map fun _ => ([] : List β)).flatten = []
  | [] => rfl
  | _ :: l => by rw [List.map_cons, List.flatten_cons, flatten_map_nil l]; rfl

theorem xEss_flatten (ρ : XName → E) (eR : List E) (eV eS : ℕ → List E) :
    (xEss ρ eR eV eS).flatten = xFe ρ eR eV eS := by
  have hg := flatMap_range_mul 4 (fun i => if xDigit ρ i < 3 then [eV i] else []) 18
  have hw := flatMap_range_mul 8 (fun z => [eS z]) 4
  simp only [show (4 : ℕ) * 18 = 72 from rfl, show (8 : ℕ) * 4 = 32 from rfl] at hg hw
  have hA : ((List.range' 0 18).map (gEnts ρ eV)).flatten =
      (List.range 72).flatMap fun i => if xDigit ρ i < 3 then [eV i] else [] := by
    rw [flatten_map_eq, ← List.range_eq_range', ← hg]
    rfl
  have hW : ((List.range' 0 4).map fun w => (List.range 8).map fun r => eS (8 * w + r)).flatten =
      (List.range 32).map eS := by
    rw [flatten_map_eq, ← List.range_eq_range', map_eq_flatMap eS, ← hw]
    exact flatMap_congr' fun w _ => map_eq_flatMap _ _
  rw [xEss, xFe, List.flatten_append, List.flatten_append, List.flatten_append, flatten_map_nil, List.append_nil,
    hA, hW]
  rfl

/-- **`verify_lean_xmss`'s key commands give their entries**, at names satisfying its commands and `XmssK`, the
entries' values `XmssK`'s. -/
theorem xmss_cmds_okF (hs : Cmd.SatList rdm ρ xmssRef) (h : XmssK rd ρ pk m R vals sib) {eR : List E}
    {eV eS : ℕ → List E} (hR : hintedValue (eR.getD 0 0) (eR.getD 1 0) 18 = some R)
    (hV : ∀ i < 72, hintedValue ((eV i).getD 0 0) ((eV i).getD 1 0) 18 = some (vals i))
    (hsib : ∀ z < 32, hintedValue ((eS z).getD 0 0) ((eS z).getD 1 0) 18 = some (sib z)) :
    List.Forall₂ (COkF rd ρ) (xmssRef.filter cmdKey) (xEss ρ eR eV eS) := by
  have hS := xmss_setup hs h.can
  rw [xmssRef_key, xPrologue_key, xEss]
  refine List.rel_append (List.rel_append (List.rel_append ?_ ?_) ?_) ?_
  · exact .cons (kOkF_nonfree (by decide))
      (.cons (kOkF_of_v18 (by decide) (by decide) hR (xDig_okS hS h.can h.dig)) .nil)
  · exact forall₂_map fun g hg => lxGroup_okF (fun _ hi => hS.C.pre hi) hS.c00 h.chainTok h.chainEnd hV
      (by simpa using (List.mem_range'_1.mp hg).2)
  · refine List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun c hc => ?_)
    rw [xLeaf_eq] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact kOkF_nonfree (by decide)
    · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc
      exact kOkF_nonfree ((leafFlagsB_field b KeccakFlagBits.free).trans rfl)
  · exact forall₂_map fun w hw => xWindow_okF hS h hsib (by simpa using (List.mem_range'_1.mp hw).2)

/-! ## `main_loop2` -/

theorem noRetList_append : ∀ (a b : List Stmt), Stmt.noRetList (a ++ b) = (Stmt.noRetList a && Stmt.noRetList b)
  | [], _ => by simp [Stmt.noRetList]
  | s :: a, b => by rw [List.cons_append, Stmt.noRetList, Stmt.noRetList, noRetList_append a b, Bool.and_assoc]

/-- `main_loop2`'s check: no `ret`, no `dispatch`, none before it. -/
theorem l2_shapeF : (Stmt.noRetList xSeg && xSeg.all notDispatch &&
    ((fn% «main_loop2»).body.take xPP).all notDispatch) = true := by
  decide +kernel

/-- **`main_loop2`'s `KECCAK`s are exact, its free ones with the entries `xFe`**: on a node whose path holds on a
reader `rdm` of the memory, whose names' words satisfy `XmssK` on the table of `rd`, the entries' values its
randomizer, chain values and siblings. -/
theorem main_loop2_keccakExactF {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «main_loop2»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (h : XmssK rd (xMap.rho σ) pk m R vals sib) {eR : List E} {eV eS : ℕ → List E}
    (hR : hintedValue (eR.getD 0 0) (eR.getD 1 0) 18 = some R)
    (hV : ∀ i < 72, hintedValue ((eV i).getD 0 0) ((eV i).getD 1 0) 18 = some (vals i))
    (hsib : ∀ z < 32, hintedValue ((eS z).getD 0 0) ((eS z).getD 1 0) 18 = some (sib z)) :
    KeccakExactAtF coreProgram rd fn_idx% «main_loop2» σ (xFe (xMap.rho σ) eR eV eS) := by
  refine ⟨main_loop2_keccakExact hw hes h, ?_⟩
  have hev : (Memory.Tree.node fn_idx% «main_loop2» σ [] []).events coreProgram = es := by
    unfold Tree.events
    simp only [Tree.name, Tree.val, find_main_loop2_k, hw]
  rw [hev, ← xEss_flatten]
  obtain ⟨hflat, h0, h2, hnr, -⟩ := l2_shape
  have hF := l2_shapeF
  simp only [Bool.and_eq_true] at hF
  obtain ⟨⟨hnrS, hdS⟩, hdP⟩ := hF
  have hb := holdsList_of_ret hw hes False
  have hb2 : Stmt.HoldsList (fun _ _ _ => True) rdm σ (xSeg ++ (fn% «main_loop2»).body.drop xEndPos) False
      fun _ => True := by
    have := hb
    rw [l2_split, holdsList_append, holdsList_noRet _ hnr] at this
    exact this.2
  have hK0 : xMap.Known σ 0 := ⟨fun _ _ => Map.rho_owner (m := xMap) x_distinct σ, fun k hk => by simp at hk⟩
  obtain ⟨hK, -⟩ := Map.uses_fwd (m := xMap) x_pre.1 hK0
  have hb' : Stmt.HoldsList (fun _ _ _ => True) rdm σ
      ((cutAt xCuts xSeg).flatten ++ (fn% «main_loop2»).body.drop xEndPos) False fun _ => True := by
    rw [flatten_cutAt]; exact hb2
  have f := segs_link xK0 _ _ x_segsLink hK hb'
  rw [flatten_cutAt, flatten_cutAt] at f
  have hok := xmss_cmds_okF (xmss_fwd hb2).2.1 h hR hV hsib
  have hsplit := l2_split
  rw [← List.append_assoc] at hsplit
  rw [hsplit] at hflat hw
  rw [List.all_append] at hflat
  simp only [Bool.and_eq_true] at hflat
  refine freeOk_of_walk hflat.1 (by rw [List.all_append, hdP, hdS]; rfl)
    (by rw [noRetList_append, hnr, hnrS]; rfl) hflat.2 h2 hw
    (by rw [List.filter_append, h0, List.nil_append]; exact f) hok

end
end LeanVM.Guest.B1.Sig
