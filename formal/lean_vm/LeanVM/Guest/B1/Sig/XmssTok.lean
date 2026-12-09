/-
  LeanVM.Guest.B1.Sig.XmssTok

  `main_loop2`'s token values decorated by their terms: the states `XmssKT` asks, on every reader naming the path's
  token values so.
-/

module

public import LeanVM.Guest.B1.Sig.LinkTok
public import LeanVM.Guest.B1.Sig.XmssHonestK
public import LeanVM.Guest.B1.Sig.XmssKeccakF
public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs
import LeanVM.Guest.B1.Sig.XmssLinks5
import LeanVM.Guest.CoreMode.Fam.RefKinds

/-!
# `main_loop2`'s token states

`xTokSt P ρ vals sib x`: the state of the token name `x` (a chain's `ctk g v n`, the key's and the path's `tk n`)
as `XmssKT` asks it, from the names' words `ρ` and the chains' values and siblings; `xS` of a term, `zeroState` off
a name. A chain's token `n` of arm `v` is its chain `c`'s `k`-th (`chainTokAt`, `chainTokAt_of`).

`main_loop2_run`: on a path of `main_loop2` naming each token value `p` by `S (xMap.h p)`, every key command of
`verify_lean_xmss` runs with its token outputs' states (`CRun`). `xmssKT_of_run`: from that, with `S = xS` at names'
words equal on `xKNames`, the token fields `XmssKT` hold.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## The states -/

/-- Chain `c`'s `k`-th token of arm `v`, at the token number `n`. -/
def chainTokAt (v n : ℕ) : Option (ℕ × ℕ) :=
  ((List.range 4).flatMap fun c => (List.range 2).filterMap fun k =>
    if byteDigit v c + k < 2 ∧ tokStart v c + 2 + k = n then some (c, k) else none).head?

theorem chainTokAt_all : ((List.range 256).all fun v => (List.range 4).all fun c => (List.range 2).all fun k =>
    !decide (byteDigit v c + k < 2) || chainTokAt v (tokStart v c + 2 + k) == some (c, k)) = true := by
  decide +kernel

theorem chainTokAt_of {v c k : ℕ} (hv : v < 256) (hc : c < 4) (hk : byteDigit v c + k < 2) :
    chainTokAt v (tokStart v c + 2 + k) = some (c, k) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp chainTokAt_all v (List.mem_range.mpr hv))
    c (List.mem_range.mpr hc)) k (List.mem_range.mpr (by omega))
  simpa [hk] using h

/-- **The state of a token name** as `XmssKT` asks it: a chain's token its row's state from the chain's value, the
key's `tk n` its block's state, the path's its node's. -/
noncomputable def xTokSt (P : HashSig.PublicParameter) (ρ : XName → E) (vals sib : ℕ → Vector UInt8 18) :
    XName → KeccakState
  | .tk n => if n < 12 then xLeafState P ρ (n - 2) else xNodeState P (xIdx ρ) (xLeafState P ρ 9) sib (n - 11)
  | .ctk g v n => match chainTokAt v n with
    | some (c, k) => kstate (chainPre P (xIdx ρ) (4 * g + c) (byteDigit v c + k))
        (cval (chainPre P (xIdx ρ) (4 * g + c)) (byteDigit v c) (vals (4 * g + c)).toList k)
    | none => zeroState
  | _ => zeroState

/-- `xTokSt` of a name, `zeroState` off a name. -/
noncomputable def xS (P : HashSig.PublicParameter) (ρ : XName → E) (vals sib : ℕ → Vector UInt8 18) :
    Tm XName → KeccakState
  | .v x => xTokSt P ρ vals sib x
  | _ => zeroState

/-! ## The data the states read -/

variable {ρ ρ' : XName → E}

theorem xIdx_congr (h : ∀ x ∈ xKNames, ρ' x = ρ x) : xIdx ρ' = xIdx ρ := by
  have hw : ∀ w < 4, xWin ρ' w = xWin ρ w := fun w hw => by
    unfold xWin; rw [h _ (by simp [xKNames]; omega)]
  unfold xIdx
  rw [hw 0 (by omega), hw 1 (by omega), hw 2 (by omega), hw 3 (by omega)]

theorem xLeafState_congr (h : ∀ x ∈ xKNames, ρ' x = ρ x) (P : HashSig.PublicParameter) (b : ℕ) :
    xLeafState P ρ' b = xLeafState P ρ b := by
  have est : xStreamCells ρ' = xStreamCells ρ := by
    unfold xStreamCells
    refine List.map_congr_left fun k hk => ?_
    have hk := List.mem_range.mp hk
    unfold stCell
    split_ifs
    · rfl
    · rfl
    · exact h _ (by simp [xKNames]; omega)
  unfold xLeafState leafMsg
  rw [est, xIdx_congr h]

theorem xDigit_congr (h : ∀ x ∈ xKNames, ρ' x = ρ x) {i : ℕ} (hi : i < 72) : xDigit ρ' i = xDigit ρ i := by
  unfold xDigit xArm; rw [h _ (by simp [xKNames]; omega)]

/-! ## The commands' token outputs -/

variable {rd : Reader} {pk : LeanXmss.PublicKey} {vals sib : ℕ → Vector UInt8 18}

/-- A `match` command's arm, from its run, at the arm its selector's power names. -/
theorem run_arm {X : Type} [DecidableEq X] {ρ' : X → E} {tc : Tm X} {n : ℕ} {f : ℕ → List (Cmd X)}
    {S : Tm X → KeccakState} {T : Tm X → Prop} (h : CRun rd ρ' S T (.match_ tc ((List.range n).map f))) :
    ∃ j < n, tc.eval ρ' = ofK (addressOfIndex j) ∧ ∀ c ∈ (f j).filter cmdKey, CTok rd ρ' S c := by
  obtain ⟨j, hj, hx, hall⟩ := h
  simp only [List.length_map, List.length_range] at hj
  refine ⟨j, hj, hx, fun c hc => hall c ?_⟩
  simpa using hc

theorem logG_of_addr {x : E} {j : ℕ} (hj : j < 256) (hx : x = ofK (addressOfIndex j)) : logG x 256 = j :=
  logG_eq hj (by norm_num) hx

/-- **`XmssKT` from the commands' runs**: the chains' rows of the arms the groups take, the key's blocks and the
path's nodes of the arms the windows take write their tokens with the states `xS` names, which are `XmssKT`'s at
names' words equal on `xKNames`. -/
theorem xmssKT_of_run
    (hrun : ∀ c ∈ xmssRef.filter cmdKey, CRun rd ρ' (xS pk.fields.parameter ρ vals sib) (fun _ => False) c)
    (hd : ∀ x ∈ xKNames, ρ' x = ρ x) : XmssKT rd ρ' pk vals sib := by
  have hidx := xIdx_congr hd
  refine ⟨fun i hi k hk => ?_, fun b hb => ?_, fun z hz => ?_⟩
  · -- a chain's token: its row in the arm its group takes
    have hg : i / 4 < 18 := by omega
    obtain ⟨j, hj, hx, hall⟩ := run_arm (hrun _ (List.mem_of_getElem? (xmssRef_key_grp hg)))
    have harm : xArm ρ' (i / 4) = j := logG_of_addr hj hx
    have hdig : xDigit ρ' i = byteDigit j (i % 4) := by rw [xDigit, harm]
    rw [hdig] at hk ⊢
    rw [harm]
    have hc4 : i % 4 < 4 := Nat.mod_lt _ (by decide)
    have hi4 : 4 * (i / 4) + i % 4 = i := Nat.div_add_mod i 4
    have hin : ∀ c, c ∈ lxChain (i / 4) j (tokStart j (i % 4)) i (byteDigit j (i % 4)) → cmdKey c = true →
        c ∈ (lxGroup (i / 4) j).filter cmdKey := by
      intro c hc hk'
      refine List.mem_filter.mpr ⟨?_, hk'⟩
      rw [lxGroup, unroll_def]
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨i % 4, List.mem_range'_1.mpr ⟨by omega, by omega⟩, ?_⟩)
      rw [hi4]; exact hc
    have hst : xTokSt pk.fields.parameter ρ vals sib (.ctk (i / 4) j (tokStart j (i % 4) + 2 + k)) =
        kstate (chainPre pk.fields.parameter (xIdx ρ') i (byteDigit j (i % 4) + k))
          (cval (chainPre pk.fields.parameter (xIdx ρ') i) (byteDigit j (i % 4)) (vals i).toList k) := by
      simp only [xTokSt, chainTokAt_of hj hc4 hk, hi4, hidx]
    rw [← hst]
    set d := byteDigit j (i % 4) with hdd
    set t := tokStart j (i % 4)
    have hd2 : d ≠ 2 := by omega
    have hd3 : d ≠ 3 := by omega
    rcases Nat.lt_or_ge k 1 with hk0 | hk1
    · -- the `start` row
      obtain rfl : k = 0 := by omega
      have hc : Cmd.keccak chainMsgs kLast [.v (.ctk (i / 4) j t), .v (.ctk (i / 4) j (t + 1)),
          .v (.ctk (i / 4) j (t + 2))] (chainImm i d)
          (.ofBits { odd := true, more := true, kp := true, start := true }) ∈ lxChain (i / 4) j t i d := by
        simp only [lxChain, hd2, hd3, ↓reduceIte]
        exact List.mem_cons_self
      exact hall _ (hin _ hc rfl) (by decide) _ rfl
    · -- the first `chain` row
      obtain rfl : k = 1 := by omega
      obtain hd0 : d = 0 := by omega
      have hc : Cmd.keccak chainMsgs (.v (.ctk (i / 4) j (t + 2))) [.v (.ctk (i / 4) j (t + 1)),
          .v (.ctk (i / 4) j (t + 2)), .v (.ctk (i / 4) j (t + 3))] (chainImm i 1)
          (.ofBits { odd := true, more := true, kp := true, chain := true }) ∈ lxChain (i / 4) j t i d := by
        simp only [lxChain, hd0]
        refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨1, by simp, ?_⟩)
        simp
      exact hall _ (hin _ hc rfl) (by decide) _ rfl
  · -- a key block's token
    have hst : xTokSt pk.fields.parameter ρ vals sib (.tk (b + 2)) = xLeafState pk.fields.parameter ρ' b := by
      simp only [xTokSt, show b + 2 < 12 by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [xLeafState_congr hd]
    rw [← hst]
    have hkey := xmssRef_key
    have hL : ∀ c ∈ xLeaf, c ∈ xmssRef.filter cmdKey := fun c hc => by
      rw [hkey]; exact List.mem_append_left _ (List.mem_append_right _ hc)
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · have hc : Cmd.keccak leafMsgs0 (.v (.st 5)) [.v (.tk 0), .v (.tk 1), .v (.tk 2)] 0 leafFlags0 ∈ xLeaf := by
        rw [xLeaf_eq]; exact List.mem_cons_self
      exact hrun _ (hL _ hc) (by decide) _ rfl
    · have hc : Cmd.keccak (leafMsgsB b) (.v (.tk (b + 1))) [.v (.tk b), .v (.tk (b + 1)), .v (.tk (b + 2))] 0
          (leafFlagsB b) ∈ xLeaf := by
        rw [xLeaf_eq]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, List.mem_range'_1.mpr ⟨hb0, by omega⟩, rfl⟩)
      exact hrun _ (hL _ hc) ((leafFlagsB_field b KeccakFlagBits.more).trans rfl) _ rfl
  · -- a node's token: its row in the arm its window takes
    have hw : z / 8 < 4 := by omega
    obtain ⟨j, hj, -, hall⟩ := run_arm (hrun _ (List.mem_of_getElem? (xmssRef_key_win hw)))
    have hn : ¬ (z / 8 = 3 ∧ z % 8 = 7) := by omega
    have hz : 10 + 8 * (z / 8) + z % 8 + 2 = z + 12 := by omega
    have hst : xTokSt pk.fields.parameter ρ vals sib (.tk (z + 12)) =
        xNodeState pk.fields.parameter (xIdx ρ') (xLeafState pk.fields.parameter ρ' 9) sib (z + 1) := by
      simp only [xTokSt, show ¬ z + 12 < 12 by omega, ↓reduceIte]
      rw [xIdx_congr hd, xLeafState_congr hd, show z + 12 - 11 = z + 1 by omega]
    rw [← hst]
    have hc : xNode (z / 8) j (z % 8) ∈ (xWindowArm (z / 8) j).filter cmdKey := by
      refine List.mem_filter.mpr ⟨?_, by rw [xNode_eq]; rfl⟩
      rw [xWindowArm, unroll_def]
      exact List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨z % 8, List.mem_range'_1.mpr ⟨by omega, by omega⟩, List.mem_singleton_self _⟩)
    have h := hall _ hc
    rw [xNode_eq] at h
    have hmore : (KeccakFlags.ofBits (nodeBits (z / 8) j (z % 8))).more = true := by
      rw [show (KeccakFlags.ofBits (nodeBits (z / 8) j (z % 8))).more = (nodeBits (z / 8) j (z % 8)).more from
        nodeFlags_field (·.more)]
      unfold nodeBits
      split
      · exact absurd ‹_› hn
      · rfl
    refine h hmore (.v (.tk (z + 12))) ?_
    unfold nodeOuts
    split
    · exact absurd ‹_› hn
    · rw [← hz]; rfl

/-! ## `main_loop2`'s path -/

/-- **`verify_lean_xmss`'s key commands run with their token outputs' states** on a returning path of
`main_loop2` that names each token value `p` by `S (xMap.h p)`. -/
theorem main_loop2_run {rdm : Reader} {σ : Val} {es : List Ev} {vs : List V} {S : Tm XName → KeccakState}
    (hw : walk σ (fn% «main_loop2»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (ht : ∀ p, guestTk fn_idx% «main_loop2» p = true → (∃ e ∈ es, p ∈ e.uses) → rd.TokenOf (σ p) (S (xMap.h p))) :
    ∀ c ∈ xmssRef.filter cmdKey, CRun rd (xMap.rho σ) S (fun _ => False) c := by
  have hw0 := hw
  obtain ⟨hflat, h0, -, hnr, -⟩ := l2_shape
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
  have fs := segs_syn (m := xMap) xK0 _ _ x_segsLink
  rw [flatten_cutAt, flatten_cutAt] at f fs
  have hsplit := l2_split
  rw [← List.append_assoc] at hsplit
  rw [hsplit] at hflat hw
  rw [List.all_append] at hflat
  simp only [Bool.and_eq_true] at hflat
  have hkey : ((fn% «main_loop2»).body.take xPP ++ xSeg).filter stmtKey = xSeg.filter stmtKey := by
    rw [List.filter_append, h0, List.nil_append]
  have hmem := List.mem_of_find?_eq_some find_main_loop2_k
  have hid : (fn% «main_loop2»).id = fn_idx% «main_loop2» := by simpa using List.find?_some find_main_loop2_k
  refine cRun_of_walk (tkf := guestTk fn_idx% «main_loop2») hflat.1 (by rw [List.all_append, hdP, hdS]; rfl)
    (by rw [noRetList_append, hnr, hnrS]; rfl) hw (hkey ▸ f) (hkey ▸ fs) ?_ ht
    (fun _ _ _ _ _ _ h => h.elim)
  intro msgs tok outs imm fl he hm
  have := (coreProgram_keccakKinds _ hmem σ es vs hw0 msgs tok outs imm fl he).1 hm
  rwa [hid] at this

end
end LeanVM.Guest.B1.Sig
