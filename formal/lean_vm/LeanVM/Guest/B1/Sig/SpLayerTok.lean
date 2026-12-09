/-
  LeanVM.Guest.B1.Sig.SpLayerTok

  `sp_layer`'s token values decorated by their terms: the states `SpLayerKT` asks, on every reader naming the path's
  token values so.
-/

module

public import LeanVM.Guest.B1.Sig.XmssTok
public import LeanVM.Guest.B1.Sig.SpLayerHonestK
public import LeanVM.Guest.B1.Sig.SpLayerKeccakF
import LeanVM.Guest.B1.Sig.SpLayerLinks4
import LeanVM.Guest.B1.Sig.SpLayerLinksAll
import LeanVM.Guest.B1.Sig.SphincsAt
import LeanVM.Guest.CoreMode.Fam.RefKinds

/-!
# `sp_layer`'s token states

`slTokSt P L T lf ρ Sin vals sib x`: the state of the token name `x` of a layer as `SpLayerKT` asks it (a chain's
`ctk g v n`, the key's and the window's `tk n`, the incoming token `dt 2` the state `Sin`); `slS` of a term.

`sp_layer_run`: on a path of `sp_layer` naming each token value `p` by `S (slMap.h p)`, every key command of
`spLayerRef` runs with its token outputs' states (`CRun`). `spLayerKT_of_run`: from that, with `S = slS` at names'
words equal on `slKNames`, its incoming token naming `Sin` and `Sin`'s value the incoming one, `SpLayerKT` holds.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

/-- **The state of a layer's token name** as `SpLayerKT` asks it. -/
noncomputable def slTokSt (P : Sphincs.PublicParameter) (L : Sphincs.Layer) (T : Sphincs.TreeIndex)
    (lf : Sphincs.TreeLeafIndex) (ρ : XName → E) (Sin : KeccakState) (vals sib : ℕ → Vector UInt8 18) :
    XName → KeccakState
  | .tk n => if n < 12 then spLeafState P L T lf ρ (n - 2)
      else spNodeState P L T lf (xWin ρ 0) (spLeafState P L T lf ρ 9) sib (n - 11)
  | .ctk g v n => match chainTokAt v n with
    | some (c, k) => kstate (spChainPre P L T lf (4 * g + c) (byteDigit v c + k))
        (cval (spChainPre P L T lf (4 * g + c)) (byteDigit v c) (vals (4 * g + c)).toList k)
    | none => zeroState
  | .dt n => if n = 2 then Sin else zeroState
  | _ => zeroState

/-- `slTokSt` of a name, `zeroState` off a name. -/
noncomputable def slS (P : Sphincs.PublicParameter) (L : Sphincs.Layer) (T : Sphincs.TreeIndex)
    (lf : Sphincs.TreeLeafIndex) (ρ : XName → E) (Sin : KeccakState) (vals sib : ℕ → Vector UInt8 18) :
    Tm XName → KeccakState
  | .v x => slTokSt P L T lf ρ Sin vals sib x
  | _ => zeroState

variable {ρ ρ' : XName → E} {rd : Reader} {P : Sphincs.PublicParameter} {L : Sphincs.Layer}
  {T : Sphincs.TreeIndex} {lf : Sphincs.TreeLeafIndex} {Sin : KeccakState} {vin : List UInt8}
  {vals sib : ℕ → Vector UInt8 18}

theorem spLeafState_congr (h : ∀ x ∈ slKNames, ρ' x = ρ x) (b : ℕ) :
    spLeafState P L T lf ρ' b = spLeafState P L T lf ρ b := by
  have est : xStreamCells ρ' = xStreamCells ρ := by
    unfold xStreamCells
    refine List.map_congr_left fun k hk => ?_
    have hk := List.mem_range.mp hk
    unfold stCell
    split_ifs
    · rfl
    · rfl
    · exact h _ (by simp [slKNames]; omega)
  unfold spLeafState leafMsg
  rw [est]

/-- **`SpLayerKT` from the commands' runs.** -/
theorem spLayerKT_of_run
    (hrun : ∀ c ∈ spLayerRef.body.filter cmdKey, CRun rd ρ' (slS P L T lf ρ Sin vals sib) (fun _ => False) c)
    (hd : ∀ x ∈ slKNames, ρ' x = ρ x) (htok : rd.TokenOf (ρ' (.dt 2)) Sin) (hin : outputValue Sin = vin) :
    SpLayerKT rd ρ' P L T lf Sin vin vals sib := by
  have hkey := spLayerRef_key
  have hwin : xWin ρ' 0 = xWin ρ 0 := by unfold xWin; rw [hd _ (by simp [slKNames])]
  refine ⟨htok, hin, fun i hi k hk => ?_, fun b hb => ?_, fun r hr => ?_⟩
  · -- a chain's token: its row in the arm its group takes
    have hg : i / 4 < 18 := by omega
    have hmemg : Cmd.match_ (.v (.grp (i / 4))) ((List.range 256).map (lxGroup (i / 4))) ∈
        spLayerRef.body.filter cmdKey := by
      rw [hkey]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨i / 4, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩)))
    obtain ⟨j, hj, hx, hall⟩ := run_arm (hrun _ hmemg)
    have harm : xArm ρ' (i / 4) = j := logG_of_addr hj hx
    have hdig : xDigit ρ' i = byteDigit j (i % 4) := by rw [xDigit, harm]
    rw [hdig] at hk ⊢
    rw [harm]
    have hc4 : i % 4 < 4 := Nat.mod_lt _ (by decide)
    have hi4 : 4 * (i / 4) + i % 4 = i := Nat.div_add_mod i 4
    have hin' : ∀ c, c ∈ lxChain (i / 4) j (tokStart j (i % 4)) i (byteDigit j (i % 4)) → cmdKey c = true →
        c ∈ (lxGroup (i / 4) j).filter cmdKey := by
      intro c hc hk'
      refine List.mem_filter.mpr ⟨?_, hk'⟩
      rw [lxGroup, unroll_def]
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨i % 4, List.mem_range'_1.mpr ⟨by omega, by omega⟩, ?_⟩)
      rw [hi4]; exact hc
    have hst : slTokSt P L T lf ρ Sin vals sib (.ctk (i / 4) j (tokStart j (i % 4) + 2 + k)) =
        kstate (spChainPre P L T lf i (byteDigit j (i % 4) + k))
          (cval (spChainPre P L T lf i) (byteDigit j (i % 4)) (vals i).toList k) := by
      simp only [slTokSt, chainTokAt_of hj hc4 hk, hi4]
    rw [← hst]
    set d := byteDigit j (i % 4) with hdd
    set t := tokStart j (i % 4)
    have hd2 : d ≠ 2 := by omega
    have hd3 : d ≠ 3 := by omega
    rcases Nat.lt_or_ge k 1 with hk0 | hk1
    · obtain rfl : k = 0 := by omega
      have hc : Cmd.keccak chainMsgs kLast [.v (.ctk (i / 4) j t), .v (.ctk (i / 4) j (t + 1)),
          .v (.ctk (i / 4) j (t + 2))] (chainImm i d)
          (.ofBits { odd := true, more := true, kp := true, start := true }) ∈ lxChain (i / 4) j t i d := by
        simp only [lxChain, hd2, hd3, ↓reduceIte]
        exact List.mem_cons_self
      exact hall _ (hin' _ hc rfl) (by decide) _ rfl
    · obtain rfl : k = 1 := by omega
      obtain hd0 : d = 0 := by omega
      have hc : Cmd.keccak chainMsgs (.v (.ctk (i / 4) j (t + 2))) [.v (.ctk (i / 4) j (t + 1)),
          .v (.ctk (i / 4) j (t + 2)), .v (.ctk (i / 4) j (t + 3))] (chainImm i 1)
          (.ofBits { odd := true, more := true, kp := true, chain := true }) ∈ lxChain (i / 4) j t i d := by
        simp only [lxChain, hd0]
        refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨1, by simp, ?_⟩)
        simp
      exact hall _ (hin' _ hc rfl) (by decide) _ rfl
  · -- a key block's token
    have hst : slTokSt P L T lf ρ Sin vals sib (.tk (b + 2)) = spLeafState P L T lf ρ' b := by
      simp only [slTokSt, show b + 2 < 12 by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [spLeafState_congr hd]
    rw [← hst]
    have hL : ∀ c ∈ xLeaf, c ∈ spLayerRef.body.filter cmdKey := fun c hc => by
      rw [hkey]; exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hc))
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · have hc : Cmd.keccak leafMsgs0 (.v (.st 5)) [.v (.tk 0), .v (.tk 1), .v (.tk 2)] 0 leafFlags0 ∈ xLeaf := by
        rw [xLeaf_eq]; exact List.mem_cons_self
      exact hrun _ (hL _ hc) (by decide) _ rfl
    · have hc : Cmd.keccak (leafMsgsB b) (.v (.tk (b + 1))) [.v (.tk b), .v (.tk (b + 1)), .v (.tk (b + 2))] 0
          (leafFlagsB b) ∈ xLeaf := by
        rw [xLeaf_eq]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, List.mem_range'_1.mpr ⟨hb0, by omega⟩, rfl⟩)
      exact hrun _ (hL _ hc) ((leafFlagsB_field b KeccakFlagBits.more).trans rfl) _ rfl
  · -- a node's token: its row in the arm the window takes
    have hmemw : Cmd.match_ (.v (.win 0)) ((List.range 256).map spNodesArm) ∈ spLayerRef.body.filter cmdKey := by
      rw [hkey]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨j, hj, -, hall⟩ := run_arm (hrun _ hmemw)
    have hst : slTokSt P L T lf ρ Sin vals sib (.tk (r + 12)) =
        spNodeState P L T lf (xWin ρ' 0) (spLeafState P L T lf ρ' 9) sib (r + 1) := by
      simp only [slTokSt, show ¬ r + 12 < 12 by omega, ↓reduceIte]
      rw [hwin, spLeafState_congr hd, show r + 12 - 11 = r + 1 by omega]
    rw [← hst]
    have hc : spNode j (r + 1) ∈ (spNodesArm j).filter cmdKey := by
      refine List.mem_filter.mpr ⟨?_, by rw [spNode_eq]; rfl⟩
      rw [spNodesArm, unroll_def]
      exact List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨r + 1, List.mem_range'_1.mpr ⟨by omega, by omega⟩, List.mem_singleton_self _⟩)
    have h := hall _ hc
    rw [spNode_eq] at h
    exact h (spNodeBits_facts _ r).2.2.2.2.1 (.v (.tk (r + 12))) rfl

/-- **`spLayerRef`'s key commands run with their token outputs' states** on a returning path of `sp_layer` that
names each token value `p` by `S (slMap.h p)`. -/
theorem sp_layer_run {rdm : Reader} {σ : Val} {es : List Ev} {vs : List V} {S : Tm XName → KeccakState}
    (hw : walk σ (fn% «sp_layer»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (ht : ∀ p, guestTk fn_idx% «sp_layer» p = true → (∃ e ∈ es, p ∈ e.uses) → rd.TokenOf (σ p) (S (slMap.h p))) :
    ∀ c ∈ spLayerRef.body.filter cmdKey, CRun rd (slMap.rho σ) S (fun _ => False) c := by
  have hw0 := hw
  have hb := holdsList_of_ret hw hes False
  have hK0 : slMap.Known σ 0 :=
    ⟨fun _ _ => Map.rho_owner (m := slMap) sl_distinct σ, fun k hk => by simp at hk⟩
  obtain ⟨hK, -⟩ := Map.uses_fwd (m := slMap) sl_params.1 hK0
  have hb' : Stmt.HoldsList (fun _ _ _ => True) rdm σ (cutAt slCuts Fn.«sp_layer».core.body).flatten False
      fun _ => True := by
    rw [flatten_cutAt]; exact hb
  obtain ⟨a1, a2, hab, f⟩ := pieces_linkS slK0 _ _ sl_pieces hK hb'
  rw [flatten_cutAt] at hab f
  have h2 : a2.filter stmtKey = [] := by
    have hl := f.length_eq
    have e := congrArg (fun l => (l.filter stmtKey).length) hab
    simp only [List.filter_append, List.length_append] at e
    rw [sl_flat.2, hl, spLayerRef_key_length] at e
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hkeys : Fn.«sp_layer».core.body.filter stmtKey = a1.filter stmtKey := by
    rw [hab, List.filter_append, h2, List.append_nil]
  have hS := sl_shapeF
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hS
  obtain ⟨⟨hnr, hnd⟩, hlast⟩ := hS
  have hsplit : Fn.«sp_layer».core.body = Fn.«sp_layer».core.body.dropLast ++
      Fn.«sp_layer».core.body.drop (Fn.«sp_layer».core.body.length - 1) := by
    rw [List.dropLast_eq_take, List.take_append_drop]
  have hfl := sl_flat.1
  rw [hsplit, List.all_append, Bool.and_eq_true] at hfl
  have hk1 : Fn.«sp_layer».core.body.dropLast.filter stmtKey = a1.filter stmtKey := by
    rw [← hkeys]
    conv_rhs => rw [hsplit]
    rw [List.filter_append, hlast, List.append_nil]
  rw [show (fn% «sp_layer»).body = Fn.«sp_layer».core.body from rfl, hsplit] at hw
  have hmem := List.mem_of_find?_eq_some find_sp_layer_k
  have hid : (fn% «sp_layer»).id = fn_idx% «sp_layer» := by simpa using List.find?_some find_sp_layer_k
  refine cRun_of_walk (tkf := guestTk fn_idx% «sp_layer») hfl.1 hnd hnr hw (hk1 ▸ forall₂_fst f)
    (hk1 ▸ forall₂_snd f) ?_ ht (fun _ _ _ _ _ _ h => h.elim)
  intro msgs tok outs imm fl he hm
  have := (coreProgram_keccakKinds _ hmem σ es vs hw0 msgs tok outs imm fl he).1 hm
  rwa [hid] at this

end
end LeanVM.Guest.B1.Sig
