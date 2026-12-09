/-
  LeanVM.Guest.B1.Sig.SphincsTok

  `main_loop3`'s token values decorated by their terms: the states `SphKT` asks, on every reader naming the path's
  token values so.
-/

module

public import LeanVM.Guest.B1.Sig.XmssTok
public import LeanVM.Guest.B1.Sig.SphincsHonestK
public import LeanVM.Guest.B1.Sig.SphincsKeccakF
import LeanVM.Guest.B1.Sig.SphincsLinks2
import LeanVM.Guest.B1.Sig.SphincsAt
import LeanVM.Guest.CoreMode.Fam.RefKinds

/-!
# `main_loop3`'s token states

`sphTokSt P idx secs fsib ρ S0 S1 Sl v0 x`: the state of `main_loop3`'s token name `x` as `SphKT` asks it (a FORS
tree's `ftk ch n`, the FORS key's `fk n`, the top tree's first node's `tt h n`), the layers' returned tokens `t 0`,
`t 1`, `t 2` the states `S0`, `S1`, `Sl`; `sphS` of a term. `tRetB`: a layer's returned token's term.

`main_loop3_run`: on a path of `main_loop3` naming each token value `p` by `S (sphMap.h p)`, every key command of
`sphincsRef` runs with its token outputs' states, a layer's call with its returned token's (`CRun`).
`sphKT_of_run`: from that, with `S = sphS` at names' words equal on `sphKNames`, `SphKT` holds.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

/-- A layer's returned token's term: `t 0`, `t 1` or `t 2`. -/
def tRetB (t : Tm SphName) : Bool := t.eqb (.v (.t 0)) || t.eqb (.v (.t 1)) || t.eqb (.v (.t 2))

/-- **The state of `main_loop3`'s token name** as `SphKT` asks it, the layers' returned tokens `S0`, `S1`, `Sl`. -/
noncomputable def sphTokSt (P : Sphincs.PublicParameter) (idx : Sphincs.Index) (secs : ℕ → Vector UInt8 18)
    (fsib : ℕ → ℕ → Vector UInt8 18) (ρ : SphName → E) (S0 S1 Sl : KeccakState) (v0 : Vector UInt8 18) :
    SphName → KeccakState
  | .ftk ch n => if h : ch < spTrees then spForsState P idx ⟨ch, h⟩ (spForsLeaf ρ ch) (secs ch) (fsib ch) (n - 2)
      else zeroState
  | .fk n => spKeyState ρ (n - 2)
  | .t l => if l = 0 then S0 else if l = 1 then S1 else Sl
  | .tt h _ => spTop9 P h Sl v0
  | _ => zeroState

/-- `sphTokSt` of a name, `zeroState` off a name. -/
noncomputable def sphS (P : Sphincs.PublicParameter) (idx : Sphincs.Index) (secs : ℕ → Vector UInt8 18)
    (fsib : ℕ → ℕ → Vector UInt8 18) (ρ : SphName → E) (S0 S1 Sl : KeccakState) (v0 : Vector UInt8 18) :
    Tm SphName → KeccakState
  | .v x => sphTokSt P idx secs fsib ρ S0 S1 Sl v0 x
  | _ => zeroState

variable {ρ ρ' : SphName → E} {rd : Reader} {P : Sphincs.PublicParameter} {idx : Sphincs.Index}
  {secs : ℕ → Vector UInt8 18} {fsib : ℕ → ℕ → Vector UInt8 18} {S0 S1 Sl : KeccakState} {lv : List UInt8}
  {v0 : Vector UInt8 18}

theorem spForsLeaf_congr (h : ∀ x ∈ sphKNames, ρ' x = ρ x) {ch : ℕ} (hch : ch < spTrees) :
    spForsLeaf ρ' ch = spForsLeaf ρ ch := by
  have efw : ∀ i < 2 * spTrees, spFw ρ' i = spFw ρ i := fun i hi => by
    unfold spFw; rw [h _ (by simp [sphKNames]; omega)]
  unfold spForsLeaf; rw [efw _ (by omega), efw _ (by omega)]

theorem spKeyState_congr (h : ∀ x ∈ sphKNames, ρ' x = ρ x) : ∀ b, b < 5 → spKeyState ρ' b = spKeyState ρ b
  | 0, _ => by
    have hR : 32 ≤ spRoots := by decide
    have e : spKeyMsgs0.map (Tm.eval ρ') = spKeyMsgs0.map (Tm.eval ρ) := by
      refine List.map_congr_left fun t ht => ?_
      simp only [spKeyMsgs0, List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil,
        or_false] at ht
      rcases ht with (rfl | rfl | rfl) | ⟨j, hj, rfl⟩
      · exact h _ (by simp [sphKNames])
      · exact h _ (by simp [sphKNames])
      · simp only [Tm.eval]; rw [h _ (by simp [sphKNames])]
      · exact h _ (by simp [sphKNames]; omega)
    simp only [spKeyState, e]
  | b + 1, hb => by
    have hR : 32 ≤ spRoots := by decide
    have e : (spKeyMsgsB (b + 1)).map (Tm.eval ρ') = (spKeyMsgsB (b + 1)).map (Tm.eval ρ) := by
      unfold spKeyMsgsB
      split
      · rfl
      · rename_i hb4
        refine List.map_congr_left fun t ht => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
        have hj := List.mem_range.mp hj
        exact h _ (by simp [sphKNames]; omega)
    simp only [spKeyState, e, spKeyState_congr h b (by omega)]

theorem spNodeFlags_more (l : Bool) (s : ℕ) : (spNodeFlags l s).more = true := by
  rw [show (spNodeFlags l s).more = (spNodeFlags l s).toKeccakFlagBits.more from rfl, spNodeFlags_bits]

theorem spKeyFlagsB_more (b : ℕ) : (spKeyFlagsB b).more = true := by
  unfold spKeyFlagsB KeccakFlags.ofBits
  cases (b % 2 == 0) <;> rfl

/-- **`SphKT` from the commands' runs.** -/
theorem sphKT_of_run
    (hrun : ∀ c ∈ sphincsRef.filter cmdKey,
      CRun rd ρ' (sphS P idx secs fsib ρ S0 S1 Sl v0) (fun t => tRetB t = true) c)
    (hd : ∀ x ∈ sphKNames, ρ' x = ρ x) (hSl : outputValue Sl = lv) : SphKT rd ρ' P idx secs fsib Sl lv v0 := by
  have hkey := sphincsRef_key
  refine ⟨fun ch hch z hz => ?_, fun b hb => ?_, ?_, hSl, ?_⟩
  · -- a FORS tree's token: its row in the arm its low or high window takes
    have hst : sphTokSt P idx secs fsib ρ S0 S1 Sl v0 (.ftk ch (z + 2)) =
        spForsState P idx ⟨ch, hch⟩ (spForsLeaf ρ' ch) (secs ch) (fsib ch) z := by
      simp only [sphTokSt, hch, ↓reduceDIte, Nat.add_sub_cancel, spForsLeaf_congr hd hch]
    rw [← hst]
    have hH : spHeight = 2 * spHalf := rfl
    rcases Nat.lt_or_ge spHalf z with hz1 | hz1
    · -- the high window
      have hm : Cmd.match_ (.v (.fw (2 * ch + 1))) ((List.range spArms).map (spForsHigh ch)) ∈
          sphincsRef.filter cmdKey := List.mem_of_getElem? ((sphincsRef_key_fors hch (k := 1) (by omega)).trans rfl)
      obtain ⟨j, -, -, hall⟩ := run_arm (hrun _ hm)
      have hc : Cmd.keccak (spNodeMsgs (.v (.c 1)) (spCellH ch)) (.v (.ftk ch (z + 1)))
          [.v (.ftk ch z), .v (.ftk ch (z + 1)), .v (.ftk ch (z + 2))]
          ((z * 2 ^ 32 + j / 2 ^ (z - spHalf)) * 2 ^ (z + 8 - spHeight))
          (spNodeFlags (j / 2 ^ (z - 1 - spHalf) % 2 == 0) (spHeight - z)) ∈ (spForsHigh ch j).filter cmdKey := by
        refine List.mem_filter.mpr ⟨?_, rfl⟩
        unfold spForsHigh
        refine List.mem_append_left _ (List.mem_map.mpr ⟨z, List.mem_range'_1.mpr ⟨by omega, by omega⟩, ?_⟩)
        simp only [show z ≠ spHeight by omega, ↓reduceIte]
      exact hall _ hc (spNodeFlags_more _ _) _ rfl
    · -- the low window
      have hm : Cmd.match_ (.v (.fw (2 * ch))) ((List.range spArms).map (spForsLow ch)) ∈
          sphincsRef.filter cmdKey := List.mem_of_getElem? ((sphincsRef_key_fors hch (k := 0) (by omega)).trans rfl)
      obtain ⟨j, -, -, hall⟩ := run_arm (hrun _ hm)
      rcases Nat.eq_zero_or_pos z with rfl | hz0
      · have hc : Cmd.keccak (spStartMsgs (spCellL ch)) nLast [.v (.ftk ch 0), .v (.ftk ch 1), .v (.ftk ch 2)]
            (j * 2 ^ (8 - spHalf))
            (.ofBits { odd := true, kp := true, start := true, shift := some (fin8 spHalf), more := true }) ∈
            (spForsLow ch j).filter cmdKey :=
          List.mem_filter.mpr ⟨by unfold spForsLow; exact List.mem_cons_self, rfl⟩
        exact hall _ hc (by decide) _ rfl
      · have hc : Cmd.keccak (spNodeMsgs (.v (.c 1)) (spCellL ch)) (.v (.ftk ch (z + 1)))
            [.v (.ftk ch z), .v (.ftk ch (z + 1)), .v (.ftk ch (z + 2))]
            ((z * 2 ^ 32 + j / 2 ^ z) * 2 ^ (8 - spHalf + z))
            (spNodeFlags (j / 2 ^ (z - 1) % 2 == 0) (spHalf - z)) ∈ (spForsLow ch j).filter cmdKey := by
          refine List.mem_filter.mpr ⟨?_, rfl⟩
          unfold spForsLow
          exact List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_map.mpr ⟨z, List.mem_range'_1.mpr ⟨hz0, by omega⟩, rfl⟩))
        exact hall _ hc (spNodeFlags_more _ _) _ rfl
  · -- the FORS key's tokens
    have hst : sphTokSt P idx secs fsib ρ S0 S1 Sl v0 (.fk (b + 2)) = spKeyState ρ' b := by
      simp only [sphTokSt, Nat.add_sub_cancel, spKeyState_congr hd b hb]
    rw [← hst]
    have hK : ∀ c ∈ spForsKey, c ∈ sphincsRef.filter cmdKey := fun c hc => by
      rw [hkey]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc))
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · have hc : Cmd.keccak spKeyMsgs0 (.v (.root 5)) [.v (.fk 0), .v (.fk 1), .v (.fk 2)] 0 spKeyFlags0 ∈
          spForsKey := by rw [spForsKey_eq']; exact List.mem_cons_self
      exact hrun _ (hK _ hc) (by decide) _ rfl
    · have hc : Cmd.keccak (spKeyMsgsB b) (.v (.fk (b + 1))) [.v (.fk b), .v (.fk (b + 1)), .v (.fk (b + 2))] 0
          (spKeyFlagsB b) ∈ spForsKey := by
        rw [spForsKey_eq']
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, List.mem_range'_1.mpr ⟨hb0, by omega⟩, rfl⟩)
      exact hrun _ (hK _ hc) (spKeyFlagsB_more b) _ rfl
  · -- the last layer's returned token
    have hm := List.mem_of_getElem? ((sphincsRef_key_layer (l := 2) (by omega)).trans (by rw [spLayers_key]; rfl))
    exact hrun _ hm (.v (.t 2)) (by simp) rfl
  · -- the top tree's first node
    have hm := List.mem_of_getElem? sphincsRef_key_top
    obtain ⟨j, hj, hx, hall⟩ := run_arm (hrun _ hm)
    have harm : spTopH ρ' = j := logG_of_addr hj hx
    rw [harm]
    have hc : Cmd.keccak (spNodeMsgs spC2 (nc spTreeType)) (.v (.t 2)) [.v (.tt j 0), .v (.tt j 1), .v (.tt j 2)]
        ((9 * 2 ^ 32 + j / 2 % 2) * 2 ^ 7) (spNodeFlags (j % 2 == 0) 1) ∈ (spTopArm j).filter cmdKey :=
      List.mem_filter.mpr ⟨by unfold spTopArm; exact List.mem_cons_self, rfl⟩
    exact hall _ hc (spNodeFlags_more _ _) _ rfl

/-- `main_loop3`'s check: a layer's call's returned token is a token value. -/
theorem l3_calls : (((fn% «main_loop3»).body.take sphPP ++ sphSeg).all fun s => match s with
    | .call _ _ rets => rets.all fun r => !tRetB (sphMap.h r) || guestTk fn_idx% «main_loop3» r
    | _ => true) = true := by
  decide +kernel

/-- **`sphincsRef`'s key commands run with their token outputs' states** on a returning path of `main_loop3` that
names each token value `p` by `S (sphMap.h p)`. -/
theorem main_loop3_run {rdm : Reader} {σ : Val} {es : List Ev} {vs : List V} {S : Tm SphName → KeccakState}
    (hw : walk σ (fn% «main_loop3»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (ht : ∀ p, guestTk fn_idx% «main_loop3» p = true → (∃ e ∈ es, p ∈ e.uses) → rd.TokenOf (σ p) (S (sphMap.h p))) :
    ∀ c ∈ sphincsRef.filter cmdKey, CRun rd (sphMap.rho σ) S (fun t => tRetB t = true) c := by
  have hw0 := hw
  obtain ⟨hflat, h0, -, hnr, -⟩ := l3_shape
  have hsh := l3_shapeF
  simp only [Bool.and_eq_true] at hsh
  obtain ⟨⟨hnrS, hdS⟩, hdP⟩ := hsh
  have hb := holdsList_of_ret hw hes False
  have hb2 : Stmt.HoldsList (fun _ _ _ => True) rdm σ (sphSeg ++ (fn% «main_loop3»).body.drop sphEndPos) False
      fun _ => True := by
    have := hb
    rw [l3_split, holdsList_append, holdsList_noRet _ hnr] at this
    exact this.2
  have hK0 : sphMap.Known σ 0 :=
    ⟨fun _ _ => Map.rho_owner (m := sphMap) sph_distinct σ, fun k hk => by simp at hk⟩
  obtain ⟨hK, -⟩ := Map.uses_fwd (m := sphMap) sph_pre.1 hK0
  have hb' : Stmt.HoldsList (fun _ _ _ => True) rdm σ
      ((cutAt sphCuts sphSeg).flatten ++ (fn% «main_loop3»).body.drop sphEndPos) False fun _ => True := by
    rw [flatten_cutAt]; exact hb2
  have hSL := segsLink_of sphN _ _ _ (by rw [length_cutAt]; rfl) (by rw [length_cutAt]; rfl)
    fun _ hi => sph_piece_seg hi
  have f := segs_link sphK0 _ _ hSL hK hb'
  have fs := segs_syn (m := sphMap) sphK0 _ _ hSL
  rw [flatten_cutAt, flatten_cutAt] at f fs
  have hsplit := l3_split
  rw [← List.append_assoc] at hsplit
  rw [hsplit] at hflat hw
  rw [List.all_append] at hflat
  simp only [Bool.and_eq_true] at hflat
  have hkey : ((fn% «main_loop3»).body.take sphPP ++ sphSeg).filter stmtKey = sphSeg.filter stmtKey := by
    rw [List.filter_append, h0, List.nil_append]
  have hmem := List.mem_of_find?_eq_some find_main_loop3_k
  have hid : (fn% «main_loop3»).id = fn_idx% «main_loop3» := by simpa using List.find?_some find_main_loop3_k
  refine cRun_of_walk (tkf := guestTk fn_idx% «main_loop3») hflat.1 (by rw [List.all_append, hdP, hdS]; rfl)
    (by rw [noRetList_append, hnr, hnrS]; rfl) hw (hkey ▸ f) (hkey ▸ fs) ?_ ht ?_
  · intro msgs tok outs imm fl he hm
    have := (coreProgram_keccakKinds _ hmem σ es vs hw0 msgs tok outs imm fl he).1 hm
    rwa [hid] at this
  · intro f args rets hs r hr hT
    have := List.all_eq_true.mp l3_calls _ hs
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this r hr with h | h
    · rw [h] at hT; cases hT
    · exact h

end
end LeanVM.Guest.B1.Sig
