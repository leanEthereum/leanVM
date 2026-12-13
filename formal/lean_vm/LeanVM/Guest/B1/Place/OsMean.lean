/-
  LeanVM.Guest.B1.Place.OsMean

  open_stacked's callees by name: their meanings, a call relation dispatching on them, and the
  callees' placed completeness from a body proved at it on every memory.
-/

module

public import LeanVM.Guest.Lift.OsCallees
public import LeanVM.Guest.B1.Fs.Message
public import LeanVM.Guest.B1.Fs.PlainRoundP
public import LeanVM.Guest.B1.Whir.Flat
import LeanVM.Guest.B1.Bits.GrindPlaced
public import LeanVM.Guest.Data.NameStrings

/-!
# The callees' meanings, by name

`osKindOf f`: the kind of callee `f` names, read from `osKindTable` (the named callees of
`open_stacked__L{m}`: `plain_round`, `opening_message`,
`squeeze_point_from`, `verify_merkle_cap`, `fold_final_msg`, `is_zero`; each
with its meaning `OsKind.Pre` and its loads `OsKind.spec`). `decode_query_windows`, the
`opening_queries` specializations and the loop helpers are the other callees, placed apart.
`osKindTable_ok`: every entry names a deployed specialization of its kind (a kernel check), so
`kindD`: a named leaf callee (`OsKind.leaf`: `verify_merkle_cap`, `fold_final_msg`, `is_zero`) is
complete placed on its meaning, its loads in the caller's words. The Fiat-Shamir callees
(`plain_round`, `opening_message`, `squeeze_point_from`) each return a pointer to their own
state run, so they are no leaves: their placed completeness hands back that run
(`Fs/PlainRoundC`, `Fs/SqueezePointC`). `opening_message` and `squeeze_point_from` read the
sponge's run at the argument pointer, its thirteen cells (`OsKind.spec`); `plain_round` reads only
its capacity cells `8 .. 12` (`OsKind.capArgs`), so a sponge pointer naming its state suffices.

`FixedReads`, `fixedReads_region`: loads whose words every memory holding the caller's words
holds the same lie in their region; `CapFixed`, `capFixed_region`: the same for capacity cells. `osCR rd Sp X`: the call relation of the memory `rd`, each
named callee's meaning and `X` (for the body, `OsXOk`: its loads fixed), `Sp` for the others.

-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Whir (AllOk StmtOk)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ}

/-- The kinds of `open_stacked`'s named callees. -/
inductive OsKind where
  | plain
  | msg (n nonce : ℕ)
  | spf (n : ℕ)
  | cap (d : ℕ)
  | ffm (n : ℕ)
  | iz
  deriving DecidableEq

/-- A kind's meaning. -/
def OsKind.Pre : OsKind → Reader → List E → List E → Prop
  | .plain => MeaningPlainRound
  | .msg n nonce => MeaningOpeningMessage n nonce
  | .spf n => MeaningSqueezePointFrom n
  | .cap d => MeaningVerifyMerkleCap d
  | .ffm n => MeaningFoldFinalMsg n
  | .iz => fun _ ↦ MeaningIsZero

/-- A kind's loads: the argument index and the words read from it. -/
def OsKind.spec : OsKind → List (ℕ × ℕ)
  | .plain => [(1, 2)]
  | .msg n nonce => [(0, 13), (1, n + nonce), (2, n)]
  | .spf n => [(0, 13), (2, n)]
  | .cap d => merkleCapSpec d
  | .ffm n => foldFinalSpec n
  | .iz => []

/-- A kind's sponge pointers read at their capacity cells `8 .. 12` only. -/
def OsKind.capArgs : OsKind → List ℕ
  | .plain => [0]
  | _ => []

/-- A kind whose callee is a leaf: it returns no pointer into its own frame. -/
def OsKind.leaf : OsKind → Bool
  | .cap _ | .ffm _ | .iz => true
  | _ => false

/-- The named callees and their kinds. -/
def osKindTable : List (FnId × OsKind) :=
  [(fn_idx% «is_zero», OsKind.iz), (fn_idx% «plain_round», .plain),
    (fn_idx% «opening_message__L4_L1», .msg 4 1), (fn_idx% «opening_message__L8_L1», .msg 8 1),
    (fn_idx% «opening_message__L16_L1», .msg 16 1), (fn_idx% «opening_message__L32_L1», .msg 32 1),
    (fn_idx% «squeeze_point_from__L6», .spf 6), (fn_idx% «squeeze_point_from__L7», .spf 7),
    (fn_idx% «squeeze_point_from__L8», .spf 8), (fn_idx% «squeeze_point_from__L9», .spf 9),
    (fn_idx% «squeeze_point_from__L10», .spf 10), (fn_idx% «squeeze_point_from__L11», .spf 11),
    (fn_idx% «squeeze_point_from__L12», .spf 12), (fn_idx% «squeeze_point_from__L13», .spf 13),
    (fn_idx% «squeeze_point_from__L14», .spf 14), (fn_idx% «squeeze_point_from__L15», .spf 15),
    (fn_idx% «squeeze_point_from__L16», .spf 16), (fn_idx% «squeeze_point_from__L17», .spf 17),
    (fn_idx% «squeeze_point_from__L18», .spf 18), (fn_idx% «squeeze_point_from__L19», .spf 19),
    (fn_idx% «squeeze_point_from__L20», .spf 20), (fn_idx% «squeeze_point_from__L21», .spf 21),
    (fn_idx% «squeeze_point_from__L22», .spf 22), (fn_idx% «squeeze_point_from__L23», .spf 23),
    (fn_idx% «squeeze_point_from__L24», .spf 24)] ++
  merkleCapNames.map (fun p ↦ (p.1, OsKind.cap p.2)) ++
  foldFinalMsgNames.map (fun p ↦ (p.1, OsKind.ffm p.2))

/-- The kind a name names. -/
def osKindOf (f : FnId) : Option OsKind := osKindTable.lookup f

theorem os_mem_of_lookup {f : FnId} {K : OsKind} :
    ∀ (l : List (FnId × OsKind)), l.lookup f = some K → (f, K) ∈ l
  | [], h => by simp [List.lookup] at h
  | (a, b) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hb
      simp only [Option.some.injEq] at h
      subst h
      have : f = a := by simpa using hb
      subst this
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (os_mem_of_lookup l h)

/-- An entry names a deployed specialization of its kind. -/
def osKindEntryOk : FnId × OsKind → Bool
  | (f, .plain) => f == fn_idx% «plain_round»
  | (f, .msg n nonce) => decide ((n, nonce) ∈ omDeployed) && f == omName (n, nonce)
  | (f, .spf n) => decide (n ∈ spfDeployed) && f == spfName n
  | (f, .cap d) => decide ((f, d) ∈ merkleCapNames)
  | (f, .ffm n) => decide ((f, n) ∈ foldFinalMsgNames)
  | (f, .iz) => f == fn_idx% «is_zero»

theorem osKindTable_ok : osKindTable.all osKindEntryOk = true := by decide +kernel

theorem osKindOf_isZero : osKindOf fn_idx% «is_zero» = some .iz := by decide +kernel

theorem osKindEntry_ok {f : FnId} {K : OsKind} (hK : osKindOf f = some K) :
    osKindEntryOk (f, K) = true :=
  List.all_eq_true.mp osKindTable_ok _ (os_mem_of_lookup osKindTable hK)

/-- **A named leaf callee is complete placed on its meaning, its loads in the caller's words.** -/
theorem kindD (h : OsCalleesRegD fs cert κ) {f : FnId} {K : OsKind}
    (hK : osKindOf f = some K) (hl : K.leaf = true) : CompleteRelRegD fs cert κ f K.Pre (RegPtrs K.spec) := by
  have he := osKindEntry_ok hK
  cases K with
  | plain | msg _ _ | spf _ => simp [OsKind.leaf] at hl
  | cap d =>
    simp only [osKindEntryOk, decide_eq_true_eq] at he
    exact h.merkleCap _ he
  | ffm n =>
    simp only [osKindEntryOk, decide_eq_true_eq] at he
    exact h.foldFinal _ he
  | iz =>
    simp only [osKindEntryOk, beq_iff_eq] at he
    subst he; exact h.iz

/-- **Every named leaf callee is complete placed on its meaning, its loads in the caller's words**,
on memories defined below `2^κ`. -/
theorem kindD_holds {f : FnId} {K : OsKind} (hK : osKindOf f = some K) (hl : K.leaf = true) :
    CompleteRelRegD fs cert κ f K.Pre (RegPtrs K.spec) :=
  kindD (osCalleesRegD_holds κ) hK hl

/-! ## Fixed loads -/

/-- **Words every defined-low memory holding `M` holds the same** at a callee's loads. -/
def FixedReads (κ : ℕ) (spec : List (ℕ × ℕ)) (a : List E) (M : Layout) : Prop :=
  ∀ q ∈ spec, ∃ ws : List E, ws.length = q.2 ∧
    ∀ rd, LowDef κ rd → MemL rd M → ReadsAt rd (a.getD q.1 0) ws

/-- **Fixed loads lie in the layout's region.** -/
theorem fixedReads_region {spec : List (ℕ × ℕ)} {a : List E} {M : Layout}
    (h : FixedReads κ spec a M) (hex : ∃ rd0, LowDef κ rd0 ∧ MemL rd0 M) :
    RegPtrs spec a (RegionL M) := by
  intro q hq t ht
  obtain ⟨ws, hl, hr⟩ := h q hq
  obtain ⟨rd0, hl0, hm0⟩ := hex
  exact forced_load_region (v := ws[t]'(by omega)) hl0 hm0 fun rd hl hm ↦ hr rd hl hm t (by omega)

/-- **Capacity cells every defined-low memory holding `M` holds the same**, at the pointers `is`. -/
def CapFixed (κ : ℕ) (is : List ℕ) (a : List E) (M : Layout) : Prop :=
  ∀ i ∈ is, ∃ ws : List E, ws.length = 5 ∧
    ∀ rd, LowDef κ rd → MemL rd M → ∀ j < 5, LoadHolds rd (a.getD i 0) (8 + j) (ws.getD j 0)

/-- **Fixed capacity cells lie in the layout's region.** -/
theorem capFixed_region {is : List ℕ} {a : List E} {M : Layout} (h : CapFixed κ is a M)
    (hex : ∃ rd0, LowDef κ rd0 ∧ MemL rd0 M) {i : ℕ} (hi : i ∈ is) {j : ℕ} (hj : j < 5) :
    ∃ e, (a.getD i 0).limb 0 * addressOfIndex (8 + j) = addressOfIndex e ∧ RegionL M e := by
  obtain ⟨ws, -, hr⟩ := h i hi
  obtain ⟨rd0, hl0, hm0⟩ := hex
  exact forced_load_region (v := ws.getD j 0) hl0 hm0 fun rd hl hm ↦ hr rd hl hm j hj

/-! ## The call relation -/

/-- **The call relation of a memory**: a named callee's meaning there, and `X` of its arguments
(the facts of its loads the meaning does not fix); else `Sp`. -/
@[irreducible] def osCR (rd : Reader) (Sp : FnId → List E → List E → Prop)
    (X : OsKind → List E → Prop) : CallRel := fun f a r ↦
  match osKindOf f with
  | some K => K.Pre rd a r ∧ X K a
  | none => Sp f a r

theorem osCR_named {rd : Reader} {Sp : FnId → List E → List E → Prop} {X : OsKind → List E → Prop}
    {f : FnId} {K : OsKind} (hK : osKindOf f = some K) {a r : List E} (h : K.Pre rd a r)
    (hX : X K a) : osCR rd Sp X f a r := by
  unfold osCR; rw [hK]; exact ⟨h, hX⟩

theorem osCR_special {rd : Reader} {Sp : FnId → List E → List E → Prop}
    {X : OsKind → List E → Prop} {f : FnId} (hK : osKindOf f = none) {a r : List E}
    (h : Sp f a r) : osCR rd Sp X f a r := by
  unfold osCR; rw [hK]; exact h

theorem os_allOk_mono {C C' : CallRel} {rd : Reader} {σ : Val} (hC : ∀ f a r, C f a r → C' f a r) :
    ∀ {ss : List Stmt}, AllOk C rd σ ss → AllOk C' rd σ ss := fun h s hs ↦ by
  have h0 := h s hs
  match s, h0 with
  | .atom _, h0 => exact h0
  | .call .., h0 => exact hC _ _ _ h0
  | .callIf .., h0 => exact ⟨h0.1, fun hc ↦ hC _ _ _ (h0.2 hc)⟩
  | .ret _, h0 => exact h0
  | .ite .., h0 => exact h0
  | .match_ .., h0 => exact h0
  | .dispatch .., h0 =>
    obtain ⟨j, hj, hx, hc⟩ := h0
    exact ⟨j, hj, hx, hC _ _ _ hc⟩

/-- The facts of a named callee's loads its meaning does not fix: its read words and capacity
cells, fixed on every memory holding `M`. -/
def OsXOk (κ : ℕ) (M : Layout) (K : OsKind) (a : List E) : Prop :=
  FixedReads κ K.spec a M ∧ CapFixed κ K.capArgs a M

end
end LeanVM.Guest.B1
