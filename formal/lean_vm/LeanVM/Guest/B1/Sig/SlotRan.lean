/-
  LeanVM.Guest.B1.Sig.SlotRan

  A slot's `KECCAK` ran as its command (`Fast.KeccakRan`), from where its atom is, what the link
  says of its words and what the run says of its instruction.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsAt
public import LeanVM.Guest.Located.AtomPath
import Mathlib.Tactic.IntervalCases

/-!
# From the atom to the run

`slotStmt_atomAt`: a slot's statement at its path of a segment that starts at `off` in a body is,
when it is a `KECCAK` atom, the body's atom at the path `⟨off + t, a, i⟩` (`Located.atomAtL`), which
the path under `σ` takes (`Located.TakenAtL`). `CmdShape`: a slot's command reads nine message cells
and names every cell its flags write; each slot's command has it (`cmdShape_*`). `keccakRan_of`:
the instruction at the atom's position, reached, its operand offsets the frame cells of the atom's
values (what the run gives), the words in those cells the frame's (`σ`), and the atom's words the
command's terms at `ρ` (what the link gives), make the command's `KeccakRan`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-! ## The path in the body -/

/-- **A slot's `KECCAK` atom at its path of a segment**, offset `off` in the body: the body's atom
there, on the path `σ` takes. -/
theorem slotStmt_atomAt {body ss : List Stmt} {off : ℕ}
    (hss : ∀ t, t < ss.length → body[off + t]? = ss[t]?) {σ : Val} {t a i : ℕ} {x : Atom}
    (h : SlotStmt ss σ t a i (.atom x)) :
    Located.atomAtL body ⟨off + t, a, i⟩ = some x ∧ Located.TakenAtL body σ ⟨off + t, a, i⟩ := by
  rcases h with ⟨rfl, rfl, ht⟩ | ⟨x', arms, arm, ht, hx, ha, hi⟩
  · have hb : body[off + t]? = some (.atom x) := by
      rw [hss t (List.getElem?_eq_some_iff.mp ht).1, ht]
    refine ⟨?_, ?_⟩
    · simp only [Located.atomAtL, hb]
      rfl
    · simp only [Located.TakenAtL, hb]
  · have hb : body[off + t]? = some (.match_ x' arms) := by
      rw [hss t (List.getElem?_eq_some_iff.mp ht).1, ht]
    exact ⟨by simp only [Located.atomAtL, hb, ha, hi], by simp only [Located.TakenAtL, hb]; exact hx⟩

/-- **The atom a key `KECCAK` command answers**, with the command's immediate and flags, its words
the command's terms. -/
theorem keyLink_keccak_atom {X : Type} [DecidableEq X] {m : Map X} {C : CallRel} {rd : Reader} {σ : Val}
    {kret : List E → Prop} {st : Stmt} {tmsgs : List (Tm X)} {ttok : Tm X} {touts : List (Tm X)} {imm : ℕ}
    {flags : KeccakFlags} (h : KeyLink m C rd σ kret st (.keccak tmsgs ttok touts imm flags)) :
    ∃ msgs tok outs, st = .atom (.keccak msgs tok outs imm flags) ∧
      msgs.map σ = tmsgs.map (Tm.eval (m.rho σ)) ∧ σ tok = ttok.eval (m.rho σ) ∧
      outs.map σ = touts.map (Tm.eval (m.rho σ)) := by
  obtain ⟨msgs, tok, outs, rfl, -, -, h1, h2, h3⟩ := keyLink_keccak h
  exact ⟨msgs, tok, outs, rfl, h1, h2, h3⟩

/-! ## The commands' shapes -/

/-- **A command's `KECCAK` shape**: nine message cells, and a written cell for each write its
flags make. -/
def CmdShape {X : Type} : Cmd X → Prop
  | .keccak msgs _ outs _ f =>
    msgs.length = 9 ∧ ((f.sw.isSome || f.w0) = true → 0 < outs.length) ∧
      ((f.sw.isSome || f.w1) = true → 1 < outs.length) ∧ (f.more = true → 2 < outs.length)
  | _ => False

/-- A flag set only if its bits set it. -/
theorem ofBits_more {b : KeccakFlagBits} (h : (KeccakFlags.ofBits b).more = true) : b.more = true := by
  unfold KeccakFlags.ofBits at h
  split at h
  · exact h
  · cases h

theorem cmdShape_xDig : CmdShape xDigCmd := by
  refine ⟨rfl, fun _ => by decide, fun _ => by decide, fun h => absurd h (by decide)⟩

theorem cmdShape_lxChain_head {g v t i d : ℕ} {c : Cmd XName} (h : (lxChain g v t i d).head? = some c) :
    CmdShape c := by
  unfold lxChain at h
  split_ifs at h with h3 h2
  · simp at h
  · simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ => by simp, fun _ => by simp, fun hm => absurd (ofBits_more hm) (by simp)⟩
  · simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ => by simp, fun _ => by simp, fun _ => by simp⟩

theorem cmdShape_xNode (w b r : ℕ) : CmdShape (xNode w b r) := by
  unfold xNode
  split_ifs
  · exact ⟨rfl, fun _ => by simp, fun _ => by simp, fun hm => absurd (ofBits_more hm) (by simp)⟩
  · exact ⟨rfl, fun _ => by simp, fun _ => by simp, fun _ => by simp⟩

theorem cmdShape_spEnc : CmdShape spEncCmd :=
  ⟨rfl, fun _ => by decide, fun _ => by decide, fun hm => absurd hm (by decide)⟩

theorem cmdShape_spNode (b z : ℕ) : CmdShape (spNode b z) :=
  ⟨rfl, fun _ => by simp, fun _ => by simp, fun _ => by simp⟩

theorem spNodeFlags_shape (l : Bool) (s : ℕ) : (spNodeFlags l s).more = true := by
  unfold spNodeFlags
  generalize fin8 s = f
  revert f
  cases l <;> decide

theorem spTopFlags_shape (l : Bool) (s j : ℕ) :
    ((spTopFlags l s j).sw.isSome || (spTopFlags l s j).w0) = true ∧
      ((spTopFlags l s j).sw.isSome || (spTopFlags l s j).w1) = true ∧ (spTopFlags l s j).more = false := by
  unfold spTopFlags
  generalize fin8 s = f
  generalize fin8 j = f'
  revert f f'
  cases l <;> decide

/-- A node row's shape (`spNodeFlags`): nine cells, three written. -/
theorem cmdShape_node {msgs : List (Tm SphName)} {tok : Tm SphName} {o0 o1 o2 : Tm SphName} {imm : ℕ}
    {l : Bool} {s : ℕ} (hl : msgs.length = 9) : CmdShape (.keccak msgs tok [o0, o1, o2] imm (spNodeFlags l s)) :=
  ⟨hl, fun _ => by simp, fun _ => by simp, fun _ => by simp⟩

/-- A tree's top row's shape (`spTopFlags`): nine cells, two written. -/
theorem cmdShape_top {msgs : List (Tm SphName)} {tok : Tm SphName} {o0 o1 : Tm SphName} {imm : ℕ}
    {l : Bool} {s j : ℕ} (hl : msgs.length = 9) : CmdShape (.keccak msgs tok [o0, o1] imm (spTopFlags l s j)) :=
  ⟨hl, fun _ => by simp, fun _ => by simp, fun h => by rw [(spTopFlags_shape l s j).2.2] at h; cases h⟩

theorem cmdShape_spForsLow (ch k : ℕ) {n : ℕ} (hn : n ≤ spHalf) (d : Cmd SphName) :
    CmdShape ((spForsLow ch k).getD n d) := by
  have e := spForsLow_key ch k hn d
  simp only [spForsLow] at e ⊢
  rcases n with _ | z
  · exact ⟨rfl, fun _ => by simp, fun _ => by simp, fun _ => by simp⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega), List.getElem?_cons_succ,
      List.getElem?_map, List.getElem?_range' (by omega)]
    exact cmdShape_node rfl

theorem cmdShape_spForsHigh (ch h : ℕ) {n : ℕ} (hn : n < spHalf) (d : Cmd SphName) :
    CmdShape ((spForsHigh ch h).getD n d) := by
  simp only [spForsHigh]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega), List.getElem?_map,
    List.getElem?_range' hn]
  simp only [Option.map_some, Option.getD_some]
  split_ifs
  · exact cmdShape_top rfl
  · exact cmdShape_node rfl

theorem cmdShape_spTopArm (h : ℕ) {z : ℕ} (hz : z < 2) (d : Cmd SphName) : CmdShape ((spTopArm h).getD z d) := by
  interval_cases z
  · exact cmdShape_node rfl
  · exact cmdShape_top rfl

/-! ## The run -/

/-- **A slot's `KECCAK` ran as its command**: the instruction at `g^pc` is the offset-form `KECCAK`
with the command's immediate and flags, reached on a run that halts, its operand offsets the frame
cells (`loc`) of the atom's values; the words in those cells are the frame's valuation's (`σ`), and
the atom's words are the command's terms at `ρ`. -/
theorem keccakRan_of {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ} {pc : ℕ} {fp : K} {σ : Val}
    {X : Type} {ρ : X → E} {tmsgs : List (Tm X)} {ttok : Tm X} {touts : List (Tm X)} {imm : ℕ}
    {flags : KeccakFlags} (hS : CmdShape (Cmd.keccak tmsgs ttok touts imm flags)) {loc : V → ℕ}
    {msgs : List V} {tok : V} {outs : List V}
    (hK : msgs.map σ = tmsgs.map (Tm.eval ρ) ∧ σ tok = ttok.eval ρ ∧ outs.map σ = touts.map (Tm.eval ρ))
    (hread : ∀ v w, L.read (fp * addressOfIndex (loc v)) = some w → w = σ v)
    (hran : ∃ (k m0 m1 m2 m3 m4 m5 run b8 tok' out : ℕ),
      prog.fetch (addressOfIndex pc) =
        some (OffsetInstruction.keccak m0 m1 m2 m3 m4 m5 run b8 tok' out imm flags).toLeanIsaInstruction ∧
      SafeReached prog L (k + 1) ⟨addressOfIndex pc, fp⟩ ∧
      (∀ c : Fin 9, keccakMsgOff m0 m1 m2 m3 m4 m5 run b8 c = loc (msgs.getD c default)) ∧
      (flags.linked = true → tok' = loc tok) ∧
      (∀ n < outs.length, out + n = loc (outs.getD n default))) :
    Fast.KeccakRan prog L pc fp ρ (Cmd.keccak tmsgs ttok touts imm flags) := by
  obtain ⟨hl9, hs0, hs1, hs2⟩ := hS
  obtain ⟨hm, ht, ho⟩ := hK
  obtain ⟨k, m0, m1, m2, m3, m4, m5, run, b8, tok', out, hf, hr, hmo, hto, hoo⟩ := hran
  have hml : msgs.length = 9 := by rw [← List.length_map (f := σ), hm, List.length_map, hl9]
  have hol : outs.length = touts.length := by rw [← List.length_map (f := σ), ho, List.length_map]
  have hget : ∀ {ws : List V} {ts : List (Tm X)}, ws.map σ = ts.map (Tm.eval ρ) → ∀ n < ws.length,
      σ (ws.getD n default) = (ts.map (Tm.eval ρ)).getD n 0 := by
    intro ws ts e n hn
    rw [← e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hn]
    rfl
  refine ⟨k, m0, m1, m2, m3, m4, m5, run, b8, tok', out, hf, hr, fun c _ w hw => ?_, fun hl w hw => ?_,
    fun h w hw => ?_, fun h w hw => ?_, fun h w hw => ?_⟩
  · rw [hmo c] at hw
    rw [hread _ w hw, hget hm c (by rw [hml]; exact c.isLt)]
    rfl
  · rw [hto hl] at hw
    rw [hread _ w hw, ht]
  · have h0 : 0 < outs.length := by rw [hol]; exact hs0 h
    rw [show out = loc (outs.getD 0 default) by rw [← hoo 0 h0, Nat.add_zero]] at hw
    rw [hread _ w hw, hget ho 0 h0]
  · have h1 : 1 < outs.length := by rw [hol]; exact hs1 h
    rw [hoo 1 h1] at hw
    rw [hread _ w hw, hget ho 1 h1]
  · have h2 : 2 < outs.length := by rw [hol]; exact hs2 h
    rw [hoo 2 h2] at hw
    rw [hread _ w hw, hget ho 2 h2]

end
end LeanVM.Guest.B1.Sig
