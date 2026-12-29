/-
  LeanVM.Compiler.Complete.ExecPrologue

  The jump tables' prologue (`PrologueStmt`): `__jump_tables`' `SET`s run on any memory covering
  the honest writes from the initial registers to `main`'s entry, counted and tracked.
-/

module

public import LeanVM.Compiler.Complete.ExecTop
public import LeanVM.Compiler.Sound.Main

/-!
# The prologue

`jt_fetch_all`: instruction `s` of a compiled program, `s` below `early`, is the
`SET` of slot `s`'s word (`World.slotWordB`) to cell `tablesBase + s` of `main`'s frame; a memory
covering the honest writes holds that word there (`jt_covers_all`). So from `(g^0, 1)` the `SET`s run, one step each,
to `main`'s entry (`W.ent 1 = W.slots.early`), and with no hint at them each step writes its
cell on the track (`prologue`).
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory
open LeanVM.Prover.Exec

@[expose] public section

variable {κ₀ : ℕ} {W : World κ₀}

/-- The `SET` of slot `s`. -/
def slotSet (W : World κ₀) (s : ℕ) (k : KVal) : OffsetInstruction :=
  .set (W.layout.tablesBase + s) (resolveK W.layout 0 (W.layout.tablesBase + W.slots.size) k).1
    (resolveK W.layout 0 (W.layout.tablesBase + W.slots.size) k).2.1
    (resolveK W.layout 0 (W.layout.tablesBase + W.slots.size) k).2.2

/-- **Instruction `s` of a compiled program** sets slot `s` of the jump tables, and `main`'s
entry follows them. -/
theorem jt_fetch_all (hW : W.Compiled) :
    W.ent 1 = W.slots.early ∧ (∀ s < W.slots.early, s < 2 ^ W.logSize - 1) ∧
      ∀ {s : ℕ} {k : KVal}, s < W.slots.early → W.slots.vals[s]? = some k →
      W.prog.fetch (addressOfIndex s) = some (slotSet W s k).toLeanIsaInstruction := by
  obtain ⟨hn, -, -, hmain⟩ := World.names hW
  obtain ⟨m, rest, hfns⟩ : ∃ m rest, W.fns = m :: rest := by
    cases hf : W.fns with
    | nil =>
        rw [← hn, hf] at hmain
        cases hmain
    | cons m rest => exact ⟨m, rest, rfl⟩
  have hmname : m.id = 1 := by
    rw [← hn, hfns] at hmain
    simpa using hmain
  have hndw := World.nodup hW
  have hel := hW.early_le
  by_cases he : W.slots.isEmpty = true
  · have hsz : W.slots.early = 0 := by
      have : W.slots.size = 0 := by simpa [Slots.isEmpty, Slots.size] using he
      omega
    have hsplit : (withTables W.fns W.slots).1 = [] ++ m :: rest := by
      rw [hfns]
      simp [withTables, he]
    have hentry := layout_entry (withTables W.fns W.slots).2 hndw hsplit
    refine ⟨?_, fun s hs => by omega, fun {s k} hs _ => by omega⟩
    rw [World.ent, World.layout, layoutOf, KMap.getD_eq_getD_getElem?, ← hmname, hentry, hsz]
    rfl
  · have he' : W.slots.isEmpty = false := by simpa using he
    have hsplit0 : (withTables W.fns W.slots).1 = [] ++ jtOf m.frameSize W.slots ::
          ({ m with frameSize := m.frameSize + W.slots.size } :: rest) := by
      rw [hfns]
      simp [withTables, he']
    have hbase : W.layout.tablesBase = m.frameSize := by
      rw [World.layout, layoutOf, layout_tablesBase, hfns]
      simp [withTables, he']
    have hentry := layout_entry (withTables W.fns W.slots).2 hndw
      (pre := [_]) (f := { m with frameSize := m.frameSize + W.slots.size }) (post := rest) hsplit0
    have hgt := assemble_size_gt W.fns W.slots
    rw [hsplit0, hW.size] at hgt
    simp only [List.nil_append, totalSize_cons, jtOf_size hel] at hgt
    refine ⟨?_, fun s hs => by omega, fun {s k} hs hsk => ?_⟩
    · rw [World.ent, World.layout, layoutOf, KMap.getD_eq_getD_getElem?, ← hmname]
      rw [show m.id = ({ m with frameSize := m.frameSize + W.slots.size }  : Lowered).id from rfl,
        hentry]
      simp [totalSize, jtOf_size hel]
    · have hL := loaded_of_assemble W.L hndw hsplit0 W.hl hW.size W.Pre W.Post
      have hop : (opsOf (jtOf m.frameSize W.slots).code)[s]? = some (.set (m.frameSize + s) k) := by
        have hv : (W.slots.vals.toList.take W.slots.early)[s]? = some k := by
          rw [List.getElem?_take, ite_eq_left hs, Array.getElem?_toList]
          exact hsk
        simp [opsOf, jtOf, List.getElem?_zipIdx, hv]
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hop
      have hf := hL.fetch s hlt
      rw [hget] at hf
      unfold slotSet
      rw [hbase]
      simpa [Site.R, siteOf, resolveOp, World.layout, World.prog, totalSize, jtOf] using hf

/-- **The prologue.** -/
theorem prologue : PrologueStmt := by
  intro κ₀ W hW hdr rd T hT hH κ L hL
  obtain ⟨hent, hpc, hfetch⟩ := jt_fetch_all hW
  have hjt := jt_covers_all hW hT hH hL
  have hel := hW.early_le
  have hget : ∀ s < W.slots.early, W.slots.vals[s]? = some (W.slots.vals.getD s default) := fun s hs => by
    have : s < W.slots.vals.size := lt_of_lt_of_le hs hel
    simp [Array.getD_eq_getD_getElem?, this]
  have hset : ∀ s (hs : s < W.slots.early), Holds L s (addressOfIndex 0)
      (slotSet W s (W.slots.vals.getD s default)) := by
    intro s hs
    show L.read (addressOfIndex 0 * addressOfIndex (W.layout.tablesBase + s)) = _
    rw [show (addressOfIndex 0 : K) = 1 by rw [addressOfIndex, pow_zero], one_mul]
    exact (hjt s _ (hget s hs)).1
  have hf : ∀ s (hs : s < W.slots.early), W.prog.fetch (addressOfIndex s) =
      some (slotSet W s (W.slots.vals.getD s default)).toLeanIsaInstruction :=
    fun s hs => hfetch hs (hget s hs)
  have h1 : (1 : K) = addressOfIndex 0 := by rw [addressOfIndex, pow_zero]
  refine ⟨?_, ?_⟩
  · have hwalk : ∀ i ≤ W.slots.early, Core.RunC W.prog L Registers.initial
        ⟨addressOfIndex i, 1⟩ (fun op => if op = .setConstant then i else 0) := by
      intro i
      induction i with
      | zero =>
        intro _
        have e : (fun op : Opcode => if op = .setConstant then 0 else 0) = 0 := by
          funext op; split <;> rfl
        rw [e]
        exact RunC.refl _
      | succ i ih =>
        intro hi
        have hstep := runC_fallThrough (fp := 1) (hf i (by omega)) (hpc i (by omega)) rfl
          (by rw [h1]; exact hset i (by omega))
        have := (ih (by omega)).trans hstep
        have e : (fun op : Opcode => if op = .setConstant then i + 1 else 0) =
            (fun op : Opcode => if op = .setConstant then i else 0) +
              (fun op ↦ if op = (slotSet W i (W.slots.vals.getD i default)).toLeanIsaInstruction.opcode then 1 else 0) := by
          funext op
          by_cases hop : op = .setConstant <;> simp [hop, slotSet, OffsetInstruction.toLeanIsaInstruction,
              LeanIsaInstruction.opcode]
        rw [e]
        exact this
    have := hwalk _ le_rfl
    rw [hent]
    convert this using 1
    funext op
    rfl
  · intro adv C hCtx hhint a
    obtain ⟨hops, hspec⟩ := ctx_of_spec hCtx
    have hsmall := ctx_small hCtx
    have hext : ∀ {a b : Track}, (∀ c, a.W c ↔ b.W c) → a.next = b.next → a.cur = b.cur → a = b := by
      intro a b hw hn hc
      obtain ⟨aw, an, ac⟩ := a
      obtain ⟨bw, bn, bc⟩ := b
      simp only at hw hn hc
      subst hn hc
      congr
      funext c
      exact propext (hw c)
    have key : ∀ i ≤ W.slots.early, TSeg W.prog L C i 0 0 a i 0
        (a.addRun W.layout.tablesBase i) := by
      intro i
      induction i with
      | zero =>
        intro _
        have e0 : a.addRun W.layout.tablesBase 0 = a :=
          hext (fun c => by
            simp only [Track.addRun, Track.add]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact h
              · omega
            · exact Or.inl) rfl rfl
        rw [e0]
        exact .refl
      | succ i ih =>
        intro hi
        have hi' : i < W.slots.early := by omega
        have hlt : i < 2 ^ W.prog.logSize := by have := hpc i hi'; show i < 2 ^ W.logSize; omega
        have hlt' : i < C.ops.size := by rw [hops]; exact hlt
        have hins : W.prog.instructions ⟨i, hlt⟩ = (slotSet W i (W.slots.vals.getD i default)).toLeanIsaInstruction :=
          Option.some.inj ((W.prog.fetch_gpow ⟨i, hlt⟩).symm.trans (hf i hi'))
        have hOp := hspec i hlt hlt'
        have hsm := hsmall i hlt'
        rw [hins] at hOp
        have hbnd := (hjt i _ (hget i hi')).2
        cases hc : C.ops[i] with
        | set o k' =>
          rw [hc] at hOp hsm
          obtain ⟨ho, -⟩ := hOp
          simp only [OpSmall, maxCells_eq] at hsm
          have hoeq : o = W.layout.tablesBase + i :=
            gpow_injOn (show o ∈ Set.Iio (2 ^ 64 - 1) by simp only [Set.mem_Iio]; omega)
              (show W.layout.tablesBase + i ∈ Set.Iio (2 ^ 64 - 1) by simp only [Set.mem_Iio]; omega) ho
          have hstep : LeanVM.Semantics.step W.prog L ⟨g ^ i, g ^ 0⟩ =
              some ⟨g ^ (i + 1), g ^ 0⟩ := by
            rw [step_of_fetch_eq_some (hf i hi')]
            exact (execute_iff_holds rfl).mpr ⟨hset i hi', rfl⟩
          have hs1 := TSeg.single (C := C) (a := a.addRun W.layout.tablesBase i)
            (a1 := a.addRun W.layout.tablesBase i) (op := .set o k')
            (by rw [Array.getElem?_eq_getElem hlt', hc])
            (by rw [hhint i hi']; rfl) rfl hstep
            (by rw [hops]; have := hpc i hi'; show i + 1 < 2 ^ W.logSize; omega)
            (by norm_num [maxCells_eq])
          have := (ih (by omega)).trans hs1
          have e1 : (a.addRun W.layout.tablesBase i).add (fun x => x = 0 + o) =
              a.addRun W.layout.tablesBase (i + 1) :=
            hext (fun c => by
              simp only [Track.add, Track.addRun]
              constructor
              · rintro ((h | ⟨h1, h2⟩) | h)
                · exact Or.inl h
                · exact Or.inr ⟨h1, by omega⟩
                · exact Or.inr ⟨by omega, by omega⟩
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl (Or.inl h)
                · by_cases hc : c < W.layout.tablesBase + i
                  · exact Or.inl (Or.inr ⟨h1, hc⟩)
                  · exact Or.inr (by omega)) rfl rfl
          rw [e1] at this
          exact this
        | _ => rw [hc] at hOp; exact hOp.elim
    have := key _ le_rfl
    rwa [hent]

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.prologue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.prologue
