/-
  LeanVM.Guest.CoreMode.Fam.RefKSpecExact

  The reference's `KECCAK` table (`refS`) and each `KECCAK` step of its run agreeing with it (`KRef`), from its
  occurrences exact on that table.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKSpecOcc
public import LeanVM.Guest.CoreMode.Fam.RefKSpecNamed
public import LeanVM.Guest.CoreMode.Fam.RefAlign
public import LeanVM.Guest.CoreMode.Fam.RefTable
public import LeanVM.Guest.CoreMode.Fam.RefRetempFlow
import LeanVM.Guest.CoreMode.Fam.RefRetok
import LeanVM.Guest.CoreMode.Fam.RefRetokBound
import LeanVM.Guest.CoreMode.Fam.RefTypedTrace
import LeanVM.Guest.Memory.GuestFresh
import LeanVM.Semantics.Lemmas
import LeanVM.Prover.ExecuteCompleteLog
import Common.Lanes

/-!
# Each `KECCAK` step agrees with the reference

The reference run's `KECCAK` steps are its tree's occurrences in order (`Ref.trace`). The table `refS Sg` gives
step `j` the state `Sg j` the decoration gives it, and to a step without one the output its occurrence computes
from its message words, its hinted value and the state its token names on the spec table (`occOut`). When each
occurrence is exact on the table of `refS` with its step's hinted value, a decorated occurrence has a `more`
output and a linked one's token is the word of a decorated step, each step of the run agrees with the reference
(`kRef_of_occs`, `Mode.KRef`): its output is `refS` of its index, of its message words and the state its token
cell's creator has, its output words the reference's. Those cells are the image's words: `KOcc.At` reads them,
`RetokOk` puts the token word of their creator at each token cell, and the token word names one row
(`tokenOf_tokWord_eq`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B2C
open LeanVM.Prover.Exec (Ctx KStep ChainOk maxCells refMem kCell kCells kOutput streamCells gpow_inj)

@[expose] public section

/-! ## Helpers -/

/-- A stream write of the window two cells hold leaves them. -/
theorem streamCells_window (c : Fin 8) (a b : E) : streamCells c a b (streamWindow c a b) = (a, b) := by
  have hab : (a.toBytes ++ b.toBytes).length = 32 := rfl
  have hc := c.isLt
  have hbytes : (a.toBytes ++ b.toBytes).take (2 * c.val) ++ streamWindow c a b ++
      (a.toBytes ++ b.toBytes).drop (2 * c.val + 18) = a.toBytes ++ b.toBytes := by
    unfold streamWindow
    rw [List.append_assoc, show 2 * c.val + 18 = 2 * c.val + 18 from rfl, ← List.drop_drop,
      List.take_append_drop, List.take_append_drop]
  have e : a.toBytes ++ b.toBytes = Protocol.KeccakHash.wordBytes (a.limb 0).lane ++
      (Protocol.KeccakHash.wordBytes (a.limb 1).lane ++ (Protocol.KeccakHash.wordBytes (b.limb 0).lane ++
        Protocol.KeccakHash.wordBytes (b.limb 1).lane)) := by
    simp [E.toBytes, K.toBytes, List.append_assoc]
  have l8 : ∀ w : UInt64, (Protocol.KeccakHash.wordBytes w).length = 8 := fun w => rfl
  unfold streamCells
  dsimp only
  rw [hbytes, RpmVcv.leLane_eq_bytesLane, RpmVcv.leLane_eq_bytesLane, RpmVcv.leLane_eq_bytesLane,
    RpmVcv.leLane_eq_bytesLane, e]
  simp only [Nat.mul_zero, List.drop_zero, Nat.mul_one, show 8 * 2 = 8 + 8 from rfl, show 8 * 3 = 8 + 8 + 8 from rfl,
    ← List.drop_drop, List.drop_left' (l8 _), RpmVcv.bytesLane_wordBytes_append]
  rw [show Protocol.KeccakHash.wordBytes (b.limb 1).lane = Protocol.KeccakHash.wordBytes (b.limb 1).lane ++ [] from
    (List.append_nil _).symm, RpmVcv.bytesLane_wordBytes_append]
  simp only [show ∀ a : K, K.ofLane a.lane = a from fun _ => rfl, ofLimbs_limb]

/-- A `KECCAK` taking no hinted value reads none. -/
theorem keccakInput_nonfree {f : KeccakFlags} (hf : f.free = false) (cells : Fin 9 → E) (imm : K)
    (prev : KeccakState) (v v' : List UInt8) :
    keccakInput f cells imm prev v = keccakInput f cells imm prev v' := by
  simp only [KeccakFlagBits.free, Bool.or_eq_false_iff] at hf
  obtain ⟨⟨⟨⟨hs, hl⟩, hr⟩, hd⟩, he⟩ := hf
  cases hc : f.chain <;> simp [keccakInput, hs, hl, hr, hd, he, hc]

/-- **A `KECCAK` step of a halting run is its `KECCAK` steps' entry at its index.** -/
theorem keccakSteps_at {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ} {n k : ℕ} {rg : Registers K}
    (hrun : run prog L n Registers.initial = some (Registers.final prog)) (hk : k < n)
    (hrg : run prog L k Registers.initial = some rg) {ins : LeanIsaInstruction}
    (hf : prog.fetch rg.pc = some ins) (hkk : ins.opcode = .keccak) :
    (keccakStepsInRun prog L n Registers.initial)[Mode.kIdx prog L k]? = some rg := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [show k + d + 1 = k + (d + 1) by omega, run_add, hrg] at hrun
  change run prog L (d + 1) rg = _ at hrun
  rw [run_succ_of_ne_final (ne_final_of_run_succ hrun), Option.bind_eq_bind, Option.bind_eq_some_iff] at hrun
  obtain ⟨r', hs, -⟩ := hrun
  rw [show k + d + 1 = k + (d + 1) by omega, keccakStepsInRun_add hrg]
  have e : keccakStepsInRun prog L (d + 1) rg = rg :: keccakStepsInRun prog L d r' := by
    simp [keccakStepsInRun, hf, hs, hkk]
  rw [e, Mode.kIdx, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-! ## The reference's table -/

/-- **The reference tree's `KECCAK` occurrences**, in DFS event order. -/
noncomputable abbrev refOccs (r : Ref) : List KOcc := treeOccs (0, r.T.block fs coreProgram.loop) r.T

/-- The spec table: the decorated steps' states, `zeroState` elsewhere. -/
def specTab (Sg : ℕ → Option KeccakState) (j : ℕ) : KeccakState := (Sg j).getD zeroState

/-- **The output an occurrence computes** with the hinted value `v`, its token's state the one it names on `rd`. -/
noncomputable def occOut (rd : Reader) (o : KOcc) (v : Vector UInt8 18) : KeccakState :=
  Classical.epsilon fun O => ∃ prev input, (if o.flags.linked then rd.TokenOf (o.σ o.tok) prev else prev = zeroState) ∧
    keccakInput o.flags (cellsOf o.flags (o.msgs.map o.σ)) (K.ofBits o.imm) prev v.toList = some input ∧
    O = keccakF1600 input

/-- **The reference's table of `KECCAK` outputs**: a decorated step's state, another step's computed output on the
spec table (`occOut`), its hinted value `V` of its index. -/
noncomputable def refS (r : Ref) (ks : Array KStep) (V : ℕ → Vector UInt8 18) (Sg : ℕ → Option KeccakState)
    (j : ℕ) : KeccakState :=
  match Sg j with
  | some X => X
  | none => ((refOccs r)[j]?).elim zeroState fun o => occOut (chainRd r.img.read ks (specTab Sg)) o (V j)

/-! ## Each step agrees with the reference -/

section

variable {r : Ref} {C : Ctx} {τ : ℕ → Option ℕ} {ks : Array KStep} {V : ℕ → Vector UInt8 18}
  {Sg : ℕ → Option KeccakState}

/-- A decorated step's entry of `refS` is its state. -/
theorem refS_of_some {j : ℕ} {X : KeccakState} (h : Sg j = some X) : refS r ks V Sg j = X := by
  simp [refS, h]

/-- **Each `KECCAK` step of the reference run agrees with the reference**, from its occurrences: each exact on the
table of `refS` with its step's hinted value, a decorated one with a `more` output, a linked one's token the word
of a decorated step; the run halting, typed by `τ`, its image re-tokened by `τ` and the chains `ks` of its steps,
its `KECCAK`s' cells below `maxCells`. -/
theorem kRef_of_occs (hr : r.OkPre) (hC : Ctx.of guestProgram r.adv = .ok C)
    (hrun : run guestProgram r.img r.n Registers.initial = some (Registers.final guestProgram)) (hκ : r.κ ≤ 28)
    (hty : RunTyped r C τ) (hret : RetokOk r τ ks) (hcO : ChainOk ks) (hN : ks.size ≤ 2 ^ 30)
    (hks : ks.size = (keccakStepsInRun guestProgram r.img r.n Registers.initial).length)
    (hτ : ∀ c w, τ c = some w → w < ks.size)
    (hocc : ∀ (j : ℕ) (o : KOcc), (refOccs r)[j]? = some o →
      KeccakExactV (chainRd r.img.read ks (refS r ks V Sg)) o.σ (V j) o.atom)
    (hmore : ∀ (j : ℕ) (o : KOcc), (refOccs r)[j]? = some o → (Sg j).isSome = true → o.flags.more = true)
    (hcr : ∀ (j : ℕ) (o : KOcc), (refOccs r)[j]? = some o → o.flags.linked = true →
      ∃ c < ks.size, o.σ o.tok = tokWord ks c ∧ (Sg c).isSome = true)
    (hcells : ∀ k < r.n, ∀ pc fp ins tok out imm flags, fp < maxCells →
      run guestProgram r.img k Registers.initial = some ⟨g ^ pc, g ^ fp⟩ →
      C.ops[pc]? = some (.keccak ins tok out imm flags) →
      (∀ c, kCell fp ins c < maxCells) ∧ (flags.linked = true → fp + tok < maxCells) ∧
        fp + (out + 2) < maxCells) :
    ∀ k < r.n, ∀ pc fp ins tok out imm flags, fp < maxCells →
      run guestProgram r.img k Registers.initial = some ⟨g ^ pc, g ^ fp⟩ →
      C.ops[pc]? = some (.keccak ins tok out imm flags) →
      Mode.KRef τ (refMem r.img) (refS r ks V Sg) fp (Mode.kIdx guestProgram r.img k) ins tok out imm flags
        (V (Mode.kIdx guestProgram r.img k)) := by
  intro k hk pc fp ins tok out imm flags hfp hrg hop
  set j := Mode.kIdx guestProgram r.img k with hj
  set S := refS r ks V Sg with hS
  set rd := chainRd r.img.read ks S with hrd
  obtain ⟨hcl, hct, hco⟩ := hcells k hk pc fp ins tok out imm flags hfp hrg hop
  -- the step's occurrence
  obtain ⟨i0, hf0, hk0⟩ := fetch_keccak hC hop
  have hst := keccakSteps_at hrun hk hrg hf0 hk0
  obtain ⟨o, hoj, hA⟩ := forall₂_getElem? (r.trace hr hrun).2 hst
  replace hoj : (refOccs r)[j]? = some o := hoj
  have hjN : j < ks.size := by rw [hks]; exact (List.getElem?_eq_some_iff.mp hst).1
  obtain ⟨⟨p, ins', -, hfetch, hKO, hrg'⟩, hread⟩ := hA
  obtain ⟨m0, m1, m2, m3, m4, m5, run', b8, tok', out', rfl, h9, hmsg, htok, hout, hw0, hw1, hw2⟩ := hKO
  obtain ⟨i, op, hpc, hop', hOp, -⟩ := fetch_op hC hfetch
  obtain ⟨hpcE, hfpE⟩ := Registers.mk.inj hrg'
  have hi : pc = i := gpow_inj (pc_lt hC hop) (pc_lt hC hop') (by rw [← hpc, ← hpcE])
  subst hi
  rw [hop, Option.some.injEq] at hop'
  subst hop'
  obtain ⟨himm, hfl, htk, hou, l, hl, hlm⟩ := hOp
  subst hfl
  -- cells of the frame are the occurrence's values' words
  have gfp : g ^ fp = addressOfIndex o.fp := hfpE
  have rd_at : ∀ {x b : ℕ}, g ^ x = addressOfIndex b → ∀ {w : E},
      r.img.read (addressOfIndex (o.fp + b)) = some w → fp + x < maxCells → refMem r.img (fp + x) = w := by
    intro x b hx w hw hlt
    refine refMem_of_read hκ hlt ?_
    rw [pow_add, gfp, hx, addressOfIndex, addressOfIndex, ← pow_add]
    exact hw
  have hl9 : l.length = 9 := by have := hlm.length_eq; simpa using this.symm
  have hcells9 : kCells (refMem r.img) fp ins o.flags = cellsOf o.flags (o.msgs.map o.σ) := by
    funext c
    unfold kCells cellsOf
    split_ifs with hsk
    · rfl
    · have hc : (c : ℕ) < l.length := by rw [hl9]; exact c.isLt
      have hlc := (List.forall₂_iff_get.mp hlm).2 c (by simp) hc
      simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk, Fin.eta] at hlc
      have hgx : g ^ (ins.getD c.val 0) = addressOfIndex (B2C.cellJ o.j (o.msgs.getD c default)) := by
        rw [hl, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem hc, Option.getD_some,
          hlc, keccakMessageOffset_gpow, hmsg c]
      have hrm := hread (o.msgs.getD c default) (List.mem_append_left _ (by
        have hc' : (c : ℕ) < o.msgs.length := by rw [h9]; exact c.isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc', Option.getD_some]
        exact List.getElem_mem hc'))
      rw [kCell, rd_at hgx hrm (hcl c)]
      have hc' : (c : ℕ) < o.msgs.length := by rw [h9]; exact c.isLt
      simp [cells9, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc']
  -- the occurrence's exactness and its previous state
  have hex := hocc j o hoj
  have hprev : ∀ X, (if o.flags.linked then rd.TokenOf (o.σ o.tok) X else X = zeroState) →
      X = Mode.refPrev τ S fp tok o.flags.linked := by
    intro X hX
    cases hlk : o.flags.linked
    · simp only [hlk, Bool.false_eq_true, ↓reduceIte] at hX
      simp [Mode.refPrev, hX]
    · simp only [hlk, ↓reduceIte] at hX
      obtain ⟨-, -, -, -, hlinkT⟩ := hty k hk pc fp _ hfp hrg hop
      obtain ⟨w, hw⟩ := hlinkT hlk
      have htokr : r.img.read (addressOfIndex (fp + tok)) = some (o.σ o.tok) := by
        have := hread _ (List.mem_append_right _ List.mem_cons_self)
        rw [← htok hlk] at this
        rw [addressOfIndex, pow_add, gfp, htk, addressOfIndex, addressOfIndex, ← pow_add]
        exact this
      rw [prev_of_retok hret hcO hN hw (hτ _ _ hw) htokr hX]
      simp [Mode.refPrev, hw]
  obtain ⟨O, hO, hwin, hmo⟩ := kOutput_of_exactV hex hprev
  -- the output is `refS` of the step's index
  have hOS : O = S j := by
    cases hm : o.flags.more
    · have hSg : Sg j = none := by
        cases h : Sg j
        · rfl
        · have := hmore j o hoj (by simp [h]); rw [hm] at this; cases this
      show O = refS r ks V Sg j
      simp only [refS, hSg, hoj, Option.elim]
      unfold occOut
      -- the computed output on the spec table is the occurrence's
      obtain ⟨prev, input, hp, hin, -⟩ := hex
      have hO' : O = keccakF1600 input := by
        have hp' := hprev prev hp
        rw [← hp'] at hO
        simpa [kOutput, hin] using hO.symm
      have hpS : (if o.flags.linked then (chainRd r.img.read ks (specTab Sg)).TokenOf (o.σ o.tok) prev
          else prev = zeroState) := by
        cases hlk : o.flags.linked
        · simp only [hlk, Bool.false_eq_true, ↓reduceIte] at hp ⊢; exact hp
        · simp only [hlk, ↓reduceIte] at hp ⊢
          obtain ⟨c, hc, hce, hcs⟩ := hcr j o hoj hlk
          rw [hce] at hp ⊢
          obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp hcs
          have hSc : S c = X := refS_of_some hX
          rw [tokenOf_tokWord_eq hcO hc hN hp, hSc]
          have := tokenOf_tokWord (S := specTab Sg) hcO hc r.img.read
          simpa [specTab, hX] using this
      have hex' : ∃ O, ∃ prev input, (if o.flags.linked then (chainRd r.img.read ks (specTab Sg)).TokenOf (o.σ o.tok)
          prev else prev = zeroState) ∧ keccakInput o.flags (cellsOf o.flags (o.msgs.map o.σ)) (K.ofBits o.imm) prev
            (V j).toList = some input ∧ O = keccakF1600 input := ⟨O, prev, input, hpS, hin, hO'⟩
      obtain ⟨prev2, input2, hp2, hin2, hO2⟩ := Classical.epsilon_spec hex'
      have hpp : prev2 = prev := by
        cases hlk : o.flags.linked
        · simp only [hlk, Bool.false_eq_true, ↓reduceIte] at hp2 hpS; rw [hp2, hpS]
        · simp only [hlk, ↓reduceIte] at hp2 hpS
          obtain ⟨c, hc, hce, -⟩ := hcr j o hoj hlk
          rw [hce] at hp2 hpS
          rw [tokenOf_tokWord_eq hcO hc hN hp2, tokenOf_tokWord_eq hcO hc hN hpS]
      rw [hpp, hin] at hin2
      rw [hO2, hO', Option.some.inj hin2]
    · -- under `more` the token word of the step names the output
      have hm3 : 2 < o.outs.length := by have := hw2 hm; omega
      obtain ⟨-, -, -, hmoreT, -⟩ := hty k hk pc fp _ hfp hrg hop
      have hτj := hmoreT hm
      have h2 : g ^ (out + 2) = addressOfIndex (B2C.cellJ o.j (o.outs.getD 2 default)) := by
        rw [pow_add, hou, ← hout 2 hm3, addressOfIndex, addressOfIndex, pow_add]
      have hrr : r.img.read (addressOfIndex (fp + (out + 2))) = some (o.σ (o.outs.getD 2 default)) := by
        have := hread (o.outs.getD 2 default) (List.mem_append_right _ (List.mem_cons_of_mem _ (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm3, Option.getD_some]
          exact List.getElem_mem hm3)))
        rw [addressOfIndex, pow_add, gfp, h2, addressOfIndex, addressOfIndex, ← pow_add]
        exact this
      have hw := hret _ _ hτj
      rw [hrr, Option.some.injEq] at hw
      have hT := hmo hm
      have e2 : (o.outs.map o.σ).getD 2 0 = o.σ (o.outs.getD 2 default) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hm3]
      rw [e2, hw] at hT
      exact tokenOf_tokWord_eq hcO hjN hN hT
  subst hOS
  -- the output words
  have hrw : ∀ n, n < o.outs.length → fp + (out + n) < maxCells →
      refMem r.img (fp + (out + n)) = o.σ (o.outs.getD n default) := fun n hn hlt => by
    refine rd_at (x := out + n) (b := B2C.cellJ o.j (o.outs.getD n default)) ?_ ?_ hlt
    · rw [pow_add, hou, ← hout n hn, addressOfIndex, addressOfIndex, pow_add]
    · exact hread _ (List.mem_append_right _ (List.mem_cons_of_mem _ (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
        exact List.getElem_mem hn)))
  have ho : ∀ n, n < o.outs.length → (o.outs.map o.σ).getD n 0 = o.σ (o.outs.getD n default) := fun n hn => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hn]
  refine ⟨hcl, hct, hco, ?_, ?_, ?_⟩
  · rw [hcells9, himm]
    exact hO
  · intro hs
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
    rw [hc] at hwin
    rw [hcells9]
    exact hwin.1
  · unfold Mode.KWrRef
    cases hsw' : o.flags.sw with
    | some c =>
      rw [hsw'] at hwin
      have h0 := hw0 (by simp [hsw'])
      have h1 := hw1 (by simp [hsw'])
      simp only
      have r0 := hrw 0 (by omega) (by omega)
      rw [Nat.add_zero] at r0
      rw [r0, hrw 1 (by omega) (by omega), ← ho 0 (by omega), ← ho 1 (by omega), ← hwin.2]
      exact streamCells_window c _ _
    | none =>
      rw [hsw'] at hwin
      refine ⟨fun h0 => ?_, fun h1 => ?_⟩
      · have hn := hw0 (by simp [hsw', h0])
        have r0 := hrw 0 (by omega) (by omega)
        rw [Nat.add_zero] at r0
        rw [r0, ← ho 0 (by omega)]
        exact hwin.1 h0
      · have hn := hw1 (by simp [hsw', h1])
        rw [hrw 1 (by omega) (by omega), ← ho 1 (by omega)]
        exact hwin.2 h1

end

/-! ## From the decoration -/

/-- A `KECCAK` taking no hinted value is exact with any. -/
theorem exactV_nonfree {rd : Reader} {o : KOcc} (hf : o.flags.free = false) {v v' : Vector UInt8 18}
    (h : KeccakExactV rd o.σ v o.atom) : KeccakExactV rd o.σ v' o.atom := by
  obtain ⟨prev, input, hp, hin, hw⟩ := h
  exact ⟨prev, input, hp, by rwa [keccakInput_nonfree hf _ _ _ v'.toList v.toList], hw⟩

/-- An atom of a node's events is one of its path's. -/
theorem mem_events_node {P : Core.Program} {f : FnId} {σ : Val} {a : Atom}
    (h : Ev.atom a ∈ (Memory.Tree.node f σ [] []).events P) :
    ∃ fn es vs, P.find? f = some fn ∧ walk σ fn.body = .ret es vs ∧ Ev.atom a ∈ es := by
  unfold Memory.Tree.events at h
  simp only [Memory.Tree.name, Memory.Tree.val] at h
  cases hf : P.find? f with
  | none => simp [hf] at h
  | some fn =>
    simp only [hf] at h
    cases hw : walk σ fn.body with
    | ret es vs => simp only [hw] at h; exact ⟨fn, es, vs, rfl, hw, h⟩
    | fall _ => simp [hw] at h
    | stuck => simp [hw] at h

/-- `Forall₂` of a relation implying another at the left list's members. -/
theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, (∀ a ∈ l₁, ∀ b, R a b → S a b) → List.Forall₂ R l₁ l₂ → List.Forall₂ S l₁ l₂
  | _, _, _, .nil => .nil
  | a :: _, _ :: _, h, .cons hab hl =>
    .cons (h a List.mem_cons_self _ hab) (forall₂_imp_mem (fun x hx => h x (List.mem_cons_of_mem _ hx)) hl)

/-! ## Temporaries re-chosen -/

section Retemp

variable {P : Core.Program} {fs : FnId → ℕ} {ν : ℕ → FnId → Val → V → E}

/-- **A node predicate reading its valuation off its function's temporaries.** -/
def OffTemps (P : Core.Program) (Q : FnId → Val → (V → KeccakState) → List (List E) → Prop) : Prop :=
  ∀ f σ σ' sp fe, (∀ v, v ∉ P.temps f → σ' v = σ v) → Q f σ sp fe → Q f σ' sp fe

mutual
/-- **A decorated tree's temporaries re-chosen keep a predicate reading none.** -/
theorem Tree.EveryD.retemp {Q : FnId → Val → (V → KeccakState) → List (List E) → Prop} (hQ : OffTemps P Q) :
    ∀ (t : Memory.Tree) (pos : ℕ × ℕ) (d : KDec), t.EveryD Q d → (t.retemp P fs ν pos).EveryD Q d
  | .node f σ bufs kids, pos, .node sp fe ds, h => by
    rw [retemp_node]
    exact ⟨hQ f σ _ sp fe (fun v hv => by simp only [retempVal, hv, ↓reduceIte]) h.1,
      Tree.EveryDKids.retemp hQ kids _ ds (by rw [length_kidPos, List.length_map]) h.2⟩
  | .phantom .., pos, _, _ => by rw [retemp_phantom]; trivial

/-- `Tree.EveryD.retemp` of the callees at their positions. -/
theorem Tree.EveryDKids.retemp {Q : FnId → Val → (V → KeccakState) → List (List E) → Prop} (hQ : OffTemps P Q) :
    ∀ (ks : List Memory.Tree) (ps : List (ℕ × ℕ)) (ds : List KDec), ps.length = ks.length →
      Tree.EveryDKids Q ks ds → Tree.EveryDKids Q (Memory.Tree.retempKids P fs ν ps ks) ds
  | [], _, _, _, _ => by rw [retempKids_nil]; trivial
  | k :: ks, p :: ps, d :: ds, hl, h => by
    rw [retempKids_cons]
    exact ⟨Tree.EveryD.retemp hQ k p d h.1, Tree.EveryDKids.retemp hQ ks ps ds (by simpa using hl) h.2⟩
  | _ :: _, [], _, hl, _ => absurd hl (by simp)
  | _ :: _, _ :: _, [], _, h => h.elim
end

mutual
/-- **A predicate reading no temporary holds of a tree of the same shape agreeing off the temporaries.** -/
theorem Tree.EveryD.offT {Q : FnId → Val → (V → KeccakState) → List (List E) → Prop} (hQ : OffTemps P Q) :
    ∀ (t t' : Memory.Tree) (d : KDec), t.Twin (fun _ f σ σ' => ∀ v, v ∉ P.temps f → σ' v = σ v) t' →
      t.EveryD Q d → t'.EveryD Q d
  | .node _ _ _ ks, .node _ _ _ ks', .node sp fe ds, h, hE => by
    rw [twin_node] at h
    obtain ⟨rfl, -, hs, hk⟩ := h
    exact ⟨hQ _ _ _ sp fe hs hE.1, Tree.EveryDKids.offT hQ ks ks' ds hk hE.2⟩
  | _, .phantom .., _, _, _ => trivial
  | .phantom .., .node .., _, h, _ => absurd h (by simp [Memory.Tree.Twin])

/-- `Tree.EveryD.offT` of the callees. -/
theorem Tree.EveryDKids.offT {Q : FnId → Val → (V → KeccakState) → List (List E) → Prop} (hQ : OffTemps P Q) :
    ∀ (ks ks' : List Memory.Tree) (ds : List KDec),
      Memory.Tree.TwinKids (fun _ f σ σ' => ∀ v, v ∉ P.temps f → σ' v = σ v) ks ks' →
      Tree.EveryDKids Q ks ds → Tree.EveryDKids Q ks' ds
  | [], [], _, _, _ => trivial
  | k :: ks, k' :: ks', d :: ds, h, hE => by
    rw [twinKids_cons] at h
    exact ⟨Tree.EveryD.offT hQ k k' d h.1 hE.1, Tree.EveryDKids.offT hQ ks ks' ds h.2 hE.2⟩
  | _ :: _, _ :: _, [], _, hE => hE.elim
  | [], _ :: _, _, h, _ => absurd h (by simp [Memory.Tree.TwinKids])
  | _ :: _, [], _, h, _ => absurd h (by simp [Memory.Tree.TwinKids])
end

mutual
/-- **A tree's temporaries re-chosen keep its decoration's states.** -/
theorem kStates_retemp (hF : P.Fresh) : ∀ (t : Memory.Tree) (pos : ℕ × ℕ) (d : KDec),
    (t.retemp P fs ν pos).kStates P d = t.kStates P d
  | .node f σ bufs kids, pos, .node sp fe ds => by
    rw [retemp_node, Memory.Tree.kStates, Memory.Tree.kStates, events_retemp hF,
      kStatesKids_retemp hF kids _ ds (by rw [length_kidPos, List.length_map])]
  | .phantom .., pos, d => by rw [retemp_phantom]

/-- `kStates_retemp` of the callees at their positions. -/
theorem kStatesKids_retemp (hF : P.Fresh) : ∀ (ks : List Memory.Tree) (ps : List (ℕ × ℕ)) (ds : List KDec),
    ps.length = ks.length →
      Memory.Tree.kStatesKids P (Memory.Tree.retempKids P fs ν ps ks) ds = Memory.Tree.kStatesKids P ks ds
  | [], _, _, _ => by rw [retempKids_nil]
  | k :: ks, p :: ps, d :: ds, hl => by
    rw [retempKids_cons, Memory.Tree.kStatesKids, Memory.Tree.kStatesKids, kStates_retemp hF k p d,
      kStatesKids_retemp hF ks ps ds (by simpa using hl)]
  | _ :: _, _ :: _, [], _ => by rw [retempKids_cons]; rfl
  | _ :: _, [], _, hl => absurd hl (by simp)
end

/-- **`KeccakExactV` reads only the values the atom names.** -/
theorem KeccakExactV.congr {rd : Reader} {σ σ' : Val} {w : Vector UInt8 18} :
    ∀ {a : Atom}, (∀ v ∈ atomUses a, σ' v = σ v) → KeccakExactV rd σ w a → KeccakExactV rd σ' w a
  | .keccak msgs tok outs imm flags, hu, h => by
    have hm : msgs.map σ' = msgs.map σ :=
      List.map_congr_left fun v hv => hu v (by simp [atomUses, hv])
    have ht : σ' tok = σ tok := hu tok (by simp [atomUses])
    have ho : outs.map σ' = outs.map σ :=
      List.map_congr_left fun v hv => hu v (by simp [atomUses, hv])
    simp only [KeccakExactV] at h ⊢
    rw [hm, ht, ho]
    exact h
  | .const .., _, _ | .add .., _, _ | .mul .., _, _ | .copy .., _, _ | .load .., _, _ | .assertEq .., _, _
  | .assertNe .., _, _ | .rangeCheck .., _, _ | .assertInK .., _, _ | .frameAddr .., _, _ | .hint _, _, _
  | .touch .., _, _ => trivial

variable (hF : P.Fresh)
include hF

/-- `KeccakExactAtF` reads its node's valuation off the temporaries. -/
theorem offTemps_exactF {rd : Reader} : OffTemps P (fun f σ _ fe => KeccakExactAtF P rd f σ fe) := by
  intro f σ σ' _ fe h ⟨hx, hfe⟩
  have hev := events_off_temps hF h (bufs := []) (bufs' := []) (ks := []) (ks' := [])
  have hu : ∀ a, Ev.atom a ∈ (Memory.Tree.node f σ [] []).events P → ∀ v ∈ atomUses a, σ' v = σ v :=
    fun a ha v hv => h v (uses_not_temp hF ha (by simpa [Ev.uses] using hv))
  refine ⟨fun a ha => ?_, ?_⟩
  · rw [hev] at ha
    exact KeccakExact.congr (hu a ha) (hx a ha)
  · rw [hev]
    have hm : ∀ a ∈ freeAtoms ((Memory.Tree.node f σ [] []).events P), Ev.atom a ∈
        (Memory.Tree.node f σ [] []).events P := fun a ha => by
      obtain ⟨e, he, hea⟩ := List.mem_filterMap.mp ha
      cases e with
      | atom b => split at hea <;> simp_all
      | _ => simp at hea
    exact forall₂_imp_mem (fun a ha e ⟨w, hw, hx⟩ => ⟨w, hw, KeccakExactV.congr (hu a (hm a ha)) hx⟩) hfe

/-- `NamedSAt` reads its node's valuation off the temporaries. -/
theorem offTemps_namedS {tk : FnId → V → Bool} {Sg : ℕ → Option KeccakState} {N : ℕ} {W : ℕ → E} :
    OffTemps P (NamedSAt P tk Sg N W) := by
  intro f σ σ' sp fe h hN fn es vs hf hw p htp hp
  obtain ⟨hu, hpar⟩ := agree_off_temps hF hf h
  rw [walk_congr fn.body hu] at hw
  obtain ⟨c, hc, he, hs⟩ := hN fn es vs hf hw p htp hp
  refine ⟨c, hc, ?_, hs⟩
  rw [← he]
  rcases hp with hp | ⟨e, he', hpe⟩
  · exact hpar p hp
  · have hwi := walk_within (σ := σ) fn.body
    rw [hw] at hwi
    exact hu p (hwi.1 e he' p hpe)

end Retemp

/-- **Each `KECCAK` step of the reference run agrees with the reference**, from a decorated tree `T0` the reference tree
re-tokens: `T0` decorated (`Tree.KSpec`, its nodes' `KECCAK`s exact from their tokens' states), typed and its `KECCAK`s
naming defined tokens, valid on a free reader with its heap's tokens agreeing; the reference tree `T0` with its
temporaries re-read from the re-tokened reader, re-tokened by the token words of the chains `ks`, its temporaries
re-chosen, valid on a reader; each free occurrence's entry giving
its step's hinted value `V`; the `KECCAK`s' cells below `maxCells`; the reference run halting, typed by `τ`, its image
re-tokened by `τ` and `ks`. The table is `refS` of the decoration's states. -/
theorem kRef_of_kSpec {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool} (hTT : TokTyped coreProgram tk tr)
    (hU : KeccakUsesTyped coreProgram tk) {T0 : Memory.Tree} {d : KDec} {Hs : K → KeccakState}
    (hK : T0.KSpec coreProgram tk Hs d (fun _ => zeroState) (fun _ => zeroState)) {rd0 : Reader}
    (hfree : rd0.free = true) (hv0 : T0.Valid coreProgram rd0 [] []) (hok : T0.TokHeapOk coreProgram tk)
    {r : Ref} {C : Ctx} {τ : ℕ → Option ℕ} {ks : Array KStep} {V : ℕ → Vector UInt8 18}
    {ν : ℕ → FnId → Val → Core.V → E} {pos pos0 : ℕ × ℕ}
    (hT : r.T = ((T0.retemp coreProgram fs
      (nuRead coreProgram (retokRd (tokWord ks) (T0.retokOut coreProgram tk).H rd0)) pos0).retok coreProgram tk
        (tokWord ks)).retemp coreProgram fs ν pos) {rdm : Reader}
    (hvT : r.T.Valid coreProgram rdm [] []) (hr : r.OkPre) (hC : Ctx.of guestProgram r.adv = .ok C)
    (hrun : run guestProgram r.img r.n Registers.initial = some (Registers.final guestProgram)) (hκ : r.κ ≤ 28)
    (hty : RunTyped r C τ) (hret : RetokOk r τ ks) (hcO : ChainOk ks) (hN : ks.size ≤ 2 ^ 30)
    (hks : ks.size = (keccakStepsInRun guestProgram r.img r.n Registers.initial).length)
    (hτ : ∀ c w, τ c = some w → w < ks.size)
    (hfv : ∀ (j : ℕ) (e : List E) (o : KOcc), (r.T.kEnts coreProgram d)[j]? = some (some e) →
      (refOccs r)[j]? = some o → o.flags.free = true → ∀ v, entryValue o.atom e = some v → v = V j)
    (hcells : ∀ k < r.n, ∀ pc fp ins tok out imm flags, fp < maxCells →
      run guestProgram r.img k Registers.initial = some ⟨g ^ pc, g ^ fp⟩ →
      C.ops[pc]? = some (.keccak ins tok out imm flags) →
      (∀ c, kCell fp ins c < maxCells) ∧ (flags.linked = true → fp + tok < maxCells) ∧
        fp + (out + 2) < maxCells) :
    ∀ k < r.n, ∀ pc fp ins tok out imm flags, fp < maxCells →
      run guestProgram r.img k Registers.initial = some ⟨g ^ pc, g ^ fp⟩ →
      C.ops[pc]? = some (.keccak ins tok out imm flags) →
      Mode.KRef τ (refMem r.img) (refS r ks V (T0.kSpecO coreProgram d)) fp (Mode.kIdx guestProgram r.img k) ins
        tok out imm flags (V (Mode.kIdx guestProgram r.img k)) := by
  set Sg := T0.kSpecO coreProgram d with hSg
  set rd := chainRd r.img.read ks (refS r ks V Sg) with hrd
  have hFA := (r.trace hr hrun).2
  generalize hν0 : nuRead coreProgram (retokRd (tokWord ks) (T0.retokOut coreProgram tk).H rd0) = ν0 at hT
  have hvR : ((T0.retemp coreProgram fs ν0 pos0).retok coreProgram tk (tokWord ks)).Valid coreProgram
      (retokRd (tokWord ks) (T0.retokOut coreProgram tk).H rd0) [] [] := by
    rw [← hν0]; exact valid_retok_retemp coreProgram_fresh hTT hfree hv0 hok _ pos0
  -- `T0` re-tokened and the reference's source agree off the temporaries
  have htw : (T0.retok coreProgram tk (tokWord ks)).Twin (fun _ f σ σ' => ∀ v, v ∉ coreProgram.temps f → σ' v = σ v)
      ((T0.retemp coreProgram fs ν0 pos0).retok coreProgram tk (tokWord ks)) :=
    twin_toTree_sameT (fun _ _ _ _ _ _ h1 h2 _ _ v hv => by simp only [tokVal]; rw [h1 v hv, h2 v hv])
      (T0.retokOut coreProgram tk).t _ _ (CTree.SameT.refl _) (retokOut_sameT coreProgram_fresh hv0 pos0)
      (retokOut_named hTT hU hv0 hok.1).1
  have hSt : r.T.kStates coreProgram d = T0.kStates coreProgram d := by
    rw [hT, kStates_retemp coreProgram_fresh, kStates_retok hTT, kStates_retemp coreProgram_fresh]
  have hNS1 : ((T0.retemp coreProgram fs ν0 pos0).retok coreProgram tk (tokWord ks)).EveryD
      (NamedSAt coreProgram tk Sg (T0.kStates coreProgram d).length (tokWord ks)) d :=
    Tree.EveryD.offT (offTemps_namedS coreProgram_fresh) _ _ d htw (hK.namedS hTT hU hv0 hok.1 _)
  have hNS : r.T.EveryD (NamedSAt coreProgram tk Sg (T0.kStates coreProgram d).length (tokWord ks)) d := by
    rw [hT]; exact Tree.EveryD.retemp (offTemps_namedS coreProgram_fresh) _ pos d hNS1
  have hS1 := kStates_occs _ r.T (0, r.T.block fs coreProgram.loop) d hvT hNS
  have hNks : (T0.kStates coreProgram d).length = ks.size := by
    rw [← hSt, hS1.length_eq, hFA.length_eq, hks]
  have hNamed : ((T0.retemp coreProgram fs ν0 pos0).retok coreProgram tk (tokWord ks)).Named coreProgram tk rd d := by
    refine Tree.EveryD.mono (fun _ _ _ _ h fn es vs hf hw p htp hpu => ?_) hNS1
    obtain ⟨c, hc, he, hs⟩ := h fn es vs hf hw p htp hpu
    rw [he]
    have := tokenOf_tokWord (S := refS r ks V Sg) hcO (hNks ▸ hc) r.img.read
    rwa [refS_of_some hs] at this
  have hEx : r.T.EveryD (fun f σ _ fe => KeccakExactAtF coreProgram rd f σ fe) d := by
    have h := Tree.KSpec.exactF (walkOff_of_typed hTT) (T0.retemp coreProgram fs ν0 pos0) _ d
      (Tree.KSpec.retemp coreProgram_fresh T0 pos0 hK) (sameOff_retok _) hvR hNamed
    rw [hT]; exact Tree.EveryD.retemp (offTemps_exactF coreProgram_fresh) _ pos d h
  have hS2 := kStates_occs _ r.T (0, r.T.block fs coreProgram.loop) d hvT hEx
  have hE := kEnts_occs rd r.T (0, r.T.block fs coreProgram.loop) d hvT hEx
  refine kRef_of_occs hr hC hrun hκ hty hret hcO hN hks hτ (fun j o hoj => ?_) (fun j o hoj hs => ?_)
    (fun j o hoj hl => ?_) hcells
  · cases hfr : o.flags.free
    · obtain ⟨x, -, -, sp, fe, hQ, ha⟩ := forall₂_getElem? hS2 hoj
      obtain ⟨v, hv⟩ := KeccakExact.exists_v (hQ.1 _ ha)
      exact exactV_nonfree hfr hv
    · obtain ⟨e?, he?, hoe⟩ := forall₂_getElem? hE hoj
      obtain ⟨e, rfl, v, hv, hx⟩ := hoe hfr
      rw [← hfv j e o he? hoj hfr v hv]
      exact hx
  · obtain ⟨x, hx, hxm, -⟩ := forall₂_getElem? hS1 hoj
    rw [← hxm]
    have : Sg j = x := by
      rw [hSg, Memory.Tree.kSpecO, ← hSt, List.getD_eq_getElem?_getD, hx, Option.getD_some]
    rw [← this]; exact hs
  · obtain ⟨x, -, -, sp, fe, hQ, ha⟩ := forall₂_getElem? hS1 hoj
    obtain ⟨fn, es, vs, hf, hw, hes⟩ := mem_events_node ha
    have htk : tk o.j o.tok = true := by
      have hu := hU fn (List.mem_of_find?_eq_some hf) o.σ es vs hw
      rw [Program.id_of_find? hf] at hu
      exact hu.linked hes hl
    obtain ⟨c, hc, hce, hcs⟩ := hQ fn es vs hf hw o.tok htk (Or.inr ⟨_, hes, by simp [Ev.uses, atomUses, KOcc.atom]⟩)
    exact ⟨c, hNks ▸ hc, hce, by simp [hcs]⟩

end

end LeanVM.Guest.EndExec
