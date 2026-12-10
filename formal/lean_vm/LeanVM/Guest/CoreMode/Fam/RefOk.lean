/-
  LeanVM.Guest.CoreMode.Fam.RefOk

  The reference's part of each instruction's modedness (`RefOk`) from the reference step: a `MUL`
  holds, and a `DEREF`'s address and a taken `JUMP`'s frame, when a power of `g` below `2^62`, are
  below `maxCells`.
-/

module

public import LeanVM.Guest.Mode.Frame
public import LeanVM.Prover.ExecuteComplete
import Clean.Utils.Field
import LeanVM.Prover.ExecuteSound
import LeanVM.Semantics.KeccakCells
import LeanVM.Semantics.Lemmas
import LeanVM.Protocol.KeccakHash
import Clean.Circuit.Basic
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# `RefOk` from the reference step

`RefOk` asks a `MUL` to hold, and a `DEREF`'s pointer times `g^o` and a taken `JUMP`'s frame to be
`g^b`, `b < maxCells`; the reference step checks the `MUL`.
The reference step reads a cell at each: the `DEREF` the cell at its pointer times `g^o`, which so
is `g^b`, `b < 2^κ ≤ 2^28`, and the step after a taken `JUMP` a cell of its new frame
(`step_reads`), or the run halts in frame `g^0`. A read names a cell below `2^κ`, so a word `g^e`,
`e < 2^62` (`PowWord`), read past an offset below `2^28` has `e < 2^28` (`pow_lt_of_read`).
`refOk_of_pow`: so `RefOk` holds wherever a taken `JUMP`'s frame is such a power (`PtrPow`), which
is what the honest memory's frame cells hold.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Mode
open LeanVM.Prover.Exec

@[expose] public section

/-- A word whose first limb is `g^e`, `e < 2^62`. -/
def PowWord (v : E) : Prop := ∃ e < 2 ^ 62, v.limb 0 = Parameters.g ^ e

/-- **The frame a taken `JUMP` moves to is a power, a `KECCAK`'s output run in the memory's cells.** -/
def PtrPow (M : ℕ → E) (s : St) : Op → Prop
  | .jump c _ f => M (s.fp + c) ≠ 0 → PowWord (M (s.fp + f))
  | .keccak _ out _ _ => s.fp + out < maxCells
  | _ => True

/-- A power `g^e`, `e < 2^62`, read past an offset below `2^28` in a memory of at most `2^28`
words, is below `maxCells`. -/
theorem pow_lt_of_read {κ : ℕ} (hκ : κ ≤ 28) {img : MemoryImage κ} {w : E} (hw : PowWord w) {o : ℕ}
    (ho : o < 2 ^ 28) {v : E} (hr : img.read (w.limb 0 * Parameters.g ^ o) = some v) :
    ∃ b < maxCells, w.limb 0 = Parameters.g ^ b := by
  obtain ⟨e, he, hwe⟩ := hw
  obtain ⟨i, hi, -⟩ := (MemoryImage.read_eq_some_iff (by omega) img).mp hr
  have hi' : (i : ℕ) < 2 ^ 28 := lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) hκ)
  rw [hwe, ← pow_add] at hi
  have := gpow_inj (by omega) (by omega) hi
  exact ⟨e, by unfold maxCells; omega, hwe⟩

/-- **A step reads a cell of its frame**, past an offset below `2^28`. -/
theorem step_reads {prog : LeanIsaProgram} {adv : Advice} {C : Ctx} (hC : Ctx.of prog adv = .ok C)
    {κ : ℕ} {img : MemoryImage κ} {free : Registers K → Vector UInt8 18} {r r' : Registers K}
    (h : step prog img free r = some r') :
    ∃ o < 2 ^ 28, ∃ v, img.read (r.fp * Parameters.g ^ o) = some v := by
  obtain ⟨hsize, hdecC⟩ := ctx_of_spec hC
  cases hf : prog.fetch r.pc with
  | none => rw [step_eq_none_of_fetch_eq_none hf] at h; cases h
  | some ins =>
  obtain ⟨i, -, hi⟩ := prog.fetch_eq_some_iff.mp hf
  rw [step_of_fetch_eq_some hf, LeanVM.Semantics.execute] at h
  have hi' : (i : ℕ) < C.ops.size := by rw [hsize]; exact i.isLt
  have hdec := hdecC i i.isLt hi'
  have hsm := ctx_small hC i hi'
  rw [Fin.eta, hi] at hdec
  generalize C.ops[(i : ℕ)] = op at hdec hsm
  cases ins <;> cases op <;> simp only [OpOf] at hdec
  · obtain ⟨rfl, -, -⟩ := hdec
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, -⟩ := h
    exact ⟨_, hsm.1, v, hv⟩
  · obtain ⟨rfl, -, -⟩ := hdec
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, -⟩ := h
    exact ⟨_, hsm.1, v, hv⟩
  · obtain ⟨rfl, -⟩ := hdec
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, -⟩ := h
    exact ⟨_, hsm, v, hv⟩
  · obtain ⟨rfl, -, -, -⟩ := hdec
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, -⟩ := h
    exact ⟨_, hsm.1, v, hv⟩
  · obtain ⟨rfl, -, -⟩ := hdec
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, -⟩ := h
    exact ⟨_, hsm.1, v, hv⟩
  · -- a `KECCAK` reads its cell `1`, which no flag leaves unread
    obtain ⟨-, -, -, l, rfl, hl⟩ := hdec
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨cells, hin, -⟩ := h
    have hv := (readCells_eq_some_iff _ _ _ _ _).mp hin 1
    simp only [KeccakFlagBits.unread, Fin.isValue] at hv
    simp only [List.finRange_succ, List.map_cons] at hl
    obtain ⟨k0, l1, -, hl1, rfl⟩ := List.forall₂_cons_left_iff.mp hl
    obtain ⟨k1, l2, hk1, -, rfl⟩ := List.forall₂_cons_left_iff.mp hl1
    refine ⟨k1, hsm.1 k1 (by simp), cells 1, ?_⟩
    rw [hk1]
    simpa using hv

/-- Two words are their bytes. -/
theorem E.eq_of_toBytes {a b : E} (h : a.toBytes = b.toBytes) : a = b := by
  simp only [E.toBytes, K.toBytes] at h
  obtain ⟨h0, h1⟩ := List.append_inj h (by simp [LeanVM.Protocol.KeccakHash.wordBytes_length])
  refine E.ext_limbs ?_ ?_
  · rw [← K.ofLane_lane (a.limb 0), ← K.ofLane_lane (b.limb 0), LeanVM.Protocol.KeccakHash.wordBytes_injective h0]
  · rw [← K.ofLane_lane (a.limb 1), ← K.ofLane_lane (b.limb 1), LeanVM.Protocol.KeccakHash.wordBytes_injective h1]

/-- **A stream write of the value its window already holds** leaves its two cells as they are. -/
theorem streamCells_window (c : Fin 8) (a b : E) : streamCells c a b (streamWindow c a b) = (a, b) := by
  have hab : (a.toBytes ++ b.toBytes).length = 32 := by
    simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes_length]
  have hc := c.isLt
  have hl : (a.toBytes ++ b.toBytes).take (2 * c.val) ++ streamWindow c a b ++
      (a.toBytes ++ b.toBytes).drop (2 * c.val + 18) = a.toBytes ++ b.toBytes := by
    unfold streamWindow
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hw := toBytes_words ((a.toBytes ++ b.toBytes).take (2 * c.val) ++ streamWindow c a b ++
    (a.toBytes ++ b.toBytes).drop (2 * c.val + 18)) (by rw [hl]; exact hab)
  unfold streamCells
  dsimp only
  rw [hl] at hw ⊢
  obtain ⟨h0, h1⟩ := List.append_inj hw (by simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes_length])
  exact Prod.ext (E.eq_of_toBytes h0) (E.eq_of_toBytes h1)

/-- **`RefOk` from the reference step**, at the state after the pc's hints: a taken `JUMP`'s frame a power below
`2^62`, a `KECCAK`'s output run in the memory's cells (`PtrPow`), its stream-write cells written (`SwW`), and the
hinted value pending its run's (`hfree`). -/
theorem refOk_of_pow {prog : LeanIsaProgram} {adv : Advice} {κ n : ℕ} {img : MemoryImage κ}
    {free : Registers K → Vector UInt8 18} {C : Ctx} (hκ : κ ≤ 28) (hC : Ctx.of prog adv = .ok C) {s s1 : St}
    (hs : Fine (refMem img) s) (hon : OnRef prog img free n s) {op : Op} (hop : C.ops[s.pc]? = some op)
    (hp : PtrPow (refMem img) s op) (hm : Moves (refMem img) s s1) (hsw : SwW s1 op)
    (hfree : ∀ ins out imm f, op = .keccak ins out imm f → f.free = true →
      kHint f s1.free = some (free ⟨Parameters.g ^ s.pc, Parameters.g ^ s.fp⟩)) :
    RefOk (refMem img) s1 op := by
  obtain ⟨hsize, hdecC⟩ := ctx_of_spec hC
  obtain ⟨hlt, hrun, -⟩ := hon
  obtain ⟨hpc, hop'⟩ := Array.getElem?_eq_some_iff.mp hop
  have hsm := ctx_small hC s.pc hpc
  rw [hop'] at hsm
  have hpc2 : s.pc < 2 ^ prog.logSize := hsize ▸ hpc
  have hdec := hdecC s.pc hpc2 hpc
  rw [hop'] at hdec
  obtain ⟨k, hk⟩ : ∃ k, n - s.steps = k + 1 := ⟨n - s.steps - 1, by omega⟩
  rw [hk] at hrun
  have hne : (⟨Parameters.g ^ s.pc, Parameters.g ^ s.fp⟩ : Registers K) ≠ Registers.final prog :=
    fun h ↦ by rw [run_succ, ite_eq_left h] at hrun; cases hrun
  rw [run_succ_of_ne_final hne, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrun
  obtain ⟨r1, hstep, hrest⟩ := hrun
  rw [step_of_fetch_eq_some (prog.fetch_gpow ⟨s.pc, hpc2⟩), LeanVM.Semantics.execute] at hstep
  generalize prog.instructions ⟨s.pc, hpc2⟩ = ins at hstep hdec
  have hrd := refRd_img hκ img
  have hfp1 : s1.fp = s.fp := hm.fp
  cases op with
  | deref a o c mode =>
    cases ins <;> simp only [OpOf] at hdec
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hdec
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep
    obtain ⟨p, hp1, -, -, v3, -, v2, hv2, -⟩ := hstep
    show ∃ b < maxCells, (refMem img (s1.fp + a)).limb 0 * Parameters.g ^ o = Parameters.g ^ b
    rw [hfp1, (hrd.at hs.fp hsm.1 hp1).2]
    obtain ⟨i, hi, -⟩ := (MemoryImage.read_eq_some_iff (by omega) img).mp hv2
    have hi' : (i : ℕ) < 2 ^ 28 := lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) hκ)
    exact ⟨i, by unfold maxCells; omega, by rw [hi]⟩
  | mul a b c =>
    cases ins <;> simp only [OpOf] at hdec
    obtain ⟨rfl, rfl, rfl⟩ := hdec
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep
    obtain ⟨va, ha, vb, hb, vc, hc, u, hg, -⟩ := hstep
    show refMem img (s1.fp + a) * refMem img (s1.fp + b) = refMem img (s1.fp + c)
    rw [hfp1, (hrd.at hs.fp hsm.1 ha).2, (hrd.at hs.fp hsm.2.1 hb).2, (hrd.at hs.fp hsm.2.2 hc).2]
    simp only [guard] at hg
    split_ifs at hg with hv
    exact hv.symm
  | jump c d f =>
    cases ins <;> simp only [OpOf] at hdec
    obtain ⟨rfl, rfl, rfl⟩ := hdec
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep
    obtain ⟨vc, hc, vd, -, vf, hf, -, -, e⟩ := hstep
    show refMem img (s1.fp + c) ≠ 0 → ∃ k < maxCells, (refMem img (s1.fp + f)).limb 0 = Parameters.g ^ k
    rw [hfp1]
    intro hnz
    change refMem img (s.fp + c) ≠ 0 → PowWord (refMem img (s.fp + f)) at hp
    have hcM := (hrd.at hs.fp hsm.1 hc).2
    have hfM := (hrd.at hs.fp hsm.2.2 hf).2
    rw [hcM] at hnz hp
    rw [hfM] at hp ⊢
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnz)] at e
    obtain rfl : (⟨vd.limb 0, vf.limb 0⟩ : Registers K) = r1 := Option.some.inj e
    cases k with
    | zero =>
      have h1 : vf.limb 0 = fpFinal := congrArg Registers.fp (Option.some.inj hrest)
      exact ⟨0, by unfold maxCells; norm_num, by rw [h1, pow_zero]⟩
    | succ k =>
      have hne1 : (⟨vd.limb 0, vf.limb 0⟩ : Registers K) ≠ Registers.final prog :=
        fun h ↦ by rw [run_succ, ite_eq_left h] at hrest; cases hrest
      rw [run_succ_of_ne_final hne1, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrest
      obtain ⟨r2, hstep2, -⟩ := hrest
      obtain ⟨o, ho, v, hv⟩ := step_reads hC hstep2
      exact pow_lt_of_read hκ (hp hnz) ho hv
  | keccak kin out imm f =>
    cases ins <;> simp only [OpOf] at hdec
    rename_i om orun ob8 ocap oout imm' f'
    obtain ⟨rfl, rfl, hout, l, rfl, hl⟩ := hdec
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep
    obtain ⟨cells, hcells, input, hin, hw⟩ := hstep
    have hlen : l.length = 13 := by simpa using hl.length_eq.symm
    -- the cells on the reference's words
    have hcl : ∀ c : Fin 13, kCells (refMem img) s1.fp l.toArray f c = cells c := by
      intro c
      have hc := (readCells_eq_some_iff _ _ _ _ _).mp hcells c
      have hcl : c.val < l.length := by omega
      have hkc : Parameters.g ^ l[c.val] = keccakCellOffset om orun ob8 ocap c := by
        simpa using (List.forall₂_iff_get.mp hl).2 c.val (by simp) hcl
      unfold kCells kCell
      split_ifs at hc ⊢ with hu
      · exact hc.symm
      · rw [← hkc] at hc
        have hlt : l[c.val] < 2 ^ 28 := hsm.1 _ (by simp)
        rw [hfp1, show l.toArray.getD c.val 0 = l[c.val] by simp [hcl]]
        exact (hrd.at hs.fp hlt hc).2
    have hin' : keccakInput f (kCells (refMem img) s1.fp l.toArray f) imm (kFree f s1.free).toList =
        some input := by
      rw [show kCells (refMem img) s1.fp l.toArray f = cells from funext hcl]
      cases hfr : f.free
      · rw [keccakInput_of_not_free hfr _ _ _ (free _).toList]; exact hin
      · rw [show kFree f s1.free = free ⟨Parameters.g ^ s.pc, Parameters.g ^ s.fp⟩ by
          simp [kFree, hfr, hfree _ _ _ _ rfl hfr]]
        exact hin
    refine ⟨fun hfr ↦ by rw [hfree _ _ _ _ rfl hfr]; rfl, by rw [hfp1]; exact hp, keccakF1600 input,
      by simp [kOutput, hin'], ?_⟩
    -- the writes: the reference's words at the cells the step checks
    have hrdx : ∀ j < 13, ∀ v, img.read (Parameters.g ^ (s.fp + (out + j))) = some v →
        s.fp + (out + j) < maxCells ∧ refMem img (s.fp + (out + j)) = v := fun j hj v hv ↦
      hrd _ _ (by have := hs.fp; have := hsm.2; unfold maxCells at *; omega) hv
    have hfo0 : Parameters.g ^ s.fp * oout = Parameters.g ^ (s.fp + (out + 0)) := by
      rw [← hout, ← pow_add, Nat.add_zero]
    have hfo1 : Parameters.g ^ s.fp * (Parameters.g * oout) = Parameters.g ^ (s.fp + (out + 1)) := by
      rw [← hout, ← pow_succ', ← pow_add]
    have hfoj : ∀ j : ℕ, Parameters.g ^ s.fp * (Parameters.g ^ j * oout) = Parameters.g ^ (s.fp + (out + j)) :=
      fun j ↦ by rw [← hout, ← pow_add, ← pow_add, Nat.add_comm j out]
    intro x hx
    unfold kWrites at hx
    rw [hfp1] at hx
    cases hst : f.st
    · simp only [hst, Bool.false_eq_true, ↓reduceIte] at hx hw
      rcases hsw' : f.sw with _ | c
      · -- the output cells under `w0` and `w1`
        simp only [hsw'] at hx hw
        have h0 : f.w0 = true →
            img.read (Parameters.g ^ s.fp * oout) = some (firstOutputCell (keccakF1600 input)) := by
          intro h; by_contra hn; simp [h, guard, hn] at hw
        have h1 : f.w1 = true → img.read (Parameters.g ^ s.fp * (Parameters.g * oout)) =
            some (secondOutputCell f.trunc (keccakF1600 input)) := by
          intro h
          by_contra hn
          cases hw0 : f.w0 <;> simp [hw0, h, guard, hn] at hw
        rcases List.mem_append.mp hx with hx | hx
        · cases hw0 : f.w0 <;> simp only [hw0, Bool.false_eq_true, ↓reduceIte, List.mem_singleton,
            List.not_mem_nil] at hx
          subst hx
          have h := h0 hw0
          rw [hfo0] at h
          simpa using hrdx 0 (by norm_num) _ h
        · cases hw1 : f.w1 <;> simp only [hw1, Bool.false_eq_true, ↓reduceIte, List.mem_singleton,
            List.not_mem_nil] at hx
          subst hx
          have h := h1 hw1
          rw [hfo1] at h
          exact hrdx 1 (by norm_num) _ h
      · -- a stream write: its window held the value, so it leaves the cells the reference's
        simp only [hsw', Option.bind_eq_some_iff] at hx hw
        obtain ⟨a, ha, b, hb, u, hg, -⟩ := hw
        have hwin : streamWindow c a b = outputValue (keccakF1600 input) := by
          by_contra hn; simp [guard, hn] at hg
        rw [hfo0] at ha
        rw [hfo1] at hb
        obtain ⟨hla, hMa⟩ := hrdx 0 (by norm_num) _ ha
        obtain ⟨hlb, hMb⟩ := hrdx 1 (by norm_num) _ hb
        obtain ⟨hwa, hwb⟩ := (show f.sw.isSome = true → s1.mem.written (s1.fp + out) = true ∧
          s1.mem.written (s1.fp + (out + 1)) = true from hsw) (by rw [hsw']; rfl)
        rw [hfp1] at hwa hwb
        have hpa : s1.mem.peek (s.fp + out) = a := by
          rw [hm.fine.agree.peek hwa]; simpa using hMa
        have hpb : s1.mem.peek (s.fp + (out + 1)) = b := by rw [hm.fine.agree.peek hwb, hMb]
        rw [hpa, hpb, ← hwin, streamCells_window] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨by simpa using hla, by simpa using hMa⟩
        · exact ⟨hlb, hMb⟩
    · -- the thirteen cells of the state under `st`
      simp only [hst, ↓reduceIte, List.mem_map] at hx hw
      have hg : ∀ c : Fin 13, img.read (Parameters.g ^ s.fp * (Parameters.g ^ c.val * oout)) =
          some (cellsOfState (keccakF1600 input) f.outOdd c) := by
        by_contra hn; simp [guard, hn] at hw
      obtain ⟨c, -, rfl⟩ := hx
      have h := hg c
      rw [hfoj] at h
      exact hrdx c c.isLt _ h
  | _ => trivial

end

end LeanVM.Guest.EndExec
