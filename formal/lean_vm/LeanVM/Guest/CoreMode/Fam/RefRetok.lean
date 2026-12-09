/-
  LeanVM.Guest.CoreMode.Fam.RefRetok

  `RunRetok` (`runRetok`): an image agreeing with the reference's off its token cells, one word per token, runs as
  the reference does. With the bridge between the executor's instructions and the program's.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefTable
public import LeanVM.Prover.ExecuteCompleteLog
public import LeanVM.Prover.ExecuteDlog
import LeanVM.Prover.ExecuteComplete
import LeanVM.Prover.ExecuteCompleteOp
import LeanVM.Prover.ExecuteKeccak
import LeanVM.Prover.ExecuteSound
import LeanVM.Semantics.Lemmas

/-!
# A typed run reads no token word

* `fetch_op`, `op_fetch`: an instruction the program fetches is the executor's at its index, decoded (`OpOf`), its
  offsets below `2^28`, and back.
* `executeWith_retok`: an instruction typed by `τ` (`Mode.OpTyped`) at a frame below `maxCells` executes on an image
  agreeing off `τ`'s cells, one word per token, as on the reference: the cells it reads as words hold no token, a
  copy's two cells one token, a `DEREF`'s two sides one token, and a `KECCAK` reads nothing.
* `run_retok`: the run, from the typing at its frames; `runRetok : RunRetok`.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Prover.Exec

@[expose] public section

/-! ## The bridge -/

/-- **A fetched instruction is the executor's**: the counter is `g^i`, the executor's instruction `i` decodes it,
its offsets below `2^28`. -/
theorem fetch_op {prog : LeanIsaProgram} {adv : Advice} {C : Ctx} (hC : Ctx.of prog adv = .ok C) {pc : K}
    {ins : LeanIsaInstruction} (h : prog.fetch pc = some ins) :
    ∃ i op, pc = g ^ i ∧ C.ops[i]? = some op ∧ OpOf ins op ∧ OpSmall op := by
  obtain ⟨hsize, hdec⟩ := ctx_of_spec hC
  obtain ⟨i, rfl, rfl⟩ := prog.fetch_eq_some_iff.mp h
  have hi : (i : ℕ) < C.ops.size := by rw [hsize]; exact i.isLt
  exact ⟨i, C.ops[i], rfl, Array.getElem?_eq_getElem hi, hdec i i.isLt hi, ctx_small hC i hi⟩

/-- **The executor's instruction `pc` is the program's** at `g^pc`, decoded, its offsets below `2^28`. -/
theorem op_fetch {prog : LeanIsaProgram} {adv : Advice} {C : Ctx} (hC : Ctx.of prog adv = .ok C) {pc : ℕ}
    {op : Op} (hop : C.ops[pc]? = some op) : ∃ ins, prog.fetch (g ^ pc) = some ins ∧ OpOf ins op ∧ OpSmall op := by
  obtain ⟨hsize, hdec⟩ := ctx_of_spec hC
  obtain ⟨hpc, rfl⟩ := Array.getElem?_eq_some_iff.mp hop
  have hpc2 : pc < 2 ^ prog.logSize := hsize ▸ hpc
  exact ⟨_, prog.fetch_gpow ⟨pc, hpc2⟩, hdec pc hpc2 hpc, ctx_small hC pc hpc⟩

/-! ## One step -/

section

variable {κ κ' : ℕ} {img : MemoryImage κ} {img' : MemoryImage κ'} {τ : ℕ → Option ℕ}

/-- **An instruction typed by `τ` reads no token word**: on an image agreeing with `img` off the cells `τ` gives a
token and holding one word at the cells of each token, it executes at a frame below `maxCells` as on `img`. -/
theorem executeWith_retok (hκ : κ ≤ 28) (hag : ∀ c, τ c = none → img'.read (g ^ c) = img.read (g ^ c))
    (htk : ∀ c c' w, τ c = some w → τ c' = some w →
      (img'.read (g ^ c)).isSome ∧ img'.read (g ^ c) = img'.read (g ^ c'))
    {pc : K} {fp : ℕ} (hfp : fp < maxCells) {ins : LeanIsaInstruction} {op : Op} (hio : OpOf ins op)
    (hsm : OpSmall op) {j : ℕ} (hty : Mode.OpTyped τ (refMem img) fp j op) {R' : Registers K}
    (h : executeWith img.read ⟨pc, g ^ fp⟩ ins = some R') : executeWith img'.read ⟨pc, g ^ fp⟩ ins = some R' := by
  have hrd := refRd_img hκ img
  have ag : ∀ a, τ (fp + a) = none → img'.read (g ^ fp * g ^ a) = img.read (g ^ fp * g ^ a) := fun a ha ↦ by
    rw [← pow_add]; exact hag _ ha
  -- a token's cells read one word
  have tk : ∀ c c' w, τ c = some w → τ c' = some w →
      ∃ v, img'.read (g ^ c) = some v ∧ img'.read (g ^ c') = some v := fun c c' w hc hc' ↦ by
    obtain ⟨hs, he⟩ := htk c c' w hc hc'
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨v, hv, he.symm.trans hv⟩
  cases op with
  | xor a b c =>
    cases ins <;> simp only [OpOf] at hio
    obtain ⟨rfl, rfl, rfl⟩ := hio
    obtain ⟨ha, hb, hc⟩ := hty
    simpa only [executeWith, ag a ha, ag b hb, ag c hc] using h
  | set o k =>
    cases ins <;> simp only [OpOf] at hio
    obtain ⟨rfl, rfl⟩ := hio
    simpa only [executeWith, ag o hty] using h
  | jump c d f =>
    cases ins <;> simp only [OpOf] at hio
    obtain ⟨rfl, rfl, rfl⟩ := hio
    obtain ⟨hc, hd, hf⟩ := hty
    simpa only [executeWith, ag c hc, ag d hd, ag f hf] using h
  | keccak ins' tok out imm flags =>
    cases ins <;> simp only [OpOf] at hio
    exact h
  | mul a b c =>
    cases ins <;> simp only [OpOf] at hio
    obtain ⟨rfl, rfl, rfl⟩ := hio
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨vA, hA, vB, hB, vC, hC, u, hg, e⟩ := h
    -- a copy by the `1` at `one` of the token at `x` to `y`
    have copy : ∀ one x y, τ (fp + one) = none → refMem img (fp + one) = 1 → τ (fp + y) = τ (fp + x) →
        img.read (g ^ fp * g ^ one) = some 1 ∧
          ((τ (fp + x) = none ∧ τ (fp + y) = none) ∨
            ∃ v, img'.read (g ^ fp * g ^ x) = some v ∧ img'.read (g ^ fp * g ^ y) = some v) :=
      fun one x y h1 hM hyx ↦ by
        refine ⟨?_, ?_⟩
        · have hlt : fp + one < 2 ^ κ := by
            by_contra hge
            rw [refMem, dite_eq_right hge] at hM
            exact zero_ne_one hM
          rw [← pow_add, ← hM, refMem, dite_eq_left hlt]
          exact MemoryImage.read_gpow (by omega) img ⟨fp + one, hlt⟩
        · rcases hx : τ (fp + x) with _ | w
          · exact Or.inl ⟨rfl, by rw [hyx, hx]⟩
          · obtain ⟨v, hv, hv'⟩ := tk (fp + x) (fp + y) w hx (by rw [hyx, hx])
            exact Or.inr ⟨v, by rw [← pow_add]; exact hv, by rw [← pow_add]; exact hv'⟩
    rcases hty with ⟨ha, hb, hc⟩ | ⟨hb, hM, hca⟩ | ⟨ha, hM, hcb⟩
    · exact ⟨vA, by rw [ag a ha]; exact hA, vB, by rw [ag b hb]; exact hB, vC, by rw [ag c hc]; exact hC, u, hg, e⟩
    · obtain ⟨h1, ⟨ha, hc⟩ | ⟨v, hv, hv'⟩⟩ := copy b a c hb hM hca
      · exact ⟨vA, by rw [ag a ha]; exact hA, vB, by rw [ag b hb]; exact hB, vC, by rw [ag c hc]; exact hC, u, hg, e⟩
      · exact ⟨v, hv, 1, by rw [ag b hb]; exact h1, v, hv', (), guard_some (mul_one v).symm, e⟩
    · obtain ⟨h1, ⟨hb, hc⟩ | ⟨v, hv, hv'⟩⟩ := copy a b c ha hM hcb
      · exact ⟨vA, by rw [ag a ha]; exact hA, vB, by rw [ag b hb]; exact hB, vC, by rw [ag c hc]; exact hC, u, hg, e⟩
      · exact ⟨1, by rw [ag a ha]; exact h1, v, hv, v, hv', (), guard_some (one_mul v).symm, e⟩
  | deref a o o3 mode =>
    cases ins <;> simp only [OpOf] at hio
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hio
    obtain ⟨hpa, hb⟩ := hty
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨p, hp, u1, hin, v3, h3, v2, h2, u, hg, e⟩ := h
    have hM : refMem img (fp + a) = p := (hrd.at hfp hsm.1 hp).2
    obtain ⟨i, hi, -⟩ := (MemoryImage.read_eq_some_iff (by omega) img).mp h2
    have hi' : p.limb 0 * g ^ o = g ^ (i : ℕ) := hi
    have hbi := hb i (by rw [hM]; exact hi')
    rw [hi'] at h2
    have hp' : img'.read (g ^ fp * g ^ a) = some p := by rw [ag a hpa]; exact hp
    -- the word `img'` holds at the source cell
    obtain ⟨v3', hv3⟩ : ∃ v3', img'.read (g ^ fp * g ^ o3) = some v3' := by
      rcases ht : τ (fp + o3) with _ | w
      · exact ⟨v3, by rw [ag o3 ht]; exact h3⟩
      · obtain ⟨v, hv, -⟩ := tk _ _ w ht ht
        exact ⟨v, by rw [← pow_add]; exact hv⟩
    cases ‹DerefMode› with
    | cell =>
      change τ i = τ (fp + o3) at hbi
      rcases ht : τ (fp + o3) with _ | w
      · rw [ht] at hbi
        refine ⟨p, hp', u1, hin, v3, ?_, v2, ?_, u, hg, e⟩
        · rw [ag o3 ht]; exact h3
        · rw [hi', hag _ hbi]; exact h2
      · rw [ht] at hbi
        obtain ⟨v, hv, hv'⟩ := tk _ _ w hbi ht
        exact ⟨p, hp', u1, hin, v, by rw [← pow_add]; exact hv', v, by rw [hi']; exact hv, (), guard_some rfl, e⟩
    | pc =>
      change τ i = none at hbi
      exact ⟨p, hp', u1, hin, v3', hv3, v2, by rw [hi', hag _ hbi]; exact h2, u, hg, e⟩
    | fp =>
      change τ i = none at hbi
      exact ⟨p, hp', u1, hin, v3', hv3, v2, by rw [hi', hag _ hbi]; exact h2, u, hg, e⟩

end

/-! ## The run -/

/-- **A run typed by `τ` at its frames reads no token word**: on a reference of at most `2^28` words whose run takes
its `n` steps at frames below `maxCells`, each instruction typed by `τ` at its frame, an image agreeing with the
reference's off `τ`'s cells and holding one word at each token's cells runs as the reference does. -/
theorem run_retok {κ' : ℕ} {r : Ref} {C : Ctx} {τ : ℕ → Option ℕ} {img' : MemoryImage κ'}
    (hC : Ctx.of guestProgram r.adv = .ok C)
    (hty : ∀ k < r.n, ∀ pc fp op, fp < maxCells → run guestProgram r.img k Registers.initial = some ⟨g ^ pc, g ^ fp⟩ →
      C.ops[pc]? = some op → Mode.OpTyped τ (refMem r.img) fp (Mode.kIdx guestProgram r.img k) op)
    (hκ : r.κ ≤ 28) (hrun : run guestProgram r.img r.n Registers.initial ≠ none)
    (hfr : ∀ k < r.n, ∀ rg : Registers K, run guestProgram r.img k Registers.initial = some rg →
      ∃ fp < maxCells, rg.fp = g ^ fp)
    (hag : ∀ c, τ c = none → img'.read (g ^ c) = r.img.read (g ^ c))
    (htk : ∀ c c' w, τ c = some w → τ c' = some w →
      (img'.read (g ^ c)).isSome ∧ img'.read (g ^ c) = img'.read (g ^ c')) :
    ∀ k ≤ r.n, run guestProgram img' k Registers.initial = run guestProgram r.img k Registers.initial := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨Rn, hRn⟩ := Option.ne_none_iff_exists'.mp hrun
    have hRn' : run guestProgram r.img (k + 1 + (r.n - (k + 1))) Registers.initial = some Rn := by
      rw [Nat.add_sub_cancel' hk]; exact hRn
    obtain ⟨R1, h1, -⟩ := run_prefix hRn'
    obtain ⟨R, hR, hR1⟩ := run_prefix (m := k) (n := 1) h1
    have hne := ne_final_of_run_succ hR1
    rw [run_succ_of_ne_final hne, Option.bind_eq_bind, Option.bind_eq_some_iff] at hR1
    obtain ⟨R2, hs, -⟩ := hR1
    obtain ⟨ins, hf⟩ : ∃ ins, guestProgram.fetch R.pc = some ins := by
      cases hf : guestProgram.fetch R.pc with
      | none => rw [step_eq_none_of_fetch_eq_none hf] at hs; cases hs
      | some ins => exact ⟨ins, rfl⟩
    obtain ⟨i, op, hpc, hop, hio, hsm⟩ := fetch_op hC hf
    obtain ⟨fp, hfp, hfpR⟩ := hfr k (by omega) R hR
    have hstep : step guestProgram img' R = step guestProgram r.img R := by
      rw [step_of_fetch_eq_some hf] at hs
      rw [step_of_fetch_eq_some hf, step_of_fetch_eq_some hf, hs]
      obtain ⟨Rpc, Rfp⟩ := R
      obtain rfl : Rpc = g ^ (i : ℕ) := hpc
      obtain rfl : Rfp = g ^ fp := hfpR
      exact executeWith_retok hκ hag htk hfp hio hsm (hty k (by omega) i fp op hfp hR hop) hs
    have e1 : ∀ {κ : ℕ} (L : MemoryImage κ), run guestProgram L 1 R = step guestProgram L R >>= run guestProgram L 0 :=
      fun L ↦ run_succ_of_ne_final hne 0
    rw [run_add k 1, run_add k 1, ih (by omega), hR]
    show run guestProgram img' 1 R = run guestProgram r.img 1 R
    rw [e1 img', e1 r.img, hstep, hs]
    rfl

/-- **`RunRetok`.** -/
theorem runRetok : RunRetok := by
  intro r C τ κ' img' hC hty hκ hrun hfr hag htk
  exact run_retok hC (fun k hk pc fp op _ ↦ hty k hk pc fp op) hκ hrun hfr hag htk

end

end LeanVM.Guest.EndExec
