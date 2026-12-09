/-
  LeanVM.Guest.CoreMode.Fam.RefValid

  `Ref.Ok.valid` from the reference's token map (`validOfTok`): the run's `KECCAK` steps in the order
  of the chains the token map names hold, row by row.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefValidT
import LeanVM.Prover.ExecuteSound
import LeanVM.Prover.ExecuteStream
import LeanVM.Prover.ExecuteCompleteLog
import LeanVM.Semantics.Lemmas

/-!
# The reference execution from its token map

`keccakRow_of`: a `KECCAK` row holds from its cells' words in the executor's form. `kIdx_lt`: a
`KECCAK` step's index among the run's is below those of the steps after it. `orderPos_succ`: a
continued step sits right after the step it continues. `validOfTok` is `ValidOfTok`.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Mode
open LeanVM.Prover.Exec

@[expose] public section

/-- **A `KECCAK` row holds** at `(g^pc, g^fp)` from its cells' words: its message cells' words `cells`, its output
from them, the state `prev` and the hinted value `v`, its token cell holding `g^p` when linked, its output cells
the output's words and its token's cell `g^(p + 1)` under `more`. -/
theorem keccakRow_of {prog : LeanIsaProgram} {adv : Advice} {C : Ctx} (hC : Ctx.of prog adv = .ok C)
    {rd : K → Option E} {pc fp : ℕ} {ins : Array ℕ} {tok out : ℕ} {imm : K} {f : KeccakFlags}
    (hop : C.ops[pc]? = some (.keccak ins tok out imm f)) {cells : Fin 9 → E} {p : ℕ} {prev : KeccakState}
    {v : Vector UInt8 18} {O : KeccakState}
    (hget : ∀ c, f.skips c = false → rd (g ^ kCell fp ins c) = some (cells c))
    (hskip : ∀ c, f.skips c = true → cells c = 0) (ho : kOutput cells imm f prev v = some O)
    (hlr : f.linked = true → rd (g ^ (fp + tok)) = some (ofK (addressOfIndex p)))
    (hout : match f.sw with
      | some c => (cells 0).limb 0 = 0 ∧ ∃ a b, rd (g ^ (fp + out)) = some a ∧
          rd (g ^ (fp + (out + 1))) = some b ∧ streamWindow c a b = outputValue O
      | none => (f.w0 = true → rd (g ^ (fp + out)) = some (firstOutputCell O)) ∧
          (f.w1 = true → rd (g ^ (fp + (out + 1))) = some (secondOutputCell f.trunc O)))
    (hmr : f.more = true → rd (g ^ (fp + (out + 2))) = some (ofK (addressOfIndex (p + 1)))) :
    keccakRow? prog rd p prev v ⟨g ^ pc, g ^ fp⟩ = some O := by
  obtain ⟨hsize, hdec⟩ := ctx_of_spec hC
  obtain ⟨hpc, hop'⟩ := Array.getElem?_eq_some_iff.mp hop
  have hpc2 : pc < 2 ^ prog.logSize := hsize ▸ hpc
  have hopd := hdec pc hpc2 hpc
  rw [hop'] at hopd
  have hfetch : prog.fetch (g ^ pc) = some (prog.instructions ⟨pc, hpc2⟩) := prog.fetch_gpow ⟨pc, hpc2⟩
  generalize prog.instructions ⟨pc, hpc2⟩ = instr at hfetch hopd
  cases instr with
  | keccak om orun ob8 otok oout imm' f' =>
    obtain ⟨rfl, rfl, htok, hout', l, rfl, hfwd⟩ := hopd
    unfold keccakRow?
    rw [hfetch]
    dsimp only
    have hl9 : l.length = 9 := by rw [← hfwd.length_eq, List.length_finRange]
    have hmsg : readMessage rd (g ^ fp) (keccakMessageOffset om orun ob8) f.skips = some cells := by
      refine readMessage_eq (fun c hc ↦ ?_) hskip
      have h1 := forall₂_getElem hfwd (i := c.val) (by simp) (by rw [hl9]; exact c.isLt)
      simp only [List.getElem_finRange, Fin.cast_mk] at h1
      have hkc : kCell fp l.toArray c = fp + l[c.val]'(by rw [hl9]; exact c.isLt) := by
        simp [kCell, Array.getD, hl9, c.isLt]
      rw [← h1, ← pow_add, ← hkc]
      exact hget c hc
    rw [hmsg]
    simp only [Option.bind_eq_bind, Option.bind_some]
    obtain ⟨inp, hinp, hF⟩ : ∃ inp, keccakInput f cells imm prev v.toList = some inp ∧ keccakF1600 inp = O := by
      simpa [kOutput] using ho
    rw [hinp]
    simp only [Option.bind_some, hF]
    have hlr' : f.linked = true → rd (g ^ fp * otok) = some (ofK (addressOfIndex p)) := fun h ↦ by
      rw [← htok, ← pow_add]; exact hlr h
    have hmr' : f.more = true → rd (g ^ fp * (g ^ 2 * oout)) = some (ofK (addressOfIndex (p + 1))) := fun h ↦ by
      rw [← hout', ← pow_add, ← pow_add, Nat.add_comm 2 out]; exact hmr h
    have hr0 : rd (g ^ fp * oout) = rd (g ^ (fp + out)) := by rw [← hout', ← pow_add]
    have hr1 : rd (g ^ fp * (g * oout)) = rd (g ^ (fp + (out + 1))) := by
      rw [← hout', ← pow_succ', ← pow_add]
    rw [hr0, hr1]
    cases hl : f.linked <;> cases hm : f.more <;> simp only [hl, hm, Bool.false_eq_true,
      ↓reduceIte, true_implies, false_implies] at hlr' hmr' ⊢
    all_goals
      rcases hsw : f.sw with _ | c <;> simp only [hsw] at hout ⊢
      · obtain ⟨hw0, hw1⟩ := hout
        cases h0 : f.w0 <;> cases h1 : f.w1 <;>
          simp_all [guard_some]
      · obtain ⟨h0, a, b, ha, hb, hw⟩ := hout
        simp_all [guard_some]
  | _ => simp [OpOf] at hopd

/-- A `KECCAK` in the program is fetched as one. -/
theorem fetch_keccak {prog : LeanIsaProgram} {adv : Advice} {C : Ctx} (hC : Ctx.of prog adv = .ok C) {pc : ℕ}
    {ins : Array ℕ} {tok out : ℕ} {imm : K} {f : KeccakFlags} (hop : C.ops[pc]? = some (.keccak ins tok out imm f)) :
    ∃ i, prog.fetch (g ^ pc) = some i ∧ i.opcode = .keccak := by
  obtain ⟨hsize, hdec⟩ := ctx_of_spec hC
  obtain ⟨hpc, hop'⟩ := Array.getElem?_eq_some_iff.mp hop
  have hpc2 : pc < 2 ^ prog.logSize := hsize ▸ hpc
  have hopd := hdec pc hpc2 hpc
  rw [hop'] at hopd
  refine ⟨_, prog.fetch_gpow ⟨pc, hpc2⟩, ?_⟩
  generalize prog.instructions ⟨pc, hpc2⟩ = instr at hopd
  cases instr <;> simp_all [OpOf, LeanIsaInstruction.opcode]

section

variable {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ}

/-- **A `KECCAK` step's index is below those of the steps after it**, on a run that goes on. -/
theorem kIdx_lt {k k' : ℕ} (hkk : k < k') {r : Registers K} (hk : run prog L k Registers.initial = some r)
    (hf : ∃ i, prog.fetch r.pc = some i ∧ i.opcode = .keccak) {r' : Registers K}
    (hk' : run prog L k' Registers.initial = some r') : kIdx prog L k < kIdx prog L k' := by
  obtain ⟨d, rfl⟩ : ∃ d, k' = (k + 1) + d := ⟨k' - k - 1, by omega⟩
  obtain ⟨r1, h1, -⟩ := run_prefix hk'
  have hne : r ≠ Registers.final prog := by
    obtain ⟨r0, h0, h01⟩ := run_prefix h1
    rw [hk] at h0; cases h0
    exact ne_final_of_run_succ h01
  have hs : LeanVM.Semantics.step prog L r = some r1 := by
    have h1' : run prog L 1 r = some r1 := by rw [run_add, hk] at h1; exact h1
    rw [run_succ_of_ne_final hne] at h1'
    obtain ⟨x, hx, hx1⟩ := Option.bind_eq_some_iff.mp h1'
    rw [run_zero] at hx1; cases hx1; exact hx
  obtain ⟨i, hi, hik⟩ := hf
  unfold kIdx
  rw [keccakStepsInRun_add h1, keccakStepsInRun_add (n := 1) hk]
  simp [keccakStepsInRun, hi, hs, hik]

/-- Two `KECCAK` steps of a run with one index are one step. -/
theorem kIdx_inj {k k' : ℕ} {r r' : Registers K} (hk : run prog L k Registers.initial = some r)
    (hf : ∃ i, prog.fetch r.pc = some i ∧ i.opcode = .keccak) (hk' : run prog L k' Registers.initial = some r')
    (hf' : ∃ i, prog.fetch r'.pc = some i ∧ i.opcode = .keccak) (h : kIdx prog L k = kIdx prog L k') : k = k' := by
  rcases Nat.lt_trichotomy k k' with hl | he | hl
  · exact absurd h (kIdx_lt hl hk hf hk').ne
  · exact he
  · exact absurd h (kIdx_lt hl hk' hf' hk).ne'

/-- **Each `KECCAK` step of a run is reached**: the `j`-th at a step `k` with index `j`. -/
theorem keccakStepsInRun_get : ∀ (n : ℕ) (r : Registers K) {r'' : Registers K}, run prog L n r = some r'' →
    ∀ j (hj : j < (keccakStepsInRun prog L n r).length), ∃ k < n,
      run prog L k r = some (keccakStepsInRun prog L n r)[j] ∧ (keccakStepsInRun prog L k r).length = j ∧
        ∃ i, prog.fetch (keccakStepsInRun prog L n r)[j].pc = some i ∧ i.opcode = .keccak
  | 0, _, _, _, j, hj => by simp [keccakStepsInRun] at hj
  | n + 1, r, r'', h, j, hj => by
    have hne := ne_final_of_run_succ h
    rw [run_succ_of_ne_final hne, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r1, hs, hrest⟩ := h
    obtain ⟨ins, hins⟩ : ∃ ins, prog.fetch r.pc = some ins := by
      cases hf : prog.fetch r.pc with
      | none => rw [step_eq_none_of_fetch_eq_none hf] at hs; exact absurd hs (by simp)
      | some ins => exact ⟨ins, rfl⟩
    have e : keccakStepsInRun prog L (n + 1) r =
        (if ins.opcode = .keccak then [r] else []) ++ keccakStepsInRun prog L n r1 := by
      simp only [keccakStepsInRun, hins, hs]
    have hrun : ∀ k, run prog L (k + 1) r = run prog L k r1 := fun k ↦ by
      rw [run_succ_of_ne_final hne]; simp [hs]
    have ek : ∀ k, keccakStepsInRun prog L (k + 1) r =
        (if ins.opcode = .keccak then [r] else []) ++ keccakStepsInRun prog L k r1 := fun k ↦ by
      simp only [keccakStepsInRun, hins, hs]
    simp only [e] at hj ⊢
    by_cases hk : ins.opcode = .keccak
    · simp only [hk, ↓reduceIte, List.singleton_append, List.length_cons] at hj ⊢
      cases j with
      | zero => exact ⟨0, by omega, by simp, by simp [keccakStepsInRun], ins, by simpa using hins, hk⟩
      | succ j =>
        obtain ⟨k, hkn, h1, h2, h3⟩ := keccakStepsInRun_get n r1 hrest j (by omega)
        exact ⟨k + 1, by omega, by rw [hrun]; simpa using h1, by rw [ek]; simp [hk, h2],
          by simpa using h3⟩
    · simp only [hk, ↓reduceIte, List.nil_append] at hj ⊢
      obtain ⟨k, hkn, h1, h2, h3⟩ := keccakStepsInRun_get n r1 hrest j hj
      exact ⟨k + 1, by omega, by rw [hrun]; exact h1, by rw [ek]; simp [hk, h2], h3⟩

end

/-- **A continued step sits right after the step it continues.** -/
theorem orderPos_succ {ks : Array KStep} (hc : ChainOk ks) {j w : ℕ} (h : kPred ks j = some w) :
    orderPos ks j = orderPos ks w + 1 := by
  have hnd := keccakOrder_nodup hc
  have hlt : ∀ y ∈ keccakOrder ks, y < ks.size := fun y hy ↦ (keccakOrder_mem hc).mp hy
  obtain ⟨i, hi, hi1⟩ := infix_getElem? (keccakOrder_adj hc h)
  unfold orderPos
  rw [positionsOf_getD hnd hlt hi, positionsOf_getD hnd hlt hi1]

/-- A word read at a cell below `maxCells` of an image within `2^28` words is the reference's. -/
theorem refMem_of_read {κ : ℕ} (hκ : κ ≤ 28) {img : MemoryImage κ} {c : ℕ} {x : E} (hc : c < maxCells)
    (h : img.read (g ^ c) = some x) : refMem img c = x := by
  have hlt := lt_of_read hκ (by unfold maxCells at hc; omega) h
  have := MemoryImage.read_gpow (by omega) img ⟨c, hlt⟩
  simp only [addressOfIndex] at this
  rw [this] at h
  rw [refMem, dite_eq_left hlt]
  exact Option.some.inj h

/-- An instruction's `pc` is below `2^63`. -/
theorem pc_lt {prog : LeanIsaProgram} {adv : Advice} {C : Ctx} (hC : Ctx.of prog adv = .ok C) {pc : ℕ} {op : Op}
    (hop : C.ops[pc]? = some op) : pc < 2 ^ 63 := by
  obtain ⟨hsize, -⟩ := ctx_of_spec hC
  obtain ⟨hpc, -⟩ := Array.getElem?_eq_some_iff.mp hop
  have h1 : 2 ^ prog.logSize ≤ 2 ^ maxLogBytecode := Nat.pow_le_pow_right (by norm_num) prog.logSize_le
  have h2 : 2 ^ maxLogBytecode < 2 ^ 63 := Nat.pow_lt_pow_right (by norm_num) (by unfold maxLogBytecode; norm_num)
  omega

/-- An instruction fetched as a `KECCAK` is one. -/
theorem op_keccak {prog : LeanIsaProgram} {adv : Advice} {C : Ctx} (hC : Ctx.of prog adv = .ok C) {pc : ℕ}
    {op : Op} (hop : C.ops[pc]? = some op) (hf : ∃ i, prog.fetch (g ^ pc) = some i ∧ i.opcode = .keccak) :
    ∃ ins tok out imm f, op = .keccak ins tok out imm f := by
  obtain ⟨hsize, hdec⟩ := ctx_of_spec hC
  obtain ⟨hpc, hop'⟩ := Array.getElem?_eq_some_iff.mp hop
  have hpc2 : pc < 2 ^ prog.logSize := hsize ▸ hpc
  have hopd := hdec pc hpc2 hpc
  rw [hop'] at hopd
  obtain ⟨i, hi, hik⟩ := hf
  rw [prog.fetch_gpow ⟨pc, hpc2⟩] at hi
  cases hi
  generalize prog.instructions ⟨pc, hpc2⟩ = instr at hopd hik
  cases instr <;> cases op <;> simp_all [OpOf, LeanIsaInstruction.opcode]

/-- `ksRef`'s continuations are `contRef`'s. -/
theorem kPred_ksRef_eq {κ : ℕ} {prog : LeanIsaProgram} {C : Ctx} {img : MemoryImage κ} {τ : ℕ → Option ℕ}
    {V : ℕ → Vector UInt8 18} {n j : ℕ} (hj : j < (keccakStepsInRun prog img n Registers.initial).length) :
    kPred (ksRef prog C img τ V n) j = contRef prog C img τ j := by
  simp only [kPred, ksRef, Array.toList_ofFn, List.getElem?_ofFn, hj, ↓reduceDIte, Option.bind_some]

/-- `ksRef`'s hinted values are `V`. -/
theorem kFree_ksRef {κ : ℕ} {prog : LeanIsaProgram} {C : Ctx} {img : MemoryImage κ} {τ : ℕ → Option ℕ}
    {V : ℕ → Vector UInt8 18} {n j : ℕ} (hj : j < (keccakStepsInRun prog img n Registers.initial).length) :
    LeanVM.Guest.kFree (ksRef prog C img τ V n) j = V j := by
  simp [LeanVM.Guest.kFree, ksRef, List.getD_eq_getElem?_getD, Array.toList_ofFn, hj]

/-- The empty memory. -/
private def mem0 : Mem := ⟨#[], #[], #[], #[], 0, #[]⟩

/-- **`Ref.Ok.valid` from the token map**: each `KECCAK` step holds at its position in the chains' order. -/
theorem validOfTok : ValidOfTok := by
  intro r C τ S V hC hR hb hrun hlen hκ himg hret hrows
  set regs := keccakStepsInRun guestProgram r.img r.n Registers.initial with hregs
  set ks := ksRef guestProgram C r.img τ V r.n with hks
  have hc : ChainOk ks := chainOk_ksRef hR r.n
  have hsz : ks.size = regs.length := size_ksRef V r.n
  have hrd : ∀ c x, c < maxCells → r.img.read (g ^ c) = some x → r.img.read (g ^ c) = some (refMem r.img c) :=
    fun c x hc h ↦ by rw [refMem_of_read hκ hc h]; exact h
  have hrt : ∀ c w, τ c = some w → r.img.read (g ^ c) = some (ofK (addressOfIndex (orderPos ks w + 1))) :=
    fun c w h ↦ hret c w h
  have key : ∀ j < ks.size, ∀ prev, (∀ w, kPred ks j = some w → prev = S w) →
      keccakRow? guestProgram r.img.read (orderPos ks j) prev (LeanVM.Guest.kFree ks j) (regs.getD j ⟨0, 0⟩) =
        some (S j) := by
    intro j hj prev hprev
    rw [hsz] at hj
    obtain ⟨k, hkn, hk, hkj, hkf⟩ := keccakStepsInRun_get r.n Registers.initial hrun j hj
    have hkj' : kIdx guestProgram r.img k = j := hkj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    obtain ⟨pc, fp, op, hrg, hop, himgk⟩ := himg k hkn _ hk hkf
    rw [hrg] at hk hkf ⊢
    obtain ⟨ins, tok, out, imm, f, rfl⟩ := op_keccak hC hop hkf
    have hty := hR.typed k hkn pc fp _ hk hop
    have hx := hR.exact k hkn pc fp ins tok out imm f hk hop
    rw [hkj'] at hty hx
    obtain ⟨hcl, htl, hol, hko, hsw0, hwr⟩ := hx
    obtain ⟨-, -, -, hmoreT, hlinkT⟩ := hty
    obtain ⟨imsg, -, iwr, imore⟩ := himgk
    rw [kFree_ksRef hj]
    have hcont : ∀ w, f.linked = true → τ (fp + tok) = some w → kPred ks j = some w := by
      intro w hl hw
      have hex : ∃ k w, ContAt guestProgram C r.img τ k w ∧ kIdx guestProgram r.img k = j :=
        ⟨k, w, ⟨pc, fp, ins, tok, out, imm, f, hk, hop, hl, hw⟩, hkj'⟩
      have hsel : contRef guestProgram C r.img τ j = some hex.choose_spec.choose := by
        rw [contRef]
        split_ifs
        rfl
      obtain ⟨k0, hc0, hk0⟩ := contRef_spec hsel
      obtain ⟨pc0, fp0, ins0, tok0, out0, imm0, f0, hr0, hop0, -, hw0⟩ := hc0
      have hk0n : k0 < r.n := by
        by_contra hge
        have := kIdx_lt (lt_of_lt_of_le hkn (Nat.le_of_not_lt hge)) hk (fetch_keccak hC hop) hr0
        omega
      obtain rfl : k0 = k := kIdx_inj hr0 (fetch_keccak hC hop0) hk (fetch_keccak hC hop) (hk0.trans hkj'.symm)
      rw [hk] at hr0
      obtain ⟨hpc0, hfp0⟩ := Registers.mk.inj (Option.some.inj hr0)
      obtain rfl : pc = pc0 := gpow_inj (pc_lt hC hop) (pc_lt hC hop0) hpc0
      rw [hop] at hop0
      cases hop0
      have hx0 := hR.exact k0 hk0n pc fp0 ins tok out imm f (by rw [hk, hfp0]) hop
      obtain rfl : fp = fp0 := gpow_inj (by unfold maxCells at htl; omega)
        (by have := hx0.2.1; unfold maxCells at this; omega) hfp0
      rw [hw] at hw0
      have hct : contRef guestProgram C r.img τ j = some w := by rw [hsel, ← hw0]
      rw [hks, kPred_ksRef_eq hj]
      exact hct
    have e0 : ∀ v, r.img.read (g ^ (fp + out)) = some v → r.img.read (g ^ (fp + out)) = some (refMem r.img (fp + out)) :=
      fun v h ↦ hrd _ v (by unfold maxCells at hol ⊢; omega) h
    have e1 : ∀ v, r.img.read (g ^ (fp + (out + 1))) = some v →
        r.img.read (g ^ (fp + (out + 1))) = some (refMem r.img (fp + (out + 1))) :=
      fun v h ↦ hrd _ v (by unfold maxCells at hol ⊢; omega) h
    refine keccakRow_of hC hop (cells := kCells (refMem r.img) fp ins f) (fun c hc ↦ ?_) (fun c hc ↦ by simp [kCells, hc])
      ?_ (fun hl ↦ ?_) ?_ (fun hm ↦ hrt _ _ (hmoreT hm))
    · obtain ⟨v, hv⟩ := imsg c hc
      rw [hrd _ _ (hcl c) hv]
      simp [kCells, hc]
    · cases hl : f.linked
      · rw [hl] at hko
        unfold kOutput at hko ⊢
        rw [keccakInput_unlinked hl _ _ prev zeroState]
        simpa [refPrev] using hko
      · rw [hl] at hko
        obtain ⟨w, hw⟩ := hlinkT hl
        rw [hprev w (hcont w hl hw)]
        simpa [refPrev, hw] using hko
    · obtain ⟨w, hw⟩ := hlinkT hl
      rw [orderPos_succ hc (hcont w hl hw)]
      exact hrt _ _ hw
    · have iw := iwr mem0 (S j)
      unfold KWrRef at hwr
      unfold kWrites at iw
      rcases hsw : f.sw with _ | c <;> simp only [hsw] at hwr iw ⊢
      · obtain ⟨hw0, hw1⟩ := hwr
        refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
        · obtain ⟨v, hv⟩ := iw (fp + out, firstOutputCell (S j)) (List.mem_append_left _ (by simp [h0]))
          rw [e0 v hv, hw0 h0]
        · obtain ⟨v, hv⟩ := iw (fp + (out + 1), secondOutputCell f.trunc (S j))
            (List.mem_append_right _ (by simp [h1]))
          rw [e1 v hv, hw1 h1]
      · obtain ⟨a, ha⟩ := iw _ List.mem_cons_self
        obtain ⟨b, hb⟩ := iw _ (List.mem_cons_of_mem _ List.mem_cons_self)
        refine ⟨hsw0 (by simp [hsw]), _, _, e0 a ha, e1 b hb, ?_⟩
        have := streamWindow_streamCells c (refMem r.img (fp + out)) (refMem r.img (fp + (out + 1))) (outputValue_length (S j))
        rw [hwr] at this
        exact this
  have hv := validExecution_order hb hrun hc hsz.symm (by rw [hsz]; exact hlen) S key
  show ValidExecution _ _ ⟨r.κ, r.img, r.n, r.rows⟩ ∧ Execution.KeccakRowsExact ⟨r.κ, r.img, r.n, r.rows⟩
  rw [hrows]
  exact hv

end

end LeanVM.Guest.EndExec
