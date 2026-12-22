module

public import ProverAsm.Model.Shim.Lists
public import ProverAsm.Model.Execute.Execute

/-!
# The shim's decoder on a valid input

`decode_okOr`: on the words an input `x` spells (`InputAt`'s areas, `Encodes`), a valid `x`
(`ValidInput`), `decode` returns, but where an allocation fails, the program's instructions
(`Op.toIsa` giving the statement's), its hints `pc` by `pc` as the Rust's (`RHint.ofExec`) in an
order `hs` the statement's lists take (`Encodes`'s), `main`'s frame, the witness and the public
input.

`programNew_okOr`: `Program::new`'s checks pass on those instructions (`encode_valid`: each
instruction's tuple passes the verifier's check of its slots).

`compiled_spec`: for every iteration order of the hint map, the compiled program is good
(`Compiled.Good`) and encodes the statement's program (`Compiled.Encodes`); `execute_advice_eq`:
the advice it exports gives `Exec.execute` the same execution as the statement's advice.

`start_okOr`, `start_executeOnce`, `start_executeOnce_inputAt`: `start` on the input's words
returns the decoded program, and the model of `execute_once` on the plan `Plan::new` builds
computes the statement's `execute` (`executeOnce_compiled`).
-/

namespace ProverAsm.Model.Shim

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Arithmetization
open ProverAsm.Model.Execute ProverAsm.Statement

@[expose] public section

/-! ## The input's header and contents -/

/-- An area's count and pointer, as `area` checks them for elements of `align` bytes. -/
def AreaOk (ptr count align : Nat) : Prop :=
  count < 2 ^ 32 ∧ (count ≠ 0 → ptr ≠ 0 ∧ ptr % align = 0)

theorem AreaOk.of_wordArea {R : BitVec 64 → Prop} {d : DataMem} {ptr count : Nat} {ws : List Nat}
    (h : WordArea R d ptr count ws) : AreaOk ptr count 8 :=
  ⟨h.1, fun hc ↦ let ⟨a, b, _⟩ := h.2 hc; ⟨a, b⟩⟩

theorem AreaOk.of_byteArea {R : BitVec 64 → Prop} {d : DataMem} {ptr : Nat} {bs : List UInt8}
    (h : ByteArea R d ptr bs) : AreaOk ptr bs.length 1 :=
  ⟨h.1, fun hc ↦ ⟨(h.2 fun e ↦ hc (by simp [e])).1, Nat.mod_one _⟩⟩

theorem area_okOr {ptr count align : Nat} (h : AreaOk ptr count align) :
    OkOr (area ptr count align) () := by
  obtain ⟨h1, h2⟩ := h
  unfold area
  rw [ite_eq_right (by omega)]
  by_cases h0 : count = 0
  · rw [ite_eq_left h0]; exact OkOr.pure _
  · rw [ite_eq_right h0, ite_eq_right (by have := h2 h0; omega)]; exact OkOr.pure _

/-- The input struct's words, for the areas at `p..` and the input `x`. -/
def Header.ofInput (x : Input) (A : Areas) (pI pH pA pNB pNL pS pE pV : Nat) : Header :=
  ⟨pI, A.instructions.length, pH, A.hints.length, pA, A.armSizes.length, pNB,
    (ProverAsm.Statement.nameBytes A.names).length, pNL, A.names.length, pS, A.streams.length, pE, A.entries.length,
    pV, A.values.length, x.adv.mainFrame, publicInputWords x.input, x.rho⟩

/-- What the areas hold, as the slices `area` makes. -/
def Contents.ofAreas (A : Areas) : Contents :=
  ⟨A.instructions, A.hints, A.armSizes, ProverAsm.Statement.nameBytes A.names, A.names.map (·.toUTF8.size),
    A.streams, A.entries, A.values.map limbWords⟩

/-! ## Lists -/

theorem forall₂_map_eq {α β γ : Type} {r : α → β → Prop} {f : α → γ} {g : β → γ}
    (h : ∀ a b, r a b → f a = g b) :
    ∀ {as : List α} {bs : List β}, List.Forall₂ r as bs → as.map f = bs.map g
  | _, _, .nil => rfl
  | _, _, .cons hab hs => by rw [List.map_cons, List.map_cons, h _ _ hab, forall₂_map_eq h hs]

/-- The instruction records decode, to instructions that encode to the statement's. -/
theorem decodeOps_of_forall₂ (hg : GInj) :
    ∀ {recs : List (List Nat)} {inss : List LeanIsaInstruction},
      List.Forall₂ OpRec recs inss → (∀ i ∈ inss, (Exec.decode i).isSome) →
      ∃ ops : List Op, (recs.mapM decodeOp : Except Nat (List Op)) = .ok ops ∧
        ops.map Op.toIsa = inss ∧ ∀ op ∈ ops, op.Fits
  | [], [], .nil, _ => ⟨[], rfl, rfl, by simp⟩
  | r :: rs, i :: is, .cons h hs, hd => by
    obtain ⟨op, hop, hto, hfit⟩ := decodeOp_opRec hg h
    obtain ⟨ops, hops, hmap, hf⟩ := decodeOps_of_forall₂ hg hs fun j hj ↦ hd j (by simp [hj])
    refine ⟨op :: ops, ?_, ?_, ?_⟩
    · rw [List.mapM_cons, hop, hops]; rfl
    · rw [List.map_cons, hto, hmap]
    · intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · exact hfit (hd i (by simp))
      · exact hf o ho

/-- The pcs of a hint list ascend where its lists' do. -/
theorem hintList_pcs_pairwise :
    ∀ hs : List (Nat × List Exec.Hint), (hs.map (·.1)).Pairwise (· < ·) →
      ((hintList hs).map (·.1)).Pairwise (· ≤ ·)
  | [], _ => by simp [hintList]
  | e :: hs, h => by
    rw [List.map_cons, List.pairwise_cons] at h
    rw [hintList_cons, List.map_append, List.pairwise_append]
    refine ⟨?_, hintList_pcs_pairwise hs h.2, ?_⟩
    · rw [List.map_map]
      exact List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ ↦ le_rfl)
    · intro a ha b hb
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp ha'
      obtain ⟨e', he', hqe⟩ := mem_hintList hq
      have := h.1 _ (List.mem_map_of_mem he')
      show e.1 ≤ q.1
      rw [hqe]
      exact Nat.le_of_lt this

/-! ## `decode` -/

/-- **`decode` on the input `x`'s words**, where the allocator does not fail: the instructions, the
hints `pc` by `pc` in an order `hs` of the statement's lists, `main`'s frame, the witness and the
public input. -/
theorem decode_okOr (hg : GInj) {x : Input} {A : Areas} (hv : ValidInput x) (he : Encodes x A)
    (hmf : x.adv.mainFrame < 2 ^ 32) {pI pH pA pNB pNL pS pE pV : Nat}
    (hI : AreaOk pI A.instructions.length 8) (hH : AreaOk pH A.hints.length 8)
    (hA : AreaOk pA A.armSizes.length 8)
    (hNB : AreaOk pNB (ProverAsm.Statement.nameBytes A.names).length 1)
    (hNL : AreaOk pNL A.names.length 8) (hS : AreaOk pS A.streams.length 8)
    (hE : AreaOk pE A.entries.length 8) (hV : AreaOk pV A.values.length 8) :
    ∃ (hs : List (Nat × List Exec.Hint)) (ops : List Op),
      hs.Perm (x.adv.hints.filter (!·.2.isEmpty)) ∧ (hs.map (·.1)).Pairwise (· < ·) ∧
      ops.map Op.toIsa = (List.finRange (2 ^ x.prog.logSize)).map x.prog.instructions ∧
      (∀ op ∈ ops, op.Fits) ∧ (hintList hs).length < 2 ^ 32 ∧
      OkOr (decode (Header.ofInput x A pI pH pA pNB pNL pS pE pV) (Contents.ofAreas A))
        ⟨ops, hs.map fun e ↦ (e.1, e.2.map RHint.ofExec), x.adv.mainFrame, x.adv.streams,
          (x.input.word0, x.input.word1)⟩ := by
  obtain ⟨hlog, hdec, hhint, hnd, hsnd⟩ := hv
  obtain ⟨hins, ⟨hs, hperm, hpw, hrecs, harms⟩, harm32, hstr, hent, hval⟩ := he
  have hinsF := allPairs_iff_forall₂.mp hins
  have hrecsF := allPairs_iff_forall₂.mp hrecs
  have hstrF := allPairs_iff_forall₂.mp hstr
  obtain ⟨ops, hops, hmap, hfits⟩ := decodeOps_of_forall₂ hg hinsF fun i hi ↦ by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi
    exact hdec j
  have hmemx : ∀ e ∈ hs, e ∈ x.adv.hints := fun e he ↦
    (List.mem_filter.mp (hperm.mem_iff.mp he)).1
  have hne : ∀ e ∈ hs, e.2 ≠ [] := fun e he h ↦ by
    have := (List.mem_filter.mp (hperm.mem_iff.mp he)).2
    simp [h] at this
  have hlen : ops.length = 2 ^ x.prog.logSize := by
    have := congrArg List.length hmap
    simpa using this
  have hshape : ∀ q ∈ hintList hs, ProverAsm.Statement.Hint.Shaped q.2 := by
    intro q hq
    obtain ⟨e, he, hqe⟩ := List.mem_flatMap.mp hq
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hqe
    exact (hhint e (hmemx e he)).2 h hh
  have hpcs : ((hintList hs).map (·.1)) = A.hints.map (·.getD 0 0) :=
    (forall₂_map_eq (f := fun r : List Nat ↦ r.getD 0 0) (g := fun e : Nat × Exec.Hint ↦ e.1)
      (fun _ _ hr ↦ HintRec.pc hr) hrecsF).symm
  have hcount : (hintList hs).length < 2 ^ 32 := by
    rw [← hrecsF.length_eq]; exact hH.1
  refine ⟨hs, ops, hperm, hpw, hmap, hfits, hcount, ?_⟩
  unfold decode
  dsimp only [Header.ofInput, Contents.ofAreas]
  refine (area_okOr hI).bind ?_
  refine (area_okOr hH).bind ?_
  refine (area_okOr hA).bind ?_
  refine (area_okOr hNB).bind ?_
  refine (area_okOr hNL).bind ?_
  refine (area_okOr hS).bind ?_
  refine (area_okOr hE).bind ?_
  refine (area_okOr hV).bind ?_
  refine OkOr.reserve.bind ?_
  refine (OkOr.of_eq (decodeNames_eq A.names []) (OkOr.pure _)).bind ?_
  refine OkOr.reserve.bind ?_
  refine (OkOr.lift hops).bind ?_
  obtain ⟨n, hn⟩ := checkPcs_ok ops.length A.hints none 0 (fun r hr ↦ by
      have : r.getD 0 0 ∈ (hintList hs).map (·.1) := by
        rw [hpcs]; exact List.mem_map_of_mem hr
      obtain ⟨q, hq, hqr⟩ := List.mem_map.mp this
      obtain ⟨e, he, hqe⟩ := mem_hintList hq
      rw [← hqr, hqe, hlen]
      exact (hhint e (hmemx e he)).1)
    (by rw [← hpcs]; exact hintList_pcs_pairwise hs hpw) (by simp)
  refine (OkOr.of_eq hn (OkOr.pure n)).bind ?_
  refine OkOr.reserve.bind ?_
  have hg' := groupHints_okOr (names := A.names) hs [] A.hints A.hints.length [] hpw hne
    (by simp) hrecsF le_rfl hshape (fun s hs' ↦ harm32 s (by rw [harms]; exact hs'))
  rw [List.append_nil, ← harms] at hg'
  refine hg'.bind ?_
  dsimp only
  rw [ite_eq_right (by simp)]
  refine OkOr.reserve.bind ?_
  rw [List.nil_append, hent, hval]
  have hst := decodeStreams_okOr A.names A.streams x.adv.streams [] [] hstrF
  simp only [List.append_nil] at hst
  refine hst.bind ?_
  rw [ite_eq_right (by simp)]
  have hpub : (eOf (List.take 3 (publicInputWords x.input)),
      eOf (List.drop 3 (publicInputWords x.input))) = (x.input.word0, x.input.word1) := by
    unfold publicInputWords
    have e1 : List.take 3 (limbWords x.input.word0 ++ limbWords x.input.word1) =
        limbWords x.input.word0 := List.take_left' rfl
    have e2 : List.drop 3 (limbWords x.input.word0 ++ limbWords x.input.word1) =
        limbWords x.input.word1 := List.drop_left' rfl
    rw [e1, e2, eOf_limbWords, eOf_limbWords]
  refine (OkOr.of_eq (u32Of_eq hmf) (OkOr.pure _)).bind ?_
  rw [hpub]
  exact OkOr.pure _

/-! ## `Program::new` -/

theorem gPowWord_lt : ∀ k < 6, gPowWord k = 2 ^ k := by decide +kernel

theorem gPowWord_zero : gPowWord 0 = 1 := gPowWord_lt 0 (by omega)
theorem gPowWord_one : gPowWord 1 = 2 := gPowWord_lt 1 (by omega)
theorem gPowWord_two : gPowWord 2 = 4 := gPowWord_lt 2 (by omega)
theorem gPowWord_three : gPowWord 3 = 8 := gPowWord_lt 3 (by omega)
theorem gPowWord_four : gPowWord 4 = 16 := gPowWord_lt 4 (by omega)
theorem gPowWord_five : gPowWord 5 = 32 := gPowWord_lt 5 (by omega)

/-- An instruction's tuple passes the verifier's check of its slots. -/
theorem encode_valid (op : Op) : ∃ t, encode op = some t ∧
    instructionValid (fun s ↦ if 3 ≤ s then t.getD (s - 3) 0 else 0) = true := by
  cases op with
  | xor a b c =>
    refine ⟨_, rfl, ?_⟩
    simp [instructionValid, List.range, List.range.loop, gPowWord_zero]
  | mul a b c =>
    refine ⟨_, rfl, ?_⟩
    simp [instructionValid, List.range, List.range.loop, gPowWord_one]
  | jump a b c =>
    refine ⟨_, rfl, ?_⟩
    simp [instructionValid, List.range, List.range.loop, gPowWord_four]
  | set o k =>
    refine ⟨_, rfl, ?_⟩
    simp [instructionValid, List.range, List.range.loop, gPowWord_two]
  | deref o1 o2 o3 mode =>
    refine ⟨_, rfl, ?_⟩
    cases mode <;> simp [instructionValid, List.range, List.range.loop, gPowWord_three]
  | keccak m tail b8 cap out x flags =>
    have hv := (decodeFlags_word flags).2
    simp only [encode, hv, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    simp [instructionValid, List.range, List.range.loop, gPowWord_five, hv]

theorem isPowerOfTwo_two_pow : ∀ n : Nat, (2 ^ n).isPowerOfTwo
  | 0 => Nat.isPowerOfTwo_one
  | n + 1 => by
    rw [Nat.pow_succ]; exact Nat.isPowerOfTwo_mul_two_of_isPowerOfTwo (isPowerOfTwo_two_pow n)

/-- **`Program::new`'s checks pass** on the instructions of a program of `2^n < 2^30`. -/
theorem programNew_okOr {ops : List Op} {n : Nat} (hn : ops.length = 2 ^ n) (hlog : n < 30) :
    OkOr (programNew ops) () := by
  unfold programNew
  have hm := OkOr.mapM (f := fun op ↦ match encode op with
      | some t => (Pure.pure t : Dec (List Nat))
      | none => fail badProgram) (g := fun op ↦ (encode op).getD []) ops fun op _ ↦ by
    obtain ⟨t, ht, -⟩ := encode_valid op
    rw [ht]
    exact OkOr.pure t
  refine hm.bind ?_
  refine OkOr.check (not_not.mpr ⟨hn ▸ isPowerOfTwo_two_pow n, ?_, ?_⟩) badProgram
  · rw [hn]; exact Nat.pow_le_pow_right (by omega) (by omega)
  · refine List.all_eq_true.mpr fun t ht ↦ ?_
    obtain ⟨op, -, rfl⟩ := List.mem_map.mp ht
    obtain ⟨t, het, hv⟩ := encode_valid op
    simpa [het] using hv

/-! ## The compiled program -/

/-- The compiled program of valid decoded instructions and hints, in any iteration order of the
hint map, is good and encodes the statement's program. -/
theorem compiled_spec {x : Input} (hv : ValidInput x) {ops : List Op}
    {hs : List (Nat × List Exec.Hint)} {hints' : List (Nat × List RHint)} {mf : Nat}
    (hperm : hs.Perm (x.adv.hints.filter (!·.2.isEmpty)))
    (hpw : (hs.map (·.1)).Pairwise (· < ·))
    (hmap : ops.map Op.toIsa = (List.finRange (2 ^ x.prog.logSize)).map x.prog.instructions)
    (hfits : ∀ op ∈ ops, op.Fits) (hcount : (hintList hs).length < 2 ^ 32)
    (hp : hints'.Perm (hs.map fun e ↦ (e.1, e.2.map RHint.ofExec))) :
    (Compiled.mk ops.toArray mf hints').Good ∧ (Compiled.mk ops.toArray mf hints').Encodes x.prog := by
  obtain ⟨-, -, hhint, -, -⟩ := hv
  have hlen : ops.length = 2 ^ x.prog.logSize := by simpa using congrArg List.length hmap
  have hmem : ∀ e ∈ hints', ∃ e' ∈ hs, e = (e'.1, e'.2.map RHint.ofExec) := fun e he ↦ by
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp (hp.mem_iff.mp he)
    exact ⟨e', he', rfl⟩
  refine ⟨⟨fun op hop ↦ hfits op (by simpa using hop), ?_, ?_, ?_, ?_⟩, ⟨by simpa using hlen, ?_⟩⟩
  · have h : (hs.map (·.1)).Nodup := hpw.imp fun h ↦ ne_of_lt h
    refine (hp.map (·.1)).nodup_iff.mpr ?_
    simpa [List.map_map, Function.comp_def] using h
  · intro e he
    obtain ⟨e', he', rfl⟩ := hmem e he
    have := (hhint e' (List.mem_filter.mp (hperm.mem_iff.mp he')).1).1
    simpa [hlen] using this
  · intro e he h hh
    obtain ⟨e', he', rfl⟩ := hmem e he
    obtain ⟨h', -, rfl⟩ := List.mem_map.mp hh
    exact RHint.isPrint_ofExec h'
  · have h1 := (hp.flatMap_right (·.2)).length_eq
    have h2 : ((hs.map fun e ↦ (e.1, e.2.map RHint.ofExec)).flatMap (·.2)).length =
        (hintList hs).length := by
      simp [hintList, List.length_flatMap, List.flatMap_map]
    unfold noMark
    simp only at h1 ⊢
    omega
  · intro i hi
    have hi' : i < ops.length := by omega
    have h1 := List.getElem_of_eq hmap (show i < (ops.map Op.toIsa).length by simpa using hi')
    simp only [List.getElem_map, List.getElem_finRange] at h1
    simpa using h1.symm

/-! ## The same execution -/

/-- With distinct keys, `lookup` finds exactly the entries. -/
theorem lookup_eq_some_iff {l : List (Nat × List Exec.Hint)}
    (hd : l.Pairwise fun a b ↦ a.1 ≠ b.1) {pc : Nat} {v : List Exec.Hint} :
    l.lookup pc = some v ↔ (pc, v) ∈ l := by
  induction l with
  | nil => simp
  | cons e es ih =>
    obtain ⟨k, w⟩ := e
    rw [List.pairwise_cons] at hd
    by_cases h : pc = k
    · subst h
      have hn : ∀ v, (pc, v) ∉ es := fun v hv ↦ hd.1 _ hv rfl
      simp [hn, eq_comm]
    · have hb : (pc == k) = false := beq_false_of_ne h
      simp [List.lookup, hb, ih hd.2, h]

/-- Lists of distinct keys with the same nonempty entries look the same, an absent key as `[]`. -/
theorem lookup_getD_eq {l₁ l₂ : List (Nat × List Exec.Hint)}
    (h₁ : l₁.Pairwise fun a b ↦ a.1 ≠ b.1) (h₂ : l₂.Pairwise fun a b ↦ a.1 ≠ b.1)
    (hm : ∀ pc v, v ≠ [] → ((pc, v) ∈ l₁ ↔ (pc, v) ∈ l₂)) (pc : Nat) :
    (l₁.lookup pc).getD [] = (l₂.lookup pc).getD [] := by
  have key : ∀ {l₁ l₂ : List (Nat × List Exec.Hint)}, (l₁.Pairwise fun a b ↦ a.1 ≠ b.1) →
      (l₂.Pairwise fun a b ↦ a.1 ≠ b.1) → (∀ pc v, v ≠ [] → ((pc, v) ∈ l₁ ↔ (pc, v) ∈ l₂)) →
      (l₁.lookup pc).getD [] ≠ [] → (l₁.lookup pc).getD [] = (l₂.lookup pc).getD [] := by
    intro l₁ l₂ h₁ h₂ hm hne
    obtain ⟨v, hv⟩ : ∃ v, l₁.lookup pc = some v := by
      cases hl : l₁.lookup pc with
      | none => rw [hl] at hne; exact absurd rfl hne
      | some v => exact ⟨v, rfl⟩
    rw [hv] at hne ⊢
    have h2 : l₂.lookup pc = some v :=
      (lookup_eq_some_iff h₂).mpr ((hm pc v hne).mp ((lookup_eq_some_iff h₁).mp hv))
    rw [h2]
  by_cases ha : (l₁.lookup pc).getD [] = []
  · by_cases hb : (l₂.lookup pc).getD [] = []
    · rw [ha, hb]
    · exact (key h₂ h₁ (fun pc v hv ↦ (hm pc v hv).symm) hb).symm
  · exact key h₁ h₂ hm ha

/-- Execution depends on the advice's hints only through the table by pc. -/
theorem execute_congr {prog : LeanIsaProgram} {pi : PublicInput} {a b : Exec.Advice}
    (hmf : a.mainFrame = b.mainFrame) (hst : a.streams = b.streams)
    (ht : ProverAsm.Model.Hints.hintTable (2 ^ prog.logSize) a.hints = ProverAsm.Model.Hints.hintTable (2 ^ prog.logSize) b.hints) :
    Exec.execute prog pi a = Exec.execute prog pi b := by
  have hC : Exec.Ctx.of prog a = Exec.Ctx.of prog b := by
    unfold Exec.Ctx.of
    unfold ProverAsm.Model.Hints.hintTable at ht
    rw [ht, hst]
  unfold Exec.execute
  rw [hC, hmf]

/-- **The advice the compiled program exports is the statement's**, up to the hint lists' order:
the same execution. -/
theorem execute_advice_eq {x : Input} {hints' : List (Nat × List RHint)} {ops : List Op}
    {hs : List (Nat × List Exec.Hint)}
    (hnd : (x.adv.hints.map (·.1)).Nodup)
    (hperm : hs.Perm (x.adv.hints.filter (!·.2.isEmpty)))
    (hp : hints'.Perm (hs.map fun e ↦ (e.1, e.2.map RHint.ofExec))) :
    Exec.execute x.prog x.input
      (Compiled.advice ⟨ops.toArray, x.adv.mainFrame, hints'⟩ x.adv.streams) =
    Exec.execute x.prog x.input x.adv := by
  have hadv : (hints'.map fun e ↦ (e.1, e.2.filterMap RHint.toExec)).Perm
      (x.adv.hints.filter (!·.2.isEmpty)) := by
    have h := hp.map fun e ↦ (e.1, e.2.filterMap RHint.toExec)
    rw [List.map_map] at h
    have e : ((fun e : Nat × List RHint ↦ (e.1, e.2.filterMap RHint.toExec)) ∘
        fun e : Nat × List Exec.Hint ↦ (e.1, e.2.map RHint.ofExec)) = id := by
      funext e
      simp [List.filterMap_map, RHint.toExec_ofExec]
    rw [e, List.map_id] at h
    exact h.trans hperm
  have hL : x.adv.hints.Pairwise fun a b ↦ a.1 ≠ b.1 := List.pairwise_map.mp hnd
  have hA : (hints'.map fun e ↦ (e.1, e.2.filterMap RHint.toExec)).Pairwise
      fun a b ↦ a.1 ≠ b.1 := by
    have hn : ((x.adv.hints.filter (!·.2.isEmpty)).map (·.1)).Nodup :=
      hnd.sublist (List.Sublist.map _ List.filter_sublist)
    have := (hadv.map (·.1)).nodup_iff.mpr hn
    exact List.pairwise_map.mp this
  refine execute_congr rfl rfl ?_
  apply Array.ext_getElem?
  intro pc
  dsimp only [Compiled.advice]
  rw [ProverAsm.Model.Hints.hintTable_getElem? hA, ProverAsm.Model.Hints.hintTable_getElem? hL]
  refine ite_congr rfl (fun _ ↦ ?_) (fun _ ↦ rfl)
  congr 1
  refine lookup_getD_eq hA hL (fun pc v hv ↦ ?_) pc
  rw [hadv.mem_iff, List.mem_filter]
  have : (!v.isEmpty) = true := by simpa using hv
  simp [this]

/-! ## `start` -/

/-- **`start` on a valid input's words** returns, but where an allocation fails, the decoded
program `d`; whatever order the hint map iterates in, the compiled program is good, encodes the
statement's program and exports advice with the statement's execution. -/
theorem start_okOr {x : Input} {A : Areas} (hv : ValidInput x) (he : Encodes x A)
    (hmf : x.adv.mainFrame < 2 ^ 32) {pI pH pA pNB pNL pS pE pV : Nat}
    (hI : AreaOk pI A.instructions.length 8) (hH : AreaOk pH A.hints.length 8)
    (hA : AreaOk pA A.armSizes.length 8)
    (hNB : AreaOk pNB (ProverAsm.Statement.nameBytes A.names).length 1)
    (hNL : AreaOk pNL A.names.length 8) (hS : AreaOk pS A.streams.length 8)
    (hE : AreaOk pE A.entries.length 8) (hV : AreaOk pV A.values.length 8) :
    ∃ d : Decoded,
      OkOr (start (Header.ofInput x A pI pH pA pNB pNL pS pE pV) (Contents.ofAreas A)) d ∧
      d.mainFrame = x.adv.mainFrame ∧ d.witness = x.adv.streams ∧
      d.publicInput = (x.input.word0, x.input.word1) ∧
      ∀ hints', hints'.Perm d.hints → (d.compiled hints').Good ∧
        (d.compiled hints').Encodes x.prog ∧
        Exec.execute x.prog x.input ((d.compiled hints').advice d.witness) =
          Exec.execute x.prog x.input x.adv := by
  obtain ⟨hs, ops, hperm, hpw, hmap, hfits, hcount, hok⟩ :=
    decode_okOr gInj hv he hmf hI hH hA hNB hNL hS hE hV
  have hlen : ops.length = 2 ^ x.prog.logSize := by simpa using congrArg List.length hmap
  refine ⟨⟨ops, hs.map fun e ↦ (e.1, e.2.map RHint.ofExec), x.adv.mainFrame, x.adv.streams,
    (x.input.word0, x.input.word1)⟩, ?_, rfl, rfl, rfl, fun hints' hp ↦ ?_⟩
  · unfold start
    exact hok.bind ((programNew_okOr hlen hv.1).bind (OkOr.pure _))
  · obtain ⟨hgood, henc⟩ := compiled_spec hv hperm hpw hmap hfits hcount hp
    exact ⟨hgood, henc, execute_advice_eq hv.2.2.2.1 hperm hp⟩

/-- **The shim's `start` and the model of `execute_once`** compute the statement's `execute`: on a
valid input's words, `start` returns but where an allocation fails the decoded program `d`, and for
every iteration order of its hint map the model of `execute_once` on the plan `Plan::new` builds
(`planNew`) halts with the statement's execution or fails as it fails (`executeOnce_compiled`). -/
theorem start_executeOnce {T : Type} [GPowTable T] [LawfulGPowTable T] {x : Input} {A : Areas}
    (hv : ValidInput x) (he : Encodes x A) (hmf : x.adv.mainFrame < 2 ^ 32)
    {pI pH pA pNB pNL pS pE pV : Nat}
    (hI : AreaOk pI A.instructions.length 8) (hH : AreaOk pH A.hints.length 8)
    (hA : AreaOk pA A.armSizes.length 8)
    (hNB : AreaOk pNB (ProverAsm.Statement.nameBytes A.names).length 1)
    (hNL : AreaOk pNL A.names.length 8) (hS : AreaOk pS A.streams.length 8)
    (hE : AreaOk pE A.entries.length 8) (hV : AreaOk pV A.values.length 8) :
    ∃ d : Decoded,
      OkOr (start (Header.ofInput x A pI pH pA pNB pNL pS pE pV) (Contents.ofAreas A)) d ∧
      ∀ hints', hints'.Perm d.hints →
        Outcome (fun m e ↦ m.unconstrainedReads = #[] ∧ m.cycles = e.stepCount ∧
            m.mem.len = 2 ^ e.logMemorySize ∧
            ∀ i : Fin (2 ^ e.logMemorySize), m.mem.word i = e.memory i)
          (fun m ↦ m.unconstrainedReads ≠ #[])
          (executeOnce T (planNew (d.compiled hints') d.witness).1 d.witness d.publicInput)
          (Exec.execute x.prog x.input x.adv) := by
  obtain ⟨d, hd, hmf', hwit, hpub, hall⟩ := start_okOr hv he hmf hI hH hA hNB hNL hS hE hV
  refine ⟨d, hd, fun hints' hp ↦ ?_⟩
  obtain ⟨hgood, henc, hex⟩ := hall hints' hp
  have := executeOnce_compiled (T := T) hgood henc hv.1 (pi := x.input)
    (witness := d.witness) (by rw [hwit]; exact hv.2.2.2.2)
  rw [hex] at this
  rw [hpub]
  exact this

/-- **`start_executeOnce` on `InputAt`**: the input `x` at `inp`, whose words are valid. -/
theorem start_executeOnce_inputAt {T : Type} [GPowTable T] [LawfulGPowTable T]
    {R : BitVec 64 → Prop} {dm : DataMem} {inp : BitVec 64} {x : Input}
    (hi : InputAt R dm inp x) (hv : ValidInput x) :
    ∃ (A : Areas) (pI pH pA pNB pNL pS pE pV : Nat) (d : Decoded),
      OkOr (start (Header.ofInput x A pI pH pA pNB pNL pS pE pV) (Contents.ofAreas A)) d ∧
      ∀ hints', hints'.Perm d.hints →
        Outcome (fun m e ↦ m.unconstrainedReads = #[] ∧ m.cycles = e.stepCount ∧
            m.mem.len = 2 ^ e.logMemorySize ∧
            ∀ i : Fin (2 ^ e.logMemorySize), m.mem.word i = e.memory i)
          (fun m ↦ m.unconstrainedReads ≠ #[])
          (executeOnce T (planNew (d.compiled hints') d.witness).1 d.witness d.publicInput)
          (Exec.execute x.prog x.input x.adv) := by
  obtain ⟨-, -, hmf, A, pI, pH, pA, pNB, pNL, pS, pE, pV, he, -, hI, hH, hA, hNB, hNL, hS, hE,
    hV⟩ := hi
  obtain ⟨d, hd, h⟩ := start_executeOnce (T := T) hv he hmf (AreaOk.of_wordArea hI)
    (AreaOk.of_wordArea hH) (AreaOk.of_wordArea hA) (AreaOk.of_byteArea hNB)
    (AreaOk.of_wordArea hNL) (AreaOk.of_wordArea hS) (AreaOk.of_wordArea hE)
    (AreaOk.of_wordArea hV)
  exact ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, d, hd, h⟩

/-- **A valid input never gets `BAD_INPUT` or `BAD_PROGRAM`**: for every allocation oracle `start`
fails only with `ALLOC_FAILED`. -/
theorem start_error_allocFailed {x : Input} {A : Areas} (hv : ValidInput x) (he : Encodes x A)
    (hmf : x.adv.mainFrame < 2 ^ 32) {pI pH pA pNB pNL pS pE pV : Nat}
    (hI : AreaOk pI A.instructions.length 8) (hH : AreaOk pH A.hints.length 8)
    (hA : AreaOk pA A.armSizes.length 8)
    (hNB : AreaOk pNB (ProverAsm.Statement.nameBytes A.names).length 1)
    (hNL : AreaOk pNL A.names.length 8) (hS : AreaOk pS A.streams.length 8)
    (hE : AreaOk pE A.entries.length 8) (hV : AreaOk pV A.values.length 8)
    (o : List Bool) (s : Nat)
    (h : start (Header.ofInput x A pI pH pA pNB pNL pS pE pV) (Contents.ofAreas A) o = .error s) :
    s = allocFailed := by
  obtain ⟨d, hd, -⟩ := start_okOr hv he hmf hI hH hA hNB hNL hS hE hV
  rcases hd o with ⟨o', hv'⟩ | hv'
  · have := hv'.symm.trans h
    exact absurd this (by simp)
  · have := hv'.symm.trans h
    exact (Except.error.inj this).symm

end

end ProverAsm.Model.Shim
