/-
  Guest.BytecodeLevel.CompletenessCerts.SoundSegRun

  A checked segment runs: from its start to its stop through its justified offsets, counted as its
  record says, then by its exit's `JUMP` where its cells say.
-/

module

public import Guest.BytecodeLevel.CompletenessCerts.SoundSeg
public import Guest.BytecodeLevel.Count

/-!
# A segment's run

On a memory where the facts of a segment's block are in force (`InForce`), a segment `segOk`
checked (`SegChk`) runs:

* **its offsets** (`body_run`): from `(g^(entry + start), g^fp)` to `(g^(entry + stop), g^fp)`,
  each offset by its rule (`OffJust`): a non-jump holds and falls through, an `assert_in_k`'s
  `JUMP` falls through on its condition cell's `0`; counted by opcode (`cntOf`), the counts the
  record's (`fall_counts`, `exit_counts`);
* **the cells it knows** (`kOf_sound`): a cell's word from a `SET` of the segment before the
  offset (`evOf`, its words in force: `KnownEv`) or from a fixed constant cell;
* **its exit** (`exit_run`): the `JUMP` at its stop goes where `exitOk` checked its cells
  (`ExitRun`): to a known target in its own frame (a goto, a branch on its condition), to a
  callee's entry in the frame its frame cell holds, through a target cell (a dispatch, a table
  jump), to the return registers, the final ones, or a loop's next frame.

`seg_run` puts them together for one segment.
-/

namespace LeanVM.Guest.BytecodeLevel.CompletenessCerts

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Packed

@[expose] public section

/-- An opcode's field in a segment's counts (`opOne`'s). -/
def opF : Opcode → ℕ
  | .xor => 0
  | .mulNative => 1
  | .setConstant => 2
  | .deref => 3
  | .jump => 4
  | .keccak => 5

/-- The instructions of opcode `op` in the code `[a, i)`. -/
def cntOf (F : List OffsetInstruction) (a i : ℕ) (op : Opcode) : ℕ :=
  ((slice F a i).map fun ins ↦ if op = ins.toLeanIsaInstruction.opcode then 1 else 0).sum

/-- One `JUMP`. -/
def jOne (op : Opcode) : ℕ := if op = .jump then 1 else 0

/-- The registers at offset `i` of the function, in the frame `g^fp`. -/
def sReg (D : CD) (fp i : ℕ) : Registers K := ⟨addressOfIndex (D.entry + i), addressOfIndex fp⟩

/-- **The `SET`s listed hold**, each its word. -/
def KnownEv {κ : ℕ} (L : MemoryImage κ) (fp : ℕ) (ev : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ ev, rd L fp p.1 = some (wordOf (p.2 - 1))

/-- **Where segment `x`'s exit goes**, the `JUMP oc od of` at its stop, against the control
statement record `r` (`used`: the exit is `r`'s, at its anchor), kind by kind (`exitOk_some`'s). -/
def ExitRun {κ : ℕ} (prog : LeanIsaProgram) (L : MemoryImage κ) (fp : ℕ) (D : CD) (fs x r : ℕ) (used : Bool)
    (oc od of : ℕ) : Prop :=
  (sExit x = Local.exGoto ∧ used = false ∧
    RunC prog L (sReg D fp (sStop x)) (sReg D fp (sTgt x)) jOne) ∨
  (sExit x = Local.exBr ∧ used = true ∧ bits r 20 20 = sStop x ∧ cKind r = ctlIte ∧ oc = cSel r ∧
    ∀ c, rd L fp oc = some c → IsInK c →
      RunC prog L (sReg D fp (sStop x)) (if c = 0 then sReg D fp (sStop x + 1) else sReg D fp (sTgt x)) jOne) ∨
  (sExit x = Local.exCall ∧ used = true ∧ bits r 20 20 = sStop x ∧ of = cQ r ∧
    ∃ q, rd L fp of = some q ∧ IsInK q ∧
      ((cKind r = ctlCall ∧ RunC prog L (sReg D fp (sStop x)) ⟨addressOfIndex (cTgt r), q.limb 0⟩ jOne) ∨
       (cKind r = ctlCallIf ∧ oc = cSel r ∧ ∀ c, rd L fp oc = some c → IsInK c →
        RunC prog L (sReg D fp (sStop x))
          (if c = 0 then sReg D fp (sStop x + 1) else ⟨addressOfIndex (cTgt r), q.limb 0⟩) jOne))) ∨
  (sExit x = Local.exTCall ∧ used = true ∧ bits r 20 20 = sStop x ∧ cKind r = ctlDispatch ∧ od = cTgt r ∧
    of = cQ r ∧ ∃ d q, rd L fp od = some d ∧ IsInK d ∧ rd L fp of = some q ∧ IsInK q ∧
      RunC prog L (sReg D fp (sStop x)) ⟨d.limb 0, q.limb 0⟩ jOne) ∨
  (sExit x = Local.exTbl ∧ used = true ∧ sUsed x ≠ 0 ∧ bits r 20 20 = sStop x ∧ cKind r = ctlMatch ∧ od = cTgt r ∧
    ∃ d, rd L fp od = some d ∧ IsInK d ∧ RunC prog L (sReg D fp (sStop x)) ⟨d.limb 0, addressOfIndex fp⟩ jOne) ∨
  (sExit x = Local.exTbl ∧ used = false ∧ sUsed x = 0 ∧ gv wChain D.chain (sBlk x) ≠ 0 ∧
    od = bits (gv wChain D.chain (sBlk x)) 0 16 ∧
    ∃ d, rd L fp od = some d ∧ IsInK d ∧ RunC prog L (sReg D fp (sStop x)) ⟨d.limb 0, addressOfIndex fp⟩ jOne) ∨
  (sExit x = Local.exRet ∧ used = true ∧ bits r 20 20 = sStop x ∧ cKind r = ctlRet ∧ D.main = false ∧
    ∃ r', retRegs L (addressOfIndex fp) = some r' ∧ RunC prog L (sReg D fp (sStop x)) r' jOne) ∨
  (sExit x = Local.exFinal ∧ used = true ∧ bits r 20 20 = sStop x ∧ cKind r = ctlRet ∧ D.main = true ∧
    RunC prog L (sReg D fp (sStop x)) ⟨addressOfIndex 524287, 1⟩ jOne) ∨
  (sExit x = Local.exTail ∧ used = true ∧ bits r 20 20 = sStop x ∧ cKind r = ctlTail ∧ oc = cSel r ∧
    fs ≤ of ∧ nxC D (of - fs) = 3 ∧ (fs = D.fs → ∀ c, rd L fp oc = some c → IsInK c →
      RunC prog L (sReg D fp (sStop x))
        (if c = 0 then sReg D fp (sStop x + 1) else ⟨addressOfIndex D.entry, addressOfIndex (fp + fs)⟩) jOne))

/-! ## Counts -/

section Counts

/-- Counts packed in fields of `20` bits, in `opF`'s order. -/
def packC (c : Opcode → ℕ) : ℕ :=
  c .xor + 1048576 * c .mulNative + 1099511627776 * c .setConstant + 1152921504606846976 * c .deref +
    1208925819614629174706176 * c .jump + 1267650600228229401496703205376 * c .keccak

theorem opOne_pack (ins : OffsetInstruction) :
    opOne ins = packC (fun op ↦ if op = ins.toLeanIsaInstruction.opcode then 1 else 0) := by
  cases ins <;> simp [opOne, packC, OffsetInstruction.toLeanIsaInstruction, LeanIsaInstruction.opcode]

theorem foldl_pack : ∀ (l : List OffsetInstruction) (s0 : ℕ), l.foldl (fun s ins ↦ s + opOne ins) s0 =
    s0 + packC (fun op ↦ (l.map fun ins ↦ if op = ins.toLeanIsaInstruction.opcode then 1 else 0).sum)
  | [], s0 => by simp [packC]
  | ins :: l, s0 => by
    rw [List.foldl_cons, foldl_pack l, opOne_pack]
    simp only [packC, List.map_cons, List.sum_cons]
    ring

theorem accOf_pack (F : List OffsetInstruction) (a i : ℕ) : accOf F a i = packC (cntOf F a i) := by
  rw [accOf, foldl_pack, Nat.zero_add]; rfl

theorem sum_ite_le : ∀ (l : List OffsetInstruction) (p : OffsetInstruction → Prop) [DecidablePred p],
    (l.map fun ins ↦ if p ins then 1 else 0).sum ≤ l.length
  | [], _, _ => le_rfl
  | ins :: l, p, _ => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := sum_ite_le l p
    split_ifs <;> omega

theorem cntOf_le (F : List OffsetInstruction) (a i : ℕ) (op : Opcode) : cntOf F a i op ≤ (slice F a i).length :=
  sum_ite_le _ (fun ins ↦ op = ins.toLeanIsaInstruction.opcode)

theorem packC_bits {c : Opcode → ℕ} (h : ∀ op, c op < 2 ^ 20) (op : Opcode) :
    bits (packC c) (20 * opF op) 20 = c op := by
  have h0 := h .xor; have h1 := h .mulNative; have h2 := h .setConstant; have h3 := h .deref
  have h4 := h .jump; have h5 := h .keccak
  rw [bits_eq]
  cases op <;> simp only [opF, packC] <;> norm_num at h0 h1 h2 h3 h4 h5 ⊢ <;> omega

/-- A field of a record's counts, bits `[80, 200)`. -/
theorem rec_bits {x A : ℕ} (hA : bits x 80 120 = A) (op : Opcode) :
    bits x (80 + 20 * opF op) 20 = bits A (20 * opF op) 20 := by
  have hk : 20 * opF op + 20 ≤ 120 := by cases op <;> simp [opF]
  rw [← hA, bits_eq, bits_eq, bits_eq, pow_add, ← Nat.div_div_eq_div_mul,
    show 2 ^ 120 = 2 ^ (20 * opF op) * 2 ^ (120 - 20 * opF op) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]

theorem slice_length_le (F : List OffsetInstruction) (a i : ℕ) : (slice F a i).length ≤ i - a := by
  simp [slice]

theorem slice_length_le' (F : List OffsetInstruction) (a i : ℕ) : (slice F a i).length ≤ F.length := by
  simp only [slice, List.length_take, List.length_drop]; omega

/-- **A fall's counts are its record's.** -/
theorem fall_counts {F : List OffsetInstruction} {x : ℕ} (h : FallChk F x) (hn : F.length < 2 ^ 20) (op : Opcode) :
    cntOf F (sStart x) (sStop x) op = bits x (80 + 20 * opF op) 20 := by
  have hc : ∀ op, cntOf F (sStart x) (sStop x) op < 2 ^ 20 := fun op ↦
    lt_of_le_of_lt ((cntOf_le _ _ _ op).trans (slice_length_le' _ _ _)) hn
  rw [rec_bits h.2.2.symm, accOf_pack, packC_bits hc]

/-- **An exit's counts, its `JUMP` included, are its record's.** -/
theorem exit_counts {D : CD} {P : PowTree} {fs : ℕ} {F : List OffsetInstruction} {x r : ℕ} {used : Bool}
    (h : ExitChk D P fs F x r used) (hn : F.length < 2 ^ 20) (op : Opcode) :
    cntOf F (sStart x) (sStop x) op + jOne op = bits x (80 + 20 * opF op) 20 := by
  obtain ⟨oc, od, of, hins, -, -, hacc, -⟩ := h
  have he : sStop x < F.length := (List.getElem?_eq_some_iff.mp hins).1
  have hl : (slice F (sStart x) (sStop x)).length + 1 < 2 ^ 20 := by
    have := slice_length_le F (sStart x) (sStop x)
    have := slice_length_le' F (sStart x) (sStop x)
    omega
  have hc : ∀ op, cntOf F (sStart x) (sStop x) op + jOne op < 2 ^ 20 := fun op ↦ by
    have := cntOf_le F (sStart x) (sStop x) op
    have : jOne op ≤ 1 := by unfold jOne; split_ifs <;> omega
    omega
  have hp : accOf F (sStart x) (sStop x) + 2 ^ 80 = packC (fun op ↦ cntOf F (sStart x) (sStop x) op + jOne op) := by
    rw [accOf_pack]; simp only [packC, jOne]; norm_num; ring
  rw [rec_bits (hacc.symm.trans hp), packC_bits hc]

end Counts

/-! ## The known cells -/

section Known

variable {κ : ℕ} {L : MemoryImage κ} {fp : ℕ} {D : CD} {P : PowTree}

theorem kOf_nil (o : ℕ) : kOf D [] o =
    bif Nat.beq (Nat.land (statC D o) 3) 2 then Nat.add (Nat.shiftRight (statC D o) 2) 1 else 0 := rfl

theorem kOf_cons (p : ℕ × ℕ) (ev : List (ℕ × ℕ)) (o : ℕ) :
    kOf D (p :: ev) o = bif Nat.beq p.1 o then p.2 else kOf D ev o := rfl

/-- **A cell's known word holds**: from a `SET` listed, or a fixed constant cell. -/
theorem kOf_sound (hS : ∀ o, StatHolds L fp o (statC D o)) : ∀ {ev : List (ℕ × ℕ)}, KnownEv L fp ev →
    ∀ {o w : ℕ}, kOf D ev o = w + 1 → rd L fp o = some (wordOf w)
  | [], _, o, w, h => by
    rw [kOf_nil] at h
    cases hb : Nat.beq (Nat.land (statC D o) 3) 2
    · rw [hb, Bool.cond_false] at h; cases h
    · rw [hb, Bool.cond_true] at h
      simp only [Nat.add_eq] at h
      rw [show w = Nat.shiftRight (statC D o) 2 by omega]
      exact (hS o).1 (beq_t hb)
  | p :: ev, hK, o, w, h => by
    rw [kOf_cons] at h
    cases hb : Nat.beq p.1 o
    · rw [hb, Bool.cond_false] at h
      exact kOf_sound hS (fun q hq ↦ hK q (List.mem_cons_of_mem _ hq)) h
    · rw [hb, Bool.cond_true] at h
      have := hK p List.mem_cons_self
      rw [beq_t hb, h, Nat.add_sub_cancel] at this
      exact this

theorem wordOf_small {w : ℕ} (h : w < 2 ^ 64) : wordOf w = ofK (K.ofBits w) := by
  have := wordOf_eq (k1 := 0) h
  rw [Nat.mul_zero, Nat.add_zero] at this
  rw [this, imm_of_ofBits rfl]

theorem wordOf_zero : wordOf 0 = 0 := by
  rw [wordOf_small (by norm_num), show K.ofBits 0 = 0 from (K.ofBits_eq_zero_iff (by norm_num)).mpr rfl, ofK_zero]

theorem wordOf_one : wordOf 1 = 1 := by
  unfold wordOf
  rw [show 1 % 2 ^ 64 = 1 by norm_num, show 1 / 2 ^ 64 = 0 by norm_num]
  exact imm1

theorem inK_zero : IsInK (0 : E) := by rw [← ofK_zero]; exact inK_ofK _

theorem limb_one : (1 : E).limb 0 = 1 := by rw [← ofK_one, limb0]

variable {ev : List (ℕ × ℕ)}

theorem nz_sound (hS : ∀ o, StatHolds L fp o (statC D o)) (hK : KnownEv L fp ev) {o : ℕ} (h : nz D ev o = true) :
    ∃ c, rd L fp o = some c ∧ IsInK c ∧ c ≠ 0 := by
  unfold nz at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.pow_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hw := kOf_sound hS hK (show kOf D ev o = (kOf D ev o - 1) + 1 by omega)
  have hlt : kOf D ev o - 1 < 2 ^ 64 := by omega
  rw [wordOf_small hlt] at hw
  refine ⟨_, hw, inK_ofK _, fun h0 ↦ ?_⟩
  rw [← ofK_zero] at h0
  have := (K.ofBits_eq_zero_iff hlt).mp (ofK_injective h0)
  omega

theorem gw_sound (hS : ∀ o, StatHolds L fp o (statC D o)) (hK : KnownEv L fp ev) (hP : P.Ok) {o e : ℕ}
    (h : gw D P ev o e = true) : rd L fp o = some (ofK (addressOfIndex e)) := by
  unfold gw at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.sub_eq, Nat.pow_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hw := kOf_sound hS hK (show kOf D ev o = (kOf D ev o - 1) + 1 by have := beq_f h1; omega)
  have e := wordOf_eq (k1 := 0) h2
  rw [Nat.mul_zero, Nat.add_zero] at e
  rw [hw, e, gpEq_sound hP h3]

theorem fpc_sound (hS : ∀ o, StatHolds L fp o (statC D o)) (hK : KnownEv L fp ev) (hm : D.main = true → fp = 0)
    {o : ℕ} (h : fpc D ev o = true) : rd L fp o = some (ofK (addressOfIndex fp)) := by
  unfold fpc at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨h1, h2⟩
  · have := (hS o).2.1 (by rw [beq_t h]; rfl)
    rw [beq_t h] at this
    simpa using this
  · have hw := kOf_sound hS hK (show kOf D ev o = 1 + 1 from beq_t h2)
    obtain rfl := hm h1
    rw [hw, gpow_zero', ofK_one, wordOf_one]

theorem kOf2_sound (hS : ∀ o, StatHolds L fp o (statC D o)) (hK : KnownEv L fp ev) {o : ℕ} (h : kOf D ev o = 2) :
    rd L fp o = some 1 := by
  have hw := kOf_sound hS hK (show kOf D ev o = 1 + 1 from h)
  rw [hw, wordOf_one]

end Known

/-! ## The run -/

section Run

variable {κ : ℕ} {L : MemoryImage κ} {fp : ℕ} {D : CD} {P : PowTree} {fs : ℕ} {prog : LeanIsaProgram}
  {f : CompiledFunction}

theorem pc_bid (i : ℕ) : (D.T.pc i).bid = bits (lnOf D i) 0 16 := by rw [bits_fld]; rfl

theorem pc_tag (i : ℕ) : (D.T.pc i).tag = bits (lnOf D i) 16 6 := by rw [bits_fld]; rfl

theorem tag_nonjump {t pc : ℕ} {ins : OffsetInstruction} (h : TagJust L fp t pc ins) (hj : ins.isJump = false)
    (ht : t ≠ 0) : Canon ins ∧ Guest.Holds L pc (addressOfIndex fp) ins := by
  cases ins with
  | jump => simp [OffsetInstruction.isJump] at hj
  | xor => exact h ht
  | mul => exact h ht
  | set => exact h ht
  | deref => exact h ht
  | keccak => exact h ht

theorem cntOf_self (F : List OffsetInstruction) (a : ℕ) : cntOf F a a = 0 := by
  funext op; simp [cntOf, slice_self]

theorem cntOf_succ {F : List OffsetInstruction} {a i : ℕ} {ins : OffsetInstruction} (ha : a ≤ i) (h : F[i]? = some ins) :
    cntOf F a (i + 1) = cntOf F a i + fun op ↦ if op = ins.toLeanIsaInstruction.opcode then 1 else 0 := by
  funext op; simp [cntOf, slice_succ ha h]

theorem knownEv_add {ev : List (ℕ × ℕ)} {ins : OffsetInstruction} {pc : ℕ} (hK : KnownEv L fp ev)
    (h : ins.isJump = false → Canon ins ∧ Guest.Holds L pc (addressOfIndex fp) ins) : KnownEv L fp (evAdd ev ins) := by
  cases ins with
  | set o k0 k1 =>
    obtain ⟨hc, hH⟩ := h rfl
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · show rd L fp o = some (wordOf (Nat.add (Nat.add k0 (Nat.mul (Nat.pow 2 64) k1)) 1 - 1))
      simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, Nat.add_sub_cancel]
      rw [wordOf_eq hc]; exact hH
    · exact hK p hp
  | xor => exact hK
  | mul => exact hK
  | deref => exact hK
  | jump => exact hK
  | keccak => exact hK

/-- **A segment's offsets run**, from its start: each passes by its rule, counted, the `SET`s passed
holding. -/
theorem body_run (hfe : Fetches prog D.entry f.chunks.flatten) {a e b : ℕ}
    (hB : SegBody D f.chunks.flatten a e b) (hJ : ∀ i, a ≤ i → i < e → OffJust D P f i)
    (hF : InForce L fp D P b) : ∀ n, a + n ≤ e →
      RunC prog L (sReg D fp a) (sReg D fp (a + n)) (cntOf f.chunks.flatten a (a + n)) ∧
      KnownEv L fp (evOf f.chunks.flatten a (a + n))
  | 0, _ => ⟨by rw [Nat.add_zero, cntOf_self]; exact RunC.refl _,
      by rw [Nat.add_zero, evOf_self]; intro p hp; cases hp⟩
  | n + 1, hn => by
    obtain ⟨hR, hK⟩ := body_run hfe hB hJ hF n (by omega)
    obtain ⟨ins, hins, ht, hb, hz⟩ := hB (a + n) (by omega) (by omega)
    obtain ⟨r, -, hbid, hT⟩ := hJ (a + n) (by omega) (by omega) ins hins
    have hbr : (D.L.run r).b = b := by rw [← hbid, pc_bid, hb]
    have hT := hT L fp (hbr ▸ hF)
    rw [pc_tag] at hT
    obtain ⟨hf, hpc⟩ := hfe (a + n) ins hins
    rw [show a + (n + 1) = a + n + 1 by omega, cntOf_succ (by omega) hins, evOf_succ (by omega) hins]
    cases hj : ins.isJump with
    | false =>
      have hH := tag_nonjump hT hj ht
      exact ⟨hR.trans (runC_fallThrough hf hpc hj hH.2), knownEv_add hK fun _ ↦ hH⟩
    | true =>
      cases ins with
      | jump oc od of =>
        have hz' : Nat.beq (kOf D (evOf f.chunks.flatten a (a + n)) oc) 1 = true := hz rfl
        obtain ⟨⟨d, hd, hdK⟩, ⟨g, hg, hgK⟩, -⟩ := hT ht
        have hc : rd L fp oc = some 0 := by
          have := kOf_sound hF.stat hK (show kOf D (evOf f.chunks.flatten a (a + n)) oc = 0 + 1 from beq_t hz')
          rwa [wordOf_zero] at this
        exact ⟨hR.trans (runC_jump hf hpc ⟨0, d, g, hc, hd, hg, inK_zero, hdK, hgK, by simp only [↓reduceIte]; rfl⟩), hK⟩
      | xor => cases hj
      | mul => cases hj
      | set => cases hj
      | deref => cases hj
      | keccak => cases hj

/-- A `JUMP` at offset `e` whose cells hold words of `K` goes where they say. -/
theorem jump_run (hfe : Fetches prog D.entry f.chunks.flatten) {e oc od of : ℕ}
    (hins : f.chunks.flatten[e]? = some (.jump oc od of)) {c d g : E} (hc : rd L fp oc = some c) (hcK : IsInK c)
    (hd : rd L fp od = some d) (hdK : IsInK d) (hg : rd L fp of = some g) (hgK : IsInK g) :
    RunC prog L (sReg D fp e) (if c = 0 then sReg D fp (e + 1) else ⟨d.limb 0, g.limb 0⟩) jOne := by
  obtain ⟨hf, hpc⟩ := hfe e _ hins
  exact runC_jump hf hpc ⟨c, d, g, hc, hd, hg, hcK, hdK, hgK, rfl⟩

/-- **A segment's exit goes where `exitOk` checked its cells.** -/
theorem exit_run (hfe : Fetches prog D.entry f.chunks.flatten) {x r : ℕ} {used : Bool}
    (hx : ExitChk D P fs f.chunks.flatten x r used) (hJ : OffJust D P f (sStop x))
    (hF : InForce L fp D P (sBlk x)) (hK : KnownEv L fp (evOf f.chunks.flatten (sStart x) (sStop x)))
    (hm : D.main = true → fp = 0) :
    ∃ oc od of, f.chunks.flatten[sStop x]? = some (.jump oc od of) ∧ ExitRun prog L fp D fs x r used oc od of := by
  obtain ⟨oc, od, of, hins, ht, hb, -, he⟩ := hx
  obtain ⟨rr, -, hbid, hT⟩ := hJ _ hins
  have hbr : (D.L.run rr).b = sBlk x := by rw [← hbid, pc_bid, hb]
  have hT := hT L fp (hbr ▸ hF)
  rw [pc_tag] at hT
  obtain ⟨⟨d, hd, hdK⟩, ⟨g, hg, hgK⟩, -⟩ := hT ht
  refine ⟨oc, od, of, hins, ?_⟩
  have hS := hF.stat
  have hJr := @jump_run κ L fp D prog f hfe _ _ _ _ hins
  rcases exitOk_some he with ⟨hk, rfl, h1, h2, h3⟩ | ⟨hk, rfl, ha, hkr, hoc, h2, h3⟩ |
    ⟨hk, rfl, ha, hkr, h2, hof⟩ | ⟨hk, rfl, ha, hkr, h1, hod, hof⟩ | ⟨hk, rfl, hu, ha, hkr, h1, hod, h3⟩ |
    ⟨hk, rfl, hu, hch, h1, hod, h3⟩ | ⟨hk, rfl, ha, hkr, hmn, h1, hod, hof⟩ | ⟨hk, rfl, ha, hkr, hmn, h1, h2, h3⟩ |
    ⟨hk, rfl, ha, hkr, hoc, h2, h3, h4⟩
  · -- a goto
    obtain ⟨c, hc, hcK, hc0⟩ := nz_sound hS hK h1
    have := hJr hc hcK (gw_sound hS hK hF.pows h2) (inK_ofK _) (fpc_sound hS hK hm h3) (inK_ofK _)
    simp only [hc0, ↓reduceIte] at this
    rw [limb0, limb0] at this
    exact .inl ⟨hk, rfl, this⟩
  · -- a branch
    refine .inr <| .inl ⟨hk, rfl, ha, hkr, hoc, fun c hc hcK ↦ ?_⟩
    have := hJr hc hcK (gw_sound hS hK hF.pows h2) (inK_ofK _) (fpc_sound hS hK hm h3) (inK_ofK _)
    rwa [limb0, limb0] at this
  · -- a call
    refine .inr <| .inr <| .inl ⟨hk, rfl, ha, hof, g, hg, hgK, ?_⟩
    have hd' := gw_sound hS hK hF.pows h2
    rcases hkr with ⟨hkr, h1⟩ | ⟨hkr, hoc⟩
    · obtain ⟨c, hc, hcK, hc0⟩ := nz_sound hS hK h1
      have := hJr hc hcK hd' (inK_ofK _) hg hgK
      simp only [hc0, ↓reduceIte] at this
      rw [limb0] at this
      exact .inl ⟨hkr, this⟩
    · refine .inr ⟨hkr, hoc, fun c hc hcK ↦ ?_⟩
      have := hJr hc hcK hd' (inK_ofK _) hg hgK
      rwa [limb0] at this
  · -- a dispatch
    obtain ⟨c, hc, hcK, hc0⟩ := nz_sound hS hK h1
    have := hJr hc hcK hd hdK hg hgK
    simp only [hc0, ↓reduceIte] at this
    exact .inr <| .inr <| .inr <| .inl ⟨hk, rfl, ha, hkr, hod, hof, d, g, hd, hdK, hg, hgK, this⟩
  · -- a table jump
    obtain ⟨c, hc, hcK, hc0⟩ := nz_sound hS hK h1
    have := hJr hc hcK hd hdK (fpc_sound hS hK hm h3) (inK_ofK _)
    simp only [hc0, ↓reduceIte] at this
    rw [limb0] at this
    exact .inr <| .inr <| .inr <| .inr <| .inl ⟨hk, rfl, hu, ha, hkr, hod, d, hd, hdK, this⟩
  · -- a chained arm's table jump
    obtain ⟨c, hc, hcK, hc0⟩ := nz_sound hS hK h1
    have := hJr hc hcK hd hdK (fpc_sound hS hK hm h3) (inK_ofK _)
    simp only [hc0, ↓reduceIte] at this
    rw [limb0] at this
    exact .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨hk, rfl, hu, hch, hod, d, hd, hdK, this⟩
  · -- a return
    obtain ⟨c, hc, hcK, hc0⟩ := nz_sound hS hK h1
    have := hJr hc hcK hd hdK hg hgK
    simp only [hc0, ↓reduceIte] at this
    subst hod hof
    refine .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨hk, rfl, ha, hkr, hmn, _, ?_, this⟩
    have hd' : L.read (addressOfIndex fp * addressOfIndex 0) = some d := hd
    have hg' : L.read (addressOfIndex fp * addressOfIndex 1) = some g := hg
    simp only [retRegs, hd', hg']; rfl
  · -- the final jump
    obtain ⟨c, hc, hcK, hc0⟩ := nz_sound hS hK h1
    have h1' := kOf2_sound hS hK h3
    have := hJr hc hcK (gw_sound hS hK hF.pows h2) (inK_ofK _) h1' (by rw [← ofK_one]; exact inK_ofK _)
    simp only [hc0, ↓reduceIte] at this
    rw [limb0, limb_one] at this
    exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨hk, rfl, ha, hkr, hmn, this⟩
  · -- a loop's tail call
    refine .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr ⟨hk, rfl, ha, hkr, hoc, h3, h4,
      fun hfs c hc hcK ↦ ?_⟩
    subst hfs
    have := hJr hc hcK (gw_sound hS hK hF.pows h2) (inK_ofK _) (nx_self hF h3 h4) (inK_ofK _)
    rwa [limb0, limb0] at this

/-- **A checked segment runs**, on a memory where its block's facts are in force: through its
offsets to its stop, counted as its record says, its `SET`s holding; then it falls into the next
segment, or its exit goes where `exitOk` checked. -/
theorem seg_run (hfe : Fetches prog D.entry f.chunks.flatten) {si : ℕ} (hS : SegChk D P fs f.chunks.flatten si)
    (hn : f.chunks.flatten.length < 2 ^ 20) (hJ : ∀ i < f.chunks.flatten.length, OffJust D P f i)
    (hF : InForce L fp D P (sBlk (segR D si))) (hm : D.main = true → fp = 0) :
    RunC prog L (sReg D fp (sStart (segR D si))) (sReg D fp (sStop (segR D si)))
        (cntOf f.chunks.flatten (sStart (segR D si)) (sStop (segR D si))) ∧
      KnownEv L fp (evOf f.chunks.flatten (sStart (segR D si)) (sStop (segR D si))) ∧
      ((FallChk f.chunks.flatten (segR D si) ∧
          ∀ op, cntOf f.chunks.flatten (sStart (segR D si)) (sStop (segR D si)) op = bits (segR D si) (80 + 20 * opF op) 20) ∨
        ((∀ op, cntOf f.chunks.flatten (sStart (segR D si)) (sStop (segR D si)) op + jOne op =
            bits (segR D si) (80 + 20 * opF op) 20) ∧
          ∃ r used oc od of, ExitRun prog L fp D fs (segR D si) r used oc od of ∧
            (used = true → ∃ c, r = gv Local.ctlW D.T.ctls c))) := by
  obtain ⟨hle, hB, hX⟩ := hS
  have hJ' : ∀ i, sStart (segR D si) ≤ i → i < sStop (segR D si) → OffJust D P f i := fun i h1 h2 ↦ by
    obtain ⟨_, hins, -⟩ := hB i h1 h2
    exact hJ i (List.getElem?_eq_some_iff.mp hins).1
  have hR := body_run hfe hB hJ' hF (sStop (segR D si) - sStart (segR D si)) (by omega)
  rw [show sStart (segR D si) + (sStop (segR D si) - sStart (segR D si)) = sStop (segR D si) by omega] at hR
  refine ⟨hR.1, hR.2, ?_⟩
  rcases hX with ⟨hf, -⟩ | ⟨⟨r, used, hx, hu⟩, -⟩
  · exact .inl ⟨hf, fall_counts hf hn⟩
  · refine .inr ⟨exit_counts hx hn, ?_⟩
    obtain ⟨_, _, _, hins, -⟩ := id hx
    obtain ⟨oc, od, of, -, he⟩ := exit_run hfe hx (hJ _ (List.getElem?_eq_some_iff.mp hins).1) hF hR.2 hm
    exact ⟨r, used, oc, od, of, he, hu⟩

end Run

end

end LeanVM.Guest.BytecodeLevel.CompletenessCerts
