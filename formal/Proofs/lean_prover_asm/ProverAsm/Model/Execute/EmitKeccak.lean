module

public import ProverAsm.Model.Execute.EmitArms

/-!
# The `KECCAK` arm hands the trace the statement's step

`keccakEmit`: a `KECCAK`'s `emitOf` matches the statement's step, given its placed write's fill
limbs (`KeccakPlaced`, proved in `EmitPlaced`). Its seventeen read cells are the cells `fp + o + s` of its offsets
(`cellParts`), each the image cell the statement's read names; its written cells `fp + out + j`
likewise; its `fill` is read `0`'s low limb or read `8`'s high one, whose values the state the
instruction runs from holds and the image keeps (`PartFacts.readU`).
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

/-! ## Lists -/

theorem except_mapM_mem {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' → ∀ a ∈ l, ∃ b, f a = .ok b
  | [], _, _, a, ha => by cases ha
  | x :: xs, l', h, a, ha => by
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind] at h
    rcases hx : f x with e | b <;> rw [hx] at h
    · cases h
    dsimp only at h
    rcases hxs : xs.mapM f with e | bs <;> rw [hxs] at h
    · cases h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b, hx⟩
    · exact except_mapM_mem hxs a ha

theorem except_mapM_map {α β ε : Type} {f : α → Except ε β} {g : α → β}
    (hfg : ∀ a b, f a = .ok b → b = g a) :
    ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' → l' = l.map g
  | [], l', h => by cases h; rfl
  | x :: xs, l', h => by
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind] at h
    rcases hx : f x with e | b <;> rw [hx] at h
    · cases h
    dsimp only at h
    rcases hxs : xs.mapM f with e | bs <;> rw [hxs] at h
    · cases h
    cases h
    rw [hfg _ _ hx, except_mapM_map hfg hxs]; rfl

theorem option_mapM_isSome {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (l.mapM f).isSome → ∀ a ∈ l, (f a).isSome
  | [], _, a, ha => by cases ha
  | x :: xs, h, a, ha => by
    rw [List.mapM_cons] at h
    rcases hb : f x with _ | b <;> rw [hb] at h
    · cases h
    rcases hbs : xs.mapM f with _ | bs <;> rw [hbs] at h
    · cases h
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [hb]; rfl
    · exact option_mapM_isSome (by rw [hbs]; rfl) a ha

/-- `readCells`'s step: read `c`, then the rest. -/
def readStep (rd : K → Option E) (fp : K) (off : Fin 17 → K) (c : Fin 17)
    (acc : Option (Fin 17 → E)) : Option (Fin 17 → E) := do
  let v ← rd (fp * off c)
  let rest ← acc
  pure fun c' ↦ if c' = c then v else rest c'

theorem readStep_foldr {rd : K → Option E} {fp : K} {off : Fin 17 → K} :
    ∀ (L : List (Fin 17)) {F : Fin 17 → E},
      L.foldr (readStep rd fp off) (some fun _ ↦ 0) = some F → ∀ c ∈ L, rd (fp * off c) = some (F c)
  | [], _, _, c, hc => by cases hc
  | a :: L, F, hF, c, hc => by
    rw [List.foldr_cons] at hF
    rcases hr : L.foldr (readStep rd fp off) (some fun _ ↦ 0) with _ | rest <;> rw [hr] at hF
    · unfold readStep at hF
      rcases hv : rd (fp * off a) with _ | v <;> rw [hv] at hF <;> cases hF
    unfold readStep at hF
    rcases hv : rd (fp * off a) with _ | v <;> rw [hv] at hF
    · cases hF
    cases hF
    by_cases hca : c = a
    · subst hca; simpa using hv
    · rcases List.mem_cons.1 hc with h | h
      · exact absurd h hca
      · simpa [hca] using readStep_foldr L hr c h

/-- The seventeen words `readCells` gives are the reads'. -/
theorem readCells_spec {rd : K → Option E} {fp : K} {off : Fin 17 → K} {F : Fin 17 → E}
    (h : readCells rd fp off = some F) (c : Fin 17) : rd (fp * off c) = some (F c) :=
  readStep_foldr _ h c (List.mem_finRange c)

/-! ## The statement's instruction and run -/

theorem insOf_keccak {ins' : LeanIsaInstruction} {ins : Array Nat} {out : Nat} {flags : KeccakFlags}
    (h : InsOf ins' (.keccak ins out flags)) :
    ∃ (om : Fin 4 → K) (otail ob8 ocap : K) (ox : Fin 2 → K) (l : List Nat), ins' = .keccak om otail ob8 ocap (g ^ out) ox flags ∧
      ins = l.toArray ∧
      List.Forall₂ (fun c k ↦ g ^ k = keccakInputCellOffset om otail ob8 ocap ox c)
        (List.finRange 17) l := by
  cases ins' <;> simp only [InsOf] at h
  obtain ⟨rfl, rfl, l, rfl, hl⟩ := h
  exact ⟨_, _, _, _, _, l, rfl, rfl, hl⟩

/-- What a statement `KECCAK` that runs needs: its read cells lie below `maxCells` and hold values,
and its output cell does. -/
theorem exec_keccak_cells {C : Exec.Ctx} {u v : Exec.St} {ins : Array Nat} {out : Nat}
    {flags : KeccakFlags} (h : Exec.runOp C u (.keccak ins out flags) = .ok v) :
    (∀ o ∈ ins.toList, u.fp + o < Exec.maxCells ∧ ∃ w, u.mem.get (u.fp + o) = some w) ∧
      u.fp + out < Exec.maxCells := by
  simp only [Exec.runOp, bind, Except.bind] at h
  rcases h1 : ins.toList.mapM (Exec.cellAt u.fp) with e | cells <;> rw [h1] at h
  · cases h
  dsimp only at h
  rcases h2 : cells.mapM u.mem.read with e | words <;> rw [h2] at h
  · cases h
  dsimp only at h
  have hcells : cells = ins.toList.map (u.fp + ·) :=
    except_mapM_map (fun _ _ hb ↦ (cellAt_ok hb).1) h1
  refine ⟨fun o ho ↦ ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨_, hb⟩ := except_mapM_mem h1 o ho
    exact (cellAt_ok hb).2
  · obtain ⟨w, hw⟩ := except_mapM_mem h2 (u.fp + o) (by rw [hcells]; exact List.mem_map_of_mem ho)
    unfold Exec.Mem.read at hw
    split at hw
    · cases hw; exact ⟨_, by assumption⟩
    · cases hw
  · split at h
    · rcases h3 : Exec.cellAt u.fp out with e | b
      · rw [h3] at h; cases h
      · exact (cellAt_ok h3).2
    · cases h

/-! ## The arm -/

section Arm

variable {T : Type} [GPowTable T] [LawfulGPowTable T]

/-- The written cells' values in the image, as the statement's fill reads them. -/
def outsIn (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ) (fp : Nat)
    (out : Nat) (flags : KeccakFlags) : List E :=
  (List.range flags.written).map fun k ↦ (readIn memIdx img (g ^ fp * (g ^ k * g ^ out))).getD 0

/-- **A placed write's fill limbs**, the part of the `KECCAK` arm `EmitPlaced` proves: the Rust's,
from the written cells' values before the step (`isa::place_value`'s fills, `placeFillsOf`), are the
statement's, from their values in the image (`placeFills`). -/
structure KeccakPlaced (T : Type) [GPowTable T] [LawfulGPowTable T] : Prop where
  placed : ∀ {names : Array String} {C : Exec.Ctx} {plan : Plan} {ks : Array KeccakState}
    {m : Mem T} {r : Run} {u v : Exec.St} {mo : Vector Nat 4} {tail b8 cap out : Nat}
    {x : Vector Nat 2} {flags : KeccakFlags} {ins : Array Nat} {y : Mem T × Run × Array KeccakState}
    {prog : LeanIsaProgram} {memIdx : Std.HashMap UInt64 Nat} {κ : Nat} {img : MemoryImage κ}
    {st : Step} {c : Fin 8}, plan.prog.size ≤ 2 ^ 29 →
    plan.prog[r.pc]? = some (.keccak mo tail b8 cap out x flags) →
    C.ops[u.pc]? = some (.keccak ins out flags) →
    OpRel (.keccak mo tail b8 cap out x flags) (.keccak ins out flags) → StRelG names C m r u →
    Exec.runOp C u (.keccak ins out flags) = .ok v →
    runOp plan ks m r (.keccak mo tail b8 cap out x flags) = .ok y →
    PartFacts prog C memIdx img u v st → flags.place = some c →
    let p := placeFillsOf (((List.range flags.written).map fun j ↦ r.fp + out + j).map
      fun a ↦ ((m.word a).c0, (m.word a).c1)) (2 * c.val)
    placeFills (2 * c.val) ((outsIn memIdx img u.fp out flags).flatMap
      fun w ↦ [(w.limb 0).lane, (w.limb 1).lane]) = (p[0], p[1], p[2], p[3])

theorem written_le (flags : KeccakFlags) : flags.written ≤ 13 := by
  unfold KeccakFlagBits.written placedCells placedCellsAt keccakValueBytes
  split
  · rename_i c _; have := c.isLt; omega
  · split <;> omega

/-- **A `KECCAK`'s written cells** resolve in the image: the statement's read of `g^fp · g^k · o_out`
names cell `fp + out + k`. -/
theorem keccak_outs (hg : GInj) {prog : LeanIsaProgram} {C : Exec.Ctx}
    {memIdx : Std.HashMap UInt64 Nat} {κ : Nat} {img : MemoryImage κ} {u v : Exec.St} {st : Step}
    (hf : PartFacts prog C memIdx img u v st) {ins : Array Nat} {out : Nat} {flags : KeccakFlags}
    (hC : C.ops[u.pc]? = some (.keccak ins out flags))
    (hx : Exec.runOp C u (.keccak ins out flags) = .ok v) :
    ∀ k < flags.written, ∃ h : u.fp + out + k < 2 ^ κ,
      Extraction.gLogIn memIdx κ (g ^ u.fp * (g ^ k * g ^ out)) = some ⟨u.fp + out + k, h⟩ := by
  intro k hk
  obtain ⟨om, otail, ob8, ocap, ox, l, hI, -, -⟩ := insOf_keccak (hf.ins _ hC)
  obtain ⟨-, hout⟩ := exec_keccak_cells hx
  have he := hf.exec
  rw [hI] at he
  simp only [executeWith] at he
  obtain ⟨F, -, he⟩ := bind_isSome_of he
  obtain ⟨_, -, he⟩ := bind_isSome_of he
  have hO : (readIn memIdx img (g ^ u.fp * (g ^ k * g ^ out))).isSome := by
    rcases hpl : flags.place with _ | c
    · rw [hpl] at he
      obtain ⟨_, hM, -⟩ := bind_isSome_of he
      have := guard_some hM ⟨k, by have := written_le flags; omega⟩ hk
      rw [this]; rfl
    · rw [hpl] at he
      obtain ⟨_, hM, -⟩ := bind_isSome_of he
      have hk' : k < placedCells c := by simpa [KeccakFlagBits.written, hpl] using hk
      exact option_mapM_isSome (by rw [hM]; rfl) k (List.mem_range.2 hk')
  have hk13 := written_le flags
  have e : g ^ u.fp * (g ^ k * g ^ out) = g ^ (u.fp + out + k) := by
    have h : u.fp + (k + out) = u.fp + out + k := by omega
    rw [← pow_add, ← pow_add, h]
  rw [e] at hO ⊢
  exact resolve hg hf.idxSound (le_trans hf.κle (by decide))
    (by unfold Exec.maxCells at hout; omega) hO

/-- **The `KECCAK` arm hands the trace the statement's step**, a placed write's fill limbs given
(`KeccakPlaced`). -/
theorem keccakEmit (hg : GInj) (hP : KeccakPlaced T) : KeccakEmit T where
  emit {names C plan ks m r u v mo tail b8 cap out x flags ins y prog memIdx κ img st} hsz hcode hC
      hor hrel hx hy hf := by
    have hpc : r.pc = u.pc := hrel.1.pc
    have hfp : r.fp = u.fp := hrel.1.fp
    have hfpL : u.fp < Exec.maxCells := hrel.1.fpLt
    have hpc32 : r.pc < 2 ^ 32 := by
      have := (Array.getElem?_eq_some_iff.1 hcode).1; omega
    have hor' := hor
    obtain ⟨om, otail, ob8, ocap, ox, l, hI, rfl, hl⟩ := insOf_keccak (hf.ins _ hC)
    have hlist : l = (List.range 17).map (fun c ↦
        let (o, s) := cellParts (keccakOffsets mo tail b8 cap out x) c; o + s) := by
      cases hor with
      | keccak _ _ _ _ _ _ _ _ h => simpa using h
    have hlen : l.length = 17 := by rw [hlist]; simp
    have hgl : ∀ c (hc : c < 17),
        g ^ l[c] = keccakInputCellOffset om otail ob8 ocap ox ⟨c, hc⟩ := by
      intro c hc
      have := (List.forall₂_iff_get.1 hl).2 c (by simp [hc]) (by rw [hlen]; exact hc)
      simpa using this
    obtain ⟨hreads, hout⟩ := exec_keccak_cells hx
    have hreads' : ∀ c (hc : c < 17), u.fp + l[c] < Exec.maxCells ∧
        ∃ w, u.mem.get (u.fp + l[c]) = some w := fun c hc ↦
      hreads _ (by simp)
    -- the statement's run on the image
    have he := hf.exec
    rw [hI] at he
    simp only [executeWith] at he
    obtain ⟨F, hF, he⟩ := bind_isSome_of he
    obtain ⟨_, -, he⟩ := bind_isSome_of he
    -- each read cell resolves to `fp + l[c]`, whose value the state holds
    have hR : ∀ c (hc : c < 17),
        (Extraction.gLogIn memIdx κ (g ^ u.fp * keccakInputCellOffset om otail ob8 ocap ox
          ⟨c, hc⟩)).map Fin.val = some (u.fp + l[c]) ∧
        m.word (r.fp + l[c]) = F ⟨c, hc⟩ := by
      intro c hc
      obtain ⟨hlt, w, hw⟩ := hreads' c hc
      have hr := readCells_spec hF ⟨c, hc⟩
      rw [← hgl c hc, ← pow_add] at hr ⊢
      obtain ⟨h2k, hres⟩ := resolve hg hf.idxSound (le_trans hf.κle (by decide))
        (lt_of_lt_of_le hlt (by unfold Exec.maxCells; decide)) (by rw [hr]; rfl)
      refine ⟨by rw [hres]; rfl, ?_⟩
      rw [readIn_of_gLogIn hres] at hr
      obtain ⟨_, himg⟩ := hf.readU _ _ hw
      rw [(memFacts T).word hrel.1.mem, hfp, Exec.Mem.peek_eq, hw, ← Option.some.inj hr, himg]
      rfl
    have hW : ∀ k < flags.written,
        (Extraction.gLogIn memIdx κ (g ^ u.fp * (g ^ k * g ^ out))).map Fin.val =
          some (u.fp + out + k) := fun k hk ↦ by
      obtain ⟨_, hres⟩ := keccak_outs hg hf hC hx k hk
      rw [hres]; rfl
    have hl2 : ∀ c (hc : c < 17), l[c] = (cellParts (keccakOffsets mo tail b8 cap out x) c).1 +
        (cellParts (keccakOffsets mo tail b8 cap out x) c).2 := by
      intro c hc
      simp only [hlist, List.getElem_map, List.getElem_range]
    refine matches_mk hf hpc hfp hpc32 (by unfold Exec.maxCells at hfpL; omega) (code_getD hcode)
      ?_ ?_ ?_
    · rw [hI]
      simp only [addrsIn, emitOf, List.map_append, List.map_map]
      refine congrArg₂ (· ++ ·) ?_ ?_
      · apply List.ext_getElem (by simp)
        intro c h1 h2
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, Function.comp_apply]
        have hc : c < 17 := by simpa using h2
        exact (hR c hc).1.trans (by rw [hl2 c hc, hfp, Nat.add_assoc])
      · apply List.ext_getElem (by simp)
        intro k h1 h2
        simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
        exact (hW k (by simpa using h1)).trans (by rw [hfp])
    · rw [hI]
      intro _
      simp only [Trace.stepFills, emitOf]
      rw [hF, Option.getD_some]
      have hw0 : ∀ c (hc : c < 17), ((List.range 17).map (fun c ↦
          r.fp + (cellParts (keccakOffsets mo tail b8 cap out x) c).1 +
            (cellParts (keccakOffsets mo tail b8 cap out x) c).2) |>.map
          fun c ↦ ((m.word c).c0, (m.word c).c1)).getD c (0, 0) =
          ((F ⟨c, hc⟩).c0, (F ⟨c, hc⟩).c1) := by
        intro c hc
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc,
          Option.map_some, Option.getD_some]
        rw [Nat.add_assoc, ← hl2 c hc, (hR c hc).2]
      have hfill : keccakFill flags (((List.range 17).map (fun c ↦
          r.fp + (cellParts (keccakOffsets mo tail b8 cap out x) c).1 +
            (cellParts (keccakOffsets mo tail b8 cap out x) c).2)).map
          fun c ↦ ((m.word c).c0, (m.word c).c1)) =
          if flags.odd then (F 0).limb 0 else (F 8).limb 1 := by
        unfold keccakFill
        rw [hw0 0 (by decide), hw0 8 (by decide)]
        rfl
      obtain hpl | ⟨c, hpl⟩ : flags.place = none ∨ ∃ c, flags.place = some c := by
        cases flags.place <;> simp
      · simp only [keccakFills, hpl, hfill]
        rfl
      · have hp := hP.placed hsz hcode hC hor' hrel hx hy hf hpl
        dsimp only [outsIn] at hp
        simp only [keccakFills, hpl, hp, hfill]
    · intro o ho
      simp [Op.toTables, Witness.Tables.Op.readOffsets] at ho

/-- **The steps `walk` hands the trace match the statement's**, every arm proved but a placed
write's fill limbs (`KeccakPlaced`): `walkEmits_matches` with `emitArms` and `keccakEmit`. -/
theorem walkEmits_matches_placed (hg : GInj) (A : Arms T) (hK : KeccakPlaced T)
    {names : Array String} {C : Exec.Ctx} {plan : Plan} (hP : PlanRel names plan C)
    (hsz : plan.prog.size ≤ 2 ^ 29) (hpos : 0 < plan.prog.size) {prog : LeanIsaProgram}
    {memIdx : Std.HashMap UInt64 Nat} {κ : Nat} {img : MemoryImage κ} (n : Nat)
    {ks : Array KeccakState} {m : Mem T} {r : Run} {s : Exec.St} (h : StRelG names C m r s)
    (hn : s.steps + n = maxSteps) {parts : List (Exec.St × Exec.St)}
    (hparts : loopParts C n s = .ok parts) {steps : List Step}
    (hfacts : List.Forall₂ (fun p st ↦ PartFacts prog C memIdx img p.1 p.2 st) parts steps) :
    List.Forall₂ (Trace.Matches memIdx img prog (plan.prog.map Op.toTables)) steps
      (walkEmits plan prog .never ks m r) :=
  walkEmits_matches hg A (emitArms hg (keccakEmit hg hK)) hP hsz hpos n h hn hparts hfacts

end Arm

end

end ProverAsm.Model.Execute
