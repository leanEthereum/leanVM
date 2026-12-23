module

public import ProverAsm.Model.Execute.EmitMatch

/-!
# Each arm hands the trace the statement's step

`emitArms`: every instruction arm's `emitOf` matches the statement's step (`EmitArms`), the
`KECCAK` arm given (`KeccakEmit`, proved in `EmitKeccak`). The step's
`pc`, `fp`, slot and instruction come from `PartFacts.step` (`matches_mk`); the cells its reads
count resolve in the final image because the instruction runs on it (`PartFacts.exec`), each the
cell `fp + o` the Rust names (`resolve`). A `DEREF`'s second cell is the one the pointer names,
which the Rust finds by its g-power table (`derefTarget_eq`).
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

/-! ## Instructions -/

theorem insOf_xor {ins : LeanIsaInstruction} {a b c : Nat} (h : InsOf ins (.xor a b c)) :
    ins = .xor (g ^ a) (g ^ b) (g ^ c) := by
  cases ins <;> simp only [InsOf] at h
  obtain ⟨rfl, rfl, rfl⟩ := h; rfl

theorem insOf_mul {ins : LeanIsaInstruction} {a b c : Nat} (h : InsOf ins (.mul a b c)) :
    ins = .mulNative (g ^ a) (g ^ b) (g ^ c) := by
  cases ins <;> simp only [InsOf] at h
  obtain ⟨rfl, rfl, rfl⟩ := h; rfl

theorem insOf_set {ins : LeanIsaInstruction} {o : Nat} {k : E} (h : InsOf ins (.set o k)) :
    ins = .setConstant (g ^ o) k := by
  cases ins <;> simp only [InsOf] at h
  obtain ⟨rfl, rfl⟩ := h; rfl

theorem insOf_deref {ins : LeanIsaInstruction} {o1 o2 o3 : Nat} {mode : DerefMode}
    (h : InsOf ins (.deref o1 o2 o3 mode)) : ins = .deref (g ^ o1) (g ^ o2) (g ^ o3) mode := by
  cases ins <;> simp only [InsOf] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl

theorem insOf_jump {ins : LeanIsaInstruction} {c d f : Nat} (h : InsOf ins (.jump c d f)) :
    ins = .jump (g ^ c) (g ^ d) (g ^ f) := by
  cases ins <;> simp only [InsOf] at h
  obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-! ## Reads in the image -/

section Resolve

variable {memIdx : Std.HashMap UInt64 Nat} {κ : Nat} {img : MemoryImage κ}

/-- A read of `g^c` that the image answers is of cell `c`, which lies in the image. -/
theorem resolve (hg : GInj) (hsound : ∀ x i, Extraction.gLogIn memIdx κ x = some i → g ^ i.val = x)
    (hκ : κ ≤ 32) {c : Nat} (hc : c < 2 ^ 62) (h : (readIn memIdx img (g ^ c)).isSome) :
    ∃ hc' : c < 2 ^ κ, Extraction.gLogIn memIdx κ (g ^ c) = some ⟨c, hc'⟩ := by
  unfold readIn at h
  cases hi : Extraction.gLogIn memIdx κ (g ^ c) with
  | none => rw [hi] at h; cases h
  | some i =>
    have hgi := hsound _ _ hi
    have hi32 : i.val < 2 ^ 32 := lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide) hκ)
    have he := pow_inj hg (by omega) (by omega) hgi
    subst he
    exact ⟨i.isLt, rfl⟩

/-- The value a resolved read of `g^c` gives is the image's cell `c`. -/
theorem readIn_of_gLogIn {c : Nat} {hc : c < 2 ^ κ}
    (h : Extraction.gLogIn memIdx κ (g ^ c) = some ⟨c, hc⟩) :
    readIn memIdx img (g ^ c) = some (img ⟨c, hc⟩) := by
  unfold readIn; rw [h]; rfl

end Resolve

/-! ## What a step's run on the image reads -/

section Exec

variable {rd : K → Option E} {r : Registers K}

theorem bind_isSome {α β : Type} {x : Option α} {f : α → Option β} (h : (x >>= f).isSome) :
    x.isSome := by
  cases x
  · cases h
  · rfl

theorem bind_isSome_of {α β : Type} {x : Option α} {f : α → Option β} (h : (x >>= f).isSome) :
    ∃ a, x = some a ∧ (f a).isSome := by
  cases x
  · cases h
  · exact ⟨_, rfl, h⟩

end Exec

/-! ## The statement's step names cells below `maxCells` -/

section ExecCells

variable {C : Exec.Ctx} {u v : Exec.St}

theorem cellAt_ok {b o c : Nat} (h : Exec.cellAt b o = .ok c) : c = b + o ∧ b + o < Exec.maxCells := by
  unfold Exec.cellAt at h
  split_ifs at h with h1
  cases h; exact ⟨rfl, h1⟩

theorem exec_xor_cells {a b c : Nat} (h : Exec.runOp C u (.xor a b c) = .ok v) :
    u.fp + a < Exec.maxCells ∧ u.fp + b < Exec.maxCells ∧ u.fp + c < Exec.maxCells := by
  simp only [Exec.runOp, bind, Except.bind] at h
  rcases h1 : Exec.cellAt u.fp a with e | ca <;> rw [h1] at h
  · cases h
  rcases h2 : Exec.cellAt u.fp b with e | cb <;> rw [h2] at h
  · cases h
  rcases h3 : Exec.cellAt u.fp c with e | cc <;> rw [h3] at h
  · cases h
  exact ⟨(cellAt_ok h1).2, (cellAt_ok h2).2, (cellAt_ok h3).2⟩

theorem exec_mul_cells {a b c : Nat} (h : Exec.runOp C u (.mul a b c) = .ok v) :
    u.fp + a < Exec.maxCells ∧ u.fp + b < Exec.maxCells ∧ u.fp + c < Exec.maxCells := by
  simp only [Exec.runOp, bind, Except.bind] at h
  rcases h1 : Exec.cellAt u.fp a with e | ca <;> rw [h1] at h
  · cases h
  rcases h2 : Exec.cellAt u.fp b with e | cb <;> rw [h2] at h
  · cases h
  rcases h3 : Exec.cellAt u.fp c with e | cc <;> rw [h3] at h
  · cases h
  exact ⟨(cellAt_ok h1).2, (cellAt_ok h2).2, (cellAt_ok h3).2⟩

theorem exec_set_cells {o : Nat} {k : E} (h : Exec.runOp C u (.set o k) = .ok v) :
    u.fp + o < Exec.maxCells := by
  simp only [Exec.runOp, bind, Except.bind] at h
  rcases h1 : Exec.cellAt u.fp o with e | ca <;> rw [h1] at h
  · cases h
  exact (cellAt_ok h1).2

theorem exec_jump_cells {a b c : Nat} (h : Exec.runOp C u (.jump a b c) = .ok v) :
    u.fp + a < Exec.maxCells ∧ u.fp + b < Exec.maxCells ∧ u.fp + c < Exec.maxCells := by
  simp only [Exec.runOp, bind, Except.bind] at h
  rcases h1 : Exec.cellAt u.fp a with e | ca <;> rw [h1] at h
  · cases h
  rcases h2 : Exec.cellAt u.fp b with e | cb <;> rw [h2] at h
  · cases h
  rcases h3 : Exec.cellAt u.fp c with e | cc <;> rw [h3] at h
  · cases h
  exact ⟨(cellAt_ok h1).2, (cellAt_ok h2).2, (cellAt_ok h3).2⟩

theorem logOr_fp {s s' : Exec.St} {x : K} {bound : Nat} {f : Exec.Fault} {k : Nat}
    (h : s.logOr x bound f = .ok (k, s')) : s'.fp = s.fp := by
  unfold Exec.St.logOr at h
  rcases hl : s.log x bound with ⟨_ | k', s''⟩ <;> rw [hl] at h
  · cases h
  · cases h
    have := congrArg Prod.snd hl
    rw [St.log_snd] at this
    have e : s'.fp = (Prod.snd (some k, s')).fp := rfl
    rw [e, ← this]

theorem derefCell_fp {s s' : Exec.St} {p : K} {o : Nat} {f : Exec.Fault} {a : Nat}
    (h : s.derefCell p o f = .ok (a, s')) : s'.fp = s.fp := by
  unfold Exec.St.derefCell at h
  rcases hl : s.log p Exec.maxCells with ⟨_ | b, s''⟩ <;> rw [hl] at h
  · exact logOr_fp h
  · have e : s''.fp = s.fp := by
      have := congrArg Prod.snd hl
      rw [St.log_snd] at this
      have e : s''.fp = (Prod.snd (some b, s'')).fp := rfl
      rw [e, ← this]
    dsimp only at h
    split_ifs at h
    · cases h; exact e
    · rw [logOr_fp h, e]

theorem exec_deref_cells {o1 o2 o3 : Nat} {mode : DerefMode}
    (h : Exec.runOp C u (.deref o1 o2 o3 mode) = .ok v) :
    u.fp + o1 < Exec.maxCells ∧ (∃ p, u.mem.get (u.fp + o1) = some p) ∧
      u.fp + o3 < Exec.maxCells := by
  simp only [Exec.runOp, bind, Except.bind] at h
  rcases h1 : Exec.cellAt u.fp o1 with e | a1 <;> rw [h1] at h
  · cases h
  obtain ⟨rfl, l1⟩ := cellAt_ok h1
  dsimp only at h
  rcases h2 : u.mem.read (u.fp + o1) with e | p <;> rw [h2] at h
  · cases h
  have hp : u.mem.get (u.fp + o1) = some p := by
    unfold Exec.Mem.read at h2
    split at h2
    · cases h2; assumption
    · cases h2
  dsimp only at h
  split_ifs at h
  rcases h3 : u.derefCell (p.limb 0) o2 (.wildPointer p) with e | ⟨a2, s'⟩ <;> rw [h3] at h
  · cases h
  have hfp := derefCell_fp h3
  dsimp only at h
  rcases h4 : Exec.cellAt s'.fp o3 with e | a3 <;> rw [h4] at h
  · cases h
  rw [hfp] at h4
  exact ⟨l1, ⟨p, hp⟩, (cellAt_ok h4).2⟩

end ExecCells

/-! ## A `DEREF`'s second cell -/

theorem dlogBelow_some {x : K} {bound b : Nat} (h : dlogBelow x bound = some b) :
    g ^ b = x ∧ b < bound := by
  unfold dlogBelow at h
  exact ⟨by simpa using List.find?_some h, List.mem_range.1 (List.mem_of_find?_eq_some h)⟩

theorem asBase_of_inK {p : E} (h : IsInK p) : asBase p = some (p.limb 0) := by
  obtain ⟨h1, h2⟩ := h
  unfold asBase
  rw [ite_eq_left ⟨h1, h2⟩]
  rfl

section Deref

variable {T : Type} [GPowTable T] [LawfulGPowTable T]

/-- **The cell a `DEREF` names**: the Rust's `derefFrom` is the cell `i < MAX_CELLS` with
`g^i = p · g^o2`. -/
theorem derefFrom_eq (hg : GInj) {m : Mem T} (hInv : LawfulGPowTable.Inv m.g) {o2 i : Nat}
    {p : E} (hp : IsInK p) (hi : g ^ i = p.limb 0 * g ^ o2)
    (hi28 : i < maxCells) : derefFrom m p o2 = i := by
  have hmc : maxCells ≤ maxIndex := by unfold maxCells maxIndex; decide
  have hmc64 : maxCells < 2 ^ 64 - 1 := by unfold maxCells; decide
  have hdl : dlogBelow (p.limb 0 * g ^ o2) maxCells = some i := by
    rw [dlogBelow_of_pow hg hi (by omega) (by omega), ite_eq_left hi28]
  unfold derefFrom
  rw [asBase_of_inK hp]
  dsimp only
  have hfst := Mem.gLogBelow_fst hInv (x := p.limb 0) hmc
  have hInv' : ∀ {b : Option Nat} {m' : Mem T}, m.gLogBelow (p.limb 0) maxCells = (b, m') →
      LawfulGPowTable.Inv m'.g := by
    intro b m' hq
    have hm' : m' = { m with g := (GPowTable.logBelow m.g (p.limb 0) maxCells).2 } := by
      have := congrArg Prod.snd hq
      rw [Mem.gLogBelow_snd] at this
      exact this.symm
    rw [hm']; exact LawfulGPowTable.inv_logBelow hInv hmc
  rcases hq : m.gLogBelow (p.limb 0) maxCells with ⟨_ | b, m'⟩
  · dsimp only
    rw [Mem.gLogBelow_fst (hInv' hq) hmc, hdl]; rfl
  · rw [hq] at hfst
    dsimp only at hfst ⊢
    obtain ⟨hb, hbm⟩ := dlogBelow_some hfst.symm
    split_ifs with hlt
    · have : g ^ (b + o2) = g ^ i := by rw [pow_add, hb, hi]
      exact pow_inj hg (by omega) (by omega) this
    · rw [Mem.gLogBelow_fst (hInv' hq) hmc, hdl]; rfl

end Deref

/-! ## The step's common fields -/

section Common

variable {T : Type} [GPowTable T]

theorem emitOf_head (prog : LeanIsaProgram) (m : Mem T) (r : Run) (op : Op) :
    (emitOf prog m r op).pc = UInt32.ofNat r.pc ∧ (emitOf prog m r op).fp = UInt32.ofNat r.fp ∧
      (emitOf prog m r op).ins = Trace.insAt prog r.pc := by
  cases op <;> exact ⟨rfl, rfl, rfl⟩

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

/-- **A step matches the statement's** once its cells, its fill limbs and the cells the fill reads
do: the `pc`, `fp`, slot and instruction are `PartFacts.step`'s. -/
theorem matches_mk {prog : LeanIsaProgram} {C : Exec.Ctx} {memIdx : Std.HashMap UInt64 Nat}
    {κ : Nat} {img : MemoryImage κ} {u v : Exec.St} {st : Step}
    (hf : PartFacts prog C memIdx img u v st)
    {code : Array Witness.Tables.Op} {m : Mem T} {r : Run} {op : Op} (hpc : r.pc = u.pc)
    (hfp : r.fp = u.fp) (hpc32 : r.pc < 2 ^ 32) (hfp32 : r.fp < 2 ^ 32)
    (hcode : code.getD r.pc default = op.toTables)
    (hcells : (addrsIn memIdx img (g ^ u.fp) (Trace.insAt prog u.pc)).map
      (fun a ↦ (Extraction.gLogIn memIdx κ a).map Fin.val) = (emitOf prog m r op).cells.map some)
    (hfills : (Trace.insAt prog u.pc).opcode = .keccak →
      (K.ofLane (emitOf prog m r op).fill, K.ofLane (emitOf prog m r op).placed[0],
        K.ofLane (emitOf prog m r op).placed[1], K.ofLane (emitOf prog m r op).placed[2],
        K.ofLane (emitOf prog m r op).placed[3]) =
        Trace.stepFills memIdx img (g ^ u.fp) (Trace.insAt prog u.pc))
    (hin : ∀ o ∈ op.toTables.readOffsets, r.fp + o < 2 ^ κ) :
    Trace.Matches memIdx img prog code st (emitOf prog m r op) := by
  obtain ⟨hep, hef, hei⟩ := emitOf_head prog m r op
  have hp : (emitOf prog m r op).pc.toNat = u.pc := by rw [hep, toNat_ofNat_lt hpc32, hpc]
  have hq : (emitOf prog m r op).fp.toNat = u.fp := by rw [hef, toNat_ofNat_lt hfp32, hfp]
  have hi : (emitOf prog m r op).ins = Trace.insAt prog u.pc := by rw [hei, hpc]
  have hpcLt := hf.pcLt
  obtain ⟨hst⟩ := hf
  subst hst
  refine ⟨?_, ?_, hp.symm, hi.symm, ?_, ?_, ?_, ?_, ?_⟩
  · show g ^ u.pc = g ^ _; rw [hp]
  · show g ^ u.fp = g ^ _; rw [hq]
  · rw [hp, hi]
  · exact hcells
  · exact hfills
  · rw [hp]; exact hpcLt
  · rw [hq, hp, ← hpc, hcode, ← hfp]; exact hin

end Common

/-! ## The arms -/

section Arms

variable {T : Type} [GPowTable T] {prog : LeanIsaProgram} {C : Exec.Ctx}
  {memIdx : Std.HashMap UInt64 Nat} {κ : Nat} {img : MemoryImage κ} {u v : Exec.St} {st : Step}

theorem code_getD {plan : Plan} {r : Run} {op : Op} (h : plan.prog[r.pc]? = some op) :
    (plan.prog.map Op.toTables).getD r.pc default = op.toTables := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, h]; rfl

/-- A read of `g^fp · g^o` the image answers is of cell `fp + o`. -/
theorem cell_of_read (hg : GInj) (hf : PartFacts prog C memIdx img u v st) {o : Nat}
    (hlt : u.fp + o < Exec.maxCells) (h : (readIn memIdx img (g ^ u.fp * g ^ o)).isSome) :
    (Extraction.gLogIn memIdx κ (g ^ u.fp * g ^ o)).map Fin.val = some (u.fp + o) ∧
      u.fp + o < 2 ^ κ := by
  rw [← pow_add] at h ⊢
  obtain ⟨hc, he⟩ := resolve hg hf.idxSound (le_trans hf.κle (by decide)) (by unfold Exec.maxCells at hlt; omega) h
  exact ⟨by rw [he]; rfl, hc⟩

/-- The `XOR` arm. -/
theorem emit_xor (hg : GInj) (hf : PartFacts prog C memIdx img u v st) {plan : Plan} {m : Mem T}
    {r : Run} {a b c : Nat} (hpc : r.pc = u.pc) (hfp : r.fp = u.fp) (hpc32 : r.pc < 2 ^ 32)
    (hcode : plan.prog[r.pc]? = some (.xor a b c)) (hC : C.ops[u.pc]? = some (.xor a b c))
    (hx : Exec.runOp C u (.xor a b c) = .ok v) :
    Trace.Matches memIdx img prog (plan.prog.map Op.toTables) st (emitOf prog m r (.xor a b c)) := by
  have hins := insOf_xor (hf.ins _ hC)
  obtain ⟨ha, hb, hc⟩ := exec_xor_cells hx
  have he := hf.exec
  rw [hins] at he
  simp only [executeWith] at he
  obtain ⟨_, hA, he⟩ := bind_isSome_of he
  obtain ⟨_, hB, he⟩ := bind_isSome_of he
  obtain ⟨_, hC', -⟩ := bind_isSome_of he
  obtain ⟨eA, lA⟩ := cell_of_read hg hf ha (by rw [hA]; rfl)
  obtain ⟨eB, lB⟩ := cell_of_read hg hf hb (by rw [hB]; rfl)
  obtain ⟨eC, lC⟩ := cell_of_read hg hf hc (by rw [hC']; rfl)
  have hfpl : u.fp < Exec.maxCells := by omega
  refine matches_mk hf hpc hfp hpc32 (by unfold Exec.maxCells at hfpl; omega) (code_getD hcode)
    ?_ ?_ ?_
  · rw [hins]
    simp only [addrsIn, List.map_cons, List.map_nil, eA, eB, eC, emitOf, hfp]
  · rw [hins]; intro h; cases h
  · intro o ho
    simp only [Op.toTables, Witness.Tables.Op.readOffsets, List.mem_cons, List.not_mem_nil,
      or_false] at ho
    rcases ho with rfl | rfl <;> omega

/-- The `MUL` arm. -/
theorem emit_mul (hg : GInj) (hf : PartFacts prog C memIdx img u v st) {plan : Plan} {m : Mem T}
    {r : Run} {a b c : Nat} (hpc : r.pc = u.pc) (hfp : r.fp = u.fp) (hpc32 : r.pc < 2 ^ 32)
    (hcode : plan.prog[r.pc]? = some (.mul a b c)) (hC : C.ops[u.pc]? = some (.mul a b c))
    (hx : Exec.runOp C u (.mul a b c) = .ok v) :
    Trace.Matches memIdx img prog (plan.prog.map Op.toTables) st (emitOf prog m r (.mul a b c)) := by
  have hins := insOf_mul (hf.ins _ hC)
  obtain ⟨ha, hb, hc⟩ := exec_mul_cells hx
  have he := hf.exec
  rw [hins] at he
  simp only [executeWith] at he
  obtain ⟨_, hA, he⟩ := bind_isSome_of he
  obtain ⟨_, hB, he⟩ := bind_isSome_of he
  obtain ⟨_, hC', -⟩ := bind_isSome_of he
  obtain ⟨eA, lA⟩ := cell_of_read hg hf ha (by rw [hA]; rfl)
  obtain ⟨eB, lB⟩ := cell_of_read hg hf hb (by rw [hB]; rfl)
  obtain ⟨eC, lC⟩ := cell_of_read hg hf hc (by rw [hC']; rfl)
  have hfpl : u.fp < Exec.maxCells := by omega
  refine matches_mk hf hpc hfp hpc32 (by unfold Exec.maxCells at hfpl; omega) (code_getD hcode)
    ?_ ?_ ?_
  · rw [hins]
    simp only [addrsIn, List.map_cons, List.map_nil, eA, eB, eC, emitOf, hfp]
  · rw [hins]; intro h; cases h
  · intro o ho
    simp only [Op.toTables, Witness.Tables.Op.readOffsets, List.mem_cons, List.not_mem_nil,
      or_false] at ho
    rcases ho with rfl | rfl <;> omega

/-- The `SET` arm. -/
theorem emit_set (hg : GInj) (hf : PartFacts prog C memIdx img u v st) {plan : Plan} {m : Mem T}
    {r : Run} {o : Nat} {k : E} (hpc : r.pc = u.pc) (hfp : r.fp = u.fp) (hpc32 : r.pc < 2 ^ 32)
    (hcode : plan.prog[r.pc]? = some (.set o k)) (hC : C.ops[u.pc]? = some (.set o k))
    (hx : Exec.runOp C u (.set o k) = .ok v) :
    Trace.Matches memIdx img prog (plan.prog.map Op.toTables) st (emitOf prog m r (.set o k)) := by
  have hins := insOf_set (hf.ins _ hC)
  have ho := exec_set_cells hx
  have he := hf.exec
  rw [hins] at he
  simp only [executeWith] at he
  obtain ⟨_, hA, -⟩ := bind_isSome_of he
  obtain ⟨eA, lA⟩ := cell_of_read hg hf ho (by rw [hA]; rfl)
  have hfpl : u.fp < Exec.maxCells := by omega
  refine matches_mk hf hpc hfp hpc32 (by unfold Exec.maxCells at hfpl; omega) (code_getD hcode)
    ?_ ?_ ?_
  · rw [hins]
    simp only [addrsIn, List.map_cons, List.map_nil, eA, emitOf, hfp]
  · rw [hins]; intro h; cases h
  · intro o' ho'
    simp [Op.toTables, Witness.Tables.Op.readOffsets] at ho'

/-- The `JUMP` arm. -/
theorem emit_jump (hg : GInj) (hf : PartFacts prog C memIdx img u v st) {plan : Plan} {m : Mem T}
    {r : Run} {a b c : Nat} (hpc : r.pc = u.pc) (hfp : r.fp = u.fp) (hpc32 : r.pc < 2 ^ 32)
    (hcode : plan.prog[r.pc]? = some (.jump a b c)) (hC : C.ops[u.pc]? = some (.jump a b c))
    (hx : Exec.runOp C u (.jump a b c) = .ok v) :
    Trace.Matches memIdx img prog (plan.prog.map Op.toTables) st (emitOf prog m r (.jump a b c)) := by
  have hins := insOf_jump (hf.ins _ hC)
  obtain ⟨ha, hb, hc⟩ := exec_jump_cells hx
  have he := hf.exec
  rw [hins] at he
  simp only [executeWith] at he
  obtain ⟨_, hA, he⟩ := bind_isSome_of he
  obtain ⟨_, hB, he⟩ := bind_isSome_of he
  obtain ⟨_, hC', -⟩ := bind_isSome_of he
  obtain ⟨eA, lA⟩ := cell_of_read hg hf ha (by rw [hA]; rfl)
  obtain ⟨eB, lB⟩ := cell_of_read hg hf hb (by rw [hB]; rfl)
  obtain ⟨eC, lC⟩ := cell_of_read hg hf hc (by rw [hC']; rfl)
  have hfpl : u.fp < Exec.maxCells := by omega
  refine matches_mk hf hpc hfp hpc32 (by unfold Exec.maxCells at hfpl; omega) (code_getD hcode)
    ?_ ?_ ?_
  · rw [hins]
    simp only [addrsIn, List.map_cons, List.map_nil, eA, eB, eC, emitOf, hfp]
  · rw [hins]; intro h; cases h
  · intro o ho
    simp only [Op.toTables, Witness.Tables.Op.readOffsets, List.mem_cons, List.not_mem_nil,
      or_false] at ho
    rcases ho with rfl | rfl | rfl <;> omega

theorem guard_some {P : Prop} [Decidable P] {a : Unit} (h : (guard P : Option Unit) = some a) : P := by
  by_contra hp
  simp [guard, hp] at h

/-- A read the image answers names a cell of the image whose power it is. -/
theorem resolve_any (hf : PartFacts prog C memIdx img u v st) {x : K}
    (h : (readIn memIdx img x).isSome) :
    ∃ i : Fin (2 ^ κ), Extraction.gLogIn memIdx κ x = some i ∧ g ^ i.val = x := by
  unfold readIn at h
  cases hi : Extraction.gLogIn memIdx κ x with
  | none => rw [hi] at h; cases h
  | some i => exact ⟨i, rfl, hf.idxSound _ _ hi⟩

/-- The `DEREF` arm: its second cell is the one the pointer names. -/
theorem emit_deref (hg : GInj) (hf : PartFacts prog C memIdx img u v st) [LawfulGPowTable T]
    {names : Array String} {plan : Plan} {m : Mem T} {r : Run} {o1 o2 o3 : Nat} {mode : DerefMode}
    (hrel : StRelG names C m r u) (hpc32 : r.pc < 2 ^ 32)
    (hcode : plan.prog[r.pc]? = some (.deref o1 o2 o3 mode))
    (hC : C.ops[u.pc]? = some (.deref o1 o2 o3 mode))
    (hx : Exec.runOp C u (.deref o1 o2 o3 mode) = .ok v) :
    Trace.Matches memIdx img prog (plan.prog.map Op.toTables) st
      (emitOf prog m r (.deref o1 o2 o3 mode)) := by
  have hpc : r.pc = u.pc := hrel.1.pc
  have hfp : r.fp = u.fp := hrel.1.fp
  have hins := insOf_deref (hf.ins _ hC)
  obtain ⟨h1, ⟨p, hp⟩, h3⟩ := exec_deref_cells hx
  have he := hf.exec
  rw [hins] at he
  simp only [executeWith] at he
  obtain ⟨p', hA, he⟩ := bind_isSome_of he
  obtain ⟨_, hG, he⟩ := bind_isSome_of he
  have hK : IsInK p' := guard_some hG
  obtain ⟨_, hB, he⟩ := bind_isSome_of he
  obtain ⟨_, hD, -⟩ := bind_isSome_of he
  obtain ⟨eA, lA⟩ := cell_of_read hg hf h1 (by rw [hA]; rfl)
  obtain ⟨eB, lB⟩ := cell_of_read hg hf h3 (by rw [hB]; rfl)
  -- the pointer is the cell's value, in the image and in the Rust's memory
  obtain ⟨hc1, himg⟩ := hf.readU _ _ hp
  have hA' : readIn memIdx img (g ^ u.fp * g ^ o1) = some (img ⟨_, hc1⟩) := by
    unfold readIn
    cases hq : Extraction.gLogIn memIdx κ (g ^ u.fp * g ^ o1) with
    | none => rw [hq] at eA; cases eA
    | some j =>
      rw [hq] at eA
      have hj : j = ⟨_, hc1⟩ := Fin.ext (Option.some.inj eA)
      rw [hj]; rfl
  have hpp : p' = p := by rw [hA'] at hA; cases hA; exact himg
  subst hpp
  have hrd := (memFacts T).read hrel.1.mem (c := r.fp + o1)
  have hsr : u.mem.read (r.fp + o1) = .ok p' := by
    rw [Exec.Mem.read_eq, hfp, hp]
  rw [hsr] at hrd
  obtain ⟨hgr, hword, -⟩ := hrd
  obtain ⟨i, hi, hgi⟩ := resolve_any hf (by rw [hD]; rfl)
  have hi28 : i.val < maxCells := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hf.κle
    unfold maxCells; omega
  have hT : derefTarget m (u.fp + o1) o2 = i := by
    rw [← hfp]
    unfold derefTarget
    rcases hq : m.read (r.fp + o1) with ⟨p1, n1, m1⟩
    rw [hq] at hword hgr
    dsimp only at hword hgr ⊢
    subst hword
    exact derefFrom_eq hg (hgr ▸ hrel.2) hK hgi hi28
  have hlimbs : (limbsIn memIdx img (g ^ u.fp * g ^ o1))[0] = p'.limb 0 := by
    unfold limbsIn; rw [hA', himg]; rfl
  have hfpl : u.fp < Exec.maxCells := by omega
  refine matches_mk hf hpc hfp hpc32 (by unfold Exec.maxCells at hfpl; omega) (code_getD hcode)
    ?_ ?_ ?_
  · rw [hins]
    simp only [addrsIn, List.map_cons, List.map_nil, eA, eB, emitOf, hfp, hlimbs, hi, hT]
    rfl
  · rw [hins]; intro h; cases h
  · intro o ho
    simp only [Op.toTables, Witness.Tables.Op.readOffsets, List.mem_cons, List.not_mem_nil,
      or_false] at ho
    rcases ho with rfl | rfl <;> omega

end Arms

/-! ## All arms -/

/-- The `KECCAK` arm's match, the one arm `emitArms` takes as given: its seventeen read cells and
written cells, its `fill` and its placed fills against the statement's (`keccakFills`). -/
structure KeccakEmit (T : Type) [GPowTable T] [LawfulGPowTable T] : Prop where
  emit : ∀ {names : Array String} {C : Exec.Ctx} {plan : Plan} {ks : Array KeccakState} {m : Mem T}
    {r : Run} {u v : Exec.St} {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2}
    {flags : KeccakFlags} {ins : Array Nat} {y : Mem T × Run × Array KeccakState}
    {prog : LeanIsaProgram} {memIdx : Std.HashMap UInt64 Nat} {κ : Nat} {img : MemoryImage κ}
    {st : Step}, plan.prog.size ≤ 2 ^ 29 →
    plan.prog[r.pc]? = some (.keccak mo tail b8 cap out x flags) →
    C.ops[u.pc]? = some (.keccak ins out flags) →
    OpRel (.keccak mo tail b8 cap out x flags) (.keccak ins out flags) → StRelG names C m r u →
    Exec.runOp C u (.keccak ins out flags) = .ok v →
    runOp plan ks m r (.keccak mo tail b8 cap out x flags) = .ok y →
    PartFacts prog C memIdx img u v st →
    Trace.Matches memIdx img prog (plan.prog.map Op.toTables) st
      (emitOf prog m r (.keccak mo tail b8 cap out x flags))

/-- **Every arm hands the trace the statement's step**, the `KECCAK` arm given. -/
theorem emitArms {T : Type} [GPowTable T] [LawfulGPowTable T] (hg : GInj) (hK : KeccakEmit T) :
    EmitArms T where
  emit {names C plan ks m r u v op op' x prog memIdx κ img st} hsz hcode hC hor hrel hx hy hf := by
    have hpc32 : r.pc < 2 ^ 32 := by
      have := (Array.getElem?_eq_some_iff.1 hcode).1; omega
    have hpc : r.pc = u.pc := hrel.1.pc
    have hfp : r.fp = u.fp := hrel.1.fp
    cases hor with
    | xor a b c => exact emit_xor hg hf hpc hfp hpc32 hcode hC hx
    | mul a b c => exact emit_mul hg hf hpc hfp hpc32 hcode hC hx
    | set o k => exact emit_set hg hf hpc hfp hpc32 hcode hC hx
    | deref o1 o2 o3 mode => exact emit_deref hg hf hrel hpc32 hcode hC hx
    | jump a b c => exact emit_jump hg hf hpc hfp hpc32 hcode hC hx
    | keccak mo tail b8 cap out x' flags ins hins =>
      exact hK.emit hsz hcode hC (.keccak mo tail b8 cap out x' flags ins hins) hrel hx hy hf

end

end ProverAsm.Model.Execute
