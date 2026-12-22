module

public import ProverAsm.Witness.X64.Lanes.Prologue

/-!
# The `lanes` closure's lane loop head on the machine

From the lane loop's head (`laneAt`) for lane `l`, the closure stores `l + 1` and the column's slot
`25·mm + l`, resets the word loop's mask offset (frame word `24`) to `63`, sets R14 to `4096·l` and
R13 to the transposed rows' frame offset and enters the word loop with RAX `0`: the walk `wLH`, from
the template `lT`.

- `lane_spec`: from `Call.LaneInv c l`, the machine reaches the word loop's head with
  `Call.WordInv c l 0`.
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure1Closure1 ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (wordAt_of_byteOf load_of_wordAt)

@[expose] public section

section
variable [Kraken.Labels]

/-- The lane head's ghost: the lane. -/
def lVars (l : Nat) (j : Nat) : BitVec 64 := if j = 84 then BitVec.ofNat 64 l else 0

/-- The lane head's environment at `d`. -/
def lEnv (c : Call) (l : Nat) (d : MachineData) : Env := lT.env d [(c.F, 1248)] (lVars l)

end

end

public section

/-- YMM9 the mask, as a template's lanes. -/
theorem vecOk_mask8 [Kraken.Labels] {env : Env} {x : BitVec 512}
    (hy : ∀ j, 64 * j < 512 → lane64 x j = if j < 4 then BitVec.ofNat 64 mask8 else 0) :
    VecOk env mask8Lanes x := by
  intro j hj
  rw [hy j hj]
  rcases j with _ | _ | _ | _ | j
  all_goals first
    | (simp [mask8Lanes, vlaneAt, Sym.eval]; done)
    | (rw [ite_eq_right (by omega)]; rfl)

namespace Call.Ok

variable {c : Call} [Kraken.Labels] (h : c.Ok)
include h

/-- The frame is mapped at a loop head. -/
theorem frame_mapped {d : MachineData} (hb : c.Base d) : Mapped d.dmem c.F 1248 := fun i hi ↦ by
  have := h.F_facts; have := h.rsp0_ge; have : c.S = c.S' + 1328 := rfl
  exact hb.kept _ (h.mapped_stack (a := c.F) (k := 1248) (by omega) (by omega) i hi)

theorem lEnv_wf {l : Nat} {d : MachineData} (hb : c.Base d) : (lEnv c l d).WFRo := by
  have := h.F_facts; have := h.rsp0_top
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' _ hne hb1 hb2 ↦ ?_)
  · simp only [List.mem_singleton] at he
    subst he
    exact ⟨h.frame_mapped hb, show c.F.toNat + 1248 ≤ 2 ^ 64 by omega⟩
  · have := (List.getElem?_eq_some_iff.mp hb1).1
    have := (List.getElem?_eq_some_iff.mp hb2).1
    simp only [List.length_cons, List.length_nil] at *
    omega

omit h in
theorem lEnv_match {l : Nat} {d : MachineData} (hl : c.LaneInv l d) : Match (lEnv c l d) lT.S d := by
  refine Tpl.match_of (by simp [RegionsOk, lT]) (fun p hp ↦ ?_) (fun p hp ↦ by simp [lT] at hp)
    (fun p hp ↦ by simp [lT] at hp) (fun p hp ↦ by simp [lT] at hp) (fun wr hw ↦ by simp [lT] at hw)
    (fun p hp ↦ ?_)
  · simp only [lT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show rspOf d = c.F + BitVec.ofInt 64 0
      rw [hl.base.rsp]; simp
    · exact hl.rax
  · simp only [lT, List.mem_singleton] at hp
    subst hp
    exact vecOk_mask8 hl.base.ymm9

/-- **The lane head's leaf**: the word loop's head for lane `l` and word `0`. -/
theorem lane_leaf {l : Nat} {d d' : MachineData} (hl : c.LaneInv l d)
    (hm : Match (lEnv c l d) wLH.S0 d') : c.WordInv l 0 d' := by
  have hwf := h.lEnv_wf (l := l) hl.base
  have hF := h.F_facts
  have hS := h.rsp0_ge
  have hSdef : c.S = c.S' + 1328 := rfl
  have hl25 := hl.hl
  obtain ⟨hrax, hrsp, hr13, hr14, hrbp, hv9, hlim⟩ := wLH_regs
  obtain ⟨w24, w40, w72⟩ := wLH_frame
  have hs := hm.sameOutside_within hwf hlim
  -- The writes: the frame's words `24`, `40` and `72`.
  have hW : ∀ p : BitVec 64, (∃ q ∈ [((0 : Nat), (24 : Nat), (32 : Nat)), (0, 40, 48), (0, 72, 80)], ∃ b sz,
      (lEnv c l d).regions[q.1]? = some (b, sz) ∧ b.toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < b.toNat + q.2.2) →
      (c.F.toNat + 24 ≤ p.toNat ∧ p.toNat < c.F.toNat + 32) ∨
      (c.F.toNat + 40 ≤ p.toNat ∧ p.toNat < c.F.toNat + 48) ∨
      (c.F.toNat + 72 ≤ p.toNat ∧ p.toNat < c.F.toNat + 80) := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      simp only [lEnv, Tpl.env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb <;>
      obtain ⟨rfl, rfl⟩ := hb <;> simp only at h1 h2 <;> omega
  have hframe : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 1248 →
      (∀ i < 8, findWrite 0 (o + i) wLH.S0.mem = some (v, i)) →
      WordAt d'.dmem (c.F + BitVec.ofNat 64 o) 8 (v.eval (lEnv c l d)).toNat := fun ho hw ↦
    wordAt_of_byteOf (hm.bytesAt_write (r := 0) (b := c.F) (sz := 1248) rfl ho hw)
  have hkeep : ∀ {o v}, o + 8 ≤ 1248 → (o + 8 ≤ 24 ∨ (32 ≤ o ∧ o + 8 ≤ 40) ∨ (48 ≤ o ∧ o + 8 ≤ 72) ∨
      80 ≤ o) → WordAt d.dmem (c.F + BitVec.ofNat 64 o) 8 v →
      WordAt d'.dmem (c.F + BitVec.ofNat 64 o) 8 v := fun ho ho' hw ↦
    h.frame_keep hs ho (fun p hp ↦ by have := hW p hp; omega) hw
  have h32 : (lEnv c l d).load 0 32 8 = BitVec.ofNat 64 (25 * c.mm) := by
    rw [load_of_wordAt (env := lEnv c l d) (r := 0) (off := 32) hl.base.f32, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  refine ⟨h.base_of_same hl.base hs (fun p hp ↦ ?_) (hm.kept_ro hwf) ?_ ?_ (ymm9_of_vregs
    (hm.vregs .mm9 _ hv9)) (hm.df.trans hl.base.df), ⟨hkeep (by decide) (by decide) hl.words.f8,
    hkeep (by decide) (by decide) hl.words.f16⟩, hl25, by decide, ?_, ?_, ?_, ?_, ?_, ?_,
    fun l' hl' w' hw' hlw ↦ ?_⟩
  · have := hW p hp
    exact ⟨h.changes_of (by omega) (by omega), by omega, by omega, by omega⟩
  · rw [rspOf, hm.regs _ _ hrsp]
    show c.F + BitVec.ofInt 64 0 = c.F
    simp
  · rw [hm.regs _ _ hrbp]; exact hl.base.rbp
  · rw [hm.regs _ _ hrax]; rfl
  · rw [hm.regs _ _ hr14]
    have e6 : ∀ x : Sym, (Sym.bin .shl .W64 x (.lit 6)).eval (lEnv c l d) = x.eval (lEnv c l d) <<< 6 :=
      fun x ↦ by simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; rfl
    rw [e6, e6]
    show (BitVec.ofNat 64 l <<< 6) <<< 6 = _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  · rw [hm.regs _ _ hr13]
    show c.F + BitVec.ofInt 64 96 = _
    simp
  · have := hframe (by decide) w24
    rwa [show (Sym.lit 63).eval (lEnv c l d) = 63#64 + (BitVec.ofNat 64 0 <<< 9) from by
      show BitVec.ofNat 64 63 = _; decide] at this
  · have := hframe (by decide) w40
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at this
    rwa [show (lEnv c l d).vars 84 = BitVec.ofNat 64 l from rfl, ← BitVec.ofNat_add] at this
  · have := hframe (by decide) w72
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at this
    rwa [h32, show (lEnv c l d).vars 84 = BitVec.ofNat 64 l from rfl, ← BitVec.ofNat_add] at this
  · have hl'' : l' < l := by omega
    refine h.runs_of_stack hs (fun p hp ↦ ?_) hl' hw' (hl.runs l' hl'' w' hw')
    have := hW p hp
    omega

end Call.Ok

section
variable [Host] {c : Call}

/-- **The lane head**: from the lane loop's head for lane `l`, the machine reaches the word loop's
head for lane `l` and word `0`. -/
theorem lane_spec {k : Nat} (hp : Placed code k) (h : c.Ok) {l : Nat} {d : MachineData}
    (hl : c.LaneInv l d) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + gatherAt) ∧ c.WordInv l 0 st.data)
      ⟨d, Host.addrOf (k + laneAt)⟩ :=
  walk_then hp wLH (h.lEnv_wf hl.base) ⟨trivial, trivial⟩ rfl (Call.Ok.lEnv_match hl)
    ⟨fun _ hl' ↦ .done _ ⟨hl'.2.2, h.lane_leaf hl hl'.1⟩, trivial⟩

end

end

end ProverAsm.Witness.X64.Lanes
