/-
  Rv64mcFaithful.ProofF.Field.ESumChainHalfA

  **The entry and half `a` of `<E>::sum::<Chain<IntoIter<E>, IntoIter<E>>>`**: the prologue and the header's loads
  (`entry`, to label 21, 35 or 45 by the half's shape), the loop (`loop1_step`, `loop1`, label 21) and the free of
  its buffer (`at70`, through `free1`), each closing at label 45 with half `a`'s sum and the heap's state with only
  half `b`'s buffer left to free.

  ## Main definitions

  * `L1`

  ## Main results

  * `bufH_cases`, `at70`, `at90`, `loop1_step`, `loop1`, `entry`
-/

import Rv64mcFaithful.ProofF.Field.ESumChainParts

namespace Rv64mc.ProofF.Field.ESumChain

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Drop.VecVecForm (At hs_init)
open Rv64mc.GenF.Verifier.Field.E.SumChainIntoIterEIntoIterE (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {top : Word}
  {m0 : MachineState} {live own : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- A buffer of `16 cap` bytes: no block exactly when the capacity word is zero. -/
theorem bufH_cases {buf cap : Nat} {bs : List Hole} (h : BufH (BitVec.ofNat 64 buf) (16 * cap) bs)
    (hlt : buf + 16 * cap < 2 ^ 64) :
    (BitVec.ofNat 64 cap = 0#64 → bs = []) ∧ (¬ BitVec.ofNat 64 cap = 0#64 → bs = [⟨buf, alignSize (16 * cap)⟩]) := by
  have e : ∀ c : Nat, c < 2 ^ 64 → (BitVec.ofNat 64 c = 0#64 ↔ c = 0) := fun c hc => by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]; rfl
  rw [e cap (by omega)]
  rcases h with ⟨h0, rfl⟩ | ⟨hpos, b, rfl, hba, hbs⟩
  · exact ⟨fun _ => rfl, fun h => absurd (by omega) h⟩
  · refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hba
    cases b; simp only at hba hbs; rw [hba, hbs]

/-- **Half `a` summed, its capacity word not zero** (label 35): its buffer freed by `free1`. -/
theorem at70 (F : Fx env p i L needD top m0) {regs : Reg → Word} {es : List (Word × Word)} {ba bb fin : List Hole}
    {buf cap : Nat} {ptr : Word} (hI : It m0 es ba buf cap ptr)
    (k90 : ∀ r' M', St env top live own m0 regs r' M' → HB m0 (regs .x10) r' →
      r' .x18 = (es.foldl Model.eAdd Model.eZero).1 → r' .x8 = (es.foldl Model.eAdd Model.eZero).2 →
      HS env live own m0 M' bb fin → At p i Q ret top rest 90 r' M')
    {r : Reg → Word} {M : MachineState} (hX : St env top live own m0 regs r M) (hB : HB m0 (regs .x10) r)
    (h11 : r .x11 = BitVec.ofNat 64 buf) (h13 : r .x13 = BitVec.ofNat 64 cap) (hc : ¬ BitVec.ofNat 64 cap = 0#64)
    (h18 : r .x18 = (es.foldl Model.eAdd Model.eZero).1) (h8 : r .x8 = (es.foldl Model.eAdd Model.eZero).2)
    (hH : HS env live own m0 M (ba ++ bb) fin) :
    At p i Q ret top rest 70 r M := by
  rw [(bufH_cases hI.1 hI.2.2.2.1).2 hc] at hH
  exact free1 F hI.2.2.2.1 k90 hX hB h11 h13 h18 h8 hH

/-- **Half `a` summed, its capacity word zero** (label 45): nothing to free. -/
theorem at90 {es : List (Word × Word)} {ba bb fin : List Hole} {buf cap : Nat} {ptr : Word} {M : MachineState}
    (hI : It m0 es ba buf cap ptr) (hc : BitVec.ofNat 64 cap = 0#64) (hH : HS env live own m0 M (ba ++ bb) fin) :
    HS env live own m0 M bb fin := by
  rw [(bufH_cases hI.1 hI.2.2.2.1).1 hc] at hH
  exact hH

/-- Half `a`'s loop head (label 21): element `j` of `es` next. -/
def L1 (env : EnvH) (top : Word) (live own : List Hole) (m0 : MachineState) (regs : Reg → Word)
    (es : List (Word × Word)) (buf cap : Nat) (ptr : Word) (rem fin : List Hole) (j : Nat) (r : Reg → Word)
    (M : MachineState) : Prop :=
  St env top live own m0 regs r M ∧ HB m0 (regs .x10) r ∧ j < es.length ∧
    r .x14 = ptr + BitVec.ofNat 64 (16 * j) ∧ r .x12 = ptr + BitVec.ofNat 64 (16 * es.length) ∧
    r .x13 = BitVec.ofNat 64 cap ∧ r .x11 = BitVec.ofNat 64 buf ∧ r .x18 = (fold Model.eZero es j).1 ∧
    r .x8 = (fold Model.eZero es j).2 ∧ HS env live own m0 M rem fin

set_option rv_sym.heap true in
/-- **One pass of half `a`'s loop** (label 21): back to its head, or out to label 35 or 45. -/
theorem loop1_step (F : Fx env p i L needD top m0) {regs : Reg → Word} {es : List (Word × Word)}
    {ba bb fin : List Hole} {buf cap : Nat} {ptr : Word} (hI : It m0 es ba buf cap ptr)
    (k90 : ∀ r' M', St env top live own m0 regs r' M' → HB m0 (regs .x10) r' →
      r' .x18 = (es.foldl Model.eAdd Model.eZero).1 → r' .x8 = (es.foldl Model.eAdd Model.eZero).2 →
      HS env live own m0 M' bb fin → At p i Q ret top rest 90 r' M')
    {j : Nat} (ih : ∀ r' M', L1 env top live own m0 regs es buf cap ptr (ba ++ bb) fin (j + 1) r' M' →
      At p i Q ret top rest 42 r' M')
    {r : Reg → Word} {M : MachineState} (hL1 : L1 env top live own m0 regs es buf cap ptr (ba ++ bb) fin j r M) :
    At p i Q ret top rest 42 r M := by
  have hp := F.hp
  have hW := F.win
  obtain ⟨⟨hsp, k23, k24, k25, k26, k27, hkeep, hF, hS, hcode⟩, hB, hj, h14, h12, h13, h11, h18, h8, hH⟩ := hL1
  obtain ⟨b9, b20, b19, b21⟩ := hB
  obtain ⟨hv, hlo, hhi, e0, e8⟩ := hI.read F.hae hH (fun _ h => List.mem_append_left _ h) hj
  have hlt := hI.2.2.2.1
  have hle := hI.2.2.1
  have hal := hI.al hj
  have wx0 : inWindow (ptr + BitVec.ofNat 64 (16 * j)) 8 = true := by rw [inWindow_iff, hv]; omega
  have ax0 : (ptr + BitVec.ofNat 64 (16 * j)).toNat % 8 = 0 := by rw [hv]; omega
  have hv8 : (ptr + BitVec.ofNat 64 (16 * j) + 8#64).toNat = ptr.toNat + 16 * j + 8 := by
    rw [BitVec.toNat_add, hv, BitVec.toNat_ofNat]; omega
  have wx8 : inWindow (ptr + BitVec.ofNat 64 (16 * j) + 8#64) 8 = true := by rw [inWindow_iff, hv8]; omega
  have ax8 : (ptr + BitVec.ofNat 64 (16 * j) + 8#64).toNat % 8 = 0 := by rw [hv8]; omega
  have hR := And.intro hsp (And.intro h14 (And.intro h12 (And.intro h13 (And.intro h11 (And.intro h18 h8)))))
  unfold At
  rv_introT hR
  rv_symTH hp stop [70, 90]
  · -- the back edge
    have hj1 : j + 1 < es.length := by
      have := mt (step_exit (q := ptr) hI.end_lt hj).2 hc
      omega
    refine ih _ _ ⟨⟨rfl, k23, k24, k25, k26, k27, hkeep, hF, hS, hcode⟩, ⟨b9, b20, b19, b21⟩, hj1, step_next _ _,
      rfl, rfl, rfl, ?_, ?_, hH⟩
    · rw [fold_succ1 _ hj, ← e0]; rfl
    · rw [fold_succ2 _ hj, ← e8]; rfl
  · have hj1 : j + 1 = es.length := (step_exit (q := ptr) hI.end_lt hj).1 hc_1
    refine at70 F hI k90 ⟨rfl, k23, k24, k25, k26, k27, hkeep, hF, hS, hcode⟩ ⟨b9, b20, b19, b21⟩ rfl rfl hc ?_ ?_ hH
    · rw [← fold_length, ← hj1, fold_succ1 _ hj, ← e0]; rfl
    · rw [← fold_length, ← hj1, fold_succ2 _ hj, ← e8]; rfl
  · have hj1 : j + 1 = es.length := (step_exit (q := ptr) hI.end_lt hj).1 hc_1
    refine k90 _ _ ⟨rfl, k23, k24, k25, k26, k27, hkeep, hF, hS, hcode⟩ ⟨b9, b20, b19, b21⟩ ?_ ?_ (at90 hI hc hH)
    · rw [← fold_length, ← hj1, fold_succ1 _ hj, ← e0]; rfl
    · rw [← fold_length, ← hj1, fold_succ2 _ hj, ← e8]; rfl

/-- **Half `a`'s loop**: from its head with `k + 1` elements left, out to label 35 or 45 with their sum. -/
theorem loop1 (F : Fx env p i L needD top m0) {regs : Reg → Word} {es : List (Word × Word)}
    {ba bb fin : List Hole} {buf cap : Nat} {ptr : Word} (hI : It m0 es ba buf cap ptr)
    (k90 : ∀ r' M', St env top live own m0 regs r' M' → HB m0 (regs .x10) r' →
      r' .x18 = (es.foldl Model.eAdd Model.eZero).1 → r' .x8 = (es.foldl Model.eAdd Model.eZero).2 →
      HS env live own m0 M' bb fin → At p i Q ret top rest 90 r' M') :
    ∀ k j r M, j + k + 1 = es.length → L1 env top live own m0 regs es buf cap ptr (ba ++ bb) fin j r M →
      At p i Q ret top rest 42 r M
  | 0, _, _, _, _, hL1 => loop1_step F hI k90 (fun _ _ h => absurd h.2.2.1 (by omega)) hL1
  | k + 1, j, _, _, hk, hL1 =>
    loop1_step F hI k90 (fun r' M' h => loop1 F hI k90 k (j + 1) r' M' (by omega) h) hL1

set_option rv_sym.heap true in
/-- **The entry**: the prologue, the `Chain`'s header read, then half `a`'s loop (label 21), its free (label 35), or,
`None` or empty without a buffer, label 45. -/
theorem entry (F : Fx env p i L needD top m0) {regs : Reg → Word} {τ : Nat} {xs ys : Option (List (Word × Word))}
    {ba bb : List Hole} (h2 : regs .x2 = top) (hP : ESumChainPre xs ys ba bb live own regs m0)
    (hH0 : HeapPre env.alloc live own τ m0) (hS : env.Static m0)
    (k90 : ∀ r' M', St env top live own m0 regs r' M' → HB m0 (regs .x10) r' →
      r' .x18 = (Model.eSum (xs.getD [])).1 → r' .x8 = (Model.eSum (xs.getD [])).2 →
      HS env live own m0 M' bb (live.diff (ba ++ bb)) → At p i Q ret top rest 90 r' M') :
    At p i Q ret top rest 0 regs m0 := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hroom := F.room
  have hlim := hW.stackLimit_ge
  have hHd : (top.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 64 ≤ 0xc0000000) ∨
      (0x20000000 ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 64 ≤ 0x78000000) := by
    rcases hP.1.2 with h | ⟨b, hb, -, h1, h2'⟩
    · rw [h2] at h; exact .inl h
    · obtain ⟨_, hat, -⟩ := hH0
      have hk := hat.1.2.2.1.block b hb
      have e1 := hat.1.1
      have e2 := hat.1.2.1
      rw [F.hae] at e1 e2
      simp only [AllocEnv.image, Hole.stop] at e1 e2 hk h2'
      exact .inr ⟨by omega, by omega⟩
  have h8 := hP.1.1
  obtain ⟨-, hxa, -, hnd, hown'⟩ := hP
  obtain ⟨h, hat, hown, -⟩ := hH0
  -- the prologue's memory
  have hlay := env.layout
  have hbelow : ∀ a : Word, a.toNat < env.stackLimit.toNat → (pro m0 top regs).getMem a = m0.getMem a :=
    fun a ha => by
      unfold pro
      simp (disch := (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) only [Drop.VecVecForm.getMem_setMem_lt]
  have hFr : True → FrameW (Wr env top live own) m0 (pro m0 top regs) := fun _ a ha => by
    have hs : ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) := fun h => ha (Or.inl h)
    unfold pro
    simp (disch := (apply Drop.VecVecForm.ne_of_toNat_ne; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) only
      [MachineState.getMem_setMem_ne]
  have hX : True → St env top live own m0 regs (fun r => if r = .x2 then top + 0xffffffffffffffc0#64 else regs r)
      (pro m0 top regs) := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, hFr trivial,
    env.static_frame m0 _ (fun a _ h2 => hbelow a (by omega)) hS, by simp only [pro, MachineState.code_setMem]⟩
  have hHS : True → HS env live own m0 (pro m0 top regs) (ba ++ bb) (live.diff (ba ++ bb)) := fun _ =>
    hs_init hat hown rfl hnd hown' hbelow
  clear hbelow hFr
  unfold At
  rv_introT h2
  rv_symTH hp stop [42, 70, 90] with [hL]
  all_goals
    obtain ⟨-, k23, k24, k25, k26, k27, hkeep, hF, hS', hcode⟩ := hX trivial
    have hH := hHS trivial
  · cases xs with
    | none =>
      obtain ⟨-, rfl⟩ := hxa
      exact k90 _ _ ⟨rfl, k23, k24, k25, k26, k27, hkeep, hF, hS', hcode⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl hH
    | some es =>
      obtain ⟨buf, cap, ptr, e0, hb0, -, -, -, hI⟩ := dec hxa
      have h0 : buf = 0 := by
        have := congrArg BitVec.toNat (e0.symm.trans hc)
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hI.buf_lt] at this
      subst h0
      obtain rfl : es = [] := hb0.resolve_right (· rfl)
      obtain rfl := hI.zero F.hae hH fun _ h => List.mem_append_left _ h
      exact k90 _ _ ⟨rfl, k23, k24, k25, k26, k27, hkeep, hF, hS', hcode⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl hH
  · cases xs with
    | none => exact absurd hxa.1 hc_1
    | some es =>
      obtain ⟨buf, cap, ptr, e0, -, e8, e16, e24, hI⟩ := dec hxa
      have hn : es.length = 0 := (start_exit (q := ptr) hI.end_lt).1 (by rw [← e24, ← hc_2, e8])
      obtain rfl := List.eq_nil_of_length_eq_zero hn
      exact k90 _ _ ⟨rfl, k23, k24, k25, k26, k27, hkeep, hF, hS', hcode⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl
        (at90 hI (e16 ▸ hc) hH)
  · cases xs with
    | none => exact absurd hxa.1 hc_1
    | some es =>
      obtain ⟨buf, cap, ptr, e0, -, e8, e16, e24, hI⟩ := dec hxa
      have hn : es.length = 0 := (start_exit (q := ptr) hI.end_lt).1 (by rw [← e24, ← hc_2, e8])
      obtain rfl := List.eq_nil_of_length_eq_zero hn
      exact at70 F hI k90 ⟨rfl, k23, k24, k25, k26, k27, hkeep, hF, hS', hcode⟩ ⟨rfl, rfl, rfl, rfl⟩ e0 e16
        (e16 ▸ hc) rfl rfl hH
  · cases xs with
    | none => exact absurd hxa.1 hc_1
    | some es =>
      obtain ⟨buf, cap, ptr, e0, -, e8, e16, e24, hI⟩ := dec hxa
      have hn : es.length ≠ 0 := fun hn => hc (by rw [e8, e24, hn]; simp)
      refine loop1 F hI k90 (es.length - 1) 0 _ _ (by omega)
        ⟨⟨rfl, k23, k24, k25, k26, k27, hkeep, hF, hS', hcode⟩, ⟨rfl, rfl, rfl, rfl⟩, by omega, ?_, e24, e16, e0,
          rfl, rfl, hH⟩
      show m0.getMem _ = _
      rw [e8]; simp

end Rv64mc.ProofF.Field.ESumChain
