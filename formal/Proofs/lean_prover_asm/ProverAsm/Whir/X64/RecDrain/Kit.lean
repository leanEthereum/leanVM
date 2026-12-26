module

public import ProverAsm.Whir.X64.RecDrain.Facts

/-!
# The trampoline: what every cut shares

Every cut's first ten regions are `rs0`: the frame (ghost 17, 120 bytes), the environment (5, 16),
the table (18, 16), then the view, the closures, the vectors' words, `WORKER_ID` and the worker's
slot at the ghosts 20 to 26 (`Bases`), placed at the first cut. Here: their bases (`base0`), what
each is (`regs0`, `reg0_cases`: the frame, or bytes the function reads), and the memory a cut
keeps (`mine_kept`: every byte the function reads but the slot's).
-/

namespace ProverAsm.Whir.X64.RecDrain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir


set_option Elab.async false

@[expose] public section

/-! ## The job's regions -/

/-- The bytes of the ranges `(b, n)`, each from its base. -/
theorem inRange_self {b : BitVec 64} {n j : Nat} (hn : n ≤ 2 ^ 64) (hj : j < n) :
    InRange b n (b + BitVec.ofNat 64 j) := by
  unfold InRange
  rw [show b + BitVec.ofNat 64 j - b = BitVec.ofNat 64 j by bv_omega, BitVec.toNat_ofNat]
  omega

section
variable [Kraken.Labels] {P : Prm} {d : DataMem}

theorem inv_slots (h : P.Inv d) :
    NoWrap P.base (slotBytes * P.T) ∧ ∀ i < P.T, (∃ o, OptEAt d (P.slot i) o) ∧ Mapped d (P.slot i) 32 :=
  ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem inv_tls (h : P.Inv d) :
    Mapped d tlsA 16 ∧ NoWrap tlsA 16 ∧ WordAt d (tlsA + 8#64) 8 0 :=
  ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem inv_tab (h : P.Inv d) :
    BytesAt d tabA ProverAsm.Whir.X64.FoldRows.shuffleA ∧ tabA.toNat % 16 = 0 ∧ NoWrap tabA 16 ∧
      Apart tabA 16 P.base (slotBytes * P.T) :=
  ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem inv_env (h : P.Inv d) :
    ∀ r ∈ envRegions P.data P.v P.rc P.mc P.pv P.ev P.cell, NoWrap r.1 r.2 ∧
      Apart r.1 r.2 P.base (slotBytes * P.T) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem inv_rows (h : P.Inv d) :
    P.p.length ≤ P.eq.length ∧ EsAt d P.pp P.p ∧ EsAt d P.ep P.eq ∧
      Apart P.pp (24 * P.p.length) P.base (slotBytes * P.T) ∧
      Apart P.ep (24 * P.eq.length) P.base (slotBytes * P.T) :=
  ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- The environment's ranges are data memory. -/
theorem inv_mapped (h : P.Inv d) {w : Nat} (hc : WordAt d P.cell 8 w) :
    ∀ r ∈ envRegions P.data P.v P.rc P.mc P.pv P.ev P.cell, Mapped d r.1 r.2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := h
  have e : ∀ x : BitVec 64, x + 8#64 + BitVec.ofNat 64 8 = x + 16#64 := fun x => by
    rw [BitVec.add_assoc]; rfl
  intro r hr
  simp only [envRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mapped_append h0.1 h1.1
  · exact mapped_append (n := 16) (mapped_append h2.1 h3.1) h4.1
  · exact h5.1
  · exact mapped_append h6.1 h7.1
  · exact mapped_append h8.1 (by rw [e]; exact h9.1)
  · exact mapped_append h10.1 (by rw [e]; exact h11.1)
  · exact hc.1

omit [Kraken.Labels] in
/-- A slot's 32 bytes are among the slots'. -/
theorem slot_inRange {i j : Nat} (hi : i < P.T) (hj : j < 32) :
    InRange P.base (slotBytes * P.T) (P.slot i + BitVec.ofNat 64 j) := by
  unfold InRange
  rw [show P.slot i + BitVec.ofNat 64 j - P.base = BitVec.ofNat 64 (slotBytes * i + j) by
    unfold Prm.slot slotAddr; rw [BitVec.ofNat_add]; bv_omega, BitVec.toNat_ofNat]
  unfold slotBytes
  have : 128 * i + j < 128 * P.T := by omega
  omega

omit [Kraken.Labels] in
/-- A slot does not wrap. -/
theorem slot_noWrap {i : Nat} (hnw : NoWrap P.base (slotBytes * P.T)) (hi : i < P.T) :
    NoWrap (P.slot i) 32 := by
  unfold NoWrap at hnw ⊢
  unfold Prm.slot slotAddr slotBytes at *
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

omit [Kraken.Labels] in
/-- A slot is apart from a range apart from the slots. -/
theorem slot_apart {i : Nat} (hnw : NoWrap P.base (slotBytes * P.T)) (hi : i < P.T) {b : BitVec 64}
    {n : Nat} (h : Apart b n P.base (slotBytes * P.T)) : Apart b n (P.slot i) 32 := by
  unfold NoWrap at hnw
  unfold Apart at h ⊢
  unfold Prm.slot slotAddr slotBytes at *
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- The runtime at `σ` in `d` from the entry `m0` (`RtAt`), the hole left alone since then (`HoleKept`). -/
def RtH (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (σ : RtState) (d : MachineData) : Prop :=
  ProverAsm.Bus.X64.RtAt rt σ0 m0 σ d ∧ HoleKept m0 d

end

/-! ## The regions every cut has -/

/-- A cut whose first regions are `rs0` and whose label region is `labsAt`. -/
def Std0 (c : Cut2) : Bool := c.rs.take 10 == rs0 && c.labels == labsAt

/-- The bases placed at the first cut: the view, the closures, the vectors' words, `WORKER_ID`,
the worker's slot. -/
def Bases (P : Prm) (c : Claim) (g : Nat → BitVec 64) : Prop :=
  g 20 = P.v ∧ g 21 = P.rc ∧ g 22 = P.mc ∧ g 23 = P.pv + 8#64 ∧ g 24 = P.ev + 8#64 ∧
    g 25 = P.cell ∧ g 26 = P.slot c.worker

/-- The regions every cut has, at the entry `m0`. -/
def regs0 [Kraken.Labels] (m0 : MachineData) (P : Prm) (c : Claim) : List (BitVec 64 × Nat) :=
  [(rspOf m0 - BitVec.ofNat 64 112, 120), (P.data, 16), (tabA, 16), (P.v, 24), (P.rc, 8), (P.mc, 16),
    (P.pv + 8#64, 16), (P.ev + 8#64, 16), (P.cell, 8), (P.slot c.worker, 32)]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {P : Prm} {c : Claim} {σ0 : RtState}
  {m0 : MachineData} {cu : Cut2} {Pf : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

set_option linter.deprecated false in
omit [Host] in
theorem rs_get (hc : Std0 cu = true) {i : Nat} (hi : i < 10) : cu.rs[i]? = rs0[i]? := by
  simp only [Std0, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1, List.getElem?_take, if_pos hi]

/-- The frame's base. -/
theorem base17 (hA : At2 k m0 112 (Out σ0 S m0) noH cu Pf g st (rtRel σ0.own)) :
    g 17 = rspOf m0 - BitVec.ofNat 64 112 := by
  rw [← hA.fixed.base]; bv_omega

/-- The table's base. -/
theorem base18 (hA : At2 k m0 112 (Out σ0 S m0) noH cu Pf g st (rtRel σ0.own)) (hc : Std0 cu = true) : g 18 = tabA := by
  have hl : cu.labels = labsAt := by simp only [Std0, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2
  have h2 := hA.m.labels tabLabel 2 (by show cu.S.labels.lookup _ = _; simp only [Cut2.S, init]; rw [hl]; rfl)
  rw [Env.base_eq (show (cu.envAt k g st.data).regions[2]? = some (g 18, 16) by
    show (cu.regions g)[2]? = _; rw [Cut.regions_get, rs_get hc (by decide)]; rfl)] at h2
  exact h2

omit [Host] in
/-- The regions every cut has, from their bases. -/
theorem regions_eq [Kraken.Labels] (hc : Std0 cu = true) (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 112)
    (h5 : g 5 = P.data) (h18 : g 18 = tabA) (hb : Bases P c g) {i : Nat} (hi : i < 10) :
    (cu.regions g)[i]? = (regs0 m0 P c)[i]? := by
  rw [Cut.regions_get, rs_get hc hi]
  obtain ⟨h20, h21, h22, h23, h24, h25, h26⟩ := hb
  match i, hi with
  | 0, _ => simp [rs0, regs0, h17]
  | 1, _ => simp [rs0, regs0, h5]
  | 2, _ => simp [rs0, regs0, h18]
  | 3, _ => simp [rs0, regs0, h20]
  | 4, _ => simp [rs0, regs0, h21]
  | 5, _ => simp [rs0, regs0, h22]
  | 6, _ => simp [rs0, regs0, h23]
  | 7, _ => simp [rs0, regs0, h24]
  | 8, _ => simp [rs0, regs0, h25]
  | 9, _ => simp [rs0, regs0, h26]

/-- **The regions every cut has.** -/
theorem region_get (hpre : Pre rt S P c σ0 m0) (hA : At2 k m0 112 (Out σ0 S m0) noH cu Pf g st (rtRel σ0.own))
    (hc : Std0 cu = true) (hb : Bases P c g) {d : MachineData} {i : Nat} (hi : i < 10) :
    (cu.envAt k g d).regions[i]? = (regs0 m0 P c)[i]? :=
  regions_eq hc (base17 hA) ((hA.fixed.regs .rdi).trans hpre.1) (base18 hA hc) hb hi

/-- **The regions every cut has**: the frame, or bytes the function reads. -/
theorem regs0_cases (hpre : Pre rt S P c σ0 m0) {i : Nat} (hi : i < 10) {b : BitVec 64} {n : Nat}
    (h : (regs0 m0 P c)[i]? = some (b, n)) :
    (i = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 112 ∧ n = 120) ∨
      (0 < i ∧ NoWrap b n ∧ ∀ j < n, Mine σ0 S m0 (b + BitVec.ofNat 64 j)) := by
  obtain ⟨-, -, -, -, -, hcw, hinv, -, -, -, -, -, -, hwk, -⟩ := id hpre
  have henv := inv_env hinv
  have hmap := inv_mapped hinv hcw
  obtain ⟨hnwB, hsl⟩ := inv_slots hinv
  obtain ⟨htb, -, htnw, -⟩ := inv_tab hinv
  have hJenv : ∀ r ∈ envRegions P.data P.v P.rc P.mc P.pv P.ev P.cell, True ∧ NoWrap r.1 r.2 ∧
      ∀ j < r.2, Mine σ0 S m0 (r.1 + BitVec.ofNat 64 j) := fun r hr =>
    ⟨trivial, (henv r hr).1, fun j hj => mine_of hpre (.inl ⟨r, hr, inRange_self (by
        have := (henv r hr).1; unfold NoWrap at this; omega) hj⟩) (hmap r hr j hj)⟩
  match i, hi with
  | 0, _ =>
    simp only [regs0, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  | 1, _ =>
    simp only [regs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, h1, h2⟩ := hJenv (P.data, 16) (by simp [envRegions])
    exact .inr ⟨by decide, h1, h2⟩
  | 2, _ =>
    simp only [regs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine .inr ⟨by decide, htnw, fun j hj => mine_of hpre (.inr (.inr (.inl (inRange_self (by decide) hj)))) ?_⟩
    rw [htb j (by simp [ProverAsm.Whir.X64.FoldRows.shuffleA]; omega)]; rfl
  | 3, _ =>
    simp only [regs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, h1, h2⟩ := hJenv (P.v, 24) (by simp [envRegions])
    exact .inr ⟨by decide, h1, h2⟩
  | 4, _ =>
    simp only [regs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, h1, h2⟩ := hJenv (P.rc, 8) (by simp [envRegions])
    exact .inr ⟨by decide, h1, h2⟩
  | 5, _ =>
    simp only [regs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, h1, h2⟩ := hJenv (P.mc, 16) (by simp [envRegions])
    exact .inr ⟨by decide, h1, h2⟩
  | 6, _ =>
    simp only [regs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, h1, h2⟩ := hJenv (P.pv + 8#64, 16) (by simp [envRegions])
    exact .inr ⟨by decide, h1, h2⟩
  | 7, _ =>
    simp only [regs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, h1, h2⟩ := hJenv (P.ev + 8#64, 16) (by simp [envRegions])
    exact .inr ⟨by decide, h1, h2⟩
  | 8, _ =>
    simp only [regs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, h1, h2⟩ := hJenv (P.cell, 8) (by simp [envRegions])
    exact .inr ⟨by decide, h1, h2⟩
  | 9, _ =>
    simp only [regs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨by decide, slot_noWrap hnwB hwk, fun j hj => mine_of hpre
      (.inr (.inr (.inr (.inl (slot_inRange hwk hj))))) ((hsl _ hwk).2 j hj)⟩

/-! ## Dirty ranges and the memory a cut keeps -/

/-- Ranges on the frame or on the slot. -/
def OnFS (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => (q.1 == 0 && decide (q.2.2 ≤ 120)) || (q.1 == 9 && decide (q.2.2 ≤ 32))

/-- Ranges on the frame. -/
def OnF (lim : List (Nat × Nat × Nat)) : Bool := lim.all fun q => q.1 == 0 && decide (q.2.2 ≤ 120)

/-- **A byte of ranges on the frame or the slot**: a frame byte or a slot byte. -/
theorem onFS_cases (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S) (hA : At2 k m0 112 (Out σ0 S m0) noH cu Pf g st (rtRel σ0.own))
    (hc : Std0 cu = true) (hb : Bases P c g) {d : MachineData} {lim : List (Nat × Nat × Nat)}
    (hl : OnFS lim = true) {a : BitVec 64} (h : InLim (cu.envAt k g d) lim a) :
    ((rspOf m0).toNat - 112 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8) ∨
      ∃ j < 32, a = P.slot c.worker + BitVec.ofNat 64 j := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨q, hq, b, sz, hbq, h1, h2⟩ := h
  simp only [OnFS, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hl
  rcases hl q hq with ⟨hq0, hqs⟩ | ⟨hq9, hqs⟩
  · rw [hq0, region_get hpre hA hc hb (by decide)] at hbq
    simp only [regs0, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
    obtain ⟨rfl, rfl⟩ := hbq
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)] at h1 h2
    exact .inl ⟨by omega, by omega⟩
  · rw [hq9, region_get hpre hA hc hb (by decide)] at hbq
    simp only [regs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hbq
    obtain ⟨rfl, rfl⟩ := hbq
    exact .inr (addr_of_range (by omega) (by omega))

/-- **A byte the function reads, not the slot's, is as at the entry.** -/
theorem mine_kept (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S)
    (hA : At2 k m0 112 (Out σ0 S m0) noH cu Pf g st (rtRel σ0.own)) (hc : Std0 cu = true) (hb : Bases P c g)
    (hd : OnFS cu.dirty = true) {a : BitVec 64} (ha : Mine σ0 S m0 a)
    (hs : ∀ j < 32, a ≠ P.slot c.worker + BitVec.ofNat 64 j) : st.data.dmem.get? a = m0.dmem.get? a := by
  refine hA.frame a fun h => ?_
  rcases h with h | h | h | h
  · rcases onFS_cases hpre hS hA hc hb hd h with ⟨h1, h2⟩ | ⟨j, hj, rfl⟩
    · exact ha.2.2 (frame_stack hpre hS h1 h2)
    · exact hs j hj rfl
  · exact h
  · exact ha.not_out hpre h
  · exact ha.not_unm h

/-- **A byte the function reads is as at the entry** at a cut whose dirty ranges are the frame's. -/
theorem mine_kept_f (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S)
    (hA : At2 k m0 112 (Out σ0 S m0) noH cu Pf g st (rtRel σ0.own)) (hc : Std0 cu = true) (hb : Bases P c g)
    (hd : OnF cu.dirty = true) {a : BitVec 64} (ha : Mine σ0 S m0 a) :
    st.data.dmem.get? a = m0.dmem.get? a := by
  refine hA.frame a fun h => ?_
  rcases h with h | h | h | h
  · have hd' : OnFS cu.dirty = true := by
      simp only [OnF, OnFS, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hd ⊢
      exact fun q hq => .inl (hd q hq)
    obtain ⟨q, hq, b, sz, hbq, h1, h2⟩ := h
    simp only [OnF, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
    obtain ⟨hq0, hqs⟩ := hd q hq
    obtain ⟨hS0, hS1⟩ := stack_facts hpre
    rw [hq0, region_get hpre hA hc hb (by decide)] at hbq
    simp only [regs0, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
    obtain ⟨rfl, rfl⟩ := hbq
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)] at h1 h2
    exact ha.2.2 (frame_stack hpre hS (by omega) (by omega))
  · exact h
  · exact ha.not_out hpre h
  · exact ha.not_unm h

/-- A byte of ranges on the frame or the slot was data memory at the entry and not the runtime's. -/
theorem wr_of_lim (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S)
    (hA : At2 k m0 112 (Out σ0 S m0) noH cu Pf g st (rtRel σ0.own)) (hc : Std0 cu = true) (hb : Bases P c g)
    {d : MachineData} {lim : List (Nat × Nat × Nat)} (hl : OnFS lim = true) {a : BitVec 64}
    (h : InLim (cu.envAt k g d) lim a) : (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  rcases onFS_cases hpre hS hA hc hb hl h with ⟨h1, h2⟩ | ⟨j, hj, rfl⟩
  · obtain ⟨h1, h2, -⟩ := frame_ok hpre hS h1 h2
    exact ⟨h1, h2⟩
  · have := (regs0_cases (i := 9) hpre (by decide) rfl).resolve_left (by omega)
    obtain ⟨-, -, hm⟩ := this
    exact ⟨(hm j hj).1, (hm j hj).2.1⟩

open ProverAsm.Bus.X64 (RtAt) in
/-- **The runtime across a leaf** that writes the frame and the slot only. -/
theorem rtAt_lim (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S)
    (hA : At2 k m0 112 (Out σ0 S m0) noH cu Pf g st (rtRel σ0.own)) (hc : Std0 cu = true) (hb : Bases P c g)
    {Sy : SState} {st' : MachineState} (hm : Match (cu.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : OnFS lim = true)
    {σ : RtState} (hrt : RtH rt σ0 m0 σ st.data) : RtH rt σ0 m0 σ st'.data :=
  ⟨hrt.1.frame (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) (fun _ ha ho => by
    obtain ⟨h1, h2⟩ := wr_of_lim hpre hS hA hc hb hl ha
    rcases hrt.1.2.2 _ ho with h | h
    · exact h2 h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at h1; cases h1)
    fun l hl' i hi ha => by
      rcases onFS_cases hpre hS hA hc hb hl ha with ⟨h1, h2⟩ | ⟨j, hj, he⟩
      · exact got_apart hpre (.inr (frame_stack hpre hS h1 h2)) hl' hi rfl
      · exact got_apart hpre (.inl (.inr (.inr (.inr (.inl
          (by rw [he]; exact slot_inRange hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hj)))))) hl' hi rfl,
    fun p hp hn => by
      rw [hm.sameOutside_within hA.wf hw p fun ha => by
        have h1 := (wr_of_lim hpre hS hA hc hb hl ha).1
        rw [Option.isNone_iff_eq_none.mp hn] at h1
        cases h1]
      exact hrt.2 p hp hn⟩

/-- The direction flag after a leaf: the cut's. -/
theorem df_leaf {Sy : SState} {st' : MachineState} (hm : Match (cu.envAt k g st.data) Sy st'.data) :
    st'.data.df = st.data.df :=
  hm.df

/-! ## Loads -/

omit [Host] in
/-- **A word a walk loads** from a region at its address. -/
theorem load_word {env : Env} {r off : Nat} {b : BitVec 64} {n v : Nat}
    (hb : env.regions[r]? = some (b, n)) (h : WordAt env.mem0 (b + BitVec.ofNat 64 off) 8 v) :
    env.load r off 8 = BitVec.ofNat 64 v :=
  ProverAsm.Whir.X64.FoldRows.load_usize hb (usizeAt_of_wordAt h)

/-- **A word of the bytes the function reads** at a cut, as at the entry. -/
theorem word_kept (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S)
    (hA : At2 k m0 112 (Out σ0 S m0) noH cu Pf g st (rtRel σ0.own)) (hc : Std0 cu = true) (hb : Bases P c g)
    (hd : OnFS cu.dirty = true) {a : BitVec 64} {v : Nat} (h : WordAt m0.dmem a 8 v)
    (hm : ∀ j < 8, Mine σ0 S m0 (a + BitVec.ofNat 64 j))
    (hs : ∀ j < 8, ∀ i < 32, a + BitVec.ofNat 64 j ≠ P.slot c.worker + BitVec.ofNat 64 i) :
    WordAt st.data.dmem a 8 v :=
  WordAt.of_agree h fun j hj => mine_kept hpre hS hA hc hb hd (hm j hj) (hs j hj)

/-- A word of the bytes the function reads at a cut whose dirty ranges are the frame's. -/
theorem word_kept_f (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S)
    (hA : At2 k m0 112 (Out σ0 S m0) noH cu Pf g st (rtRel σ0.own)) (hc : Std0 cu = true) (hb : Bases P c g)
    (hd : OnF cu.dirty = true) {a : BitVec 64} {v : Nat} (h : WordAt m0.dmem a 8 v)
    (hm : ∀ j < 8, Mine σ0 S m0 (a + BitVec.ofNat 64 j)) : WordAt st.data.dmem a 8 v :=
  WordAt.of_agree h fun j hj => mine_kept_f hpre hS hA hc hb hd (hm j hj)

/-! ## Regions apart -/

omit [Host] in
theorem apart_symm {b b' : BitVec 64} {n n' : Nat} (h : Apart b n b' n') : Apart b' n' b n := by
  unfold Apart at h ⊢; omega

/-- **Bytes the function reads are apart from the frame.** -/
theorem apart_frame (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S) {b : BitVec 64} {n : Nat} (hn : 0 < n)
    (hm : ∀ j < n, Mine σ0 S m0 (b + BitVec.ofNat 64 j)) :
    Apart b n (rspOf m0 - BitVec.ofNat 64 112) 120 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn (by decide) hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)] at h3 h4
  exact (hm i hi).2.2 (frame_stack hpre hS (by omega) (by omega))

/-- **The environment's ranges are apart from the worker's slot.** -/
theorem env_slot (hpre : Pre rt S P c σ0 m0) {r : BitVec 64 × Nat}
    (hr : r ∈ envRegions P.data P.v P.rc P.mc P.pv P.ev P.cell) :
    Apart r.1 r.2 (P.slot c.worker) 32 :=
  slot_apart (inv_slots hpre.2.2.2.2.2.2.1).1 hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ((inv_env hpre.2.2.2.2.2.2.1) r hr).2

/-- The table is apart from the worker's slot. -/
theorem tab_slot (hpre : Pre rt S P c σ0 m0) : Apart tabA 16 (P.slot c.worker) 32 :=
  slot_apart (inv_slots hpre.2.2.2.2.2.2.1).1 hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (inv_tab hpre.2.2.2.2.2.2.1).2.2.2

/-- **The regions every cut has, pairwise apart** but for two read-only ones (`1` to `8`). -/
theorem regs0_apart (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S) {r r2 : Nat} (hr : r < 10) (hr2 : r2 < 10)
    (hne : r ≠ r2) (hro : r ∉ ro0 ∨ r2 ∉ ro0) {b b2 : BitVec 64} {n n2 : Nat}
    (hb : (regs0 m0 P c)[r]? = some (b, n)) (hb2 : (regs0 m0 P c)[r2]? = some (b2, n2)) :
    Apart b n b2 n2 := by
  have hpos : ∀ {i : Nat} {x : BitVec 64} {m : Nat}, i < 10 → (regs0 m0 P c)[i]? = some (x, m) → 0 < m :=
    fun {i x m} hi h => by
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ =>
        simp [regs0] at h; omega
  have fr : ∀ {i : Nat} {x : BitVec 64} {m : Nat}, i < 10 → 0 < i → (regs0 m0 P c)[i]? = some (x, m) →
      Apart x m (rspOf m0 - BitVec.ofNat 64 112) 120 := fun {i x m} hi h0 h => by
    rcases regs0_cases hpre hi h with ⟨rfl, -⟩ | ⟨-, -, hm⟩
    · omega
    · exact apart_frame hpre hS (hpos hi h) hm
  have sl : ∀ {i : Nat} {x : BitVec 64} {m : Nat}, i < 9 → 0 < i → (regs0 m0 P c)[i]? = some (x, m) →
      Apart x m (P.slot c.worker) 32 := fun {i x m} hi h0 h => by
    match i, hi with
    | 1, _ => simp [regs0] at h; obtain ⟨rfl, rfl⟩ := h; exact env_slot hpre (r := (P.data, 16)) (by simp [envRegions])
    | 2, _ => simp [regs0] at h; obtain ⟨rfl, rfl⟩ := h; exact tab_slot hpre
    | 3, _ => simp [regs0] at h; obtain ⟨rfl, rfl⟩ := h; exact env_slot hpre (r := (P.v, 24)) (by simp [envRegions])
    | 4, _ => simp [regs0] at h; obtain ⟨rfl, rfl⟩ := h; exact env_slot hpre (r := (P.rc, 8)) (by simp [envRegions])
    | 5, _ => simp [regs0] at h; obtain ⟨rfl, rfl⟩ := h; exact env_slot hpre (r := (P.mc, 16)) (by simp [envRegions])
    | 6, _ => simp [regs0] at h; obtain ⟨rfl, rfl⟩ := h; exact env_slot hpre (r := (P.pv + 8#64, 16)) (by simp [envRegions])
    | 7, _ => simp [regs0] at h; obtain ⟨rfl, rfl⟩ := h; exact env_slot hpre (r := (P.ev + 8#64, 16)) (by simp [envRegions])
    | 8, _ => simp [regs0] at h; obtain ⟨rfl, rfl⟩ := h; exact env_slot hpre (r := (P.cell, 8)) (by simp [envRegions])
  have e0 : ∀ {x : BitVec 64} {m : Nat}, (regs0 m0 P c)[0]? = some (x, m) →
      x = rspOf m0 - BitVec.ofNat 64 112 ∧ m = 120 := fun h => by
    simp [regs0] at h; exact ⟨h.1.symm, h.2.symm⟩
  have e9 : ∀ {x : BitVec 64} {m : Nat}, (regs0 m0 P c)[9]? = some (x, m) →
      x = P.slot c.worker ∧ m = 32 := fun h => by
    simp [regs0] at h; exact ⟨h.1.symm, h.2.symm⟩
  have hro' : r = 0 ∨ r = 9 ∨ r2 = 0 ∨ r2 = 9 := by
    simp only [ro0, List.mem_cons, List.not_mem_nil, or_false] at hro; omega
  rcases hro' with rfl | rfl | rfl | rfl
  · obtain ⟨rfl, rfl⟩ := e0 hb; exact apart_symm (fr hr2 (by omega) hb2)
  · obtain ⟨rfl, rfl⟩ := e9 hb
    rcases Nat.lt_or_ge r2 9 with h9 | h9
    · rcases Nat.eq_zero_or_pos r2 with rfl | h0
      · obtain ⟨rfl, rfl⟩ := e0 hb2; exact (fr (i := 9) (by decide) (by decide) hb)
      · exact apart_symm (sl h9 h0 hb2)
    · omega
  · obtain ⟨rfl, rfl⟩ := e0 hb2; exact fr hr (by omega) hb
  · obtain ⟨rfl, rfl⟩ := e9 hb2
    rcases Nat.lt_or_ge r 9 with h9 | h9
    · rcases Nat.eq_zero_or_pos r with rfl | h0
      · obtain ⟨rfl, rfl⟩ := e0 hb; exact apart_symm (fr (i := 9) (by decide) (by decide) hb2)
      · exact sl h9 h0 hb
    · omega

/-! ## The environment's words -/

/-- Memory as at the entry on the bytes the function reads but the slot's. -/
def KeptR (σ0 : RtState) (S : Nat) (m0 : MachineData) (P : Prm) (c : Claim) (d : DataMem) : Prop :=
  ∀ a, Mine σ0 S m0 a → (∀ j < 32, a ≠ P.slot c.worker + BitVec.ofNat 64 j) → d.get? a = m0.dmem.get? a

theorem keptR (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S)
    (hA : At2 k m0 112 (Out σ0 S m0) noH cu Pf g st (rtRel σ0.own)) (hc : Std0 cu = true) (hb : Bases P c g)
    (hd : OnFS cu.dirty = true) : KeptR σ0 S m0 P c st.data.dmem :=
  fun _ ha hs => mine_kept hpre hS hA hc hb hd ha hs

omit [Host] in
theorem ne_of_apart {b b2 : BitVec 64} {n n2 : Nat} (hap : Apart b n b2 n2) (hnw : NoWrap b n)
    (hnw2 : NoWrap b2 n2) {i j : Nat} (hi : i < n) (hj : j < n2) :
    b + BitVec.ofNat 64 i ≠ b2 + BitVec.ofNat 64 j := fun h => by
  have := congrArg BitVec.toNat h
  unfold NoWrap at hnw hnw2
  unfold Apart at hap
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
  omega

/-- **A word of the environment, the table or `WORKER_ID`** as a walk loads it. -/
theorem region_word (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S) {cu : Cut2} {g : Nat → BitVec 64} {d : MachineData}
    (hc : Std0 cu = true) (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 112) (h5 : g 5 = P.data)
    (h18 : g 18 = tabA) (hb : Bases P c g) (hd : KeptR σ0 S m0 P c d.dmem) {i : Nat} (hi0 : 0 < i)
    (hi : i < 9) {b : BitVec 64} {n off v : Nat} (hbi : (regs0 m0 P c)[i]? = some (b, n))
    (hoff : off + 8 ≤ n) (hw : WordAt m0.dmem (b + BitVec.ofNat 64 off) 8 v) :
    (cu.envAt k g d).load i off 8 = BitVec.ofNat 64 v := by
  have hr : (cu.envAt k g d).regions[i]? = some (b, n) := by
    show (cu.regions g)[i]? = _; rw [regions_eq hc h17 h5 h18 hb (by omega), hbi]
  obtain ⟨-, hnw, hm⟩ := (regs0_cases hpre (by omega) hbi).resolve_left (by omega)
  have hsl := regs0_apart hpre hS (r := i) (r2 := 9) (by omega) (by decide) (by omega)
    (by simp only [ro0, List.mem_cons, List.not_mem_nil, or_false]; omega) hbi rfl
  have hnw9 := (regs0_cases (i := 9) hpre (by decide) rfl).resolve_left (by omega) |>.2.1
  refine load_word hr (WordAt.of_agree hw fun j hj => ?_)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hd _ (hm _ (by omega)) fun j' hj' => ne_of_apart hsl hnw hnw9 (by omega) hj'

/-- **The environment's pointers** as `alEnv` names them. -/
theorem alEnv_ok (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S) {cu : Cut2} {g : Nat → BitVec 64} {d : MachineData}
    (hc : Std0 cu = true) (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 112) (h5 : g 5 = P.data)
    (h18 : g 18 = tabA) (hb : Bases P c g) (hd : KeptR σ0 S m0 P c d.dmem) :
    ∀ q ∈ alEnv, q.1.eval (cu.envAt k g d) = (cu.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨h0, h1, -, -, -, h5w, h6, h7, -⟩ := hpre.2.2.2.2.2.2.1
  have hbase : ∀ {i : Nat} {b : BitVec 64} {n : Nat}, i < 10 → (regs0 m0 P c)[i]? = some (b, n) →
      (cu.envAt k g d).base i = b := fun {i b n} hi h =>
    Env.base_eq (n := n) (show (cu.regions g)[i]? = _ by rw [regions_eq hc h17 h5 h18 hb hi, h])
  have ofNat_toNat : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x => by simp
  intro q hq
  simp only [alEnv, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> show (cu.envAt k g d).load _ _ 8 = _
  · rw [region_word hpre hS hc h17 h5 h18 hb hd (i := 1) (off := 0) (by decide) (by decide) rfl (by decide)
      (by simpa using h0), hbase (i := 3) (by decide) rfl, ofNat_toNat]; show _ = _ + BitVec.ofInt 64 0; simp
  · rw [region_word hpre hS hc h17 h5 h18 hb hd (i := 1) (off := 8) (by decide) (by decide) rfl (by decide) h1,
      hbase (i := 4) (by decide) rfl, ofNat_toNat]; show _ = _ + BitVec.ofInt 64 0; simp
  · rw [region_word hpre hS hc h17 h5 h18 hb hd (i := 4) (off := 0) (by decide) (by decide) rfl (by decide)
      (by simpa using h5w), hbase (i := 5) (by decide) rfl, ofNat_toNat]; show _ = _ + BitVec.ofInt 64 0; simp
  · rw [region_word hpre hS hc h17 h5 h18 hb hd (i := 5) (off := 0) (by decide) (by decide) rfl (by decide)
      (by simpa using h6), hbase (i := 6) (by decide) rfl, ofNat_toNat]
    show _ = _ + BitVec.ofInt 64 (-8); bv_omega
  · rw [region_word hpre hS hc h17 h5 h18 hb hd (i := 5) (off := 8) (by decide) (by decide) rfl (by decide) h7,
      hbase (i := 7) (by decide) rfl, ofNat_toNat]
    show _ = _ + BitVec.ofInt 64 (-8); bv_omega

end

end

end ProverAsm.Whir.X64.RecDrain
