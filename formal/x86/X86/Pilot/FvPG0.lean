module

public import X86.Pilot.FvPG0Kit

/-!
# `leanvm_fv_prove`'s guest: the header (0 to 49, 157 or the error)

**`g0Ok`**: `entry` to `Reader::fill`'s return, then `w29`: fewer than twelve bytes is the model's `None` (the error
at 1102, `g0_none`); else the header's words in the frame, the instructions' vector empty (`hdCut`), to 157 with no
instruction (`IH0`), else to 49 (`IOp 0`).
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn X86.Pilot.FvPOut X86.Pilot.FvPG0Walks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

/-- `w29`'s writes: the frame's `[32, 504)`. -/
theorem hs29 (hpre : Pre K Kn M m) {st st3 : MachineState} (hk : Kept m.dmem st.data.dmem) {ret : BitVec 64}
    {S : SState} (hm3 : Match (E m st.data ret) S st3.data) (ww : writesWithin S [(0, 48, 520)] = true) :
    SameOutside st.data.dmem st3.data.dmem (InRange (fa m 32) 472) := by
  have h := hm3.sameOutside_range (E_wf hpre hk ret) ww (r := 0) (sz := 19680) (lo := 48) (hi := 520) rfl
    ((reg0 hpre hk).2.mono (by decide)) (by decide)
  rw [show G m - 16#64 + BitVec.ofNat 64 48 = fa m 32 from fa_ptr m 32] at h
  exact h

/-- **The header's cut facts** at 157 and 49. -/
theorem hdCut (hpre : Pre K Kn M m) {st : MachineState} (hA : A29 k K m st) (h12 : 12 ≤ gN m) {ret : BitVec 64}
    {S : SState} (hS : hdOk S = true) {st3 : MachineState} (hm3 : Match (E m st.data ret) S st3.data) :
    Body K m st3 ∧ RdAt m st3.data.dmem ((guestOf m).drop 12) ∧ HdAt m st3.data.dmem (hdW (guestOf m)) ∧
      OpsAt st3.data.dmem (fa m 480) [] ∧ word st3.data.dmem (fa m 480) = 0 ∧
      word st3.data.dmem (fa m 488) = BitVec.ofNat 64 8 ∧
      (E m st.data ret).load 0 1940 4 = BitVec.ofNat 64 ((hdW (guestOf m)).getD 1 0) := by
  obtain ⟨sp, rg, ww, l48, l64, l104, l120, l128, l272, l280, l496, l504, l512⟩ := hd_facts hS
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  have hkn := hpre.kN
  unfold frame at hkl
  have hwf := E_wf hpre hA.kept ret
  have hg : 12 ≤ (guestOf m).length := by rw [guest_len]; exact h12
  have hk3 : Kept st.data.dmem st3.data.dmem := hm3.kept hwf
  have hs3 := hs29 hpre hA.kept hm3 ww
  have hsp3 : rspOf st3.data = G m := (hm3.regs .rsp _ sp).trans ((E_base _ _ _ 16).trans (by bv_omega))
  have hb0 : (E m st.data ret).regions[0]? = some (G m - 16#64, 19680) := rfl
  have hw3 : ∀ o, o + 8 ≤ 19680 → word st3.data.dmem (G m - 16#64 + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 o 8).eval (E m st.data ret) := fun o ho => Sym.Match.word hm3 hwf (by rw [rg]; rfl) hb0 ho
  have hb : ∀ j < 3, ∀ t < 4, st.data.dmem.get? (fa m (1920 + 4 * j + t)) = some ((guestOf m).getD (4 * j + t) 0) :=
    fun j hj t ht => by
      have := hA.out h12 j hj t ht
      rwa [FvPNode.fa_add, ← Nat.add_assoc] at this
  have hu : ∀ j < 3, (E m st.data ret).load 0 (1920 + 4 * j + 16) 4 =
      BitVec.ofNat 64 ((hdW (guestOf m)).getD j 0) := fun j hj => by
    rw [u32_load (o := 1920 + 4 * j) (f := fun t => (guestOf m).getD (4 * j + t) 0) fun i hi => hb j hj i hi,
      hd_get hg hj]
  have hN4 : ∀ o j, o + 4 ≤ 19680 → loadSym S.mem 0 o 4 = .load 0 (1920 + 4 * j + 16) 4 → j < 3 →
      wordN st3.data.dmem (G m - 16#64 + BitVec.ofNat 64 o) 4 = BitVec.ofNat 64 ((hdW (guestOf m)).getD j 0) := by
    intro o j ho hl hj
    obtain ⟨h1, -⟩ := Match.loadSym hm3 hwf hb0 (o := o) (n := 4) ho (by decide)
    unfold wordN
    rw [h1, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, hl]
    exact hu j hj
  have w480 : word st3.data.dmem (fa m 480) = 0 := by rw [fa_r, hw3 _ (by decide), l496]; rfl
  have w488 : word st3.data.dmem (fa m 488) = BitVec.ofNat 64 8 := by rw [fa_r, hw3 _ (by decide), l504]; rfl
  have w496 : word st3.data.dmem (fa m 496) = 0 := by rw [fa_r, hw3 _ (by decide), l512]; rfl
  have hrd := hA.rd h12
  have hc0 : capAt st3.data.dmem (fa m 480) = 0 := by unfold capAt; rw [w480]; rfl
  have hl0 : lenAt st3.data.dmem (fa m 480) = 0 := by unfold lenAt; rw [FvPNode.fa_add, w496]; rfl
  refine ⟨body29 hpre hA hs3 hsp3 hm3.df hk3, ⟨hrd.ws.keep hs3 fun p hp j hj h => ?_, hrd.le, hrd.sfx⟩,
    ⟨fun p hp => ?_, by rw [fa_r]; exact hN4 128 0 (by decide) l128 (by decide),
      by rw [fa_r]; exact hN4 120 2 (by decide) l120 (by decide)⟩,
    ⟨⟨by rw [hl0, hc0]; exact Nat.le_refl 0, by rw [hc0]; decide, fun h => absurd hc0 h⟩, hl0,
      fun j h => absurd h (Nat.not_lt_zero _), fun h => absurd hc0 h⟩,
    w480, w488, hu 1 (by decide)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    have f32 := FvPNode.fa_nat hpre (o := 32) (by omega)
    have hp' : 10608 ≤ p.1 ∧ p.1 ≤ 10616 := by
      rcases hp with rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    rw [← add_ofNat_add, inRange_iff (by rw [f32]; omega), f32, toNat_add_ofNat _ _ (by rw [n5]; omega), n5] at h
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · show word st3.data.dmem (fa m 32) = _
      rw [fa_r, hw3 _ (by decide), l48]; exact hu 1 (by decide)
    · show word st3.data.dmem (fa m 48) = _
      rw [fa_r, hw3 _ (by decide), l64]; exact (E_load hpre hA.kept _ (o := 48) (by decide)).trans hA.w48
    · show word st3.data.dmem (fa m 88) = _
      rw [fa_r, hw3 _ (by decide), l104]; exact hA.r15
    · show word st3.data.dmem (fa m 256) = _
      rw [fa_r, hw3 _ (by decide), l272]; exact hA.rbx
    · show word st3.data.dmem (fa m 264) = _
      rw [fa_r, hw3 _ (by decide), l280]; exact hA.r14

/-- **The header** (0 to 49, 157 or the error). -/
theorem g0Ok : G0Ok M k K Kn Kc := by
  intro hp hc m hpre
  refine entry hp hc hpre fun st hA => ?_
  have hwf := E_wf hpre hA.kept (Host.addrOf (k + 29)).toBitVec
  have hm := E_match hA.rsp (Host.addrOf (k + 29)).toBitVec
  ok_split f29 with a0 sp0 m0 ww0 h1 h2 bp r12 r13
  have hal := hA.al
  -- AL from `fill`: zero exactly when fewer than twelve bytes are there.
  have hz : (low .W8 (reg st.data .rax) == 0) = true ↔ gN m < 12 := by
    rw [hal]
    by_cases h : 3 ≤ gN m / 4
    · simp only [h, ite_true]
      exact ⟨fun e => absurd e (by decide), fun e => by omega⟩
    · simp only [h, ite_false]
      exact ⟨fun _ => by omega, fun _ => rfl⟩
  refine walk_then hp w29 hwf (by walk_ret) hA.pc hm
    ⟨fun st3 hh => ?_, fun st3 hh => ?_, fun st3 hh => ?_, trivial⟩
  · -- `fill` failed: the error.
    obtain ⟨hm3, hc3, hpc3⟩ := hh
    have h0 := hc3.1
    dsimp only at h0
    rw [alZ] at h0
    have hlt := hz.mp h0
    refine .done _ (.inr (.inr ⟨hpc3, body29 hpre hA (hs29 hpre hA.kept hm3 ww0)
      ((hm3.regs .rsp _ sp0).trans ((E_base _ _ _ 16).trans (by bv_omega))) hm3.df (hm3.kept hwf),
      FvPHd.ans_guest (g0_none (by rw [guest_len]; exact hlt)), hm3.regs .rax _ a0⟩))
  · -- No instruction: 157.
    obtain ⟨hm3, hc3, hpc3⟩ := hh
    have h0 := hc3.1
    have h1' := hc3.2.1
    dsimp only at h0 h1'
    rw [alZ] at h1'
    have h12 : 12 ≤ gN m := Nat.le_of_not_lt fun h => by
      have e := hz.mpr h
      rw [show (low .W8 (reg st.data .rax) == 0) = false from h1'] at e
      exact absurd e (by decide)
    obtain ⟨hbd, hrd, hhd, hops, w480, -, l1940⟩ := hdCut hpre hA h12 h1 hm3
    rw [cntZ, l1940, beq_iff_eq] at h0
    have hn0 : (hdW (guestOf m)).getD 1 0 = 0 := by
      have := congrArg BitVec.toNat h0
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (hd_lt 1) (by decide))] at this
    have hg : 12 ≤ (guestOf m).length := by rw [guest_len]; exact h12
    refine .done _ (.inr (.inl ⟨hpc3, hbd, ⟨_, _, opsAll0_run hg hn0, hrd, hhd, hops⟩, ?_⟩))
    show Own K m st3.data (optF _ _)
    rw [w480]
    exact Own.nil K m st3.data
  · -- Instructions: 49.
    obtain ⟨hm3, hc3, hpc3⟩ := hh
    have h0 := hc3.1
    have h1' := hc3.2.1
    dsimp only at h0 h1'
    rw [alZ] at h1'
    have h12 : 12 ≤ gN m := Nat.le_of_not_lt fun h => by
      have e := hz.mpr h
      rw [show (low .W8 (reg st.data .rax) == 0) = false from h1'] at e
      exact absurd e (by decide)
    obtain ⟨hbd, hrd, hhd, hops, w480, w488, l1940⟩ := hdCut hpre hA h12 h2 hm3
    rw [cntZ, l1940] at h0
    have hn0 : (hdW (guestOf m)).getD 1 0 ≠ 0 := fun e => by rw [e] at h0; exact absurd h0 (by decide)
    have hg : 12 ≤ (guestOf m).length := by rw [guest_len]; exact h12
    refine .done _ (.inl ⟨hpc3, hbd, ⟨by rw [nOp_eq h12]; omega, ⟨_, _, ops0_run hg, hrd, hhd, hops⟩,
      (hm3.regs .rbp _ bp).trans w488.symm, hm3.regs .r12 _ r12, hm3.regs .r13 _ r13, ?_⟩⟩)
    show Own K m st3.data (optF _ _)
    rw [w480]
    exact Own.nil K m st3.data

/-- The guest's steps but 0's and 512's. -/
structure GLeft (M : Ms) (k K Kn Kc : Nat) : Prop where
  op : GOpOk M k K Kn Kc
  h0 : GH0Ok M k K Kn Kc
  hint : GHintOk M k K Kn Kc

/-- The guest's steps but 512's, with 0's proved. -/
theorem gLeft (h : GLeft M k K Kn Kc) : FvPHd.GLeft M k K Kn Kc := ⟨g0Ok, h.op, h.h0, h.hint⟩

end

end

end X86.Pilot.FvPG
