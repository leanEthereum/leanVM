module

public import X86.Pilot.FvPGKit
public import X86.Pilot.FvPGH0Walks

/-!
# `leanvm_fv_prove`'s guest: the hints' vector (157 to 169 or 512)

**`gh0Ok`**: `w157` writes the vector `(0, 8, 0)` at 6384 (and 8 at 24 before the loop); the instructions' vector,
the reader and the header kept (`h0Leaf`); `Drop4` of no element at 8 pending before the instructions' buffer's
`free` (`d4_empty`, `own_h0`). With no hint record (the header's `u32` at 104 zero, `cnt104`) the records are all
read (`IHd`), else the loop's head (`IHint 0`).
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPGH0Walks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

/-- The hint count's test. -/
theorem cnt104 [Labels] (env : Sym.Env) {n : Nat} (h : env.load 0 120 4 = BitVec.ofNat 64 n) (hn : n < 2 ^ 32) :
    (SBool.cmp .eq .W32 (.load 0 120 4) (.lit 0)).eval env = decide (n = 0) := by
  simp only [SBool.eval, Sym.eval, h, CmpOp.apply]
  by_cases hz : n = 0
  · subst hz; rfl
  · rw [decide_eq_false hz, beq_eq_false_iff_ne]
    intro e
    have := congrArg BitVec.toNat e
    simp [low, Width.bits, Nat.mod_eq_of_lt hn] at this
    exact hz this

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

omit [XHost] in
/-- The empty hints' vector `(0, 8, 0)`. -/
theorem hints_nil {d : DataMem} {v : BitVec 64} (h0 : word d v = 0) (h8 : word d (v + BitVec.ofNat 64 8) = 8#64)
    (h16 : word d (v + BitVec.ofNat 64 16) = 0) : FvPCuts.HintsAt d v [] := by
  have hc : capAt d v = 0 := by unfold capAt; rw [h0]; rfl
  have hl : lenAt d v = 0 := by unfold lenAt; rw [h16]; rfl
  refine ⟨⟨by rw [hl, hc]; exact Nat.le_refl 0, by rw [hc]; decide, fun h => absurd hc h⟩, hl,
    fun g h => absurd h (Nat.not_lt_zero _), fun i h => absurd h (Nat.not_lt_zero _), fun b hb => ?_, fun _ => h8,
    fun g h => absurd h (Nat.not_lt_zero _), fun g h => absurd h (Nat.not_lt_zero _), FvPH.hdec_nil _ _⟩
  change b ∈ ([] : List (BitVec 64 × Nat)) at hb
  cases hb

/-- `Drop4` of no element pending first. -/
theorem own_h0 {d : MachineData} {L : List Pd} (h4 : PdOk K m d (d4P 8#64 0#64)) (hO : Own K m d L) :
    Own K m d (d4P 8#64 0#64 :: L) := by
  have hb : (d4P 8#64 0#64).C.blk (vm m d (d4P 8#64 0#64)) = [] := by rw [FvPHd.d4_blk]; rfl
  refine ⟨fun p hp => ?_, List.pairwise_cons.mpr ⟨fun p _ => ⟨fun b hb' => ?_, fun b hb' => ?_⟩, hO.sep⟩⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact h4
    · exact hO.ok p hp
  · rw [hb] at hb'; cases hb'
  · rw [hb] at hb'; cases hb'

/-- **A leaf of `w157`**: `Body`, the reader, the header, the instructions' vector kept, the hints' vector empty, the
error path's drops pending. -/
theorem h0Leaf (hpre : Pre K Kn M m) {st st1 : MachineState} (hB : Body K m st) {r : List Nat × List (List Nat)}
    {rest : List UInt8} (hrd : RdAt m st.data.dmem rest) (hhd : HdAt m st.data.dmem r.1)
    (hops : OpsAt st.data.dmem (fa m 480) r.2) (hown : Own K m st.data (opsDrop m st.data.dmem)) {ret : BitVec 64}
    {S : SState} (hS : h0Ok S = true) (hm1 : Match (E m st.data ret) S st1.data) :
    Body K m st1 ∧ RdAt m st1.data.dmem rest ∧ HdAt m st1.data.dmem r.1 ∧ OpsAt st1.data.dmem (fa m 480) r.2 ∧
      FvPCuts.HintsAt st1.data.dmem (fa m 6384) [] ∧ Own K m st1.data (hintDrops m st1.data.dmem) ∧
      word st1.data.dmem (fa m 6392) = 8#64 ∧
      SameOutside st.data.dmem st1.data.dmem (fun q => InRange (fa m 24) 8 q ∨ InRange (fa m 6384) 24 q) := by
  obtain ⟨sp, rg, ww, l0, l8, l16⟩ := h0_facts hS
  have hk := hB.kept
  have hwf := E_wf hpre hk ret
  have hs1 := within2 hpre hk hm1 (o1 := 24) (w1 := 8) (o2 := 6384) (w2 := 24) ww (by decide) (by decide)
  have hX : ∀ q, (InRange (fa m 24) 8 q ∨ InRange (fa m 6384) 24 q) → InRange (fa m 0) 19608 q := fun q h =>
    h.elim (fr_in hpre (by decide)) (fr_in hpre (by decide))
  have hsF : SameOutside st.data.dmem st1.data.dmem (InRange (fa m 0) 19608) := hs1.mono hX
  have hsp1 : rspOf st1.data = G m := (hm1.regs .rsp _ sp).trans ((E_base _ _ _ 16).trans (by bv_omega))
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hps : ∀ p ∈ opsDrop m st.data.dmem, p.n = 0 := fun p hp => by
    rw [(FvPPg.optF_eq hp).1]; rfl
  obtain ⟨hB1, hO1⟩ := frStep hpre hB hown hps st1.pc hsp1 hm1.df hk1 hsF
  have hb0 : (E m st.data ret).regions[0]? = some (G m - 16#64, 19680) := rfl
  have hw3 : ∀ o, o + 8 ≤ 19680 → word st1.data.dmem (G m - 16#64 + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 o 8).eval (E m st.data ret) := fun o ho => Sym.Match.word hm1 hwf (by rw [rg]; rfl) hb0 ho
  have w0 : word st1.data.dmem (fa m 6384) = 0 := by rw [fa_r, hw3 _ (by decide), l0]; rfl
  have w8 : word st1.data.dmem (fa m 6392) = 8#64 := by rw [fa_r, hw3 _ (by decide), l8]; rfl
  have w16 : word st1.data.dmem (fa m 6400) = 0 := by rw [fa_r, hw3 _ (by decide), l16]; rfl
  -- Frame words off the two ranges.
  have hoff : ∀ o w, o + w ≤ 19608 → (o + w ≤ 24 ∨ 32 ≤ o) → (o + w ≤ 6384 ∨ 6408 ≤ o) →
      ∀ i < w,
      ¬(InRange (fa m 24) 8 (fa m o + BitVec.ofNat 64 i) ∨ InRange (fa m 6384) 24 (fa m o + BitVec.ofNat 64 i)) :=
    fun o w ho h1 h2 i hi h => h.elim (fr_off hpre (by omega) (by decide) (by decide) (by omega))
      (fr_off hpre (by omega) (by decide) (by decide) (by omega))
  have hwk : ∀ ws : List (Nat × BitVec 64), WordsAt st.data.dmem (G m) ws →
      (∀ p ∈ ws, p.1 + 8 ≤ 19608 ∧ (p.1 + 8 ≤ 24 ∨ 32 ≤ p.1) ∧ (p.1 + 8 ≤ 6384 ∨ 6408 ≤ p.1)) →
      WordsAt st1.data.dmem (G m) ws := fun ws hw hp =>
    hw.keep hs1 fun p hp' i hi => hoff p.1 8 (hp p hp').1 (hp p hp').2.1 (hp p hp').2.2 i hi
  have hd4 := d4_empty hpre (hB.kept.trans hk1) (hB1.df.trans hpre.stk.df) (FvPHd.img_at hpre hB1.fr)
  have hops' : opsDrop m st1.data.dmem = opsDrop m st.data.dmem := by
    unfold opsDrop
    rw [hs1.word (hoff 480 8 (by decide) (.inr (by decide)) (.inl (by decide))),
      hs1.word (hoff 488 8 (by decide) (.inr (by decide)) (.inl (by decide)))]
  refine ⟨hB1, ⟨hwk _ hrd.ws fun p hp => ?_, hrd.le, hrd.sfx⟩, ⟨hwk _ hhd.1 fun p hp => ?_, ?_, ?_⟩, ?_,
    hints_nil w0 (by rw [FvPNode.fa_add]; exact w8) (by rw [FvPNode.fa_add]; exact w16), ?_, w8, hs1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;>
      exact ⟨by dsimp only; omega, .inr (by dsimp only; omega), .inr (by dsimp only; omega)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by dsimp only; omega, .inr (by dsimp only; omega), .inl (by dsimp only; omega)⟩
  · rw [wordN_congr fun i hi => hs1 _ (hoff 112 8 (by decide) (.inr (by decide)) (.inl (by decide)) i (by omega))]
    exact hhd.2.1
  · rw [wordN_congr fun i hi => hs1 _ (hoff 104 8 (by decide) (.inr (by decide)) (.inl (by decide)) i (by omega))]
    exact hhd.2.2
  · refine OpsAt.keep hops hs1 (fun i hi => hoff 480 24 (by decide) (.inr (by decide)) (.inl (by decide)) i hi)
      (fun hc i hi h => ?_) (live_fr hpre hs1 hX) hk1
    · have := ops_fresh hops (fun p hp => hown.ok p hp) hc i hi
      have hd := (fr_data hpre (hX _ h)).1
      rw [this] at hd
      cases hd
  · show Own K m st1.data ([d4P _ _] ++ optF _ _ ++ opsDrop m st1.data.dmem)
    rw [w0, w8, w16, hops']
    exact own_h0 hd4 hO1

/-- **The hints' vector** (157 to 169 or 512). -/
theorem gh0Ok : GH0Ok M k K Kn Kc := by
  intro hp hc m hpre st hA
  obtain ⟨hpc, hB, ⟨⟨r, rest, hrun, hrd, hhd, hops⟩, hown⟩⟩ := hA
  have hk := hB.kept
  have hwf := E_wf hpre hk (0 : BitVec 64)
  have hm := E_match hB.rsp (0 : BitVec 64)
  ok_split f157 with bx r12 r15 l40
  have hlt := hd_lt3 hrun 2
  have hnH := nH_of hrun
  have hc104 : (E m st.data 0).load 0 120 4 = BitVec.ofNat 64 (r.1.getD 2 0) := by
    unfold E
    rw [load_eqN rfl (reg0 hpre hk).1 (by decide),
      show G m - 16#64 + BitVec.ofNat 64 120 = fa m 104 from (fa_r m 104).symm]
    exact hhd.2.2
  have hrun0 := h0_run hrun
  refine walk_then hp w157 hwf (by walk_ret) hpc hm ⟨fun st1 hh => ?_, fun st1 hh => ?_, trivial⟩
  · -- No record: 512.
    obtain ⟨hm1, hc1, hpc1⟩ := hh
    have h0 := hc1.1
    dsimp only at h0
    rw [cnt104 _ hc104 hlt, decide_eq_true_iff] at h0
    obtain ⟨hB1, hrd1, hhd1, hops1, hhs1, hO1, -, -⟩ := h0Leaf hpre hB hrd hhd hops hown f157a hm1
    refine .done _ (.inr (.inl ⟨hpc1, hB1, ⟨⟨(r.1, r.2, 0, []), rest, ?_, hrd1, hhd1, hops1, hhs1⟩, hO1⟩⟩))
    rw [hnH, h0]
    exact hrun0
  · -- Records: 169.
    obtain ⟨hm1, hc1, hpc1⟩ := hh
    have h0 := hc1.1
    dsimp only at h0
    rw [cnt104 _ hc104 hlt, decide_eq_false_iff_not] at h0
    obtain ⟨hB1, hrd1, hhd1, hops1, hhs1, hO1, w8, -⟩ := h0Leaf hpre hB hrd hhd hops hown f157b hm1
    obtain ⟨-, rg1, -⟩ := h0_facts f157b
    have w24 : word st1.data.dmem (fa m 24) = 8#64 := by
      rw [fa_r, Sym.Match.word hm1 hwf (by rw [rg1]; rfl)
        (show (E m st.data 0).regions[0]? = some (G m - 16#64, 19680) from rfl) (by decide), l40]
      rfl
    refine .done _ (.inl ⟨hpc1, hB1, ⟨by rw [hnH]; omega, ⟨(r.1, r.2, 0, []), rest, hrun0, hrd1, hhd1, hops1,
      hhs1, (hm1.regs .rbx _ bx).trans rfl⟩, w24.trans w8.symm, (hm1.regs .r12 _ r12).trans rfl,
      (hm1.regs .r15 _ r15).trans ((E_base _ _ _ 10624).trans (fa_r m 10608).symm), hO1⟩⟩)

/-- The guest's steps but 0's, 157's and 512's. -/
structure GLeft2 (M : Ms) (k K Kn Kc : Nat) : Prop where
  op : GOpOk M k K Kn Kc
  hint : GHintOk M k K Kn Kc

/-- The guest's steps but 0's and 512's, with 157's proved. -/
theorem gLeft2 (h : GLeft2 M k K Kn Kc) : GLeft M k K Kn Kc := ⟨h.op, gh0Ok, h.hint⟩

end

end

end X86.Pilot.FvPG
