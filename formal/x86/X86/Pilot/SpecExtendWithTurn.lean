module

public import X86.Pilot.SpecExtendWithLoop
public meta import X86.Sym

/-!
# `Vec<F128>::spec_extend_with`: a turn of the fill loop

`turn`: the walk `wL` from `LHead i`, its slot a region of its own; back to the head with `i + 1`, or the length
stored and the return. `fromHead`: the loop, to the return.
-/

namespace X86.Pilot.SpecExtendWith

open X86.Sym X86.Code.F.Spec_extend_with X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel] [Host]

/-- The geometry of turn `i`'s walk. -/
theorem turnGeo {k : Nat} {m : MachineData} (h : Pre m) {i : Nat} {st : MachineState} (hH : LHead k m i st) :
    Mapped st.data.dmem (slot m st.data.dmem i) 16 ∧ NoWrap (slot m st.data.dmem i) 16 ∧
      Apart (F m) 40 (slot m st.data.dmem i) 16 ∧ Apart (selfOf m) 24 (slot m st.data.dmem i) 16 := by
  have hlt := hH.lt
  have g := roomGeo h hH.room (by omega)
  obtain ⟨hW, hF, hE, hsp⟩ := fz h
  have gle := g.le
  have pN := g.pNw
  have pS := g.pS
  have pW := g.pW
  unfold NoWrap at pN
  unfold Apart at pS pW
  have ho : 16 * (lenOf m + i) + 16 ≤ capW st.data.dmem (selfOf m) * 16 := by omega
  refine ⟨g.pMap.shift ho, g.pNw.shift ho (by omega), ?_, ?_⟩ <;> unfold slot <;> range_omega

theorem turn {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {i : Nat} (st : MachineState)
    (hH : LHead k m i st) : Eventually (step1 Host.exe) (fun st' => Ret m st' ∨ LHead k m (i + 1) st') st := by
  have hlt := hH.lt
  obtain ⟨hFm, hSm⟩ := fsMapped h hH.data
  obtain ⟨hFn, aFS⟩ := frame_geo h
  obtain ⟨hAm, hAn, aFA, aSA⟩ := turnGeo h hH
  let E := Env.ofMachine st.data [(F m, 40), (selfOf m, 24), (slot m st.data.dmem i, 16)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hSm, h.hdr.sNw⟩, ⟨hAm, hAn⟩, trivial⟩
    (List.Pairwise.cons (by simp [aFS, aFA]) (List.pairwise_pair.mpr aSA))
  have hm : Match E SL st.data := by
    have h0 : Match E (init [40, 24, 16] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
        ⟨hH.rsp.trans (eval_ptr rfl 8).symm, hH.rbx.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show reg st.data .rax = E.base 2 + BitVec.ofInt 64 8
    rw [Env.base_eq (b := slot m st.data.dmem i) (n := 16) rfl, hH.rax]
    rfl
  have hn64 : nOf m < 2 ^ 64 := (nB m).isLt
  ok_split wL0_ok with hax0 hcx0 hsi0 hsp0 hbx0 h140 h150 hkk0 hw0 hz0 hww0 hrg0
  ok_split wL1_ok with hsp1 hpop1 hl1 hw1 hz1 hww1 hrg1
  have hz : ∀ (S : SState) (st' : MachineState), Match E S st'.data → S.regions = [40, 24, 16] →
      loadSym S.mem 2 0 8 = .reg .r15 → loadSym S.mem 2 8 8 = .lit 0 →
      word st'.data.dmem (slot m st.data.dmem i) = valOf m ∧
        word st'.data.dmem (slot m st.data.dmem i + BitVec.ofNat 64 8) = 0 := by
    intro S st' hm' hr hw hw8
    refine ⟨?_, ?_⟩
    · rw [show slot m st.data.dmem i = slot m st.data.dmem i + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm,
        hm'.word hwf (r := 2) (sz := 16) (by rw [hr]; rfl) rfl (by decide), hw]
      exact hH.r15
    · rw [hm'.word hwf (r := 2) (sz := 16) (by rw [hr]; rfl) rfl (by decide), hw8]
      rfl
  refine walk_then hp wL hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- back to the head
    have hne := (stepC_eval hlt hn64 hH.rcx hc.1).mp rfl
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (slot m st.data.dmem i) 16) := by
      have h' := hm'.sameOutside_range hwf hww0 (r := 2) (sz := 16) (lo := 0) (hi := 16) rfl hAn (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    obtain ⟨hz0', hz8'⟩ := hz _ _ hm' hrg0 hw0 hz0
    obtain ⟨hA, hp1, -⟩ := aft h hH (hf.mono fun q hq => .inl hq) (hm'.kept hwf) hz0' hz8'
    have hreg : ∀ q s, wL.S0.reg q = some s → reg st'.data q = s.eval E := fun q s hq => hm'.regs q s hq
    have hl16 : word st'.data.dmem (selfOf m + BitVec.ofNat 64 16) =
        word st.data.dmem (selfOf m + BitVec.ofNat 64 16) :=
      hf.word fun j hj hx => by
        have := aSA
        have := hAn
        have := h.hdr.sNw
        revert hx
        unfold Apart NoWrap at *
        range_omega
    refine ⟨hpc', by omega, ?_, ?_, (hreg _ _ hsi0).trans hH.rsi, (hreg _ _ hsp0).trans (eval_ptr rfl 8),
      (hreg _ _ hbx0).trans (ptr0 rfl), (hreg _ _ h140).trans hH.r14, (hreg _ _ h150).trans hH.r15,
      fun q hq => (hreg _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk0 q hq))).trans (hH.kept q hq), hA.room,
      hl16.trans hH.len, hA.done, hA.frame, hA.words, hA.data, by rw [hm'.df]; exact hH.df⟩
    · rw [hreg _ _ hax0]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .rax) = _
      rw [hH.rax]
      unfold slot
      rw [hp1]
      exact next_eq _ _ _
    · rw [hreg _ _ hcx0]
      show BinOp.apply .sub .W64 (reg st.data .rcx) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.rcx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
      omega
  · -- the length and the return
    have heq : i + 1 = nOf m := by
      have := stepC_eval hlt hn64 hH.rcx hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hf : SameOutside st.data.dmem st'.data.dmem (fun q => InRange (slot m st.data.dmem i) 16 q ∨
        InRange (selfOf m + BitVec.ofNat 64 16) 8 q) := by
      have sN := h.hdr.sNw
      have aN := hAn
      unfold NoWrap at sN aN
      refine (hm'.sameOutside_within hwf hww1).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        refine .inr ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr ?_)
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
    obtain ⟨hz0', hz8'⟩ := hz _ _ hm' hrg1 hw1 hz1
    obtain ⟨hA, -, -⟩ := aft h hH hf (hm'.kept hwf) hz0' hz8'
    have hw : ∀ p ∈ ws m, word st.data.dmem (F m + BitVec.ofNat 64 p.1) = p.2 := hH.words
    refine ⟨exit_ret (r := 0) rfl hFm (o := 32) (by decide) (hw (32, word m.dmem (rspOf m)) (by simp [ws])) hpc',
      exit_rsp hm' rfl hsp1 (k := 40) (f40 m), hA.room, ?_, fun t ht => hA.done t (by omega), hA.frame,
      ⟨exit_saved hm' rfl hFm hpop1 (fun p hp => ?_) (fun q hq hn => hH.kept q ?_), hA.data,
        by rw [hm'.df]; exact hH.df.trans h.df.symm⟩⟩
    · rw [hm'.word hwf (r := 1) (sz := 24) (by rw [hrg1]; rfl) rfl (by decide), hl1]
      show BinOp.apply .add .W64 (reg st.data .r14) (reg st.data .rsi) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.r14, hH.rsi]
      exact (SpecExtend.ofNat_add_toNat _ _).symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨by decide, hw (8, reg m .rbx) (by simp [ws])⟩
      · exact ⟨by decide, hw (16, reg m .r14) (by simp [ws])⟩
      · exact ⟨by decide, hw (24, reg m .r15) (by simp [ws])⟩
    · cases q <;> simp_all [calleeSaved, kept3]

/-- **From the loop's head** to the return. -/
theorem fromHead {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {i : Nat} (st : MachineState)
    (hH : LHead k m i st) : Eventually (step1 Host.exe) (Ret m) st :=
  Sym.loop (Q := Ret m) (fun n st => ∃ i, n = nOf m - i ∧ LHead k m i st)
    (fun _ st ⟨i, hn, hH⟩ => Eventually.mono (turn hp h st hH) fun st' h' =>
      h'.elim .inl fun hH' => .inr ⟨nOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩)
    ⟨i, rfl, hH⟩

end

end

end X86.Pilot.SpecExtendWith
