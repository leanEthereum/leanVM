module

public import X86.Pilot.NewCall0CFc

/-!
# `New_call`: frames through a second block and a `free`

`fr_blk2`: a walk's frame over region 0's ranges and region 2, a block. `cb_fresh_fr`: `CB` and a block fresh since
the head through a change inside the block and the frame away from `CB`'s words, the sizes kept. `fb_free`: another
block through a `free` (`fc_call`'s continuation).
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0CKit

@[expose] public section

/-- A walk's frame over region 0's ranges and region 2. -/
theorem fr_blk2 [Labels] {d m' : MachineData} {B p1 p : BitVec 64} {n1 n : Nat} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {lim : List (Nat × Nat × Nat)}
    (hm : Match (Env.ofMachine d [(B, 3392), (p1, n1), (p, n)] vars ret) S m')
    (hwf : (Env.ofMachine d [(B, 3392), (p1, n1), (p, n)] vars ret).WF)
    (hw : writesWithin S (lim ++ [(2, 0, n)]) = true) (hl : lim.all (fun x => x.1 == 0) = true)
    (hnw : p.toNat + n ≤ 2 ^ 64) :
    SameOutside d.dmem m'.dmem fun q =>
      (∃ x ∈ lim, B.toNat + x.2.1 ≤ q.toNat ∧ q.toNat < B.toNat + x.2.2) ∨ InRange p n q :=
  (hm.sameOutside_within hwf hw).mono fun q ⟨x, hx, b', sz', hbq, h1, h2⟩ => by
    rcases List.mem_append.mp hx with hx | hx
    · have h0 := beq_iff_eq.mp (List.all_eq_true.mp hl x hx)
      have e : some (B, 3392) = some (b', sz') := by rw [← hbq, h0]; rfl
      cases e
      exact .inl ⟨x, hx, h1, h2⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      have e : some (p, n) = some (b', sz') := hbq
      cases e
      dsimp only at h1 h2
      exact .inr (by rw [inRange_iff hnw]; omega)

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A change inside a block fresh since the head and the frame** away from `CB`'s words: `CB`, the block, the
sizes. -/
theorem cb_fresh_fr (hpre : Pre m) {st st' : MachineState} (h : CB m i d0 st) {p : BitVec 64} {n : Nat}
    (hFB : FB d0 st.data.dmem p n) {lim : List (Nat × Nat × Nat)} (hl : xbLim lim = true)
    (hf : SameOutside st.data.dmem st'.data.dmem fun q =>
      (∃ x ∈ lim, (R m).toNat + x.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + x.2.2) ∨ InRange p n q)
    (hk : Kept st.data.dmem st'.data.dmem) (hdf : st'.data.df = st.data.df) (hrsp : rspOf st'.data = SP m) :
    CB m i d0 st' ∧ FB d0 st'.data.dmem p n ∧ live st'.data.dmem = live st.data.dmem := by
  have hl' : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 3392 ∧ ∀ o ∈ xbO, q.2.2 ≤ o ∨ o + 8 ≤ q.2.1 := fun q hq => by
    have := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  have hnw := hFB.nw
  unfold NoWrap at hnw
  have hrg := hFB.rg
  unfold Apart at hrg
  have hlv : live st'.data.dmem = live st.data.dmem := live_congr fun j hj => hf _ fun hw => by
    rcases hw with ⟨x, hx, h1, h2⟩ | hw
    · exact r_not_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by have := (hl' x hx).2.1; omega) j hj rfl
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hw
      omega
  refine ⟨cb_move hpre h hf (fun q hq => ?_) (fun q hq o ho => ?_) (h.kp.trans hk) hdf hrsp
    fun q _ => congrFun hlv q, hFB.keep hk (congrFun hlv p), hlv⟩
  · rcases hq with ⟨x, hx, h1, h2⟩ | hq
    · exact .inl (r_in_Z hpre (by omega) (by have := (hl' x hx).2.1; omega))
    · exact .inr (.inr (fresh_at hFB.fresh hq))
  · rcases hq with ⟨x, hx, h1, h2⟩ | hq
    · have := (hl' x hx).2.2 o ho
      omega
    · have : o + 8 ≤ 3392 := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      have := fresh_out hpre h hFB.fresh hq
      omega

/-- **Another block through a `free`**: apart from the freed one, still mapped, its size kept. -/
theorem fb_free {d d' : DataMem} {p p' : BitVec 64} {n n' : Nat} (h : FB d0 d p' n') (hp : FB d0 d p n)
    (hap : Apart p' n' p n)
    (hs : ∀ q, ¬InRange p n q → (d.get? q).isSome → (d'.get? q).isSome)
    (hlv : ∀ q, q ≠ p → live d' q = live d q) : FB d0 d' p' n' := by
  have hnw := h.nw
  have hnw' := hp.nw
  have hpos := h.pos
  have hpos' := hp.pos
  unfold NoWrap at hnw hnw'
  unfold Apart at hap
  refine ⟨h.pos, h.nw, fun j hj => hs _ (fun hq => ?_) (h.map j hj), h.rg, h.fresh, ?_⟩
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hq
    omega
  · rw [hlv p' fun e => by rw [e] at hap; omega]
    exact h.lv

end

end X86.Pilot.NewCall0CCuts
