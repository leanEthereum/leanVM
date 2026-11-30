module

public import X86.Pilot.ADEntry1
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s entry: `from_label`'s state, `g_pow`, the count

From `hash_from_state`'s return: the seed permuted (`keccak_f`, `step20`), its rate zeroed and the state copied to 488
(`memcpy`, `step36`: the transcript is `f0`), `g_pow(npi)` (`step48`), the count absorbed (`step50`).
-/

namespace X86.Pilot.ADEntry

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit X86.Pilot.ADKit2
open X86.Pilot.ADCallPre X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims
open X86.Pilot.SampleVecModel

@[expose] public section

theorem lo_pair (a b : BitVec 64) : ADModel.lo (pair a b) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ADModel.lo, pair, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem hi_pair (a b : BitVec 64) : ADModel.hi (pair a b) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ADModel.hi, pair, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem fa_add (m : MachineData) (o x : Nat) : fa m o + BitVec.ofNat 64 x = R0 m + BitVec.ofNat 64 (o + 8 + x) := by
  rw [← r0_add, BitVec.add_assoc, ← BitVec.ofNat_add]

variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **The entry's points through a walk and a call**, both writing below the saves and off the frame words. -/
theorem eb_call (hpre : Pre K Kc m) {st st1 st2 : MachineState} (hE : EB K m st) {X Y : BitVec 64 → Prop}
    (hf1 : SameOutside st.data.dmem st1.data.dmem X) (hf2 : SameOutside st1.data.dmem st2.data.dmem Y)
    (hX : ∀ q, X q ∨ Y q → (R0 m).toNat ≤ q.toNat + 4000 ∧ q.toNat < (R0 m).toNat + 960 ∧
      (q.toNat < (R0 m).toNat + 24 ∨ (R0 m).toNat + 184 ≤ q.toNat))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hsv : Saved st1.data st2.data) (hdf1 : st1.data.df = st.data.df)
    (hsp : rspOf st2.data = G m) (h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14) : EB K m st2 := by
  obtain ⟨-, -, -, -, hg, -, hr, -⟩ := geo hpre
  have := w_le hpre
  exact eb_step hpre hE (hf1.trans hf2) (fun q h => lo_nat hpre (hX q h).1 (hX q h).2.1)
    (fun q h => by have := (hX q h).2.2; omega) (hk1.trans hsv.2.1) (hsv.2.2.trans hdf1) hsp
    ((hsv.1 .r14 rfl).trans h14)

omit [XHost] [AllocModel] in
/-- A walk's frame in region 0, as numbers. -/
theorem inLim_nat {lim : List (Nat × Nat × Nat)} {q : BitVec 64} (h : InLim m lim q)
    (hl : lim.all (fun p => decide (p.2.2 ≤ 960 ∧ (p.2.2 ≤ 24 ∨ 184 ≤ p.2.1))) = true) :
    (R0 m).toNat ≤ q.toNat + 4000 ∧ q.toNat < (R0 m).toNat + 960 ∧
      (q.toNat < (R0 m).toNat + 24 ∨ (R0 m).toNat + 184 ≤ q.toNat) := by
  obtain ⟨p, hp, a, b⟩ := h
  have := of_decide_eq_true (List.all_eq_true.mp hl p hp)
  omega

/-! ## `keccak_f` on the seed -/

/-- After `keccak_f` (36): the seed permuted at 280. -/
structure A36 (k K : Nat) (m : MachineData) (st : MachineState) : Prop extends EB K m st where
  pc : st.pc = Host.addrOf (k + 36)
  r13 : st.data.regs.get64 .r13 = fa m 488
  rbx : st.data.regs.get64 .rbx = fa m 280
  r15 : st.data.regs.get64 .r15 = 0
  ln : ∀ j < 25, word st.data.dmem (fa m 280 + BitVec.ofNat 64 (8 * j)) =
    (lane (keccakF1600 (seedW (labH m) fun _ => 0)) j).toBitVec
  g0 : word st.data.dmem (fa m 256) = 0

/-- **The seed permuted** (20 to 36). -/
theorem step20 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {st : MachineState}
    (hA : A20 k K m st) : Eventually stepX (A36 k K m) st := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨-, -, h3, -, hg, -, hr, -⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 36)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr13 : st.data.regs.get64 .r13 = R0 m + BitVec.ofNat 64 496 := hA.r13.trans (r0_fa m rfl).symm
  have hm : Match E S20 st.data := by match_with using [S20] [hrsp, hr13] []
  ok_split w20_ok with k20 hbx hdi hsp h13 h15 r0 w264 hww hrg
  walk_open hp w20 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem
      (InLim m [(0, 0, 8), (0, 264, 272), (0, 288, 496), (0, 528, 560)]) :=
    frR hm1 hwf hww (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 280 := (reg_of hm1 hdi).trans ((eval_ptr rfl 288).trans (r0_fa m rfl))
  have hE1 : Env0 K m st1.data := (env0_body hpre hA.bd).lo hpre hf1
    (fun q h => lo_nat hpre (inLim_nat h (by decide)).1 (inLim_nat h (by decide)).2.1) hk1 hm1.df
  have hw1 : ∀ o, o + 8 ≤ 1032 →
      word st1.data.dmem (R0 m + BitVec.ofNat 64 o) = (loadSym w20.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz' := 1032) (by rw [hrg]; rfl) rfl ho
  -- The seed at 280.
  have hseed : KeccakF.lanesAt st1.data.dmem (fa m 280) = seedW (labH m) fun _ => 0 := by
    refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
    rw [fa_add, hw1 _ (by omega), show 280 + 8 + 8 * j.val = 288 + 8 * j.val by omega, w20_lanes _ j.isLt]
    by_cases hj : j.val < 4
    · rw [ite_eq_left hj, ite_eq_left hj]
      show E.load 0 (496 + 8 * j.val) 8 = _
      rw [load_eq (r := 0) rfl hR.1 (by omega), show 496 + 8 * j.val = 488 + 8 + 8 * j.val by omega, ← fa_add]
      exact hA.hs _ hj
    · rw [ite_eq_right hj, ite_eq_right hj]
      by_cases hj8 : j.val < 8
      · rw [ite_eq_left hj8]; rfl
      · rw [ite_eq_right hj8]; rfl
  refine call_leaf hpc1 hc.kf (kf_pre hpre hE1 hsp1 (by decide) hdi1) fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hl2, hf2, hsv2⟩ := hq
  have hA1 : KeccakF.a st1.data = fa m 280 := hdi1
  have hG : (Permute.G st1.data).toNat = (R0 m).toNat - 288 := (below_r0 hpre hsp1 (by decide)).1
  obtain ⟨f0, -, -⟩ := fa_win hpre (o := 280) (n := 200) (by decide)
  have hfr2 : ∀ q, (InRange (KeccakF.a st1.data) 200 q ∨ InRange (Permute.G st1.data) 288 q) →
      ((R0 m).toNat + 288 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 488) ∨
        ((R0 m).toNat - 288 ≤ q.toNat ∧ q.toNat < (R0 m).toNat) := by
    intro q h
    rcases h with h | h
    · rw [hA1, inRange_iff (by omega), f0] at h; exact .inl ⟨by omega, by omega⟩
    · rw [inRange_iff (by omega), hG] at h; exact .inr ⟨by omega, by omega⟩
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1, ← r0_8]
  refine ⟨eb_call hpre hA.toEB hf1 hf2 (fun q h => ?_) hk1 hsv2 hm1.df hsp2' (reg_all hm1 k20 (by simp)), hpc2,
    ?_, ?_, ?_, fun j hj => ?_, ?_⟩
  · rcases h with h | h
    · exact inLim_nat h (by decide)
    · rcases hfr2 q h with h | h <;> omega
  · rw [hsv2.1 .r13 rfl, reg_of hm1 h13]; exact (eval_ptr rfl 496).trans (r0_fa m rfl)
  · rw [hsv2.1 .rbx rfl, reg_of hm1 hbx]; exact (eval_ptr rfl 288).trans (r0_fa m rfl)
  · rw [hsv2.1 .r15 rfl, reg_of hm1 h15]; rfl
  · rw [← hA1, hl2 j hj]
    unfold KeccakF.A
    rw [hA1, hseed]
  · rw [keepW hf2 (by rw [fa_nat hpre (by decide)]; omega) fun q h => by
      rw [fa_nat hpre (by decide)]; rcases hfr2 q h with h | h <;> omega,
      show fa m 256 = R0 m + BitVec.ofNat 64 264 from (r0_fa m rfl).symm, hw1 _ (by decide), w264]
    rfl

end

end X86.Pilot.ADEntry
