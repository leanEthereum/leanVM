module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValuePre
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.GotRegion

/-!
# `AtInstance::value`'s dispatch: back at `c1529` (x86-64)

`c1529_of_done`: at the dispatch's end (`AtDone valueSite`, directive `1529`), with `ValV` (the
accumulators' values combine to `accM c`), the machine is at `c1529` with `P1529`, the head's
ghosts:

- the words (`c1529_words`): a head word (`HeadV.words`, its bytes off the site's slots and none of
  the dispatch's writes, `frame_head`), the site's slot at code `56` (`AtDone.slots`, RBX at the
  head) or a GOT slot (`got_bytes`);
- `P1529`: `P1394`'s facts at the head across the dispatch (`AtDone.block_get` for the run's
  blocks, `frame_head` for the first claim's `mu`), the run, the accumulators (`ValV`, the buffer's
  bytes none of the dispatch's writes after the call, `notDispW_block`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

public section

theorem valueSite_slots : ∀ s ∈ valueSite.slots, s.1 + s.2.1 ≤ 2016 := by decide

variable [Host] {k : Nat} {c : Call} {g : Nat → BitVec 64} {st st2 : MachineState}
  {W : BitVec 64 → Prop} {lines lines' : Nat → BitVec 64 × Nat} {σc σ' : RtState}
  {d0 : MachineData}

/-- The dispatch's end with the head at `c1394`. -/
abbrev DoneV (k : Nat) (c : Call) (g : Nat → BitVec 64) (st : MachineState) (W : BitVec 64 → Prop)
    (lines : Nat → BitVec 64 × Nat) (σc : RtState) (d0 : MachineData) (σ' : RtState)
    (lines' : Nat → BitVec 64 × Nat) (st2 : MachineState) : Prop :=
  AtDone valueSite k c c1394 (P1394 c) g st W lines ((g 131, 128 * c.X.T) :: blk1239 c g) σc
    (BfV c g) (ValV c g) d0 σ' lines' st2

/-- **A frame byte from offset `16`, off the site's slots**, is the head's at the dispatch's end. -/
theorem frame_head (he : Entry c) (h : DoneV k c g st W lines σc d0 σ' lines' st2)
    (hr : RunAt c lines ((g 131, 128 * c.X.T) :: blk1239 c g) (sp1 c) σc d0)
    (hk0 : Kept c.m0.dmem d0.dmem) {o : Nat} (h16 : 16 ≤ o) (ho : o < 2016)
    (hs : OffSlots valueSite c o) :
    st2.data.dmem.get? (c.base + BitVec.ofNat 64 o) = d0.dmem.get? (c.base + BitVec.ofNat 64 o) := by
  set q := c.base + BitVec.ofNat 64 o
  have hst : scratchRet c.m0 c.n q := he.frame_stack ho
  have hsh : ¬c.X.Shared lines d0.dmem q := hr.stackX q (.inl hst)
  have hG : ∀ p, oldLine c p → ¬scratchRet c.m0 c.n p := fun _ hp ↦ (he.oldLine_off hp).1
  refine h.same.2 q fun hx ↦ ?_
  rcases hx with hx | hx | hx | hx | hx
  · exact notDispW_frame he hr h16 ho hs hx
  · exact he.block_not_stack hr List.mem_cons_self hx hst
  · exact ProverX64V3Clmul.KeccakGkr.Frame.not_own he.rt hr.frame hG hst hx
  · exact not_isNone_of_isSome (hk0 _ (he.stack_mapped hst)) hx
  · exact hsh (Or.inl (Or.inr (Or.inr hx)))

/-- A frame byte off `32`–`40` and `72`–`80` is in none of `valueSite`'s slots. -/
theorem offValue' (he : Entry c) {o : Nat} (ho : o < 2016) (h1 : o < 32 ∨ 40 ≤ o)
    (h2 : o < 72 ∨ 80 ≤ o) : OffSlots valueSite c o := fun s hs ↦ by
  simp only [valueSite, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact offSlot_of he ho (by decide) (by dsimp only; omega)
  · exact offSlot_of he ho (by decide) (by dsimp only; omega)

/-- **Back at `c1529`** from the dispatch's end, the head at `c1394` (`hw0`) with `HeadV`. -/
theorem c1529_of_done (he : Entry c) (hA : At2 k c.m0 2008 (Out c) NoH c1394 (P1394 c) g st)
    (hV : HeadV k c g st d0)
    (hr : RunAt c lines ((g 131, 128 * c.X.T) :: blk1239 c g) (sp1 c) σc d0)
    (hk0 : Kept c.m0.dmem d0.dmem) (h : DoneV k c g st W lines σc d0 σ' lines' st2) :
    At2 k c.m0 2008 (Out c) NoH c1529 (P1529 c) g st2 := by
  have hB := hV.p.1
  obtain ⟨h1, h2, h3, h4, hn, hS0⟩ := he.rsp_toNat
  have haw := h.away [] fun _ hb ↦ absurd hb List.not_mem_nil
  have hr2 := haw.run
  have hb0 := region0 hA rfl
  have hfr : ∀ o, 16 ≤ o → o < 2016 → OffSlots valueSite c o →
      st2.data.dmem.get? (c.base + BitVec.ofNat 64 o) = d0.dmem.get? (c.base + BitVec.ofNat 64 o) :=
    fun o h16 ho hs ↦ frame_head he h hr hk0 h16 ho hs
  have hdj := (List.pairwise_cons.mp hB.run.2.2).1
  have hnw0 := hr.blockNw (List.mem_cons_self (a := (g 131, 128 * c.X.T)) (l := blk1239 c g))
  -- the run's blocks but the buffer keep their bytes
  have hag : AgreeBl (blk1239 c g) d0.dmem st2.data.dmem := .of_forall fun b hb ↦ .of_get fun i hi ↦ by
    have hb' : b ∈ (g 131, 128 * c.X.T) :: blk1239 c g := List.mem_cons_of_mem _ hb
    have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 i) := inRange_of_lt _ hi
    exact h.block_get he valueSite_slots hr hb' hin fun hq ↦
      ProverX64V3Clmul.Runtime.not_inRange_of_apart (hdj b hb) hnw0 (hr.blockNw hb') hin hq
  have hmu : AgreeOn d0.dmem st2.data.dmem (BitVec.ofNat 64 (fr c 1560))
      (24 * (firstM c).mu.length) := .of_get fun i hi ↦ by
    have hl : (firstM c).mu.length = 16 := muM_length he
    rw [hl] at hi
    rw [show BitVec.ofNat 64 (fr c 1560) = c.base + BitVec.ofNat 64 1576 by
      simp only [fr, BitVec.ofNat_toNat, BitVec.setWidth_eq], add_add_ofNat]
    exact hfr _ (by omega) (by omega) (offValue' he (by omega) (.inr (by omega)) (.inr (by omega)))
  -- the accumulators
  have hacc : combine uxor uzero c.X.T (decT (g 131) c.X.T st2.data.dmem) = accM c := by
    obtain ⟨m, m', hval, hq⟩ := h.val
    rw [decT_congr_on hnw0 fun q hq' ↦
      hq q (notDispW_block he valueSite_slots hr hr List.mem_cons_self hq')]
    exact hval
  have hP : P1529 c g st2.data :=
    { k := hB.k.keep (hag.of_sub fun b hb ↦ by simp [blk1239, hb]) hmu h.df
      ai := hB.ai.keep hag
      T := hB.T
      T57 := hB.T57
      T1 := hB.T1
      cnt := hB.cnt
      run := ⟨⟨lines', σ', by simpa using hr2⟩, hB.run.2.1, hB.run.2.2⟩
      acc := hacc }
  have hreq : (c1529.envAt k g st2.data).regions = (c1394.envAt k g st.data).regions :=
    regions_congr rfl fun _ _ ↦ rfl
  have hbase : ∀ r, (c1529.envAt k g st2.data).base r = (c1394.envAt k g st.data).base r :=
    fun r ↦ by unfold Env.base; rw [hreq]
  have hb0' : (c1529.envAt k g st2.data).regions[0]? = some (c.base, 2016) := hreq ▸ hb0
  refine haw.enter he (B := c1529) (g' := g) h.pc rfl rfl rfl rfl (by decide) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) rfl rfl rfl (by decide) ?_ ?_ (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
    ?_ hP
  · -- the registers: RSP
    intro p hp'
    simp only [c1529, topoCut, topoCut0, base, List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    show reg st2.data .rsp = (c1529.envAt k g st2.data).base 0 + BitVec.ofInt 64 16
    rw [Env.base_eq hb0']
    exact h.rsp.trans rfl
  · -- the words
    intro w hw i hi
    have hk := List.all_eq_true.mp c1529_words w hw
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hk
    rcases hk with (hh | rfl) | hg
    · -- a head word
      have hh' := hh
      simp only [headWord, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh'
      obtain ⟨⟨⟨⟨⟨⟨⟨hr0, hn8⟩, h16⟩, ho⟩, hs1⟩, hs2⟩, hgo⟩, -⟩ := hh'
      rw [hn8] at hi
      have hv : w.v.eval (c1529.envAt k g st2.data) = w.v.eval (c1394.envAt k g st.data) :=
        Sym.eval_ghostOnly (env := c1529.envAt k g st2.data) (env' := c1394.envAt k g st.data) rfl
          hreq w.v hgo
      have hwd := ProverX64V3Clmul.BitFold.bytes_of_wordAt (hV.words w hh) i hi
      rw [hr0, Env.base_eq hb0', ← add_add_ofNat, hv, ← hwd, add_add_ofNat]
      exact hfr _ (by omega) (by omega) (offValue' he (by omega) (by omega) (by omega))
    · -- the site's slot at code `56`: `TOPOLOGY`'s second count
      have hsl := h.slots (72, 8, .kept .rbx) (by simp [valueSite])
      simp only [DVal.eval, hV.rbx] at hsl
      have := ProverX64V3Clmul.BitFold.bytes_of_wordAt (x := g 128) hsl i hi
      show st2.data.dmem.get? ((c1529.envAt k g st2.data).base 0 + BitVec.ofNat 64 (72 + i)) =
        some (Sym.byteOf (g 128) i)
      rw [Env.base_eq hb0', ← add_add_ofNat]
      exact this
    · -- a GOT slot
      simp only [headGotWord, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hg
      obtain ⟨l, hl, ⟨⟨hlu, ho⟩, hn8⟩, hv⟩ := hg
      have hbl : (c1394.envAt k g st.data).base w.r = gotAddr l := hA.m.labels _ _ hlu
      rw [hn8] at hi
      rw [hbase, hbl, ho, hv, Nat.zero_add]
      exact got_bytes hl hr2 hi
  · -- the bounds
    intro q hq
    rw [show c1529.bounds = [alignFact 0 16] from rfl, List.mem_singleton] at hq
    subst hq
    exact align0 he hb0'

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.c1529_of_done

end ProverX64V3Clmul.KeccakGkr.Prove
