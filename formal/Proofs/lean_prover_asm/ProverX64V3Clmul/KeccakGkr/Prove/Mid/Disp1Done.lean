module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Pre
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Words
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.GotRegion
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitSpec
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Cuts
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Words

/-!
# `map_collect`'s `BitFold`s dispatch: back at `c883` (x86-64)

`c883_of_done`: at the dispatch's end (`AtDone K1`, directive `883`), with `Val1` (slot `i` of the
buffer holds group `i`'s `BitFold`, its blocks new blocks of the run), the machine is at `c883`
with `P883`, the head's ghosts:

- the words (`WordKind`, `Disp1Words`): `c746`'s (`At2.word_again`: frame bytes from offset `16` off the site's slots keep
  their values, `AtDone.frame_get`), `IN_TASK`'s address at code `32` (the site's slot,
  `AtDone.slots`) and the GOT slots (`got_bytes`); `c883_words` checks which is which;
- the registers: `K1.outRegs`;
- `P883`: `P702` across the dispatch (`AtDone.block_get` for the run's blocks, `AtDone.frame_get`
  for the first claim's `mu`), the `BitFold`s (`Val1`, their bytes none of the dispatch's writes
  after the call, `notDispW_block`), the run with the new blocks (`apart_new`).

`disp_883`: from `c746` with `P746` to `c883` with `P883` or a stop, by the kit's `disp_spec` for
the site's walks `D`, `I`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region psSize)

/-! ## The words at `c883` -/

public section

theorem c883_words : ∀ w ∈ c883.words, WordKind w := by heavy_decide

/-- `c746`'s regions, dirty ranges and labels as `Away.enter` reads them. -/
theorem c746_shape : c746.rs[0]? = some (17, 2016) ∧ c746.rs[3]? = some (Reg64.rdx.idx, psSize) ∧
    ((0, 0, 2008) ∈ c746.dirty ∧ (3, 0, psSize) ∈ c746.dirty) ∧
    ∀ p ∈ c746.labels, c746.labels.lookup p.1 = some p.2 := by
  heavy_decide

end

/-! ## Frame bytes -/

public section

variable [Host] {c : Call}

/-- A frame byte off `48`–`56` and `64`–`76` is in none of `K1`'s slots. -/
theorem offSlots_K1' (he : Entry c) {o : Nat} (ho : o < 2016) (h1 : o < 48 ∨ 56 ≤ o)
    (h2 : o < 64 ∨ 76 ≤ o) : OffSlots K1 c o := by
  unfold OffSlots
  intro s hs
  simp only [K1, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact offSlot_of he ho (by decide) (by dsimp only; omega)
  · exact offSlot_of he ho (by decide) (by dsimp only; omega)
  · exact offSlot_of he ho (by decide) (by dsimp only; omega)

end

public section

theorem K1_slots : ∀ s ∈ K1.slots, s.1 + s.2.1 ≤ 2016 := by decide

end

/-! ## The `BitFold`s' blocks -/

public section

/-- A block of the `BitFold`s, group `i`'s. -/
theorem mem_foldsBl {y : FoldsLayout} {tns : List (BitVec 64 × BitVec 64)} {i : Nat}
    (hi : i < y.gs.length) (hi' : i < tns.length) :
    ∀ b ∈ foldBl (y.row y.gs[i]) tns[i], b ∈ foldsBl y tns := fun b hb ↦ by
  have hz : i < (y.gs.zip tns).length := by simp [hi, hi']
  have hmem : (y.gs[i], tns[i]) ∈ y.gs.zip tns := by
    have := List.getElem_mem hz
    rwa [List.getElem_zip] at this
  exact List.mem_flatMap.mpr ⟨_, hmem, hb⟩

/-- The `BitFold`s' blocks are of positive size. -/
theorem foldsBl_pos {y : FoldsLayout} {tns : List (BitVec 64 × BitVec 64)}
    (h : ∀ i < y.n, 0 < (y.row (y.gs.getD i (0, []))).size / 8) : ∀ b ∈ foldsBl y tns, 0 < b.2 := by
  intro b hb
  obtain ⟨x, hx, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_zip] at hb
  have hi1 : i < y.gs.length := by simp at hi; omega
  have hpos := h i hi1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some] at hpos
  simp only [foldBl, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;> dsimp only <;> omega

end

/-! ## Back at `c883` -/

public section

variable [Host] {k : Nat} {c : Call} {g : Nat → BitVec 64} {st st2 : MachineState}
  {lines lines' : Nat → BitVec 64 × Nat} {σc σ' : RtState}

/-- The dispatch's end with the head at `c746`. -/
abbrev Done1 (k : Nat) (c : Call) (g : Nat → BitVec 64) (st : MachineState)
    (lines : Nat → BitVec 64 × Nat) (σc σ' : RtState) (lines' : Nat → BitVec 64 × Nat)
    (st2 : MachineState) : Prop :=
  AtDone K1 k c c746 (P746 c) g st (fun _ ↦ False) lines (blk731 c g) σc (Bf1 c g)
    (Val1 c (yOf c g st.data.dmem) st.data) st.data σ' lines' st2

/-- **Back at `c883`** from the dispatch's end, the head at `c746` with the run `hr`. -/
theorem c883_of_done (he : Entry c) (hA : At2 k c.m0 2008 (Out c) NoH c746 (P746 c) g st)
    (hr : RunAt c lines (blk731 c g) (sp1 c) σc st.data)
    (h : Done1 k c g st lines σc σ' lines' st2) :
    At2 k c.m0 2008 (Out c) NoH c883 (P883 c) g st2 := by
  have hP := hA.p
  have hP731 := hP.p.p
  have hp := hP731.p
  have hb0 := region0 hA (A := c746) rfl
  have hBf : ∀ q, Bf1 c g q → ∃ b ∈ blk731 c g, InRange b.1 b.2 q := fun q hq ↦
    ⟨_, (buf_byte hP731 hq).2, hq⟩
  have hw0 := Away.of_at2 hA hr hp.k.df
  obtain ⟨hr0A, hr3A, hdA, hluA⟩ := c746_shape
  obtain ⟨m, m', ⟨tns, hlen, hfold, hnew, hpwF⟩, hval⟩ := h.val
  set y := yOf c g st.data.dmem with hy
  have haw := h.away (foldsBl y tns) hnew
  have hr2 := haw.run
  -- frame bytes from offset `16` off the slots
  have hfr : ∀ o, 16 ≤ o → o < 2016 → OffSlots K1 c o →
      st2.data.dmem.get? (c.base + BitVec.ofNat 64 o) =
        st.data.dmem.get? (c.base + BitVec.ofNat 64 o) := fun o h16 ho hs ↦
    h.frame_get he hw0 hBf h16 ho hs id
  -- the run: the head's blocks and the `BitFold`s'
  have hpos731 := hP731.run.2.1
  have hdj731 := hP731.run.2.2
  have hposF := foldsBl_pos (y := y) (tns := tns) fun i hi ↦ (hfold i hi).2
  have hrun : MidRun c (blk731 c g ++ foldsBl y tns) st2.data :=
    ⟨⟨lines', σ', hr2.mono fun b hb ↦ List.mem_append.mpr (List.mem_append.mp hb).symm⟩,
      fun b hb ↦ (List.mem_append.mp hb).elim (hpos731 b) (hposF b),
      List.pairwise_append.mpr ⟨hdj731, hpwF, fun a ha b hb ↦
        apart_new hr hnew ha hb (hpos731 a ha) (hposF b hb)⟩⟩
  -- `P702` across the dispatch
  have hag : AgreeBl (blk702 c g) st.data.dmem st2.data.dmem := fun b hb i hi ↦ by
    have hb' : b ∈ blk731 c g := List.mem_append_left _ hb
    have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 i) := inRange_of_lt _ hi
    refine h.block_get he K1_slots hr hb' hin fun hq ↦ ?_
    obtain ⟨hn0, hbuf⟩ := buf_byte hP731 hq
    have hap := (List.pairwise_append.mp hdj731).2.2 b hb _ (buf_mem hP731 hn0)
    exact ProverX64V3Clmul.Runtime.not_inRange_of_apart hap (hr.blockNw hb') (hr.blockNw hbuf) hq hin
  have hmu : AgreeOn st.data.dmem st2.data.dmem (BitVec.ofNat 64 (fr c 1560))
      (24 * (firstM c).mu.length) := fun i hi ↦ by
    obtain ⟨e, hlt⟩ := mu_addr he hi
    rw [e]
    exact hfr _ (by omega) (by omega) (offSlots_K1 he (by omega) (.inr (by omega)))
  have hp2 : P702 c g st2.data := hp.keep hag hmu h.df
    (hrun.sublist ((List.sublist_append_left (blk702 c g) (bufBl g)).trans
      (List.sublist_append_left (blk731 c g) _)))
  -- the `BitFold`s, their bytes none of the dispatch's writes after the call
  have hnw : ∀ {b : Region}, b ∈ foldsBl y tns ++ blk731 c g → ∀ j < b.2,
      st2.data.dmem.get? (b.1 + BitVec.ofNat 64 j) = m'.dmem.get? (b.1 + BitVec.ofNat 64 j) :=
    fun hb j hj ↦ hval _ (notDispW_block he K1_slots hr hr2 hb (inRange_of_lt _ hj))
  have hn64 := nG_lt hp
  have hfolds : ∀ i (hi : i < (groupsM c).length) (hi' : i < tns.length),
      FoldAt st2.data.dmem (g 108 + BitVec.ofNat 64 (56 * i)) (rowM c (groupsM c)[i]) tns[i].1
        tns[i].2 := fun i hi hi' ↦ by
    have hf := (hfold i hi).1
    have hgi : y.gs.getD i (0, []) = (groupsM c)[i] := by
      simp [hy, yOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hti : tns.getD i (0, 0) = tns[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    rw [hgi, hti] at hf
    have hT := mem_foldsBl (y := y) hi hi'
    refine foldAt_keep hf (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · have hq : InRange (g 108) (56 * nG c) (g 108 + BitVec.ofNat 64 (56 * i + j)) :=
        inRange_of_lt _ (by have : i + 1 ≤ nG c := hi; omega)
      have hbuf := (buf_byte hP731 hq).2
      have := hnw (List.mem_append_right _ hbuf) (56 * i + j)
        (by have : i + 1 ≤ nG c := hi; omega)
      rw [← add_add_ofNat] at this
      exact this
    · exact hnw (b := (tns[i].1, 6216 * ((y.row y.gs[i]).size / 8)))
        (List.mem_append_left _ (hT _ (by simp [foldBl]))) j hj
    · exact hnw (b := (tns[i].2, 64 * (24 * ((y.row y.gs[i]).size / 8))))
        (List.mem_append_left _ (hT _ (by simp [foldBl]))) j hj
  have hP883 : P883 c g st2.data :=
    ⟨hp2.k, hp2.cw, hp2.cwLen, hp2.bw, hp2.bwLen, hp2.bws, hp2.slots0, hp2.slots1, hp2.groups,
      hp2.groupsLen, ⟨hP.it, hP.p.tb⟩, ⟨tns, hlen, hP731.cap, hP731.nw, hfolds, hrun⟩⟩
  -- the registers and the words
  have hhead := head_of_c746 hA hr
  have hw16 : (DVal.word 16).eval c st.data = g 105 :=
    (hhead.regs (.rbp, .word 16) (by simp [K1])).symm.trans (hA.m.regs .rbp (.var 105) rfl)
  have hreq : (c883.envAt k g st2.data).regions = (c746.envAt k g st.data).regions :=
    regions_congr rfl fun _ _ ↦ rfl
  have hbase : ∀ r, (c883.envAt k g st2.data).base r = (c746.envAt k g st.data).base r :=
    fun r ↦ by unfold Env.base; rw [hreq]
  have hb0' : (c883.envAt k g st2.data).regions[0]? = some (c.base, 2016) := hreq ▸ hb0
  refine haw.enter he (B := c883) (g' := g) h.pc rfl rfl rfl rfl hluA (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) hr0A hr3A rfl hdA ?_ ?_ (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
    ?_ hP883
  · -- the registers
    intro p hp'
    simp only [c883, base, List.mem_cons, List.not_mem_nil, or_false] at hp'
    have hout := h.regs
    simp only [K1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hout
    obtain ⟨h13, h14, h15, hbp⟩ := hout
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · show reg st2.data .rsp = (c883.envAt k g st2.data).base 0 + BitVec.ofInt 64 16
      rw [Env.base_eq hb0']
      exact h.rsp.trans rfl
    · show reg st2.data .r13 = g 112
      rw [h13]
      exact hP.it.symm
    · show reg st2.data .r14 = g 102
      rw [h14]
      exact hA.m.regs .r14 (.var 102) rfl
    · show reg st2.data .r15 = (c883.envAt k g st2.data).base 0 + BitVec.ofInt 64 104
      rw [h15, Env.base_eq hb0']
      rfl
    · show reg st2.data .rbp = g 105
      rw [hbp, hw16]
  · -- the words
    intro w hw i hi
    rcases c883_words w hw with rfl | ⟨hw', hgo, hr0, h16, hn, hs1, hs2⟩ | ⟨l, -, hl, hlu, ho, hn, hv⟩
    · -- `IN_TASK`'s address, the site's slot
      have hsl := h.slots (48, 8, .it) (by simp [K1])
      have := ProverX64V3Clmul.BitFold.bytes_of_wordAt (x := c.X.it) hsl i hi
      show st2.data.dmem.get? ((c883.envAt k g st2.data).base 0 + BitVec.ofNat 64 (48 + i)) =
        some (Sym.byteOf (g 112) i)
      rw [Env.base_eq hb0', ← add_add_ofNat, hP.it]
      exact this
    · refine At2.word_again (B := c883) (d := st2.data) hA rfl hw' hgo (fun j hj ↦ ?_) i hi
      rw [hr0, Env.base_eq hb0]
      exact hfr _ (by omega) (by omega)
        (offSlots_K1' he (by omega) (by omega) (by omega))
    · -- a GOT slot
      have hbl : (c746.envAt k g st.data).base w.r = gotAddr l := hA.m.labels _ _ hlu
      rw [hbase, hbl, ho, hv, Nat.zero_add]
      exact got_bytes hl hr2 (by omega)
  · -- the bounds
    intro q hq
    rw [show c883.bounds = [alignFact 0 16] from rfl, List.mem_singleton] at hq
    subst hq
    exact align0 he hb0'

/-- **The dispatch** from `c746` to `c883`, or a stop, by the kit's `disp_spec` on the site's
walks, under the calls' contracts. -/
theorem disp_883 (hp : Placed WitnessProve.code k) (he : Entry c) {Sd Si Sw : Nat}
    (hSd : Sd + drainFrame + 8 ≤ c.S) (hSi : Si + 8 ≤ c.S) (hSw : Sw + 8 ≤ c.S)
    (hwake : FutexWakeSpec Sw) (hdr : FoldsDrainSpec c.rt Sd c.X.T c.X.tbs c.X.off c.X.cell)
    (hin : FoldsInlineSpec c.rt Si c.X.T c.X.tbs c.X.off c.X.cell)
    (hvt : ProveVt c.Rd c.m0.dmem foldsVt foldsTramp) (D : DispCode WitnessProve.code K1)
    (I : InlCode WitnessProve.code K1)
    (hA : At2 k c.m0 2008 (Out c) NoH c746 (P746 c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c883 (P883 c) g' st') st := by
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hA.p.p.p.run
  refine (disp_spec D I k c (nG c) Sd Si Sw (Bf1 c g) (Val1 c (yOf c g st.data.dmem) st.data)
    (Pre1 (Sd + drainFrame) c (yOf c g st.data.dmem) st.data)
    (Pre1 Si c (yOf c g st.data.dmem) st.data) hp he hSd hSi hSw hwake hvt c746 (P746 c) g st
    (fun _ ↦ False) lines (blk731 c g) σc st hA.p.p.p.run.2.1
    (fun q hq ↦ ⟨_, (buf_byte hA.p.p.p hq).2, hq⟩) (drain_conv hdr g st.data σc lines)
    (fun _ h ↦ pre1_at he hA hr h.keep h.rsp hSd) (tramp_conv hin g st.data σc lines)
    (fun _ h ↦ pre1_at he hA hr h.keep h.rsp hSi) (fun h0 ↦ val1_empty h0 g st.data σc lines)
    (head_of_c746 hA hr)).mono fun _ h ↦ h.imp_right fun ⟨_, _, hd⟩ ↦
      ⟨g, c883_of_done he hA hr hd⟩

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.disp_883

end ProverX64V3Clmul.KeccakGkr.Prove
