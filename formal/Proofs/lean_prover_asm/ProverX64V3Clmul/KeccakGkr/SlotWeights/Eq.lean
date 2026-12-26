module

public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Entry
public import ProverAsm.Runtime.Word
public import ProverX64V3Clmul.Mle.EqEval.Facts

/-!
# `slot_weights`' call of `eq_table`

`edgeEntry`: from the entry, past the slice check (else `slice_index_fail`, a stop), the call of
`eq_table` on the point past `pack_vars` (its contract `EqCall`), to the cut `eC` after it with
`EqF`: the run so far a `Run` holding `eq`'s table live, its `Vec` `(N, buf, N)` in ghosts `21` to
`23`, `buf[x] = eq(r, x)`.

- `inLim_fr`: a walk's writes in the first `128` bytes of region `0` are in the frame.
- `Area.same`: a range of the precondition keeps its bytes while only the frame changes.
- `EAt.of_agree`: an element's limbs where its bytes are kept.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverAsm.Model.KeccakGkr (Shape)
open ProverX64V3Clmul.Mle.FillTab (Disp)
open LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)

set_option Elab.async false

@[expose] public section

/-- **After `eq_table`**: the labels, the run with `eq`'s table live, the direction flag, `eq`'s
`Vec` (ghosts `21` to `23`) and its entries. -/
structure EqF [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop)
    (m0 : MachineData) (sh : Shape) (c : KeccakClaim) (g : Nat → BitVec 64) (d : MachineData) :
    Prop where
  labs : Labs g
  run : Run rt S σ X lines D m0 [(g 22, 24 * nOf sh c)] d
  df : d.df = false
  cap : g 21 = BitVec.ofNat 64 (nOf sh c)
  len : g 23 = BitVec.ofNat 64 (nOf sh c)
  ne : g 22 ≠ 0
  eqv : ∀ x < nOf sh c, EAt d.dmem (g 22 + BitVec.ofNat 64 (24 * x))
    (ProverAsm.Mle.eqWeight (rOf sh c) x)

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState}
  {Sc : Nat} {X : Disp} {lines : Nat → BitVec 64 × Nat} {D : BitVec 64 → Prop} {sh : Shape}
  {c : KeccakClaim} {pp wp : BitVec 64} {first count : Nat} {m0 d : MachineData}

omit [Kraken.Labels] in
/-- An element's limbs where its 24 bytes are kept. -/
theorem EAt.of_agree {d d' : DataMem} {a : BitVec 64} {e : E} (h : EAt d a e)
    (hs : ∀ t < 24, d'.get? (a + BitVec.ofNat 64 t) = d.get? (a + BitVec.ofNat 64 t)) :
    EAt d' a e := by
  have hw : ∀ o, o + 8 ≤ 24 → ∀ v, WordAt d (a + BitVec.ofNat 64 o) 8 v →
      WordAt d' (a + BitVec.ofNat 64 o) 8 v := fun o ho v hv ↦
    hv.of_agree fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hs _ (by omega)
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, hw 8 (by decide) _ h1, hw 16 (by decide) _ h2⟩
  have := hw 0 (by decide) _ (by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- **A range of the precondition keeps its bytes** while memory changes only in the frame. -/
theorem Area.same (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    {a : BitVec 64} {n : Nat}
    (h : Area S σ D m0 a n) (hs : SameOutside m0.dmem d.dmem (Fr m0)) {i : Nat} (hi : i < n) :
    d.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) := by
  refine hs _ fun hf ↦ ?_
  have hst := h.2.2.1
  have hnw := h.2.1
  have hT := hpre.rt.1.1
  have htop := hpre.rt.1.2.1
  unfold Apart at hst
  unfold NoWrap at hnw
  rw [stack_toNat hpre] at hst
  unfold Fr at hf
  rw [inRange_num (toNat_sub_of_le (by unfold frameBytes at *; omega))
    (by unfold frameBytes at *; omega), toNat_add_of_lt (by omega)] at hf
  unfold frameBytes at *
  omega

/-- A word of a range of the precondition, while memory changes only in the frame. -/
theorem Area.wordAt (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    {a : BitVec 64} {n : Nat}
    (h : Area S σ D m0 a n) (hs : SameOutside m0.dmem d.dmem (Fr m0)) {o v : Nat} (ho : o + 8 ≤ n)
    (hw : WordAt m0.dmem (a + BitVec.ofNat 64 o) 8 v) : WordAt d.dmem (a + BitVec.ofNat 64 o) 8 v :=
  hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Area.same hpre h hs (by omega)

omit [Kraken.Labels] in
/-- **A walk's writes in the first `128` bytes of region `0`** are in the frame. -/
theorem inLim_fr {cu : Cut} (hc : cu.rs[0]? = some (17, 136)) {g : Nat → BitVec 64}
    (hfix : Fixed m0 frameBytes g) (hT : frameBytes ≤ (rspOf m0).toNat) {dd : MachineData}
    {ret : BitVec 64} {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 128)
    {a : BitVec 64} (h : InLim (cu.env g dd ret) lim a) : Fr m0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨hq0, hq1⟩ := hl q hq
  have hb' : (cu.regions g)[0]? = some (g 17, 136) := by rw [Cut.regions_get, hc]; rfl
  change (cu.regions g)[q.1]? = some (b, sz) at hb
  rw [hq0, hb'] at hb
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
  have h17 := hfix.base_eq
  have hlt := (rspOf m0).isLt
  unfold Fr
  rw [← h17, inRange_num rfl (by rw [h17, toNat_sub_of_le hT]; unfold frameBytes at *; omega)]
  unfold frameBytes
  omega

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState}
  {Sc : Nat} {X : Disp} {lines : Nat → BitVec 64 × Nat} {D : BitVec 64 → Prop}
  {sh : Shape} {c : KeccakClaim} {pp wp : BitVec 64} {first count : Nat} {m0 : MachineData}


omit [Host] in
/-- `x << 3`. -/
theorem shl3_eval (x : BitVec 64) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 3) = BitVec.ofNat 64 (8 * x.toNat) := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 3) = 3 := by decide
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, hc, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat]
  omega

/-- **From the entry to `eq_table`'s return**: past the slice check (else a stop), `eq_table`'s
contract at the call, then the cut after it. -/
theorem edgeEntry (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hp : Placed OpenSlotWeights.code k)
    (heq : EqCall rt S σ X lines D m0 sh c pp)
    {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 frameBytes (Out S σ D m0) NoH entryC (PE m0) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k m0 frameBytes (Out S σ D m0) NoH eC
        (EqF rt S σ X lines D m0 sh c) g' st' (rtRel (SwRel σ X lines))) st := by
  obtain ⟨hlab, hdf, hso0⟩ := hA.p
  have hT := hpre.rt.1.1
  have htop := hpre.rt.1.2.1
  have hT' : frameBytes ≤ (rspOf m0).toNat := by unfold frameBytes at *; omega
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 frameBytes := hA.fixed.base_eq
  have h17n : (g 17).toNat = (rspOf m0).toNat - frameBytes := by rw [h17, toNat_sub_of_le hT']
  have hvars : (entryC.envAt k g st.data).vars = g := rfl
  have hr0 : (entryC.envAt k g st.data).regions[0]? = some (g 17, 136) := by
    show (entryC.toCut.regions g)[0]? = _
    rw [Cut.regions_get]; rfl
  have hb0 : (entryC.envAt k g st.data).base 0 = g 17 := by simp [Env.base, hr0]
  have hb2 : (entryC.envAt k g st.data).base 2 = reg m0 .rcx := by
    show (((entryC.toCut.regions g)[2]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get]
    exact hA.fixed.regs .rcx
  refine At2.walk hp hA wEntry ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- The slice check fails: `slice_index_fail`.
    have hS : At2 k m0 frameBytes (Out S σ D m0) NoH sC (fun _ _ ↦ True)
        (gOf [] (entryC.envAt k g st.data)) st' (rtRel (SwRel σ X lines)) :=
      hA.toRel.nextF (B := sC) hm (by rw [hpc]; rfl) ok_entry_fail.1 (fresh2_none (Nat.le_of_eq rfl)) (fun q hq ↦ by cases hq)
        (fun q hq ↦ by cases hq)
        (fun a h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_entry_fail.2 (h.elim id False.elim)))
        trivial
    exact At2.walk hp hS wS ⟨rfl, trivial⟩
      ⟨fun st'' ⟨_, _, hpc'⟩ ↦ .done _ (.inl ⟨_, by simp [stopEntries], hpc'.1⟩), trivial⟩
  -- The call of `eq_table`.
  have hcl := hpre.claim
  have hpl : (entryC.envAt k g st.data).load 2 16 8 = BitVec.ofNat 64 c.point.length :=
    ProverX64V3Clmul.Mle.EqEval.load_of_wordAt'
      (by rw [hb2]; exact Area.wordAt hpre hpre.claimA hso0 (o := 16) (by decide) hcl.pLen)
  have hpp : (entryC.envAt k g st.data).load 2 8 8 = pp := by
    rw [ProverX64V3Clmul.Mle.EqEval.load_of_wordAt'
      (by rw [hb2]; exact Area.wordAt hpre hpre.claimA hso0 (o := 8) (by decide) hcl.pPtr)]
    simp
  have h4 : g 4 = BitVec.ofNat 64 sh.nLog := (hA.fixed.regs .rsi).trans hpre.nLog
  have hnl := hpre.nLogLt
  have hlenp : 24 * c.point.length ≤ 2 ^ 64 := by
    have := hpre.pointA.2.1
    unfold NoWrap at this
    omega
  have hc1 : (SBool.cmp .ult .W64 (.load 2 16 8) pvS).eval (entryC.envAt k g st.data) = false := hc.1
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, pvS, BinOp.apply, ext_W64, hvars, hpl,
    h4, BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat, h64] at hc1
  have hpv : sh.packVars = sh.nLog - 4 := rfl
  have hn4 : 4 ≤ sh.nLog ∧ sh.packVars ≤ c.point.length := by
    rw [hpv]; rw [h64] at hnl hlenp; omega
  have hrl : (rOf sh c).length = c.point.length - sh.packVars := List.length_drop
  have hpvE : pvS.eval (entryC.envAt k g st.data) = BitVec.ofNat 64 sh.packVars := by
    apply BitVec.eq_of_toNat_eq
    simp only [pvS, Sym.eval, BinOp.apply, low_W64, ext_W64, hvars, h4, BitVec.toNat_add,
      BitVec.toNat_ofNat, h64]
    rw [h64] at hnl hlenp
    omega
  -- The callee's registers.
  have hrsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 frameBytes := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ ok_entry.2.2.2.2.2.2, ← h17]
    show (entryC.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrdi1 : reg st1.data .rdi = g 17 + 40#64 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ ok_entry.2.2.2.2.2.1]
    show (entryC.envAt k g st.data).base 0 + BitVec.ofInt 64 40 = _
    rw [hb0]; rfl
  have hrdx1 : reg st1.data .rdx = BitVec.ofNat 64 (rOf sh c).length := by
    show st1.data.regs.get64 .rdx = _
    rw [hm.regs .rdx _ ok_entry.2.2.2.2.1]
    simp only [rdxS, Sym.eval, BinOp.apply, low_W64, ext_W64, hpl, hpvE, hrl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h64]
    rw [h64] at hlenp
    omega
  have hrsi1 : reg st1.data .rsi = pp + BitVec.ofNat 64 (24 * sh.packVars) := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ ok_entry.2.2.2.1]
    simp only [rsiS, Sym.eval, hpp, hpvE, BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 3#64 = 3 from by decide]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_ofNat, h64]
    rw [h64] at hlenp
    omega
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hso1 : SameOutside m0.dmem st1.data.dmem (Fr m0) :=
    (hso0.trans (hm.sameOutside_within hA.wf ok_entry.2.1)).mono fun a h ↦ h.elim id
      (inLim_fr (cu := entryC.toCut) rfl hA.fixed hT' (by simp [lim0]))
  have hPc : EqCallPre rt S σ D m0 sh c pp st1.data := by
    refine ⟨RtPre.of_push (j := frameBytes) hpre.rt hrsp1 hk1 hso1, by rw [hm.df]; exact hdf,
      ?_, by rw [hrdi1, hrsp1, ← h17], hrdx1, by rw [hrl]; exact hpre.eqLen, hn4.2, hrsi1, ?_,
      hso1, hk1, hrsp1⟩
    · rw [hrsp1, toNat_sub_of_le hT']
      have := hpre.rsp16
      unfold frameBytes at *
      omega
    · intro i hi
      have hi' : sh.packVars + i < c.point.length := by rw [hrl] at hi; omega
      have he := hcl.point (sh.packVars + i) hi'
      rw [hrsi1, List.getElem_drop, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
      refine EAt.of_agree he fun t ht ↦ ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact Area.same hpre hpre.pointA hso1 (by omega)
  -- `eq_table`'s contract, then the cut after it.
  have hstk := hpre.rt.1
  have hfr40 : ∀ p, InRange (g 17 + 40#64) 24 p → Fr m0 p ∧ (g 17).toNat + 40 ≤ p.toNat ∧
      p.toNat < (g 17).toNat + 64 := fun p hp ↦ by
    have hl := (rspOf m0).isLt
    rw [inRange_num (toNat_add_of_lt (by rw [h17n]; unfold frameBytes at *; omega))
      (by rw [h17n]; unfold frameBytes at *; omega)] at hp
    refine ⟨?_, by omega, by omega⟩
    unfold Fr
    rw [← h17, inRange_num rfl (by rw [h17n]; unfold frameBytes at *; omega)]
    unfold frameBytes
    omega
  refine Eventually.mono (At2.callS (Stp := AtStop) (hA.toRel (rel := rtRel (SwRel σ X lines))) hm hpc heq hPc rfl ok_entry.1
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data S a ∨ D a ∨ (st1.data.dmem.get? a).isNone)
    fun st2 hq ↦ ?_) fun _ h ↦ h.elim (fun h ↦ .inr ⟨_, h⟩) .inl
  obtain ⟨hsv, hdf2, σ', buf, hf2, hw0, hw8, hw16, hval, hbne, -, hlive, hown, hkeep, l', hdisp, hnew,
    hnb, harr⟩ := hq
  rw [hrdi1] at hw0 hw8 hw16 hf2
  have hg : ∀ j, j ≠ 21 → j ≠ 22 → j ≠ 23 →
      gC [] [] eqRes (entryC.envAt k g st.data) st2.data j = g j := fun j h1 h2 h3 ↦ by
    simp [gC, eqRes, sv, Sym.eval, hvars, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  have hgw : ∀ (j o : Nat), (0, o, j) ∈ eqRes →
      gC [] [] eqRes (entryC.envAt k g st.data) st2.data j =
        word st2.data.dmem (g 17 + BitVec.ofNat 64 o) := by
    intro j o hj
    simp only [eqRes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hj
    rcases hj with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> simp [gC, eqRes, hb0]
  have ha48 : g 17 + 40#64 + 8#64 = g 17 + BitVec.ofNat 64 48 := by rw [BitVec.add_assoc]; rfl
  have ha56 : g 17 + 40#64 + 16#64 = g 17 + BitVec.ofNat 64 56 := by rw [BitVec.add_assoc]; rfl
  rw [ha48] at hw8
  rw [ha56] at hw16
  have g21 := (hgw 21 40 (by simp [eqRes])).trans (word_of_wordAt hw0)
  have g22 : gC [] [] eqRes (entryC.envAt k g st.data) st2.data 22 = buf :=
    (hgw 22 48 (by simp [eqRes])).trans ((word_of_wordAt hw8).trans (by simp))
  have g23 := (hgw 23 56 (by simp [eqRes])).trans (word_of_wordAt hw16)
  have hscr : ∀ p, scratch st1.data S p → scratch m0 (S + frameBytes) p ∧
      InRange (rspOf m0 - BitVec.ofNat 64 (S + frameBytes)) S p := fun p hp ↦
    scratch_below hT hrsp1 hp
  refine ⟨⟨fun a ha ↦ hf2.2.2.2.1 a fun h ↦ ha ?_, fun a h ↦ ?_, fun r b n hb i hi h ↦ ?_,
      hf2.1.map_rt fun q h ↦ ⟨h.elim .inl fun h ↦ .inr (.inr (.inl (oldLine_d hpre h))), .inl h⟩,
      hsv.1⟩, (fun q hq ↦ by cases hq), fresh2_none (Nat.le_of_eq rfl), (fun q hq ↦ by cases hq),
    (fun q hq ↦ by cases hq),
    fun a h ↦ .inl (covered_all (gC_gok _ _ _ _ _) ok_entry.2.2.1 (h.elim id False.elim)), ?_⟩
  · -- The callee's writes: the `Vec` in the frame, its footprint.
    rcases h with h | (h | h | h) | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · obtain ⟨-, h1, h2⟩ := hfr40 a h
      exact .inl ⟨(0, 40, 64), List.mem_singleton_self _, g 17, 136, hr0, h1, h2⟩
    · exact .inr (.inl (.inr (.inr (.inl h))))
    · exact .inr (.inl (.inr (.inr (.inl (oldLine_d hpre h)))))
    · exact .inr (.inl (.inr (.inr (.inr h))))
  · -- The footprint is outer memory or was unmapped at the entry.
    rcases h with h | h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl (hscr a h).2))
    · exact .inl (.inr (.inr h))
    · exact .inr (isNone_of_kept hk1 h)
  · -- The footprint misses the cut's regions.
    have hout := hA.outer r b n hb (by simp [entryC, Cut2.entry]) i hi
    rcases h with h | h | h | h
    · exact hout (.inl h)
    · exact hout (.inr (.inl (hscr _ h).2))
    · exact hout (.inr (.inr h))
    · exact not_isNone_of_isSome (hm.kept_ro hA.wf _ (hA.wf.mapped r b n hb i hi)) h
  · -- The facts after the call.
    have f1 : Frame rt σ σ (Fr m0) (fun _ ↦ False) m0 st1.data :=
      Frame.of_writes hpre.rt hk1 hso1 fun p hp ↦ frame_scratchRet hstk hp
    -- Workers may have started.
    have harr0 : 2 ≤ X.T → CallSince X.T X.p X.wp [] σ lines m0.dmem σ' l' st2.data.dmem := fun hT ↦
      (hpre.disp.since_write hT hk1 fun q hq ↦ hso1 q fun hf ↦ hpre.stackX q (frame_scratchRet hstk hf) hq).trans (harr.1 hT)
    -- `buf`'s bytes were the runtime's or unmapped at the entry.
    have hown0 : ∀ i < 24 * nOf sh c, σ.own (buf + BitVec.ofNat 64 i) ∨
        (m0.dmem.get? (buf + BitVec.ofNat 64 i)).isNone := fun i hi ↦
      (hown i hi).imp_right (isNone_of_kept hk1)
    refine ⟨⟨?_, ?_, ?_⟩, ⟨σ', l', (f1.trans hf2).mono (fun p hp ↦ ?_) (fun p hp ↦ ?_), ?_,
      fun p hp ↦ oldLine_d hpre hp, hkeep, ?_, hdisp, fun i hi p hp ↦ ?_, ?_, harr0⟩, hdf2,
      g21, g23, by rw [g22]; exact hbne, by rw [g22]; exact hval⟩
    · rw [hg 18 (by decide) (by decide) (by decide)]; exact hlab.malloc
    · rw [hg 19 (by decide) (by decide) (by decide)]; exact hlab.free
    · rw [hg 20 (by decide) (by decide) (by decide)]; exact hlab.table
    · rcases hp with hp | hp | hp | hp
      · exact .inl (frame_scratch hstk hp)
      · exact .inl (hscr p hp).1
      · exact .inl (frame_scratch hstk (hfr40 p hp).1)
      · exact .inr (.inr hp)
    · exact hp.elim False.elim id
    · intro b hb
      rw [List.mem_singleton] at hb
      subst hb
      refine ⟨by rw [g22]; exact hlive, fun p hp ↦ ?_⟩
      rw [g22] at hp
      rw [inRange_eq hp]
      exact (hown0 _ hp).elim .inl fun h ↦ .inr (.inl h)
    · -- `buf`'s block is none of the entry's live blocks.
      intro b hb b' hb' hpos hnl he
      rw [List.mem_singleton] at hb
      subst hb
      have h0 : 0 < 24 * nOf sh c := by
        have := hpos
        rw [← he] at this
        exact this
      have := hown0 0 h0
      rw [BitVec.add_zero] at this
      refine live_first hpre hb' hpos hnl ?_
      rw [← he, g22]
      exact this.elim .inl fun h ↦ .inr (.inl h)
    · rcases hnew i hi p hp with h | h | h
      · exact .inl h
      · exact .inr (.inl (isNone_of_kept hk1 h))
      · exact .inr (.inr h)
    · -- `buf`'s bytes are none of the shared ones.
      intro b hb p hp hs
      rw [List.mem_singleton] at hb
      subst hb
      rw [g22] at hp
      rcases Mle.FillTab.Disp.shared_iff.mp hs with hf | ⟨i, hi, hin⟩
      · have hs0 : X.Shared lines m0.dmem p := Mle.FillTab.Disp.shared_iff.mpr
          (.inl (Mle.FillTab.Disp.fixed_since (fun hT ↦ .of_since (harr0 hT) hpre.disp.thr) hf))
        obtain ⟨j, hj, rfl⟩ := Mle.EqTabSer.eq_add_of_inRange hp
        rcases hown0 j hj with h | h
        · exact (hpre.disp.own _ hs0).1 h
        · exact not_isNone_of_isSome (hpre.disp.mapped _ hs0) h
      · exact hnb i hi p hin hp

end

end ProverX64V3Clmul.KeccakGkr.SlotWeights
