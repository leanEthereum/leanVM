module

public import ProverAsm.Commit.X64.Ood.Eval
public meta import ProverAsm.Commit.X64.Ood.Walks

/-!
# `ood_sample` from `sample_vec`'s return to `mle_eval_par`'s (`cS` to `cM`)

The walk `wS` writes the callees' return slot and the words at `480` and `512`, and calls `mle_eval_par`
(`cS_step`). Its precondition holds there (`Ood.Eval.mle_pre`); it returns at `cM` with `PM` (`me_call`): the value
at `1344(%rsp)`, its limbs the cut's ghosts 20 to 22, the runtime as after code that dispatches since the start, the
`ProverState`, the round constants and the point's `Vec` and block as they were (the call writes only its result,
`IN_TASK`, which it clears again, and what code that dispatches may write).
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (ProverStateAt)
open ProverAsm.Contract.Commit.MleEvalPar
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

public section

/-- A byte that holds `0` as a 1-byte word. -/
theorem get_of_wordAt1 {d : DataMem} {a : BitVec 64} (h : WordAt d a 1 0) : d.get? a = some 0 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h.1 0 (by decide))
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hv
  have hw : wordOf d a 1 = v.toNat := by
    simp only [ProverAsm.Runtime.wordOf, List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hv]
    rfl
  rw [hv]
  congr 1
  apply UInt8.toNat.inj
  rw [← hw, h.2]
  rfl

/-- `mle_eval_par`'s value at the challenges is the value `ood_sample` sends. -/
theorem mleValue_eq (sponge : Sponge) (stack : List K) (m0 : MachineData) :
    mleValue stack (zOf sponge m0).1 = valOf sponge stack m0 := by
  have key : ∀ {n} (_ : (zOf sponge m0).1.length = n), mleValue stack (zOf sponge m0).1 =
      mleK (Array.ofFn (n := 2 ^ n) fun i ↦ stack.getD i.val 0) (zOf sponge m0).1 := by
    intro n hn
    subst hn
    rfl
  exact key (sampledN_length _ _)

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {sponge : Sponge} {proof : List UInt8}
  {buf : BitVec 64} {cap0 : Nat} {stack : List K} {m0 : MachineData}

/-- **A byte that code that dispatches may write at a call from the fragment** (entered at the frame's base with
`Sr + 8 ≤ S` bytes, the runtime at `σ` owning only what the start's owned or what was not data memory then) is none
that was data memory at the start, none of the runtime's then, not below the frame, not the pool's and in no
worker's scratch. -/
theorem notDM1 (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    {Sr : Nat} (hSr : Sr + 8 ≤ S) {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : Fragment.RtF rt σ0 T sc m0 σ d) (hD : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d)
    (hrsp : rspOf d = Fragment.fragBase m0) (hk : KeptRel (rl0 σ0 T sc) m0.dmem d.dmem) {q : BitVec 64}
    (hm : (m0.dmem.get? q).isSome) (ho : ¬ σ0.own q)
    (hb : ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) q) (hp : ¬ (PoolMem pool wp T m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q))
    (hs : ¬ InRegions (sc.regions T) q) : ¬ DispatchMem Sr σ pool wp T sc d q := by
  have hstk := h.2.2.2.1.1
  have hown : ¬ σ.own q := fun h' => (hrt.2.2.2.1 q h').elim ho fun hu => by
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at hm
    cases hm
  have hmd : ¬ (d.dmem.get? q).isNone := fun hn => by
    have := hk.getRt (fun h' => h'.elim ho fun hb => hs (blocks_regions hb)) hm
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this
  rintro (h1 | h1 | h1 | h1 | ⟨i, hi, h1⟩ | h1 | h1)
  · exact hb (Fragment.callee_scratch hstk hSr hrsp h1).1
  · exact hown h1
  · exact hmd h1
  · exact hp (pool_back hD h1)
  · exact hs (inScratch_regions hi h1)
  · exact hown h1
  · exact hmd h1

/-- A frame byte is none below the frame, not the pool's and in no worker's scratch. -/
theorem frame_facts (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    (hS8 : 8 ≤ S) {q : BitVec 64} (hq : Fragment.InFrag m0 2888 q) :
    (m0.dmem.get? q).isSome ∧ ¬ σ0.own q ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) q ∧
      ¬ (PoolMem pool wp T m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q) ∧ ¬ InRegions (sc.regions T) q := by
  have hF := h.2.2.1
  have hstk := h.2.2.2.1.1
  refine ⟨hF.isSome hstk hS8 hq, (hF.byte hq).1, hF.not_below hstk hq, fun hp => ?_, (hF.byte hq).2⟩
  exact (pool_facts h hp).2.2.2.2 ⟨_, List.mem_append_right _ List.mem_cons_self, hq⟩

/-- A byte of `OodPre`'s regions is none below the frame, not the pool's and in no worker's scratch. -/
theorem arg_facts (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    {r : BitVec 64 × Nat} (hr : r ∈ argRegions m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel))
    {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ σ0.own q ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) q ∧ ¬ (PoolMem pool wp T m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q) ∧
      ¬ InRegions (sc.regions T) q := by
  have hreg := ood_regs h
  obtain ⟨-, -, -, hRt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsp,
    -⟩ := id h
  have hstk := hRt.1
  have hoff := (hreg r hr).1
  have hsub := Fragment.sub_toNat hstk.1
  have hnwS : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap; rw [hsub]; have := hstk.1; have := hstk.2.1; omega
  have hrs : InRegions (argRegions m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) ++ proveOodLoc.frame m0) q :=
    ⟨r, List.mem_append_left _ hr, hq⟩
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hoff.1 hq
  exact ⟨(hreg r hr).2.1 i hi, fun hb => Fragment.not_apart hoff.1 hnwS hq
      (ProverAsm.Transcript.X64Tier.InRange.mono hb (by omega)) hoff.2,
    fun hp => (reads_late_off h (hp.imp_left fun hp => .inl (.inl hp))).2.2 hrs, fun hs => hsp _ hs hrs⟩

/-- **The arguments and the read-only regions are apart from `IN_TASK`'s byte.** -/
theorem it_apart (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    {r : BitVec 64 × Nat} (hr : r ∈ proveOodLoc.regions m0 buf cap0 stack.length ++
      argRo (addrOf inTaskTlsIndexLabel)) :
    Apart r.1 r.2 (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 := by
  -- `IN_TASK`'s byte is writable: apart from a read-only region (`RegionsRo.cross`), and from the arguments, before
  -- it in `argW`
  have hR := ood_ro h
  rcases List.mem_append.mp hr with hr | hr
  · exact (List.pairwise_append.mp hR.pw).2.2 r hr _ (List.mem_singleton_self _)
  · exact hR.cross (r := (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)) hr
      (List.mem_append_right _ (List.mem_singleton_self _))

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {sponge : Sponge} {proof : List UInt8}
  {buf : BitVec 64} {cap0 : Nat} {stack : List K} {m0 : MachineData}

/-- **`wS` to `mle_eval_par`'s call.** -/
theorem cS_step (hp : Placed code k) {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H cS P g st rel) {R : MachineState → Prop}
    (hme : ∀ st1 : MachineState, Match (cS.envAt k g st.data) wS.S0 st1.data →
      st1.pc = Kraken.Labels.label! mleEvalParLabel → retOf st1.data = Host.addrOf (k + 3690) →
      Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe) R st :=
  At2.walk (cuts := cuts) (jt := jt) hp hA wS ⟨rfl, trivial⟩
    ⟨fun s h => hme s h.1 h.2.2.1 h.2.2.2, trivial⟩


omit [Host] in
/-- The bytes of `E` words, twenty-four each. -/
theorem es_length (xs : List E) : (xs.flatMap E.toBytes).length = 24 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.length_append, List.length_map,
      List.length_range]
    omega

omit [Host] in
/-- A byte of the result's limb at offset `o` of the frame region. -/
theorem limb_addr (m0 : MachineData) {o : Nat} (ho : 1352 ≤ o) (t : Nat) :
    Fragment.fragBase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 t = frameAt m0 1344 + BitVec.ofNat 64 (o - 1352 + t) := by
  rw [Fragment.fragBase_add m0 (j := o) (by omega)]
  show off (rspOf m0) (o - 8) + _ = off (rspOf m0) 1344 + _
  rw [off_add, off_add, show o - 8 + t = 1344 + (o - 1352 + t) by omega]

/-- **`mle_eval_par`'s call to `cM`**: from `wS`'s leaf at the call, `mle_eval_par`'s contract (with `Sr + 8 ≤ S`
bytes of stack) returns at `cM` with `PM`, or the run stops. -/
theorem me_call (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    (hS8 : 8 ≤ S) (hSr : Sr + 8 ≤ S) (hmle : MleEvalParSpec rt Sr cell (sc.tbs 0) sc.off)
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) cS
      (PS rt σ0 T pool wp cell sc sponge proof buf cap0 m0) g st (rl0 σ0 T sc))
    (hm : Match (cS.envAt k g st.data) wS.S0 st1.data)
    (hpc : st1.pc = Kraken.Labels.label! mleEvalParLabel) (hret : retOf st1.data = Host.addrOf (k + 3690)) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) cM
      (PM rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0) (gC [] [] resV (cS.envAt k g st.data) st2.data)
        st2 (rl0 σ0 T sc) ∨ AtStop st2) st1 := by
  obtain ⟨hdf0, σ, p, zcap, zp, hrt0, hD0, hps0, hvec0, hzc0, hzp0, hlive, hzb, hbufK⟩ := hA.p
  have hreg := ood_regs h
  obtain ⟨-, -, hF, hRt, -, -, -, -, hrc, -, -, ⟨capP, hcapP, -, -, -, hc63, -⟩, hcap0, -, -, -, hlive0, -, -,
    hslen, -, -, hL1, hL63, -, -, -, hapF, hsp, -, -⟩ := id h
  have hro := ood_rodata h
  have hc63' : cap0 < 2 ^ 63 :=
    (Bus.X64.wordAt_of_usizeAt hcapP).2.symm.trans (Bus.X64.wordAt_of_usizeAt hcap0).2 ▸ hc63
  have hstk : StackOk m0 S := hRt.1
  have hnwF : NoWrap (rspOf m0) 2888 := hF.2.1
  have hnwS : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap; rw [Fragment.sub_toNat hstk.1]; have := hstk.1; have := hstk.2.1; have := (rspOf m0).isLt; omega
  have hfa : ∀ o, o < 2888 → (frameAt m0 o).toNat = (rspOf m0).toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by unfold NoWrap at hnwF; omega)
  have h0 : (cS.envAt k g st.data).regions[0]? = some (Fragment.fragBase m0, 2896) :=
    Fragment.region0 hA (size := 2888) rfl st.data
  have hb0 : (cS.envAt k g st.data).base 0 = Fragment.fragBase m0 := Env.base_eq h0
  obtain ⟨rdi, rsi, rdx, rcx, r8, rsp⟩ := wS_regs
  obtain ⟨hok, -, hwr⟩ := wS_ok
  have hrsp : rspOf st1.data = Fragment.fragBase m0 := by
    have := hm.regs _ _ rsp
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact this.trans (BitVec.add_zero _)
  have hrdi : reg st1.data .rdi = frameAt m0 1344 := by
    have := hm.regs _ _ rdi
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact this.trans (Fragment.fragBase_add m0 (j := 1352) (by omega))
  have hk1 : KeptRel (rl0 σ0 T sc) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hs1 := hm.sameOutside_within hA.wf hwr
  have hinF : ∀ a, InLim (cS.envAt k g st.data) limS a → Fragment.InFrag m0 2888 a := fun a ha =>
    Fragment.inFrag_of_inLim h0 hF.noWrap (by decide) ha
  -- the walk's writes: the return slot and the words at `480` and `512`
  have hlimS : ∀ a, InLim (cS.envAt k g st.data) limS a →
      InRange (Fragment.fragBase m0) 8 a ∨ InRange (frameAt m0 480) 40 a := by
    rintro a ⟨q, hq, hrest⟩
    simp only [limS, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl (retSlot_of_inLim hF.1 hnwF h0 ⟨_, List.mem_singleton_self _, hrest⟩)
    · exact .inr (ProverAsm.Transcript.X64Tier.InRange.mono
        (slot_of_inLim (o := 480) (n := 8) hF.1 hnwF h0 (by decide) ⟨_, List.mem_singleton_self _, hrest⟩)
        (by decide))
    · have h512 := slot_of_inLim (o := 512) (n := 8) hF.1 hnwF h0 (by decide) ⟨_, List.mem_singleton_self _, hrest⟩
      refine .inr ?_
      rw [inRange_iff (by rw [hfa 512 (by decide)]; unfold NoWrap at hnwF; omega), hfa 512 (by decide)] at h512
      rw [inRange_iff (by rw [hfa 480 (by decide)]; unfold NoWrap at hnwF; omega), hfa 480 (by decide)]
      omega
  have h480F : (frameAt m0 480, 40) ∈ proveOodLoc.frame m0 := by simp [proveOodLoc]
  -- a byte of `OodPre`'s regions is none the walk writes
  have hwalkA : ∀ r ∈ argRegions m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel), ∀ q, InRange r.1 r.2 q →
      ¬ InLim (cS.envAt k g st.data) limS q := fun r hr q hq hw => by
    rcases hlimS q hw with h1 | h1
    · exact retSlot_not h hS8 hr hq h1
    · exact hapF q ⟨_, h480F, h1⟩ ⟨r, hr, hq⟩
  have hrt1 : Fragment.RtF rt σ0 T sc m0 σ st1.data :=
    Fragment.RtF.walk hF hstk hS8 hA rfl hrt0 hm (by decide) hwr
  have hnoF : ∀ q, Fragment.InFrag m0 2888 q → ¬ σ.own q := fun q hq ho =>
    (hrt0.2.2.2.1 q ho).elim (frame_facts h hS8 hq).2.1 fun hu => by
      have := (frame_facts h hS8 hq).1
      unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
  have hD1 : DispatchRt rt σ0 σ pool wp cell T sc [] sc.lines m0 st1.data :=
    hD0.keep (hm.kept_ro hA.wf) hs1 (fun q hq => ⟨hnoF q (hinF q hq), fun hr => by
        have ho := reads_late_off h (poolReads_back hD0 hr)
        rcases hlimS q hq with h1 | h1
        · exact ho.2.1 (retSlot_scratchRet hstk hS8 hF.1 h1)
        · exact ho.2.2 ⟨_, List.mem_append_right _ h480F, h1⟩⟩)
      fun l hl i hi hw => hF.gotApart l hl i hi (hinF _ hw)
  have hsame1 : ∀ q, (m0.dmem.get? q).isSome → ¬ DispatchMem S σ0 pool wp T sc m0 q → ¬ SlotW m0 q →
      st1.data.dmem.get? q = m0.dmem.get? q := fun q hmq hdm hsl =>
    (hs1 q fun hw => hsl (slotW_of_inLim hF.1 hnwF h0 (by decide +kernel) hw)).trans (by
      by_cases hb : InRange buf cap0 q
      · exact hbufK q hb
      · exact same_cut hF hA rfl (by decide +kernel) hmq hdm hsl hb)
  -- the stack's buffer: ghost 19, the word at `160(%rsp)` the fragment does not write
  have hrsi : reg st1.data .rsi = proveOodLoc.stack m0 := by
    have hreg19 : reg st1.data .rsi = g 19 := hm.regs _ _ rsi
    have hw19 := hA.m.known ⟨0, 168, 8, .var 19⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hbytes : ∀ i < 8, m0.dmem.get? (frameAt m0 160 + BitVec.ofNat 64 i) = some (byteOf (g 19) i) := by
      intro i hi
      have hq : InRange (frameAt m0 160) 8 (frameAt m0 160 + BitVec.ofNat 64 i) :=
        ProverAsm.Transcript.X64Tier.inRange_add _ hi
      have hfr : Fragment.InFrag m0 2888 (frameAt m0 160 + BitVec.ofNat 64 i) :=
        hF.inFrag_slot (o := 160) (n := 8) (by decide) hq
      have hqN : (frameAt m0 160 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + (160 + i) := by
        rw [toNat_add_ofNat _ _ (by rw [hfa 160 (by decide)]; unfold NoWrap at hnwF; omega), hfa 160 (by decide)]
        omega
      have hrN := (rspOf m0).isLt
      have hfbN := Fragment.fragBase_toNat hF.1
      obtain ⟨hmq, ho, hbel, hpm, hsc⟩ := frame_facts h hS8 hfr
      have hS0 := hstk.1
      have hdm : ¬ DispatchMem S σ0 pool wp T sc m0 (frameAt m0 160 + BitVec.ofNat 64 i) := by
        rintro (h1 | h1 | h1 | h1 | ⟨j, hj, h1⟩ | h1 | h1)
        · unfold scratch at h1
          rw [inRange_iff (by rw [Fragment.sub_toNat hstk.1]; omega), Fragment.sub_toNat hstk.1, hqN] at h1
          omega
        · exact ho h1
        · rw [Option.isNone_iff_eq_none.mp h1] at hmq; cases hmq
        · exact hpm h1
        · exact hsc (inScratch_regions hj h1)
        · exact ho h1
        · rw [Option.isNone_iff_eq_none.mp h1] at hmq; cases hmq
      have hsl : ¬ SlotW m0 (frameAt m0 160 + BitVec.ofNat 64 i) := by
        rintro (h1 | ⟨r, hr, h1⟩)
        · rw [inRange_iff (by rw [hfbN]; omega), hfbN, hqN] at h1
          omega
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
          have hsl : s.1 + s.2 ≤ 2888 ∧ 0 < s.2 := by
            simp only [slotsO, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hs160 : 160 + 8 ≤ s.1 := by
            simp only [slotsO, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [inRange_iff (by rw [hfa s.1 (by omega)]; unfold NoWrap at hnwF; omega), hfa s.1 (by omega), hqN] at h1
          omega
      have hb : ¬ InRange buf cap0 (frameAt m0 160 + BitVec.ofNat 64 i) := fun h1 =>
        Fragment.not_apart (hRt.2.2.1.2.2 _ hlive0).2.1 (hF.noWrap : NoWrap (Fragment.fragBase m0) 2896) h1 hfr
          (hF.stackOffLive _ hlive0 : Apart buf cap0 (Fragment.fragBase m0) 2896)
      rw [← same_cut hF hA rfl (by decide +kernel) hmq hdm hsl hb]
      have := hw19 i hi
      change st.data.dmem.get? ((cS.envAt k g st.data).base 0 + BitVec.ofNat 64 (168 + i)) =
        some (byteOf (g 19) i) at this
      rw [hb0] at this
      rw [← this]
      congr 1
      rw [Fragment.fragBase_add m0 (j := 168 + i) (by omega)]
      show off (rspOf m0) 160 + BitVec.ofNat 64 i = off (rspOf m0) (168 + i - 8)
      rw [off_add, show 168 + i - 8 = 160 + i by omega]
    have hw := ProverAsm.Transcript.X64Tier.wordAt_of_bytes hbytes
    rw [hreg19]
    show g 19 = BitVec.ofNat 64 (wordOf m0.dmem (off (rspOf m0) 160) 8)
    rw [show wordOf m0.dmem (off (rspOf m0) 160) 8 = (g 19).toNat from hw.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrdx : (reg st1.data .rdx).toNat = stack.length := by
    rw [show reg st1.data .rdx = g Reg64.r14.idx from hm.regs _ _ rdx, hA.fixed.regs .r14]
    exact hslen
  -- the point's `Vec`
  obtain ⟨cap, ptr, hcapZ, hptrZ, hlenZ, hleZ, -, -, -, -, hbyZ⟩ := vecEAt_bytes hvec0
  have hcapE : cap = zcap := (Bus.X64.wordAt_of_usizeAt hcapZ).2.symm.trans hzc0.2
  have hptrE : ptr = zp := (Bus.X64.wordAt_of_usizeAt hptrZ).2.symm.trans hzp0.2
  subst hcapE hptrE
  have hrcx : reg st1.data .rcx = BitVec.ofNat 64 ptr := by
    rw [show reg st1.data .rcx = (cS.envAt k g st.data).load 0 336 8 from hm.regs _ _ rcx]
    refine ProverAsm.Transcript.X64Tier.load_of_wordAt ?_
    rw [hb0, Fragment.fragBase_add m0 (j := 336) (by omega),
      show rspOf m0 + BitVec.ofNat 64 (336 - 8) = frameAt m0 320 + 8#64 from (off_add (rspOf m0) 320 8).symm]
    exact hzp0
  have hr8 : (reg st1.data .r8).toNat = (zOf sponge m0).1.length := by
    rw [show reg st1.data .r8 = (cS.envAt k g st.data).load 0 344 8 from hm.regs _ _ r8]
    have hw : WordAt (cS.envAt k g st.data).mem0 ((cS.envAt k g st.data).base 0 + BitVec.ofNat 64 344) 8
        (zOf sponge m0).1.length := by
      rw [hb0, Fragment.fragBase_add m0 (j := 344) (by omega)]
      have := Bus.X64.wordAt_of_usizeAt hlenZ
      rwa [show off (frameAt m0 320) 16 = off (rspOf m0) (344 - 8) from off_add _ _ _] at this
    rw [ProverAsm.Transcript.X64Tier.load_of_wordAt hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenZ.1]
  have hzl : (zOf sponge m0).1.length = proveOodLoc.logN m0 := sampledN_length _ _
  have hz24 : ((zOf sponge m0).1.flatMap E.toBytes).length = 24 * (zOf sponge m0).1.length := es_length _
  have hzL : (BitVec.ofNat 64 ptr, 24 * cap) ∈ σ.live := by rw [hlive]; exact List.mem_cons_self
  have hheapF : ∀ q, InRange (BitVec.ofNat 64 ptr) (24 * cap) q → (m0.dmem.get? q).isSome → ¬ σ0.own q → False :=
    fun q hq hmq ho => by
      obtain ⟨j, hj, rfl⟩ := Fragment.off_of_inRange (hrt0.2.1.2.2 _ hzL).2.1 hq
      rcases hzb j hj with h1 | h1
      · exact ho h1
      · unfold Unm at h1
        rw [Option.isNone_iff_eq_none.mp h1] at hmq
        cases hmq
  have hbytes1 : BytesAt st1.data.dmem (BitVec.ofNat 64 ptr) ((zOf sponge m0).1.flatMap E.toBytes) :=
    ProverAsm.Transcript.X64Tier.BytesAt.keep hbyZ hs1 fun i hi hw => by
      have hfr := hinF _ hw
      rw [hz24] at hi
      exact hheapF _ (ProverAsm.Transcript.X64Tier.inRange_add _ (by omega)) (frame_facts h hS8 hfr).1
        (frame_facts h hS8 hfr).2.1
  have hpre := mle_pre h hS8 hSr (z := (zOf sponge m0).1) (by rw [hzl]; exact hL1) (by rw [hzl]; exact hL63)
    hrsp (hm.df.trans hdf0) hrdi hrsi hrdx hrcx hr8 hk1 hsame1 hrt1 hD1 hzL hzb hleZ hbytes1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hit1, -⟩ := id hpre
  have hscm := scratch_mo h
  refine At2.callS (σ := []) (res := []) (resM := resV) (p := 1) (lim := limS) (clim := [(0, 1352, 1376)]) (cp := [])
    (Rc := fun a => DispatchMem Sr σ pool wp T sc st1.data a)
    hA hm ⟨hpc, hret⟩ (hmle σ T pool wp sc stack (zOf sponge m0).1 rfl rfl) hpre rfl hok fun st2 hq => ?_
  obtain ⟨⟨σ', ⟨lines', hD2, hsv2, hdf2, hso2⟩, hit2, hval⟩, -⟩ := hq
  rw [hrdi] at hso2 hval
  rw [mleValue_eq] at hval
  -- what the call may unmap is the runtime's along the fragment, or was no data memory at the start
  have hkr : KeptRel ((rl0 σ0 T sc).map fun R a => DispatchMem Sr σ pool wp T sc st1.data a ∧ (R a ∨ Unm m0 a))
      st1.data.dmem st2.data.dmem := (SavedRel.of_contract hsv2).kept.map_rt
    (f := fun R a => DispatchMem Sr σ pool wp T sc st1.data a ∧ (R a ∨ Unm m0 a)) fun a h1 => by
      rcases h1 with h1 | h1 | ⟨i, hi, h1⟩
      · exact ⟨.inr (.inl h1), (hrt1.2.2.2.1 a h1).imp_left .inl⟩
      · exact ⟨.inr (.inr (.inl h1)), hk1.isNoneRt h1⟩
      · have hb : InRegions (sc.blocks T) a := ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, h1⟩
        exact ⟨.inr (.inr (.inr (.inr (scratchFree_of_blocks hb)))), .inl (.inr hb)⟩
  have hIT : st2.data.dmem.get? (sc.tbs 0 + addrOf inTaskDtpoffLabel) = st1.data.dmem.get? (sc.tbs 0 + addrOf inTaskDtpoffLabel) :=
    (get_of_wordAt1 hit2).trans (get_of_wordAt1 hit1).symm
  have hitM : ((sc.tbs 0 + addrOf inTaskDtpoffLabel), 1) ∈ argRegions m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hitK : ((sc.tbs 0 + addrOf inTaskDtpoffLabel), 1) ∈ KR m0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  -- what the call leaves: memory but its footprint
  have hkeep2 : ∀ q, ¬ InRange (frameAt m0 1344) 24 q → ¬ InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 q →
      ¬ DispatchMem Sr σ pool wp T sc st1.data q → st2.data.dmem.get? q = st1.data.dmem.get? q :=
    fun q h1 h2 h3 => hso2 q fun hw => hw.elim (fun hw => h3 hw.1) fun hw => hw.elim h1 h2
  -- bytes of the start's data memory none of its runtime's, nor below the frame, the pool's or a scratch
  have hdm1 : ∀ q, (m0.dmem.get? q).isSome → ¬ σ0.own q → ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) q →
      ¬ (PoolMem pool wp T m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q) → ¬ InRegions (sc.regions T) q → ¬ DispatchMem Sr σ pool wp T sc st1.data q :=
    fun q hmq ho hb hp hs => notDM1 h hSr hrt1 hD1 hrsp hk1 hmq ho hb hp hs
  -- a byte of the point's block
  have hzDM : ∀ q, InRange (BitVec.ofNat 64 ptr) (24 * cap) q → ¬ DispatchMem Sr σ pool wp T sc st1.data q := by
    intro q hq
    have hmo : ∀ q', InRange (BitVec.ofNat 64 ptr) (24 * cap) q' → (m0.dmem.get? q').isSome → ¬ σ0.own q' → False :=
      hheapF
    have hscr : ¬ scratchRet m0 S q := fun hs => by
      obtain ⟨j, hj, he⟩ := Fragment.off_of_inRange hnwS hs
      exact hmo q hq (by rw [he]; exact hstk.2.2 j hj) (hRt.2.2.2.1 q hs)
    have hown : ¬ σ.own q := fun ho => by
      obtain ⟨j, hj, rfl⟩ := Fragment.off_of_inRange (hrt1.2.1.2.2 _ hzL).2.1 hq
      exact hrt1.2.1.1 _ hzL j hj ho
    have hmd : ¬ (st1.data.dmem.get? q).isNone := fun hn => by
      obtain ⟨j, hj, rfl⟩ := Fragment.off_of_inRange (hrt1.2.1.2.2 _ hzL).2.1 hq
      have := (hrt1.2.1.2.2 _ hzL).1 j hj
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this
    rintro (h1 | h1 | h1 | h1 | ⟨i, hi, h1⟩ | h1 | h1)
    · exact hscr (Fragment.callee_scratchRet hstk hSr hrsp (ProverAsm.Transcript.X64Tier.InRange.mono h1
        (Nat.le_add_right _ _)))
    · exact hown h1
    · exact hmd h1
    · have hp0 := pool_facts h (pool_back hD1 h1)
      exact hmo q hq hp0.1 hp0.2.2.1
    · exact hmo q hq (hscm q (inScratch_regions hi h1)).1 (hscm q (inScratch_regions hi h1)).2
    · exact hown h1
    · exact hmd h1
  -- a byte of the regions the fragment keeps: as at the start, and kept by the call
  have hKR2 : ∀ r ∈ KR m0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel), r ≠ ((sc.tbs 0 + addrOf inTaskDtpoffLabel), 1) →
      ∀ q, InRange r.1 r.2 q → st2.data.dmem.get? q = m0.dmem.get? q := fun r hr hne q hq => by
    have hrA := kr_arg (buf := buf) (cap0 := cap0) hr
    obtain ⟨hmq, ho⟩ := kr_mo h ⟨r, hr, hq⟩
    obtain ⟨h1, h2, -⟩ := kr_off h hS8 ⟨r, hr, hq⟩ hmq
    obtain ⟨-, hb, hp, hs⟩ := arg_facts h hrA hq
    refine (hkeep2 q (fun h' => hapF q ⟨_, List.mem_map.mpr ⟨(1344, 24), by decide, rfl⟩, h'⟩ ⟨r, hrA, hq⟩) (fun h' => ?_)
      (hdm1 q hmq ho hb hp hs)).trans (hsame1 q hmq h1 h2)
    -- `IN_TASK`'s byte is apart from the other regions the fragment keeps
    have hpre' : r ∈ proveOodLoc.regions m0 buf cap0 stack.length ++ argRo (addrOf inTaskTlsIndexLabel) := by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact (List.mem_append.mp (mem_rwRo (A := []) hr)).elim (fun h1 => absurd (List.mem_singleton.mp h1) hne)
          (List.mem_append_right _)
    exact Fragment.not_apart (hreg r hrA).1.1 (hreg _ hitM).1.1 hq h' (it_apart h hpre')
  have h1344F : (frameAt m0 1344, 24) ∈ proveOodLoc.frame m0 := List.mem_map.mpr ⟨(1344, 24), by decide, rfl⟩
  have hOR : ∀ a, InRegions (oodRegions m0) a → Fragment.InFrag m0 2888 a := by
    rintro a ⟨r, hr, hin⟩
    rw [oodRegions, List.mem_singleton] at hr
    subst hr
    exact hin
  have hFDM : ∀ q, Fragment.InFrag m0 2888 q → ¬ DispatchMem Sr σ pool wp T sc st1.data q := fun q hq => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := frame_facts h hS8 hq
    exact hdm1 q h1 h2 h3 h4 h5
  have hpsA : (proveOodLoc.ps m0, 288) ∈ proveOodLoc.regions m0 buf cap0 stack.length ++
      ProverAsm.Statement.tableRegions oodTables ++ vtR ++ [rcR] :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
  have hbufA : (buf, cap0) ∈ proveOodLoc.regions m0 buf cap0 stack.length ++
      ProverAsm.Statement.tableRegions oodTables ++ vtR ++ [rcR] :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hpreA : ∀ {r}, r ∈ proveOodLoc.regions m0 buf cap0 stack.length ++
      ProverAsm.Statement.tableRegions oodTables ++ vtR ++ [rcR] →
      r ∈ argRegions m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) := fun hr =>
    List.mem_append_left _ (List.mem_append_left _ hr)
  -- a byte of `OodPre`'s regions but `IN_TASK`'s and the `tls_index`, data memory at the start: none the call writes
  have hargF2 : ∀ r ∈ proveOodLoc.regions m0 buf cap0 stack.length ++ ProverAsm.Statement.tableRegions oodTables ++
      vtR ++ [rcR], ∀ q, InRange r.1 r.2 q → (m0.dmem.get? q).isSome →
      ¬ ((DispatchMem Sr σ pool wp T sc st1.data q ∧ ¬ NewLive σ σ' T sc.lines lines' q) ∨
        (InRange (frameAt m0 1344) 24 q ∨ InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 q)) := fun r hr q hq hmq hF2 => by
    have hrA := hpreA hr
    obtain ⟨ho, hb, hp, hs⟩ := arg_facts h hrA hq
    rcases hF2 with h1 | h1 | h1
    · exact hdm1 q hmq ho hb hp hs h1.1
    · exact hapF q ⟨_, h1344F, h1⟩ ⟨r, hrA, hq⟩
    · refine Fragment.not_apart (hreg r hrA).1.1 (hreg _ hitM).1.1 hq h1 (it_apart h ?_)
      rw [List.append_assoc, List.append_assoc, ← List.append_assoc (ProverAsm.Statement.tableRegions oodTables)] at hr
      exact (List.mem_append.mp hr).elim (List.mem_append_left _) fun hr =>
        List.mem_append_right _ (List.mem_append_left _ hr)
  -- the proof's block
  have hbl : ∀ b ∈ (heap0 buf cap0 p).blocks, b = (buf, cap0) ∧ 0 < cap0 := fun b hb => by
    refine ⟨mem_heap0_blocks buf hc63' p hb, Nat.pos_of_ne_zero fun hc0 => ?_⟩
    subst hc0
    simp [heap0, ProverAsm.Statement.TranscriptTier.PsHeap.blocks, ProverAsm.Statement.TranscriptTier.VecHdr.block] at hb
  have hbufM : ∀ q, InRange buf cap0 q → (m0.dmem.get? q).isSome := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (hRt.2.2.1.2.2 _ hlive0).2.1 hq
    exact (hRt.2.2.1.2.2 _ hlive0).1 i hi
  have hbufNB : ∀ b ∈ (heap0 buf cap0 p).blocks, b ∉ sc.blocks T := fun b hb hbs => by
    obtain ⟨rfl, hc0⟩ := hbl b hb
    have hq := ProverAsm.Transcript.X64Tier.inRange_add buf hc0
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hq
    exact hsp buf (blocks_regions ⟨_, hbs, hq⟩) ⟨_, List.mem_append_left _ (hpreA hbufA), hq⟩
  have hblσ : ∀ b ∈ (heap0 buf cap0 p).blocks, b ∈ σ.live := fun b hb => by
    rw [(hbl b hb).1]
    exact hrt1.2.2.2.2 _ hlive0 (by rw [← (hbl b hb).1]; exact hbufNB b hb)
  have hps1 : ProverStateAt σ st1.data.dmem (proveOodLoc.ps m0) (zOf sponge m0).2 proof [] (heap0 buf cap0 p) :=
    ProverAsm.Transcript.X64Tier.ProverStateAt.keep hps0 (hm.kept_ro hA.wf) hs1
      (fun q hw => ⟨fun h' => hwalkA _ (hpreA hpsA) q h' hw, fun ⟨b, hb, h'⟩ => hwalkA _ (hpreA hbufA) q
        (by rw [← (hbl b hb).1]; exact h') hw⟩) hblσ
  have hps2 : ProverStateAt σ' st2.data.dmem (proveOodLoc.ps m0) (zOf sponge m0).2 proof [] (heap0 buf cap0 p) :=
    ProverAsm.Transcript.X64Tier.ProverStateAt.keep_rt hps1 hso2
      (fun q hF2 => ⟨fun h' => hargF2 _ hpsA q h' (frame_facts h hS8
          (hF.inFrag_slot (o := 960) (n := 288) (by decide) h')).1 hF2,
        fun ⟨b, hb, h'⟩ => by
          rw [(hbl b hb).1] at h'
          exact hargF2 _ hbufA q h' (hbufM q h') hF2⟩)
      fun b hb => hD2.2.1 b (hblσ b hb) (hbufNB b hb) List.not_mem_nil
  -- the point's block
  have hpos : 0 < 24 * cap := by
    have := hzl ▸ hleZ
    omega
  have hz0 : InRange (BitVec.ofNat 64 ptr) (24 * cap) (BitVec.ofNat 64 ptr) := by
    have := ProverAsm.Transcript.X64Tier.inRange_add (BitVec.ofNat 64 ptr) hpos
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hzNB : (BitVec.ofNat 64 ptr, 24 * cap) ∉ sc.blocks T := fun hb =>
    hheapF _ hz0 (hscm _ (blocks_regions ⟨_, hb, hz0⟩)).1 (hscm _ (blocks_regions ⟨_, hb, hz0⟩)).2
  have hzL2 : (BitVec.ofNat 64 ptr, 24 * cap) ∈ σ'.live := hD2.2.1 _ hzL hzNB List.not_mem_nil
  have hscrZ : ∀ q, InRange (BitVec.ofNat 64 ptr) (24 * cap) q → ¬ scratchRet m0 S q := fun q hq hs => by
    obtain ⟨j, hj, he⟩ := Fragment.off_of_inRange hnwS hs
    exact hheapF q hq (by rw [he]; exact hstk.2.2 j hj) (hRt.2.2.2.1 q hs)
  have hrcK : rcR ∈ KR m0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_singleton_self _))))
  have hval' : ∀ o, 1352 ≤ o → o + 8 ≤ 1376 → ∀ t < 8,
      byteOf (word st2.data.dmem (Fragment.fragBase m0 + BitVec.ofNat 64 o)) t =
        (valOf sponge stack m0).toBytes.getD (o - 1352 + t) 0 := by
    intro o ho1 ho2 t ht
    have hlen : (valOf sponge stack m0).toBytes.length = 24 := by
      simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
    have hmap : Mapped st2.data.dmem (Fragment.fragBase m0 + BitVec.ofNat 64 o) 8 := fun i hi => by
      rw [limb_addr m0 ho1, hval _ (by omega)]
      rfl
    have h1 := get?_of_word hmap ht
    rw [limb_addr m0 ho1, hval _ (by omega)] at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact (Option.some.inj h1).symm
  refine ⟨⟨fun a ha => ?_, fun a ha => ?_, fun r b n hr i hi => ?_, hkr, hsv2.1⟩,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq => by simp [cM] at hq,
    fun q hq => by simp [cM] at hq, fun a ha => .inl (covered_all (gC_gok [] [] resV _ st2.data)
      (by decide +kernel : (cS.dirty ++ limS ++ [(0, 1352, 1376)]).all (covered [] (exOf [] resV) cS cM) = true)
      (ha.resolve_right fun h => h)),
    ⟨σ', lines', p, cap, ptr, ⟨hD2.1.1, hD2.1.2.1, hD2.1.2.2, fun a ho => ?_,
        fun b hb hn => hD2.2.1 b (hrt1.2.2.2.2 b hb hn) hn List.not_mem_nil⟩,
      hD1.trans_live hD2 (hk1.off.mono fun _ h0 => .inl (rtMem_of_rtL h0)) fun b hb hn _ => hD2.2.1 b (hD1.2.1 b hb hn List.not_mem_nil) hn List.not_mem_nil,
      hps2, fun i hi => ?_, ⟨st.data.dmem, hvec0, hzc0, hzp0, fun q hq => ?_⟩,
      ⟨⟨(hD2.1.2.1.2.2 _ hzL2).1, (hD2.1.2.1.2.2 _ hzL2).2.1, fun i hi => ⟨(hzb i hi).elim .inl fun h' => .inr (.inl h'),
        hD2.1.2.1.1 _ hzL2 i hi, hscrZ _ (ProverAsm.Transcript.X64Tier.inRange_add _ hi)⟩⟩, hzL2, fun h0' =>
        hheapF _ (ProverAsm.Transcript.X64Tier.inRange_add _ hpos) ((hRt.2.2.1.2.2 _ h0').1 0 hpos)
          (hRt.2.2.1.1 _ h0' 0 hpos)⟩⟩,
    fun t ht => ⟨?_, ?_, ?_⟩, hdf2⟩
  · -- the call's footprint: its result, `IN_TASK` (clear again) and what code that dispatches may write
    by_cases hia : InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 a
    · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (hreg _ hitM).1.1 hia
      obtain rfl : i = 0 := by omega
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hIT
    · exact hkeep2 a (fun h' => ha (.inl (inLim_slot hF.1 hnwF h0 (o := 1344) (n := 24) (by decide) h'))) hia
        fun h' => ha (.inr (.inl h'))
  · have hoff0 := regionsOff_start h hS8
    rcases ha with h1 | h1 | h1 | h1 | ⟨i, hi, h1⟩ | h1 | h1
    · exact .inl (outO_of_outF (Fragment.outF_below hoff0 (Fragment.callee_scratch hstk hSr hrsp h1).1))
    · exact (hrt1.2.2.2.1 a h1).elim (fun h2 => .inl (outO_of_outF (Fragment.outF_own hoff0 h2))) .inr
    · exact (hk1.isNoneRt h1).elim (fun h0 => .inl (outO_of_outFL (Fragment.outF_own (regionsOffL h hS8) h0))) .inr
    · have hp0 := pool_back hD1 h1
      exact .inl ⟨.inl (.inr (.inr (.inr (.inl hp0)))), fun hr => (frame_facts h hS8 (hOR a hr)).2.2.2.1 hp0⟩
    · exact .inl ⟨.inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, h1⟩))))),
        fun hr => (frame_facts h hS8 (hOR a hr)).2.2.2.2 (inScratch_regions hi h1)⟩
    · exact (hrt1.2.2.2.1 a h1).elim (fun h2 => .inl (outO_of_outF (Fragment.outF_own hoff0 h2))) .inr
    · exact (hk1.isNoneRt h1).elim (fun h0 => .inl (outO_of_outFL (Fragment.outF_own (regionsOffL h hS8) h0))) .inr
  · rw [env_regions rfl hA st.data] at hr
    match r, hr with
    | 0, hr =>
      cases hr
      exact hFDM _ (ProverAsm.Transcript.X64Tier.inRange_add _ hi)
  · -- the runtime owns what it owned, what was not data memory, or an old scratch line
    rcases hD2.2.2.2.2.2.2.1 a ho with h1 | h1 | h1
    · exact (hrt1.2.2.2.1 a h1).imp_left Or.inl
    · exact hk1.isNoneRt h1
    · exact .inl (.inr h1)
  · -- the round constants
    have hne : rcR ≠ ((sc.tbs 0 + addrOf inTaskDtpoffLabel), 1) := fun he => by
      injection he with _ h2
      exact absurd h2 (by decide)
    have hrcl : ProverAsm.Statement.Keccak.rcBytes.length = 192 := rfl
    have hi' : i < rcR.2 := by rw [hrcl] at hi; exact hi
    exact (hKR2 rcR hrcK hne _ (ProverAsm.Transcript.X64Tier.inRange_add _ hi')).trans (hrc i hi)
  · -- the point's `Vec` and its block, as at `cS`
    have hfa320 := hfa 320 (by decide)
    have hfa1344 := hfa 1344 (by decide)
    rcases hq with hq | hq
    · have hfr := hF.inFrag_slot (o := 320) (n := 24) (by decide) hq
      have hqN := hq
      rw [inRange_iff (by rw [hfa320]; unfold NoWrap at hnwF; omega), hfa320] at hqN
      refine (hkeep2 q (fun h' => ?_) (fun h' => hapF q ⟨_, List.mem_map.mpr ⟨(320, 24), by decide, rfl⟩, hq⟩ ⟨_, hitM, h'⟩)
        (hFDM q hfr)).trans (hs1 q fun hw => ?_)
      · rw [inRange_iff (by rw [hfa1344]; unfold NoWrap at hnwF; omega), hfa1344] at h'
        omega
      · rcases hlimS q hw with h1 | h1
        · have hfbN := Fragment.fragBase_toNat hF.1
          rw [inRange_iff (by rw [hfbN]; have := (rspOf m0).isLt; omega), hfbN] at h1
          omega
        · rw [inRange_iff (by rw [hfa 480 (by decide)]; unfold NoWrap at hnwF; omega), hfa 480 (by decide)] at h1
          omega
    · refine (hkeep2 q (fun h' => ?_) (fun h' => ?_) (hzDM q hq)).trans (hs1 q fun hw => ?_)
      · have := frame_facts h hS8 (hF.inFrag_slot (o := 1344) (n := 24) (by decide) h')
        exact hheapF q hq this.1 this.2.1
      · obtain ⟨hmq, ho⟩ := kr_mo h ⟨_, hitK, h'⟩
        exact hheapF q hq hmq ho
      · have := frame_facts h hS8 (hinF q hw)
        exact hheapF q hq this.1 this.2.1
  · rw [show gC [] [] resV (cS.envAt k g st.data) st2.data 20 =
      word st2.data.dmem ((cS.envAt k g st.data).base 0 + BitVec.ofNat 64 1352) from rfl, hb0]
    have := hval' 1352 (by decide) (by decide) t ht
    rwa [show 1352 - 1352 + t = t by omega] at this
  · rw [show gC [] [] resV (cS.envAt k g st.data) st2.data 21 =
      word st2.data.dmem ((cS.envAt k g st.data).base 0 + BitVec.ofNat 64 1360) from rfl, hb0]
    have := hval' 1360 (by decide) (by decide) t ht
    rwa [show 1360 - 1352 + t = 8 + t by omega] at this
  · rw [show gC [] [] resV (cS.envAt k g st.data) st2.data 22 =
      word st2.data.dmem ((cS.envAt k g st.data).base 0 + BitVec.ofNat 64 1368) from rfl, hb0]
    have := hval' 1368 (by decide) (by decide) t ht
    rwa [show 1368 - 1352 + t = 16 + t by omega] at this

end

end

end ProverAsm.Commit.X64.Ood
