module

public import ProverAsm.Layout.X64.Build.S4Pre
public import ProverAsm.Layout.X64.Build.RunG
public import ProverAsm.Model.Witness.Columns.BuildWindows

/-!
# The tables' loop (S4): the bytes at table `t`'s fill call

At table `t`'s `fill` call, with the runtime along the fragment `RunD`, the bytes `TableFillPre` names, by class:

- a byte of one of `BuildPre`'s regions (`rsPre`), not the `Blocks`' buffer the fragment freed (`rs_read`);
- a byte of a block handed out along the fragment (`fresh_read`).

Each is none of the runtime's, off the callee's stack, of no scratch, apart from the runtime's GOT slots, `TABLES`
and its buffers, and none of the blocks handed out along the fragment, or none of the pool's memory.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement (vtableRegions tlsIndexRegions)
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns (tableWin)
open LeanVM.Protocol.Verifier (tableWidths)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- `BuildPre`'s regions (`Regions`): `buildReads`, `IN_TASK`, the blocks the fragment frees, the trace's blocks,
the vtables, the `tls_index` and the read-only data. -/
def rsPre (tb : BitVec 64) (a : BuildArgs) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
    traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) ++
    (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)

variable {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData}


/-- **A byte of a region of `rsPre`** but the `Blocks`' buffer's, data memory at the start, is fixed. -/
theorem rs_fixed (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {r : BitVec 64 × Nat}
    (hr : r ∈ rsPre tb a m0) {i : Nat} (hi : i < r.2)
    (hnt : ∀ x ∈ tkB a, ¬ InRange x.1 x.2 (r.1 + BitVec.ofNat 64 i))
    (hmap : (m0.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome) :
    Fixed σs T sc m0 (tkB a) (r.1 + BitVec.ofNat 64 i) :=
  ⟨hmap, (h.regions.1 r hr).2.1 i hi, fun hb => h.scratchPre _ (inRegions_blocks hb) ⟨r, hr, inR _ hi⟩,
    fun ⟨x, hx, hin⟩ => hnt x hx hin⟩

/-- **`rsPre`'s chunks apart**: `buildReads` from `IN_TASK` and the blocks the fragment frees, `IN_TASK` from them
and the trace's blocks, those from the trace's blocks; the blocks the fragment frees pairwise apart. -/
theorem rsPre_chunks (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) :
    (∀ r ∈ buildReads proveBuildLoc m0, Apart r.1 r.2 (tb + addrOf inTaskDtpoffLabel) 1 ∧
      ∀ x ∈ a.taken, Apart r.1 r.2 x.1 x.2) ∧
    (∀ x ∈ a.taken, Apart (tb + addrOf inTaskDtpoffLabel) 1 x.1 x.2) ∧
    (∀ x ∈ traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56), Apart (tb + addrOf inTaskDtpoffLabel) 1 x.1 x.2 ∧
      ∀ y ∈ a.taken, Apart y.1 y.2 x.1 x.2) ∧
    a.taken.Pairwise fun r r' => Apart r.1 r.2 r'.1 r'.2 := by
  obtain ⟨h1, -, -⟩ := List.pairwise_append.mp h.regions.2
  obtain ⟨h2, -, c3⟩ := List.pairwise_append.mp h1
  obtain ⟨h3, htk, c2⟩ := List.pairwise_append.mp h2
  obtain ⟨-, -, c1⟩ := List.pairwise_append.mp h3
  refine ⟨fun r hr => ⟨c1 r hr _ List.mem_cons_self, fun x hx => c2 r (List.mem_append_left _ hr) x hx⟩,
    fun x hx => c2 _ (List.mem_append_right _ List.mem_cons_self) x hx,
    fun x hx => ⟨c3 _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)) x hx,
      fun y hy => c3 y (List.mem_append_right _ hy) x hx⟩, htk⟩

omit [Kraken.Labels] in
theorem apart_bytes {r x : BitVec 64 × Nat} (hap : Apart r.1 r.2 x.1 x.2) (hnr : NoWrap r.1 r.2)
    (hnx : NoWrap x.1 x.2) {q : BitVec 64} (h1 : InRange r.1 r.2 q) (h2 : InRange x.1 x.2 q) : False :=
  Fragment.not_apart hnr hnx h1 h2 hap

omit [Kraken.Labels] in
/-- Two nonempty regions not wrapping around that share no byte are apart. -/
theorem apart_of_disj {a b : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k) (hn : 0 < n) (hk : 0 < k)
    (h : ∀ q, InRange a n q → ¬ InRange b k q) : Apart a n b k := by
  unfold Apart
  refine Classical.byContradiction fun hc => ?_
  have ha' := ha
  have hb' := hb
  unfold NoWrap at ha' hb'
  rcases Nat.le_total a.toNat b.toNat with hle | hle
  · exact h b ((inRange_iff ha).mpr ⟨hle, by omega⟩) ((inRange_iff hb).mpr ⟨Nat.le_refl _, by omega⟩)
  · exact h a ((inRange_iff ha).mpr ⟨Nat.le_refl _, by omega⟩) ((inRange_iff hb).mpr ⟨hle, by omega⟩)

/-- `BuildPre`'s `TABLES` apart from the frame and `rsPre`. -/
theorem tables_apart (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (ht : InRange (addrOf gPowTablesLabel) 56 q) (hq : InRange (rspOf m0) 2888 q ∨ InRegions (rsPre tb a m0) q) :
    False :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q ⟨_, List.mem_singleton_self _, ht⟩
    (hq.elim (fun hq => ⟨_, List.mem_cons_self, hq⟩) fun ⟨r, hr, hin⟩ => ⟨r, List.mem_cons_of_mem _ hr, hin⟩)

/-- `BuildPre`'s `TABLES`' buffers at the start apart from the frame and `rsPre`. -/
theorem gpow0_apart (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (ht : InRegions (gPowBlocks m0.dmem) q) (hq : InRange (rspOf m0) 2888 q ∨ InRegions (rsPre tb a m0) q) :
    False :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q ht
    (hq.elim (fun hq => ⟨_, List.mem_cons_self, hq⟩) fun ⟨r, hr, hin⟩ =>
      ⟨r, List.mem_cons_of_mem _ (List.mem_append_left _ hr), hin⟩)

/-- **`BuildPre`'s `TABLES`' buffers at the start apart from `TABLES`' 56 bytes.** -/
theorem gpow0_tables (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (ht : InRegions (gPowBlocks m0.dmem) q) : ¬ InRange (addrOf gPowTablesLabel) 56 q := fun h56 =>
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q ht
    ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), h56⟩

variable {σ : RtState} {d : MachineData} {Sl : Nat} {lines : Nat → BitVec 64 × Nat}

/-- **A fixed byte at the call**, `RunD` there: none of the runtime's, of no scratch's line, of no block handed out
along the fragment, of `TABLES`' buffers but the start's. -/
theorem fixed_call (hrD : RunD rt σs T pool wp cell sc m0 (tkB a) σ d)
    (hready : PoolReady σ T pool wp cell { sc with lines } d.dmem) {q : BitVec 64}
    (hfx : Fixed σs T sc m0 (tkB a) q) :
    ¬ σ.own q ∧ (∀ i < T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) ∧
      (∀ x, FreshB σs T sc (tkB a) σ m0 x d → ¬ InRange x.1 x.2 q) ∧
      (InRegions (gPowBlocks d.dmem) q → InRegions (gPowBlocks m0.dmem) q) := by
  obtain ⟨⟨lines0, hD⟩, -, -, hgs⟩ := hrD
  have htk : ∀ x ∈ tkB a, x ∈ tkB a := fun _ h => h
  have he := lines_eq hready.2.2.2.1 hD.2.2.1.2.2.2.1
  refine ⟨fun ho => hfx.not_src htk (src_own hD ho), fun i hi hl => ?_, fun x hf hin => hfx.not_src htk (src_fresh hf hin),
    fun ⟨b, hb, hin⟩ => ?_⟩
  · rw [show lines i = lines0 i from he i hi] at hl
    exact hfx.not_src htk (src_rtMem (hD.2.2.2.2.1 i hi q hl))
  · rcases hgs b hb with hb0 | hs
    · exact ⟨b, hb0, hin⟩
    · exact (hfx.not_src htk (hs q hin)).elim

/-- **A byte of a region of `rsPre`** but the `Blocks`' buffer, at the call: none of the runtime's, off the callee's
stack, of no scratch, apart from the GOT's slots, `TABLES` and its buffers, the blocks handed out and the frame. -/
theorem rs_read (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hrD : RunD rt σs T pool wp cell sc m0 (tkB a) σ d) (hrsp : rspOf d = Fragment.fragBase m0) (hSl : Sl + 8 ≤ S)
    (hready : PoolReady σ T pool wp cell { sc with lines } d.dmem) {r : BitVec 64 × Nat}
    (hr : r ∈ rsPre tb a m0) {i : Nat} (hi : i < r.2)
    (hnt : ∀ x ∈ tkB a, ¬ InRange x.1 x.2 (r.1 + BitVec.ofNat 64 i))
    (hmap : (m0.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome) :
    ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧ ¬ scratchRet d Sl (r.1 + BitVec.ofNat 64 i) ∧
      ¬ InRegions (({ sc with lines } : Scratches).regions T) (r.1 + BitVec.ofNat 64 i) ∧
      GotApart (r.1 + BitVec.ofNat 64 i) 1 ∧ ¬ InRange (addrOf gPowTablesLabel) 56 (r.1 + BitVec.ofNat 64 i) ∧
      ¬ InRegions (gPowBlocks d.dmem) (r.1 + BitVec.ofNat 64 i) ∧
      (∀ x, FreshB σs T sc (tkB a) σ m0 x d → ¬ InRange x.1 x.2 (r.1 + BitVec.ofNat 64 i)) ∧
      ¬ InRange (rspOf m0) 2888 (r.1 + BitVec.ofNat 64 i) := by
  have hfx := rs_fixed h hr hi hnt hmap
  obtain ⟨ho, hl, hf, hg⟩ := fixed_call hrD hready hfx
  have hin : InRegions (rsPre tb a m0) (r.1 + BitVec.ofNat 64 i) := ⟨r, hr, inR _ hi⟩
  refine ⟨ho, fun hs => Fragment.not_scratchRet_of_offStack h.rtPre.1 (h.regions.1 r hr).1 (inR _ hi)
      (Fragment.callee_scratchRet h.rtPre.1 hSl hrsp hs), fun hq => ?_,
    ProverAsm.Commit.X64.Keep.GotApart.sub (h.regions.1 r hr).2.2 fun x hx => inRange_one hx ▸ inR _ hi,
    fun ht => tables_apart h ht (.inr hin), fun hb => gpow0_apart h (hg hb) (.inr hin), hf,
    fun hfr => h.apartFrame _ ⟨_, List.mem_singleton_self _, hfr⟩ hin⟩
  obtain ⟨j, hj, hc | hc⟩ := regions_cases hq
  · exact h.scratchPre _ ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_cons_self⟩, hc⟩ hin
  · exact hl j hj hc


/-- **A byte of a block handed out along the fragment** at the call (`FreshB`), the block none of `TABLES`' buffers:
none of the runtime's, off the callee's stack, of no pool's memory and no scratch, apart from the GOT's slots,
`TABLES` and its buffers, the frame and `IN_TASK`. -/
theorem fresh_read (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {tk : List (BitVec 64 × Nat)} (htk : ∀ y ∈ tk, y ∈ tkB a) (hrsp : rspOf d = Fragment.fragBase m0)
    (hSl : Sl + 8 ≤ S) (hla : LiveApart σ d.dmem) (hgot : GotSlots σ d.dmem) (hgp : GPowTablesAt σ d.dmem)
    (hdm : ∀ q, DispatchMem Sl σ pool wp T { sc with lines } d q →
      ∀ b, FreshB σs T sc (tkB a) σ m0 b d → ¬ InRange b.1 b.2 q)
    {x : BitVec 64 × Nat} (hf : FreshB σs T sc tk σ m0 x d) (hng : x ∉ gPowBlocks d.dmem) {q : BitVec 64}
    (hq : InRange x.1 x.2 q) :
    ¬ σ.own q ∧ ¬ scratchRet d Sl q ∧ ¬ PoolMem pool wp T d.dmem q ∧
      ¬ InRegions (({ sc with lines } : Scratches).regions T) q ∧ GotApart q 1 ∧
      ¬ InRange (addrOf gPowTablesLabel) 56 q ∧ ¬ InRegions (gPowBlocks d.dmem) q ∧
      ¬ Fragment.InFrag m0 2888 q ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q := by
  have htk' : ∀ y ∈ tk, y ∈ a.taken := fun y hy => tkB_sub (htk y hy)
  have hsrc := src_fresh hf hq
  have hfB := hf.mono htk
  refine ⟨?_, fun hs => (fixed_stack h (Fragment.callee_scratchRet h.rtPre.1 hSl hrsp hs)).not_src htk' hsrc,
    fun hp => hdm q (.inr (.inr (.inr (.inl hp)))) x hfB hq, fun hc => ?_,
    ProverAsm.Commit.X64.Keep.GotApart.sub (hgot.2.1 x hf.1.1) fun y hy => inRange_one hy ▸ hq,
    fun ht => (fixed_tables h ht).not_src htk' hsrc,
    fun ⟨b, hb, hin⟩ => live_apart hla hf.1.1 (gPowBlocks_live hgp.2 b hb) (fun e => hng (e ▸ hb)) hq hin,
    (fresh_off h hS8 htk' hf hq).2, fun hit => (fixed_it h hS8 hit).not_src htk' hsrc⟩
  · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    exact hla.1 x hf.1.1 j hj
  · obtain ⟨j, hj, hc | hc⟩ := regions_cases hc
    · exact hdm q (.inr (.inr (.inr (.inr (.inl ⟨j, hj, .inl hc⟩))))) x hfB hq
    · exact hdm q (.inr (.inr (.inr (.inr (.inl ⟨j, hj, .inr hc⟩))))) x hfB hq

end

/-! ## The bytes kept from the start -/

theorem lim4_dirty : ∀ q ∈ lim4, q ∈ dirty3 := by decide

section
variable [Host] {k : Nat} {g : Nat → BitVec 64}

/-- **A byte of the dirty ranges of a cut with S3's regions**: the frame's, `IN_TASK`'s, the `Pool`'s or one of S2's
blocks'. -/
theorem dirty3_cases {A : Cut2} (hAr : A.rs = rs3) {d : MachineData} (hwf : (A.envAt k g d).WFRo)
    {l : List (Nat × Nat × Nat)} (hl : ∀ q ∈ l, q ∈ dirty3) {q : BitVec 64} (hq : InLim (A.envAt k g d) l q) :
    InRange (g 17) 2896 q ∨ InRange (g 56) 1 q ∨ InRange (g 83) 640 q ∨ InRange (g 98) 864 q ∨
      InRange (g 99) 648 q ∨ InRange (g 173) (16 * nCols) q := by
  obtain ⟨q', hq', b, sz, hb, h1, h2⟩ := hq
  have hnw := hwf.noWrap _ _ _ hb
  have hd := hl q' hq'
  rw [show (A.envAt k g d).regions = A.regions g from rfl, Cut.regions_get, hAr] at hb
  have fin : ∀ {j n : Nat}, rs3[q'.1]? = some (j, n) → q'.2.2 ≤ n → InRange (g j) n q := fun e hn => by
    rw [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact (inRange_iff hnw).mpr ⟨by omega, by omega⟩
  simp only [dirty3, dirtyD, dirtyB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with ((rfl | rfl) | rfl | rfl) | rfl | rfl | rfl
  · exact .inl (fin rfl (by decide))
  · exact .inl (fin rfl (by decide))
  · exact .inr (.inl (fin rfl (by decide)))
  · exact .inr (.inr (.inl (fin rs3_19 (by decide))))
  · exact .inr (.inr (.inr (.inl (fin rs3_21 (by decide)))))
  · exact .inr (.inr (.inr (.inr (.inl (fin rs3_22 (by decide))))))
  · exact .inr (.inr (.inr (.inr (.inr (fin rs3_24 (by decide))))))

variable {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData}

/-- **A fixed byte kept** from the start to a cut of S3's regions and dirty ranges with S4's facts: none of the
frame, `IN_TASK`, the pool's memory, the stack below, the scratches' cells and `TABLES`. -/
theorem fixed_at {A : Cut2} (hAr : A.rs = rs3) (hAd : A.dirty = dirty3) {R₂ : RtState → MachineData → Prop}
    {X : (Nat → BitVec 64) → RtState → MachineData → Prop} {M : Model4} {t : Nat} {st : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) A
      (P4X R₂ X σs T sc pool wp k tb m0 M t) g st) {q : BitVec 64}
    (hfx : Fixed σs T sc m0 (tkB a) q) (hfr : ¬ Fragment.InFrag m0 2888 q)
    (hit : ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) (hpm : ¬ PoolMem pool wp T m0.dmem q)
    (hst : ¬ scratch m0 S q) (hcell : ∀ i < T, ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q)
    (ht : ¬ InRange (addrOf gPowTablesLabel) 56 q) :
    (∀ l : List (Nat × Nat × Nat), (∀ q ∈ l, q ∈ dirty3) → ¬ InLim (A.envAt k g st.data) l q) ∧
      st.data.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨hPR, -⟩ := hA.p
  obtain ⟨⟨⟨hB, σ, ⟨-, hb3, -⟩, -⟩, -⟩, h83, -⟩ := id hPR
  have htk : ∀ x ∈ ([] : List (BitVec 64 × Nat)), x ∈ tkB a := fun _ h => absurd h List.not_mem_nil
  have notd : ∀ l : List (Nat × Nat × Nat), (∀ q ∈ l, q ∈ dirty3) → ¬ InLim (A.envAt k g st.data) l q :=
    fun l hl hx => by
      rcases dirty3_cases hAr hA.wf hl hx with hq | hq | hq | hq | hq | hq
      · rw [Fragment.base17 hA] at hq
        exact hfr hq
      · rw [hB.2.2.2.1] at hq
        exact hit hq
      · rw [h83] at hq
        exact hpm (.inl hq)
      · exact hfx.not_src htk (src_fresh hb3.1 hq)
      · exact hfx.not_src htk (src_fresh hb3.2.1 hq)
      · exact hfx.not_src htk (src_fresh hb3.2.2.1 hq)
  refine ⟨notd, hA.frame q fun hx => ?_⟩
  rcases hx with hx | hx | hx | hx
  · rw [hAd] at hx
    exact notd dirty3 (fun _ h => h) hx
  · exact hx
  · rcases hx with ⟨hd, -⟩ | hx | hx
    · rcases hd with hs | ho | hn | hp | (⟨i, hi, hc | hl⟩ | ho | hn)
      · exact hst hs
      · exact hfx.2.1 ho
      · have := hfx.1
        rw [Option.isNone_iff_eq_none.mp hn] at this
        cases this
      · exact hpm hp
      · exact hcell i hi hc
      · exact hfx.2.2.1 ⟨_, List.mem_map_of_mem (List.mem_range.mpr hi), hl⟩
      · exact hfx.2.1 ho
      · have := hfx.1
        rw [Option.isNone_iff_eq_none.mp hn] at this
        cases this
    · exact hfx.2.2.2 hx
    · exact ht hx
  · have := hfx.1
    unfold Unm at hx
    rw [Option.isNone_iff_eq_none.mp hx] at this
    cases this

/-- **A fixed byte kept** from the start to table `t`'s fill call (`hm`, from `cPd t`). -/
theorem fixed_kept {t : Nat} {R₂ : RtState → MachineData → Prop} {M : Model4} {st st1 : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cPd t)
      (PPd R₂ σs T sc pool wp k tb m0 (tkB a) M t) g st)
    {lf : Leaf} (hm : Match ((cPd t).envAt k g st.data) lf.S st1.data)
    (hok : callS4 [] [(0, 1448, 226)] (cPd t) (cFlP t) lf.S climF = true) {q : BitVec 64}
    (hfx : Fixed σs T sc m0 (tkB a) q) (hfr : ¬ Fragment.InFrag m0 2888 q)
    (hit : ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) (hpm : ¬ PoolMem pool wp T m0.dmem q)
    (hst : ¬ scratch m0 S q) (hcell : ∀ i < T, ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q)
    (ht : ¬ InRange (addrOf gPowTablesLabel) 56 q) : st1.data.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨notd, h1⟩ := fixed_at (A := cPd t) rfl rfl { hA with p := hA.p.1 } hfx hfr hit hpm hst hcell ht
  exact (hm.sameOutside_within hA.wf (writes_callS4 hok) q fun hx => notd lim4 lim4_dirty hx).trans h1

/-- **A byte of S4's walks' writes** (`lim4`) at `cPd t`: the frame's or `IN_TASK`'s. -/
theorem lim4_cases {t : Nat} {d : MachineData} (hwf : ((cPd t).envAt k g d).WFRo) {q : BitVec 64}
    (hq : InLim ((cPd t).envAt k g d) lim4 q) : InRange (g 17) 2896 q ∨ InRange (g 56) 1 q := by
  obtain ⟨q', hq', b, sz, hb, h1, h2⟩ := hq
  have hnw := hwf.noWrap _ _ _ hb
  rw [show ((cPd t).envAt k g d).regions = (cPd t).regions g from rfl, Cut.regions_get,
    show (cPd t).rs = rs3 from rfl] at hb
  have fin : ∀ {j n : Nat}, rs3[q'.1]? = some (j, n) → q'.2.2 ≤ n → InRange (g j) n q := fun e hn => by
    rw [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact (inRange_iff hnw).mpr ⟨by omega, by omega⟩
  simp only [lim4, dirtyB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq'
  rcases hq' with (rfl | rfl) | rfl
  · exact .inl (fin rfl (by decide))
  · exact .inl (fin rfl (by decide))
  · exact .inr (fin rfl (by decide))

/-- **A byte of a block handed out along the fragment kept** from `cPd t` to table `t`'s fill call. -/
theorem fresh_kept (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {t : Nat}
    {R₂ : RtState → MachineData → Prop} {M : Model4} {st st1 : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cPd t)
      (PPd R₂ σs T sc pool wp k tb m0 (tkB a) M t) g st)
    {lf : Leaf} (hm : Match ((cPd t).envAt k g st.data) lf.S st1.data)
    (hok : callS4 [] [(0, 1448, 226)] (cPd t) (cFlP t) lf.S climF = true) {tk : List (BitVec 64 × Nat)}
    (htk : ∀ y ∈ tk, y ∈ a.taken) {σ : RtState} {x : BitVec 64 × Nat} (hf : FreshB σs T sc tk σ m0 x st.data)
    {q : BitVec 64} (hq : InRange x.1 x.2 q) : st1.data.dmem.get? q = st.data.dmem.get? q := by
  obtain ⟨⟨hPR, -⟩, -⟩ := hA.p
  obtain ⟨⟨⟨hB, -⟩, -⟩, -⟩ := id hPR
  refine hm.sameOutside_within hA.wf (writes_callS4 hok) q fun hx => ?_
  rcases lim4_cases hA.wf hx with hx | hx
  · rw [Fragment.base17 hA] at hx
    exact (fresh_off h hS8 htk hf hq).2 hx
  · rw [hB.2.2.2.1] at hx
    exact (fixed_it h hS8 hx).not_src htk (src_fresh hf hq)

/-- `BuildPre`'s regions are off the frame: apart from it above RSP, off the stack below. -/
theorem rs_notFrag (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {r : BitVec 64 × Nat} (hr : r ∈ rsPre tb a m0) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ Fragment.InFrag m0 2888 q := fun hf => by
  have hstk := h.rtPre.1
  rw [h.frame.inFrag_iff] at hf
  by_cases hlo : (rspOf m0).toNat ≤ q.toNat
  · exact h.apartFrame q ⟨_, List.mem_singleton_self _, (inRange_iff h.frame.2.1).mpr ⟨hlo, hf.2⟩⟩ ⟨r, hr, hq⟩
  · refine Fragment.not_scratchRet_of_offStack hstk (h.regions.1 r hr).1 hq ?_
    have hs := Fragment.sub_toNat (x := rspOf m0) hstk.1
    have := hstk.1
    have := hstk.2.1
    unfold scratchRet
    rw [inRange_iff (by rw [hs]; omega), hs]
    omega

/-- **A byte of `BuildPre`'s regions kept** from the start to table `t`'s fill call: data memory then, none of the
`Blocks`' buffer, `IN_TASK` and the pool's memory. -/
theorem rs_kept (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {t : Nat}
    {R₂ : RtState → MachineData → Prop} {M : Model4} {st st1 : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cPd t)
      (PPd R₂ σs T sc pool wp k tb m0 (tkB a) M t) g st)
    {lf : Leaf} (hm : Match ((cPd t).envAt k g st.data) lf.S st1.data)
    (hok : callS4 [] [(0, 1448, 226)] (cPd t) (cFlP t) lf.S climF = true) {r : BitVec 64 × Nat}
    (hr : r ∈ rsPre tb a m0) {q : BitVec 64} (hq : InRange r.1 r.2 q) (hmap : (m0.dmem.get? q).isSome)
    (hnt : ∀ x ∈ tkB a, ¬ InRange x.1 x.2 q) (hit : ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q)
    (hpm : ¬ PoolMem pool wp T m0.dmem q) : st1.data.dmem.get? q = m0.dmem.get? q := by
  have hnf := rs_notFrag h hS8 hr hq
  obtain ⟨i, hi, rfl⟩ := inRange_eq hq
  exact fixed_kept hA hm hok (rs_fixed h hr hi hnt hmap) hnf hit hpm
    (fun hs => Fragment.not_scratchRet_of_offStack h.rtPre.1 (h.regions.1 r hr).1 (inR _ hi)
      (scratchRet_of_scratch hs))
    (fun j hj hc => h.scratchPre _ ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_cons_self⟩, hc⟩
      ⟨r, hr, inR _ hi⟩)
    fun ht => tables_apart h ht (.inr ⟨r, hr, inR _ hi⟩)

/-- **A byte of `buildReads`** is data memory at the start, of no block of `tkB`, not `IN_TASK`'s nor the pool's. -/
theorem reads_rs (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {r : BitVec 64 × Nat}
    (hr : r ∈ buildReads proveBuildLoc m0) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    (m0.dmem.get? q).isSome ∧ (∀ x ∈ tkB a, ¬ InRange x.1 x.2 q) ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∧
      ¬ PoolMem pool wp T m0.dmem q := by
  obtain ⟨hbr, -, -, -⟩ := rsPre_chunks h
  have rsBR : ∀ {r}, r ∈ buildReads proveBuildLoc m0 → r ∈ rsPre tb a m0 := fun hr =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))
  have rsTK : ∀ {r}, r ∈ a.taken → r ∈ rsPre tb a m0 := fun hr =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))
  have nw : ∀ {r}, r ∈ rsPre tb a m0 → NoWrap r.1 r.2 := fun hr => (h.regions.1 _ hr).1.1
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq
  refine ⟨h.read_mapped (List.mem_append_left _ hr) j hj,
    (fun x hx hin => apart_bytes ((hbr _ hr).2 x (tkB_sub hx)) (nw (rsBR hr)) (nw (rsTK (tkB_sub hx))) hq hin),
    (fun hi => apart_bytes (x := (_, 1)) (hbr _ hr).1 (nw (rsBR hr))
      (h.read (List.mem_append_right _ List.mem_cons_self)).1.1 hq hi), fun hp => ?_⟩
  exact (h.frame.sharedApart.2.2.2 _ (.inl hp)).2.2.2 ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)))), hq⟩

/-- **A byte of the arguments** (`ArgReads`, the instructions at ghost 221, the program's buffer) is a byte of a
region of `rsPre`, data memory at the start, of no block of `tkB`, not `IN_TASK`'s nor the pool's. -/
theorem args_rs (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (h221 : g 221 = BitVec.ofNat 64 (wordOf m0.dmem (off (proveBuildLoc.program m0) 8) 8)) {q : BitVec 64}
    (hq : ArgReads a m0 (g 221) q) :
    ∃ r ∈ rsPre tb a m0, InRange r.1 r.2 q ∧ (m0.dmem.get? q).isSome ∧ (∀ x ∈ tkB a, ¬ InRange x.1 x.2 q) ∧
      ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∧ ¬ PoolMem pool wp T m0.dmem q := by
  obtain ⟨hbr, hit, htb, htk⟩ := rsPre_chunks h
  have rsBR : ∀ {r}, r ∈ buildReads proveBuildLoc m0 → r ∈ rsPre tb a m0 := fun hr =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))
  have rsTK : ∀ {r}, r ∈ a.taken → r ∈ rsPre tb a m0 := fun hr =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))
  have rsTB : ∀ {r}, r ∈ traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) → r ∈ rsPre tb a m0 := fun hr =>
    List.mem_append_left _ (List.mem_append_right _ hr)
  have nw : ∀ {r}, r ∈ rsPre tb a m0 → NoWrap r.1 r.2 := fun hr => (h.regions.1 _ hr).1.1
  have itR : ∀ {r}, r ∈ rsPre tb a m0 → InRange r.1 r.2 q → Apart (tb + addrOf inTaskDtpoffLabel) 1 r.1 r.2 →
      ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q := fun hr hq hap hi =>
    apart_bytes (r := (_, 1)) hap (h.read (List.mem_append_right _ List.mem_cons_self)).1.1 (nw hr) hi hq
  -- a region of `buildReads`
  have br : ∀ {r}, r ∈ buildReads proveBuildLoc m0 → InRange r.1 r.2 q → ∃ r ∈ rsPre tb a m0, InRange r.1 r.2 q ∧
      (m0.dmem.get? q).isSome ∧ (∀ x ∈ tkB a, ¬ InRange x.1 x.2 q) ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∧
      ¬ PoolMem pool wp T m0.dmem q := fun hr hq => ⟨_, rsBR hr, hq, reads_rs h hr hq⟩
  -- a block live at the start
  have lv : ∀ {r}, r ∈ rsPre tb a m0 → r ∈ σs.live → InRange r.1 r.2 q →
      (∀ x ∈ tkB a, Apart r.1 r.2 x.1 x.2 ∨ Apart x.1 x.2 r.1 r.2) →
      Apart (tb + addrOf inTaskDtpoffLabel) 1 r.1 r.2 → ¬ PoolMem pool wp T m0.dmem q →
      ∃ r ∈ rsPre tb a m0, InRange r.1 r.2 q ∧
      (m0.dmem.get? q).isSome ∧ (∀ x ∈ tkB a, ¬ InRange x.1 x.2 q) ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∧
      ¬ PoolMem pool wp T m0.dmem q :=
    fun hr hl hq hxa hi hnp => by
      obtain ⟨j, hj, rfl⟩ := inRange_eq hq
      refine ⟨_, hr, hq, (h.rtPre.2.2.1.2.2 _ hl).1 j hj, fun x hx hin => ?_, itR hr hq hi, hnp⟩
      rcases hxa x hx with hap | hap
      · exact apart_bytes hap (nw hr) (nw (rsTK (tkB_sub hx))) hq hin
      · exact apart_bytes hap (nw (rsTK (tkB_sub hx))) (nw hr) hin hq
  -- a block the fragment frees but the `Blocks`' buffer
  have tk : ∀ {r}, r ∈ (a.mem.pages.size |> List.range).map (fun p ↦ (a.pages p, 32 * 2 ^ 16)) ++
      (if a.pagesCap = 0 then [] else [(a.pagesBuf, 8 * a.pagesCap)]) ++
      (if a.urCap = 0 then [] else [(a.urBuf, 4 * a.urCap)]) → InRange r.1 r.2 q → ∃ r ∈ rsPre tb a m0,
      InRange r.1 r.2 q ∧ (m0.dmem.get? q).isSome ∧ (∀ x ∈ tkB a, ¬ InRange x.1 x.2 q) ∧
      ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∧ ¬ PoolMem pool wp T m0.dmem q := @fun r hr hq => by
    have hrt : r ∈ a.taken := List.mem_append_left _ hr
    exact lv (rsTK hrt) (h.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.mem_append_left _ hrt)) hq
      (fun x hx => .inl ((List.pairwise_append.mp htk).2.2 r hr x hx)) (hit r hrt) fun hp =>
        (h.frame.sharedApart.2.2.2 q (.inl hp)).2.2.2 ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_right _ hrt))))))), hq⟩
  obtain ⟨⟨hce, hcap, -, -, -, htr, -⟩, ⟨pb, hpv, -⟩, -⟩ := h.args
  rcases hq with hq | hq | hq | ⟨p, hp, hq⟩ | hq
  · exact br (r := (proveBuildLoc.exec m0, 296)) (by simp [buildReads]) hq
  · obtain ⟨x, hx, hin⟩ := hq
    exact lv (rsTB hx) (h.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.mem_append_right _ hx)) hin
      (fun y hy => .inr ((htb x hx).2 y (tkB_sub hy))) (htb x hx).1 (h.tbPool x hx q hin)
  · obtain ⟨cap, h0, -, -, hle, -⟩ := hce.2.2.1
    have hc : cap = a.pagesCap := (wordOf_usizeAt h0).symm.trans (wordOf_usizeAt hcap)
    have hpos : a.pagesCap ≠ 0 := fun h0 => by
      unfold InRange at hq
      omega
    refine tk (r := (a.pagesBuf, 8 * a.pagesCap)) (List.mem_append_left _ (List.mem_append_right _ (by simp [hpos])))
      ?_
    unfold InRange at hq ⊢
    dsimp only at hq ⊢
    omega
  · exact tk (r := (a.pages p, 32 * 2 ^ 16)) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (List.mem_range.mpr hp)))) hq
  · obtain ⟨cap, -, h8, h16, -⟩ := hpv
    refine br (r := (BitVec.ofNat 64 (wordOf m0.dmem (off (proveBuildLoc.program m0) 8) 8),
      48 * wordOf m0.dmem (off (proveBuildLoc.program m0) 16) 8)) (by simp [buildReads]) ?_
    rw [← h221, wordOf_usizeAt h16]
    exact hq

/-- **A byte of `BuildPre`'s regions kept** from the start to a cut of S3's regions and dirty ranges with S4's facts:
data memory then, none of the `Blocks`' buffer, `IN_TASK` and the pool's memory. -/
theorem rs_at (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {A : Cut2}
    (hAr : A.rs = rs3) (hAd : A.dirty = dirty3) {R₂ : RtState → MachineData → Prop}
    {X : (Nat → BitVec 64) → RtState → MachineData → Prop} {M : Model4} {t : Nat} {st : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) A
      (P4X R₂ X σs T sc pool wp k tb m0 M t) g st) {r : BitVec 64 × Nat}
    (hr : r ∈ rsPre tb a m0) {q : BitVec 64} (hq : InRange r.1 r.2 q) (hmap : (m0.dmem.get? q).isSome)
    (hnt : ∀ x ∈ tkB a, ¬ InRange x.1 x.2 q) (hit : ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q)
    (hpm : ¬ PoolMem pool wp T m0.dmem q) : st.data.dmem.get? q = m0.dmem.get? q := by
  have hnf := rs_notFrag h hS8 hr hq
  obtain ⟨i, hi, rfl⟩ := inRange_eq hq
  exact (fixed_at hAr hAd hA (rs_fixed h hr hi hnt hmap) hnf hit hpm
    (fun hs => Fragment.not_scratchRet_of_offStack h.rtPre.1 (h.regions.1 r hr).1 (inR _ hi)
      (scratchRet_of_scratch hs))
    (fun j hj hc => h.scratchPre _ ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_cons_self⟩, hc⟩
      ⟨r, hr, inR _ hi⟩)
    fun ht => tables_apart h ht (.inr ⟨r, hr, inR _ hi⟩)).2

/-- **The program's instructions' buffer** (the word `8` of its `Vec`, region 18 at a cut of S3's regions, the program
R12's ghost 12) is the start's. -/
theorem prog_word (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {A : Cut2}
    (hAr : A.rs = rs3) (hAd : A.dirty = dirty3) {R₂ : RtState → MachineData → Prop}
    {X : (Nat → BitVec 64) → RtState → MachineData → Prop} {M : Model4} {t : Nat} {st : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) A
      (P4X R₂ X σs T sc pool wp k tb m0 M t) g st) :
    (A.envAt k g st.data).load 18 8 8 =
      BitVec.ofNat 64 (wordOf m0.dmem (off (proveBuildLoc.program m0) 8) 8) := by
  obtain ⟨-, ⟨p, ⟨cap, -, h8, -⟩, -⟩, -⟩ := h.args
  have hr : (proveBuildLoc.program m0, 24) ∈ buildReads proveBuildLoc m0 := by simp [buildReads]
  have hrs : (proveBuildLoc.program m0, 24) ∈ rsPre tb a m0 :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))
  have hb : (A.envAt k g st.data).base 18 = proveBuildLoc.program m0 :=
    (base3 hAr st.data (show rs3[18]? = some (12, 24) from rfl)).trans (hA.fixed.regs .r12)
  rw [wordOf_usizeAt h8]
  refine load_usizeAt (usizeAt_agree (d := m0.dmem) (by rw [hb]; exact h8) fun i hi => ?_)
  have hq : InRange (proveBuildLoc.program m0) 24 (proveBuildLoc.program m0 + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) :=
    inR2 _ (by omega)
  obtain ⟨hmap, hnt, hit, hpm⟩ := reads_rs h hr hq
  rw [hb]
  exact rs_at h hS8 hAr hAd hA hrs hq hmap hnt hit hpm

/-- **The arguments' bytes kept** from the start to table `t`'s fill call (`ArgReads`). -/
theorem args_kept (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {t : Nat}
    {R₂ : RtState → MachineData → Prop} {M : Model4} {st st1 : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cPd t)
      (PPd R₂ σs T sc pool wp k tb m0 (tkB a) M t) g st)
    {lf : Leaf} (hm : Match ((cPd t).envAt k g st.data) lf.S st1.data)
    (hok : callS4 [] [(0, 1448, 226)] (cPd t) (cFlP t) lf.S climF = true)
    (h221 : g 221 = BitVec.ofNat 64 (wordOf m0.dmem (off (proveBuildLoc.program m0) 8) 8)) {q : BitVec 64}
    (hq : ArgReads a m0 (g 221) q) : st1.data.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨r, hr, hq, hmap, hnt, hit, hpm⟩ := args_rs h h221 hq
  exact rs_kept h hS8 hA hm hok hr hq hmap hnt hit hpm

/-- **A byte of the read-only data (`rodD`) as `rsPre` reads it**: in one of `rsPre`'s regions, data memory
at the start, in none of the blocks the fragment gives back, not `IN_TASK`'s, not the pool's. -/
theorem rod_rs (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {r : BitVec 64 × Nat}
    (hrd : r ∈ rodD) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    r ∈ rsPre tb a m0 ∧ (m0.dmem.get? q).isSome ∧ (∀ x ∈ tkB a, ¬ InRange x.1 x.2 q) ∧
      ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∧ ¬ PoolMem pool wp T m0.dmem q := by
  have hfx := fixed_rod h ⟨r, hrd, hq⟩
  refine ⟨rodD_rs hrd, hfx.1, fun x hx hin => hfx.2.2.2 ⟨x, tkB_sub hx, hin⟩,
    fun hi => fragIt_rod h hS8 (.inr hi) ⟨r, hrd, hq⟩, fun hp => ?_⟩
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq
  exact ((h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r (rodD_ro hrd)).2 j hj).2 hp

/-- Table `t`'s receiver's bytes (`selfTables t`) are among `buildRod`'s. -/
theorem selfTables_rod {t : Nat} {r : BitVec 64 × Nat}
    (hr : r ∈ ProverAsm.Statement.tableRegions (selfTables t)) : r ∈ buildRod := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  refine rod_of_table ?_
  unfold selfTables at hx
  split at hx
  · simp only [List.mem_singleton] at hx
    subst hx
    simp [buildTables]
  · split at hx
    · simp only [List.mem_singleton] at hx
      subst hx
      simp [buildTables]
    · cases hx

/-- **The `KECCAK` fill's input lanes cover its height** (`FillInv`'s last conjunct) for `fa4`: table `5`'s height
`2^{taus[KECCAK]}` is `build`'s steps (`stepsOf`), and `keccakInputsOf` holds `25` lanes per step. -/
theorem fa4_keccak (a : BuildArgs) (M : Model4) {t : Nat} (ht : t < 6) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : DataMem) : kindOf t = .keccak → 25 * (fa4 a M t m0 g d).height ≤ (fa4 a M t m0 g d).inputs.size := by
  intro hk
  have ht5 : t = 5 := by
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | cases hk
  subst ht5
  exact keccakInputsOf_size a.blocks (stepsOf a)

/-- **A worker's cell kept** from table `t`'s fill cut to the call: the walk writes only the frame and `IN_TASK`. -/
theorem cell_kept (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {t : Nat}
    {R₂ : RtState → MachineData → Prop} {M : Model4} {st st1 : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cPd t)
      (PPd R₂ σs T sc pool wp k tb m0 (tkB a) M t) g st)
    {lf : Leaf} (hm : Match ((cPd t).envAt k g st.data) lf.S st1.data)
    (hok : callS4 [] [(0, 1448, 226)] (cPd t) (cFlP t) lf.S climF = true) {i : Nat} (hi : i < T) {q : BitVec 64}
    (hq : InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) : st1.data.dmem.get? q = st.data.dmem.get? q := by
  obtain ⟨⟨hPR, -⟩, -⟩ := hA.p
  obtain ⟨⟨⟨hB, -⟩, -⟩, -⟩ := id hPR
  refine hm.sameOutside_within hA.wf (writes_callS4 hok) q fun hx => ?_
  rcases lim4_cases hA.wf hx with hx | hx
  · rw [Fragment.base17 hA] at hx
    exact fragIt_cell h (.inl hx) hi hq
  · rw [hB.2.2.2.1] at hx
    exact fragIt_cell h (.inr hx) hi hq

/-- The fills' read-only data (`fillRodata`) are among `rodD`'s regions. -/
theorem fillRodata_rodD (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {r : BitVec 64 × Nat}
    (hr : r ∈ fillRodata) : r ∈ rodD := by
  simp only [fillRodata, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | rfl | rfl
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    refine List.mem_append_right _ (rodT h ?_).1
    simp only [List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact .inl (.inl (.inr hx))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (by simp only [buildTables, List.mem_append]; exact .inr hx))))))
    · exact .inr hx
  · exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
  · exact List.mem_append_left _ (List.mem_append_left _ (vtFill_sub (List.mem_map.mpr
      ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩)))

/-! ## `TableFillPre` at the call -/

/-- **`TABLES`' buffers are nonempty**: each `Vec`'s capacity at least `2^16`. -/
theorem gPowBlocks_pos {L : BitVec 64 × Nat → Prop} {d : DataMem} (h : GPowTablesMem L d) :
    ∀ b ∈ gPowBlocks d, 0 < b.2 := by
  intro b hb
  obtain ⟨-, -, -, h3 | ⟨h0, hk⟩⟩ := h
  · rw [gPowBlocks_nil h3] at hb
    cases hb
  · obtain ⟨k, hk2, rfl⟩ := (mem_gPowBlocks h0 b).mp hb
    obtain ⟨buf, cap, hc, -, -, hcap, -⟩ := hk k hk2
    rw [wordOf_usizeAt hc]
    dsimp only
    omega

/-- **What S4's cuts do not carry to table `t`'s fill call** (at `cPd t`, in `d`), which S1 to S3 give:
`g_powers`' buffer (ghosts 22, 26) holding `gpow`, none of S4's buffers; the `KECCAK` input
lanes (`q_keccak`'s states, ghost 204, `50 · steps` words, ghost 62 `steps`' log) in a buffer, apart from table `t`'s
nonempty windows; the program's instructions' buffer (221) and count (21); the height's shift (`44 + t`); S4's
buffers none of `TABLES`' buffers. -/
def Ctx4 (a : BuildArgs) (M : Model4) (t : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  let ins := keccakInputsOf a.blocks (stepsOf a)
  (g 26).toNat = a.run.span ∧ KsAt d.dmem (g 22) (ProverAsm.Model.Witness.Columns.gPowers a.run.span).toList ∧
    (g 22, 8 * (g 26).toNat) ∉ M.ba.blocks M.b ∧
    (BinOp.apply .shl .W64 (BitVec.ofNat 64 50) (g 62)).toNat = ins.size ∧ KsAt d.dmem (g 204) ins.toList ∧
    (∃ x ∈ M.ba.blocks M.b, 0 < x.2 ∧ ∀ q, InRange (g 204) (8 * ins.size) q → InRange x.1 x.2 q) ∧
    (∀ i < tableWidths.getD t 0, (tableWin M.wins t i).len ≠ 0 → ∀ q, InRange (g 204) (8 * ins.size) q →
      ¬ InRange (winAddr d.dmem (g 173) t i) (8 * (tableWin M.wins t i).len) q) ∧
    g 221 = BitVec.ofNat 64 (wordOf m0.dmem (off (proveBuildLoc.program m0) 8) 8) ∧ (g 21).toNat = a.prog.size ∧
    (BinOp.apply .shl .W64 1#64 (g (44 + t))).toNat = 2 ^ a.layout.taus.toList.getD t 0 ∧
    ∀ x ∈ M.ba.blocks M.b, 0 < x.2 → x ∉ gPowBlocks d.dmem

/-- **`fa4`'s windows are empty or of its height** (`TableFillPre`'s) from `WinsH`. -/
theorem winsH_fa4 {a : BuildArgs} {M : Model4} (hwh : WinsH a M) {t : Nat} (ht : t < 6) {m0 : MachineData}
    {g : Nat → BitVec 64} {d : DataMem} :
    ∀ w ∈ (fa4 a M t m0 g d).windows, w.2 = 0 ∨ w.2 = (fa4 a M t m0 g d).height := by
  intro w hw
  simp only [fa4, winsOf, List.mem_map, List.mem_range] at hw
  obtain ⟨i, hi, rfl⟩ := hw
  exact hwh t ht i (nc_width ht ▸ hi)

theorem fillPre4 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {Sl : Nat}
    (hSl : Sl + 8 ≤ S)
    (hRO₂ : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a)
      (RunD rt σs T pool wp cell sc m0 (tkB a)))
    {M : Model4} {t : Nat} (ht : t < 6) {st st1 : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cPd t)
      (PPd (RunD rt σs T pool wp cell sc m0 (tkB a)) σs T sc pool wp k tb m0 (tkB a) M t) g st)
    {lf : Leaf} (hm : Match ((cPd t).envAt k g st.data) lf.S st1.data)
    (hrsp : lf.S.reg .rsp = some (.ptr 0 0)) (hrdi : lf.S.reg .rdi = some (tableData.getD t (.lit 0)))
    (hrsi : lf.S.reg .rsi = some (.ptr 0 1352)) (hrcx : lf.S.reg .rcx = some (.var 222))
    (hrdx : lf.S.reg .rdx = some (.ptr rWin (16 * columnBases.getD t 0))) (hctx : ctx4 t lf.S = true)
    (hit : inTask0 lf.S = true) (hok : callS4 [] [(0, 1448, 226)] (cPd t) (cFlP t) lf.S climF = true)
    (hc4 : Ctx4 a M t m0 g st.data) (hwap : ProverAsm.Model.Witness.Columns.WinsApart M.wins) (hwh : WinsH a M)
    (hgbo : ∀ b ∈ gPowBlocks st.data.dmem, b ∈ gPowBlocks m0.dmem ∨ OffScratchAt st.data.dmem T sc.tbs sc.off b)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat}
    (hP : RunD rt σs T pool wp cell sc m0 (tkB a) σ st.data ∧ Blocks3 σs T sc m0 g σ st.data ∧
      PadRow σs T sc (tkB a) m0 M t g σ st.data ∧ B4 σs T sc m0 M t g σ st.data)
    (hr1 : RunD rt σs T pool wp cell sc m0 (tkB a) σ st1.data) (hb31 : Blocks3 σs T sc m0 g σ st1.data)
    (hB41 : B4 σs T sc m0 M t g σ st1.data) (hkb1 : KeepsB σs T sc m0 σ σ st.data st1.data)
    (hgpb : gPowBlocks st1.data.dmem = gPowBlocks st.data.dmem) (hready : PoolReady σ T pool wp cell { sc with lines } st1.data.dmem)
    (hsa : ∀ rs, (∀ q, InRegions rs q → CallReg σs T sc (tkB a) m0 (tb + addrOf inTaskDtpoffLabel) σ st1.data q) →
      SharedApart σ Sl pool wp T cell { sc with lines } rs st1.data ∧ ScratchPre T { sc with lines } rs)
    (hdm : ∀ q, DispatchMem Sl σ pool wp T { sc with lines } st1.data q → ¬ Fragment.InFrag m0 2888 q ∧
      ¬ InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) q ∧ ¬ InRegions buildRod q ∧
      ∀ b, FreshB σs T sc (tkB a) σ m0 b st1.data → ¬ InRange b.1 b.2 q) :
    TableFillPre rt Sl σ T pool wp cell tb { sc with lines } (kindOf t) (fa4 a M t m0 g st1.data.dmem) st1.data := by
  obtain ⟨⟨hPR, h165⟩, h222⟩ := hA.p
  obtain ⟨⟨⟨hB, -⟩, -⟩, h83, h86, hT, h87⟩ := id hPR
  obtain ⟨hr, hb3, hpr, hB4⟩ := hP
  have hbufB : g 26 = 0 ∨ FreshB σs T sc (tkB a) σ m0 (g 22, 8 * (g 26).toNat) st.data ∧
      (g 22, 8 * (g 26).toNat) ∉ gPowBlocks st.data.dmem :=
    Or.imp_right (fun hx => ⟨hx.1.mono fun _ h => absurd h List.not_mem_nil, hx.2⟩) hB4.2.2.2.2.2.2
  have hrs0 : (cPd t).rs[0]? = some (17, 2888 + 8) := rfl
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrsp1 : rspOf st1.data = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.rsp_frag hA hrs0 hm hrsp
  have hpre1 := hRO₂.pre hr1 hk0 hrsp1 hSl
  have hb0 : ((cPd t).envAt k g st.data).base 0 = Fragment.fragBase m0 :=
    ProverAsm.Commit.X64.Keep.base0 hA hrs0 _
  have hrsi' : reg st1.data .rsi = Fragment.fragBase m0 + BitVec.ofNat 64 1352 := by
    rw [show reg st1.data .rsi = _ from hm.regs _ _ hrsi]
    show ((cPd t).envAt k g st.data).base 0 + BitVec.ofInt 64 1352 = _
    rw [hb0]
    rfl
  have hrdx' : reg st1.data .rdx = off (g 173) (16 * columnBases.getD t 0) := by
    rw [show reg st1.data .rdx = _ from hm.regs _ _ hrdx]
    show ((cPd t).envAt k g st.data).base rWin + BitVec.ofInt 64 _ = _
    rw [show ((cPd t).envAt k g st.data).base rWin = g 173 from base3 (B := cPd t) rfl st.data rs3_24, off,
      show (16 : Int) * ↑(columnBases.getD t 0) = ((16 * columnBases.getD t 0 : Nat) : Int) by omega,
      BitVec.ofInt_natCast]
  obtain ⟨-, -, -, -, -, -, b6, b7, -, -, -, -, -, -, -, -, -, -, -, -, -, -, b22, b23, -, b25, -, b27, b28, -, -, -,
    -⟩ := id h
  obtain ⟨c0, c1, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := hc4
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have htkB : ∀ y ∈ tkB a, y ∈ a.taken := fun _ hy => tkB_sub hy
  -- the read-only data kept
  have hrk : ∀ q, InRegions rodD q → (m0.dmem.get? q).isSome → st1.data.dmem.get? q = m0.dmem.get? q := hr1.2.1
  -- a byte of a block handed out at the cut kept to the call
  have hfk : ∀ {x : BitVec 64 × Nat}, FreshB σs T sc (tkB a) σ m0 x st.data → ∀ q, InRange x.1 x.2 q →
      st1.data.dmem.get? q = st.data.dmem.get? q := fun hf q hq => fresh_kept h hS8 hA hm hok htkB hf hq
  have hpad := hpr.2.2.2.1
  have hpad1 : KsAt st1.data.dmem (g 224) (kindOf t).padding.toList := ksAt_agree hpad fun i hi =>
    hfk hpr.1.1 _ (inR _ (by simpa using hi))
  have hgp1 : KsAt st1.data.dmem (g 22) (ProverAsm.Model.Witness.Columns.gPowers a.run.span).toList :=
    ksAt_agree c1 fun i hi => by
      rcases hbufB with h0 | ⟨hf, -⟩
      · rw [h0] at c0
        simp [ProverAsm.Model.Witness.Columns.gPowers, ← c0] at hi
      · exact hfk hf _ (inR _ (by simpa [ProverAsm.Model.Witness.Columns.gPowers, c0] using hi))
  have hin1 : KsAt st1.data.dmem (g 204) (keccakInputsOf a.blocks (stepsOf a)).toList := by
    obtain ⟨x, hx, hx0, hxin⟩ := c6
    have hxf : FreshB σs T sc (tkB a) σ m0 x st.data :=
      (hB4.1 x (by rw [(blocks_fillsTo _ _ _ _ t).1]; exact hx) hx0).mono fun _ h => absurd h List.not_mem_nil
    exact ksAt_agree c5 fun i hi => hfk hxf _ (hxin _ (inR _ (by simpa using hi)))
  have hwa1 : WindowsAt st1.data.dmem (off (g 173) (16 * columnBases.getD t 0)) (winsOf st1.data.dmem (g 173) M.wins t) :=
    windowsAt4 hB41.2.2.2.1 hb31.2.2.1.1.2.2.1 ht
  have h18 : ((cPd t).envAt k g st.data).base 1 = proveBuildLoc.exec m0 :=
    (base3 (B := cPd t) rfl st.data (j := 18) rfl).trans hB.2.1
  have hcw : CtxWords st1.data.dmem (Fragment.fragBase m0 + BitVec.ofNat 64 1352) (kindOf t)
      (fa4 a M t m0 g st1.data.dmem) (g 224) (off (proveBuildLoc.exec m0) 56) (proveBuildLoc.exec m0) (g 22) (g 221)
      (g 204) := by
    have := ctxWords4 hm (Fragment.region0 hA hrs0 st.data) hctx (fa := fa4 a M t m0 g st1.data.dmem)
      hpr.2.1 hpr.2.2.1 (by have := hpad.1; unfold NoWrap at this; simp at this; omega) (c0.trans (by simp [fa4, ProverAsm.Model.Witness.Columns.gPowers])) c9 c4 c10
    rwa [show (Sym.ptr 1 56).eval ((cPd t).envAt k g st.data) = off (proveBuildLoc.exec m0) 56 by
        show ((cPd t).envAt k g st.data).base 1 + BitVec.ofInt 64 56 = _
        rw [h18]
        rfl,
      show (Sym.ptr 1 0).eval ((cPd t).envAt k g st.data) = proveBuildLoc.exec m0 by
        show ((cPd t).envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
        rw [h18]
        exact BitVec.add_zero _] at this
  obtain ⟨⟨hce, -, -, -, -, htr, -⟩, ⟨pb, hpv, hops⟩, -⟩ := h.args
  have hpb : g 221 = pb := by
    obtain ⟨_, -, h8, -⟩ := hpv
    rw [c8, wordOf_usizeAt h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hdet := fun d' => fa4_det (d := st1.data.dmem) (d' := d') hcw ⟨hpad1, hpr.2.2.2.2⟩ htr hce
    (by rw [hpb]; exact hops) (fun q hq => args_kept h hS8 hA hm hok c8 hq) hgp1 hin1 hwa1
  -- the facts at the call
  have hla : LiveApart σ st1.data.dmem := hpre1.2.2.1
  have hgot : GotSlots σ st1.data.dmem := hpre1.2.2.2.2.1
  have hgpt : GPowTablesAt σ st1.data.dmem := hr1.2.2.1
  obtain ⟨lines0, hD1⟩ := hr1.1
  have hfbN := Fragment.fragBase_toNat (m := m0) h.frame.1
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have hS0 := h.rtPre.1.1
  have hdm' : ∀ q, DispatchMem Sl σ pool wp T { sc with lines } st1.data q →
      ∀ b, FreshB σs T sc (tkB a) σ m0 b st1.data → ¬ InRange b.1 b.2 q := fun q hq => (hdm q hq).2.2.2
  -- the frame's bytes
  have hfr : ∀ j, 8 ≤ j → j < 2896 → Fragment.InFrag m0 2888 (Fragment.fragBase m0 + BitVec.ofNat 64 j) ∧
      InRange (rspOf m0) 2888 (Fragment.fragBase m0 + BitVec.ofNat 64 j) := fun j h8 hj =>
    ⟨inR _ (by omega), by rw [Fragment.fragBase_add m0 h8]; exact inR _ (by omega)⟩
  have hfrS : ∀ j, 8 ≤ j → j < 2896 → ¬ scratchRet st1.data Sl (Fragment.fragBase m0 + BitVec.ofNat 64 j) := by
    intro j h8 hj hs
    unfold scratchRet at hs
    rw [hrsp1] at hs
    have hsub : (Fragment.fragBase m0 - BitVec.ofNat 64 Sl).toNat = (rspOf m0).toNat - 8 - Sl := by
      rw [Fragment.sub_toNat (by omega), hfbN]
    rw [inRange_iff (by rw [hsub]; omega), hsub, toNat_add_ofNat _ _ (by omega), hfbN] at hs
    omega
  have hfeq : ∀ j j', j < 2896 → j' < 2896 → Fragment.fragBase m0 + BitVec.ofNat 64 j =
      Fragment.fragBase m0 + BitVec.ofNat 64 j' → j = j' := fun j j' hj hj' he => by
    have := congrArg BitVec.toNat he
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
    omega
  have hITm : (tb + addrOf inTaskDtpoffLabel, 1) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] :=
    List.mem_append_right _ List.mem_cons_self
  have hfrIT : ∀ q, InRange (rspOf m0) 2888 q → ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q := fun q hq hi =>
    (h.read hITm).2.2.2 q ⟨_, List.mem_singleton_self _, hq⟩ ⟨_, List.mem_singleton_self _, hi⟩
  -- `filled`'s bytes: the frame's `1448` to `1456`
  have hfl : ∀ q, InRange (off (Fragment.fragBase m0 + BitVec.ofNat 64 1352) 96) 8 q → ∃ j, 1448 ≤ j ∧ j < 1456 ∧
      q = Fragment.fragBase m0 + BitVec.ofNat 64 j := fun q hq => by
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    refine ⟨1448 + j, by omega, by omega, ?_⟩
    rw [off, add_ofNat_add, add_ofNat_add, show 1352 + (96 + j) = 1448 + j by omega]
  -- a byte of the windows is one of a nonempty window of table `t`, in a block of S4's buffers
  have hwin : ∀ q, InRegions (fa4 a M t m0 g st1.data.dmem).regions q → ∃ i < tableWidths.getD t 0,
      (tableWin M.wins t i).len ≠ 0 ∧ InRange (winAddr st1.data.dmem (g 173) t i) (8 * (tableWin M.wins t i).len) q := by
    rintro q ⟨r, hr, hin⟩
    simp only [FillArgs.regions, List.mem_map] at hr
    obtain ⟨w, hw, rfl⟩ := hr
    simp only [fa4, winsOf, List.mem_map, List.mem_range] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    refine ⟨i, nc_width ht ▸ hi, fun h0 => ?_, hin⟩
    unfold InRange at hin
    dsimp only at hin
    omega
  have hwinB : ∀ q, InRegions (fa4 a M t m0 g st1.data.dmem).regions q → ∃ x, FreshB σs T sc (tkB a) σ m0 x st1.data ∧
      x ∈ M.ba.blocks M.b ∧ InRange x.1 x.2 q := by
    intro q hq
    obtain ⟨i, -, hl, hin⟩ := hwin q hq
    obtain ⟨hpos, hq', -⟩ := hB41.win_in hl hin
    have hx := List.mem_of_getElem? (blocks_get M.ba hpos)
    refine ⟨_, (hB41.1 _ hx (by simp only; omega)).mono (fun _ h => absurd h List.not_mem_nil), ?_, hq'⟩
    rwa [(blocks_fillsTo _ _ _ _ t).1] at hx
  have hwinE : ∀ i < tableWidths.getD t 0, winAddr st1.data.dmem (g 173) t i = winAddr st.data.dmem (g 173) t i := by
    intro i hi
    unfold winAddr
    congr 1
    refine wordOf_congr fun j hj => hfk (hb3.2.2.1.mono fun _ h => absurd h List.not_mem_nil) _ ?_
    rw [off, add_ofNat_add]
    exact inR _ (by have := col_lt ht hi; omega)
  have hwsC : ∀ q, InRegions ((fa4 a M t m0 g st1.data.dmem).regions ++ [(off (Fragment.fragBase m0 + BitVec.ofNat 64 1352) 96, 8), (tb + addrOf inTaskDtpoffLabel, 1)]) q → InRegions (fa4 a M t m0 g st1.data.dmem).regions q ∨
      InRange (off (Fragment.fragBase m0 + BitVec.ofNat 64 1352) 96) 8 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q := by
    rintro q ⟨r, hr, hin⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hr | rfl | rfl
    · exact .inl ⟨r, hr, hin⟩
    · exact .inr (.inl hin)
    · exact .inr (.inr hin)
  -- the bytes the fill reads, by class
  have hrdF : ∀ x, FreshB σs T sc (tkB a) σ m0 x st1.data → x ∉ gPowBlocks st1.data.dmem → ∀ q, InRange x.1 x.2 q →
      ¬ InRegions (fa4 a M t m0 g st1.data.dmem).regions q → ¬ σ.own q ∧ ¬ scratchRet st1.data Sl q ∧ ¬ InRegions ((fa4 a M t m0 g st1.data.dmem).regions ++ [(off (Fragment.fragBase m0 + BitVec.ofNat 64 1352) 96, 8), (tb + addrOf inTaskDtpoffLabel, 1)]) q ∧
        ¬ PoolMem pool wp T st1.data.dmem q ∧ ¬ InRegions (({ sc with lines } : Scratches).regions T) q ∧
        GotApart q 1 ∧ ¬ InRange (addrOf gPowTablesLabel) 56 q ∧ ¬ InRegions (gPowBlocks st1.data.dmem) q := by
    intro x hx hng q hq hnw
    obtain ⟨ho, hs, hp, hrg, hg, htab, hgb, hfr', hit'⟩ :=
      fresh_read h hS8 (fun _ h => h) hrsp1 hSl hla hgot hgpt hdm' hx hng hq
    refine ⟨ho, hs, fun hw => ?_, hp, hrg, hg, htab, hgb⟩
    rcases hwsC q hw with hw | hw | hw
    · exact hnw hw
    · obtain ⟨j, hj1, hj2, rfl⟩ := hfl q hw
      exact hfr' (hfr j (by omega) (by omega)).1
    · exact hit' hw
  have hrdR : ∀ r ∈ rsPre tb a m0, ∀ q, InRange r.1 r.2 q → (m0.dmem.get? q).isSome →
      (∀ x ∈ tkB a, ¬ InRange x.1 x.2 q) → ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q →
      ¬ PoolMem pool wp T m0.dmem q → ¬ σ.own q ∧ ¬ scratchRet st1.data Sl q ∧ ¬ InRegions ((fa4 a M t m0 g st1.data.dmem).regions ++ [(off (Fragment.fragBase m0 + BitVec.ofNat 64 1352) 96, 8), (tb + addrOf inTaskDtpoffLabel, 1)]) q ∧
        ¬ PoolMem pool wp T st1.data.dmem q ∧ ¬ InRegions (({ sc with lines } : Scratches).regions T) q ∧
        GotApart q 1 ∧ ¬ InRange (addrOf gPowTablesLabel) 56 q ∧ ¬ InRegions (gPowBlocks st1.data.dmem) q := by
    intro r hr q hq hmap hnt hit hpm
    obtain ⟨i, hi, rfl⟩ := inRange_eq hq
    obtain ⟨ho, hs, hrg, hg, htab, hgb, hfb, -⟩ := rs_read h hr1 hrsp1 hSl hready hr hi hnt hmap
    refine ⟨ho, hs, fun hw => ?_, fun hp => hpm (hD1.2.2.2.1 _ hp), hrg, hg, htab, hgb⟩
    rcases hwsC _ hw with hw | hw | hw
    · obtain ⟨x, hx, -, hin⟩ := hwinB _ hw
      exact hfb x hx hin
    · obtain ⟨j, hj1, hj2, he⟩ := hfl _ hw
      exact rs_notFrag h hS8 hr hq (he ▸ (hfr j (by omega) (by omega)).1)
    · exact hit hw
  have hrdFr : ∀ j, 8 ≤ j → j < 1448 → ¬ σ.own (Fragment.fragBase m0 + BitVec.ofNat 64 j) ∧ ¬ scratchRet st1.data Sl (Fragment.fragBase m0 + BitVec.ofNat 64 j) ∧ ¬ InRegions ((fa4 a M t m0 g st1.data.dmem).regions ++ [(off (Fragment.fragBase m0 + BitVec.ofNat 64 1352) 96, 8), (tb + addrOf inTaskDtpoffLabel, 1)]) (Fragment.fragBase m0 + BitVec.ofNat 64 j) ∧
        ¬ PoolMem pool wp T st1.data.dmem (Fragment.fragBase m0 + BitVec.ofNat 64 j) ∧ ¬ InRegions (({ sc with lines } : Scratches).regions T) (Fragment.fragBase m0 + BitVec.ofNat 64 j) ∧
        GotApart (Fragment.fragBase m0 + BitVec.ofNat 64 j) 1 ∧ ¬ InRange (addrOf gPowTablesLabel) 56 (Fragment.fragBase m0 + BitVec.ofNat 64 j) ∧ ¬ InRegions (gPowBlocks st1.data.dmem) (Fragment.fragBase m0 + BitVec.ofNat 64 j) := by
    intro j h8 hj
    obtain ⟨hif, hir⟩ := hfr j h8 (by omega)
    have hd := fun hq => (hdm _ hq).1 hif
    refine ⟨fun ho => hd (.inr (.inl ho)), hfrS j h8 (by omega), fun hw => ?_, fun hp => hd (.inr (.inr (.inr (.inl hp)))),
      fun hc => ?_, fun l hl i hi hin => fragIt_got h (.inl hif) l hl i hi (inRange_one hin).symm,
      fun ht => tables_apart h ht (.inl hir), fun hb => (gpow_off h hS8 htkB hr1 (.inr hb)).1 hif⟩
    · rcases hwsC _ hw with hw | hw | hw
      · obtain ⟨x, hx, -, hin⟩ := hwinB _ hw
        exact (fresh_off h hS8 htkB hx hin).2 hif
      · obtain ⟨j', hj1, hj2, he⟩ := hfl _ hw
        have := hfeq j j' (by omega) (by omega) he
        omega
      · exact hfrIT _ hir hw
    · obtain ⟨i, hi, hc | hc⟩ := regions_cases hc
      · exact hd (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inl hc⟩)))))
      · exact hd (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hc⟩)))))
  have hreads : ∀ p, (fa4 a M t m0 g st1.data.dmem).reads p → ¬ σ.own p ∧ ¬ scratchRet st1.data Sl p ∧ ¬ InRegions ((fa4 a M t m0 g st1.data.dmem).regions ++ [(off (Fragment.fragBase m0 + BitVec.ofNat 64 1352) 96, 8), (tb + addrOf inTaskDtpoffLabel, 1)]) p ∧
        ¬ PoolMem pool wp T st1.data.dmem p ∧ ¬ InRegions (({ sc with lines } : Scratches).regions T) p ∧
        GotApart p 1 ∧ ¬ InRange (addrOf gPowTablesLabel) 56 p ∧ ¬ InRegions (gPowBlocks st1.data.dmem) p := by
    intro p hp
    have hargs : ArgReads a m0 (g 221) p → ¬ σ.own p ∧ ¬ scratchRet st1.data Sl p ∧ ¬ InRegions ((fa4 a M t m0 g st1.data.dmem).regions ++ [(off (Fragment.fragBase m0 + BitVec.ofNat 64 1352) 96, 8), (tb + addrOf inTaskDtpoffLabel, 1)]) p ∧
        ¬ PoolMem pool wp T st1.data.dmem p ∧ ¬ InRegions (({ sc with lines } : Scratches).regions T) p ∧
        GotApart p 1 ∧ ¬ InRange (addrOf gPowTablesLabel) 56 p ∧ ¬ InRegions (gPowBlocks st1.data.dmem) p := fun hq => by
      obtain ⟨r, hr, hq, hmap, hnt, hit, hpm⟩ := args_rs h c8 hq
      exact hrdR r hr p hq hmap hnt hit hpm
    rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · obtain ⟨j, hj, rfl⟩ := inRange_eq hp
      rw [add_ofNat_add]
      exact hrdFr _ (by omega) (by omega)
    · have hW := hb31.2.2.1.mono (tk' := tkB a) fun _ h => absurd h List.not_mem_nil
      have hcb : 16 * columnBases.getD t 0 + 16 * (kindOf t).nCommittedColumns ≤ 16 * nCols := by
        rw [nc_width ht, ProverAsm.Model.Witness.Columns.tableWidths_eq, show nCols = 210 from rfl]
        rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [columnBases]
      obtain ⟨j, hj, rfl⟩ := inRange_eq hp
      have hpW : InRange (g 173) (16 * nCols) (off (g 173) (16 * columnBases.getD t 0) + BitVec.ofNat 64 j) := by
        rw [off, add_ofNat_add]
        exact inR _ (by omega)
      refine hrdF _ hW (hb31.2.2.2 _ (by simp)) _ hpW fun hw => ?_
      obtain ⟨x, -, hx, hin⟩ := hwinB _ hw
      exact (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hB41.2.2.1).2).2).1 x
        (by rwa [(blocks_fillsTo _ _ _ _ t).1]) _ hpW hin
    · exact hargs (.inl hp)
    · exact hargs (.inr (.inl hp))
    · exact hargs (.inr (.inr (.inl hp)))
    · exact hargs (.inr (.inr (.inr (.inl hp))))
    · rw [← c0] at hp
      rcases hbufB with h0 | ⟨hF, hFn⟩
      · rw [h0] at hp
        simp [InRange] at hp
      · have hF1 := hkb1 _ _ hF hF.1.1
        refine hrdF _ hF1 (by rw [hgpb]; exact hFn) p hp fun hw => ?_
        obtain ⟨x, hx, hxb, hin⟩ := hwinB p hw
        exact live_apart hla hF1.1.1 hx.1.1 (fun e => c3 (e ▸ hxb)) hp hin
    · exact hargs (.inr (.inr (.inr (.inr hp))))
    · obtain ⟨x, hx, hx0, hxin⟩ := c6
      have hxf := (hB41.1 x (by rw [(blocks_fillsTo _ _ _ _ t).1]; exact hx) hx0).mono (tk' := tkB a)
        fun _ h => absurd h List.not_mem_nil
      refine hrdF _ hxf (by rw [hgpb]; exact c11 x hx hx0) p (hxin p hp) fun hw => ?_
      obtain ⟨i, hi, hl, hin⟩ := hwin p hw
      exact c7 i hi hl p hp (by rwa [← hwinE i hi])
    · have hF1 := hkb1 _ _ hpr.1.1 hpr.1.1.1.1
      refine hrdF _ hF1 (by rw [hgpb]; exact hpr.1.2.1) p hp fun hw => ?_
      obtain ⟨x, hx, hxb, hin⟩ := hwinB p hw
      exact live_apart hla hF1.1.1 hx.1.1 (fun e => hpr.1.2.2.2 (e ▸ hxb)) hp hin
    · obtain ⟨r, hr, hq⟩ := hp
      obtain ⟨hrs, hmap, hnt, hit, hpm⟩ := rod_rs (pool := pool) (wp := wp) (T := T) h hS8 (List.mem_append_right _ (selfTables_rod hr)) hq
      exact hrdR r hrs p hq hmap hnt hit hpm
  have hmapD : ∀ q, ¬ DispatchMem Sl σ pool wp T { sc with lines } st1.data q → (st1.data.dmem.get? q).isSome :=
    fun q hn => by
      cases hq : st1.data.dmem.get? q with
      | none => exact absurd (.inr (.inr (.inl (by rw [hq]; rfl)))) hn
      | some _ => rfl
  have hoff1 : ∀ (b : BitVec 64) (n : Nat), NoWrap b n → 0 < n → (∀ q, InRange b n q → ¬ scratchRet st1.data Sl q) →
      OffStack st1.data Sl b n := by
    intro b n hnw hn hq
    refine ⟨hnw, ?_⟩
    have hsub : (rspOf st1.data - BitVec.ofNat 64 Sl).toNat = (rspOf m0).toNat - 8 - Sl := by
      rw [hrsp1, Fragment.sub_toNat (by omega), hfbN]
    have hsnw : NoWrap (rspOf st1.data - BitVec.ofNat 64 Sl) (Sl + 8) := by
      unfold NoWrap
      rw [hsub]
      omega
    have hcs := fun {q : BitVec 64} (hs : InRange (rspOf st1.data - BitVec.ofNat 64 Sl) (Sl + 8) q) =>
      (show scratchRet st1.data Sl q from hs)
    unfold NoWrap at hnw
    unfold Apart
    rw [hsub]
    refine Classical.byContradiction fun hc => ?_
    rcases Nat.le_total b.toNat ((rspOf m0).toNat - 8 - Sl) with hle | hle
    · exact hq _ ((inRange_iff hnw).mpr ⟨by rw [hsub]; omega, by rw [hsub]; omega⟩)
        (hcs ((inRange_iff hsnw).mpr ⟨Nat.le_refl _, by omega⟩))
    · exact hq b ((inRange_iff hnw).mpr ⟨Nat.le_refl _, by omega⟩)
        (hcs ((inRange_iff hsnw).mpr ⟨by rw [hsub]; omega, by rw [hsub]; omega⟩))
  have hoff : ∀ (b : BitVec 64) (n : Nat), NoWrap b n → 0 < n → (∀ q, InRange b n q → ¬ scratchRet m0 S q) →
      OffStack st1.data Sl b n := fun b n hnw hn hq =>
    hoff1 b n hnw hn fun q hb hs => hq q hb (Fragment.callee_scratchRet h.rtPre.1 hSl hrsp1 hs)
  have hITrs : (tb + addrOf inTaskDtpoffLabel, 1) ∈ rsPre tb a m0 :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))
  have hcr : ∀ q, InRegions (((fa4 a M t m0 g st1.data.dmem).regions ++ [(off (Fragment.fragBase m0 + BitVec.ofNat 64 1352) 96, 8), (tb + addrOf inTaskDtpoffLabel, 1)]) ++ [(addrOf gPowTablesLabel, 56)] ++ vtFill) q →
      CallReg σs T sc (tkB a) m0 (tb + addrOf inTaskDtpoffLabel) σ st1.data q := by
    rintro q ⟨r, hr, hin⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((hr | rfl | rfl) | rfl) | hr
    · obtain ⟨x, hx, -, hin'⟩ := hwinB q ⟨r, hr, hin⟩
      exact .inr (.inl ⟨x, hx, hin'⟩)
    · obtain ⟨j, hj1, hj2, rfl⟩ := hfl q hin
      exact .inl (hfr j (by omega) (by omega)).1
    · exact .inr (.inr (.inr (.inr hin)))
    · exact .inr (.inr (.inl hin))
    · exact .inr (.inr (.inr (.inl ⟨r, hr, hin⟩)))
  obtain ⟨hSA, hSP⟩ := hsa _ hcr
  have hfixT : ∀ {q}, Fixed σs T sc m0 a.taken q → Fixed σs T sc m0 (tkB a) q := fun hf =>
    ⟨hf.1, hf.2.1, hf.2.2.1, fun ⟨x, hx, hin⟩ => hf.2.2.2 ⟨x, tkB_sub hx, hin⟩⟩
  -- `TABLES`' buffers off the scratches at the call: the start's are fixed bytes, the others off them (`hgbo`)
  have hscr : ∀ q, InRegions (gPowBlocks st1.data.dmem) q → ∀ i < T,
      ¬ InScratch (scratchCell (sc.tbs i) sc.off) (lines i) q := by
    rintro q ⟨b, hb, hq⟩ i hi hin
    rw [hgpb] at hb
    rcases hgbo b hb with hb0 | ⟨hl, hc⟩
    · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
      have hlv := gPowBlocks_live (h.gpow).2 b hb0
      have hreg0 : ¬ InRegions (sc.regions T) (b.1 + BitVec.ofNat 64 j) := fun hreg =>
        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hreg ⟨b, List.mem_append_right _ hb0, inR _ hj⟩
      have hfx : Fixed σs T sc m0 (tkB a) (b.1 + BitVec.ofNat 64 j) :=
        ⟨(h.rtPre.2.2.1.2.2 b hlv).1 j hj, h.rtPre.2.2.1.1 b hlv j hj, fun hr => hreg0 (inRegions_blocks hr),
          fun ⟨x, hx, hxin⟩ => gpow0_apart h ⟨b, hb0, inR _ hj⟩
            (.inr ⟨x, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (tkB_sub hx))), hxin⟩)⟩
      rcases hin with hin | hin
      · exact hreg0 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hin⟩
      · exact (fixed_call hr1 hready hfx).2.1 i hi hin
    · have hsa := (hready.2.2.2.1 i hi).1
      rcases hin with hin | hin
      · exact hc i hi q hq hin
      · have hck : ∀ o j, o + j < scratchCellBytes →
            st.data.dmem.get? (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
              st1.data.dmem.get? (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
          fun o j hoj => (cell_kept h hA hm hok hi (inR2 _ hoj)).symm
        exact hl i hi _ _ (wordAt_agree hsa.2.1 fun j hj => hck 8 j (by unfold scratchCellBytes; omega))
          (wordAt_agree hsa.2.2.1 fun j hj => hck 16 j (by unfold scratchCellBytes; omega)) q hq hin
  -- what the job's claims read besides the arguments: off the runtime's state and the scratches, off the stack,
  -- apart from `ws`
  have hT56 : ∀ q, InRange (addrOf gPowTablesLabel) 56 q → ¬ InRegions ((fa4 a M t m0 g st1.data.dmem).regions ++
      [(off (Fragment.fragBase m0 + BitVec.ofNat 64 1352) 96, 8), (tb + addrOf inTaskDtpoffLabel, 1)]) q := by
    intro p hp hq
    rcases hwsC _ hq with hw | hw | hw
    · obtain ⟨x, hx, -, hin⟩ := hwinB _ hw
      exact (fixed_tables h hp).not_src htkB (src_fresh hx hin)
    · obtain ⟨j, hj1, hj2, rfl⟩ := hfl _ hw
      exact tables_apart h hp (.inl (hfr j (by omega) (by omega)).2)
    · exact tables_apart h hp (.inr ⟨_, hITrs, hw⟩)
  have hgbW : ∀ q, InRegions (gPowBlocks st1.data.dmem) q → ¬ InRegions ((fa4 a M t m0 g st1.data.dmem).regions ++
      [(off (Fragment.fragBase m0 + BitVec.ofNat 64 1352) 96, 8), (tb + addrOf inTaskDtpoffLabel, 1)]) q := by
    intro p hp hq
    obtain ⟨hnf, hnit, -, -, -, hnb⟩ := gpow_off h hS8 htkB hr1 (.inr hp)
    rcases hwsC _ hq with hw | hw | hw
    · obtain ⟨x, hx, hxb, hin⟩ := hwinB _ hw
      exact hnb x hx (by rw [hgpb]; exact c11 x hxb hx.2.1) hin
    · obtain ⟨j, hj1, hj2, rfl⟩ := hfl _ hw
      exact hnf (hfr j (by omega) (by omega)).1
    · exact hnit hw
  have hrodOff : ∀ p, InRegions (ProverAsm.Statement.tableRegions (tableFillTables ++ unwrittenCellTables ++
        ProverAsm.Statement.Keccak.keccakFTables) ++
        [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize),
          (addrOf gPowInitVtableLabel, 40), (addrOf gPowTablesLabel, 56)] ++ gPowBlocks st1.data.dmem) p →
      OffRt σ T sc.tbs sc.off lines p ∧ ¬ scratchRet st1.data Sl p ∧ ¬ InRegions ((fa4 a M t m0 g st1.data.dmem).regions ++
        [(off (Fragment.fragBase m0 + BitVec.ofNat 64 1352) 96, 8), (tb + addrOf inTaskDtpoffLabel, 1)]) p := by
    rintro p ⟨r, hr, hin⟩
    have hsc : ¬ InRegions (({ sc with lines } : Scratches).regions T) p → ∀ i < T,
        ¬ InScratch (scratchCell (sc.tbs i) sc.off) (lines i) p := fun hn i hi hc =>
      hn (hc.elim (fun hc => ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩)
        fun hc => ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hc⟩)
    -- a region of the fills' read-only data: one of `rodD`'s
    have hrod : r ∈ fillRodata → OffRt σ T sc.tbs sc.off lines p ∧ ¬ scratchRet st1.data Sl p ∧
        ¬ InRegions ((fa4 a M t m0 g st1.data.dmem).regions ++
          [(off (Fragment.fragBase m0 + BitVec.ofNat 64 1352) 96, 8), (tb + addrOf inTaskDtpoffLabel, 1)]) p := fun hr => by
      obtain ⟨hrs, hmap, hnt, hit, hpm⟩ := rod_rs (pool := pool) (wp := wp) (T := T) h hS8 (fillRodata_rodD h hr) hin
      obtain ⟨ho, hs, hw, -, hrg, hg, -, -⟩ := hrdR r hrs p hin hmap hnt hit hpm
      exact ⟨⟨ho, hg, hsc hrg⟩, hs, hw⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (hr | rfl | rfl | rfl) | hr
    · exact hrod (List.mem_append_left _ hr)
    · exact hrod (List.mem_append_right _ List.mem_cons_self)
    · exact hrod (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · -- `TABLES`' 56 bytes
      obtain ⟨j, hj, rfl⟩ := inRange_eq hin
      have hfc := fixed_call hr1 hready (hfixT (fixed_tables h (inR _ hj)))
      refine ⟨⟨hgpt.1 j hj, ProverAsm.Commit.X64.Keep.GotApart.sub h.gotTables fun x hx => inRange_one hx ▸ inR _ hj,
        fun i hi hc => hc.elim (fun hc => h.scratchTables
          ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩ (inR _ hj))
          (hfc.2.1 i hi)⟩,
        fun hs => Fragment.not_scratchRet_of_offStack h.rtPre.1 b25 (inR _ hj)
          (Fragment.callee_scratchRet h.rtPre.1 hSl hrsp1 hs), hT56 _ (inR _ hj)⟩
    · -- `TABLES`' buffers
      have hp : InRegions (gPowBlocks st1.data.dmem) p := ⟨r, hr, hin⟩
      have hlv := gPowBlocks_live hgpt.2 r hr
      obtain ⟨j, hj, rfl⟩ := inRange_eq hin
      exact ⟨⟨hla.1 r hlv j hj, ProverAsm.Commit.X64.Keep.GotApart.sub (hgot.2.1 r hlv)
          fun x hx => inRange_one hx ▸ inR _ hj, hscr _ hp⟩,
        fun hs => (gpow_off h hS8 htkB hr1 (.inr hp)).2.2.1 (Fragment.callee_scratchRet h.rtPre.1 hSl hrsp1 hs),
        hgbW _ hp⟩
  have hgbRod : RegionsApart (gPowBlocks st1.data.dmem) (fillRodata ++ [(addrOf gPowTablesLabel, 56)]) := by
    rintro q hq ⟨r, hr, hin⟩
    rcases List.mem_append.mp hr with hr | hr
    · have hrd := fillRodata_rodD h hr
      exact gpow0_apart h ((fixed_call hr1 hready (hfixT (fixed_rod h ⟨r, hrd, hin⟩))).2.2.2 hq)
        (.inr ⟨r, rodD_rs hrd, hin⟩)
    · rw [List.mem_singleton.mp hr] at hin
      exact gpow0_tables h ((fixed_call hr1 hready (hfixT (fixed_tables h hin))).2.2.2 hq) hin
  have harith : ∀ x, kindOf t = .arith x → (fa4 a M t m0 g st1.data.dmem).reads (reg st1.data .rdi) := by
    intro x hk
    have h0 : ∀ l : BitVec 64, InRange l 1 l := fun l => by unfold InRange; simp
    rw [show reg st1.data .rdi = _ from hm.regs _ _ hrdi]
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, List.mem_singleton_self _, h0 _⟩)))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, List.mem_singleton_self _, h0 _⟩)))))))))
    all_goals cases hk
  unfold TableFillPre
  dsimp only
  rw [hrsi', hrdx']
  refine ⟨hm.df.trans hB.1, ?_, hpre1, hready, fun i hi => hk0 _ (b6 i hi), wordAt_agree b7 fun i hi =>
      hrk _ ⟨(addrOf inTaskTlsIndexLabel, 16), List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self), inR2 (k := 8) (j := i) _ (by omega)⟩ (b7.1 i hi), ?_, ?_, ?_, by simp [fa4, winsOf],
    (hdet _ fun _ _ => rfl).1, (hdet _ fun _ _ => rfl).2, ?_, ?_, fun i hi => .inl (inR _ hi),
    fun i hi => .inr (.inl (inR _ hi)), harith, ?_, ?_, hdet, ?_, fa4_keccak a M ht m0 g st1.data.dmem,
    winsH_fa4 hwh ht, h.rowsFit t ht, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrodOff, h.rodataPlaced, hgbRod,
    gpow_notPool h htkB hr1 fun _ hp => hD1.2.2.2.1 _ hp, ?_, ?_⟩
  · rw [hrsp1, hfbN]
    have := h.2.1
    have := h.frame.1
    omega
  · have h4 : ((cPd t).envAt k g st.data).regions[4]? = some (tb + addrOf inTaskDtpoffLabel, 1) := by
      rw [show ((cPd t).envAt k g st.data).regions = (cPd t).regions g from rfl, Cut.regions_get,
        show (cPd t).rs = rs3 from rfl, show rs3[4]? = some (56, 1) from rfl, Option.map_some, hB.2.2.2.1]
    exact inTask_zero hm h4 hit
  · rw [show reg st1.data .rdi = _ from hm.regs _ _ hrdi]
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ((tablesOf h hRO₂ hSl hr1 hk0 hrsp1 (L := [(".Lanon.fa7bb112913a791c48da4d7d7df50f96.255", [1])])
        (by simp [buildTables])).1 _ List.mem_cons_self).1.1
    · exact ((tablesOf h hRO₂ hSl hr1 hk0 hrsp1 (L := [(".Lanon.d74135bdccc798679365a46b1d65ca28.126", [0])])
        (by simp [buildTables])).1 _ List.mem_cons_self).1.1
    all_goals trivial
  · rw [show reg st1.data .rcx = _ from hm.regs _ _ hrcx]
    exact h222
  · unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · have hnw := hb31.2.2.1.1.2.2.2.1
    have hcb : 16 * columnBases.getD t 0 + 16 * (kindOf t).nCommittedColumns ≤ 16 * nCols ∧
        0 < (kindOf t).nCommittedColumns := by
      rw [nc_width ht, ProverAsm.Model.Witness.Columns.tableWidths_eq, show nCols = 210 from rfl]
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [columnBases]
    unfold NoWrap at hnw ⊢
    dsimp only at hnw
    rw [off, toNat_add_ofNat _ _ (by omega)]
    omega
  · intro ta hta i hi
    have e : ta = off (proveBuildLoc.exec m0) 56 :=
      BitVec.eq_of_toNat_eq ((wordOf_usizeAt hta).symm.trans (wordOf_usizeAt hcw.2.2.2.1))
    subst e
    have : traceRowsOff (kindOf t) ≤ 160 := by
      unfold traceRowsOff
      split <;> (try split) <;> omega
    refine .inr (.inr (.inl ?_))
    rw [off, off, add_ofNat_add]
    exact inR _ (by omega)
  · intro pp hpp i hi
    have e : pp = g 224 := BitVec.eq_of_toNat_eq ((wordOf_usizeAt hpp).symm.trans (wordOf_usizeAt hcw.2.1))
    subst e
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (inR _ hi))))))))))
  · -- the bytes the fill reads are data memory
    intro p hp
    have hFm : ∀ {x : BitVec 64 × Nat}, FreshB σs T sc (tkB a) σ m0 x st1.data → InRange x.1 x.2 p →
        (st1.data.dmem.get? p).isSome := fun hx hq => by
      obtain ⟨j, hj, he⟩ := inRange_eq hq
      rw [he]
      exact hx.1.2.2.1 j hj
    have hAm : ArgReads a m0 (g 221) p → (st1.data.dmem.get? p).isSome := fun hq => by
      obtain ⟨-, -, -, hmap, -⟩ := args_rs (pool := pool) (wp := wp) (T := T) h c8 hq
      rw [args_kept h hS8 hA hm hok c8 hq]
      exact hmap
    rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · obtain ⟨j, hj, rfl⟩ := inRange_eq hp
      rw [add_ofNat_add]
      exact hmapD _ fun hd => (hdm _ hd).1 (hfr (1352 + j) (by omega) (by omega)).1
    · have hW := hb31.2.2.1.mono (tk' := tkB a) fun _ h => absurd h List.not_mem_nil
      have hcb : 16 * columnBases.getD t 0 + 16 * (kindOf t).nCommittedColumns ≤ 16 * nCols := by
        rw [nc_width ht, ProverAsm.Model.Witness.Columns.tableWidths_eq, show nCols = 210 from rfl]
        rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [columnBases]
      obtain ⟨j, hj, rfl⟩ := inRange_eq hp
      refine hFm hW ?_
      rw [off, add_ofNat_add]
      exact inR _ (by omega)
    · exact hAm (.inl hp)
    · exact hAm (.inr (.inl hp))
    · exact hAm (.inr (.inr (.inl hp)))
    · exact hAm (.inr (.inr (.inr (.inl hp))))
    · rw [← c0] at hp
      rcases hbufB with h0 | ⟨hF, -⟩
      · rw [h0] at hp
        simp [InRange] at hp
      · exact hFm (hkb1 _ _ hF hF.1.1) hp
    · exact hAm (.inr (.inr (.inr (.inr hp))))
    · obtain ⟨x, hx, hx0, hxin⟩ := c6
      exact hFm ((hB41.1 x (by rw [(blocks_fillsTo _ _ _ _ t).1]; exact hx) hx0).mono (tk' := tkB a)
        fun _ h => absurd h List.not_mem_nil) (hxin p hp)
    · exact hFm (hkb1 _ _ hpr.1.1 hpr.1.1.1.1) hp
    · obtain ⟨r, hr, hq⟩ := hp
      obtain ⟨-, hmap, -⟩ := rod_rs (pool := pool) (wp := wp) (T := T) h hS8 (List.mem_append_right _ (selfTables_rod hr)) hq
      rw [hrk p ⟨r, List.mem_append_right _ (selfTables_rod hr), hq⟩ hmap]
      exact hmap
  · exact fun p hp => (hreads p hp).imp_right fun h => h.imp_right fun h => h.imp_right fun h => h.imp_right
      fun h => h.imp_right fun h => ⟨h.1, not_inTask_of_ws (hreads p hp).2.2.1, h.2⟩
  · -- the windows' facts
    have hwr : ∀ r ∈ (fa4 a M t m0 g st1.data.dmem).regions, ∃ i < tableWidths.getD t 0,
        r = (winAddr st1.data.dmem (g 173) t i, 8 * (tableWin M.wins t i).len) := by
      intro r hr
      simp only [FillArgs.regions, List.mem_map] at hr
      obtain ⟨w, hw, rfl⟩ := hr
      simp only [fa4, winsOf, List.mem_map, List.mem_range] at hw
      obtain ⟨i, hi, rfl⟩ := hw
      exact ⟨i, nc_width ht ▸ hi, rfl⟩
    have hwNW : ∀ i, (tableWin M.wins t i).len ≠ 0 →
        NoWrap (winAddr st1.data.dmem (g 173) t i) (8 * (tableWin M.wins t i).len) := by
      intro i hl
      obtain ⟨hc, he⟩ := tableWin_get hl
      have hle := hB41.2.1 _ hc
      rw [← he] at hle
      have hpos : 0 < (fillsTo M.b M.wins M.fill t).len (tableWin M.wins t i).buf := by omega
      have hnw := (hB41.1 _ (List.mem_of_getElem? (blocks_get M.ba hpos)) (by simp only; omega)).1.2.2.2.1
      unfold NoWrap at hnw ⊢
      dsimp only at hnw
      rw [winAddr_eq hB41.2.2.2.1 hl, toNat_add_ofNat _ _ (by omega)]
      omega
    have hFnw : NoWrap (off (Fragment.fragBase m0 + BitVec.ofNat 64 1352) 96) 8 := by
      unfold NoWrap
      rw [off, add_ofNat_add, toNat_add_ofNat _ _ (by omega)]
      omega
    have hBm : ∀ {r}, r ∈ vtableRegions (ProverAsm.Statement.dispatchVtables tableFillVtables ++
        [(gPowInitVtableLabel, 40)]) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] →
        r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] := fun hr =>
      (List.mem_append.mp hr).elim (fun hr => List.mem_append_left _ (vtFill_sub hr)) (List.mem_append_right _)
    have hBrs : ∀ {r}, r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] →
        r ∈ rsPre tb a m0 := fun hr => List.mem_append_right _ (List.mem_append_left _ hr)
    have hBrod : ∀ {r}, r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] →
        r ∈ rodD := fun hr => List.mem_append_left _ hr
    unfold RegionsNonempty Regions
    refine ⟨fun r hr => ?_, ?_⟩
    · obtain ⟨hr, hpos⟩ := List.mem_filter.mp hr
      have hpos : 0 < r.2 := of_decide_eq_true hpos
      rw [List.append_assoc] at hr
      rcases List.mem_append.mp hr with hr | hr
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with hr | rfl | rfl
        · obtain ⟨i, hi, rfl⟩ := hwr r hr
          have hl : (tableWin M.wins t i).len ≠ 0 := fun h0 => by simp only [h0] at hpos; omega
          have hx : ∀ q, InRange (winAddr st1.data.dmem (g 173) t i) (8 * (tableWin M.wins t i).len) q →
              ∃ x, FreshB σs T sc (tkB a) σ m0 x st1.data ∧ x ∈ M.ba.blocks M.b ∧ InRange x.1 x.2 q := fun q hq =>
            hwinB q ⟨_, hr, hq⟩
          refine ⟨hoff _ _ (hwNW i hl) hpos fun q hq hs => ?_, fun j hj ho => ?_, fun l hl' j hj hin => ?_⟩
          · obtain ⟨x, hxf, -, hin⟩ := hx q hq
            exact (fixed_stack h hs).not_src htkB (src_fresh hxf hin)
          · obtain ⟨x, hxf, -, hin⟩ := hx _ (inR _ hj)
            obtain ⟨j', hj', he⟩ := inRange_eq hin
            exact hla.1 x hxf.1.1 j' hj' (he ▸ ho)
          · obtain ⟨x, hxf, -, hin'⟩ := hx _ hin
            exact hgot.2.1 x hxf.1.1 l hl' j hj hin'
        · refine ⟨hoff1 _ _ hFnw hpos fun q hq => ?_, fun j hj ho => ?_, fun l hl' j hj hin => ?_⟩
          · obtain ⟨j', hj1, hj2, rfl⟩ := hfl q hq
            exact hfrS j' (by omega) (by omega)
          · obtain ⟨j', hj1, hj2, he⟩ := hfl _ (inR _ hj)
            exact (hdm _ (.inr (.inl (show σ.own _ from he ▸ ho)))).1 (hfr j' (by omega) (by omega)).1
          · obtain ⟨j', hj1, hj2, he⟩ := hfl _ hin
            exact fragIt_got h (.inl (he ▸ (hfr j' (by omega) (by omega)).1)) l hl' j hj rfl
        · obtain ⟨hos, hno, hgo, -⟩ := h.read hITm
          refine ⟨OffStack.callee h.rtPre.1 hSl hrsp1 hos, fun j hj ho => ?_, hgo⟩
          exact (hdm _ (.inr (.inl ho))).2.1 ⟨(tb + addrOf inTaskDtpoffLabel, 1), by simp [buildRegions], inR _ hj⟩
      · have hr' := hBm hr
        obtain ⟨hos, -, hgo⟩ := h.regions.1 r (hBrs hr')
        exact ⟨OffStack.callee h.rtPre.1 hSl hrsp1 hos,
          fun j hj => (fixed_call hr1 hready (hfixT (fixed_rod h ⟨r, hBrod hr', inR _ hj⟩))).1, hgo⟩
    · have hInw : NoWrap (tb + addrOf inTaskDtpoffLabel) 1 := (h.read hITm).1.1
      have key : ∀ x y : BitVec 64 × Nat, NoWrap x.1 x.2 → NoWrap y.1 y.2 →
          (∀ q, InRange x.1 x.2 q → ¬ InRange y.1 y.2 q) → decide (0 < x.2) = true → decide (0 < y.2) = true →
          Apart x.1 x.2 y.1 y.2 := fun x y hx hy hd h1 h2 =>
        apart_of_disj hx hy (of_decide_eq_true h1) (of_decide_eq_true h2) hd
      have hww : ∀ i j, i ≠ j → (tableWin M.wins t i).len ≠ 0 → (tableWin M.wins t j).len ≠ 0 → ∀ q,
          InRange (winAddr st1.data.dmem (g 173) t i) (8 * (tableWin M.wins t i).len) q →
          ¬ InRange (winAddr st1.data.dmem (g 173) t j) (8 * (tableWin M.wins t j).len) q := by
        intro i j hij hli hlj q hqi hqj
        obtain ⟨p1, b1, l1, u1⟩ := hB41.win_in hli hqi
        obtain ⟨p2, b2, l2, u2⟩ := hB41.win_in hlj hqj
        by_cases hb : (tableWin M.wins t i).buf = (tableWin M.wins t j).buf
        · have hap := hwap (LeanVM.Protocol.Verifier.globalColumnBases.getD t 0 + i) (LeanVM.Protocol.Verifier.globalColumnBases.getD t 0 + j) (by omega) hli hlj
          rw [hb] at l1 u1
          rcases hap with hne | hap | hap
          · exact hne hb
          · change (tableWin M.wins t i).off + (tableWin M.wins t i).len ≤ (tableWin M.wins t j).off at hap
            omega
          · change (tableWin M.wins t j).off + (tableWin M.wins t j).len ≤ (tableWin M.wins t i).off at hap
            omega
        · exact bufs_apart (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
            hB41.2.2.1).2).2).2 hb p1 p2 b1 b2
      have hWB : ∀ w ∈ (fa4 a M t m0 g st1.data.dmem).regions ++ [(off (Fragment.fragBase m0 + BitVec.ofNat 64 1352) 96, 8), (tb + addrOf inTaskDtpoffLabel, 1)], ∀ b ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel],
          decide (0 < w.2) = true → decide (0 < b.2) = true → Apart w.1 w.2 b.1 b.2 := by
        intro w hw b hb h1 h2
        have hbnw := (h.regions.1 b (hBrs hb)).1.1
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with hw | rfl | rfl
        · obtain ⟨i, hi, rfl⟩ := hwr w hw
          have hl : (tableWin M.wins t i).len ≠ 0 := fun h0 => by have := of_decide_eq_true h1; dsimp only at this; omega
          refine key _ _ (hwNW i hl) hbnw (fun q hq hq' => ?_) h1 h2
          obtain ⟨x, hxf, -, hin⟩ := hwinB q ⟨_, hw, hq⟩
          exact (fixed_rod h ⟨b, hBrod hb, hq'⟩).not_src htkB (src_fresh hxf hin)
        · refine key _ _ hFnw hbnw (fun q hq hq' => ?_) h1 h2
          obtain ⟨j, hj1, hj2, rfl⟩ := hfl q hq
          exact h.apartFrame _ ⟨_, List.mem_singleton_self _, (hfr j (by omega) (by omega)).2⟩ ⟨b, hBrs hb, hq'⟩
        · exact (List.pairwise_append.mp h.regions.2).2.2 _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ List.mem_cons_self))) _ (List.mem_append_left _ hb)
      have hB : List.Pairwise (fun r r' : BitVec 64 × Nat => Apart r.1 r.2 r'.1 r'.2)
          (vtableRegions (ProverAsm.Statement.dispatchVtables tableFillVtables ++ [(gPowInitVtableLabel, 40)]) ++
            tlsIndexRegions [addrOf inTaskTlsIndexLabel]) := by
        have h1 := ((List.pairwise_append.mp h.regions.2).2.1).sublist (List.sublist_append_left _ buildRod)
        refine h1.sublist (List.Sublist.append (List.Sublist.map _ ?_) (List.Sublist.refl _))
        unfold buildVtables ProverAsm.Statement.dispatchVtables
        rw [List.map_append]
        exact ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)).append (List.Sublist.refl _)
      obtain ⟨hvt, -, hvtl⟩ := List.pairwise_append.mp hB
      refine List.pairwise_filter.mpr (List.pairwise_append.mpr ⟨List.pairwise_append.mpr
        ⟨List.pairwise_append.mpr ⟨?_, ?_, ?_⟩, hvt.imp fun h _ _ => h,
          fun w hw b hb => hWB w hw b (List.mem_append_left _ (vtFill_sub hb))⟩, by simp [tlsIndexRegions],
        fun r hr b hb => (List.mem_append.mp hr).elim (fun hw => hWB r hw b (List.mem_append_right _ hb))
          fun hv _ _ => hvtl r hv b hb⟩)
      · have hW : (fa4 a M t m0 g st1.data.dmem).regions = (List.range (kindOf t).nCommittedColumns).map
            fun i => (winAddr st1.data.dmem (g 173) t i, 8 * (tableWin M.wins t i).len) := by
          simp [FillArgs.regions, fa4, winsOf]
        rw [hW, List.pairwise_map]
        refine List.pairwise_lt_range.imp fun {i j} hij h1 h2 => ?_
        have hl1 : (tableWin M.wins t i).len ≠ 0 := fun h0 => by have := of_decide_eq_true h1; dsimp only at this; omega
        have hl2 : (tableWin M.wins t j).len ≠ 0 := fun h0 => by have := of_decide_eq_true h2; dsimp only at this; omega
        exact key _ _ (hwNW i hl1) (hwNW j hl2) (hww i j (by omega) hl1 hl2) h1 h2
      · refine List.pairwise_pair.mpr fun h1 h2 => key _ _ hFnw hInw (fun q hq hq' => ?_) h1 h2
        obtain ⟨j, hj1, hj2, rfl⟩ := hfl q hq
        exact hfrIT _ (hfr j (by omega) (by omega)).2 hq'
      · intro w hw y hy h1 h2
        obtain ⟨i, hi, rfl⟩ := hwr w hw
        have hl : (tableWin M.wins t i).len ≠ 0 := fun h0 => by have := of_decide_eq_true h1; dsimp only at this; omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · refine key _ _ (hwNW i hl) hFnw (fun q hq hq' => ?_) h1 h2
          obtain ⟨x, hxf, -, hin⟩ := hwinB q ⟨_, hw, hq⟩
          obtain ⟨j, hj1, hj2, rfl⟩ := hfl q hq'
          exact (fresh_off h hS8 htkB hxf hin).2 (hfr j (by omega) (by omega)).1
        · refine key _ _ (hwNW i hl) hInw (fun q hq hq' => ?_) h1 h2
          obtain ⟨x, hxf, -, hin⟩ := hwinB q ⟨_, hw, hq⟩
          exact (fixed_it h hS8 hq').not_src htkB (src_fresh hxf hin)
  · intro r hr i hi
    have hq : InRegions ((fa4 a M t m0 g st1.data.dmem).regions ++ [(off (Fragment.fragBase m0 + BitVec.ofNat 64 1352) 96, 8),
      (tb + addrOf inTaskDtpoffLabel, 1)]) (r.1 + BitVec.ofNat 64 i) := ⟨r, hr, inR _ hi⟩
    rcases hwsC _ hq with hw | hw | hw
    · obtain ⟨x, hx, -, hin⟩ := hwinB _ hw
      obtain ⟨j, hj, he⟩ := inRange_eq hin
      rw [he]
      exact hx.1.2.2.1 j hj
    · obtain ⟨j, hj1, hj2, he⟩ := hfl _ hw
      rw [he]
      exact hmapD _ fun hd => (hdm _ hd).1 (hfr j (by omega) (by omega)).1
    · exact hmapD _ fun hd => (hdm _ hd).2.1 ⟨(tb + addrOf inTaskDtpoffLabel, 1), by simp [buildRegions], hw⟩
  · intro p hp ⟨r, hr, hin⟩
    exact hSP p hp ⟨r, List.mem_append.mpr ((List.mem_append.mp hr).imp (List.mem_append_left _) id), hin⟩
  · rintro r hr hpos
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hoff _ _ (hready.2.2.2.1 i hi).1.2.2.2.2.2.2.2.2.2 hpos fun q hq hs => h.frame.stackScratch hs
        ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
    · have he := lines_eq hready.2.2.2.1 hD1.2.2.1.2.2.2.1
      refine hoff _ _ (hready.2.2.2.1 i hi).1.2.2.2.2.2.2.1 hpos fun q hq hs => (fixed_stack h hs).not_src htkB ?_
      rw [show lines i = lines0 i from he i hi] at hq
      exact src_line hD1 hi hq
  · refine (tablesOf h hRO₂ hSl hr1 hk0 hrsp1 fun x hx => ?_).1
    simp only [List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact .inl (.inl (.inr hx))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (by simp only [buildTables, List.mem_append]; exact .inr hx))))))
    · exact .inr hx
  · exact (blTables h hRO₂ hSl hr1 hk0 hrsp1).2.1
  · intro v hv
    have hvt : (addrOf v.1, vtableCall + 8) ∈ vtFill :=
      List.mem_map.mpr ⟨(v.1, vtableCall + 8), List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩), rfl⟩
    exact ⟨wordAt_agree (b22 v hv).1 fun i hi => hrk _ (vtFill_rodD ⟨_, hvt, inR2 (k := vtableCall) (j := i) _
      (by omega)⟩) ((b22 v hv).1.1 i hi), (b22 v hv).2⟩
  · have hvt : (addrOf gPowInitVtableLabel, 40) ∈ vtFill :=
      List.mem_map.mpr ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩
    exact ⟨wordAt_agree b23.1 fun i hi => hrk _ (vtFill_rodD ⟨_, hvt, inR2 (k := 32) (j := i) _ (by omega)⟩)
      (b23.1.1 i hi), b23.2⟩
  · exact hgpt
  · exact OffStack.callee h.rtPre.1 hSl hrsp1 b25
  · rintro p ⟨r, hr, hp⟩ hq
    rw [List.mem_singleton.mp hr] at hp
    rcases hwsC _ hq with hw | hw | hw
    · obtain ⟨x, hx, -, hin⟩ := hwinB _ hw
      exact (fixed_tables h hp).not_src htkB (src_fresh hx hin)
    · obtain ⟨j, hj1, hj2, rfl⟩ := hfl _ hw
      exact tables_apart h hp (.inl (hfr j (by omega) (by omega)).2)
    · exact tables_apart h hp (.inr ⟨_, hITrs, hw⟩)
  · rintro p hp hq
    obtain ⟨hnf, hnit, -, -, -, hnb⟩ := gpow_off h hS8 htkB hr1 (.inr hp)
    rcases hwsC _ hq with hw | hw | hw
    · obtain ⟨x, hx, hxb, hin⟩ := hwinB _ hw
      exact hnb x hx (by rw [hgpb]; exact c11 x hxb hx.2.1) hin
    · obtain ⟨j, hj1, hj2, rfl⟩ := hfl _ hw
      exact hnf (hfr j (by omega) (by omega)).1
    · exact hnit hw
  · intro b hb
    refine hoff _ _ (hla.2.2 b (gPowBlocks_live hgpt.2 b hb)).2.1 (gPowBlocks_pos hgpt.2 b hb) fun q hq =>
      (gpow_off h hS8 htkB hr1 (.inr ⟨b, hb, hq⟩)).2.2.1
  · refine ⟨OffStack.callee h.rtPre.1 hSl hrsp1 b27.1, fun p hp hq => ?_⟩
    obtain ⟨r, hr, hin⟩ := hp
    rw [List.mem_singleton.mp hr] at hin
    have hsa := (hSA.2.2.2 p (.inr (.inr (.inr (.inr hin))))).2.2.2
    -- the read-only data `BuildPre`'s `PanicFree` keeps apart from the counter
    have hb27 : ∀ {r'}, r' ∈ ProverAsm.Statement.tableRegions (buildTables ++ blockLanesTables ++ runRodata ++
        ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables) ∨
        r' = (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize) →
        InRange r'.1 r'.2 p → False := fun hr' hin' => by
      refine b27.2 p ⟨_, List.mem_singleton_self _, hin⟩ ⟨_, ?_, hin'⟩
      rcases hr' with hr' | rfl
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr'))
      · exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨r', hr', hin'⟩ := hq
    rcases List.mem_append.mp hr' with hr' | hsc
    · rcases List.mem_append.mp hr' with hws | hrd
      · exact hsa ⟨r', List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hws)), hin'⟩
      · rcases List.mem_append.mp hrd with hrd | hlast
        · rcases List.mem_append.mp hrd with htab | hvt
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp htab
            refine hb27 (.inl (List.mem_map_of_mem ?_)) hin'
            rcases List.mem_append.mp hx with hx | hx
            · exact List.mem_append_left _ (List.mem_append_right _ hx)
            · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (by simp only [buildTables, List.mem_append]; exact .inr hx)))))
          · exact hsa ⟨r', List.mem_append_right _ (List.mem_append_right _ hvt), hin'⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlast
          rcases hlast with rfl | rfl
          · exact hb27 (.inr rfl) hin'
          · exact hsa ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
              List.mem_cons_self)), hin'⟩
    · exact hsa ⟨r', List.mem_append_left _ hsc, hin'⟩
  · intro r hr
    have ts : ∀ x ∈ tableFillTables ++ unwrittenCellTables, x ∈ buildTables ++ blockLanesTables ++ runRodata ++
        ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables := fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (List.mem_append_right _ hx)
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (by simp only [buildTables, List.mem_append]; exact .inr hx)))))
    -- a region of `rodD`: fixed
    have rod : r ∈ rodD → r ∈ buildRo ∧ ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) := fun hrd =>
      ⟨rodD_ro hrd, fun i hi => (fixed_call hr1 hready (hfixT (fixed_rod h ⟨r, hrd, inR _ hi⟩))).1⟩
    obtain ⟨hr0, hown⟩ : r ∈ buildRo ∧ ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with (hr | hr) | rfl | rfl | rfl
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
        exact rod (List.mem_append_right _ (rod_of_table (ts x hx)))
      · exact rod (List.mem_append_left _ (List.mem_append_left _ (vtFill_sub hr)))
      · exact rod (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
      · exact ⟨by simp [buildRo], fun i hi => (hSA.2.2.2 _ (.inr (.inr (.inr (.inr (inR _ hi)))))).2.1⟩
      · exact ⟨by simp [buildRo], fun i hi => hgpt.1 i hi⟩
    obtain ⟨hmap0, hno0⟩ := b28 r hr0
    exact ⟨fun i hi => hk0 _ (hmap0 i hi), fun i hi => ⟨hown i hi, fun hp => (hno0 i hi).2 (hD1.2.2.2.1 _ hp)⟩⟩
  · exact hSA.1
  · exact hSA.2

/-- **The fill cut's facts with `RunG` are those with `RunD`.** -/
theorem PPd.runD {M : Model4} {t : Nat} {d : MachineData}
    (hp : PPd (RunG rt σs T pool wp cell sc m0 (tkB a)) σs T sc pool wp k tb m0 (tkB a) M t g d) :
    PPd (RunD rt σs T pool wp cell sc m0 (tkB a)) σs T sc pool wp k tb m0 (tkB a) M t g d :=
  ⟨⟨PR.step hp.1.1 (fun _ _ => rfl) rfl (fun _ h => h) fun _ hr => ⟨hr.1.1, hr.2⟩, hp.1.2⟩, hp.2⟩

/-- **Table `t`'s fill call's needs** (`FillCall4`), the runtime along S4 `RunG`: the context `fa4`, its height
`2^{taus[t]}`, from what S4's cuts do not carry (`Ctx4`), the windows pairwise apart (`WinsApart`) and each empty or
of its table's height (`WinsH`) and `M`'s columns `tableFill`'s of
the build's arguments (`hM`); `TABLES`' buffers the start's or off the scratches from `RunG` (`GbOff`). -/
theorem fillCall4_of (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {Sl : Nat}
    (hSl : Sl + 8 ≤ S)
    (hRO₂ : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a)
      (RunD rt σs T pool wp cell sc m0 (tkB a)))
    {M : Model4} {t : Nat} (ht : t < 6) {st : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cPd t)
      (PPd (RunG rt σs T pool wp cell sc m0 (tkB a)) σs T sc pool wp k tb m0 (tkB a) M t) g st)
    (hc4 : Ctx4 a M t m0 g st.data) (hwap : ProverAsm.Model.Witness.Columns.WinsApart M.wins) (hwh : WinsH a M)
    (hM : ∀ i, M.fill t i = tableFill a.trace a.mem (ProverAsm.Model.Witness.Columns.gPowers a.run.span) a.prog
      (keccakInputsOf a.blocks (stepsOf a)) a.layout.taus.toList t i)
    (st1 : MachineState) (lf : Leaf) :
    FillCall4 (k := k) rt σs T pool wp cell tb sc a m0 (RunG rt σs T pool wp cell sc m0 (tkB a)) M Sl t g st st1 lf :=
  fun hm hrdi hrsi hrcx hrdx hctx hit hrsp hok => ⟨fa4 a M t m0 g st1.data.dmem, a.layout.taus.toList, rfl, rfl, hM,
    fun _ _ hP hr1 hb31 hB41 hkb1 hgpb hready hsa hdm => fillPre4 h hS8 hSl hRO₂ ht { hA with p := hA.p.runD } hm hrsp
      hrdi hrsi hrcx hrdx hctx hit hok hc4 hwap hwh hP.1.2.1 ⟨hP.1.1, hP.2⟩ hr1.1 hb31 hB41 hkb1 hgpb hready
      hsa hdm⟩

omit [Host] in
/-- **The `n` words at `8 o` into a block** of `L` bytes from `A`: a byte of them is one of the block's, `8 o` bytes
further from `A`. -/
theorem inRange_shift {A q : BitVec 64} {L o n : Nat} (hnw : NoWrap A L) (hle : 8 * o + 8 * n ≤ L)
    (hq : InRange (A + BitVec.ofNat 64 (8 * o)) (8 * n) q) :
    InRange A L q ∧ (q - A).toNat = (q - (A + BitVec.ofNat 64 (8 * o))).toNat + 8 * o := by
  unfold InRange at hq ⊢
  unfold NoWrap at hnw
  have e : q - A = (q - (A + BitVec.ofNat 64 (8 * o))) + BitVec.ofNat 64 (8 * o) := by abel
  have h2 : (q - A).toNat = (q - (A + BitVec.ofNat 64 (8 * o))).toNat + 8 * o := by
    rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * o < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show (q - (A + BitVec.ofNat 64 (8 * o))).toNat + 8 * o < 2 ^ 64 by omega)]
  exact ⟨by omega, h2⟩

/-- **`Ctx4` at table `t`'s fill call** from `X4` (`g_powers`' buffer, the ghosts the fill reads, the input lanes'
slots in the model's buffers, `Kin4`), the program's instructions' buffer at ghost 221, and S4's buffers after the fills
of tables `0` to `t - 1` (`Bufs4`: the lanes' slots no window covers keep their words, the windows' blocks apart). -/
theorem ctx4_of {a : BuildArgs} {M : Model4} {t : Nat} (ht : t < 6) {m0 : MachineData} {g : Nat → BitVec 64}
    {d : MachineData} {tk : List (BitVec 64 × Nat)} {σ : RtState} (hX : X4 a M g d)
    (h221 : g 221 = BitVec.ofNat 64 (wordOf m0.dmem (off (proveBuildLoc.program m0) 8) 8))
    (hB : Bufs4 σs T sc tk m0 M.ba (fillsTo M.b M.wins M.fill t) M.wins g σ d) : Ctx4 a M t m0 g d := by
  obtain ⟨⟨h26, hks⟩, -, -, -, -, h62, h21, h44, h22, buf, o, h204, hget, hap⟩ := hX
  have hbl := blocks_fillsTo M.ba M.b M.wins M.fill t
  have hn : 0 < (keccakInputsOf a.blocks (stepsOf a)).size := by
    have := keccakInputsOf_size a.blocks (stepsOf a)
    have : 0 < stepsOf a := Nat.two_pow_pos _
    omega
  have hget' : ∀ j (hj : j < (keccakInputsOf a.blocks (stepsOf a)).size),
      (fillsTo M.b M.wins M.fill t).get buf (o + j) = some (keccakInputsOf a.blocks (stepsOf a))[j] := fun j hj => by
    rw [fillsTo_get_apart (fun c hc hl hb hw => by rcases hap c hc hl hb with e | e <;> omega) t]
    exact hget j hj
  have hlen : o + (keccakInputsOf a.blocks (stepsOf a)).size ≤ M.b.len buf := by
    have := get_lt (hget _ (Nat.sub_lt hn Nat.one_pos))
    omega
  have hpos : 0 < M.b.len buf := by omega
  have hmem : (M.ba.at buf, 8 * M.b.len buf) ∈ M.ba.blocks M.b := List.mem_of_getElem? (blocks_get M.ba hpos)
  have hfb := hB.1 _ (by rw [hbl.1]; exact hmem) (show 0 < 8 * M.b.len buf by omega)
  have hnw : NoWrap (M.ba.at buf) (8 * M.b.len buf) := hfb.1.2.2.2.1
  have hin : ∀ q, InRange (g 204) (8 * (keccakInputsOf a.blocks (stepsOf a)).size) q →
      InRange (M.ba.at buf) (8 * M.b.len buf) q ∧
        (q - M.ba.at buf).toNat = (q - g 204).toNat + 8 * o := fun q hq => by
    rw [h204] at hq ⊢
    exact inRange_shift hnw (by omega) hq
  unfold Ctx4
  dsimp only
  refine ⟨h26, hks, h22, h62, ?_, ⟨_, hmem, by omega, fun q hq => (hin q hq).1⟩, ?_, h221, h21, h44 t ht,
    fun x hx hp => hB.2.2.2.2.2.1 x (by rw [hbl.1]; exact hx) hp⟩
  · have hnw204 : NoWrap (g 204) (8 * (keccakInputsOf a.blocks (stepsOf a)).toList.length) := by
      rw [h204, Array.length_toList]
      unfold NoWrap at hnw ⊢
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    refine ksAt_of_slots hnw204 fun j hj => ?_
    rw [Array.length_toList] at hj
    have hs := (bufsAt_iff.1 hB.2.2.2.2.1) buf (o + j) _ (hget' j hj)
    rw [h204, off, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add, Array.getElem_toList]
    exact hs
  · intro i _ hl q hq hw
    obtain ⟨hp', hqw, hlo, hhi⟩ := hB.win_in (t := t) hl hw
    obtain ⟨hc, he⟩ := tableWin_get hl
    have hpw1 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hB.2.2.1).2).2).2
    obtain ⟨hqb, hd⟩ := hin q hq
    by_cases hb : (tableWin M.wins t i).buf = buf
    · rw [hb, hd] at hlo hhi
      rw [he] at hl hb hlo hhi
      unfold InRange at hq
      rcases hap _ hc hl hb with e | e
      · omega
      · omega
    · exact bufs_apart hpw1 hb hp' (by rw [hbl.2]; exact hpos) hqw (by rw [hbl.2]; exact hqb)


end

end

end ProverAsm.Layout.X64.Build
