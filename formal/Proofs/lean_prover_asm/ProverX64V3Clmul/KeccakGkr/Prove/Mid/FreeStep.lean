module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FreeState
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKit
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.WalksFree
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsSpec
public import ProverX64V3Clmul.KeccakGkr.Prove.Steps
public import ProverAsm.Heavy
public import NativeRustcX64.Hasher.Bytes

/-!
# `Witness::prove`'s `free` of one of the run's blocks, as a step between cuts (x86-64)

`free_stepM`: from a cut `A` over the entry's regions and blocks of the run (`MidRun`, the block
`b` first), a walk's leaf that writes only the return address (`cretF`) and calls `free(b)` reaches
the cut `B` of `free`'s return with the run without `b`, every other block and the frame above the
callee's stack (region `0`'s bytes from `16`: the code offsets) as they were.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

public section

variable [Host] {k : Nat} {c : Call}

/-- **A `free` of one of the run's blocks** `b` from a leaf `st1` of a walk from a cut `A` (RSP `8`
into the frame's region, the leaf's writes the return address, `cretF`): at `B`, with the run without `b`, its blocks
and the frame's bytes from region `0`'s `16` on as at `st`. -/
theorem free_stepM (he : Entry c) (hfree : FreeSpec c.rt c.S) {A B : Cut2}
    {PA PB : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A PA g st (rtRel (RelC c))) (hA0 : A.rs[0]? = some (17, 2016))
    (hdf : st.data.df = false) {b : Region} {bl : List Region} (hrun : MidRun c (b :: bl) st.data)
    (hregs : ∀ p, InRegs (A.envAt k g st.data) p → (¬Out c p ∧ (c.m0.dmem.get? p).isSome) ∨
      ∃ b' ∈ bl, InRange b'.1 b'.2 p)
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i))
    (hW : writesWithin S cretF = true) (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hrdi : reg st1.data .rdi = b.1) {pB : Nat}
    (hok : callOk2 [] [] [] A B pB S lim0 [cstk] [] = true)
    (hcv : (A.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) A B) = true)
    (hB0 : B.rs[0]? = some (17, 2016)) (hBlen : B.rs.length ≤ pB)
    (hal : ∀ d : MachineData, ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) =
      (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hBbd : B.bounds = [alignFact 0 16])
    (hPB : ∀ d : MachineData, d.df = false → MidRun c bl d →
      (∀ b' ∈ bl, AgreeOn st.data.dmem d.dmem b'.1 b'.2) →
      AgreeOn st.data.dmem d.dmem (c.base + BitVec.ofNat 64 16) 2000 → PB g d) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 k c.m0 2008 (Out c) NoH B PB g st2 (rtRel (RelC c))) st1 := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  let env := A.envAt k g st.data
  have hb0 := region0 hA hA0
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel (RelC c)) c.m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hs1 : SameOutside st.data.dmem st1.data.dmem (InLim env cretF) :=
    hm.sameOutside_within hA.wf hW
  -- The leaf's writes: the return address, the frame's bytes `8` to `16`.
  have hcst : ∀ p, InLim env cretF p → c.base.toNat + 8 ≤ p.toNat ∧ p.toNat < c.base.toNat + 16 :=
    fun p ⟨q, hq, b', sz, hb', hlo, hhi⟩ ↦ by
      simp only [cretF, List.mem_singleton] at hq
      subst hq
      rw [hb0] at hb'
      cases hb'
      simp only at hlo hhi
      omega
  have hstk : ∀ p, InLim env cretF p → scratchRet c.m0 c.n p := fun p hp ↦ by
    have := hcst p hp
    rw [he.stack_iff]
    omega
  obtain ⟨⟨lines, σc, hr⟩, hpos, hdj⟩ := hrun
  have hr1run : RunAt c lines (b :: bl) (sp1 c) σc st1.data :=
    hr.write he hk1 hs1 fun p hp ↦ .inl (hstk p hp)
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    exact sub_add_8 _
  have hrs1 : (rspOf st1.data).toNat = c.base.toNat + 8 := by
    rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]
    omega
  have hpre := hr1run.rtPre he hr1
  have hlive : (reg st1.data .rdi, b.2) ∈ σc.live := by
    rw [hrdi]; exact (hr1run.blocks b List.mem_cons_self).1
  obtain ⟨hbm, hbw, hbnz, -⟩ := hpre.2.2.1.2.2 _ hlive
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  have hbne : (reg st1.data .rdi) ≠ 0 := hbnz
  rw [hrdi] at hbne
  -- `b` is apart from the other blocks.
  have hap : ∀ b' ∈ bl, ∀ p, InRange b'.1 b'.2 p → ¬InRange b.1 b.2 p := fun b' hb' p h' ↦ by
    have hbw' := hbw
    rw [hrdi] at hbw'
    exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (List.rel_of_pairwise_cons hdj hb') hbw'
      (hpre.2.2.1.2.2 _ (hr1run.blocks b' (.tail _ hb')).1).2.1 h'
  refine (At2.call hA hm hpc (hfree σc b.2) ⟨⟨hpre, .inr ⟨hlive, hbm, hbw, by
      show ∀ i < _, ¬scratchRet st1.data c.S (st1.data.regs.get64 .rdi + BitVec.ofNat 64 i)
      rw [show st1.data.regs.get64 .rdi = _ from hrdi]
      exact free_off he hr1 (b := b) fun p hp ↦ he.block_not_stack hr1run List.mem_cons_self hp⟩⟩, hdf1⟩ rfl
    (σ := []) (res := []) (resM := []) (p := pB) (lim := lim0) (clim := [cstk]) (cp := [])
    (Rc := RcOf c env) hok fun st2 hq ↦ ?_).mono fun _ h ↦ h
  obtain ⟨⟨σ2, hcase⟩, hdf2⟩ := hq
  rcases hcase with ⟨h0, -⟩ | ⟨-, hpost, hl⟩
  · exact absurd (h0.symm.trans hrdi).symm hbne
  rw [hrdi] at hpost hl
  have hrun2 := hr1run.free he hr1 hpos hdj hpost hl
  have hf := ProverX64V3Clmul.KeccakGkr.Frame.of_postRel hpost fun _ h ↦ h
  have hg' : gC [] [] [] env st2.data = g := rfl
  refine ⟨callEff_rt he hA hA0 hr1run hr1 (List.mem_singleton_self _)
      (Wx := InRange b.1 b.2) (fun p h ↦ .inr (.inl ⟨b, List.mem_cons_self, h⟩))
      (fun p hp ↦ (hregs p hp).imp_right fun ⟨b', hb', hin⟩ ↦
        ⟨⟨b', .tail _ hb', hin⟩, fun hx ↦ absurd hx (hap b' hb' p hin)⟩)
      hpost.1.2 hpost.2.2.2.1 hpost.1.1 _ _ (fun q h ↦ by
        have hq := (hr1run.blocks b List.mem_cons_self).2 q h
        exact ⟨hq, fun hin ↦ (hregs q hin).elim
          (fun r ↦ (born_out hq).elim r.1 (not_unm_of_isSome r.2))
          fun ⟨b', hb', hin'⟩ ↦ hap b' hb' q hin' h⟩),
    fun q hq ↦ (by cases hq), fresh2_none hBlen, hal st2.data,
    fun q hq ↦ ?_, fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) hcv (H' := NoH _)
      (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h), ?_⟩
  · rw [hBbd, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (B.regions (gC [] [] [] env st2.data))[0]? = _
    rw [Cut.regions_get, hB0]
    show some (g 17, 2016) = _
    rw [hA.fixed.base_eq]
  refine hPB st2.data hdf2 ⟨⟨lines, σ2, hrun2⟩, fun q hq ↦ hpos q (.tail _ hq),
    (List.pairwise_cons.mp hdj).2⟩ (fun b' hb' i hi ↦ ?_) (fun i hi ↦ ?_)
  · have hin := inRange_of_lt b'.1 hi
    obtain ⟨hno, hmap⟩ := hr1run.block_off (.tail _ hb') hin
    have hns : ¬scratchRet c.m0 c.n (b'.1 + BitVec.ofNat 64 i) :=
      he.block_not_stack hr1run (.tail _ hb') hin
    rw [hf.2.2.2.1 _ fun hx ↦ ?_, hs1 _ fun hx ↦ hns (hstk _ hx)]
    rcases hx with hx | hx | hx | hx
    · exact hno hx
    · exact hns (he.scratch_call hr1 hx)
    · exact hap b' hb' _ hin hx
    · exact not_isNone_of_isSome hmap hx
  · -- The frame's bytes from `16` on: above the callee's stack and the leaf's writes.
    have e : c.base + BitVec.ofNat 64 16 + BitVec.ofNat 64 i = c.base + BitVec.ofNat 64 (16 + i) :=
      add_add_ofNat _ _ _
    rw [e]
    have hq := he.frame_stack (i := 16 + i) (by omega)
    have hqn : (c.base + BitVec.ofNat 64 (16 + i)).toNat = c.base.toNat + (16 + i) :=
      toNat_add_ofNat _ _ (by omega)
    have hmap : (st1.data.dmem.get? (c.base + BitVec.ofNat 64 (16 + i))).isSome :=
      hk01.getRt (he.stack_not_rel hq) (he.stack_mapped hq)
    have hG : ∀ p, oldLine c p → ¬scratchRet c.m0 c.n p := fun _ hp ↦ (he.oldLine_off hp).1
    rw [hf.2.2.2.1 _ fun hx ↦ ?_, hs1 _ fun hx ↦ by have := hcst _ hx; omega]
    rcases hx with hx | hx | hx | hx
    · exact ProverX64V3Clmul.KeccakGkr.Frame.not_own he.rt hr1run.frame hG hq hx
    · rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega)] at hx
      omega
    · exact he.block_not_stack hr1run List.mem_cons_self hx hq
    · exact not_isNone_of_isSome hmap hx

end


/-! ## The folds' loop's cuts -/

public section

/-- A fold's cut's regions: `c1153`'s, then the fold (ghost `124`, `56` bytes). -/
theorem foldCut_regions (i ret : Nat) (g : Nat → BitVec 64) :
    (foldCut i ret).regions g = c1153.regions g ++ [(g 124, 56)] := by
  simp [Cut.regions, foldCut, c1153, base, List.map_append]

theorem c1153_regions_len (g : Nat → BitVec 64) : (c1153.regions g).length = 8 := by
  simp [Cut.regions, c1153, base, rs0_eq]

/-- The entry's regions' ghosts. -/
theorem rs0_lt : ∀ q ∈ rs0, q.1 < 122 := by decide

theorem c1153_regions_congr {g g' : Nat → BitVec 64} (e : ∀ i < 122, g' i = g i) :
    c1153.regions g' = c1153.regions g := by
  unfold Cut.regions
  exact List.map_congr_left fun q hq ↦ by rw [e q.1 (rs0_lt q hq)]

end

public section

variable [Kraken.Labels] {c : Call}

/-- `x = 0`, as the code tests it (`cmp $0`). -/
theorem eq0_cond {env : Env} {x : Sym} {a : Nat} (hx : x.eval env = BitVec.ofNat 64 a)
    (ha : a < 2 ^ 64) : (SBool.cmp .eq .W64 x (.lit 0)).eval env = decide (a = 0) := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hx]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at this
    simpa using this
  · intro h; subst h; rfl

/-- `x - 1`, `x` the value `a + 1`. -/
theorem sub1_eval {env : Env} {x : Sym} {a : Nat} (hx : x.eval env = BitVec.ofNat 64 (a + 1)) :
    (Sym.bin .sub .W64 x (.lit 1)).eval env = BitVec.ofNat 64 a := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx]
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

/-- **A load of a `usize`** memory holds. -/
theorem load_usize {env : Env} {r off : Nat} {a : BitVec 64} {n : Nat}
    (hb : env.base r + BitVec.ofNat 64 off = a) (h : ProverAsm.Statement.Commit.UsizeAt env.mem0 a n) :
    (Sym.load r off 8).eval env = BitVec.ofNat 64 n := by
  have h2 := h.2
  rw [show n.toUInt64 = UInt64.ofBitVec (BitVec.ofNat 64 n) from rfl,
    NativeRustcX64.Hasher.wordBytes_ofBitVec] at h2
  have hn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1]
  have hw : WordAt env.mem0 a 8 (BitVec.ofNat 64 n).toNat :=
    wordAt_of_digits (Nat.lt_of_lt_of_eq (BitVec.isLt _) rfl) fun i hi ↦ by
      have := h2 i (by simp; exact hi)
      rw [this, List.getElem_map, List.getElem_range, Sym.byteOf, Nat.pow_mul]
  rw [hn] at hw
  exact load_of_wordAt hb hw

/-- **The next fold, a new region** of a fold's cut, `56` bytes of a block of the run. -/
theorem fresh_fold (he : Entry c) {i ret : Nat} {g : Nat → BitVec 64} {d2 : MachineData}
    (hE : c1153.regions g = entryC.regions (gE c)) {lines : Nat → BitVec 64 × Nat}
    {bl : List Region} {sp : LeanVM.Protocol.Compile.Sponge} {σc : RtState}
    (h : RunAt c lines bl sp σc d2) {b : Region} (hb : b ∈ bl)
    (hin : ∀ t < 56, InRange b.1 b.2 (g 124 + BitVec.ofNat 64 t)) (hnw : NoWrap (g 124) 56) :
    Fresh2 c.m0 d2 (Out c) (foldCut i ret) g 8 := by
  have hlen := c1153_regions_len g
  have hborn : ∀ t < 56,
      Out c (g 124 + BitVec.ofNat 64 t) ∨ Unm c.m0 (g 124 + BitVec.ofNat 64 t) := fun t ht ↦ by
    rcases (h.blocks _ hb).2 _ (hin t ht) with h' | h' | h'
    · exact .inl (.inl h')
    · exact .inr h'
    · exact .inl (.inr (.inr (.inr (.inr h'))))
  intro r hr b0 n hbn
  rw [foldCut_regions, List.getElem?_append_right (by omega), hlen] at hbn
  have hr8 : r - 8 = 0 := by
    by_contra hne
    rw [List.getElem?_eq_none (by simp; omega)] at hbn
    cases hbn
  rw [hr8] at hbn
  obtain rfl : r = 8 := by omega
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbn
  obtain ⟨rfl, rfl⟩ := hbn
  refine ⟨fun t ht ↦ (h.block_off hb (hin t ht)).2, hnw, fun r2 b2 n2 hr2 hb2 _ ↦ ?_,
    fun hn ↦ absurd (show 8 ∈ (foldCut i ret).born from List.mem_singleton_self _) hn,
    fun _ t ht ↦ (hborn t ht).imp id fun h ↦ Option.isNone_iff_eq_none.mp h⟩
  rw [foldCut_regions] at hb2
  have hr2' : r2 < 8 := by
    by_contra hge
    rw [List.getElem?_append_right (by omega), hlen] at hb2
    have : r2 - 8 ≠ 0 := by omega
    rw [List.getElem?_eq_none (by simp; omega)] at hb2
    cases hb2
  rw [List.getElem?_append_left (by omega), hE] at hb2
  have hpos : 0 < n2 := by
    have hmem := List.mem_of_getElem? hb2
    simp only [Cut.regions, show entryC.rs = rs0 from rfl, List.mem_map] at hmem
    obtain ⟨q, hq, hqe⟩ := hmem
    rw [← (Prod.mk.inj hqe).2]
    exact rs0_pos q hq
  obtain ⟨-, hmap, hno⟩ := he.regions_clean hb2
  refine apart_of_bytes (by decide) hpos fun t ht hin' ↦ ?_
  obtain ⟨j, hj, hje⟩ := eq_add_of_inRange hin'
  rcases hborn j hj with h' | h'
  · exact hno t ht (hje ▸ h')
  · exact not_unm_of_isSome (hmap t ht) (hje ▸ h')

end

public section

variable [Host] {k : Nat} {c : Call}

/-- A cut without aliases. -/
theorem noAlias {B : Cut2} (h : B.aliases = []) {g : Nat → BitVec 64} :
    ∀ d : MachineData, ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) =
      (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := fun _ q hq ↦ by
  rw [h] at hq; cases hq

/-- **The regions of a cut with one more region** `(j, n)` than the entry's. -/
theorem regions_ext {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) {j n : Nat} (hrs : A.rs = rs0 ++ [(j, n)])
    (hlab : A.labels = entryC.labels) :
    (A.envAt k g st.data).regions = entryC.regions (gE c) ++ [(g j, n)] := by
  have hl : ∀ l r, entryC.labels.lookup l = some r →
      (A.envAt k g st.data).base r = (Kraken.Labels.label! l).toBitVec := fun l r h ↦
    hA.m.labels l r (by show A.labels.lookup l = _; rw [hlab]; exact h)
  have hreg : (A.envAt k g st.data).regions = A.regions g := rfl
  have hb : ∀ r j' n', (rs0 ++ [(j, n)])[r]? = some (j', n') →
      (A.envAt k g st.data).base r = g j' := fun r j' n' h ↦ by
    rw [Env.base_eq (b := g j') (n := n')]
    rw [hreg, Cut.regions_get, hrs, h]
    rfl
  have h18 := (hb 5 18 8 rfl).symm.trans (hl (gotLabel "malloc") 5 (by rw [entryLabels_eq]; rfl))
  have h19 := (hb 6 19 8 rfl).symm.trans (hl (gotLabel "memcpy") 6 (by rw [entryLabels_eq]; rfl))
  have h20 := (hb 7 20 8 rfl).symm.trans (hl (gotLabel "free") 7 (by rw [entryLabels_eq]; rfl))
  rw [hreg]
  show (A.rs.map fun p ↦ (g p.1, p.2)) = entryC.rs.map (fun p ↦ (gE c p.1, p.2)) ++ [(g j, n)]
  rw [hrs, List.map_append, show entryC.rs = rs0 from rfl, rs0_eq]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq,
    Prod.mk.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA.fixed.base_eq]; rfl
  · rw [hA.fixed.regs]; rfl
  · rw [hA.fixed.regs]; rfl
  · rw [hA.fixed.regs]; rfl
  · rw [hA.fixed.regs]; rfl
  · rw [h18]; rfl
  · rw [h19]; rfl
  · rw [h20]; rfl

variable {H : (Nat → BitVec 64) → BitVec 64 → Prop} {i ret : Nat}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- At a fold's cut, `c1153`'s regions are the entry's. -/
theorem regions_fold (hA : At2 k c.m0 2008 (Out c) H (foldCut i ret) P g st (rtRel (RelC c))) :
    c1153.regions g = entryC.regions (gE c) :=
  List.append_cancel_right ((foldCut_regions i ret g).symm.trans (regions_ext hA rfl rfl))

/-- **A byte of a fold's cut's region**: an entry region's, or the fold's. -/
theorem regByte_fold (he : Entry c) (hA : At2 k c.m0 2008 (Out c) H (foldCut i ret) P g st (rtRel (RelC c)))
    {p : BitVec 64} (hp : InRegs ((foldCut i ret).envAt k g st.data) p) :
    (¬Out c p ∧ (c.m0.dmem.get? p).isSome) ∨ InRange (g 124) 56 p := by
  obtain ⟨r, b, n, hr, hin⟩ := hp
  rw [regions_ext hA rfl rfl] at hr
  have hlen : (entryC.regions (gE c)).length = 8 := by
    simp [Cut.regions, show entryC.rs = rs0 from rfl, rs0_eq]
  by_cases h8 : r < 8
  · rw [List.getElem?_append_left (by omega)] at hr
    obtain ⟨-, hmap, hno⟩ := he.regions_clean hr
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
    exact .inl ⟨hno i hi, hmap i hi⟩
  · rw [List.getElem?_append_right (by omega), hlen] at hr
    have hr8 : r - 8 = 0 := by
      by_contra hne
      rw [List.getElem?_eq_none (by simp; omega)] at hr
      cases hr
    rw [hr8] at hr
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact .inr hin

theorem fold_base8 (d : MachineData) :
    ((foldCut i ret).envAt k g d).regions[8]? = some (g 124, 56) := by
  show ((foldCut i ret).regions g)[8]? = _
  rw [Cut.regions_get]; rfl

/-- At a fold's cut, the cursor (ghost `122`) is the fold's address plus `32`. -/
theorem fold_alias (hA : At2 k c.m0 2008 (Out c) H (foldCut i ret) P g st (rtRel (RelC c))) :
    g 122 = g 124 + BitVec.ofInt 64 32 := by
  have h := hA.m.aliases (.var 122) 8 32 rfl
  rw [Env.base_eq (fold_base8 st.data)] at h
  exact h

/-- A fold's cut's alias, from the cursor's ghost. -/
theorem foldCut_alias (h : g 122 = g 124 + BitVec.ofInt 64 32) :
    ∀ d : MachineData, ∀ q ∈ (foldCut i ret).aliases, q.1.eval ((foldCut i ret).envAt k g d) =
      ((foldCut i ret).envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro d q hq
  have hq' : q = (.var 122, 8, 32) := List.mem_singleton.mp hq
  subst hq'
  rw [Env.base_eq (fold_base8 d)]
  exact h

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.free_stepM
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.RunAt.free
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.FK.keep
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.At2.enter
#guard_axioms ProverX64V3Clmul.Runtime.WakeLoop.wake_loopG

end ProverX64V3Clmul.KeccakGkr.Prove
