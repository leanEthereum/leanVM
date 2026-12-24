module

public import ProverAsm.Layout.X64.Build.S2BScanD
public import ProverAsm.Layout.X64.Build.S2BChkR
public import Bridge.ProverAsm.Statement.RawVec

/-!
# `split_stack` (S2), its placements' scan: the pairs' `Vec` grown

At `cB k` with placement `k` stacked and the pairs' block full, `split_stack` calls `do_reserve_and_handle` on the
pairs' `Vec` (its `RawVecInner` at `1352(%rsp)`, `fBR`) by one: its contract (`ReserveSpecFor`) moves the pairs to
a block of a larger capacity, handed out along the fragment, the runtime's invariant kept (`RunOk.realloc`). The
scan goes on at `cRv (k + 1)` (`XRv`).

- `walkOkBG_and`: two checks of one walk;
- `stack_cases`, `inRange_in`: a callee's stack, a range inside another;
- `XRv`, `cB_reserve`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Statement.RawVec
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverX64V3Clmul.Prove.CpuProveExecution
open LeanVM.Protocol.Verifier (Placement)

set_option Elab.async false

@[expose] public section

/-- **Two checks of one walk**: `walkOkBG`'s and `walkB`'s. -/
theorem walkOkBG_and {A : Cut2} {tgt : Nat → Option EdgeB} {f f' : Leaf → Bool} (h : walkOkBG A tgt f = true)
    (h' : walkB A f' = true) : walkOkBG A tgt (fun lf => f lf && f' lf) = true := by
  unfold walkOkBG at h ⊢
  unfold walkB at h'
  split at h
  · rename_i lv hlv
    rw [hlv] at h'
    simp only [List.all_eq_true, Bool.and_eq_true] at h h' ⊢
    exact fun lf hl => ⟨(h lf hl).1, (h lf hl).2, h' lf hl⟩
  · cases h

/-- A byte of a range inside another. -/
theorem inRange_in {b q : BitVec 64} {n o m : Nat} (hom : o + m ≤ n) (h : InRange (b + BitVec.ofNat 64 o) m q) :
    InRange b n q := by
  obtain ⟨j, hj, rfl⟩ := inRange_eq h
  exact inR2 b (by omega)

section
variable [Kraken.Labels]

/-- **At the return of `do_reserve_and_handle`** (`cRv k`), placement `k - 1` stacked: the pairs the placed columns
among the first `k - 1`, fewer than the new capacity, in a block; placement `k - 1`'s words at ghosts 169, 170. -/
def XRv (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (a : BuildArgs) (k : Nat)
    (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  X829 σs T sc m0 a g σ d ∧ g 171 = g 40 ∧ 0 < k ∧ k ≤ 210 ∧
    (g 168).toNat = (pairsUpTo a.layout.placements (k - 1)).length ∧
    (pairsUpTo a.layout.placements (k - 1)).length < (g 167).toNat ∧
    PairsB σs T sc m0 a (pairsUpTo a.layout.placements (k - 1)) g σ d ∧
    (∃ p, a.layout.placements.getD (k - 1) none = some p ∧ g 169 = BitVec.ofNat 64 p.variableCount ∧
      g 170 = BitVec.ofNat 64 p.index)

/-- The test of the pairs' length against their capacity. -/
theorem lenC_eval {env : Env} : lenC.eval env = !(env.vars 168 == env.vars 167) := by
  simp [lenC, SBool.eval, Sym.eval, CmpOp.apply]

omit [Kraken.Labels] in
/-- Two conditions among a leaf's. -/
theorem hasC_two {cs : List (SBool × Bool)} {c c' : SBool} {b b' : Bool} (h : hasC cs [(c, b), (c', b')] = true) :
    hasC cs [(c, b)] = true ∧ hasC cs [(c', b')] = true := by
  unfold hasC at h ⊢
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h ⊢
  exact h

omit [Kraken.Labels] in
/-- Elements whose bytes moved: the same elements at the new address. -/
theorem elems_move {d d' : DataMem} {v v' : BitVec 64} {xs : List (Nat × Nat × Nat)}
    (h : ProverAsm.Contract.Sort.ElemsAt ProverAsm.Contract.Sort.TripleAt 24 d v xs)
    (he : ∀ i < 24 * xs.length, d'.get? (v' + BitVec.ofNat 64 i) = d.get? (v + BitVec.ofNat 64 i)) :
    ProverAsm.Contract.Sort.ElemsAt ProverAsm.Contract.Sort.TripleAt 24 d' v' xs := by
  intro i hi
  have hle : 24 * i + 24 ≤ 24 * xs.length := by
    have := Nat.mul_le_mul_left 24 (show i + 1 ≤ xs.length by omega); omega
  have hm : ∀ o, o + 8 ≤ 24 → ∀ t < 8, d'.get? (off v' (24 * i + o) + BitVec.ofNat 64 t) =
      d.get? (off v (24 * i + o) + BitVec.ofNat 64 t) := fun o ho t ht => by
    unfold off
    rw [addr_add, addr_add]
    exact he _ (by omega)
  obtain ⟨h1, h2, h3⟩ := h i hi
  refine ⟨usizeAt_congr h1 fun t ht => ?_, ?_, ?_⟩
  · simpa using hm 0 (by omega) t ht
  · rw [off_off] at h2 ⊢
    exact usizeAt_congr h2 (hm 8 (by omega))
  · rw [off_off] at h3 ⊢
    exact usizeAt_congr h3 (hm 16 (by omega))

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop}

/-- **A byte of a callee's stack** (its `Sr` bytes and return address, entered at the frame's base) is below the
frame or a frame byte. -/
theorem stack_cases (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    {d : MachineData} (hd : rspOf d = Fragment.fragBase m0) {q : BitVec 64} (hq : scratchRet d Sr q) :
    InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) q ∨ Fragment.InFrag m0 2888 q := by
  have hstk := h.rtPre.1
  have hs := Fragment.callee_scratchRet hstk hSr hd hq
  have hS0 := hstk.1
  have hS1 := hstk.2.1
  have hsub := Fragment.sub_toNat hS0
  unfold scratchRet at hs
  rw [inRange_iff (by rw [hsub]; omega), hsub] at hs
  by_cases hlt : q.toNat < (rspOf m0).toNat - 8
  · left
    rw [inRange_iff (by rw [hsub]; omega), hsub]
    omega
  · right
    rw [h.frame.inFrag_iff]
    omega

omit [Host] in
theorem cB_dirty (n : Nat) : (cB n).dirty = dirtyS2 true true ++ [] := rfl
omit [Host] in
theorem cB_dirtyIn (n : Nat) : dirtyIn (cB n) = true :=
  (dirtyIn_eq (B := cB 0) rfl rfl).trans (by decide +kernel)
omit [Host] in
theorem cB_alookup (n : Nat) : (cB n).aliases.lookup inTaskS = some (4, 0) := aliasD_lookup []
omit [Host] in
theorem cRv_rs (n : Nat) : (cRv n).rs = rsB rsP := rfl
omit [Host] in
theorem cRv_bounds (n : Nat) : (cRv n).bounds = boundsD ++ [] := rfl
omit [Host] in
theorem cRv_aliases (n : Nat) : (cRv n).aliases = aliasD ++ [] := rfl

omit [Host] in
/-- `a + x` without a carry. -/
theorem toNat_addNoCarry {b : BitVec 64} {x : Nat} (h : b.toNat + x < 2 ^ 64) :
    (b + BitVec.ofNat 64 x).toNat = b.toNat + x := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x < 2 ^ 64), Nat.mod_eq_of_lt h]

/-- **A byte of a cut of the placements' regions is none of the pairs' block's**: each region's bytes are the
start's (`StartByte`), an allocated `Vec` buffer's (apart from the block) or the placements'. -/
theorem regB_notPairs (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H A P g st) (hAr : A.rs = rsB rsP) (hAl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel)
    (h83 : g 83 = pool) (h87 : g 87 = addrOf ".LCPI325_0") (hpl : PlAt a m0 (g 171) a.layout.placements st.data.dmem)
    {x : BitVec 64 × Nat} {σ : RtState} {d : MachineData} (hf : FreshB σs T sc [] σ m0 x d)
    (h98 : ∀ q, InRange x.1 x.2 q → ¬ InRange (g 98) 864 q) (h99 : ∀ q, InRange x.1 x.2 q → ¬ InRange (g 99) 648 q)
    {r : Nat} {b : BitVec 64} {n : Nat} (hrb : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat}
    (hi : i < n) : ¬ InRange x.1 x.2 (b + BitVec.ofNat 64 i) := by
  intro hin
  have hsrc : σs.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i) ∨
      InRegions (sc.blocks T ++ []) (b + BitVec.ofNat 64 i) := by
    obtain ⟨j, hj, he⟩ := inRange_eq hin
    rw [he]
    exact hf.1.2.2.2.2 j hj
  have hstart : ¬ σs.own (b + BitVec.ofNat 64 i) → (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome →
      (∀ z ∈ sc.blocks T, ¬ InRange z.1 z.2 (b + BitVec.ofNat 64 i)) → False := fun ho hs hl => by
    rcases hsrc with h1 | h1 | ⟨z, hz, hz'⟩
    · exact ho h1
    · unfold Unm at h1
      rw [Option.isNone_iff_eq_none.mp h1] at hs
      cases hs
    · rw [List.append_nil] at hz
      exact hl z hz hz'
  have hrb' := hrb
  rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hAr] at hrb'
  rcases (show r < rD ∨ r = rD ∨ r = rD + 1 ∨ r = rD + 2 ∨ rD + 3 ≤ r by omega) with hr | rfl | rfl | rfl | hr
  · obtain ⟨h1, h2, -, h4⟩ := rsD_start h hS8 hA (rest := (rsS2 true true).drop rD ++ rsP)
      (by rw [hAr]; exact rsB_eq rsP) hAl hg h83 h87 hr hrb hi
    exact hstart h1 h2 h4
  · rw [show (rsB rsP)[rD]? = some (98, 864) from rfl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    exact h98 _ hin (inR _ hi)
  · rw [show (rsB rsP)[rD + 1]? = some (99, 648) from rfl, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    exact h99 _ hin (inR _ hi)
  · rw [show (rsB rsP)[rD + 2]? = some (171, 5040) from rfl, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    have hq : PlByte a m0 (g 171 + BitVec.ofNat 64 i) := hpl.2.1 _ (by rw [h.nPlacements]; exact inR _ hi)
    exact hstart (h.inputs hq.1).1 hq.2.2 fun z hz hz' => (plByte_fixed h hq).2.2.1 ⟨z, hz, hz'⟩
  · rw [List.getElem?_eq_none (by show (rsB rsP).length ≤ r; exact hr)] at hrb'
    cases hrb'

/-- **`do_reserve_and_handle` on the pairs' `Vec`** from `cB n`, placement `n` stacked and the block full: the
pairs move to a block of a larger capacity, handed out along the fragment, to `cRv (n + 1)`; or a stop. -/
theorem cB_reserve (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hres : ReserveSpecFor coreReserveSym 24 8 true rt Sr)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {n : Nat} (hn : n < 210)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB (k := k) S σs T pool wp tb sc m0 R (cB n) (XB σs T sc m0 a n) g st) {lf : Leaf} {st1 : MachineState}
    (hm : Match ((cB n).envAt k g st.data) lf.S st1.data) (hc : CondsOk ((cB n).envAt k g st.data) lf.conds)
    (hpc : Stop.Ok ((cB n).envAt k g st.data) k st1 (.call coreReserveSym 883))
    (hrsp : lf.S.reg .rsp = some (.ptr 0 0)) (hCl : hasC lf.conds [(lenC, false)] = true)
    (hCt : hasC lf.conds [(tagC n, false)] = true) (hrdi : regIs lf .rdi (.ptr 0 1352) = true)
    (hrsi : regIs lf .rsi (.var 168) = true) (hrdx : regIs lf .rdx (.lit 1) = true)
    (hrcx : regIs lf .rcx (.lit 8) = true) (hr8 : regIs lf .r8 (.lit 24) = true)
    (hσ : σIs (σB (eR (n + 1)) lf.S) (plW n) = true)
    (hpB : pB (σB (eR (n + 1)) lf.S) (exOf [] [(0, 1352, 167), (0, 1360, 166)]) (cB n) (cRv (n + 1)) = rD + 3)
    (hok : callOk2 (σB (eR (n + 1)) lf.S) [] [(0, 1352, 167), (0, 1360, 166)] (cB n) (cRv (n + 1))
      (pB (σB (eR (n + 1)) lf.S) (exOf [] [(0, 1352, 167), (0, 1360, 166)]) (cB n) (cRv (n + 1))) lf.S
      (limS2 (cB n)) [(0, 1352, 1368)] [] = true)
    (hcov : (covL (cB n) (pB (σB (eR (n + 1)) lf.S) (exOf [] [(0, 1352, 167), (0, 1360, 166)]) (cB n) (cRv (n + 1)))
      ((cB n).dirty ++ [(0, 1352, 1368)])).all (covered (σB (eR (n + 1)) lf.S)
        (exOf [] [(0, 1352, 167), (0, 1360, 166)]) (cB n) (cRv (n + 1))) = true)
    (hw1 : wordsIn lf.S 0 1352 (.var 167) = true) (hw2 : wordsIn lf.S 0 1360 (.var 166) = true) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtB (k := k) S σs T pool wp tb sc m0 R (cRv (n + 1)) (XRv σs T sc m0 a (n + 1)) g st2) ∨ AtStop st2)
      st1 := by
  set env := (cB n).envAt k g st.data with henv
  obtain ⟨⟨⟨hB, σ, ⟨hr, hx⟩, hbuf⟩, -⟩, h83, -, -, h87⟩ := id hA.p
  have hg56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  have hreg0 : env.regions[0]? = some (g 17, 2896) := by
    show ((cB n).regions g)[0]? = _
    rw [Cut.regions_get, cB_rs]
    rfl
  have hrs : (cB n).rs[0]? = some (17, 2888 + 8) := by rw [cB_rs]; rfl
  have hstk := h.rtPre.1
  have hw := writes_of_callOk2 hok
  have hbB : BlksB σs T sc m0 env [] g σ st.data := X829.blks hx.1
  obtain ⟨hr1, hkb1, hk, hgp1⟩ := runB_walk h hS8 hRO hA (cB_rs n) (cB_dirty n) hg56 hr hbB.1 hbB.2 hm hw
  have hb1 := hbB.1.keep hkb1 (fun _ h => h) hgp1
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk
  have hrsp1 := ProverAsm.Commit.X64.Keep.rsp_frag hA hrs hm hrsp
  have hpre := hRO.pre hr1 hk0 hrsp1 hSr
  have hla1 : LiveApart σ st1.data.dmem := hpre.2.2.1
  obtain ⟨hx829, h171, -, h168, hle, hpos, hpb⟩ := hx
  set len := (pairsUpTo a.layout.placements n).length with hlenDef
  have heq : g 168 = g 167 := by
    have := cond_of hc hCl
    rw [lenC_eval] at this
    have h' : env.vars 168 = env.vars 167 := by simpa using this
    exact h'
  have hcapn : (g 167).toNat = len := by rw [← heq]; exact h168
  have hlen := h.nPlacements
  have hpl0 : PlAt a m0 (g 40) a.layout.placements st.data.dmem :=
    plAt_now (xs := rsP) (dx := []) h hS8 hA (cB_rs n) (cB_dirty n) fun _ hx' => X829.blks hx'.1
  have hpl : PlAt a m0 (env.base (rD + 2)) a.layout.placements env.mem0 := by
    show PlAt a m0 (g 171) a.layout.placements st.data.dmem
    rw [h171]
    exact hpl0
  have ht := tag_eval (by rw [hlen]; exact hn) hpl
  rw [cond_of hc hCt] at ht
  obtain ⟨p, hpn⟩ : ∃ p, a.layout.placements[n]'(by rw [hlen]; exact hn) = some p := by
    cases hq : a.layout.placements[n]'(by rw [hlen]; exact hn) with
    | none => rw [hq] at ht; cases ht
    | some p => exact ⟨p, rfl⟩
  have hw169 := plWord_eval (by rw [hlen]; exact hn) hpl hpn
  have hpn' : a.layout.placements.getD n none = some p := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hn), hpn]
    rfl
  -- the pairs' block
  have hmem : (g 166, 24 * (g 167).toNat) ∈ LU a g 27 ++ [(g 166, 24 * (g 167).toNat)] := by simp
  have hcapP : 0 < 24 * (g 167).toNat := by omega
  have hblk0 := hpb.1.1 _ hmem hcapP
  have hblk1 : Blk σs T sc m0 (g 166, 24 * (g 167).toNat) σ st1.data := hblk0.keep hkb1 hblk0.1.1.1 hgp1
  have hel1 := pairsB_walk h hS8 hA (cB_rs n) (cB_dirty n) hg56 hx829 hpb hle
    (fun _ ⟨_, ht, _⟩ => absurd ht List.not_mem_nil) hm hw
  have hLUap : ∀ y ∈ LU a g 27, ∀ q, InRange (g 166) (24 * (g 167).toNat) q → ¬ InRange y.1 y.2 q :=
    fun y hy q h1 h2 => (List.pairwise_append.mp hpb.1.2).2.2 _ hy _ (List.mem_singleton_self _) q h2 h1
  -- the frame
  have h17 : g 17 = Fragment.fragBase m0 := Fragment.base17 hA
  have hS0 := hstk.1
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have hfb : (Fragment.fragBase m0).toNat = (rspOf m0).toNat - 8 := Fragment.fragBase_toNat (by omega)
  have h17n : (g 17).toNat = (rspOf m0).toNat - 8 := by rw [h17, hfb]
  have hR1n : (g 17 + BitVec.ofNat 64 1352).toNat = (rspOf m0).toNat - 8 + 1352 := by
    rw [toNat_addNoCarry (by rw [h17n]; omega), h17n]
  have hR1F : ∀ q, InRange (g 17 + BitVec.ofNat 64 1352) 16 q → Fragment.InFrag m0 2888 q := fun q hq => by
    rw [h17] at hq
    exact inRange_in (by decide) hq
  have hfo := fun q (hq : InRange (g 166) (24 * (g 167).toNat) q) =>
    fresh_off h hS8 (fun _ h => absurd h List.not_mem_nil) hblk1.1 hq
  have hapS : ∀ q, InRange (g 166) (24 * (g 167).toNat) q → ¬ scratchRet st1.data Sr q := fun q h1 h2 => by
    rcases stack_cases h hSr hrsp1 h2 with h3 | h3
    · exact (hfo q h1).1 h3
    · exact (hfo q h1).2 h3
  -- the registers
  have hregE : ∀ {r : Reg64} {v : Sym}, regIs lf r v = true → reg st1.data r = v.eval env := fun hr' =>
    hm.regs _ _ (beq_iff_eq.mp hr')
  have hrdiV : reg st1.data .rdi = g 17 + BitVec.ofNat 64 1352 := by
    rw [hregE hrdi]
    show env.base 0 + BitVec.ofInt 64 1352 = _
    rw [Env.base_eq hreg0]
    rfl
  have hrsiV : reg st1.data .rsi = g 168 := hregE hrsi
  have hrdxV : reg st1.data .rdx = BitVec.ofNat 64 1 := hregE hrdx
  have hrcxV : reg st1.data .rcx = BitVec.ofNat 64 8 := hregE hrcx
  have hr8V : reg st1.data .r8 = BitVec.ofNat 64 24 := hregE hr8
  -- the `RawVecInner`
  have hu167 : UsizeAt st1.data.dmem (off (g 17) 1352) (g 167).toNat := usize_of_words hm hw1 hreg0 (by decide) rfl
  have hu166 : UsizeAt st1.data.dmem (off (g 17) 1360) (g 166).toNat := usize_of_words hm hw2 hreg0 (by decide) rfl
  have hcap0 : g 167 ≠ 0 := fun h0 => by
    rw [h0] at hcapn
    simp at hcapn
    omega
  have hblk24 : (⟨g 167, g 166⟩ : VecHdr).block 24 = [(g 166, 24 * (g 167).toNat)] := by
    unfold VecHdr.block
    simp [show g 167 ≠ 0#64 from hcap0]
  have hnwB : NoWrap (g 166) (24 * (g 167).toNat) := hblk1.1.1.2.2.2.1
  have hnwR1 : NoWrap (g 17 + BitVec.ofNat 64 1352) 16 := by
    unfold NoWrap
    rw [hR1n]
    omega
  have hstn : (rspOf st1.data - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 8 - Sr := by
    rw [hrsp1, Fragment.sub_toNat (by rw [hfb]; omega), hfb]
  have hxo : ExtraOff S m0 env σ := extraOff_pl h hRO (fun r hr2 b n' hb' => by
      rw [show env.regions = (cB n).regions g from rfl, Cut.regions_get, cB_rs] at hb'
      rcases (show r = rD + 2 ∨ rD + 3 ≤ r by omega) with rfl | h3
      · rw [show (rsB rsP)[rD + 2]? = some (171, 5040) from rfl, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hb'
        exact ⟨hb'.1.symm, hb'.2.symm⟩
      · rw [List.getElem?_eq_none (by show (rsB rsP).length ≤ r; exact h3)] at hb'
        cases hb') hpl hlen hr1
  have hPre : ReservePreFor 24 8 true rt Sr σ ⟨g 167, g 166⟩ st1.data := by
    refine ⟨hm.df.trans hB.1, hpre, ⟨?_, ?_⟩, ?_, ?_, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · show WordAt st1.data.dmem (reg st1.data .rdi) 8 (g 167).toNat
      rw [hrdiV]
      exact ProverAsm.Bus.X64.wordAt_of_usizeAt hu167
    · show WordAt st1.data.dmem (reg st1.data .rdi + 8#64) 8 (g 166).toNat
      rw [hrdiV, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
      exact ProverAsm.Bus.X64.wordAt_of_usizeAt hu166
    · show (reg st1.data .rsi).toNat ≤ (g 167).toNat
      rw [hrsiV, heq]
    · show ProverAsm.Statement.TranscriptTier.BlocksLive σ st1.data.dmem (VecHdr.block ⟨g 167, g 166⟩ 24)
      rw [hblk24]
      intro b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact ⟨hblk1.1.1.1, hblk1.1.1.2.2.1, hnwB⟩
    · rw [hrcxV]; rfl
    · rw [hr8V]; rfl
    · show ProverAsm.Statement.TranscriptTier.Disjoint
        ((reg st1.data .rdi, 16) :: ProverAsm.Statement.TranscriptTier.stackRegion st1.data Sr ::
          VecHdr.block ⟨g 167, g 166⟩ 24)
      rw [hblk24, hrdiV]
      unfold ProverAsm.Statement.TranscriptTier.stackRegion
      have hnwS : NoWrap (rspOf st1.data - BitVec.ofNat 64 Sr) (Sr + 8) := by
        unfold NoWrap
        rw [hstn]
        omega
      refine ⟨fun r hr => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact hnwR1
        · exact hnwS
        · exact hnwB
      · refine List.Pairwise.cons (fun r hr => ?_)
          (List.Pairwise.cons (fun r hr => ?_) (List.pairwise_singleton _ _))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · unfold Apart
            dsimp only
            rw [hR1n, hstn]
            omega
          · exact Fragment.apart_of_disjoint (by simp) hcapP hnwR1 hnwB fun q h1 h2 => (hfo q h2).2 (hR1F q h1)
        · rw [List.mem_singleton] at hr
          subst hr
          exact Fragment.apart_of_disjoint (by omega) hcapP hnwS hnwB fun q h1 h2 => hapS q h2 h1
    · rintro q ⟨r, hr, hin⟩
      rw [List.mem_singleton] at hr
      subst hr
      dsimp only at hin
      rw [hrdiV] at hin
      obtain ⟨j, hj, rfl⟩ := inRange_eq hin
      rw [addr_add]
      exact (rsB_off h hS8 hRO hA (cB_rs n) rfl ⟨hB.2.1, hB.2.2.1, hg56⟩ h83 h87 hr1 hla1 hb1 hxo hreg0
        (j := 1352 + j) (by omega)).1
    · intro l hl i hi hin
      rw [hrdiV] at hin
      exact h.frame.gotApart l hl i hi (hR1F _ hin)
  have hblkIn : ∀ {q : BitVec 64}, InRange (g 166) (24 * (g 167).toNat) q →
      σs.own q ∨ Unm m0 q ∨ InRegions (sc.blocks T ++ []) q := fun {q} hq => by
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    exact hblk1.1.1.2.2.2.2 j hj
  have he : ∀ {d2 : MachineData}, ∀ j < 93,
      gC (σB (eR (n + 1)) lf.S) [] [(0, 1352, 167), (0, 1360, 166)] env d2 j = g j := fun {d2} j hj =>
    (gC_gok _ _ _ _ d2 j (by simp [exOf]; omega)).trans
      (gOf_low (σB_ge (e := eR (n + 1)) fun _ h => absurd h List.not_mem_nil) _ hj)
  refine Eventually.mono (At2.callS hA hm hpc (hres σ ⟨g 167, g 166⟩) hPre rfl
      (σ := σB (eR (n + 1)) lf.S) (res := []) (resM := [(0, 1352, 167), (0, 1360, 166)])
      (lim := limS2 (cB n)) (clim := [(0, 1352, 1368)]) (cp := [])
      (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ InRange (g 166) (24 * (g 167).toNat) q ∨
        (st1.data.dmem.get? q).isNone)
      (H' := fun _ a => OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a ∨ Unm m0 a)
      (P' := PA R (XRv σs T sc m0 a (n + 1)) σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) hok ?_)
    fun _ h2 => h2.elim (fun h2 => .inl ⟨_, atB_of h2⟩) .inr
  rintro st2 ⟨σ', h', hpost, hraw, hroom, hcap', -, -, hby, hlive, hmv, hno, -, hdf2⟩
  have hG : (fun q => InRange (reg st1.data .rdi) 16 q ∨
      ProverAsm.Statement.TranscriptTier.InRegions (VecHdr.block ⟨g 167, g 166⟩ 24) q) =
      fun q => InRange (g 17 + BitVec.ofNat 64 1352) 16 q ∨ InRange (g 166) (24 * (g 167).toNat) q := by
    funext q
    rw [hrdiV, hblk24]
    simp [ProverAsm.Statement.TranscriptTier.InRegions]
  rw [hG] at hpost
  rw [hrdiV] at hraw hno
  rw [hrsiV, hrdxV] at hroom
  rw [hrsiV] at hby
  dsimp only at hby hroom
  have hroom' : len + 1 ≤ h'.cap.toNat := by
    rw [h168] at hroom
    simpa using hroom
  have hcapn' : h'.cap.toNat < 2 ^ 64 := h'.cap.isLt
  have hcap0' : h'.cap ≠ 0 := fun h0 => by rw [h0] at hroom'; simp at hroom'
  have hblk' : h'.block 24 = [(h'.ptr, 24 * h'.cap.toNat)] := by
    unfold VecHdr.block
    simp [show h'.cap ≠ 0#64 from hcap0']
  rw [hblk', hblk24] at hlive hmv
  have hlive' : σ'.live = (h'.ptr, 24 * h'.cap.toNat) :: σ.live.erase (g 166, 24 * (g 167).toNat) := by
    rw [hlive]
    rfl
  have hH : Handed Sr σ σ' (ProverAsm.Statement.TranscriptTier.InRegions [(g 166, 24 * (g 167).toNat)])
      st1.data st2.data h'.ptr (24 * h'.cap.toNat) := by
    rcases hmv with he' | hH
    · have := congrArg (fun l => (l.head?.map Prod.snd)) he'
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at this
      omega
    · exact hH _ (List.mem_singleton_self _)
  -- the runtime across the call
  have hold : ∀ b ∈ [(g 166, 24 * (g 167).toNat)], FreshB σs T sc [] σ m0 b st1.data ∧ b ∉ gPowBlocks st1.data.dmem :=
    fun b hb => by
      rw [List.mem_singleton] at hb
      subst hb
      exact hblk1
  have hin1 : ∀ {q : BitVec 64}, InRegions [(g 166, 24 * (g 167).toNat)] q ↔
      InRange (g 166) (24 * (g 167).toNat) q := fun {q} =>
    ⟨fun ⟨r, hr, hq⟩ => by rw [List.mem_singleton] at hr; subst hr; exact hq,
      fun hq => ⟨_, List.mem_singleton_self _, hq⟩⟩
  obtain ⟨hR', hkb2, hnewB⟩ := hRO.realloc hSr hr1 hk0 hrsp1 hold hpost
    (fun q ho => by
      rcases hpost.2.2.2.2.1 q ho with h1 | h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact absurd ho (hno q ⟨_, List.mem_singleton_self _, h1⟩)
      · exact .inr (.inr (hin1.mpr h1)))
    (fun q hq => hq.elim (fun h1 => .inl (hR1F q h1)) fun h1 => .inr (hin1.mpr h1))
    (fun b hb hnb => by
      rw [hlive']
      exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne fun e => hnb (by rw [e]; exact List.mem_singleton_self _)).mpr hb))
    (fun b hb hnb => by
      rw [hlive'] at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hH
      · exact absurd (List.mem_of_mem_erase hb) hnb)
  have hgp2 : gPowBlocks st2.data.dmem = gPowBlocks st1.data.dmem :=
    gPow_call h hS8 hRO (fun _ h => absurd h List.not_mem_nil) hSr hr1 hrsp1 hpost
      fun q hq => hq.elim (fun h1 => .inl (hR1F q h1)) fun h1 => .inr (.inl ⟨_, hblk1.1, h1⟩)
  have hkb12 : KeepsB σs T sc m0 σ σ' st.data st2.data := hkb1.trans hkb2 fun _ h => h
  -- the new block
  have hnewL : (h'.ptr, 24 * h'.cap.toNat) ∉ σ.live := fun hl => by
    have hpos' : 0 < 24 * h'.cap.toNat := by omega
    rcases (hH.2.2 0 hpos').1 with ho | hu | hq
    · exact hla1.1 _ hl 0 hpos' ho
    · have := (hla1.2.2 _ hl).1 0 hpos'
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
    · obtain ⟨r, hr', hq'⟩ := hq
      rw [List.mem_singleton] at hr'
      subst hr'
      have hne : (h'.ptr, 24 * h'.cap.toNat) ≠ (g 166, 24 * (g 167).toNat) := fun e => by
        have := congrArg Prod.snd e
        simp only at this
        omega
      exact live_apart hla1 hl hblk1.1.1.1 hne (inR _ hpos') hq'
  obtain ⟨hnewF, hnewG⟩ := hnewB _ (by rw [hlive']; exact List.mem_cons_self) hnewL (by omega)
  -- the allocations' blocks stay live
  have hLUlive : ∀ y ∈ LU a g 27, 0 < y.2 → y ∈ σ'.live := fun y hy hp => by
    have hyl := (hx829.2.2.1 y hy hp).1.1.1
    rw [hlive']
    refine List.mem_cons_of_mem _ ((List.mem_erase_of_ne fun e => ?_).mpr hyl)
    subst e
    exact hLUap _ hy _ (inR _ hcapP) (inR _ hcapP)
  refine ⟨⟨hpost.2.2.2.1.mono fun q hq => ?_, fun q hq => ?_, fun r b nb hrb i hi hq => ?_, hpost.1.2, hpost.1.1⟩,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by rw [hpB, cRv_rs]; decide), ?_, ?_, ?_, ?_⟩
  · -- the call's writes
    rcases hq with hq | hq | (hq | hq) | hq
    · exact .inr (.inl (.inl hq))
    · exact .inr (.inl (.inr (.inl hq)))
    · refine .inl ⟨(0, 1352, 1368), List.mem_singleton_self _, g 17, 2896, hreg0, ?_, ?_⟩ <;>
      · rw [inRange_iff hnwR1, hR1n] at hq
        dsimp only
        rw [h17n]
        omega
    · exact .inr (.inl (.inr (.inr (.inl hq))))
    · exact .inr (.inl (.inr (.inr (.inr hq))))
  · -- the call's footprint is outer memory or was not data memory
    rcases hq with hq | hq | hq | hq
    · exact (hRO.own hr1 hq).imp_right fun h => h.resolve_right fun ⟨_, hm, _⟩ => List.not_mem_nil hm
    · exact .inl (outB_below h hS8 (Fragment.callee_scratch hstk hSr hrsp1 hq).1)
    · rcases hblkIn hq with h1 | h1 | h1
      · exact .inl (outB_own h hS8 h1)
      · exact .inr h1
      · exact .inl (line_outB h h1)
    · exact .inr (none_of_kept' hk0 hq)
  · -- and misses `cB n`'s regions
    rcases hq with hq | hq | hq | hq
    · exact (rsB_off h hS8 hRO hA (cB_rs n) rfl ⟨hB.2.1, hB.2.2.1, hg56⟩ h83 h87 hr1 hla1 hb1 hxo hrb hi).1 hq
    · exact (rsB_off h hS8 hRO hA (cB_rs n) rfl ⟨hB.2.1, hB.2.2.1, hg56⟩ h83 h87 hr1 hla1 hb1 hxo hrb hi).2
        (Fragment.callee_scratch hstk hSr hrsp1 hq).1
    · exact regB_notPairs h hS8 hA (cB_rs n) rfl ⟨hB.2.1, hB.2.2.1, hg56⟩ h83 h87 (by rw [h171]; exact hpl0)
        hblk1.1 (fun q h1 h2 => hLUap (g 98, 864) (by simp [LU, LO, L1]) q h1 h2)
        (fun q h1 h2 => hLUap (g 99, 648) (by simp [LU]) q h1 h2) hrb hi hq
    · have := hk _ (hA.wf.mapped r b nb hrb i hi)
      rw [Option.isNone_iff_eq_none.mp hq] at this
      cases this
  · intro q hq
    rw [cRv_aliases, List.append_nil] at hq
    exact aliasD_at hA (by rw [cB_rs]; exact rsB_eq rsP) (cB_alookup n) (by rw [cRv_rs]; exact rsB_eq rsP)
      (fun j hj => he j (by omega)) ((he 87 (by omega)).trans h87) _ q hq
  · intro q hq
    rw [cRv_bounds, List.append_nil] at hq
    exact boundsD_at (B := { cRv (n + 1) with bounds := boundsD }) h hA (by rw [cRv_rs, rsB_lt _ (by decide)]; rfl)
      (by rw [cRv_rs, rsB_lt _ (by decide)]; rfl) rfl (he 17 (by omega)) ((he 87 (by omega)).trans h87) _ q hq
  · -- the dirty ranges
    intro q hq
    rcases hq with hq | hq
    swap
    · exact hq.elim
    obtain ⟨t, ht, hrest⟩ := hq
    have ht' : t ∈ (cB n).dirty ∨ t = (0, 1352, 1368) := by
      rcases List.mem_append.mp ht with ht | ht
      · rcases List.mem_append.mp ht with ht | ht
        · exact .inl ht
        · exact .inl (List.mem_filter.mp ht).1
      · exact .inr (List.mem_singleton.mp ht)
    by_cases hcv : (decide (t.1 < pB (σB (eR (n + 1)) lf.S) (exOf [] [(0, 1352, 167), (0, 1360, 166)]) (cB n)
        (cRv (n + 1))) || !(cB n).born.contains t.1) = true
    · have htc : t ∈ covL (cB n) (pB (σB (eR (n + 1)) lf.S) (exOf [] [(0, 1352, 167), (0, 1360, 166)]) (cB n)
          (cRv (n + 1))) ((cB n).dirty ++ [(0, 1352, 1368)]) := by
        refine List.mem_filter.mpr ⟨?_, hcv⟩
        rcases ht' with ht' | rfl
        · exact List.mem_append_left _ ht'
        · exact List.mem_append_right _ (List.mem_singleton_self _)
      exact .inl (covered_spec (gC_gok _ _ _ _ st2.data) (List.all_eq_true.mp hcov t htc)
        ⟨t, List.mem_singleton_self _, hrest⟩)
    · have hb : (cB n).born.contains t.1 = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or] at hcv
        simpa using hcv.2
      rcases ht' with ht' | rfl
      · exact .inr (.inr (born_out hA (cB_dirtyIn n) ht' hb ⟨t, List.mem_singleton_self _, hrest⟩))
      · exact absurd hb (by show ¬ ([rPool, rD, rD + 1] ++ []).contains 0 = true; decide)
  · -- the facts after the call
    set g2 := gC (σB (eR (n + 1)) lf.S) [] [(0, 1352, 167), (0, 1360, 166)] env st2.data with hg2
    have hgv := σIs_gOf hσ env
    have hlow : ∀ j, j ≠ 166 → j ≠ 167 → j ≠ 169 → j ≠ 170 → g2 j = g j := fun j h1 h2 h3 h4 => by
      rw [hg2, gC_gok _ _ _ _ st2.data j (by simp [exOf]; omega)]
      show gOf _ env j = _
      rw [hgv]
      simp only [plW, List.lookup, show (j == 169) = false from beq_false_of_ne h3,
        show (j == 170) = false from beq_false_of_ne h4, Option.getD_none]
      rfl
    have he' : ∀ j < 164, g2 j = g j := fun j hj => hlow j (by omega) (by omega) (by omega) (by omega)
    have h169 : g2 169 = BitVec.ofNat 64 p.variableCount := by
      rw [hg2, gC_gok _ _ _ _ st2.data 169 (by simp [exOf])]
      show gOf _ env 169 = _
      rw [hgv]
      exact hw169.1
    have h170 : g2 170 = BitVec.ofNat 64 p.index := by
      rw [hg2, gC_gok _ _ _ _ st2.data 170 (by simp [exOf])]
      show gOf _ env 170 = _
      rw [hgv]
      exact hw169.2
    have h167 : g2 167 = BitVec.ofNat 64 h'.cap.toNat := by
      show word st2.data.dmem (env.base 0 + BitVec.ofNat 64 1352) = _
      rw [Env.base_eq hreg0]
      exact ProverAsm.Bus.X64.word_of_usizeAt (ProverAsm.Bus.X64.usizeAt_of_wordAt hraw.1 hcapn')
    have h166 : g2 166 = h'.ptr := by
      show word st2.data.dmem (env.base 0 + BitVec.ofNat 64 1360) = _
      rw [Env.base_eq hreg0]
      have hw2' := hraw.2
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add] at hw2'
      rw [ProverAsm.Bus.X64.word_of_usizeAt (ProverAsm.Bus.X64.usizeAt_of_wordAt hw2' h'.ptr.isLt)]
      simp
    have h167n : (g2 167).toNat = h'.cap.toNat := by
      rw [h167, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcapn']
    have hpr : pairsUpTo a.layout.placements (n + 1 - 1) = pairsUpTo a.layout.placements n := by simp
    have hbuf' : g 26 = 0 ∨ ProverAsm.Commit.X64.Keep.FreshK σs σ' m0 (g 22, 8 * (g 26).toNat) st2.data := by
      rcases hbuf with h0 | hf
      · exact .inl h0
      · rcases hpb.2.2.2 with h0 | hne
        · exact .inl h0
        · refine .inr (hf.keep ?_ (hk.trans hpost.1.2))
          rw [hlive']
          exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne fun e => hne e.symm).mpr hf.1)
    refine PR.move hA.p (fun j hj => he' j (by omega)) (hdf2.2.trans hB.1.symm) ⟨hR', ?_⟩ hbuf'
    have hLU : LU a g2 27 = LU a g 27 := LU_congr_lt fun i hi => he' i (by omega)
    refine ⟨X829.congr ⟨hx829.1, hx829.2.1, ⟨fun y hy hp => (hx829.2.2.1 y hy hp).keep hkb12 (hLUlive y hy hp)
        (hgp2.trans hgp1), hx829.2.2.2⟩⟩ he',
      (hlow 171 (by decide) (by decide) (by decide) (by decide)).trans
        (h171.trans (hlow 40 (by decide) (by decide) (by decide) (by decide)).symm), by omega, by omega,
      ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨p, by simpa using hpn', h169, h170⟩⟩
    · show (g2 168).toNat = _
      rw [hpr, hlow 168 (by decide) (by decide) (by decide) (by decide)]
      exact h168
    · show _ < (g2 167).toNat
      rw [hpr, h167n]
      omega
    · show Blks σs T sc m0 (LU a g2 27 ++ [(g2 166, 24 * (g2 167).toNat)]) σ' st2.data
      rw [hLU, h166, h167n]
      refine ⟨fun y hy hp => ?_, List.pairwise_append.mpr ⟨(List.pairwise_append.mp hpb.1.2).1,
        List.pairwise_singleton _ _, fun y hy z hz q h1 h2 => ?_⟩⟩
      · rcases List.mem_append.mp hy with hy | hy
        · exact (hx829.2.2.1 y hy hp).keep hkb12 (hLUlive y hy hp) (hgp2.trans hgp1)
        · rw [List.mem_singleton] at hy
          subst hy
          exact ⟨hnewF, hnewG⟩
      · rw [List.mem_singleton] at hz
        subst hz
        obtain ⟨j, hj, hqj⟩ := inRange_eq h2
        obtain ⟨i, hi, hqi⟩ := inRange_eq h1
        have hyp : 0 < y.2 := by omega
        have hyl := (hx829.2.2.1 y hy hyp).1.1.1
        rcases (hH.2.2 j hj).1 with ho | hu | hq
        · rw [← hqj, hqi] at ho
          exact hla1.1 _ hyl i hi ho
        · rw [← hqj] at hu
          have := (hla1.2.2 y hyl).1 i hi
          rw [← hqi, Option.isNone_iff_eq_none.mp hu] at this
          cases this
        · rw [← hqj] at hq
          exact hLUap y hy q (hin1.mp hq) h1
    · show ProverAsm.Contract.Sort.ElemsAt ProverAsm.Contract.Sort.TripleAt 24 st2.data.dmem (g2 166)
        ((pairsUpTo a.layout.placements (n + 1 - 1)).map tri)
      rw [hpr, h166]
      refine elems_move hel1 fun i hi => ?_
      rw [List.length_map] at hi
      have hi' : i < 24 * (g 167).toNat := by omega
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hblk1.1.1.2.2.1 i hi')
      have hb' := hby i (by simp [NativeRustcX64.bytesOf, h168]; omega)
      rw [hb', hv]
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
      rw [hv]
      rfl
    · show 24 * (g2 167).toNat < 2 ^ 63 ∧
        (g2 26 = 0 ∨ (g2 166, 24 * (g2 167).toNat) ≠ (g2 22, 8 * (g2 26).toNat))
      rw [h167n, h166, he' 22 (by omega), he' 26 (by omega)]
      refine ⟨hcap', ?_⟩
      rcases hbuf with h0 | hf
      · exact .inl h0
      · exact .inr fun e => hnewL (e ▸ hf.1)

end

end

end ProverAsm.Layout.X64.Build
