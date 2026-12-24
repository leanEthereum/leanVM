module

public import ProverAsm.Layout.X64.Build.S2BScanRun
public import ProverAsm.Layout.X64.Build.S2BChkS
public import ProverAsm.Contract.Sort.Specs

/-!
# `split_stack` (S2), its placements' sort: `ipnsort`

At `cSort` (`XSort`, two pairs or more) from `21` pairs on `split_stack` calls `ipnsort` on them
(`Contract.Sort.IpnsortSpec`): they come back a permutation sorted by `Placement::index`. A carve succeeds along
`placedOrder` (`BuildPre`'s `CarveOk`), so the indices are distinct and the sorted pairs are `placedOrder`
(`sorted_eq_placedOrder`). On to `c7873` (`X7873`) and the join (`c7873_step`).

- `untri`, `sorted_eq_placedOrder`: the sorted pairs are `placedOrder`;
- `regS_notPairs`: a byte of `cSort`'s regions is none of the pairs' block's;
- `X7873`, `cSort_ipn`, `c7873_step`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Sort (IpnsortSpec SortPre SortPost ElemsAt TripleAt ipnsortLabel)
open ProverAsm.Model.Witness.Columns (placedCols placedOrder placedOrder_perm eq_placedOrder_of_sorted)
open ProverX64V3Clmul.Prove.CpuProveExecution
open LeanVM.Protocol.Verifier (Placement)

set_option Elab.async false

@[expose] public section

/-- A pair `(i, variables, index)` as a placed column. -/
def untri (x : Nat × Nat × Nat) : Nat × Placement := (x.1, ⟨x.2.1, x.2.2⟩)

theorem untri_tri (x : Nat × Placement) : untri (tri x) = x := rfl
theorem tri_untri (x : Nat × Nat × Nat) : tri (untri x) = x := rfl

/-- **The pairs sorted by index are `placedOrder`**: a permutation of the placed columns sorted by index, when a
carve succeeds along `placedOrder`. -/
theorem sorted_eq_placedOrder {L : ProverAsm.Model.Layout.LayoutRs} (hc : CarveOk L) {zs : List (Nat × Nat × Nat)}
    (hp : zs.Perm ((placedCols L.placements).map tri)) (hs : zs.Pairwise fun x y => x.2.2 ≤ y.2.2) :
    zs = (placedOrder L.placements).map tri := by
  obtain ⟨qLen, r, -, hcv⟩ := hc
  have hu : (zs.map untri).Perm (placedOrder L.placements) := by
    refine ((hp.map untri).trans ?_).trans (placedOrder_perm _).symm
    rw [List.map_map, show untri ∘ tri = id from funext untri_tri, List.map_id]
  have hsu : (zs.map untri).Pairwise fun a b => ProverAsm.Model.Witness.Columns.key a ≤
      ProverAsm.Model.Witness.Columns.key b :=
    List.pairwise_map.mpr (hs.imp fun h => h)
  rw [← eq_placedOrder_of_sorted hcv hu hsu, List.map_map, show tri ∘ untri = id from funext tri_untri, List.map_id]

section
variable [Kraken.Labels]

/-- **At `ipnsort`'s return** (`c7873`): the pairs sorted, `placedOrder`, in their block. -/
def X7873 (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (a : BuildArgs) (g : Nat → BitVec 64)
    (σ : RtState) (d : MachineData) : Prop :=
  X829 σs T sc m0 a g σ d ∧ g 171 = g 40 ∧ (g 168).toNat = (placedOrder a.layout.placements).length ∧
    (placedOrder a.layout.placements).length ≤ (g 167).toNat ∧
    PairsB σs T sc m0 a (placedOrder a.layout.placements) g σ d

end

theorem cSort_dirty : cSort.dirty = dirtyS2 true true ++ [] := rfl
theorem cSort_dirtyIn : dirtyIn cSort = true := by decide +kernel
theorem cSort_alookup : cSort.aliases.lookup inTaskS = some (4, 0) := aliasD_lookup []
theorem c7873_rs : c7873.rs = rsB [] := rfl
theorem c7873_bounds : c7873.bounds = boundsD ++ [] := rfl
theorem c7873_aliases : c7873.aliases = aliasD ++ [] := rfl
theorem c7873_dirty : c7873.dirty = dirtyS2 true true ++ [] := rfl
theorem c7873_dirtyIn : dirtyIn c7873 = true := by decide +kernel
theorem c7873_alookup : c7873.aliases.lookup inTaskS = some (4, 0) := aliasD_lookup []

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop}

/-- **A byte of a cut of the placements with no extra region is none of the pairs' block's** (`regB_notPairs` without
the placements' region). -/
theorem regS_notPairs (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H A P g st) (hAr : A.rs = rsB []) (hAl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel)
    (h83 : g 83 = pool) (h87 : g 87 = addrOf ".LCPI325_0")
    {x : BitVec 64 × Nat} {σ : RtState} {d : MachineData} (hf : FreshB σs T sc [] σ m0 x d)
    (h98 : ∀ q, InRange x.1 x.2 q → ¬ InRange (g 98) 864 q) (h99 : ∀ q, InRange x.1 x.2 q → ¬ InRange (g 99) 648 q)
    {r : Nat} {b : BitVec 64} {n : Nat} (hrb : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat}
    (hi : i < n) : ¬ InRange x.1 x.2 (b + BitVec.ofNat 64 i) := by
  intro hin
  have hrb' := hrb
  rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hAr] at hrb'
  rcases (show r < rD ∨ r = rD ∨ r = rD + 1 ∨ rD + 2 ≤ r by omega) with hr | rfl | rfl | hr
  · obtain ⟨h1, h2, -, h4⟩ := rsD_start h hS8 hA (rest := (rsS2 true true).drop rD ++ [])
      (by rw [hAr]; exact rsB_eq []) hAl hg h83 h87 hr hrb hi
    obtain ⟨j, hj, he⟩ := inRange_eq hin
    have hsrc := hf.1.2.2.2.2 j hj
    rw [← he] at hsrc
    rcases hsrc with h5 | h5 | ⟨z, hz, hz'⟩
    · exact h1 h5
    · unfold Unm at h5
      rw [Option.isNone_iff_eq_none.mp h5] at h2
      cases h2
    · rw [List.append_nil] at hz
      exact h4 z hz hz'
  · rw [show (rsB [])[rD]? = some (98, 864) from rfl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    exact h98 _ hin (inR _ hi)
  · rw [show (rsB [])[rD + 1]? = some (99, 648) from rfl, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    exact h99 _ hin (inR _ hi)
  · rw [List.getElem?_eq_none (by show (rsB []).length ≤ r; exact hr)] at hrb'
    cases hrb'

/-- **`ipnsort` on the pairs** from `cSort`, `21` or more: they come back sorted, `placedOrder`, to `c7873`; or a
stop. -/
theorem cSort_ipn (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hsort : IpnsortSpec rt Sr)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB (k := k) S σs T pool wp tb sc m0 R cSort (XSort σs T sc m0 a) g st) {lf : Leaf} {st1 : MachineState}
    (hm : Match (cSort.envAt k g st.data) lf.S st1.data) (hc : CondsOk (cSort.envAt k g st.data) lf.conds)
    (hpc : Stop.Ok (cSort.envAt k g st.data) k st1 (.call ipnsortLabel 7873))
    (hrsp : lf.S.reg .rsp = some (.ptr 0 0)) (h21 : hasC lf.conds [(c21, true)] = true)
    (hrdi : regIs lf .rdi (.var 166) = true) (hrsi : regIs lf .rsi (.var 168) = true)
    (hσ : σIs (σB { B := c7873, call := some ipnsortLabel } lf.S) [] = true)
    (hpB : pB (σB { B := c7873, call := some ipnsortLabel } lf.S) (exOf [] []) cSort c7873 = rD + 2)
    (hok : callOk2 (σB { B := c7873, call := some ipnsortLabel } lf.S) [] [] cSort c7873
      (pB (σB { B := c7873, call := some ipnsortLabel } lf.S) (exOf [] []) cSort c7873) lf.S (limS2 cSort) [] [] = true)
    (hcov : (covL cSort (pB (σB { B := c7873, call := some ipnsortLabel } lf.S) (exOf [] []) cSort c7873)
      (cSort.dirty ++ [])).all (covered (σB { B := c7873, call := some ipnsortLabel } lf.S) (exOf [] []) cSort c7873)
        = true) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtB (k := k) S σs T pool wp tb sc m0 R c7873 (X7873 σs T sc m0 a) g st2) ∨ AtStop st2) st1 := by
  set env := cSort.envAt k g st.data with henv
  obtain ⟨⟨⟨hB, σ, ⟨hr, hx⟩, hbuf⟩, -⟩, h83, -, -, h87⟩ := id hA.p
  have hg56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  have hrs : cSort.rs[0]? = some (17, 2888 + 8) := rfl
  have hstk := h.rtPre.1
  have hw := writes_of_callOk2 hok
  obtain ⟨hx829, h171, h168, hle, h2, hpb⟩ := hx
  have hbB : BlksB σs T sc m0 env [] g σ st.data := X829.blks hx829
  obtain ⟨hr1, hkb1, hk, hgp1⟩ := runB_walk h hS8 hRO hA cSort_rs cSort_dirty hg56 hr hbB.1 hbB.2 hm hw
  have hb1 := hbB.1.keep hkb1 (fun _ h => h) hgp1
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk
  have hrsp1 := ProverAsm.Commit.X64.Keep.rsp_frag hA hrs hm hrsp
  have hpre := hRO.pre hr1 hk0 hrsp1 hSr
  have hla1 : LiveApart σ st1.data.dmem := hpre.2.2.1
  set xs := (placedCols a.layout.placements).map tri with hxs
  have hxl : xs.length = (placedCols a.layout.placements).length := by simp [hxs]
  set len := (placedCols a.layout.placements).length
  have hmem : (g 166, 24 * (g 167).toNat) ∈ LU a g 27 ++ [(g 166, 24 * (g 167).toNat)] := by simp
  have hcapP : 0 < 24 * (g 167).toNat := by omega
  have hblk0 := hpb.1.1 _ hmem hcapP
  have hblk1 : Blk σs T sc m0 (g 166, 24 * (g 167).toNat) σ st1.data := hblk0.keep hkb1 hblk0.1.1.1 hgp1
  have hel1 := pairsB_walk h hS8 hA cSort_rs cSort_dirty hg56 hx829 hpb hle
    (fun _ ⟨_, ht, _⟩ => absurd ht List.not_mem_nil) hm hw
  have hnwB : NoWrap (g 166) (24 * (g 167).toNat) := hblk1.1.1.2.2.2.1
  have hltB : (g 166).toNat + 24 * (g 167).toNat < 2 ^ 64 := (hla1.2.2 _ hblk1.1.1.1).2.2.2.2.2
  have hle24 := Nat.mul_le_mul_left 24 hle
  have hfo := fun q (hq : InRange (g 166) (24 * (g 167).toNat) q) =>
    fresh_off h hS8 (fun _ h => absurd h List.not_mem_nil) hblk1.1 hq
  have hsub : ∀ {q}, InRange (g 166) (24 * len) q → InRange (g 166) (24 * (g 167).toNat) q := fun {q} hq => by
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    exact inR _ (by have := Nat.mul_le_mul_left 24 hle; omega)
  have hregE : ∀ {r : Reg64} {v : Sym}, regIs lf r v = true → reg st1.data r = v.eval env := fun hr' =>
    hm.regs _ _ (beq_iff_eq.mp hr')
  have hrdiV : reg st1.data .rdi = g 166 := hregE hrdi
  have hrsiV : reg st1.data .rsi = g 168 := hregE hrsi
  have h21' : 21 ≤ len := by
    have := cond_of hc h21
    simp only [c21, SBool.eval, Sym.eval, CmpOp.apply, Bool.not_eq_true'] at this
    have h' : ¬ (env.vars 168).toNat < 21 := by simpa [BitVec.ult] using this
    have : ¬ (g 168).toNat < 21 := h'
    omega
  have hS0 := hstk.1
  have hfb : (Fragment.fragBase m0).toNat = (rspOf m0).toNat - 8 := Fragment.fragBase_toNat (by omega)
  have hPre : SortPre rt Sr σ TripleAt 24 21 xs st1.data := by
    refine ⟨hpre, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrdiV]
      exact hel1
    · rw [hrsiV, h168, hxl]
    · rw [hxl]; exact h21'
    · rw [hrdiV, hxl]
      omega
    · rw [hxl]
      have := Nat.mul_le_mul_left 24 hle
      have := hpb.2.2.1
      omega
    · rw [hrdiV, hxl]
      refine ⟨fun r hr => ?_, List.pairwise_singleton _ _⟩
      rw [List.mem_singleton] at hr
      subst hr
      dsimp only
      refine ⟨⟨by unfold NoWrap; omega, ?_⟩, fun i hi => ?_, ?_⟩
      · refine Fragment.apart_of_disjoint (by omega) (by omega) (by unfold NoWrap; omega) ?_ fun q h1 h2 => ?_
        · unfold NoWrap
          rw [hrsp1, Fragment.sub_toNat (by rw [hfb]; omega), hfb]
          have := hstk.2.1
          omega
        · rcases stack_cases h hSr hrsp1 h2 with h3 | h3
          · exact (hfo q (hsub h1)).1 h3
          · exact (hfo q (hsub h1)).2 h3
      · exact hla1.1 _ hblk1.1.1.1 i (by have := Nat.mul_le_mul_left 24 hle; omega)
      · exact ProverAsm.Commit.X64.Keep.GotApart.sub (hpre.2.2.2.2.1.2.1 _ hblk1.1.1.1) fun q hq => hsub hq
    · exact hm.df.trans hB.1
    · rw [hrsp1, hfb]
      have := h.2.1
      omega
  have hLUap : ∀ y ∈ LU a g 27, ∀ q, InRange (g 166) (24 * (g 167).toNat) q → ¬ InRange y.1 y.2 q :=
    fun y hy q h1 h2 => (List.pairwise_append.mp hpb.1.2).2.2 _ hy _ (List.mem_singleton_self _) q h2 h1
  have hblkIn : ∀ {q : BitVec 64}, InRange (g 166) (24 * (g 167).toNat) q →
      σs.own q ∨ Unm m0 q ∨ InRegions (sc.blocks T ++ []) q := fun {q} hq => by
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    exact hblk1.1.1.2.2.2.2 j hj
  have hxo : ExtraOff S m0 env σ := fun r hr2 b n hb => by
    rw [show env.regions = cSort.regions g from rfl, Cut.regions_get, cSort_rs,
      List.getElem?_eq_none (by show (rsB []).length ≤ r; exact hr2)] at hb
    cases hb
  have hgv := σIs_gOf hσ env
  have hall : ∀ {d2 : MachineData} j, gC (σB { B := c7873, call := some ipnsortLabel } lf.S) [] [] env d2 j = g j :=
    fun {d2} j => by
      rw [gC_gok _ _ _ _ d2 j (by simp [exOf])]
      show gOf _ env j = _
      rw [hgv]
      rfl
  refine Eventually.mono (At2.callS hA hm hpc (hsort σ xs) hPre rfl
      (σ := σB { B := c7873, call := some ipnsortLabel } lf.S) (res := []) (resM := [])
      (lim := limS2 cSort) (clim := []) (cp := [])
      (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ InRange (g 166) (24 * len) q ∨
        (st1.data.dmem.get? q).isNone)
      (H' := fun _ a => OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a ∨ Unm m0 a)
      (P' := PA R (X7873 σs T sc m0 a) σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) hok ?_)
    fun _ h2 => h2.elim (fun h2 => .inl ⟨_, atB_of h2⟩) .inr
  rintro st2 ⟨σ', ys, hpost, hlive, hno, hel2, hperm, hsorted, hdf2⟩
  rw [hrdiV, hxl] at hpost hno
  rw [hrdiV] at hel2
  have hs1 := hm.sameOutside_within hA.wf hw
  have hkl : KeepsLive σ σ' := fun b hb => by rw [hlive]; exact hb
  have hng : NoGift σ σ' st1.data := fun q hq => by
    rcases hpost.2.2.2.2.1 q hq with h1 | h1 | h1
    · exact .inl h1
    · exact .inr h1
    · exact absurd hq (hno q h1)
  obtain ⟨hR', hkb2⟩ := hRO.callG hSr hr1 hk0 hrsp1 hpost hng hkl
    (fun b hb hnb => absurd (by rw [← hlive]; exact hb) hnb)
    (fun q hq => .inr ⟨_, hblk1.1, hblk1.2, hsub hq⟩)
  have hgp2 : gPowBlocks st2.data.dmem = gPowBlocks st1.data.dmem :=
    gPow_call h hS8 hRO (fun _ h => absurd h List.not_mem_nil) hSr hr1 hrsp1 hpost
      fun q hq => .inr (.inl ⟨_, hblk1.1, hsub hq⟩)
  have hkb12 : KeepsB σs T sc m0 σ σ' st.data st2.data := hkb1.trans hkb2 fun _ h => h
  refine ⟨⟨hpost.2.2.2.1.mono fun q hq => ?_, fun q hq => ?_, fun r b nb hrb i hi hq => ?_, hpost.1.2, hpost.1.1⟩,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by rw [hpB, c7873_rs]; decide), ?_, ?_, ?_, ?_⟩
  · -- the call's writes
    rcases hq with hq | hq | hq | hq
    · exact .inr (.inl (.inl hq))
    · exact .inr (.inl (.inr (.inl hq)))
    · exact .inr (.inl (.inr (.inr (.inl hq))))
    · exact .inr (.inl (.inr (.inr (.inr hq))))
  · -- the call's footprint is outer memory or was not data memory
    rcases hq with hq | hq | hq | hq
    · exact (hRO.own hr1 hq).imp_right fun h => h.resolve_right fun ⟨_, hm, _⟩ => List.not_mem_nil hm
    · exact .inl (outB_below h hS8 (Fragment.callee_scratch hstk hSr hrsp1 hq).1)
    · rcases hblkIn (hsub hq) with h1 | h1 | h1
      · exact .inl (outB_own h hS8 h1)
      · exact .inr h1
      · exact .inl (line_outB h h1)
    · exact .inr (none_of_kept' hk0 hq)
  · -- and misses `cSort`'s regions
    rcases hq with hq | hq | hq | hq
    · exact (rsB_off h hS8 hRO hA cSort_rs rfl ⟨hB.2.1, hB.2.2.1, hg56⟩ h83 h87 hr1 hla1 hb1 hxo hrb hi).1 hq
    · exact (rsB_off h hS8 hRO hA cSort_rs rfl ⟨hB.2.1, hB.2.2.1, hg56⟩ h83 h87 hr1 hla1 hb1 hxo hrb hi).2
        (Fragment.callee_scratch hstk hSr hrsp1 hq).1
    · exact regS_notPairs h hS8 hA cSort_rs rfl ⟨hB.2.1, hB.2.2.1, hg56⟩ h83 h87 hblk1.1
        (fun q h1 h2 => hLUap (g 98, 864) (by simp [LU, LO, L1]) q h1 h2)
        (fun q h1 h2 => hLUap (g 99, 648) (by simp [LU]) q h1 h2) hrb hi (hsub hq)
    · have := hk _ (hA.wf.mapped r b nb hrb i hi)
      rw [Option.isNone_iff_eq_none.mp hq] at this
      cases this
  · intro q hq
    rw [c7873_aliases, List.append_nil] at hq
    exact aliasD_at hA (by rw [cSort_rs]; exact rsB_eq []) cSort_alookup (by rw [c7873_rs]; exact rsB_eq [])
      (fun j _ => hall j) ((hall 87).trans h87) _ q hq
  · intro q hq
    rw [c7873_bounds, List.append_nil] at hq
    exact boundsD_at (B := { c7873 with bounds := boundsD }) h hA (by rw [c7873_rs, rsB_lt _ (by decide)]; rfl)
      (by rw [c7873_rs, rsB_lt _ (by decide)]; rfl) rfl (hall 17) ((hall 87).trans h87) _ q hq
  · -- the dirty ranges
    intro q hq
    rcases hq with hq | hq
    · have hq' : InLim env (cSort.dirty ++ []) q := by
        rw [List.append_nil]
        rcases inLim_append.mp hq with hq | ⟨t, ht, hr⟩
        · rcases inLim_append.mp hq with hq | ⟨t, ht, hr⟩
          · exact hq
          · exact ⟨t, (List.mem_filter.mp ht).1, hr⟩
        · exact absurd ht List.not_mem_nil
      rcases covL_spec hA cSort_dirtyIn (gC_gok _ _ _ _ st2.data) (fun t ht => by rwa [List.append_nil] at ht)
        hcov hq' with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl (.inl h1))
      · exact .inr (.inl (.inr h1))
    · exact .inr (.inr hq.elim)
  · -- the facts after the call
    have hg2 : gC (σB { B := c7873, call := some ipnsortLabel } lf.S) [] [] env st2.data = g := funext hall
    rw [hg2]
    have hbuf' : g 26 = 0 ∨ ProverAsm.Commit.X64.Keep.FreshK σs σ' m0 (g 22, 8 * (g 26).toNat) st2.data :=
      hbuf.imp id fun hf => hf.keep (hkl _ hf.1) (hk.trans hpost.1.2)
    refine PR.move hA.p (fun j _ => rfl) (hdf2.trans hB.1.symm) ⟨hR', ?_⟩ hbuf'
    have hys : ys = (placedOrder a.layout.placements).map tri := sorted_eq_placedOrder h.carveOk hperm hsorted
    have hlenO : (placedOrder a.layout.placements).length = len := (placedOrder_perm _).length_eq
    have hblks : Blks σs T sc m0 (LU a g 27 ++ [(g 166, 24 * (g 167).toNat)]) σ' st2.data :=
      ⟨fun y hy hp => (hpb.1.1 y hy hp).keep hkb12 (hkl _ (hpb.1.1 y hy hp).1.1.1) (hgp2.trans hgp1), hpb.1.2⟩
    refine ⟨⟨hx829.1, hx829.2.1, ⟨fun y hy hp => (hx829.2.2.1 y hy hp).keep hkb12
        (hkl _ (hx829.2.2.1 y hy hp).1.1.1) (hgp2.trans hgp1), hx829.2.2.2⟩⟩, h171, by rw [hlenO]; exact h168,
      by rw [hlenO]; exact hle, hblks, ?_, hpb.2.2⟩
    rw [← hys]
    exact hel2


/-- **`c7873` on to the join** (`c907b`): the sorted pairs `placedOrder`, `.LCPI325_1` new. -/
theorem c7873_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R)
    (hw : walkOkBG c7873 tgt7873 f7873 = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB (k := k) S σs T pool wp tb sc m0 R c7873 (X7873 σs T sc m0 a) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      ∃ g, AtB (k := k) S σs T pool wp tb sc m0 R c907b (X907 σs T sc m0 a) g st2) st := by
  obtain ⟨⟨⟨hB, -⟩, -⟩, h83, -, -, -⟩ := id hA.p
  have hb : ∀ σ, X7873 σs T sc m0 a g σ st.data → BlksB σs T sc m0 (c7873.envAt k g st.data) [] g σ st.data :=
    fun σ hx => X829.blks hx.1
  refine walkStepB hp hA hw fun lf hl hf st1 hh => ?_
  obtain ⟨hm, -, hpc⟩ := hh
  unfold f7873 edgeTo atI at hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  obtain ⟨⟨hs, hσ⟩, hpB⟩ := hf
  rcases leafOkB_cases hl with ⟨i, hs', hi, -⟩ | ⟨i, e, hs', hi, he, hok, hcov⟩ | ⟨l, e, hs', -⟩
  · rw [hs] at hs'
    cases hs'
    exact absurd hi (by decide)
  · rw [hs] at hs'
    cases hs'
    cases he
    rw [hs] at hpc
    unfold σAt at hσ
    unfold pAt at hpB
    rw [hs] at hσ hpB
    simp only [tgt7873, Option.map_some, Option.getD_some] at hσ hpB
    set env := c7873.envAt k g st.data
    set g' := gOf (σB e907 lf.S) env with hg'
    have hgv := σIs_gOf hσ env
    have hlow : ∀ j, j ≠ 165 → g' j = g j := fun j hj => by
      rw [hg', hgv]
      simp only [List.lookup, show (j == 165) = false from beq_false_of_ne hj, Option.getD_none]
      rfl
    have h165 : g' 165 = addrOf ".LCPI325_1" := by rw [hg', hgv]; rfl
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    refine .done _ ⟨g', edgeB (e := e907) (X := X7873 σs T sc m0 a) (X' := X907 σs T sc m0 a)
      (xs := []) (ys := rsC) (dx := []) (ax := alC) (bx := []) h hS8 hRO c7873_rs
      c7873_dirty c7873_alookup c7873_dirtyIn c907b_rs c907b_bounds c907b_aliases hA hb hm hpc
      (fun q hq => by
        simp only [e907, List.mem_singleton] at hq
        rw [hq]
        decide) hok hcov ?_ ?_ (fun _ h => absurd h List.not_mem_nil) ?_⟩
    · rw [hpB]
      obtain ⟨⟨⟨-, σ, ⟨hr, hx⟩, -⟩, -⟩, -⟩ := id hA.p
      obtain ⟨-, hkb, -, hgp⟩ := runB_walk h hS8 hRO hA c7873_rs c7873_dirty hB.2.2.2.1 hr (hb σ hx).1
        (hb σ hx).2 hm (writes_of_edgeOk2' hok)
      have hvb := (hb σ hx).1.keep hkb (fun _ h => h) hgp
      exact fresh2_lcpi1 h hS8 c907b_rs c907b_ro c907b_born ((hlow 17 (by omega)).trans (Fragment.base17 hA))
        ((hlow 56 (by omega)).trans hB.2.2.2.1) ((hlow 83 (by omega)).trans h83) h165 (hA.kept.trans hk1)
        ⟨fun _ => by rw [hlow 98 (by omega)]; exact hvb.1 rfl, fun _ => by rw [hlow 99 (by omega)]; exact hvb.2 rfl⟩
    · intro q hq
      simp only [alC, List.mem_singleton] at hq
      subst hq
      show addrOf ".LCPI325_1" = ((c907b.regions g')[rD + 2]?.map (·.1)).getD 0 + BitVec.ofInt 64 0
      rw [Cut.regions_get, c907b_rs, show (rsB rsC)[rD + 2]? = some (165, 16) from rfl, Option.map_some,
        Option.map_some, Option.getD_some, h165]
      simp
    · intro σ _ hx hkb _ hgp
      obtain ⟨hx829, h171, h168, hle, hpb⟩ := hx
      have hel := pairsB_walk h hS8 hA c7873_rs c7873_dirty hB.2.2.2.1 hx829 hpb hle
        (fun _ ⟨_, ht, _⟩ => absurd ht List.not_mem_nil) hm (writes_of_edgeOk2' hok)
      unfold X907
      have he : ∀ j, j < 165 ∨ 165 < j → g' j = g j := fun j hj => hlow j (by omega)
      refine ⟨X829.congr (hx829.keep hkb (fun _ h => h) hgp) fun j hj => he j (by omega),
        (he 171 (by omega)).trans (h171.trans (he 40 (by omega)).symm), ?_, ?_, .inr ⟨?_, ?_, ?_⟩⟩
      · show (g' 168).toNat = _
        rw [he 168 (by omega)]
        exact h168
      · show _ ≤ (g' 167).toNat
        rw [he 167 (by omega)]
        exact hle
      · have hLU : LU a g' 27 = LU a g 27 := LU_congr_lt fun i hi => he i (by omega)
        show Blks σs T sc m0 (LU a g' 27 ++ [(g' 166, 24 * (g' 167).toNat)]) σ st1.data
        rw [hLU, he 166 (by omega), he 167 (by omega)]
        exact hpb.1.keep hkb (fun _ h => h) hgp
      · show ProverAsm.Contract.Sort.ElemsAt ProverAsm.Contract.Sort.TripleAt 24 st1.data.dmem (g' 166) _
        rw [he 166 (by omega)]
        exact hel
      · show 24 * (g' 167).toNat < 2 ^ 63 ∧
          (g' 26 = 0 ∨ (g' 166, 24 * (g' 167).toNat) ≠ (g' 22, 8 * (g' 26).toNat))
        rw [he 167 (by omega), he 166 (by omega), he 22 (by omega), he 26 (by omega)]
        exact hpb.2.2
  · rcases hs' with hs' | hs' <;> rw [hs] at hs' <;> cases hs'

end

end

end ProverAsm.Layout.X64.Build
