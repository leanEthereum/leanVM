module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FreeStep
public import ProverAsm.Heavy

/-!
# `Witness::prove` from `IN_TASK` cleared to the `AtInstance` stored (x86-64)

`seg_1153_1239`: from `c1153` (`P1153`) to `c1239` (`P1239`), or a stop (`to_vec`'s `malloc`
failing), through the cuts of `Mid.FreeCuts`:

- the folds' loop (`c1165` → `c1171` → `c1177`, back to `c1165` or out to `c1178`): each fold's
  tables and nibbles freed (`free_stepM`); `loop` by induction on the folds left (ghost `123`);
- the folds' buffer, table 0's and table 1's slots, the groups, each freed or, with capacity `0`,
  kept (`cap_step`, `c1178` to `c1203`);
- `block_weights.to_vec()`: `malloc(24 len)` (`c1203_step`, the clone ghost `88`), `memcpy`
  (`c1215_step`, the clone holding the weights, `P1222`); the stores of the `AtInstance`
  (`c1222_step`, `P1239`).

`block_weights` is not empty (`FK.bwLen`, from `P883.bws`), so the leaves for no weight are
contradictions, and so are the folds' "no tables"/"no nibbles" leaves: the run's blocks have
positive sizes.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement (SliceAt F192At)
open ProverX64V3Clmul.KeccakGkr.WitnessProve

/-! ## Conditions and blocks -/

public section

variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64}

omit [Kraken.Labels] in
theorem toNat_eq0 (v : BitVec 64) : v.toNat = 0 ↔ v = 0 :=
  ⟨fun h ↦ BitVec.eq_of_toNat_eq (by rw [h]; rfl), fun h ↦ by rw [h]; rfl⟩

omit [Kraken.Labels] in
theorem ofNat_ne0 {n : Nat} (h : n < 2 ^ 64) (hn : 0 < n) : BitVec.ofNat 64 n ≠ 0 := fun h0 ↦ by
  have := congrArg BitVec.toNat h0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
  exact absurd this (by simp; omega)

omit [Kraken.Labels] in
/-- A `Vec`'s block, its capacity not `0`. -/
theorem capBl_ne {b cap : BitVec 64} {size : Nat} (h : cap ≠ 0) :
    capBl b cap size = [(b, size * cap.toNat)] := by
  unfold capBl
  split
  · next h' => exact absurd h' h
  · rfl

/-- `x = 0` (`cmp $0`), `x` the value `v`. -/
theorem eqv_cond {env : Env} {x : Sym} {v : BitVec 64} (hx : x.eval env = v) :
    (SBool.cmp .eq .W64 x (.lit 0)).eval env = decide (v = 0) := by
  rw [eq0_cond (a := v.toNat) (by rw [hx, BitVec.ofNat_toNat, BitVec.setWidth_eq]) v.isLt,
    decide_eq_decide]
  exact toNat_eq0 v

/-- `x & x = 0` (`test`), `x` the value `v`. -/
theorem eqvA_cond {env : Env} {x : Sym} {v : BitVec 64} (hx : x.eval env = v) :
    (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval env = decide (v = 0) := by
  rw [zero_cond (a := v.toNat) (by rw [hx, BitVec.ofNat_toNat, BitVec.setWidth_eq]) v.isLt,
    decide_eq_decide]
  exact toNat_eq0 v

omit [Kraken.Labels] in
theorem base_sub1178 : ∀ b ∈ baseBlF c g, b ∈ bl1178 c g := fun _ hb ↦
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ hb)))

omit [Kraken.Labels] in
theorem segBl_baseBlF : ∀ b ∈ segBl c g, b ∈ baseBlF c g := fun _ hb ↦
  List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ hb)))

omit [Kraken.Labels] in
/-- The folds' buffer, a block of `56` bytes a group. -/
theorem capBl_buf {tns : List (BitVec 64 × BitVec 64)} {d : MachineData} (hF : FoldsH c g tns d)
    (hn : 0 < (groupsM c).length) :
    capBl (g 108) (g 107) 56 = [(g 108, 56 * (groupsM c).length)] := by
  have hlt : (groupsM c).length < 2 ^ 64 := by have := hF.buf; omega
  have hne : g 107 ≠ 0 := by rw [hF.g107]; exact ofNat_ne0 hlt hn
  rw [capBl_ne hne, hF.g107, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

omit [Kraken.Labels] in
theorem buf_mem1153 {n : Nat} (hbuf : capBl (g 108) (g 107) 56 = [(g 108, 56 * n)]) :
    (g 108, 56 * n) ∈ bl1178 c g :=
  List.mem_append_left _ (by rw [hbuf]; exact List.mem_singleton_self _)

omit [Kraken.Labels] in
theorem capBuf_sub : ∀ b ∈ capBl (g 108) (g 107) 56, b ∈ bl1178 c g := fun _ hb ↦
  List.mem_append_left _ hb

omit [Kraken.Labels] in
/-- The fold `j`'s bytes in the folds' buffer. -/
theorem fold_inBuf {j t : Nat} (hj : j < (groupsM c).length) (ht : t < 56)
    (h124 : g 124 = g 108 + BitVec.ofNat 64 (56 * j)) :
    InRange (g 108) (56 * (groupsM c).length) (g 124 + BitVec.ofNat 64 t) := by
  rw [h124, add_add_ofNat]
  exact inRange_of_lt _ (by omega)

omit [Kraken.Labels] in
/-- The folds' blocks from `j` on: fold `j`'s two, then the rest. -/
theorem foldsFrom_succ {tns : List (BitVec 64 × BitVec 64)} (hl : tns.length = (groupsM c).length)
    {j : Nat} (hj : j < (groupsM c).length) :
    foldsFrom c tns j = ((tns.getD j (0, 0)).1, 6216 * ncM c j) ::
      ((tns.getD j (0, 0)).2, 64 * (24 * ncM c j)) :: foldsFrom c tns (j + 1) := by
  have hz : j < ((groupsM c).zip tns).length := by simp [hl, hj]
  unfold foldsFrom
  rw [List.drop_eq_getElem_cons hz]
  simp [foldBl, ncM, List.getD_eq_getElem?_getD, hj, hl ▸ hj]

omit [Kraken.Labels] in
/-- No fold from `j` on, past the last. -/
theorem foldsFrom_nil {tns : List (BitVec 64 × BitVec 64)} (hl : tns.length = (groupsM c).length)
    {j : Nat} (hj : (groupsM c).length ≤ j) : foldsFrom c tns j = [] := by
  unfold foldsFrom
  rw [List.drop_eq_nil_of_le (by simp [hl]; omega)]
  rfl

end

/-! ## Steps over the entry's regions -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **A block kept** (its capacity `0`): from `A` with `PF bl` (`bl` the block then `rest`), a leaf
at `B` whose writes miss `mu`. -/
theorem skip_leaf (he : Entry c) {A B : Cut2} {bl rest : Call → (Nat → BitVec 64) → List Region}
    {pi ci sz : Nat} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A (PF bl c) g st (rtRel (RelC c))) (hA0 : A.rs[0]? = some (17, 2016))
    (hbl : bl c g = capBl (g pi) (g ci) sz ++ rest c g) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hW : writesWithin S lim0 = true) (hwm : writesWithin S limMu = true)
    (hok : edgeOkF 18 [] A B 8 S lim0 = true)
    (hcv : (A.dirty ++ lim0).all (covered [] [] A B) = true)
    (hB0 : B.rs[0]? = some (17, 2016)) (hBlen : B.rs.length ≤ 8) (hBal : B.aliases = [])
    (hBbd : B.bounds = [alignFact 0 16]) (h0 : g ci = 0)
    (hsub : ∀ b ∈ baseBlF c g, b ∈ rest c g) :
    At2 k c.m0 2008 (Out c) NoH B (PF rest c) g st' (rtRel (RelC c)) := by
  have hg : gOf [] (A.envAt k g st.data) = g := funext fun _ ↦ rfl
  have hb0 := region0 hA hA0
  have hs0 := hm.sameOutside_within hA.wf hwm
  obtain ⟨hF, hR⟩ := hA.p
  have hcap : capBl (g pi) (g ci) sz = [] := by simp [capBl, h0]
  rw [hbl, hcap, List.nil_append] at hR
  have h := edge_step (PB := PF rest c) he hA hA0 hm hpc hW hok hcv (by decide) hB0 hBlen hBal
    hBbd fun hk _ hdf ↦ by
      rw [hg]
      exact ⟨hF.keepB ((hR.agree_stack he hs0 fun p ↦ limMu_stack he hb0).of_sub hsub)
        (agree_muWalk he hb0 hs0) (hdf.trans hF.k.df), hR.write he hk hs0 fun p ↦ limMu_stack he hb0⟩
  rwa [hg] at h

/-- **A block freed** (its capacity not `0`): from `A` over the entry's regions with `PF bl`, a
leaf calling `free` on the block, to `B`. -/
theorem free_leaf (he : Entry c) (hfree : FreeSpec c.rt c.S) {A B : Cut2}
    {bl rest : Call → (Nat → BitVec 64) → List Region} {pi ci sz : Nat} {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A (PF bl c) g st (rtRel (RelC c))) (hE : OnEntry A)
    (hbl : bl c g = capBl (g pi) (g ci) sz ++ rest c g) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i))
    (hW : writesWithin S cretF = true) (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hrdi : S.reg .rdi = some (.var pi))
    (hok : callOk2 [] [] [] A B 8 S lim0 [cstk] [] = true)
    (hcv : (A.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) A B) = true)
    (hB0 : B.rs[0]? = some (17, 2016)) (hBlen : B.rs.length ≤ 8) (hBal : B.aliases = [])
    (hBbd : B.bounds = [alignFact 0 16]) (h0 : g ci ≠ 0)
    (hsub : ∀ b ∈ baseBlF c g, b ∈ rest c g) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 k c.m0 2008 (Out c) NoH B (PF rest c) g st2 (rtRel (RelC c))) st1 := by
  obtain ⟨hF, hR⟩ := hA.p
  have hcap : capBl (g pi) (g ci) sz = [(g pi, sz * (g ci).toNat)] := capBl_ne h0
  rw [hbl, hcap, List.singleton_append] at hR
  exact free_stepM he hfree hA (by rw [hE.rs]; rfl) hF.k.df hR
    (fun p hp ↦ .inl (regByte he hA hE hp)) hm hpc hW hrsp (hm.regs .rdi _ hrdi) hok hcv hB0 hBlen
    (noAlias hBal) hBbd fun d hdf hrun hag hfr ↦
      ⟨hF.keepB (fun b hb ↦ hag b (hsub b hb)) (mu_of_frame he hfr) hdf, hrun⟩

/-- **A block freed or kept**: the walk from `A` with its two leaves, the capacity `0` (to `B`) and
`free` of the block (back at `B`). -/
theorem cap_step (hp : Placed WitnessProve.code k) (he : Entry c) (hfree : FreeSpec c.rt c.S)
    {A B : Cut2} {bl rest : Call → (Nat → BitVec 64) → List Region} {pi ci sz : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A (PF bl c) g st (rtRel (RelC c))) (hE : OnEntry A) (hret : A.ret = B.i)
    (hbl : bl c g = capBl (g pi) (g ci) sz ++ rest c g) (hsub : ∀ b ∈ baseBlF c g, b ∈ rest c g)
    {cuts : List Nat} {cond : SBool} {S0 S1 : SState}
    (hw : run WitnessProve.code jt cuts A.i A.S =
      some [⟨[(cond, true)], S0, .at B.i⟩, ⟨[(cond, false)], S1, .call "free" B.i⟩])
    (hcond : cond.eval (A.envAt k g st.data) = decide (g ci = 0))
    (w0 : writesWithin S0 lim0 = true) (wm0 : writesWithin S0 limMu = true)
    (w1 : writesWithin S1 cretF = true) (r1 : S1.reg .rsp = some (.ptr 0 8))
    (d1 : S1.reg .rdi = some (.var pi))
    (hok0 : edgeOkF 18 [] A B 8 S0 lim0 = true)
    (hcv0 : (A.dirty ++ lim0).all (covered [] [] A B) = true)
    (hok1 : callOk2 [] [] [] A B 8 S1 lim0 [cstk] [] = true)
    (hcv1 : (A.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) A B) = true)
    (hB : B.rs = rs0 ∧ B.aliases = [] ∧ B.bounds = [alignFact 0 16]) :
    Eventually (step1 Host.exe) (fun st' ↦ At2 k c.m0 2008 (Out c) NoH B (PF rest c) g st' (rtRel (RelC c))) st := by
  have hA0 : A.rs[0]? = some (17, 2016) := by rw [hE.rs]; rfl
  have hB0 : B.rs[0]? = some (17, 2016) := by rw [hB.1]; rfl
  have hBl : B.rs.length ≤ 8 := by rw [hB.1, rs0_eq]; decide
  refine At2.walk hp hA hw
    ⟨trivial, congrArg (fun i ↦ (Host.addrOf (k + i)).toBitVec) hret, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h0 := hc.1
    simp only at h0
    rw [hcond] at h0
    simp only [decide_eq_true_eq] at h0
    exact skip_leaf he hA hA0 hbl hm hpc w0 wm0 hok0 hcv0 hB0 hBl hB.2.1 hB.2.2 h0 hsub
  · have h0 := hc.1
    simp only at h0
    rw [hcond] at h0
    simp only [decide_eq_false_iff_not] at h0
    exact free_leaf he hfree hA hE hbl hm hpc w1 r1 d1 hok1 hcv1 hB0 hBl hB.2.1 hB.2.2 h0 hsub

/-! ## The folds' loop -/

variable {H : (Nat → BitVec 64) → BitVec 64 → Prop} {i ret : Nat}
  {P : (Nat → BitVec 64) → MachineData → Prop}

/-- A fold's header's words, at a fold's cut. -/
theorem fold_load {g : Nat → BitVec 64} {st : MachineState}
    (_hA : At2 k c.m0 2008 (Out c) H (foldCut i ret) P g st (rtRel (RelC c))) {tns : List (BitVec 64 × BitVec 64)}
    (hF : FoldsH c g tns st.data) {j : Nat} (hj : j < (groupsM c).length)
    (h124 : g 124 = g 108 + BitVec.ofNat 64 (56 * j)) :
    (Sym.load 8 0 8).eval ((foldCut i ret).envAt k g st.data) = BitVec.ofNat 64 (ncM c j) ∧
    (Sym.load 8 8 8).eval ((foldCut i ret).envAt k g st.data) = (tns.getD j (0, 0)).1 ∧
    (Sym.load 8 24 8).eval ((foldCut i ret).envAt k g st.data) =
      BitVec.ofNat 64 (24 * ncM c j) ∧
    (Sym.load 8 32 8).eval ((foldCut i ret).envAt k g st.data) = (tns.getD j (0, 0)).2 := by
  have hb : ((foldCut i ret).envAt k g st.data).base 8 = g 124 := Env.base_eq (fold_base8 st.data)
  obtain ⟨h0, h8, h24, h32⟩ := hF.hdr j hj
  refine ⟨load_usize (by rw [hb, h124]; simp) h0, ?_, load_usize (by rw [hb, h124]) h24, ?_⟩
  · rw [load_usize (by rw [hb, h124]) h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [load_usize (by rw [hb, h124]) h32, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **Into a fold's head** (`c1165`) from a leaf of a walk from `A`: the fold `56` bytes of a block
of the run, a new region. -/
theorem enter_fold (he : Entry c) {A : Cut2} {PA : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A PA g st (rtRel (RelC c))) (hE : c1153.regions g = entryC.regions (gE c))
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + c1165.i)) {σ : List (Nat × Sym)}
    (hok : edgeOkF 18 σ A c1165 8 S lim0 = true)
    (hcv : (A.dirty ++ lim0).all (covered σ [] A c1165) = true)
    (e : ∀ i < 122, gOf σ (A.envAt k g st.data) i = g i)
    (h122 : gOf σ (A.envAt k g st.data) 122 = gOf σ (A.envAt k g st.data) 124 + BitVec.ofInt 64 32)
    {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : LeanVM.Protocol.Compile.Sponge}
    {σc : RtState} (hrun : RunAt c lines bl sp σc st'.data) {b : Region} (hb : b ∈ bl)
    (hin : ∀ t < 56, InRange b.1 b.2 (gOf σ (A.envAt k g st.data) 124 + BitVec.ofNat 64 t))
    (hnw : NoWrap (gOf σ (A.envAt k g st.data) 124) 56)
    {P' : (Nat → BitVec 64) → MachineData → Prop} (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 2008 (Out c) NoH c1165 P' (gOf σ (A.envAt k g st.data)) st' (rtRel (RelC c)) := by
  refine At2.nextF hA hm hpc hok
    (fresh_fold he (by rw [c1153_regions_congr e]; exact hE) hrun hb hin hnw)
    (foldCut_alias h122 st'.data) (fun q hq ↦ ?_) (covered_cov (fun _ _ ↦ rfl) hcv fun a h ↦ h) hP
  rw [show c1165.bounds = [alignFact 0 16] from rfl, List.mem_singleton] at hq
  subst hq
  refine align0 he ?_
  show (c1165.regions (gOf σ (A.envAt k g st.data)))[0]? = _
  rw [Cut.regions_get]
  show some (gOf σ (A.envAt k g st.data) 17, 2016) = _
  rw [e 17 (by decide), hA.fixed.base_eq]

/-- **The folds' loop's entry** (`c1153`): no fold, to `c1178`; or the first, at `c1165`. -/
theorem c1153_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1153 (P1153 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k c.m0 2008 (Out c) NoH c1178 (PF bl1178 c) g' st' (rtRel (RelC c))) ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1165 (P1165 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨hFK, tns, hF, hR⟩ := hA.p
  obtain ⟨w0, w1⟩ := ww1153
  obtain ⟨m0, m1, -⟩ := wmuF
  have hb0 := region0 hA (A := c1153) rfl
  have hlt : (groupsM c).length < 2 ^ 64 := by have := hF.buf; omega
  have hcond : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 102) (.var 102)) (.lit 0)).eval
      (c1153.envAt k g st.data) = decide ((groupsM c).length = 0) := zero_cond hF.g102 hlt
  refine At2.walk hp hA w1153 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h0 := hc.1
    simp only at h0
    rw [hcond] at h0
    simp only [decide_eq_true_eq] at h0
    rw [foldsFrom_nil hF.len (by omega), List.nil_append] at hR
    have hs0 := hm.sameOutside_within hA.wf m0
    refine .done _ (.inl ⟨_, edge_step (B := c1178) he hA rfl hm hpc w0 e1178a e1178a_cov
      (by decide) rfl (by decide) rfl rfl fun hk _ hdf ↦ ?_⟩)
    exact ⟨hFK.keepB ((hR.agree_stack he hs0 fun p ↦ limMu_stack he hb0).of_sub base_sub1178)
      (agree_muWalk he hb0 hs0) (hdf.trans hFK.k.df), hR.write he hk hs0 fun p ↦ limMu_stack he hb0⟩
  · have h0 := hc.1
    simp only at h0
    rw [hcond] at h0
    simp only [decide_eq_false_iff_not] at h0
    have hn : 0 < (groupsM c).length := Nat.pos_of_ne_zero h0
    have e : ∀ i < 122, gOf σ1165a (c1153.envAt k g st.data) i = g i := fun i hi ↦
      gOf_keep fun q hq ↦ by
        rw [σ1165_eq.1] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> (dsimp; omega)
    have e122 : gOf σ1165a (c1153.envAt k g st.data) 122 = g 108 + BitVec.ofNat 64 32 := by
      rw [σ1165_eq.1]
      show (Sym.bin .add .W64 (.var 108) (.lit 32)).eval _ = _
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rfl
    have e123 : gOf σ1165a (c1153.envAt k g st.data) 123 = g 102 := by rw [σ1165_eq.1]; rfl
    have e124 : gOf σ1165a (c1153.envAt k g st.data) 124 = g 108 := by rw [σ1165_eq.1]; rfl
    have hs0 := hm.sameOutside_within hA.wf m1
    have hR' := hR.write he (hm.kept_ro hA.wf) hs0 fun p ↦ limMu_stack he hb0
    have hag := hR.agree_stack he hs0 fun p ↦ limMu_stack he hb0
    have hbuf := capBl_buf hF hn
    have hbm : (g 108, 56 * (groupsM c).length) ∈ foldsFrom c tns 0 ++ bl1178 c g :=
      List.mem_append_right _ (buf_mem1153 hbuf)
    obtain ⟨lines, σc, hr⟩ := hR'.1
    have hbuf8 := hF.buf
    refine .done _ (.inr ⟨_, enter_fold he hA (regions_onEntry hA ⟨rfl, rfl⟩) hm hpc e1165a
      e1165a_cov e (by rw [e122, e124]; rfl) hr hbm
      (fun t ht ↦ show InRange (g 108) (56 * (groupsM c).length) _ by
        rw [e124]; exact inRange_of_lt _ (by omega))
      (by rw [e124]; unfold NoWrap; omega) ?_⟩)
    refine ⟨(hFK.keepB (hag.of_sub fun b hb ↦ List.mem_append_right _ (base_sub1178 b hb))
        (agree_muWalk he hb0 hs0) (hm.df.trans hFK.k.df)).congr fun i hi _ ↦ e i hi,
      tns, 0, (hF.keep (hag.of_sub fun b hb ↦ List.mem_append_right _ (capBuf_sub b hb))).congr e,
      hn, by rw [e124, e 108 (by decide)]; simp, by rw [e123, Nat.sub_zero]; exact hF.g102,
      by rw [bl1178_congr e]; exact hR'⟩

/-- **A fold's tables freed** (`c1165` to `c1171`). -/
theorem c1165_step (hp : Placed WitnessProve.code k) (he : Entry c) (hfree : FreeSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1165 (P1165 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ At2 k c.m0 2008 (Out c) NoH c1171 (P1171 c) g st' (rtRel (RelC c))) st := by
  obtain ⟨hFK, tns, j, hF, hj, h124, h123, hR⟩ := hA.p
  obtain ⟨hl0, hl8, -, -⟩ := fold_load hA hF hj h124
  have hnc64 := (hF.hdr j hj).1.1
  rw [foldsFrom_succ hF.len hj] at hR
  have hnc : 0 < ncM c j := by have := hR.2.1 _ List.mem_cons_self; simp only at this; omega
  have hbuf := capBl_buf hF (by omega)
  obtain ⟨-, -, wr, wd⟩ := ww1165
  obtain ⟨wc, -⟩ := wcF
  have hz : (SBool.cmp .eq .W64 (.load 8 0 8) (.lit 0)).eval (c1165.envAt k g st.data) = false :=
    (eq0_cond hl0 hnc64).trans (by simp only [decide_eq_false_iff_not]; omega)
  refine At2.walk hp hA w1165 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · have h := hc.1
    simp only at h
    rw [hz] at h
    cases h
  have hbm : (g 108, 56 * (groupsM c).length) ∈
      ((tns.getD j (0, 0)).2, 64 * (24 * ncM c j)) :: foldsFrom c tns (j + 1) ++ bl1178 c g :=
    List.mem_append_right _ (buf_mem1153 hbuf)
  refine free_stepM he hfree hA rfl hFK.k.df hR
    (fun p hp ↦ (regByte_fold he hA hp).imp id fun h ↦ ⟨_, hbm, by
      obtain ⟨t, ht, rfl⟩ := eq_add_of_inRange h
      exact fold_inBuf hj ht h124⟩) hm hpc wc wr (by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ wd]; exact hl8)
    e1171 e1171_cov rfl (by decide) (foldCut_alias (fold_alias hA)) rfl fun d hdf hrun hag hfr ↦ ?_
  exact ⟨hFK.keepB (fun b hb ↦ hag b (List.mem_append_right _ (base_sub1178 b hb)))
    (mu_of_frame he hfr) hdf, tns, j,
    hF.keep fun b hb ↦ hag b (List.mem_append_right _ (capBuf_sub b hb)), hj, h124, h123, hrun⟩

/-- **A fold's nibbles freed** (`c1171` to `c1177`). -/
theorem c1171_step (hp : Placed WitnessProve.code k) (he : Entry c) (hfree : FreeSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1171 (P1171 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ At2 k c.m0 2008 (Out c) NoH c1177 (P1177 c) g st' (rtRel (RelC c))) st := by
  obtain ⟨hFK, tns, j, hF, hj, h124, h123, hR⟩ := hA.p
  obtain ⟨-, -, hl24, hl32⟩ := fold_load hA hF hj h124
  have hnc64 := (hF.hdr j hj).2.2.1.1
  have hnc : 0 < ncM c j := by have := hR.2.1 _ List.mem_cons_self; simp only at this; omega
  have hbuf := capBl_buf hF (by omega)
  obtain ⟨-, -, wr, wd⟩ := ww1171
  obtain ⟨-, wc, -⟩ := wcF
  have hz : (SBool.cmp .eq .W64 (.load 8 24 8) (.lit 0)).eval (c1171.envAt k g st.data) = false :=
    (eq0_cond hl24 hnc64).trans (by simp only [decide_eq_false_iff_not]; omega)
  refine At2.walk hp hA w1171 ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · have h := hc.2.1
    simp only at h
    rw [hz] at h
    cases h
  · have h := hc.2.1
    simp only at h
    rw [hz] at h
    cases h
  have hbm : (g 108, 56 * (groupsM c).length) ∈ foldsFrom c tns (j + 1) ++ bl1178 c g :=
    List.mem_append_right _ (buf_mem1153 hbuf)
  refine free_stepM he hfree hA rfl hFK.k.df hR
    (fun p hp ↦ (regByte_fold he hA hp).imp id fun h ↦ ⟨_, hbm, by
      obtain ⟨t, ht, rfl⟩ := eq_add_of_inRange h
      exact fold_inBuf hj ht h124⟩) hm hpc wc wr (by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ wd]; exact hl32)
    e1177 e1177_cov rfl (by decide) (foldCut_alias (fold_alias hA)) rfl fun d hdf hrun hag hfr ↦ ?_
  exact ⟨hFK.keepB (fun b hb ↦ hag b (List.mem_append_right _ (base_sub1178 b hb)))
    (mu_of_frame he hfr) hdf, tns, j,
    hF.keep fun b hb ↦ hag b (List.mem_append_right _ (capBuf_sub b hb)), hj, h124, h123, hrun⟩

/-- **The next fold or out** (`c1177`): the last fold, to `c1178`; else the next fold's head
(`c1165`), one fold fewer left (ghost `123`). -/
theorem c1177_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1177 (P1177 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k c.m0 2008 (Out c) NoH c1178 (PF bl1178 c) g' st' (rtRel (RelC c))) ∨
      ∃ g', (g' 123).toNat + 1 = (g 123).toNat ∧
        At2 k c.m0 2008 (Out c) NoH c1165 (P1165 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨hFK, tns, j, hF, hj, h124, h123, hR⟩ := hA.p
  have hbuf8 := hF.buf
  have hlt : (groupsM c).length < 2 ^ 64 := by omega
  have h123' : (Sym.var 123).eval (c1177.envAt k g st.data) =
      BitVec.ofNat 64 ((groupsM c).length - j - 1 + 1) := by
    show g 123 = _
    rw [h123]
    congr 1
    omega
  have hsub := sub1_eval h123'
  have hcond := eq0_cond hsub (by omega)
  have hb0 := region0 hA (A := c1177) rfl
  obtain ⟨-, -, m1177, -⟩ := wmuF
  refine At2.walk hp hA w1177 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h0 := hc.1
    simp only at h0
    rw [hcond] at h0
    simp only [decide_eq_true_eq] at h0
    rw [foldsFrom_nil hF.len (by omega), List.nil_append] at hR
    have hs0 := hm.sameOutside_within hA.wf m1177
    refine .done _ (.inl ⟨_, edge_step (B := c1178) he hA rfl hm hpc ww1177 e1178c e1178c_cov
      (by decide) rfl (by decide) rfl rfl fun hk _ hdf ↦ ?_⟩)
    exact ⟨hFK.keepB ((hR.agree_stack he hs0 fun p ↦ limMu_stack he hb0).of_sub base_sub1178)
      (agree_muWalk he hb0 hs0) (hdf.trans hFK.k.df), hR.write he hk hs0 fun p ↦ limMu_stack he hb0⟩
  · have h0 := hc.1
    simp only at h0
    rw [hcond] at h0
    simp only [decide_eq_false_iff_not] at h0
    have hj1 : j + 1 < (groupsM c).length := by omega
    have e : ∀ i < 122, gOf σ1165c (c1177.envAt k g st.data) i = g i := fun i hi ↦
      gOf_keep fun q hq ↦ by
        rw [σ1165_eq.2] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> (dsimp; omega)
    have e122 : gOf σ1165c (c1177.envAt k g st.data) 122 = BitVec.ofNat 64 56 + g 122 := by
      rw [σ1165_eq.2]
      show (Sym.bin .add .W64 (.lit 56) (.var 122)).eval _ = _
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rfl
    have e124 : gOf σ1165c (c1177.envAt k g st.data) 124 = BitVec.ofNat 64 56 + g 124 := by
      rw [σ1165_eq.2]
      show (Sym.bin .add .W64 (.lit 56) (.var 124)).eval _ = _
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rfl
    have e123 : gOf σ1165c (c1177.envAt k g st.data) 123 =
        BitVec.ofNat 64 ((groupsM c).length - j - 1) := by
      rw [σ1165_eq.2]; exact hsub
    have h124' : gOf σ1165c (c1177.envAt k g st.data) 124 =
        g 108 + BitVec.ofNat 64 (56 * (j + 1)) := by
      rw [e124, h124, BitVec.add_comm (BitVec.ofNat 64 56), BitVec.add_assoc, ← BitVec.ofNat_add,
        Nat.mul_succ]
    have hs0 := hm.sameOutside_within hA.wf m1177
    have hR' := hR.write he (hm.kept_ro hA.wf) hs0 fun p ↦ limMu_stack he hb0
    have hag := hR.agree_stack he hs0 fun p ↦ limMu_stack he hb0
    have hbuf := capBl_buf hF (by omega)
    have hbm : (g 108, 56 * (groupsM c).length) ∈ foldsFrom c tns (j + 1) ++ bl1178 c g :=
      List.mem_append_right _ (buf_mem1153 hbuf)
    obtain ⟨lines, σc, hr⟩ := hR'.1
    have hoff : (g 108 + BitVec.ofNat 64 (56 * (j + 1))).toNat = (g 108).toNat + 56 * (j + 1) :=
      toNat_add_ofNat _ _ (by omega)
    refine .done _ (.inr ⟨_, ?_, enter_fold he hA (regions_fold hA) hm hpc e1165c e1165c_cov e
      (by rw [e122, e124, fold_alias hA, BitVec.add_assoc]) hr hbm
      (fun t ht ↦ show InRange (g 108) (56 * (groupsM c).length) _ by
        rw [h124', add_add_ofNat]; exact inRange_of_lt _ (by omega))
      (by unfold NoWrap; rw [h124', hoff]; omega) ?_⟩)
    · rw [e123, h123, toNat_ofNat_lt (a := (groupsM c).length - j - 1) (by omega),
        toNat_ofNat_lt (a := (groupsM c).length - j) (by omega)]
      omega
    refine ⟨(hFK.keepB (hag.of_sub fun b hb ↦ List.mem_append_right _ (base_sub1178 b hb))
        (agree_muWalk he hb0 hs0) (hm.df.trans hFK.k.df)).congr fun i hi _ ↦ e i hi,
      tns, j + 1, (hF.keep (hag.of_sub fun b hb ↦ List.mem_append_right _ (capBuf_sub b hb))).congr e,
      hj1, by rw [e 108 (by decide)]; exact h124', by rw [e123, Nat.sub_sub],
      by rw [bl1178_congr e]; exact hR'⟩

/-- One round of the loop: a fold freed, then out or the next fold. -/
theorem fold_round (hp : Placed WitnessProve.code k) (he : Entry c) (hfree : FreeSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1165 (P1165 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k c.m0 2008 (Out c) NoH c1178 (PF bl1178 c) g' st' (rtRel (RelC c))) ∨
      ∃ g', (g' 123).toNat + 1 = (g 123).toNat ∧
        At2 k c.m0 2008 (Out c) NoH c1165 (P1165 c) g' st' (rtRel (RelC c))) st :=
  (c1165_step hp he hfree hA).bind fun _ h1 ↦ (c1171_step hp he hfree h1).bind fun _ h2 ↦
    c1177_step hp he h2

/-- **The folds' loop**, by induction on the folds left (ghost `123`): out at `c1178`. -/
theorem fold_loop (hp : Placed WitnessProve.code k) (he : Entry c) (hfree : FreeSpec c.rt c.S) :
    ∀ n : Nat, ∀ {g : Nat → BitVec 64} {st : MachineState}, (g 123).toNat ≤ n →
      At2 k c.m0 2008 (Out c) NoH c1165 (P1165 c) g st (rtRel (RelC c)) →
      Eventually (step1 Host.exe) (fun st' ↦
        ∃ g', At2 k c.m0 2008 (Out c) NoH c1178 (PF bl1178 c) g' st' (rtRel (RelC c))) st := by
  intro n
  induction n with
  | zero =>
    intro g st hn hA
    refine (fold_round hp he hfree hA).bind fun _ h ↦ ?_
    rcases h with h | ⟨g', hg', -⟩
    · exact .done _ h
    · omega
  | succ n ih =>
    intro g st hn hA
    refine (fold_round hp he hfree hA).bind fun _ h ↦ ?_
    rcases h with h | ⟨g', hg', h⟩
    · exact .done _ h
    · exact ih (by omega) h

/-- **The folds freed** (`c1153` to `c1178`). -/
theorem folds_freed (hp : Placed WitnessProve.code k) (he : Entry c) (hfree : FreeSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1153 (P1153 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1178 (PF bl1178 c) g' st' (rtRel (RelC c))) st :=
  (c1153_step hp he hA).bind fun _ h ↦ h.elim (fun h ↦ .done _ h) fun ⟨_, h⟩ ↦
    fold_loop hp he hfree _ le_rfl h

/-! ## The buffers -/

/-- **The folds' buffer, table 0's and table 1's slots and the groups**, each freed or kept
(`c1178` to `c1203`). -/
theorem bufs_freed (hp : Placed WitnessProve.code k) (he : Entry c) (hfree : FreeSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1178 (PF bl1178 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      At2 k c.m0 2008 (Out c) NoH c1203 (PF baseBlF c) g st' (rtRel (RelC c))) st := by
  obtain ⟨-, -, -, m78, m84, m91, m97, -⟩ := wmuF
  obtain ⟨-, -, c78, c84, c91, c97⟩ := wcF
  obtain ⟨w78, -, r78, d78⟩ := ww1178
  obtain ⟨w84, -, r84, d84⟩ := ww1184
  obtain ⟨w91, -, r91, d91⟩ := ww1191
  obtain ⟨w97, -, r97, d97⟩ := ww1197
  refine (cap_step (B := c1184) (rest := bl1184) (pi := 108) (ci := 107) (sz := 56) hp he hfree hA ⟨rfl, rfl⟩ rfl rfl
    (fun _ hb ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hb)))
    w1178 (eqv_cond rfl) w78 m78 c78 r78 d78 e1184a e1184a_cov e1184b e1184b_cov ⟨rfl, rfl, rfl⟩).bind
    fun _ h ↦ ?_
  refine (cap_step (B := c1191) (rest := bl1191) (pi := 103) (ci := 104) (sz := 8) hp he hfree h ⟨rfl, rfl⟩ rfl rfl
    (fun _ hb ↦ List.mem_append_right _ (List.mem_append_right _ hb))
    w1184 (eqv_cond rfl) w84 m84 c84 r84 d84 e1191a e1191a_cov e1191b e1191b_cov ⟨rfl, rfl, rfl⟩).bind
    fun _ h ↦ ?_
  refine (cap_step (B := c1197) (rest := bl1197) (pi := 105) (ci := 106) (sz := 8) hp he hfree h ⟨rfl, rfl⟩ rfl rfl
    (fun _ hb ↦ List.mem_append_right _ hb)
    w1191 (eqvA_cond rfl) w91 m91 c91 r91 d91 e1197a e1197a_cov e1197b e1197b_cov ⟨rfl, rfl, rfl⟩).bind
    fun _ h ↦ ?_
  exact cap_step (B := c1203) (rest := baseBlF) (pi := 101) (ci := 100) (sz := 24) hp he hfree h ⟨rfl, rfl⟩ rfl rfl (fun _ hb ↦ hb)
    w1197 (eqv_cond rfl) w97 m97 c97 r97 d97 e1203a e1203a_cov e1203b e1203b_cov ⟨rfl, rfl, rfl⟩

/-! ## `block_weights.to_vec()` and the `AtInstance` -/

/-- **`to_vec`'s `malloc(24 len)`** (`c1203` to `c1215`): `block_weights` is not empty. -/
theorem c1203_step (hp : Placed WitnessProve.code k) (he : Entry c) (hmal : MallocSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1203 (PF baseBlF c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1215 (P1215 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨hF, hR⟩ := hA.p
  obtain ⟨wW, wr, wd⟩ := ww1203
  obtain ⟨-, -, -, -, -, -, -, m03, -⟩ := wmuF
  have hn0 := hF.bwLen.2
  have hnb : 24 * c.output.blockWeights.size < 2 ^ 64 := by
    have := hF.bw.2.2.1
    have := hF.bw.1
    simp only [Array.length_toList] at *
    omega
  refine At2.walk hp hA w1203 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · have h0 := hc.1
    simp only at h0
    rw [zero_cond (env := c1203.envAt k g st.data) (x := .var 55) hF.bwLen.1 (by omega)] at h0
    simp only [decide_eq_true_eq] at h0
    omega
  let env := c1203.envAt k g st.data
  have hb0 := region0 hA (A := c1203) rfl
  have hrdi : (reg st1.data .rdi).toNat = 24 * c.output.blockWeights.size := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ wd,
      times24_eval (env := c1203.envAt k g st.data) (x := .var 55) hF.bwLen.1, toNat_ofNat_lt hnb]
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ wr]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    exact sub_add_8 _
  have hs1 := hm.sameOutside_within hA.wf m03
  refine (malloc_step (B := c1215) he hmal hA rfl ⟨rfl, rfl⟩ (hF.k.pv hR) segBl_baseBlF hm hpc
    wW wr e1215 e1215_cov rfl (by decide) rfl rfl (by decide) (by rw [hrdi]; omega)
    fun d hdf hagB hagS hres ↦ ?_).mono fun _ h ↦ ⟨_, h⟩
  rw [hrdi] at hres
  have e : KeepG g (gC [] [(.rax, 88)] [] env d) := fun i _ h' ↦
    gC_keep (fun _ h ↦ by cases h) (fun q hq ↦ by
      simp only [List.mem_singleton] at hq; subst hq; dsimp; omega) fun _ h ↦ by cases h
  refine ⟨(hF.keepB (fun b hb i hi ↦ hagB b hb i hi)
    ((agree_muWalk he hb0 hs1).trans (mu_call he hr1 hagS)) hdf).congr e, fun hne ↦ ?_⟩
  rcases hres with ⟨h0, -⟩ | ⟨-, hal, hpv⟩
  · exact absurd h0 hne
  · refine ⟨hal, ?_⟩
    rw [baseBlF_congr e]
    exact hpv.midRun

/-- **`to_vec`'s `memcpy`** (`c1215` to `c1222`): a null clone stops; else the clone holds
`block_weights`. -/
theorem c1215_step (hp : Placed WitnessProve.code k) (he : Entry c) (hmc : MemcpySpec c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1215 (P1215 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1222 (P1222 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨hF, hres⟩ := hA.p
  obtain ⟨wW, wr, wd, ws, wx, wr0⟩ := ww1215
  obtain ⟨-, -, -, -, -, -, -, -, m15, -⟩ := wmuF
  refine At2.walk hp hA w1215 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm wr0 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hne : g 88 ≠ 0 := by
    have h0 := hc.1
    simp only at h0
    rw [eqvA_cond rfl] at h0
    simp only [decide_eq_false_iff_not] at h0
    exact h0
  obtain ⟨hal, hR⟩ := hres hne
  let env := c1215.envAt k g st.data
  have hb0 := region0 hA (A := c1215) rfl
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ wr]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    exact sub_add_8 _
  have hwsl := hF.bw
  have hn0 := hF.bwLen.2
  have hlen : c.output.blockWeights.toList.length = c.output.blockWeights.size :=
    Array.length_toList
  have hwn : 24 * c.output.blockWeights.size < 2 ^ 64 := by
    have := hwsl.2.2.1; have := hwsl.1; rw [hlen] at *; omega
  have hsg : ∀ b ∈ segBl c g, b ∈ cloneBl c g :: baseBlF c g := fun b hb ↦
    List.mem_cons_of_mem _ (segBl_baseBlF b hb)
  have hV := hF.k.pv hR
  have hs1 := hm.sameOutside_within hA.wf wW
  have hV1 := hV.write he hsg (hm.kept_ro hA.wf) hs1 (fun p hp ↦ lim0_stack he hb0 hp) hm.df
  obtain ⟨lines, σc, hrun1⟩ := hV1.pk.run
  have rdi : reg st1.data .rdi = g 88 := hm.regs .rdi _ wd
  have rsi : reg st1.data .rsi = g 54 := hm.regs .rsi _ ws
  have hn : (reg st1.data .rdx).toNat = 24 * c.output.blockWeights.size := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ wx,
      times24_eval (env := c1215.envAt k g st.data) (x := .var 55) hF.bwLen.1, toNat_ofNat_lt hwn]
  have hbl : cloneBl c g ∈ cloneBl c g :: baseBlF c g := List.mem_cons_self
  have hnwB : (g 88).toNat + 24 * c.output.blockWeights.size ≤ 2 ^ 64 := hrun1.blockNw hbl
  have hdst : ∀ p, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat p →
      InRange (g 88) (24 * c.output.blockWeights.size) p := fun p hp ↦ by
    rw [rdi, hn] at hp; exact hp
  -- the weights' bytes: read bytes
  have hsrc : ∀ i < 24 * c.output.blockWeights.size,
      (st1.data.dmem.get? (g 54 + BitVec.ofNat 64 i)).isSome ∧
        (∀ b ∈ cloneBl c g :: baseBlF c g, ¬InRange b.1 b.2 (g 54 + BitVec.ofNat 64 i)) ∧
        st1.data.dmem.get? (g 54 + BitVec.ofNat 64 i) =
          c.m0.dmem.get? (g 54 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hb := sliceE_byte hwsl (i := i) (by rw [hlen]; exact hi)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hb
    obtain ⟨h1, h2⟩ := hrun1.rdByte he hb.2 hb.1
    exact ⟨h1, h2, hrun1.rd_get he hb.2 hb.1⟩
  have hs0 := hm.sameOutside_within hA.wf m15
  have hagW := hR.agree_stack he hs0 fun p ↦ limMu_stack he hb0
  refine (memcpy_step (B := c1222) he hmc hA rfl hV hsg hm hpc wW wr
      (List.mem_singleton_self _) (fun p hp ↦ .inl (regByte he hA ⟨rfl, rfl⟩ hp)) e1222 e1222_cov
      rfl (by decide) rfl rfl ?_
      (fun p hp ↦ .inr ⟨⟨_, hbl, hdst p hp⟩,
        fun b hb ↦ hrun1.headApart hV1.pk.disj (segBl_baseBlF b hb) (hdst p hp),
        fun ⟨_, hv, _⟩ ↦ absurd hv List.not_mem_nil⟩)
      (fun d hVd hcopy hsame ↦ ?_)).mono fun _ h ↦ .inr ⟨_, h⟩
  · -- the precondition
    refine memcpyPre_mk (hrun1.rtPre he hr1).1 (fun i hi ↦ ?_) (fun i hi ↦ ?_) ?_ ?_
      (by rw [hn]; omega) (fun i hi hin ↦ ?_) (fun i hi hin ↦ ?_)
    · exact (hrun1.block_off hbl (hdst _ (inRange_of_lt _ hi))).2
    · rw [rsi]; rw [hn] at hi; exact (hsrc i hi).1
    · rw [rdi, hn]; unfold NoWrap; omega
    · rw [rsi, hn]
      have := hwsl.2.2.1
      rw [hlen] at this
      unfold NoWrap
      omega
    · rw [rsi] at hin; rw [hn] at hi
      exact (hsrc i hi).2.1 _ hbl (hdst _ hin)
    · exact hrun1.stackByte he (retByte he hr1 hi) _ hbl (hdst _ hin)
  -- `P1222`: `FK` across the leaf and the copy; the clone holds the weights
  have hag1 : AgreeBl (baseBlF c g) st1.data.dmem d.dmem := fun b hb i hi ↦ by
    have hin := inRange_of_lt b.1 hi
    refine hsame _ fun hx ↦ hx.elim (fun hd ↦ ?_) fun hs ↦ ?_
    · exact hrun1.headApart hV1.pk.disj hb (hdst _ hd) hin
    · exact he.block_not_stack hrun1 (List.mem_cons_of_mem _ hb) hin (he.scratch_call hr1 hs)
  have hmu1 := mu_call he hr1 (d2 := d) fun p hp hns ↦ hsame p fun hx ↦ hx.elim
    (fun hd ↦ he.block_not_stack hrun1 hbl (hdst p hd) hp) hns
  refine ⟨hF.keepB (fun b hb ↦ (hagW b (List.mem_cons_of_mem _ hb)).trans (hag1 b hb))
      ((agree_muWalk he hb0 hs0).trans hmu1) hVd.pk.df, hne, hVd.midRun,
    fun h ↦ hne ((toNat_eq0 _).mp h), hal, elemsE_copy hwsl.2.2 (by rw [hlen]; omega)
      fun i hi ↦ ?_⟩
  rw [hlen] at hi
  have := hcopy i (by rw [hn]; exact hi)
  rw [rdi, rsi, (hsrc i hi).2.2] at this
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact this

/-- **The `AtInstance` stored** (`c1222` to `c1239`): `P1239`. -/
theorem c1222_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1222 (P1222 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1239 (P1239 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨hF, hne, hR, hbw⟩ := hA.p
  obtain ⟨-, -, -, -, -, -, -, -, -, m22⟩ := wmuF
  refine At2.walk hp hA w1222 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hb0 := region0 hA (A := c1222) rfl
  have hs0 := hm.sameOutside_within hA.wf m22
  refine .done _ ⟨_, edge_step (B := c1239) he hA rfl hm hpc ww1222 e1239 e1239_cov (by decide) rfl
    (by decide) rfl rfl fun hk _ hdf ↦ ?_⟩
  have e : KeepG g (gOf σ1239 (c1222.envAt k g st.data)) := fun i _ h' ↦ gOf_keep fun q hq ↦ by
    simp only [σ1239, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (dsimp; omega)
  have hag := hR.agree_stack he hs0 fun p ↦ limMu_stack he hb0
  have hF0 := hF.keepB (hag.of_sub fun b hb ↦ List.mem_cons_of_mem _ hb)
    (agree_muWalk he hb0 hs0) (hdf.trans hF.k.df)
  have hFd := hF0.congr e
  have hR' := hR.write he hk hs0 fun p ↦ limMu_stack he hb0
  have hbw' : SliceAt 24 8 (F192At fun _ ↦ True) st'.data.dmem (g 88).toNat
      c.output.blockWeights.toList :=
    sliceE_keep hbw (by
      rw [toNat_ofNat_eq, Array.length_toList]
      exact hag _ List.mem_cons_self)
  have hnb : c.output.blockWeights.size < 2 ^ 64 := by
    have := hbw.2.2.1; rw [Array.length_toList] at this; omega
  have h55 : g 55 ≠ 0 := by rw [hF.bwLen.1]; exact ofNat_ne0 hnb hF.bwLen.2
  have hcl : capBl (g 88) (g 55) 24 = [cloneBl c g] := by
    rw [capBl_ne h55, cloneBl, hF.bwLen.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnb]
  have hb : blk1239 c (gOf σ1239 (c1222.envAt k g st.data)) =
      baseBlF c (gOf σ1239 (c1222.envAt k g st.data)) ++ [cloneBl c g] := by
    show baseBlF c (gOf σ1239 (c1222.envAt k g st.data)) ++ capBl (g 88) (g 55) 24 = _
    rw [hcl]
  refine ⟨hFd.k, ⟨hFd.sums, ⟨hFd.sumsLen.1, hFd.sumsLen.2.1, ?_⟩, hF0.cw, hF0.cwLen, hbw',
    ⟨hF0.bwLen.1, rfl⟩, hFd.sumsAl⟩, hFd.tls, ?_⟩
  · obtain ⟨-, h83, h81, h58⟩ := hFd.sumsLen
    simp only [h81, h83, toNat_ofNat_lt (a := nM c) (by omega), le_refl]
  · rw [hb, baseBlF_congr e]
    exact MidRun.perm1 hR' (List.perm_append_singleton _ _).symm

/-! ## The segment -/

/-- **From `IN_TASK` cleared to the `AtInstance` stored** (`c1153` to `c1239`), or a stop (`to_vec`'s
`malloc` failing). -/
theorem seg_1153_1239 (hp : Placed WitnessProve.code k) (he : Entry c) (hfree : FreeSpec c.rt c.S)
    (hmal : MallocSpec c.rt c.S) (hmc : MemcpySpec c.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1153 (P1153 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1239 (P1239 c) g' st' (rtRel (RelC c))) st :=
  (folds_freed hp he hfree hA).bind fun _ ⟨_, h⟩ ↦ (bufs_freed hp he hfree h).bind fun _ h ↦
    (c1203_step hp he hmal h).bind fun _ ⟨_, h⟩ ↦ (c1215_step hp he hmc h).bind fun _ h ↦
      h.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, h⟩ ↦ (c1222_step hp he h).mono fun _ h ↦ .inr h

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.seg_1153_1239
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.fold_loop
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.c1222_step
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.P883.bwPos

end ProverX64V3Clmul.KeccakGkr.Prove
