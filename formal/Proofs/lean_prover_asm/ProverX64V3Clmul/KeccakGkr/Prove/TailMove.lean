module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailLoopExit
public import ProverX64V3Clmul.KeccakGkr.Prove.TailOpenStep
public meta import ProverX64V3Clmul.KeccakGkr.Prove.WalksLoop
-- The walks' states, which `decide +kernel` unfolds.
import all ProverX64V3Clmul.KeccakGkr.Prove.WalksLoop

/-!
# `Witness::prove`'s moves before `open` (x86-64)

After the scratch's drops (`c2020`) the code moves `eq`'s `Vec` (code offset `496` to `192`) and
the `AtInstance` (`344` to `576`) and sets the span's tag, reaching `c2032` with `open`'s stack
arguments' region born: `move_step`, from `LoopX` with no block left to `P2032`.

`movedOk`: the walk wrote, from region `0`'s byte `od`, the `n` bytes the cut knew from `os`, which
`moved_of_ok` turns into the bytes' equality.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (VecEAt at')

@[expose] public section

/-- The walk's writes `ws` give region `0`'s `n` bytes from `od` the cut's known words' bytes from
`os`. -/
def movedOk (ws known : List Write) (od os n : Nat) : Bool :=
  (List.range n).all fun i ↦ match findWrite 0 (od + i) ws with
    | some (v, t) => known.any fun w ↦ w.r == 0 && Nat.ble w.off (os + i) &&
        Nat.blt (os + i) (w.off + w.n) && w.v == v && os + i - w.off == t
    | none => false

/-- The ranges the moves write: the `AtInstance`'s and `eq`'s new places, the span's fields. -/
def limMove : List (Nat × Nat × Nat) := [(0, 592, 664), (0, 208, 232), (0, 136, 144), (0, 104, 112)]

end

public section

theorem mv_eq : movedOk w2020.S0.mem c2020.S.known 208 512 24 = true := by heavy_decide
theorem mv_ai : movedOk w2020.S0.mem c2020.S.known 592 360 72 = true := by heavy_decide
theorem ww2020 : writesWithin w2020.S0 limMove = true := by heavy_decide

variable [Host] {k : Nat} {c : Call}
  {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
    LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}

/-- **The moved bytes**: those the walk wrote are the ones the cut knew. -/
theorem moved_of_ok {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH A P g st (rtRel (RelC c)))
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hb0 : (A.envAt k g st.data).regions[0]? = some (c.base, 2016)) {od os n : Nat}
    (hod : od + n ≤ 2016) (hok : movedOk S.mem A.S.known od os n = true) :
    ∀ i < n, st1.data.dmem.get? (fa c od + BitVec.ofNat 64 i) =
      st.data.dmem.get? (fa c os + BitVec.ofNat 64 i) := by
  intro i hi
  have h := List.all_eq_true.mp hok i (List.mem_range.mpr hi)
  rw [add_add_ofNat, hm.mem 0 c.base 2016 hb0 (od + i) (by omega)]
  unfold memByte
  split at h
  · rename_i v t hf
    rw [hf]
    obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.blt_eq] at hc
    obtain ⟨⟨⟨⟨hr, hlo⟩, hhi⟩, hv⟩, ht⟩ := hc
    have hk := hA.m.known w hw (os + i - w.off) (by omega)
    rw [hr, Env.base_eq hb0, show w.off + (os + i - w.off) = os + i by omega, hv, ht] at hk
    rw [add_add_ofNat]
    exact hk.symm
  · exact absurd h (by simp)

omit [Host] in
/-- **`open`'s moved arguments in their new places** (`eq` at `e'`, the `AtInstance` at `i'`), their
headers' bytes moved and their blocks kept. -/
theorem movedAt_reloc [Kraken.Labels] {a : OpenMoved} {e i e' i' : Nat} {d d' : DataMem}
    (h : MovedAt c a e i d)
    (he : ∀ j < 24, d'.get? (fa c e' + BitVec.ofNat 64 j) = d.get? (fa c e + BitVec.ofNat 64 j))
    (hi : ∀ j < 72, d'.get? (fa c i' + BitVec.ofNat 64 j) = d.get? (fa c i + BitVec.ofNat 64 j))
    (hbl : ∀ p, InRegions a.taken p → d'.get? p = d.get? p) : MovedAt c a e' i' d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  have hfa : ∀ o j, fa c o + BitVec.ofNat 64 j = fa c (o + j) := fun o j ↦ add_add_ofNat _ _ _
  have h8' : ∀ o, fa c o + 8#64 = fa c (o + 8) := fun o ↦ hfa o 8
  have hT : ∀ x, x ∈ a.taken → ∀ p, InRange x.1 x.2 p → d'.get? p = d.get? p :=
    fun x hx p hp ↦ hbl p ⟨x, hx, hp⟩
  have hblk : ∀ x ∈ a.taken, ∀ (o n : Nat), ∀ p, InRange x.1 x.2 p →
      (InRange (fa c o) n p ∨ InRegions [x] p) ∧ d'.get? p = d.get? p :=
    fun x hx o n p hp ↦ ⟨.inr ⟨x, List.mem_singleton_self _, hp⟩, hT x hx p hp⟩
  have mT : ∀ x, x = vecBlock a.eb ∨ x = pairBlock a.sb ∨ x = vecBlock a.cb ∨ x = vecBlock a.bb →
      x ∈ a.taken := fun x hx ↦ by simp only [OpenMoved.taken, List.mem_cons]; tauto
  have hw : ∀ o o' n k v, k + 8 ≤ n →
      (∀ j < n, d'.get? (fa c o' + BitVec.ofNat 64 j) = d.get? (fa c o + BitVec.ofNat 64 j)) →
      WordAt d (fa c (o + k)) 8 v → WordAt d' (fa c (o' + k)) 8 v := fun o o' n k v hk hm h ↦
    wordAt_shift h fun j hj ↦ by
      rw [hfa, hfa, Nat.add_assoc, Nat.add_assoc, ← hfa o', ← hfa o]; exact hm _ (by omega)
  have hhd : ∀ o o' n k, k + 24 ≤ n →
      (∀ j < n, d'.get? (fa c o' + BitVec.ofNat 64 j) = d.get? (fa c o + BitVec.ofNat 64 j)) →
      ∀ x, ∀ j < 24, (InRange (fa c o') n (fa c (o' + k) + BitVec.ofNat 64 j) ∨
        InRegions [x] (fa c (o' + k) + BitVec.ofNat 64 j)) ∧
        d'.get? (fa c (o' + k) + BitVec.ofNat 64 j) = d.get? (fa c (o + k) + BitVec.ofNat 64 j) :=
    fun o o' n k hk hm x j hj ↦ by
      rw [hfa, hfa, Nat.add_assoc, Nat.add_assoc, ← hfa o', ← hfa o]
      exact ⟨.inl (inRange_of_lt _ (by omega)), hm _ (by omega)⟩
  have q1 := hhd e e' 24 0 (by norm_num) he (vecBlock a.eb)
  have q2 := hhd i i' 72 0 (by norm_num) hi (pairBlock a.sb)
  simp only [Nat.add_zero] at q1 q2
  have v1 := vecEAt_reloc (b := a.eb) h1 h2 (by rw [h8']; exact h3) q1
    (hblk _ (mT _ (.inl rfl)) e' 24)
  have v2 := pairVecEAt_reloc (b := a.sb) h4 h5 (by rw [h8']; exact h6) q2
    (hblk _ (mT _ (.inr (.inl rfl))) i' 72)
  have v3 := vecEAt_reloc (b := a.cb) h7 h8 (by rw [h8', Nat.add_assoc]; exact h9)
    (hhd i i' 72 24 (by norm_num) hi (vecBlock a.cb)) (hblk _ (mT _ (.inr (.inr (.inl rfl)))) i' 72)
  have v4 := vecEAt_reloc (b := a.bb) h10 h11 (by rw [h8', Nat.add_assoc]; exact h12)
    (hhd i i' 72 48 (by norm_num) hi (vecBlock a.bb)) (hblk _ (mT _ (.inr (.inr (.inr rfl)))) i' 72)
  have w1 := hw e e' 24 0 _ (by norm_num) he h2
  have w3 := hw i i' 72 0 _ (by norm_num) hi h5
  simp only [Nat.add_zero] at w1 w3
  exact ⟨v1, w1, hw e e' 24 8 _ (by norm_num) he h3, v2, w3, hw i i' 72 8 _ (by norm_num) hi h6,
    v3, hw i i' 72 24 _ (by norm_num) hi h8, hw i i' 72 32 _ (by norm_num) hi h9,
    v4, hw i i' 72 48 _ (by norm_num) hi h11, hw i i' 72 56 _ (by norm_num) hi h12⟩

/-- `c2032`'s regions but the stack arguments' are `c2020`'s, the ghosts `σopen` changes only `75`. -/
theorem c2032_regions_lt {g : Nat → BitVec 64} {env : Env} (hg : env.vars = g) {r : Nat}
    (hr : r < 8) : (c2032.regions (gOf σopen env))[r]? = (c2020.regions g)[r]? := by
  subst hg
  rw [Cut.regions_get, Cut.regions_get]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **The moves before `open`**: from `c2020`, the scratch's blocks freed, to `c2032`. -/
theorem move_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH c2020 (LoopX c pl fun _ ↦ []) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k c.m0 2008 (OutT c) NoH c2032 (P2032 c pl) g' st' (rtRel (RelC c))) st := by
  refine At2.walk hp hA w2020 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  obtain ⟨hdf, h30, h31, cl, a, lines, pv, σc, sp, pf, hrun, hpos, hdisj, hcl, hmv, hwh⟩ := hA.p
  simp only [List.nil_append] at hrun hpos hdisj
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hS40 : 40 ≤ c.S := by
    have := he.eqStack; unfold SlotWeights.frameBytes Mle.EqTab.frameSize at this; omega
  let env := c2020.envAt k g st.data
  have hAc : DropCut c2020 := dropCut_tbase _ _ _ _
  have hb0' := drop_region0 (k := k) hAc hA.fixed.base_eq st.data
  have hlimS : ∀ q ∈ limMove, q.1 = 0 ∧ q.2.2 ≤ 2016 := by decide
  have hs1 := hm.sameOutside_within hA.wf ww2020
  have hk1 := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel (RelC c)) c.m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrun1 := hrun.stackWrite he hk1 hs1 fun p hp ↦ inLim_stack he hb0' hlimS hp
  -- What the walk kept: the claim, the run's blocks.
  have hkB : ∀ p, InRegions (a.taken ++ dropBl g) p → st1.data.dmem.get? p = st.data.dmem.get? p :=
    fun p ⟨b, hb, hin⟩ ↦ hs1 p fun hl ↦ he.prov_off ((hrun.blocks b hb).2 p hin)
      (inLim_stack he hb0' hlimS hl)
  have hkC : ∀ p, InRange (fa c 1048) 456 p → st1.data.dmem.get? p = st.data.dmem.get? p :=
    fun p hp ↦ hs1 p fun hl ↦ inLim_off he hb0' (o := 1048) (n := 456) (by norm_num)
      (by decide) hp hl
  have hcl1 := claimAt_held (F := fun p ↦ InRange (fa c 1048) 456 p) hcl (fun _ h ↦ h)
    (bl := a.taken ++ dropBl g) (fun b hb ↦ by rw [← claim_dropBl]; simp [hb])
    fun p hp ↦ hp.elim (hkC p) (hkB p)
  have hmv1 := movedAt_reloc (e' := 208) (i' := 592) hmv
    (moved_of_ok hA hm hb0' (by norm_num) mv_eq) (moved_of_ok hA hm hb0' (by norm_num) mv_ai)
    fun p ⟨b, hb, hin⟩ ↦ hkB p ⟨b, List.mem_append_left _ hb, hin⟩
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12⟩ := hmv1
  -- The stack arguments' region.
  have h75 : gOf σopen env 75 = c.base - BitVec.ofNat 64 32 := by
    show (Sym.ptr 0 (-32)).eval env = _
    simp only [Sym.eval]
    rw [Env.base_eq hb0', BitVec.sub_eq_add_neg]
    congr 1
  have hreg8 : ∀ r b n, (c2032.regions (gOf σopen env))[r]? = some (b, n) → 8 ≤ r →
      r = 8 ∧ b = c.base - BitVec.ofNat 64 32 ∧ n = 32 := fun r b n hb h8 ↦ by
    rw [Cut.regions_get, show c2032.rs = rs0 ++ [(75, 32)] from rfl] at hb
    rcases (show r = 8 ∨ 9 ≤ r by omega) with rfl | h9
    · simp only [show (rs0 ++ [(75, 32)])[8]? = some (75, 32) from rfl, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      exact ⟨rfl, hb.1 ▸ h75, hb.2.symm⟩
    · rw [List.getElem?_eq_none (by simp [rs0_eq]; omega)] at hb
      cases hb
  have hreg0 : (c2032.envAt k (gOf σopen env) st1.data).regions[0]? = some (c.base, 2016) := by
    show (c2032.regions _)[0]? = _
    rw [c2032_regions_lt rfl (by norm_num)]
    exact hb0'
  have hregA : (c2020.envAt k g st.data).regions = entryC.regions (gE c) :=
    regions_onEntry (at2_ofT hA rfl) ⟨rfl, rfl⟩
  have hfr : Fresh2 c.m0 st1.data (OutT c) c2032 (gOf σopen env) 8 := by
    intro r hr b n hb
    obtain ⟨rfl, rfl, rfl⟩ := hreg8 r b n hb hr
    have hb8 : ∀ p, InRange (c.base - BitVec.ofNat 64 32) 32 p → Out c p :=
      fun p hp ↦ .inr (.inl (c2032_r8 he hp).2.1)
    refine ⟨fun i hi ↦ hk01.getRt (he.stack_not_rel (c2032_r8 he (inRange_of_lt _ hi)).1)
      (c2032_r8 he (inRange_of_lt _ hi)).2.2.1, ?_,
      fun r2 b2 n2 hne hb2 _ ↦ ?_, fun h ↦ absurd (List.mem_singleton_self 8) h,
      fun _ i hi ↦ .inl (.inl (hb8 _ (inRange_of_lt _ hi)))⟩
    · show _ ≤ _
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
        BitVec.toNat_ofNat]
      omega
    · have hr2 : r2 < 8 := by
        by_contra h
        exact hne (hreg8 r2 b2 n2 hb2 (by omega)).1
      rw [c2032_regions_lt rfl hr2] at hb2
      have hb2' : (entryC.regions (gE c))[r2]? = some (b2, n2) := by rw [← hregA]; exact hb2
      obtain ⟨-, -, hno⟩ := he.regions_clean hb2'
      have hn2 : 0 < n2 := by
        rw [entry_regions] at hb2'
        rcases (show r2 = 0 ∨ r2 = 1 ∨ r2 = 2 ∨ r2 = 3 ∨ r2 = 4 ∨ r2 = 5 ∨ r2 = 6 ∨ r2 = 7 by
          omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hb2' <;> norm_num
      exact apart_of_class (P := Out c) (r := (c.base - BitVec.ofNat 64 32, 32)) (s := (b2, n2))
        (by norm_num) hn2 hb8 fun p hp ho ↦ by
          obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
          exact hno i hi ho
  refine ⟨_, At2.nextF (B := c2032) (H' := NoH) hA hm hpc e2032 hfr (fun q hq ↦ ?_) (fun q hq ↦ ?_)
    (covered_cov (fun _ _ ↦ rfl) e2032_cov fun a h ↦ h)
    ⟨hm.df.trans hdf, h30, h31, cl, a, lines, pv, σc, sp, pf, hrun1, hpos, hdisj, hcl1,
      m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, hwh⟩⟩
  · have hb8 : (c2032.envAt k (gOf σopen env) st1.data).regions[8]? =
        some (c.base - BitVec.ofNat 64 32, 32) := by
      show (c2032.regions _)[8]? = _
      rw [Cut.regions_get]
      show some (gOf σopen env 75, 32) = _
      rw [h75]
    simp only [show c2032.aliases = argAliases from rfl, argAliases, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
    · simp only [Sym.eval]
      rw [Env.base_eq hreg0, Env.base_eq hb8, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      congr 1
  · rw [show c2032.bounds = [alignFact 0 16] from rfl, List.mem_singleton] at hq
    subst hq
    exact align0 he hreg0

end

end ProverX64V3Clmul.KeccakGkr.Prove
