module

public import ProverAsm.Bus.X64.Balance.Decompose.Owners
public import ProverAsm.Bus.X64.Balance.Decompose.Empty
public import ProverAsm.Bus.X64.Balance.Stops

/-!
# `prove_balance`'s sides loop: from `cO s` to the side's first block or its end

`cO s`'s walk (`w_cO_ok`) has four leaves: two panics, when `ζ`'s length is not the layout's `μ` or `owners[s]` is
empty (`stop_leaf`); the side's end when it has no blocks (`cS_edge`); its first block (`cBk_edge`).

A leaf writes only the frame below the pushes (`limO`), the entry's stack (`limO_stack`), so the side's facts hold
after it (`PSide.keep`). At a side with no blocks the sides loop's pass is done: `PDec s` gives `PDec (s + 1)`
(`pdec_succ_empty`), side `s`'s forms `BusForm::new`'s (`formsIn_new`).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance
open ProverAsm.Bus.X64.Balance.Forms LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier
open ProverX64V3Clmul.Bus.LeafProveBalance
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

@[expose] public section

theorem cS_aliases (s : Nat) : (cS s).aliases = [] := rfl
theorem cS_bounds (s : Nat) : (cS s).bounds = alignD := rfl
theorem cS_rs (s : Nat) : (cS s).rs = c0.rs := rfl
theorem cO_rs0 (s : Nat) : (cO s).rs[0]? = some (17, fsz + 72) := rfl
theorem cS_rs0 (s : Nat) : (cS s).rs[0]? = some (17, fsz + 72) := rfl

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **Side `s`'s blocks' count** is its blocks', the inputs'. -/
theorem sideBlocks_len (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s : Nat} (hs : s < 3) :
    (sideBlocks m0 s).2 = (sideBlks a s).length := by
  obtain ⟨-, h1, -, h2, -, h3, -⟩ := h.2.2.2.2.2.2.2.1
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact h1
  · exact h2
  · exact h3

/-- **A side with no blocks**: the sides loop's pass done, side `s`'s forms `BusForm::new`'s. -/
theorem pdec_succ_empty {s : Nat} (hs : s < 3) (he : sideBlks a s = []) {g : Nat → BitVec 64} {d : MachineData}
    (hP : PDec rt S σ0 m0 a s g d) : PDec rt S σ0 m0 a (s + 1) g d := by
  obtain ⟨hdf, hin, hag, σ, hrt, hk0, w, beta, zeta, sp, bytes, hM, hS, hL, fs, cs, sp', bytes', hrun, hT, hWf, L,
    hB, hC, hF, hO, hQ⟩ := hP
  have hlen := sidesRun_length hrun
  have hnw : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => (hB.2 x (List.mem_append_right _ hx)).2.1.2.1
  refine ⟨hdf, hin, hag, σ, hrt, hk0, w, beta, zeta, sp, bytes, hM, hS, hL, fs ++ [forms0], cs, sp', bytes',
    sidesRun_succ_empty he hrun, hT, hWf, L, hB, hC, fun l hl => ?_, fun l h1 h2 => hO l (by omega) h2,
    fun h3 => hO (s + 1) (by omega) h3⟩
  rw [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge l s with hl' | hl'
  · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
    exact hF l hl'
  · obtain rfl : l = s := by omega
    rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    exact formsIn_new hnw (hQ hs)

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **A byte a leaf from `cO s` writes** (`limO`, the frame below the pushes) is the entry's stack. -/
theorem limO_stack (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {env : Env}
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72)) {p : BitVec 64}
    (hp : InLim env limO p) : scratchRet m0 S p := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hp
  rw [limO, List.mem_singleton] at hq
  subst hq
  rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  have hlo := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  have hloS := toNat_sub_ofNat (x := rspOf m0) (n := S) hS0
  simp only at h1 h2
  unfold scratchRet
  rw [inRange_iff (by rw [hloS]; omega), hloS]
  omega

/-- **The side's facts across a leaf that writes the entry's stack and the blocks `W g`**: each byte of its writes'
ranges `lim` on the stack or in `W g`, the ghosts below 81 and the written blocks kept. The blocks `W g` were the
runtime's at the entry or not data memory, so none of the inputs, the GOT slots or the runtime's now. -/
theorem psideW_leaf (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s : Nat} (hs : s ≤ 3)
    {W W' : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {Q Q' : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData →
      Prop}
    {A : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g g' : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st)
    (hP : PSide rt S σ0 m0 a s W Q g st.data) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hlim : ∀ p, InLim (A.envAt k g st.data) lim p → scratchRet m0 S p ∨ InBlk (W g) p)
    (hg : ∀ j < 81, g' j = g j) (hW : W' g' = W g)
    (hQ : ∀ σ r cs L, DecStatic a σ0 m0 r.1 r.2.1 r.2.2 σ g st.data → Blocks σ0 m0 σ st.data (W g ++ L) →
      (∀ q, InBlk L q → st'.data.dmem.get? q = st.data.dmem.get? q) → Q r cs L g st.data →
        Q' r cs L g' st'.data) :
    PSide rt S σ0 m0 a s W' Q' g' st'.data := by
  have hso := hm.sameOutside_within hA.wf hw
  have hk := hm.kept_ro hA.wf
  have hchg : ∀ p, st'.data.dmem.get? p ≠ st.data.dmem.get? p → scratchRet m0 S p ∨ InBlk (W g) p := fun p hne =>
    hlim p (Classical.byContradiction fun hn => hne (hso p hn))
  have hpre := pre_rt h
  obtain ⟨-, -, -, σ1, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, L1, hB1, -⟩ := id hP
  have hWsrc : ∀ p, InBlk (W g) p → σ0.own p ∨ Unm m0 p := fun p hp => (blk_byte hB1 hp.left.left).1
  refine PSide.keepW h hs hP (by rw [hm.df]; exact hP.1) (fun p hp => ?_) (fun σ L hrt hB => ?_) hk hchg hg hW hQ
  · obtain ⟨hno, hsc, hmp⟩ := input_facts h hp
    have hkp : st'.data.dmem.get? p = st.data.dmem.get? p := Classical.byContradiction fun hne =>
      (hchg p hne).elim hsc fun hb => not_src hmp hno (hWsrc p hb)
    exact hkp.trans (hP.2.1 p hp)
  · refine hrt.frame hso hk (fun p hp => ?_) fun l hl i hi hp => ?_
    · rcases hlim p hp with hs | hb
      · exact entry_not_own hrt (stack_entry h hs).1 (stack_entry h hs).2
      · exact (blk_byte hB hb.left).2.1
    · obtain ⟨hw8, -, hno⟩ := hpre.2.2.2.2.1.1 l hl
      rcases hlim _ hp with hs | hb
      · exact hpre.2.2.2.2.2 l hl i hi hs
      · have hm8 : (m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i)).isSome := by
          rw [WordAt.get? hw8 hi]; rfl
        exact not_src hm8 (hno i hi) (hWsrc _ hb)

/-- **The side's facts across a leaf from a cut whose region 0 is the frame**, writing `limO`, the ghosts below 81
and the written blocks kept. -/
theorem psideO_leaf (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat} (hs : s ≤ 3)
    {W W' : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {Q Q' : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData →
      Prop}
    {A : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g g' : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st)
    (h0 : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72))
    (hP : PSide rt S σ0 m0 a s W Q g st.data) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy limO = true) (hg : ∀ j < 81, g' j = g j) (hW : W' g' = W g)
    (hQ : ∀ σ r cs L, DecStatic a σ0 m0 r.1 r.2.1 r.2.2 σ g st.data → Blocks σ0 m0 σ st.data (W g ++ L) →
      (∀ q, InBlk (W g ++ L) q → st'.data.dmem.get? q = st.data.dmem.get? q) → Q r cs L g st.data →
        Q' r cs L g' st'.data) :
    PSide rt S σ0 m0 a s W' Q' g' st'.data :=
  psideW_leaf h hs hA hP hm hw (fun _ hp => .inl (limO_stack h hS h0 hp)) hg hW fun σ r cs L hDS hB _ hq =>
    hQ σ r cs L hDS hB (blk_kept h hB fun p hne => limO_stack h hS h0
      (Classical.byContradiction fun hn => hne (hm.sameOutside_within hA.wf hw p hn))) hq

/-- Region 0 of a cut whose first region is the frame. -/
theorem region0 {c : Cut2} (h0 : c.rs[0]? = some (17, fsz + 72)) {g : Nat → BitVec 64}
    (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 fsz) {d : MachineData} :
    (c.envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) := by
  show (c.regions g)[0]? = _
  rw [Cut.regions_get, h0, Option.map_some, h17]

/-- **The side's end, a side with no blocks** (`cS s`, its count `g (58 + 7 s)` zero): the sides loop's pass done. -/
theorem cS_edge (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cO s) (PDec rt S σ0 m0 a s) g st) {Sy : SState}
    (hm : Match ((cO s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cS s).i))
    (hok : edgeOk2 [] (cO s) (cS s) 7 Sy limO = true)
    (hcv : ((cO s).dirty ++ limO).all (covered [] [] (cO s) (cS s)) = true) (h58 : g (58 + 7 * s) = 0) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cS s) (PDec rt S σ0 m0 a (s + 1)) g st' := by
  have hw : writesWithin Sy limO = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hP := hA.p
  have he : sideBlks a s = [] := by
    obtain ⟨-, -, -, σ, -, -, w, beta, zeta, sp, bytes, -, ⟨-, -, -, -, -, -, -, -, hsd, -⟩, -⟩ := hP
    have h1 := (hsd s hs).2.1
    rw [h58, sideBlocks_len h hs] at h1
    exact List.eq_nil_of_length_eq_zero h1.symm
  refine hA.next (σ := []) (p := 7) (lim := limO) hm hpc hok (fresh2_none (by rw [cS_rs]; decide))
    (fun q hq => by rw [cS_aliases] at hq; cases hq) (fun q hq => ?_) (fun x hx => ?_)
    (pdec_succ_empty hs he (psideO_leaf h hS (by omega) hA (region0 (cO_rs0 s) (base17 hA)) hP hm hw
      (fun _ _ => rfl) rfl fun _ _ _ L _ hB hag hq h3 => SideOk.keep (fun x hx => (hB.2 x hx).2.1.2.1) hag (hq h3)))
  · rw [cS_bounds] at hq
    exact alignD_ok h hS (region0 (cS_rs0 s) (base17 hA)) q hq
  · rcases hx with hx | hx
    · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcv hx)
    · exact .inr hx

end

end

end ProverAsm.Bus.X64.Balance.Decompose
