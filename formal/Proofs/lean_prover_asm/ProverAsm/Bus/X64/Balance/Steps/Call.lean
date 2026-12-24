module

public import ProverAsm.Bus.X64.Balance.Steps.Reserve

/-!
# `prove_balance`'s part B: a call that writes the frame and the blocks

Most of part B's callees (the sorts, `fill`, `products_into`, `memcpy`, the tasks' `next`, the levels' drop) write
only their ranges of the cut's frame and blocks the function allocated, and keep the live blocks.

- `inLim_split`: a byte of a call's ranges `clim` that `LimOk` checks is on the entry's stack or in a block of `L`.
- `StateB.call`: the state's facts across such a call, its gift on the entry's stack or in the blocks, the runtime
  owning none of it after, the live blocks kept.
- `call_stepB`: a call leaf that `leafOk A (.callTo c)` checks, into a callee whose return is such a call (or a
  stop), is at `c.B` with `BaseB c.B Q'` or at a stop; the gift outside `clim` lies in no region of `A`.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Commit.X64 (unm_of_kept)

@[expose] public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **A byte of a call's ranges** that `LimOk` checks: on the entry's stack (the frame below the pushes) or in a block
of `L`. -/
theorem inLim_split (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A : Cut2} {g : Nat → BitVec 64}
    {L : List (BitVec 64 × Nat)} (hreg : RegOk σ0 S m0 A entryB g L) {clim : List (Nat × Nat × Nat)}
    (hcl : LimOk A entryB clim = true) {d : MachineData} {p : BitVec 64} (hp : InLim (A.envAt k g d) clim p) :
    scratchRet m0 S p ∨ InBlk L p := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hp
  have hql := List.all_eq_true.mp hcl q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hql
  obtain ⟨hcase, hsz⟩ := hql
  have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
  rw [sizeAt_of hb'] at hsz
  rcases hcase with ⟨h0, h2416⟩ | ⟨h0, hE⟩
  · exact .inl (frame_write h hS hreg h0 h2416 ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
  · rcases hreg q.1 b sz hb' with ⟨h0', -⟩ | ⟨-, hE', -⟩ | ⟨-, -, x, hx, hx1, hx2⟩
    · simp [h0'] at h0
    · simp [hE'] at hE
    · exact .inr ⟨x, hx, by omega, by omega⟩

end

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {σ : RtState} {L : List (BitVec 64 × Nat)}

/-- **The state's facts across a call** entered at the frame's base with `Sr` bytes of stack, whose gift lies on the
entry's stack or in the blocks `L`, the runtime owning none of it after and keeping the live blocks. -/
theorem StateB.call (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) {d1 d2 : MachineData}
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) (hs : StateB rt σ0 m0 a σ L d1) {σ' : RtState}
    {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ' G d1 d2) (hG : ∀ p, G p → scratchRet m0 S p ∨ InBlk L p)
    (hGo : ∀ p, G p → ¬σ'.own p) (hlive : KeepsLive σ σ') : StateB rt σ0 m0 a σ' L d2 := by
  obtain ⟨hrt, hk0, hB, hin⟩ := hs
  have hfr := hpost.2.2.2.1
  have hk : Kept d1.dmem d2.dmem := hpost.1.2
  refine ⟨⟨hpost.2.1, ⟨hpost.2.2.1, hpost.2.2.2.2.2⟩, fun q hq => ?_⟩, hk0.trans hk,
    hB.step hlive hk fun x hx i hi ho => ?_, fun q hq => ?_⟩
  · rcases hpost.2.2.2.2.1 q hq with h1 | h1 | h1
    · exact hrt.2.2 q h1
    · exact .inr (unm_of_kept hk0 h1)
    · exact absurd hq (hGo q h1)
  · obtain ⟨-, hno, hmq⟩ := blk_byte hB (inBlk_of hx (hB.2 x hx).2.1.2.1 hi)
    rcases hpost.2.2.2.2.1 _ ho with h1 | h1 | h1
    · exact hno h1
    · rw [Option.isNone_iff_eq_none.mp h1] at hmq
      cases hmq
    · exact hGo _ h1 ho
  · obtain ⟨hmq, hnq, hsq⟩ := input_byte h hq
    refine (hfr q fun hc => ?_).trans (hin q hq)
    rcases hc with hc | hc | hc | hc
    · exact entry_not_own hrt hmq hnq hc
    · exact hsq (scratch_byte h hSr hd hc).2
    · rcases hG q hc with hc | hc
      · exact hsq hc
      · exact not_src hmq hnq (blk_byte hB hc).1
    · have := hk0 q hmq
      rw [Option.isNone_iff_eq_none.mp hc] at this
      cases this

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **A call that writes the frame and the blocks** from `A` (its regions `rsF` then blocks') with `BaseB A Q`, into
a callee entered at `l` whose return is `Qc` or a stop, returning at `c.B` (its regions `rsF` then blocks', born,
nonempty): the callee's precondition from the state's facts (`hPc`); its return an `RtPost` whose gift lies in the
call's ranges `clim` (`LimOk`) or in the blocks `L`, and outside `clim` in no region of `A`, the runtime owning none
of it after and keeping the live blocks (`hQ`). At `c.B` with `BaseB c.B Q'` or at a stop, given, after the return
with the runtime at `σ'` and the same blocks: `c.B`'s regions from 7 within blocks and apart unless both are read-only,
its aliases, its bounds past `alignF` and `Q'`. -/
theorem call_stepB (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) {A : Cut2}
    {Q Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (BaseB rt S σ0 m0 a A Q) g st)
    {extA : List (Nat × Nat)} (hrsA : A.rs = rsF ++ extA) (hlabA : A.labels = labsF) {c : CallB}
    {lf : Leaf} (hok : leafOk A (.callTo c) lf = true) {st1 : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st1)
    {l : Label} (hstop : lf.stop = .call l c.B.i) (hp7 : c.p = 7) (hcp : c.cp = [])
    (hcl : LimOk A entryB c.clim = true)
    {ext : List (Nat × Nat)} (hrs : c.B.rs = rsF ++ ext) (hpos : c.B.rs.all (0 < ·.2) = true)
    (hborn : (List.range' 7 (c.B.rs.length - 7)).all c.B.born.contains = true) {bx : List (Sym × Nat)}
    (hbd : c.B.bounds = alignF ++ bx)
    {Pc : RtState → MachineData → Prop} {Qc : RtState → MachineData → MachineData → Prop}
    (hspec : ∀ σ m, Pc σ m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc σ m st.data) ∨ AtStop st) ⟨m, Kraken.Labels.label! l⟩)
    (hPc : ∀ σ L, StateB rt σ0 m0 a σ L st1.data → RegOk σ0 S m0 A entryB g L → Q σ L g st.data →
      RtPre rt Sr σ st1.data → st1.data.df = false → Pc σ st1.data)
    {G : RtState → BitVec 64 → Prop}
    (hQ : ∀ σ L d2, StateB rt σ0 m0 a σ L st1.data → RegOk σ0 S m0 A entryB g L → Q σ L g st.data →
      Qc σ st1.data d2 → ∃ σ', RtPost rt Sr σ σ' (G σ) st1.data d2 ∧ KeepsLive σ σ' ∧
        (∀ p, G σ p → InLim (A.envAt k g st.data) c.clim p ∨ InBlk L p) ∧ (∀ p, G σ p → ¬σ'.own p) ∧
        d2.df = false)
    (hGr : ∀ σ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, G σ (b + BitVec.ofNat 64 i) → InLim (A.envAt k g st.data) c.clim (b + BitVec.ofNat 64 i))
    (hB : ∀ (st2 : MachineState) σ σ' L, StateB rt σ0 m0 a σ L st1.data → RegOk σ0 S m0 A entryB g L →
      Q σ L g st.data → Qc σ st1.data st2.data → StateB rt σ0 m0 a σ' L st2.data →
      (∀ r b nr, 7 ≤ r → (c.B.regions (c.ghosts A lf.S (A.envAt k g st.data) st2.data))[r]? = some (b, nr) →
        ∃ x ∈ L, x.1.toNat ≤ b.toNat ∧ b.toNat + nr ≤ x.1.toNat + x.2) ∧
      (∀ r r2 b nr b2 nr2, 7 ≤ r → 7 ≤ r2 → r ≠ r2 →
        (c.B.regions (c.ghosts A lf.S (A.envAt k g st.data) st2.data))[r]? = some (b, nr) →
        (c.B.regions (c.ghosts A lf.S (A.envAt k g st.data) st2.data))[r2]? = some (b2, nr2) →
        (r ∉ c.B.ro ∨ r2 ∉ c.B.ro) → Apart b nr b2 nr2) ∧
      (∀ q ∈ c.B.aliases,
        q.1.eval (c.B.envAt k (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data) =
        (c.B.envAt k (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ bx, (q.1.eval (c.B.envAt k (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
      Q' σ' L (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c.B
      (BaseB rt S σ0 m0 a c.B Q') (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 := by
  have hS : fsz ≤ S := by omega
  obtain ⟨hlim, hlow, hex, hrsp⟩ := leafOk_call_low hok
  have hw := leafOk_call_within hok
  obtain ⟨hdf, hargs, σ, L, hs, hreg, hq⟩ := hA.p
  have hm := hl.1
  have h0 : A.rs[0]? = some (17, fsz + 72) := by rw [hrsA, rsF_eq]; rfl
  have hs1 := StateB.leaf h hS hA hreg hs hm hw (limOk_of hlim)
  have hrsp1 := call_rsp hA h0 hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hpre := callee_rtPre h hSr hrsp1 hs1.2.1 hs1.1
  have he : callEntry (A.envAt k g st.data) lf.stop = some (Kraken.Labels.label! l) := by rw [hstop]; rfl
  refine Balance.At2.callStep (Stp := AtStop) hA hok hl he (hspec σ) (hPc σ L hs1 hreg hq hpre (hm.df.trans hdf))
    (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ (G σ q ∧ ¬InLim (A.envAt k g st.data) c.clim q) ∨
      (st1.data.dmem.get? q).isNone)
    (H' := Hp σ0 m0) (P' := BaseB rt S σ0 m0 a c.B Q') (fun _ _ h => .inl h) fun st2 hq2 => ?_
  obtain ⟨σ', hpost, hkl, hGs, hGo, hdf2⟩ := hQ σ L _ hs1 hreg hq hq2
  have hGb : ∀ p, G σ p → ¬InLim (A.envAt k g st.data) c.clim p → InBlk L p := fun p hp hn =>
    (hGs p hp).resolve_left hn
  have hs2 := StateB.call h hSr hrsp1 hs1 hpost
    (fun p hp => (hGs p hp).elim (fun hp => inLim_split h hS hreg hcl hp) .inr) hGo hkl
  have hg : ∀ j < 31, c.ghosts A lf.S (A.envAt k g st.data) st2.data j = g j := fun j hj =>
    gC_low hlow hex _ _ hj
  obtain ⟨hblk, hap, hal, hbx, hq'⟩ := hB st2 σ σ' L hs1 hreg hq hq2 hs2
  have hregB := regOkB_of h hA hrsA hlabA hg hrs hblk
  have h0B : (c.B.envAt k (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data).regions[0]? =
      some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) := by
    show (c.B.regions _)[0]? = _
    rw [Cut.regions_get, hrs, rsF_eq]
    simp only [List.cons_append, List.getElem?_cons_zero, Option.map_some, hg 17 (by decide), base17 hA]
  refine ⟨rt_call_eff_mix h hSr hA h0 hrsp1 hk1 hs1.1 hpost (Gx := fun q => G σ q ∧ ¬InLim (A.envAt k g st.data) c.clim q)
      (fun p hp => by
        by_cases hin : InLim (A.envAt k g st.data) c.clim p
        · exact .inl hin
        · exact .inr ⟨hp, hin⟩)
      (fun p hp => (blk_byte hs1.2.2.1 (hGb p hp.1 hp.2)).1)
      (fun r b n hr i hi hc => hc.2 (hGr σ r b n hr i hi hc.1))
      (fun r b n hr i hi => RegOk.bytes h hS hreg hs1.1 hs1.2.2.1 hr hi),
    (fun q hq => by rw [hcp] at hq; cases hq),
    hp7 ▸ freshB h hS hregB hs2.2.2.1 (fun q hq => by simpa using List.all_eq_true.mp hpos q hq)
      (fun r h7 hr => by simpa using List.all_eq_true.mp hborn r (List.mem_range'_1.mpr ⟨h7, by omega⟩)) hap,
    hal, fun q hq => ?_, hdf2, fun j hj => (hg _ (by omega)).trans (hargs j hj), σ', L, hs2, hregB, hq'⟩
  rw [hbd] at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact alignF_ok h hS h0B q hq
  · exact hbx q hq

end

end

end ProverAsm.Bus.X64.Balance.Steps
