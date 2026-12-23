module

public import ProverAsm.Bus.X64.Products.R.Step

/-!
# `gkr::prove_products_with`: the roots' pushes

`ps.add_scalar(root)` inlined, for the roots of trees 0 and 2:

- `loc_scratch`: a byte of the local area is in the entry's stack;
- `cp_dx0`: from `R.cp`, with four scalars waiting, the call of `duplex(672(%rsp), ps)` under
  `DuplexSpec`, back at `R.dx0`: the `ProverState`'s sponge `duplexed`, its challenge at `672(%rsp)`;
- `PL`: at a lane store (`R.ln0`, `R.ln2`), the `ProverState`'s sponge one whose `observe` of the root
  is the run's, fewer than four scalars waiting, their count ghost 144; `to_ln` reaches it from a cut
  that writes only the stack, the count loaded at the edge (`cp_ln0`, `dx0_ln0`);
- `fresh_born`: a cut's new region in a block the call may free or hand out (`OutH`) is `Fresh2`'s;
- `PH`: at a push's head (`push0`, `push2`), the sponge the one that observed the root, the proof's
  length (ghost 145) and room for the root's 24 bytes; `ln_push` reaches it from a lane store's leaf
  at the push, its walk run with the count a literal (`StoredAt`, `fsAt_stored_at`).
-/

namespace ProverAsm.Bus.X64.Products.R

open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open ProverAsm.Statement.TranscriptTier (DuplexSpec DuplexPre DuplexPost duplexSym duplexStack stackRegion duplexed)
open ProverAsm.Statement.Transcript (stateSize scalarSize)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A byte of the local area** is in the entry's stack. -/
theorem loc_scratch (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {d : MachineData} (hb : Base m0 g d) {i : Nat} (hi : i < 3072) :
    scratchRet m0 S (g 24 + BitVec.ofNat 64 i) := by
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  obtain ⟨-, hl1, hl2⟩ := hb.loc
  rw [scratchRet_iff hs, toNat_add_ofNat _ _ (by omega)]
  omega

omit [Host] in
/-- A byte of the `n` from a cut's region `r`, from its bounds, in `InLim` of `[(r, lo, hi)]`. -/
theorem inLim_range {env : Env} {r lo hi : Nat} {b : BitVec 64} {n : Nat} (hrb : env.regions[r]? = some (b, n))
    (hnw : b.toNat + hi ≤ 2 ^ 64) {x : BitVec 64} (hx : InRange (b + BitVec.ofNat 64 lo) (hi - lo) x) (hlo : lo < hi) :
    InLim env [(r, lo, hi)] x := by
  have hb : (b + BitVec.ofNat 64 lo).toNat = b.toNat + lo := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [hb]; omega), hb] at hx
  exact ⟨_, List.mem_singleton_self _, b, n, hrb, by simp only; omega, by simp only; omega⟩

/-- **A byte of the `ProverState`'s sponge** is an argument's, in no block the call may free. -/
theorem sponge_arg (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (hx : InRange (reg m0 .rdx) 240 x) : InRegions (a.regions m0) x ∧ ¬InRegions (freedB a) x := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hx
  exact ⟨⟨_, ps_mem, inRange_add_self (by show i < 288; omega)⟩, (ps_apart hpre).2 i (by omega)⟩

/-- **`cp → dx0`**: four scalars waiting, the call of `duplex(672(%rsp), ps)`, back at `dx0` with
the `ProverState`'s sponge `duplexed`. -/
theorem cp_dx0 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    (hSd : duplexStack + 3200 ≤ S) (hD : DuplexSpec)
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) cp
      (fun g d => Base m0 g d ∧ PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes sp g d ∧ LanesAt a g) g st)
    (hm : Match (cp.envAt k g st.data) wkCp.S5 st1.data)
    (hpc : Stop.Ok (cp.envAt k g st.data) k st1 (.call duplexSym dx0.i)) (h4 : sp.pending.length = 4) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) dx0
      (fun g d => Base m0 g d ∧
        PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes (duplexed sp) g d ∧ LanesAt a g ∧
        sp.pending.length = 4)
      (gC [] [] [] (cp.envAt k g st.data) st2.data) st2) st1 := by
  have hb := hA.p.1
  have hpr := hA.p.2.1
  have hla := hA.p.2.2
  have hfx := hA.fixed
  have hcpS : Std cp := cut2_std
  have hdxS : Std dx0 := cut2_std
  have hs := pre_stack hpre
  have hS0 := hs.1
  have hS1 := hs.2.1
  obtain ⟨hl64, hl1, hl2⟩ := hb.loc
  let env := cp.envAt k g st.data
  have hgC : ∀ d, gC [] [] [] env d = g := fun _ => rfl
  have h3 : g 3 = reg m0 .rdx := hfx.regs .rdx
  have hps := ps_mem (m0 := m0) (a := a)
  have hnw3 : (reg m0 .rdx).toNat + 288 ≤ 2 ^ 64 := (region_ok hpre hps).1
  /- the leaf: the stack only -/
  have hso1 : SameOutside st.data.dmem st1.data.dmem (InLim env stk) := hm.sameOutside_within hA.wf stkCp.2.1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hR1 : ∀ x, InLim env stk x → scratchRet m0 S x := fun x h =>
    E.stackLim_scratch hpre hS hcpS hfx hb (by decide) h
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hcpS hm cpRegs.1
  have hrdi : reg st1.data .rdi = g 24 + BitVec.ofNat 64 672 :=
    (hm.regs .rdi (.ptr 8 672) cpRegs.2.1).trans (by
      show env.base 8 + BitVec.ofInt 64 672 = _
      rw [hcpS.base (by omega)]
      rfl)
  have hrsi : reg st1.data .rsi = reg m0 .rdx := (hm.regs .rsi (.var 3) cpRegs.2.2).trans h3
  have h8 : (g 24 - 8#64).toNat = (g 24).toNat - 8 := toNat_sub_ofNat (by omega)
  have hDS : duplexStack = 296 := rfl
  have hbase1 : rspOf st1.data - BitVec.ofNat 64 duplexStack = g 24 - BitVec.ofNat 64 304 := by
    apply BitVec.eq_of_toNat_eq
    rw [hr, hDS, toNat_sub_ofNat (by rw [h8]; omega), h8, toNat_sub_ofNat (by omega)]
    omega
  have hb304 : (g 24 - BitVec.ofNat 64 304).toNat = (g 24).toNat - 304 := toNat_sub_ofNat (by omega)
  have h672 : (g 24 + BitVec.ofNat 64 672).toNat = (g 24).toNat + 672 := toNat_add_ofNat _ _ (by omega)
  /- the `ProverState` and the round constants after the leaf -/
  obtain ⟨σ, -, -, -, -, hpsAt, -⟩ := hpr.rt
  obtain ⟨pv, ⟨hfs1, -⟩, -, hrc1⟩ := PsAt.stack hpre hpsAt hso1 hk1 hR1
  obtain ⟨⟨hnwr, -⟩, -, -⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _
    (List.mem_append_right _ (List.mem_singleton_self (TranscriptTier.rcAddr, TranscriptTier.rcSize)))
  have hrcps : Apart (reg m0 .rdx) TranscriptTier.psSize TranscriptTier.rcAddr TranscriptTier.rcSize :=
    (List.pairwise_append.mp hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2).2.2 _
      (show _ ∈ a.regions m0 ++ [(sc.tbs 0 + dtpoff, 1)] ++ ProverAsm.Statement.tlsIndexRegions [tlsIndex] from
        List.mem_append_left _ (List.mem_append_left _ hps)) _ (List.mem_singleton_self _)
  have hrcS : ∀ i < TranscriptTier.rcSize, ¬scratchRet m0 S (TranscriptTier.rcAddr + BitVec.ofNat 64 i) :=
    fun i hi => regionsRc_not_stack hpre ⟨_, List.mem_append_right _ (List.mem_singleton_self _), inRange_add_self hi⟩
  have hpsS : ∀ i < 240, ¬scratchRet m0 S (reg m0 .rdx + BitVec.ofNat 64 i) :=
    fun i hi => regions_not_stack hpre ⟨_, hps, inRange_add_self (by show i < 288; omega)⟩
  /- the stack's and the challenge's bytes: the entry's stack -/
  have hstkS : ∀ i < 304, scratchRet m0 S (g 24 - BitVec.ofNat 64 304 + BitVec.ofNat 64 i) := fun i hi =>
    (callee_stack hpre hSd hb.loc hr (by
      show InRange (rspOf st1.data - BitVec.ofNat 64 duplexStack) (duplexStack + 8) _
      rw [hbase1]
      exact inRange_add_self hi)).1
  have houtS : ∀ i < 24, scratchRet m0 S (g 24 + BitVec.ofNat 64 672 + BitVec.ofNat 64 i) := fun i hi => by
    rw [addr_add]
    exact loc_scratch hpre hS hb (by omega)
  have hpre1 : DuplexPre sp st1.data := by
    refine ⟨hm.df.trans hb.df, callee_stackOk hpre hSd hb.loc hr hk0, hrc1, hrsi ▸ hfs1, ?_, ?_⟩
    · rw [hrdi]
      intro i hi
      have hi' : i < 24 := hi
      rw [addr_add]
      exact hk1 _ (hA.wf.mapped 8 (g 24) 3072 ((hcpS.region g (by omega)).trans rfl) (672 + i) (by
        show 672 + i < 3072; omega))
    · rw [hrsi, hrdi]
      unfold stackRegion
      rw [hbase1]
      refine ProverAsm.Transcript.X64Tier.disjoint4_iff.mpr ⟨⟨?_, hnwr, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show (g 24 - BitVec.ofNat 64 304).toNat + (296 + 8) ≤ 2 ^ 64
        omega
      · show (reg m0 .rdx).toNat + 240 ≤ 2 ^ 64
        omega
      · show (g 24 + BitVec.ofNat 64 672).toNat + 24 ≤ 2 ^ 64
        omega
      · exact LayoutTables.apart_of_sep (Q := scratchRet m0 S) (by decide) (by decide) hstkS hrcS
      · exact LayoutTables.apart_of_sep (Q := scratchRet m0 S) (by decide) (by decide) hstkS hpsS
      · unfold Apart
        rw [hb304, h672]
        omega
      · have := hrcps
        have hp : TranscriptTier.psSize = 288 := rfl
        have hrs : TranscriptTier.rcSize = 192 := rfl
        rw [hp, hrs] at this
        unfold Apart at this ⊢
        show _ + 192 ≤ _ ∨ _ + 240 ≤ _
        omega
      · exact (LayoutTables.apart_of_sep (Q := scratchRet m0 S) (by decide) (by decide) houtS hrcS).symm
      · exact (LayoutTables.apart_of_sep (Q := scratchRet m0 S) (by decide) (by decide) houtS hpsS).symm
  /- the bytes `duplex` writes, as the cut's ranges and its stack -/
  have hreg0 : env.regions[own 0]? = some (g 3, 288) := regions_some (show cp.rs[own 0]? = some (3, 288) from rfl)
  have hreg8 : env.regions[8]? = some (g 24, 3072) := (hcpS.region g (by omega)).trans rfl
  have hcl : ∀ x, (InRange (reg st1.data .rsi) stateSize x ∨
      InRange (reg st1.data .rdi) scalarSize x) → InLim env duplexLim x := by
    intro x hx
    rcases hx with hx | hx
    · have hx' : InRange (g 3 + BitVec.ofNat 64 0) (240 - 0) x := by
        rw [show g 3 + BitVec.ofNat 64 0 = g 3 from BitVec.add_zero _, h3, ← hrsi]
        exact hx
      obtain ⟨q, hq, h⟩ := inLim_range (lo := 0) (hi := 240) hreg0 (by rw [h3]; omega) hx' (by omega)
      obtain rfl := List.mem_singleton.mp hq
      exact ⟨_, by simp [duplexLim], h⟩
    · rw [hrdi] at hx
      obtain ⟨q, hq, h⟩ := inLim_range (lo := 672) (hi := 696) hreg8 (by omega) hx (by omega)
      obtain rfl := List.mem_singleton.mp hq
      exact ⟨_, by simp [duplexLim], h⟩
  have hclS : ∀ x, (InRange (reg st1.data .rsi) stateSize x ∨
      InRange (reg st1.data .rdi) scalarSize x) →
      scratchRet m0 S x ∨ InRange (reg m0 .rdx) 240 x := by
    intro x hx
    rcases hx with hx | hx
    · exact .inr (hrsi ▸ hx)
    · rw [hrdi] at hx
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hx
      exact .inl (houtS i hi)
  /- the leaf's writes to the `ProverState`: an argument's bytes; none to own region 1, not a region here -/
  have hown0 : ∀ {hi : Nat}, hi ≤ 288 → ∀ x, InLim env [(own 0, 0, hi)] x → InRegions (a.regions m0) x := by
    intro hi hhi x ⟨q, hq, b, sz, hrb, h1, h2⟩
    obtain rfl := List.mem_singleton.mp hq
    rw [hreg0] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    rw [h3] at h1 h2
    exact ⟨_, hps, (inRange_iff hnw3).mpr ⟨by simp only at h1; omega, by simp only at h2; omega⟩⟩
  have hown1 : ∀ x, ¬InLim env [(own 1, 0, 24)] x := fun x ⟨q, hq, b, sz, hrb, _⟩ => by
    obtain rfl := List.mem_singleton.mp hq
    exact absurd (regions_lt (B := cp) hrb) (by decide)
  refine Eventually.mono (pcall hpre hS hcpS hdxS hA hm hpc (hD sp) hpre1 (σ := []) (res := []) (resM := [])
    (p := 26) (lim := lims) (clim := duplexLim) callCp (by decide) (by decide) ?_
    (Rc := scratch st1.data duplexStack) (Q' := fun g d =>
      PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes (duplexed sp) g d ∧ LanesAt a g ∧
        sp.pending.length = 4) ?_) fun _ h => h
  · -- the leaf's and the callee's ranges
    intro q hq
    simp only [show cp.dirty.tail = [(24, 0, 1)] from rfl, lims, duplexLim, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr fun x h st2 => .inl (task_dirty (cut3_task g) (cut3_task _) (by decide) rfl h)
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr fun x h st2 => .inr (.inr (hown0 le_rfl x h))
    · exact .inr fun x h st2 => absurd h (hown1 x)
    · exact .inl rfl
    · exact .inr fun x h st2 => .inr (.inr (hown0 (by decide) x h))
  intro st2 ⟨hc2, hfs2, hso2, ⟨hsv2, hk2⟩, hdf2⟩
  rw [hgC]
  /- what the leaf and the call wrote -/
  have hR : ∀ x, (InLim env stk x ∨ InRange (reg st1.data .rsi) stateSize x ∨
      InRange (reg st1.data .rdi) scalarSize x ∨ scratch st1.data duplexStack x) →
      scratchRet m0 S x ∨ InRange (reg m0 .rdx) 240 x := by
    intro x hx
    rcases hx with h | h | h | h
    · exact .inl (hR1 x h)
    · exact hclS x (.inl h)
    · exact hclS x (.inr h)
    · exact .inl (callee_stack hpre hSd hb.loc hr (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))).1
  have hso : SameOutside st.data.dmem st2.data.dmem _ := hso1.trans hso2
  have hk : Kept st.data.dmem st2.data.dmem := hk1.trans hk2
  refine ⟨⟨hso2.mono fun x h => ?_, fun x h => .inl (callee_out hpre hSd hb.loc hr h),
      fun r b n hbr i hi => E.callee_apart hpre hSd hcpS hA hr (fun r hr h8 h9 => by
        simp only [cp, cut3, cut2, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hr
        omega) hbr hi, hk2, hsv2⟩,
    fresh2_none (by decide), ?_, ?_, hdf2,
    PR.frame hpre hpr (Base.next (fun _ _ => rfl) hb hdf2) (fun _ _ => rfl) hso hk
      (fun x h => (hR x h).imp_right (sponge_arg hpre)) hpr.rest fun σ' hp =>
        PsAt.frame hpre hp hso hk hR (hrsi ▸ hfs2), hla, h4⟩
  · rcases h with h | h | h
    · exact .inl (hcl x (.inl h))
    · exact .inl (hcl x (.inr h))
    · exact .inr (.inl h)
  · -- the alias: `ps` the region's base
    intro q hq
    simp only [dx0, dx, cut3, cut2, psA, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    show g 3 = _
    rw [Env.base_eq (show (dx0.envAt k g st2.data).regions[own 0]? = _ from
      regions_some (show dx0.rs[own 0]? = some (3, 288) from rfl)), show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
  · intro q hq
    exact absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [dx0, dx, cut3, cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil)

/-- **At a lane store**, the root `x` sent next: `PR` with the `ProverState`'s sponge `h`, whose
`observe` of `x` is the run's, fewer than four scalars waiting, their count ghost 144; the roots'
lanes. -/
def PL [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (x : E)
    (kr : Script (List E × List E)) (sp : Sponge) (bytes : List UInt8) (h : Sponge)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes h g d ∧ LanesAt a g ∧
    ProverAsm.Statement.Transcript.observed h x = ProverAsm.Statement.Transcript.observed sp x ∧
    h.pending.length < 4 ∧ (g 144).toNat = h.pending.length

omit [Host] in
/-- A lane store's cut is standard. -/
theorem ln_std {i : Nat} {lanes : List (Reg64 × Sym)} {w : List Write} {ret : Nat} : Std (ln i lanes w ret) :=
  cut2_std.with [] _

omit [Host] in
/-- A lane store's `IN_TASK` byte, `cut3`'s. -/
theorem ln_task [Kraken.Labels] {i : Nat} {lanes : List (Reg64 × Sym)} {w : List Write} {ret : Nat}
    (g : Nat → BitVec 64) : ((ln i lanes w ret).regions g)[24]? = some (g taskG, 1) :=
  cut3_task (i := i) (regs := (.rdi, cnt) :: lanes) (words := w) (rs := psR) (al := psA) (ro := []) (born := [])
    (ret := ret) (dirty := []) (task := .lit 0) g

omit [Host] in
theorem cntσ_keep [Kraken.Labels] {env : Env} {j : Nat} (h : j ≠ 144) :
    gOf [(144, ldp 232)] env j = env.vars j := by
  have e : [(144, ldp 232)].lookup j = none := by
    simp [List.lookup, show (j == 144) = false by simpa using h]
  simp [gOf, sv, e, Sym.eval]

/-- **To a lane store** from a standard cut `A` with the `ProverState` its own region 0 (and no
other), its leaf writing only the stack, the count of the scalars waiting loaded at the edge (ghost
144): `PL`, the `ProverState`'s sponge `h`. -/
theorem to_ln (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) (hA0 : A.rs[own 0]? = some (3, 288)) (hAl : A.rs.length = 26)
    (hAd : A.dirty.tail = [(24, 0, 1)]) (hAt : ∀ g, (A.regions g)[24]? = some (g taskG, 1))
    (hB0 : B.rs[own 0]? = some (3, 288)) (hBl : B.rs.length ≤ 26) (hBt : ∀ g, (B.regions g)[24]? = some (g taskG, 1))
    (hBd : (24, 0, 1) ∈ B.dirty) (hBa : B.aliases.tail = psA)
    (hBb : B.bounds.drop 17 = [(.bin .shl .W64 cnt (.lit 2), 13)])
    {x : E} {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {h : Sponge}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes h g d ∧ LanesAt a g) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 [(144, ldp 232)] A B 26 Sy lims = true) (hw : writesWithin Sy stk = true)
    (hx : ProverAsm.Statement.Transcript.observed h x = ProverAsm.Statement.Transcript.observed sp x)
    (hlt : h.pending.length < 4) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PL rt S σ0 m0 T pool wp cell dtpoff sc a x kr sp bytes h g d)
      (gOf [(144, ldp 232)] (A.envAt k g st.data)) st' := by
  have hb := hA.p.1
  have hpr := hA.p.2.1
  have hla := hA.p.2.2
  have hfx := hA.fixed
  let env := A.envAt k g st.data
  let g' := gOf [(144, ldp 232)] env
  have hg : ∀ j, j ≠ 144 → g' j = g j := fun j h => cntσ_keep h
  have h3 : g 3 = reg m0 .rdx := hfx.regs .rdx
  have hps := ps_mem (m0 := m0) (a := a)
  have hnw3 : (reg m0 .rdx).toNat + 288 ≤ 2 ^ 64 := (region_ok hpre hps).1
  have hso := hm.sameOutside_within hA.wf hw
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hR : ∀ x, InLim env stk x → scratchRet m0 S x := fun x h =>
    E.stackLim_scratch hpre hS hAs hfx hb (by decide) h
  have hb' : Base m0 g' st'.data := Base.next (fun j hj => gOf_base (by decide) hj) hb (hm.df.trans hb.df)
  have hpr' := PR.stack hpre hpr hb'
      (fun j hj => hg j (by
        rcases hj with rfl | rfl | ⟨t, rfl⟩ | hj
        · decide
        · decide
        · fin_cases t <;> decide
        · omega))
      hso hk hR
  have hla' : LanesAt a g' := fun t j => by
    rw [hg _ (by have := t.isLt; have := j.isLt; omega)]
    exact hla t j
  /- the count: loaded from the `ProverState`'s sponge -/
  have hreg0 : env.regions[own 0]? = some (g 3, 288) := regions_some hA0
  obtain ⟨σ, -, -, -, -, ⟨pv, ⟨hfs, -⟩, -⟩, -⟩ := hpr.rt
  have hcnt : g' 144 = BitVec.ofNat 64 h.pending.length := by
    show env.load (own 0) 232 8 = _
    exact ProverAsm.Transcript.X64Tier.load_count (by rw [Env.base_eq hreg0, h3]; exact hfs)
  have h144 : (g' 144).toNat = h.pending.length := by
    rw [hcnt, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hown0 : ∀ x, InLim env [(own 0, 0, 288)] x → InRegions (a.regions m0) x := by
    intro x ⟨q, hq, b, sz, hrb, h1, h2⟩
    obtain rfl := List.mem_singleton.mp hq
    rw [hreg0] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    rw [h3] at h1 h2
    exact ⟨_, hps, (inRange_iff hnw3).mpr ⟨by simp only at h1; omega, by simp only at h2; omega⟩⟩
  refine pstep hpre hS hAs hBs hA hm hpc hok (by decide) (fun q hq => ?_) (fresh2_none hBl) ?_ ?_
    ⟨hpr', hla', hx, hlt, h144⟩
  · -- the writes: the stack, `IN_TASK`'s byte, the `ProverState`
    simp only [hAd, lims, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact .inr fun x h => .inl (task_dirty (hAt g) (hBt _) hBd (hg taskG (by decide)) h)
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr fun x h => .inr (.inr (hown0 x h))
    · exact .inr fun x ⟨q, hq, b, sz, hrb, _⟩ => by
        obtain rfl := List.mem_singleton.mp hq
        exact absurd (regions_lt (B := A) hrb) (by rw [hAl]; decide)
  · -- the alias: `ps` the region's base
    intro q hq
    rw [hBa] at hq
    simp only [psA, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    show g' 3 = _
    rw [Env.base_eq (show (B.envAt k g' st'.data).regions[own 0]? = _ from regions_some hB0),
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · -- the bound: `4 c < 13`
    intro q hq
    rw [hBb] at hq
    obtain rfl := List.mem_singleton.mp hq
    have hsh := ProverAsm.Transcript.X64Tier.shl_two (v := g' 144) (by omega)
    show ((Sym.bin .shl .W64 (.var 144) (.lit 2)).eval (B.envAt k g' st'.data)).toNat < 13
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount_lit .W64 2 (by decide)]
    rw [show (B.envAt k g' st'.data).vars 144 = g' 144 from rfl, hsh.2, BitVec.toNat_ofNat]
    omega

/-- **`cp → ln0`**: fewer than four scalars waiting, the lane store. -/
theorem cp_ln0 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) cp
      (fun g d => Base m0 g d ∧ PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes sp g d ∧ LanesAt a g) g st)
    (hm : Match (cp.envAt k g st.data) wkCp.S4 st'.data) (hpc : st'.pc = Host.addrOf (k + ln0.i))
    (hlt : sp.pending.length < 4) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) ln0
      (fun g d => Base m0 g d ∧ PL rt S σ0 m0 T pool wp cell dtpoff sc a (root a 0) kr sp bytes sp g d)
      (gOf [(144, ldp 232)] (cp.envAt k g st.data)) st' :=
  to_ln (A := cp) (B := ln0) hpre hS cut2_std ln_std rfl rfl rfl cut3_task rfl (by decide) ln_task (by decide) rfl
    rfl hA hm hpc
    okCpLn0 stkCp.1 rfl hlt

/-- **`dx0 → ln0`**: after `duplex`, no scalar waiting, the lane store. -/
theorem dx0_ln0 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) dx0
      (fun g d => Base m0 g d ∧ PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes (duplexed sp) g d ∧
        LanesAt a g ∧ sp.pending.length = 4) g st)
    (hm : Match (dx0.envAt k g st.data) wkDx0.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + ln0.i)) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) ln0
      (fun g d => Base m0 g d ∧
        PL rt S σ0 m0 T pool wp cell dtpoff sc a (root a 0) kr sp bytes (duplexed sp) g d)
      (gOf [(144, ldp 232)] (dx0.envAt k g st.data)) st' :=
  have h4 := hA.p.2.2.2
  to_ln (A := dx0) (B := ln0) hpre hS cut2_std ln_std rfl rfl rfl cut3_task rfl (by decide) ln_task (by decide)
    rfl rfl (hA.mapP fun h => ⟨h.1, h.2.1, h.2.2.1⟩) hm hpc okDx0Ln0 stkCp.2.2
    (ProverAsm.Transcript.X64Tier.observed_duplexed h4 _) (by rw [show (duplexed sp).pending = [] from rfl]; decide)


/-! ## A new region in a block -/

omit [Host] in
/-- The standard regions have bytes. -/
theorem baseRs_pos : ∀ p ∈ baseRs ++ constRs, 0 < p.2 := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · simp only [baseRs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hp
    exact consts_pos _ (List.getElem_mem _)

/-- A byte of a block a cut's new region may lie in: the runtime's at the entry, not data memory
then, in a block the call may free or a scratch's (outer memory but the stack's). -/
def OutH (σ0 : RtState) (m0 : MachineData) (T : Nat) (sc : Scratches) (a : ProductsArgs) (y : BitVec 64) : Prop :=
  σ0.own y ∨ Unm m0 y ∨ InRegions (freedB a) y ∨ InRegions (sc.blocks T) y

/-- **A new born region in a block** (`OutH`) of a standard cut `B` after a standard cut `A`, the base
ghosts kept: `Fresh2`'s, given its apartness from `B`'s regions past `IN_TASK`'s byte. The stack's
regions are in the entry's stack and `IN_TASK`'s byte is no block's (`stack_not_heapy`,
`task_not_heapy`); the other base regions are data memory at the entry, not outer memory
(`Std.old`, `At2.outer`). -/
theorem fresh_born (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} (hAs : Std A) (hBs : Std B)
    (hborn : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 24 ≤ r) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g g' : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H A (fun g d => Base m0 g d ∧ Q g d) g st)
    (hgg : ∀ j, BaseG j → g' j = g j) {d' : MachineData} (hb' : Base m0 g' d')
    (htask : (B.regions g')[24]? = some (g' taskG, 1)) (hgt : g' taskG = sc.tbs 0 + dtpoff)
    {r : Nat} (hrb : r ∈ B.born) {b : BitVec 64} {n : Nat} (hn : 0 < n)
    (hm : Mapped d'.dmem b n) (hnw : NoWrap b n) (hy : ∀ i < n, OutH σ0 m0 T sc a (b + BitVec.ofNat 64 i))
    (hown : ∀ r2 b2 n2, r2 ≠ r → 24 < r2 → (B.regions g')[r2]? = some (b2, n2) → Apart b n b2 n2) :
    Mapped d'.dmem b n ∧ NoWrap b n ∧
      (∀ r2 b2 n2, r2 ≠ r → (B.regions g')[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) →
        Apart b n b2 n2) ∧
      (r ∉ B.born → ∀ i < n, ¬Out σ0 S m0 T sc a (b + BitVec.ofNat 64 i)) ∧
      (r ∈ B.born → ∀ i < n, Out σ0 S m0 T sc a (b + BitVec.ofNat 64 i) ∨
        m0.dmem.get? (b + BitVec.ofNat 64 i) = none) := by
  have hfx' : Fixed m0 48 g' := hA.fixed.of_low fun j hj => hgg j (.inl (by omega))
  have hH : ∀ i < n, Heapy σ0 m0 T sc a (b + BitVec.ofNat 64 i) := fun i hi => by
    rcases hy i hi with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (freed_regions h)))
    · exact .inr (.inr (.inr h))
  have hO : ∀ i < n, Out σ0 S m0 T sc a (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i) :=
    fun i hi => by
      rcases hy i hi with h | h | h | h
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr (.inr (.inl h)))
      · exact .inl (.inr (.inr (.inr h)))
  refine ⟨hm, hnw, fun r2 b2 n2 hne hrb2 _ => ?_, fun h => absurd hrb h, fun _ i hi => ?_⟩
  · rcases Nat.lt_or_ge 24 r2 with h24 | h24
    · exact hown r2 b2 n2 hne h24 hrb2
    rcases Nat.lt_or_ge r2 24 with hlt | hge
    · have e := hBs.region g' hlt
      rw [hrb2] at e
      have hn2 : 0 < n2 := by
        cases hp : (baseRs ++ constRs)[r2]? with
        | none => rw [hp] at e; cases e
        | some p =>
          rw [hp] at e
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj e)
          exact baseRs_pos p (List.mem_of_getElem? hp)
      by_cases hst : r2 = 8 ∨ r2 = 9
      · exact LayoutTables.apart_of_sep (Q := Heapy σ0 m0 T sc a) hn hn2 hH fun i hi =>
          stack_not_heapy hpre hS hBs hfx' hb' (.inr hst) hrb2 hi
      · have eA : (A.envAt k g st.data).regions[r2]? = some (b2, n2) := by
          rw [show (A.envAt k g st.data).regions = A.regions g from rfl, ← Std.region_eq hAs hBs hgg hlt]
          exact hrb2
        refine LayoutTables.apart_of_sep (Q := fun y => Out σ0 S m0 T sc a y ∨ Unm m0 y) hn hn2 hO fun i hi h => ?_
        have hold := Std.old hpre hS hAs hborn hA hlt eA hi
        rcases h with h | h
        · exact hA.outer r2 b2 n2 eA (fun hr => by rcases hborn r2 hr with h' | h' | h' <;> omega) i hi h
        · unfold Unm at h
          rw [Option.isNone_iff_eq_none.mp h] at hold
          cases hold.1
    · obtain rfl : r2 = 24 := by omega
      rw [htask] at hrb2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb2)
      refine LayoutTables.apart_of_sep (Q := Heapy σ0 m0 T sc a) hn Nat.one_pos hH fun i hi => ?_
      obtain rfl : i = 0 := by omega
      rw [hgt, BitVec.add_zero]
      exact task_not_heapy hpre
  · rcases hO i hi with h | h
    · exact .inl h
    · exact .inr (Option.isNone_iff_eq_none.mp h)

/-! ## The lane store -/

omit [Host] in
/-- A limb's byte: byte `8 j + t` of the `E`. -/
theorem byteOf_limb (x : E) (j : Fin 3) {t : Nat} (ht : t < 8) :
    Sym.byteOf (x.limb j).lane.toBitVec t = x.toBytes.getD (8 * j.val + t) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [LayoutTables.E_toBytes_length]; omega),
    Option.getD_some, LayoutTables.E_limb_bytes x j t ht, ← NativeRustcProverX64.Transcript.Observe.getD_wordBytes _ ht,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, Option.getD_some]

/-- The proof's free bytes: its capacity (`240(ps)`) less its length (`256(ps)`). -/
abbrev freeS : Sym := .bin .sub .W64 (ldp 240) (ldp 256)

/-- **Fewer than 24 bytes free** (`cmpq $23; jbe`): the condition of the call of `do_reserve_and_handle`. -/
abbrev fullC : SBool := (SBool.cmp .ult .W64 freeS (.lit 23)).or (SBool.cmp .eq .W64 freeS (.lit 23))

/-- **At a push's head**, the root `x` sent next, `kr` after it: `PR` with the `ProverState`'s sponge
the one that observed `x`, its bytes not yet pushed; the roots' lanes; the proof's length (ghost 145)
and room for 24 more bytes (its capacity at `240(ps)`). -/
def PH [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (x : E)
    (kr : Script (List E × List E)) (sp : Sponge) (bytes : List UInt8) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  PR rt S σ0 m0 T pool wp cell dtpoff sc a (.send x kr) sp bytes (ProverAsm.Statement.Transcript.observed sp x) g d ∧
    LanesAt a g ∧ (g 145).toNat = (a.ps.proof ++ bytes).length ∧
    ∃ c, WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240) 8 c ∧ (a.ps.proof ++ bytes).length + 24 ≤ c

omit [Host] in
theorem pushσ_keep [Kraken.Labels] {env : Env} {gE j : Nat} (hj : j < 145) (hg : 145 < gE) :
    gOf (pushσ gE) env j = env.vars j := by
  have e : (pushσ gE).lookup j = none := by
    simp [pushσ, List.lookup, show (j == 145) = false by simp; omega, show (j == gE) = false by simp; omega]
  simp [gOf, sv, e, Sym.eval]

/-- **A lane store's push** (`ln → push`), with `c` scalars waiting and room for 24 bytes: the root
of tree `t` stored at lane `4 c` (`StoredAt`, `fsAt_stored_at`), so the `ProverState`'s sponge is the
one that observed it; the push's 24 bytes after the proof's (own region 1, born in the proof's block,
`fresh_born`). -/
theorem ln_push (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A P : Cut2} (hAs : Std A) (hPs : Std P) (hA0 : A.rs[own 0]? = some (3, 288)) (hAl : A.rs.length = 26)
    (hAd : A.dirty.tail = [(24, 0, 1)]) (hAt : ∀ g, (A.regions g)[24]? = some (g taskG, 1)) (hAb : A.born = [])
    {gE : Nat} (hgE : 145 < gE) (hkeys : KeepsBase (pushσ gE) = true) (hP0 : P.rs[own 0]? = some (3, 288)) (hP1 : P.rs[own 1]? = some (gE, 24))
    (hPl : P.rs.length = 27) (hPt : ∀ g, (P.regions g)[24]? = some (g taskG, 1)) (hPd : (24, 0, 1) ∈ P.dirty)
    (hPa : P.aliases.tail = psA ++ [(tail, own 1, 0)]) (hPb : P.bounds.drop 17 = []) (hPborn : own 1 ∈ P.born)
    {t : Fin 3} {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {h : Sponge}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PL rt S σ0 m0 T pool wp cell dtpoff sc a (root a t) (.send (root a t) kr) sp bytes h g d)
      g st)
    {c : Nat} (hc : (g 144).toNat = c) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + P.i)) (hst : StoredAt Sy (135 + 3 * t.val) c) (hw : writesWithin Sy lnLim = true)
    (hok : edgeOk2 (pushσ gE) A P 26 Sy lims = true) (hcond : fullC.eval (A.envAt k g st.data) = false) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) P
      (fun g d => Base m0 g d ∧ PH rt S σ0 m0 T pool wp cell dtpoff sc a (root a t) kr sp bytes g d)
      (gOf (pushσ gE) (A.envAt k g st.data)) st' := by
  have hb := hA.p.1
  obtain ⟨hpr, hla, hx, hlt, h144⟩ := hA.p.2
  have hfx := hA.fixed
  let env := A.envAt k g st.data
  let g' := gOf (pushσ gE) env
  have hg : ∀ j, j < 145 → g' j = g j := fun j hj => pushσ_keep hj hgE
  have h3 : g 3 = reg m0 .rdx := hfx.regs .rdx
  have hps := ps_mem (m0 := m0) (a := a)
  have hnw3 : (reg m0 .rdx).toNat + 288 ≤ 2 ^ 64 := (region_ok hpre hps).1
  have hso := hm.sameOutside_within hA.wf hw
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hreg0 : env.regions[own 0]? = some (g 3, 288) := regions_some hA0
  have hbase0 : env.base (own 0) = reg m0 .rdx := (Env.base_eq hreg0).trans h3
  /- the writes: the stack and the `ProverState`'s state -/
  have hR : ∀ y, InLim env lnLim y → scratchRet m0 S y ∨ InRange (reg m0 .rdx) 240 y := by
    intro y hy
    rcases inLim_append.mp hy with h | h
    · exact .inl (E.stackLim_scratch hpre hS hAs hfx hb (by decide) h)
    · obtain ⟨q, hq, b, sz, hrb, h1, h2⟩ := h
      obtain rfl := List.mem_singleton.mp hq
      rw [hreg0] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      rw [h3] at h1 h2
      exact .inr ((inRange_iff (by omega)).mpr ⟨by simp only at h1; omega, by simp only at h2; omega⟩)
  /- the `ProverState` past its state: kept -/
  have hpsR : ∀ i < 24, ¬InLim env lnLim (reg m0 .rdx + BitVec.ofNat 64 240 + BitVec.ofNat 64 i) := by
    intro i hi hr
    rw [addr_add] at hr
    exact (hR _ hr).elim (regions_not_stack hpre ⟨_, hps, inRange_add_self (by show 240 + i < 288; omega)⟩)
      (not_inRange_past (by omega) (by omega))
  obtain ⟨σ, -, -, -, -, ⟨pv, ⟨hfs, hpf, -, -, -, -, hdj⟩, hprov, -⟩, -⟩ := hpr.rt
  have hlen := hpf.1.2.2.2
  have hcap : pv.cap.toNat < 2 ^ 64 := pv.cap.isLt
  have hpf' := ProverAsm.Transcript.X64Tier.VecHdrAt.keep hpf.1 hso hpsR
  /- the loads: the capacity, the pointer and the length, before and after -/
  have hloads : ∀ {d : MachineData} {B : Cut2} {g0 : Nat → BitVec 64},
      (B.envAt k g0 d).base (own 0) = reg m0 .rdx →
      TranscriptTier.VecHdrAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240) pv (a.ps.proof ++ bytes).length →
      (B.envAt k g0 d).load (own 0) 240 8 = pv.cap ∧ (B.envAt k g0 d).load (own 0) 248 8 = pv.ptr ∧
        (B.envAt k g0 d).load (own 0) 256 8 = BitVec.ofNat 64 (a.ps.proof ++ bytes).length := by
    intro d B g0 hb0 hv
    obtain ⟨h0, h8, h16, -⟩ := hv
    rw [← hb0] at h0 h8 h16
    rw [BitVec.add_assoc, show BitVec.ofNat 64 240 + 8#64 = BitVec.ofNat 64 248 from rfl] at h8
    rw [BitVec.add_assoc, show BitVec.ofNat 64 240 + 16#64 = BitVec.ofNat 64 256 from rfl] at h16
    refine ⟨?_, ?_, ProverAsm.Transcript.X64Tier.load_of_wordAt h16⟩
    · rw [ProverAsm.Transcript.X64Tier.load_of_wordAt h0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [ProverAsm.Transcript.X64Tier.load_of_wordAt h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨lc, lp, ll⟩ := hloads (B := A) (g0 := g) (d := st.data) hbase0 hpf.1
  /- the room: 24 bytes free -/
  have hroom : (a.ps.proof ++ bytes).length + 24 ≤ pv.cap.toNat := by
    simp only [ldp, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64,
      Bool.or_eq_false_iff] at hcond
    rw [show env.load (own 0) 240 8 = pv.cap from lc, show env.load (own 0) 256 8 = _ from ll] at hcond
    obtain ⟨h1, h2⟩ := hcond
    have hsub := ProverAsm.Commit.X64.toNat_sub_ofNat (x := pv.cap) hlen
    have h1' : ¬(pv.cap - BitVec.ofNat 64 (a.ps.proof ++ bytes).length).toNat < 23 := by
      intro hlt'
      rw [BitVec.ult, decide_eq_false_iff_not] at h1
      exact h1 hlt'
    have h2' : (pv.cap - BitVec.ofNat 64 (a.ps.proof ++ bytes).length).toNat ≠ 23 := by
      intro he
      rw [beq_eq_false_iff_ne] at h2
      exact h2 (BitVec.eq_of_toNat_eq (by rw [he]; rfl))
    rw [hsub] at h1' h2'
    omega
  /- the state after the store: the sponge that observed the root -/
  have hfs' : TranscriptTier.FsAt st'.data.dmem (reg m0 .rdx) (ProverAsm.Statement.Transcript.observed sp (root a t)) := by
    have := ProverAsm.Transcript.X64Tier.fsAt_stored_at (o := 0) (x := root a t) hm hA.wf hreg0 (by decide)
      (by rw [BitVec.add_zero, h3]; exact hfs) (h144.symm.trans hc) (by omega)
      (fun j hj => by simpa only [Nat.zero_add, ldp] using hst j hj)
      (fun u hu => by
        show Sym.byteOf (g (135 + 3 * t.val + (0 : Fin 3).val)) u = _
        rw [hla t 0, byteOf_limb _ 0 hu, show 8 * (0 : Fin 3).val + u = u by simp])
      (fun u hu => by
        show Sym.byteOf (g (135 + 3 * t.val + (1 : Fin 3).val)) u = _
        rw [hla t 1, byteOf_limb _ 1 hu, show 8 * (1 : Fin 3).val + u = 8 + u by simp])
      (fun u hu => by
        show Sym.byteOf (g (135 + 3 * t.val + (2 : Fin 3).val)) u = _
        rw [hla t 2, byteOf_limb _ 2 hu, show 8 * (2 : Fin 3).val + u = 16 + u by simp])
    rwa [BitVec.add_zero, h3, hx] at this
  have hb' : Base m0 g' st'.data := Base.next (fun j hj => gOf_base hkeys hj) hb (hm.df.trans hb.df)
  have hpr' := PR.frame hpre hpr hb'
      (fun j hj => hg j (by
        rcases hj with rfl | rfl | ⟨t, rfl⟩ | hj
        · decide
        · decide
        · fin_cases t <;> decide
        · omega))
      hso hk (fun y h => (hR y h).imp_right (sponge_arg hpre)) hpr.rest fun σ' hp =>
        PsAt.frame hpre hp hso hk hR hfs'
  have hla' : LanesAt a g' := fun t j => by
    rw [hg _ (by have := t.isLt; have := j.isLt; omega)]
    exact hla t j
  have h145 : g' 145 = BitVec.ofNat 64 (a.ps.proof ++ bytes).length := ll
  have hgE' : g' gE = pv.ptr + BitVec.ofNat 64 (a.ps.proof ++ bytes).length := by
    show (sv (pushσ gE) gE).eval env = _
    rw [show sv (pushσ gE) gE = .bin .add .W64 (ldp 248) (ldp 256) by
      simp [sv, pushσ, List.lookup, show (gE == 145) = false by simp; omega]]
    simp only [ldp, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show env.load (own 0) 248 8 = pv.ptr from lp, show env.load (own 0) 256 8 = _ from ll]
  /- the push's 24 bytes: in the proof's block -/
  have hc0 : pv.cap ≠ 0 := fun h0 => by rw [h0] at hroom; simp at hroom
  have hblk : (pv.ptr, 1 * pv.cap.toNat) ∈ pv.block 1 := by
    simp only [TranscriptTier.VecHdr.block]
    split
    · exact absurd ‹_› hc0
    · exact List.mem_singleton_self _
  obtain ⟨-, hmB, hnwB⟩ := hpf.2.1 _ hblk
  have hle : (a.ps.proof ++ bytes).length + 24 ≤ 1 * pv.cap.toNat := by omega
  have hy : ∀ i < 24, OutH σ0 m0 T sc a (pv.ptr + BitVec.ofNat 64 (a.ps.proof ++ bytes).length + BitVec.ofNat 64 i) := by
    intro i hi
    rw [addr_add]
    rcases hprov with he | hh
    · have hm' : (pv.ptr, 1 * pv.cap.toNat) ∈ freedB a := List.mem_append_right a.taken (he ▸ hblk)
      exact .inr (.inr (.inl ⟨_, hm', inRange_add_self (show (a.ps.proof ++ bytes).length + i < 1 * pv.cap.toNat by
        omega)⟩))
    · rcases ((hh _ hblk).2.2 ((a.ps.proof ++ bytes).length + i) (by show _ < 1 * pv.cap.toNat; omega)).1 with h | h | ⟨r, hr, hxr⟩
      · exact .inl h
      · exact .inr (.inl h)
      · simp only [List.mem_append] at hr
        rcases hr with (hr | hr) | hr
        · exact .inr (.inr (.inl ⟨r, List.mem_append_left _ hr, hxr⟩))
        · exact .inr (.inr (.inl ⟨r, List.mem_append_right _ hr, hxr⟩))
        · exact .inr (.inr (.inr ⟨r, hr, hxr⟩))
  have hapPs : Apart (pv.ptr + BitVec.ofNat 64 (a.ps.proof ++ bytes).length) 24 (reg m0 .rdx) 288 := by
    have hb' : (pv.ptr, 1 * pv.cap.toNat) ∈ ({ a.ps.heap with proof := pv } : TranscriptTier.PsHeap).blocks :=
      List.mem_append_left _ (List.mem_append_left _ hblk)
    have hap := (List.pairwise_cons.mp hdj.2).1 _ hb'
    refine LayoutTables.apart_of_sep (Q := InRange pv.ptr (1 * pv.cap.toNat)) (by decide) (by decide)
      (fun i hi => by rw [addr_add]; exact inRange_add_self (by omega)) fun i hi hx' =>
        not_both hnw3 hnwB hap (inRange_add_self hi) hx'
  have hown0 : ∀ y, InLim env [(own 0, 0, 288)] y → InRegions (a.regions m0) y := by
    intro y ⟨q, hq, b, sz, hrb, h1, h2⟩
    obtain rfl := List.mem_singleton.mp hq
    rw [hreg0] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    rw [h3] at h1 h2
    exact ⟨_, hps, (inRange_iff hnw3).mpr ⟨by simp only at h1; omega, by simp only at h2; omega⟩⟩
  refine pstep hpre hS hAs hPs hA hm hpc hok hkeys (fun q hq => ?_) ?_ ?_ ?_
    ⟨hpr', hla', by show (g' 145).toNat = _; rw [h145, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], pv.cap.toNat, hpf'.1, hroom⟩
  · -- the writes: the stack, `IN_TASK`'s byte, the `ProverState`
    simp only [hAd, lims, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact .inr fun x h => .inl (task_dirty (hAt g) (hPt _) hPd (hg taskG (by decide)) h)
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr fun x h => .inr (.inr (hown0 x h))
    · exact .inr fun x ⟨q, hq, b, sz, hrb, _⟩ => by
        obtain rfl := List.mem_singleton.mp hq
        exact absurd (regions_lt (B := A) hrb) (by rw [hAl]; decide)
  · -- the push's 24 bytes: new, in the proof's block
    intro r hr b n hrb
    have hr26 : r = own 1 := by have := regions_lt (B := P) hrb; rw [hPl] at this; unfold own; omega
    subst hr26
    rw [regions_some hP1] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    rw [show gOf (pushσ gE) (A.envAt k g st.data) gE = _ from hgE']
    exact fresh_born hpre hS hAs hPs (fun r hr => by rw [hAb] at hr; cases hr) hA (fun j hj => gOf_base hkeys hj) hb'
      (hPt _) (by rw [hg taskG (by decide)]; exact hpr.task) hPborn (by decide)
      (fun i hi => hk _ (hmB.shift hle i hi)) (hnwB.shift hle (by decide)) hy (fun r2 b2 n2 hne h24 hrb2 => by
        have hl := regions_lt (B := P) hrb2
        rw [hPl] at hl
        obtain rfl : r2 = own 0 := by unfold own at hne ⊢; omega
        rw [regions_some hP0] at hrb2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb2)
        rw [hg 3 (by decide), h3]
        exact hapPs)
  · -- the aliases: `ps` the region's base, the proof's end own region 1's
    intro q hq
    rw [hPa] at hq
    simp only [psA, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    have hb0' : (P.envAt k g' st'.data).base (own 0) = reg m0 .rdx := by
      rw [Env.base_eq (show (P.envAt k g' st'.data).regions[own 0]? = _ from regions_some hP0), hg 3 (by decide), h3]
    rcases hq with rfl | rfl
    · show g' 3 = _
      rw [Env.base_eq (show (P.envAt k g' st'.data).regions[own 0]? = _ from regions_some hP0),
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · obtain ⟨-, lp', -⟩ := hloads hb0' hpf'
      show (Sym.bin .add .W64 (.load (own 0) 248 8) (.var 145)).eval (P.envAt k g' st'.data) = _
      rw [Env.base_eq (show (P.envAt k g' st'.data).regions[own 1]? = _ from regions_some hP1),
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [lp', show (P.envAt k g' st'.data).vars 145 = g' 145 from rfl, h145, hgE']
  · intro q hq
    rw [hPb] at hq
    cases hq

end

end

end ProverAsm.Bus.X64.Products.R
