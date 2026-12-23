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
  that writes only the stack, the count loaded at the edge (`cp_ln0`, `dx0_ln0`).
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
  have hnt : ∀ x, InRange (reg m0 .rdx) 240 x → InRegions (a.regions m0) x ∧ ¬InRegions a.taken x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hx
    exact ⟨⟨_, hps, inRange_add_self (by show i < 288; omega)⟩, fun ⟨r, hr, hxr⟩ =>
      (ps_apart hpre).2 i (by omega) ⟨r, List.mem_append_left _ hr, hxr⟩⟩
  refine ⟨⟨hso2.mono fun x h => ?_, fun x h => .inl (callee_out hpre hSd hb.loc hr h),
      fun r b n hbr i hi => E.callee_apart hpre hSd hcpS hA hr (fun r hr h8 h9 => by
        simp only [cp, cut3, cut2, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hr
        omega) hbr hi, hk2, hsv2⟩,
    fresh2_none (by decide), ?_, ?_, hdf2,
    PR.frame hpre hpr (Base.next (fun _ _ => rfl) hb hdf2) (fun _ _ => rfl) hso hk
      (fun x h => (hR x h).imp_right (hnt x)) hpr.rest fun σ' hp =>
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

end

end

end ProverAsm.Bus.X64.Products.R
