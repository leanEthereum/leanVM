module

public import ProverAsm.Bus.X64.Balance.Decompose.KCall
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Forms.StepA
import ProverAsm.Bus.X64.Balance.Forms.StepS
import ProverAsm.Bus.X64.Balance.Stops
import ProverAsm.Bus.X64.Balance.Edge
import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `prove_balance`'s jobs loop: the point's copy allocated

After `send` (`cJs s`), at `κ > 0` the code allocates the claim's point, `24 κ` bytes aligned to 8
(`__rust_alloc`, 5290), and returns at `cJa s`. On a null result it calls `handle_alloc_error` (5430), an allocation
failure, a stop. Otherwise the block is new, live and apart from every block the side keeps; from `cJa s` on it is
among the written blocks (`ptW`), with the jobs' (`jpW`). `cJs_alloc`: `PJs s j` to `PJa s j` at `cJa s`.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverX64V3Clmul.Bus.LeafProveBalance
open ProverAsm.Commit.X64 (toNat_sub_ofNat unm_of_kept)

@[expose] public section

/-- **The point's copy's block**: `24 κ` bytes (ghost 141) at ghost 147, none at `κ = 0`. -/
def ptW (g : Nat → BitVec 64) : List (BitVec 64 × Nat) := if g 141 = 0 then [] else [(g 147, 24 * (g 141).toNat)]

/-- **The written blocks from the point's copy on**: the jobs' and the point's copy's. -/
def jpW (g : Nat → BitVec 64) : List (BitVec 64 × Nat) := jobsW g ++ ptW g

theorem ptW_ghosts {g g' : Nat → BitVec 64} (h141 : g' 141 = g 141) (h147 : g' 147 = g 147) : ptW g' = ptW g := by
  rw [ptW, ptW, h141, h147]

theorem ptW_zero {g : Nat → BitVec 64} (h : g 141 = 0) : ptW g = [] := by
  unfold ptW; split
  · rfl
  · contradiction

theorem ptW_pos {g : Nat → BitVec 64} (h : g 141 ≠ 0) : ptW g = [(g 147, 24 * (g 141).toNat)] := by
  unfold ptW; split
  · contradiction
  · rfl

/-- `JmF` on ghosts that agree from 78 to 146 but 147, and at 148. -/
theorem JmF.ghosts [Kraken.Labels] {m0 : MachineData} {a : BalanceArgs} {s j : Nat} {r : List E × E × List E}
    {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {d : MachineData} (hs : s < 3)
    (hg : ∀ i, 78 ≤ i → i < 149 → i ≠ 147 → g' i = g i) (h : JmF m0 a s j r cs L g d) : JmF m0 a s j r cs L g' d := by
  obtain ⟨cs0, ⟨hb, h142, h141, hc, hk, h148⟩, hv⟩ := h
  refine ⟨cs0, ⟨JbF.keep (fun i hi => ?_) rfl hb, by rw [hg 142 (by omega) (by omega) (by omega)]; exact h142,
    by rw [hg 141 (by omega) (by omega) (by omega)]; exact h141, hc, hk,
    by rw [hg 148 (by omega) (by omega) (by omega)]; exact h148⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact hg _ (by omega) (by omega) (by omega)
  · rw [hg 144 (by omega) (by omega) (by omega), hg 145 (by omega) (by omega) (by omega),
      hg 146 (by omega) (by omega) (by omega)]
    exact hv

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)

/-- **The point's copy allocated**: `PJs`'s facts, `κ` (ghost 141) nonzero, the copy (147) nonzero and 8-aligned. -/
def JaF (s j : Nat) (r : List E × E × List E) (cs : List ColumnClaim) (L : List (BitVec 64 × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  JmF m0 a s j r cs L g d ∧ g 141 ≠ 0 ∧ g 147 ≠ 0 ∧ (g 147).toNat % 8 = 0

/-- **After `__rust_alloc`** (`cJa s`): a null result, or the point's copy's block among the written ones. -/
def PJa (s j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 147 = 0 ∨ PSideG rt S σ0 m0 a s (fun r => jobsRun a r s j) claimsW jpW (sentJ a s j) (JaF m0 a s j) g d

end

/-! ## Facts the walks read -/

/-- **A new range is none of the blocks**: its first byte the runtime's or not data memory, theirs neither. -/
theorem not_mem_blocks {σ0 : RtState} {m0 : MachineData} {σ : RtState} {d : MachineData}
    {L : List (BitVec 64 × Nat)} (hB : Blocks σ0 m0 σ d L) {x : BitVec 64 × Nat}
    (hx : σ.own x.1 ∨ (d.dmem.get? x.1).isNone) : x ∉ L := fun hxL => by
  obtain ⟨hpos, hnb, -⟩ := hB.2 x hxL
  have h0 := hnb.2.2 0 hpos
  have hm := hnb.1 0 hpos
  rw [BitVec.add_zero] at h0 hm
  rcases hx with hx | hx
  · exact h0.2 hx
  · rw [Option.isNone_iff_eq_none.mp hx] at hm; cases hm

/-- **The blocks with a new one among them** have no duplicates. -/
theorem nodup_insert {σ0 : RtState} {m0 : MachineData} {σ : RtState} {d : MachineData}
    {A B L : List (BitVec 64 × Nat)} (hB : Blocks σ0 m0 σ d (A ++ B ++ L)) {x : BitVec 64 × Nat}
    (hx : σ.own x.1 ∨ (d.dmem.get? x.1).isNone) : (A ++ [x] ++ B).Nodup := by
  have hs : (A ++ B).Sublist (A ++ B ++ L) := List.sublist_append_left _ _
  have hAB : Blocks σ0 m0 σ d (A ++ B) := ⟨hB.1.sublist hs, fun y hy => hB.2 y (hs.subset hy)⟩
  rw [List.append_assoc, List.singleton_append]
  refine List.nodup_middle.mpr (List.nodup_cons.mpr ⟨not_mem_blocks hAB hx, nodup_of_apart hAB.1 fun y hy =>
    (hAB.2 y hy).1⟩)

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {a : BalanceArgs}

/-- **`κ` within `ζ`**: the side's `ζ` (ghost 55) in memory, `κ` (141) at most its length. -/
theorem PSideG.zeta {s : Nat} {R : List E × E × List E → Script (List (Array BusForm) × List ColumnClaim)}
    {C W : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {O : TrMod}
    {Q : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {d : MachineData} (hP : PSideG rt S σ0 m0 a s R C W O Q g d)
    (hQ : ∀ r cs L, Q r cs L g d → (g 141).toNat ≤ r.2.2.length) :
    ∃ zeta : List E, EsAt d.dmem (g 55) zeta ∧ (g 141).toNat ≤ zeta.length :=
  let ⟨_, _, _, _, _, _, _, _, zeta, _, _, _, hS, _, _, _, _, _, _, _, _, _, _, _, _, _, hq⟩ := hP
  ⟨zeta, hS.1, hQ _ _ _ hq⟩

omit [Kraken.Labels] in
theorem JmF.kappa [Kraken.Labels] {m0 : MachineData} {a : BalanceArgs} {s j : Nat} {r : List E × E × List E}
    {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData}
    (h : JmF m0 a s j r cs L g d) : (g 141).toNat ≤ r.2.2.length := by
  obtain ⟨cs0, ⟨-, -, h141, -, hk, -⟩, -⟩ := h
  rw [h141]
  exact hk

end

/-- **`24 κ` bytes** (`ptBytes`) when they fit. -/
theorem ptBytes_eval [Kraken.Labels] {env : Env} (h : 24 * (env.vars 141).toNat < 2 ^ 64) :
    (ptBytes.eval env).toNat = 24 * (env.vars 141).toNat := by
  have e : ptBytes.eval env = env.vars 141 * 24#64 := by
    show env.vars 141 * BitVec.ofNat 64 8 + env.vars 141 * BitVec.ofNat 64 8 * BitVec.ofNat 64 2 = _
    rw [BitVec.mul_assoc, ← BitVec.mul_add]
    rfl
  rw [e, BitVec.toNat_mul, Nat.mod_eq_of_lt (by rw [Nat.mul_comm]; exact h), Nat.mul_comm]
  rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **A side's facts across a leaf that writes only the frame below the pushes**, from a cut whose region 0 is the
frame, when its own facts survive a memory that keeps its blocks; on any ghosts `g0`. -/
theorem PSideG.leaf (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat} (hs : s ≤ 3)
    {R : List E × E × List E → Script (List (Array BusForm) × List ColumnClaim)}
    {C W : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {O : TrMod}
    {Q : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    (hQ : ∀ r cs L g (d d' : MachineData), (∀ x ∈ W g ++ C g ++ L, NoWrap x.1 x.2) →
      (∀ q, InBlk (W g ++ C g ++ L) q → d'.dmem.get? q = d.dmem.get? q) → Q r cs L g d → Q r cs L g d')
    {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A P g st)
    {g0 : Nat → BitVec 64} (hP : PSideG rt S σ0 m0 a s R C W O Q g0 st.data)
    (h0 : A.rs[0]? = some (17, fsz + 72)) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hw : writesWithin Sy [(0, 0, fsz)] = true) :
    PSideG rt S σ0 m0 a s R C W O Q g0 st1.data :=
  have hchg : ∀ p, st1.data.dmem.get? p ≠ st.data.dmem.get? p → scratchRet m0 S p := fun p hne =>
    (frame_lim h hS hA h0 (Classical.byContradiction fun hn => hne (hm.sameOutside_within hA.wf hw p hn))).1
  PSideG.keep h hs hP (by rw [hm.df]; exact hP.1)
    (fun p hp => (leaf_kept h hS hA h0 hm hw (input_facts h hp).2.1).trans (hP.2.1 p hp))
    (fun σ hrt => rtAt_leafW h hS hA h0 hm hw hrt) (hm.kept_ro hA.wf) hchg (fun _ _ => rfl) rfl rfl
    fun _ _ _ _ _ hB hLk hq => hQ _ _ _ _ _ _ hB.nw hLk hq

omit [Host] in
theorem cJs_rs (s : Nat) : (cJs s).rs = c0.rs ++ [] := rfl

/-- **A byte of a region of a jobs loop cut with no regions of its own**: data memory at the entry, not where the
blocks come from, not outer memory; off the entry's stack but the frame's (region 0). -/
theorem jcut_bytes (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {B : Cut2}
    (hrs : B.rs = c0.rs ++ []) (hlab : B.labels = c0.labels) (hborn : B.born = [])
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H B P g st) {d : MachineData}
    {r : Nat} {b : BitVec 64} {n : Nat} (hb : (B.envAt k g d).regions[r]? = some (b, n)) :
    ∀ i < n, (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬(widen a σ0).own (b + BitVec.ofNat 64 i) ∧
      ¬Out σ0 S pool wp T sc a m0 (b + BitVec.ofNat 64 i) ∧ (r = 0 ∨ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) := by
  have hb' : (B.regions g)[r]? = some (b, n) := hb
  intro i hi
  have hout : ¬Out σ0 S pool wp T sc a m0 (b + BitVec.ofNat 64 i) :=
    hA.outer r b n hb' (by rw [hborn]; simp) i hi
  rcases Nat.lt_or_ge r 7 with h7 | h7
  · rcases c0_reg h hA hrs hlab h7 hb' with ⟨rfl, rfl, rfl⟩ | ⟨-, he⟩
    · obtain ⟨hm, hn, -⟩ := frame_entry h hS hi
      exact ⟨hm, fun ho => ho.elim hn fun hp => hout (pb_out h hS hp), hout, .inl rfl⟩
    · obtain ⟨hm, hn, hsc⟩ := he i hi
      exact ⟨hm, fun ho => ho.elim hn fun hp => hout (pb_out h hS hp), hout, .inr hsc⟩
  · rw [Cut.regions_get, List.getElem?_eq_none (by rw [hrs, c0_rs]; simp; omega)] at hb'
    cases hb'

/-- **`__rust_alloc` of the point's copy** (5290): from `cJs s` at `κ > 0`, `24 κ` bytes aligned to 8, after the
call at `cJa s` with the result at ghost 147; `PJs s j` to `PJa s j`. -/
theorem cJs_alloc (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) (hral : RustAllocSpec rt Sr)
    {s j : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJs s) (PJs rt S σ0 m0 a s j) g st)
    {lf : Leaf} (hok : leafOk (cJs s) (.callTo (cbA s)) lf = true) {st1 : MachineState}
    (hl : lf.Holds ((cJs s).envAt k g st.data) k st1) (hstop : lf.stop = .call rustAllocLabel 5291)
    (h141 : g 141 ≠ 0) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJa s)
      (PJa rt S σ0 m0 a s j) g' st2) st1 := by
  have hS : fsz ≤ S := by omega
  obtain ⟨-, -, -, hrsp⟩ := leafOk_call_low hok
  have hws : lf.S.mem = [⟨0, 0, 8, .retAddr⟩] := leafOk_call_ws (c := cbA s) rfl hok
  have hσ := leafOk_call_sigma (c := cbA s) rfl hok
  have hm := hl.1
  have h0 : (cJs s).rs[0]? = some (17, fsz + 72) := rfl
  have hrsp1 := call_rsp hA h0 hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hw : writesWithin lf.S [(0, 0, fsz)] = true := by unfold writesWithin; rw [hws]; decide
  have hP1 : PJs rt S σ0 m0 a s j g st1.data :=
    PSideG.leaf (R := fun r => jobsRun a r s j) (C := claimsW) (W := jobsW) (O := sentJ a s j) (Q := JmF m0 a s j)
      h hS (s := s) (by omega) (fun _ _ _ _ _ _ hnw hk hq => JmF.frame hnw hk hq) hA hA.p h0 hm hw
  obtain ⟨hdf1, hin1, hag1, σ, hPI⟩ := id hP1
  have hrt1 := hPI.1
  have hk01 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  -- the size: `24 κ`, `κ` within `ζ`
  obtain ⟨zeta, hz, hκ⟩ := hP1.zeta fun _ _ _ hq => JmF.kappa hq
  have hκ64 : 24 * (g 141).toNat < 2 ^ 64 := by
    have := hz.1
    unfold NoWrap at this
    have hpos : (g 141).toNat ≠ 0 := fun he => h141 (BitVec.eq_of_toNat_eq he)
    omega
  have hrdi : (reg st1.data .rdi).toNat = 24 * (g 141).toNat := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (leafOk_call_arg hok (c := cbA s) (v := ptBytes) (by simp [cbA]))]
    exact ptBytes_eval hκ64
  have hrsi : (reg st1.data .rsi).toNat = 8 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ (leafOk_call_arg hok (c := cbA s) (v := .lit 8)
      (by simp [cbA]))]
    rfl
  have hpos : 0 < 24 * (g 141).toNat := by
    have : (g 141).toNat ≠ 0 := fun he => h141 (BitVec.eq_of_toNat_eq he)
    omega
  have hpre : RtPre rt Sr σ st1.data ∧ 0 < (reg st1.data .rdi).toNat ∧ PowTwo (reg st1.data .rsi).toNat ∧
      st1.data.df = false :=
    ⟨callee_rtPreW h hSr hrsp1 hk01 hrt1, by rw [hrdi]; exact hpos, by rw [hrsi]; exact ⟨3, rfl⟩, hdf1⟩
  have he : callEntry ((cJs s).envAt k g st.data) lf.stop = some (Kraken.Labels.label! rustAllocLabel) := by
    rw [hstop]; rfl
  refine (Balance.At2.callStep (Stp := fun _ => False) hA hok hl he
    (Qc := fun m m' => (∃ σ', Allocated rt Sr σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      fun p => p.toNat % (reg m .rsi).toNat = 0) ∧ m'.df = false)
    (fun m hm => (hral σ m hm).mono fun _ h => .inl h) hpre
    (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ False ∨ (st1.data.dmem.get? q).isNone)
    (H' := Hp σ0 m0) (P' := PJa rt S σ0 m0 a s j) (fun _ _ h => .inl h) fun st2 hq2 => ?_).mono
    fun _ h => h.elim (fun h => ⟨_, h⟩) False.elim
  obtain ⟨⟨σ', hpost, hres⟩, hdf2⟩ := hq2
  have hcall := rt_call_eff_mixW (B := cJa s) (g' := (cbA s).ghosts (cJs s) lf.S ((cJs s).envAt k g st.data) st2.data)
    (p := 7) h hSr hA h0 hrsp1 hk1 hrt1 hpost (Gx := fun _ => False) (clim := []) (fun _ hq => hq.elim)
    (fun _ hq => hq.elim) (fun _ _ _ _ _ _ hc => hc)
    (fun r b' n hr t ht => by
      obtain ⟨hm0, hno', -, hsc⟩ := jcut_bytes h hS (cJs_rs s) rfl rfl hA hr t ht
      exact ⟨entry_not_ownW hrt1 hm0 (fun ho => hno' (.inl ho)) (fun hp => hno' (.inr hp)), hsc⟩)
  -- the ghosts after the call: 147 the result, the others as they were
  set g' := (cbA s).ghosts (cJs s) lf.S ((cJs s).envAt k g st.data) st2.data with hg'
  have gv : g' = gC [] [(.rax, 147)] [] ((cJs s).envAt k g st.data) st2.data := by
    rw [hg']
    show gC (sigmaOf (cJs s) (cbA s).B lf.S (exOf (cbA s).res (cbA s).resM)) (cbA s).res (cbA s).resM _ _ = _
    rw [hσ]
    rfl
  have gne : ∀ i, i ≠ 147 → g' i = g i := fun i hi => by
    rw [gv]; exact gC_keep (Ne.symm hi) (fun _ hq => by cases hq) _ _
  have g147 : g' 147 = reg st2.data .rax := by rw [gv]; exact gC_res [] 147 _ _
  refine ⟨hcall, fun q hq => by simp [cbA] at hq,
    fresh2_none (by show (cJa s).rs.length ≤ 7; rw [show (cJa s).rs = c0.rs ++ [] from rfl, c0_rs]; decide),
    fun q hq => by simp [cbA, cJa, jCut] at hq, fun q hq => alignD_ok h hS (region0 (c := cJa s) rfl
      ((gne 17 (by decide)).trans (base17 hA))) q hq, ?_⟩
  -- the side's facts: a null result, or the new block among the written ones
  by_cases hz0 : reg st2.data .rax = 0
  · exact .inl (g147.trans hz0)
  rcases hres with ⟨hz', -⟩ | ⟨-, hhd, hal, hlive⟩
  · exact absurd hz' hz0
  rw [hrdi] at hhd hlive
  rw [hrsi] at hal
  have h141' : g' 141 = g 141 := gne 141 (by decide)
  have hpt : ptW g' = [(reg st2.data .rax, 24 * (g 141).toNat)] := by
    rw [ptW_pos (by rw [h141']; exact h141), g147, h141']
  have hjw : jobsW g' = jobsW g := jobsW_ghosts (gne 82 (by decide)) (gne 84 (by decide))
  have hcw : claimsW g' = claimsW g := claimsW_ghosts (gne 34 (by decide)) (gne 35 (by decide))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, L1, -, -, -, hB1, -⟩ := id hPI
  have hsrc0 := (hhd.2.2 0 hpos).1
  rw [BitVec.add_zero] at hsrc0
  refine .inr (PSideG.call h hSr (by omega) hPI hin1 hag1 hdf2 hrsp1 hpost (X := []) (W' := jpW) (C' := claimsW)
    (fun _ hx => nomatch hx) (fun _ hq => hq.elim) (fun _ hq => hq.elim)
    (fun x hx _ => by rw [hlive]; exact List.mem_cons_of_mem _ hx) ?_ ?_ (fun i hi _ _ _ => gne i (by omega)) ?_ ?_)
  · -- no block twice
    rw [jpW, hpt, hjw, hcw]
    exact nodup_insert hB1 (hsrc0.imp_right fun hc => hc.elim id False.elim)
  · intro x hx
    rw [jpW, hpt, hjw, hcw, List.mem_append, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx
    · exact .inl ⟨List.mem_append_left _ hx, fun h => nomatch h⟩
    · refine .inr ⟨hpos, by rw [hlive]; exact List.mem_cons_self, fun i hi => ?_⟩
      exact ((hhd.2.2 i hi).1.imp_right fun hc => hc.imp_right False.elim)
    · exact .inl ⟨List.mem_append_right _ hx, fun h => nomatch h⟩
  · intro cs L hB hLk hC
    rw [hcw]
    exact (ClaimsInP.keep hB.right_mid.nw (fun q hq => hLk q (by rw [List.append_assoc]; exact hq.right)
      fun hx => not_inBlk_nil hx) (fun _ h => List.mem_append_right _ h) hC).ghosts
      (gne 34 (by decide)) (gne 35 (by decide)) (gne 36 (by decide))
  · intro r cs L _ hB hLk hq
    refine ⟨JmF.ghosts hs (fun i _ _ hi => gne i hi) (JmF.frame hB.nw (fun q hq => hLk q hq fun hx => not_inBlk_nil hx)
      hq), by rw [h141']; exact h141, by rw [g147]; exact hz0, by rw [g147]; exact hal⟩

end

end

end ProverAsm.Bus.X64.Balance.Decompose
