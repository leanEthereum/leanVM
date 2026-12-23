module

public import ProverAsm.Layout.X64.Build.S4Loop
public import ProverAsm.Layout.X64.Build.FillReads
public import ProverAsm.Model.Witness.Columns.Facts

/-!
# The tables' loop (S4): a table's fill

From `cPd t`, table `t`'s `fill` (`Table::fill`, `TableFillSpec`), back at `cFl t` (`fill4`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Tables (TableKind)
open ProverAsm.Model.Witness.Columns (Buf Win Bufs tableWin)
open ProverX64V3Clmul.Prove.CpuProveExecution
open LeanVM.Protocol.Verifier (tableWidths keccakIn keccakOut)

set_option Elab.async false

@[expose] public section

/-- Table `t`'s windows at its fill's call: window `i`'s address in the windows at `wa` (`winAddr`) and its length,
the model's. -/
def winsOf (d : DataMem) (wa : BitVec 64) (wins : Array Win) (t : Nat) : List (BitVec 64 × Nat) :=
  (List.range (kindOf t).nCommittedColumns).map fun i => (winAddr d wa t i, (tableWin wins t i).len)

theorem nc_width {t : Nat} (ht : t < 6) : (kindOf t).nCommittedColumns = tableWidths.getD t 0 := by
  rw [ProverAsm.Model.Witness.Columns.tableWidths_eq]
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

theorem kindOf_get {t : Nat} (ht : t < 6) : ProverAsm.Model.Witness.Tables.tables[t]? = some (kindOf t) := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- `fill`'s call's ranges, its writes and S3's lie in S3's dirty ranges. -/
theorem climF_sub : ∀ q ∈ dirty3 ++ lim3 ++ climF, ∃ q' ∈ dirty3,
    q'.1 = q.1 ∧ q'.2.1 ≤ q.2.1 ∧ q.2.2 ≤ q'.2.2 := by
  decide

section
variable [Host] {k : Nat} {g : Nat → BitVec 64} {d : MachineData} {pool wp : BitVec 64} {T : Nat}

/-- **The `Pool` between two dispatches** (`PoolAt`) holds `wPool`'s words, the `Pool` at region `rPool`, the
workers (ghost 86) at `wp`, `TOPOLOGY`'s counts (84, 85) adding to `T`. -/
theorem pool_words {A : Cut2} (hb : (A.envAt k g d).base rPool = pool) (h86 : g 86 = wp)
    (hT : (g 84).toNat + (g 85).toNat = T) (hp : ProverAsm.Runtime.PoolAt pool wp T d.dmem) :
    ∀ w ∈ wPool, ∀ i < w.n, d.dmem.get? ((A.envAt k g d).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (A.envAt k g d)) i) := by
  obtain ⟨-, -, -, -, hl1, hl2, hpay, hwk, hwl, -⟩ := hp
  have hTl : T < 2 ^ 64 := hwl.2 ▸ wordOf_lt _ _ 8
  intro w hw i hi
  simp only [wPool, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢ <;> rw [hb]
  · rw [← add_ofNat_add]
    exact byte_of_word hl1 (x := 0#64) rfl (by omega)
  · rw [show 540 + i = 536 + (4 + i) by omega, ← add_ofNat_add]
    exact byte_of_zero hl1 (by omega)
  · rw [← add_ofNat_add]
    exact byte_of_word hl2 (x := 0#64) rfl (by omega)
  · rw [show 548 + i = 544 + (4 + i) by omega, ← add_ofNat_add]
    exact byte_of_zero hl2 (by omega)
  · rw [← add_ofNat_add]
    exact byte_of_word hpay (x := 0#64) rfl hi
  · rw [← add_ofNat_add]
    exact byte_of_word hwk (x := g 86) (by rw [h86]) hi
  · rw [← add_ofNat_add]
    refine byte_of_word hwl (x := BinOp.apply .add .W64 (g 84) (g 85)) ?_ hi
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add]
    omega

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R₂ : RtState → MachineData → Prop} {M : Model4}

/-- **A byte of S3's regions**: one of S1's, the `Pool`'s, a read-only table's, or one of S2's blocks. -/
theorem rs3_class {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H A P g st) (hAr : A.rs = rs3) (hAl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel)
    (h83 : g 83 = pool) (h87 : g 87 = addrOf ".LCPI325_0") (h165 : g 165 = addrOf ".LCPI325_1")
    {r : Nat} {b : BitVec 64} {n : Nat} (hrb : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat}
    (hi : i < n) :
    InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) (b + BitVec.ofNat 64 i) ∨
      InRange pool 640 (b + BitVec.ofNat 64 i) ∨ InRegions buildRod (b + BitVec.ofNat 64 i) ∨
      (b, n) ∈ [(g 98, 864), (g 99, 648), (g 173, 16 * nCols)] := by
  have hrb' := hrb
  rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hAr] at hrb'
  rcases (show r < 19 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ 25 ≤ r by omega) with
    hr19 | rfl | rfl | rfl | rfl | rfl | rfl | hr25
  · exact .inl (s1_regionOf hA (rest := [(83, 640), (87, 16), (98, 864), (99, 648), (165, 16), (173, 16 * nCols)])
      (by rw [hAr]; exact rs3_eq) hAl hg hr19 hrb hi)
  · rw [rs3_19, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    rw [h83]
    exact .inr (.inl (inR _ hi))
  · rw [rs3_20, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    rw [h87]
    exact .inr (.inr (.inl ⟨_, lcpi0_rod, inR _ hi⟩))
  · rw [rs3_21, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    exact .inr (.inr (.inr (by simp)))
  · rw [rs3_22, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    exact .inr (.inr (.inr (by simp)))
  · rw [rs3_23, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    rw [h165]
    exact .inr (.inr (.inl ⟨_, lcpi1_rod, inR _ hi⟩))
  · rw [rs3_24, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    exact .inr (.inr (.inr (by simp)))
  · rw [List.getElem?_eq_none (by rw [rs3_len]; omega)] at hrb'
    cases hrb'

/-- **The call's outer bytes are none of `cPd t`'s regions**: what code that dispatches may write but the `Pool`,
the windows (bytes of blocks of `B` handed out along the fragment, `W`) and `TABLES`. -/
theorem fill4_ap (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {t : Nat}
    {Out : BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out (fun _ _ => False) (cPd t) P g st)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel)
    (h83 : g 83 = pool) (h87 : g 87 = addrOf ".LCPI325_0") (h165 : g 165 = addrOf ".LCPI325_1")
    {σ : RtState} {d : MachineData} (hb31 : Blocks3 σs T sc m0 g σ d) {Sl : Nat} {sc' : Scratches}
    (hdm : ∀ q, DispatchMem Sl σ pool wp T sc' d q → ¬ Fragment.InFrag m0 2888 q ∧
      ¬ InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) q ∧ ¬ InRegions buildRod q ∧
      ∀ b, FreshB σs T sc (tkB a) σ m0 b d → ¬ InRange b.1 b.2 q)
    {B : Bufs} {W : BitVec 64 → Prop}
    (hwinB : ∀ q, W q → ∃ x, FreshB σs T sc [] σ m0 x d ∧ x ∈ M.ba.blocks B ∧ InRange x.1 x.2 q)
    (hpw : ((g 98, 864) :: (g 99, 648) :: (g 173, 16 * nCols) :: M.ba.blocks B).Pairwise BlockApart) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), ((cPd t).envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬ ((DispatchMem Sl σ pool wp T sc' d (b + BitVec.ofNat 64 i) ∧
        ¬ InRange pool 640 (b + BitVec.ofNat 64 i)) ∨ W (b + BitVec.ofNat 64 i) ∨
        InRange (addrOf gPowTablesLabel) 56 (b + BitVec.ofNat 64 i)) := by
  intro r b n hrb i hi hrc
  obtain ⟨hO, hI, hW, hng3⟩ := hb31
  rcases hrc with ⟨hd, hp⟩ | hq | hq
  · obtain ⟨-, hbr, hrod, hfb⟩ := hdm _ hd
    have hnil : ∀ x ∈ ([] : List (BitVec 64 × Nat)), x ∈ tkB a := fun _ h => absurd h List.not_mem_nil
    rcases rs3_class hA rfl rfl hg h83 h87 h165 hrb hi with hc | hc | hc | hc
    · exact hbr hc
    · exact hp hc
    · exact hrod hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with e | e | e <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      · exact hfb _ (hO.mono hnil) (inR _ hi)
      · exact hfb _ (hI.mono hnil) (inR _ hi)
      · exact hfb _ (hW.mono hnil) (inR _ hi)
  · obtain ⟨x, hx, hxb, hin⟩ := hwinB _ hq
    by_cases hr : r ≠ 21 ∧ r ≠ 22 ∧ r ≠ 24
    · obtain ⟨ho, hs, -, hl⟩ := rs3_start h hS8 hA rfl rfl hg h83 h87 h165 hr hrb hi
      obtain ⟨j, hj, he'⟩ := inRange_eq hin
      rw [he'] at ho hs hl
      rcases hx.1.2.2.2.2 j hj with hown | hu | ⟨y, hy, hiny⟩
      · exact ho hown
      · unfold Unm at hu
        rw [Option.isNone_iff_eq_none.mp hu] at hs
        cases hs
      · rw [List.append_nil] at hy
        exact hl y hy hiny
    · have hrb' := hrb
      rw [show ((cPd t).envAt k g st.data).regions = (cPd t).regions g from rfl, Cut.regions_get,
        show (cPd t).rs = rs3 from rfl] at hrb'
      rcases (show r = 21 ∨ r = 22 ∨ r = 24 by omega) with rfl | rfl | rfl
      · rw [rs3_21, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
        obtain ⟨rfl, rfl⟩ := hrb'
        exact (List.pairwise_cons.mp hpw).1 x (by simp only [List.mem_cons]; exact .inr (.inr hxb)) _
          (inR _ hi) hin
      · rw [rs3_22, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
        obtain ⟨rfl, rfl⟩ := hrb'
        exact (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 x
          (by simp only [List.mem_cons]; exact .inr hxb) _ (inR _ hi) hin
      · rw [rs3_24, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
        obtain ⟨rfl, rfl⟩ := hrb'
        exact (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1 x
          hxb _ (inR _ hi) hin
  · exact tables_rs3 h hS8 hA rfl rfl hg h83 h87 h165 ⟨hO, hI, hW, hng3⟩ hrb hi hq

/-- **`fill`'s return with the `Pool` between two dispatches** (`PoolAt`) is at `cFl t`: `cFlP t` with `wPool`'s
words. -/
theorem cFl_of_pool {t : Nat} {g : Nat → BitVec 64} {st : MachineState} {Out : BitVec 64 → Prop}
    (hA : At2 k m0 8 Out (fun _ _ => False) (cFlP t)
      (fun g d => PFl R₂ σs T sc pool wp k tb m0 (tkB a) M t g d ∧ ProverAsm.Runtime.PoolAt pool wp T d.dmem) g st) :
    At2 k m0 8 Out (fun _ _ => False) (cFl t) (PFl R₂ σs T sc pool wp k tb m0 (tkB a) M t) g st := by
  obtain ⟨⟨hPR, -⟩, hpa⟩ := hA.p
  obtain ⟨-, h83, h86, hT, -⟩ := hPR
  have hW := At2.withWords hA (pool_words (base3 rfl st.data rs3_19 |>.trans h83) h86 hT hpa)
  exact { hW with p := hA.p.1 }

/-- **A block handed out along the fragment is no scratch line** of a pool ready with `lines`: it is on none
(`FreshB`'s `OffLinesAt`, through the cells' words `TlsScratch` states) and nonempty. -/
theorem fresh_not_line {tk : List (BitVec 64 × Nat)} {σ : RtState} {b : BitVec 64 × Nat} {d : MachineData}
    {lines : Nat → BitVec 64 × Nat} (hf : FreshB σs T sc tk σ m0 b d)
    (hready : PoolReady σ T pool wp cell { sc with lines } d.dmem) : ∀ i < T, b ≠ lineBlock (lines i) := by
  intro i hi he
  have hsa := (hready.2.2.2.1 i hi).1
  have hpos := hf.2.1
  rw [he] at hf hpos
  have hin : InRange (lines i).1 (lineBytes * (lines i).2) (lines i).1 := by
    unfold InRange
    rw [BitVec.sub_self, BitVec.toNat_zero]
    exact hpos
  exact hf.2.2 i hi _ _ hsa.2.1 hsa.2.2.1 _ hin hin

/-- **`TableFillPre` at table `t`'s fill call from what the call has in hand**, the fill's context `fa`: for the
runtime `σ` of the cut's facts at `cPd t` (`st`) and the scratches' `lines` at the call (`st1`), the walk to the call
keeping the runtime along the fragment `R₂`, S2's blocks, S4's buffers, the blocks handed out and `TABLES`' buffers,
the pool ready, and `RunOk.ready`'s apartness of the call's regions and of what code that dispatches may write. -/
def FillPre4 (rt : Runtime) (σs : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (m0 : MachineData) (R₂ : RtState → MachineData → Prop) (M : Model4) (Sl t : Nat) (g : Nat → BitVec 64)
    (st st1 : MachineState) (fa : FillArgs) : Prop :=
  ∀ σ lines, (R₂ σ st.data ∧ Blocks3 σs T sc m0 g σ st.data ∧ PadRow σs T sc (tkB a) m0 M t g σ st.data ∧
      B4 σs T sc m0 M t g σ st.data) →
    R₂ σ st1.data → Blocks3 σs T sc m0 g σ st1.data → B4 σs T sc m0 M t g σ st1.data →
    KeepsB σs T sc m0 σ σ st.data st1.data → gPowBlocks st1.data.dmem = gPowBlocks st.data.dmem →
    PoolReady σ T pool wp cell { sc with lines } st1.data.dmem →
    (∀ rs, (∀ q, InRegions rs q → CallReg σs T sc (tkB a) m0 (tb + addrOf inTaskDtpoffLabel) σ st1.data q) →
      SharedApart σ Sl pool wp T cell { sc with lines } rs st1.data ∧ ScratchPre T { sc with lines } rs) →
    (∀ q, DispatchMem Sl σ pool wp T { sc with lines } st1.data q → ¬ Fragment.InFrag m0 2888 q ∧
      ¬ InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) q ∧ ¬ InRegions buildRod q ∧
      ∀ b, FreshB σs T sc (tkB a) σ m0 b st1.data → ¬ InRange b.1 b.2 q) →
    TableFillPre rt Sl σ T pool wp cell tb { sc with lines } (kindOf t) fa st1.data

/-- **Table `t`'s fill** (`fill` at 2112, back at 2113), from the context `fa` (its windows table `t`'s, its height
`2^{taus[t]}`, `M`'s columns `tableFill`'s of it) and `TableFillPre`: to `cFl t` with the buffers after table `t`'s
fill (`PFl`), or a stop. -/
theorem fill4 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {Sl : Nat}
    (hSl : Sl + 8 ≤ S) (hfs : TableFillSpec rt Sl cell tb sc.off) (htb : sc.tbs 0 = tb)
    (hRO₂ : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂) {t : Nat} (ht : t < 6)
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cPd t)
      (PPd R₂ σs T sc pool wp k tb m0 (tkB a) M t) g st)
    {lf : Leaf} (hm : Match ((cPd t).envAt k g st.data) lf.S st1.data)
    (hpc : Stop.Ok ((cPd t).envAt k g st.data) k st1 (.call (methodOf t (·.fill)) 2113))
    (hrsp : lf.S.reg .rsp = some (.ptr 0 0)) (hrsi : lf.S.reg .rsi = some (.ptr 0 1352))
    (hok : callS4 [] [(0, 1448, 226)] (cPd t) (cFlP t) lf.S climF = true)
    {fa : FillArgs} {taus : List Nat}
    (hws : fa.windows = winsOf st1.data.dmem (g 173) M.wins t) (hh : fa.height = 2 ^ taus.getD t 0)
    (hM : ∀ i, M.fill t i = tableFill fa.trace fa.mem fa.gpow fa.prog fa.inputs taus t i)
    (hkin : kindOf t = .keccak → ∀ i, keccakIn ≤ i → i < keccakOut → (tableWin M.wins t i).len = 0)
    (hbufB : ∀ σ, R₂ σ st.data → g 26 = 0 ∨ FreshB σs T sc (tkB a) σ m0 (g 22, 8 * (g 26).toNat) st.data)
    (hgnb : (g 22, 8 * (g 26).toNat) ∉ M.ba.blocks M.b)
    (hpre : FillPre4 rt σs T pool wp cell tb sc a m0 R₂ M Sl t g st st1 fa) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 8
      (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cFl t)
      (PFl R₂ σs T sc pool wp k tb m0 (tkB a) M t) g' st2 ∧ Keep4 g st.data g' st2.data) ∨ AtStop st2) st1 := by
  obtain ⟨v, hv, hmeth⟩ := tableKinds_at ht
  obtain ⟨⟨hPR, h165⟩, h222⟩ := hA.p
  obtain ⟨⟨⟨hB, σ, ⟨hr, hb3, hpr, hB4⟩, hbuf⟩, -⟩, h83, h86, hT, h87⟩ := id hPR
  have hg56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  have hstk := h.rtPre.1
  have hrs0 : (cPd t).rs[0]? = some (17, 2888 + 8) := rfl
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk
  obtain ⟨hr1, hb31, hkb1, -, hgp1⟩ :=
    run3_walk h hS8 hRO₂ hA rfl hg56 hr hb3 hm (writes_of_callOk2 (callS4_lim3 hok))
  have hB41 := Bufs4.walk h hS8 hA rfl hg56 (fun _ h => absurd h List.not_mem_nil) (fun _ _ => rfl) hm
    (writes_callS4 hok) hkb1 hB4 hb3.2.2.1
  have hrsp1 : rspOf st1.data = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.rsp_frag hA hrs0 hm hrsp
  have hpre1 := hRO₂.pre hr1 hk0 hrsp1 hSl
  have hla : LiveApart σ st1.data.dmem := hpre1.2.2.1
  obtain ⟨lines, hready, hsa, hdm⟩ := hRO₂.ready hr1 hk0 hrsp1 hSl
  have hfpre := hpre σ lines ⟨hr, hb3, hpr, hB4⟩ hr1 hb31 hB41 hkb1 hgp1 hready hsa hdm
  rw [hmeth] at hpc
  have hb0 : ((cPd t).envAt k g st.data).base 0 = Fragment.fragBase m0 :=
    ProverAsm.Commit.X64.Keep.base0 hA hrs0 _
  have hrsi' : reg st1.data .rsi = Fragment.fragBase m0 + BitVec.ofNat 64 1352 := by
    rw [show reg st1.data .rsi = _ from hm.regs _ _ hrsi]
    show ((cPd t).envAt k g st.data).base 0 + BitVec.ofInt 64 1352 = _
    rw [hb0]
    rfl
  set sc' : Scratches := { sc with lines } with hsc'
  let Rc : BitVec 64 → Prop := fun q =>
    (DispatchMem Sl σ pool wp T sc' st1.data q ∧ ¬ InRange pool 640 q) ∨ InRegions fa.regions q ∨
      InRange (addrOf gPowTablesLabel) 56 q
  refine (At2.callS (Stp := AtStop) (B := cFlP t) (σ := []) (res := []) (resM := [(0, 1448, 226)])
    (p := rs3.length) (lim := lim3) (clim := climF) (cp := []) (Rc := Rc) (H' := fun _ _ => False)
    (P' := fun g' d => (PFl R₂ σs T sc pool wp k tb m0 (tkB a) M t g' d ∧ ProverAsm.Runtime.PoolAt pool wp T d.dmem) ∧
      Keep4 g st.data g' d)
    hA hm hpc (hfs v (kindOf t) hv σ T pool wp sc' fa htb rfl) hfpre rfl (callS4_lim3 hok)
    fun st2 hq => ?_).mono fun _ h => h.imp (fun hF => ⟨_, cFl_of_pool { hF with p := hF.p.1 }, hF.p.2⟩) id
  obtain ⟨σ', hdp, -, hgt2, hgf, hoff, -, hw0, hcols⟩ := hq
  obtain ⟨lines', hrt, hsv, hdf2, hso⟩ := id hdp
  set g'' := gC [] [] [(0, 1448, 226)] ((cPd t).envAt k g st.data) st2.data with hg''
  have he : ∀ j < 226, g'' j = g j := fun j hj =>
    (gC_gok _ _ _ _ st2.data j (by simp [exOf]; omega)).trans (gOf_low (fun _ h => absurd h List.not_mem_nil) _
      (by omega))
  have h87'' : g'' 87 = addrOf ".LCPI325_0" := (he 87 (by omega)).trans h87
  have h165'' : g'' 165 = addrOf ".LCPI325_1" := (he 165 (by omega)).trans h165
  have hk12 : Kept st1.data.dmem st2.data.dmem := hsv.2
  have hwlen : fa.windows.length = (kindOf t).nCommittedColumns := by simp [hws, winsOf]
  have hwget : ∀ i (hi : i < fa.windows.length),
      fa.windows[i] = (winAddr st1.data.dmem (g 173) t i, (tableWin M.wins t i).len) := by
    intro i hi
    simp [hws, winsOf]
  -- a byte of the windows is one of a nonempty window of table `t`
  have hwin : ∀ q, InRegions fa.regions q → ∃ i < tableWidths.getD t 0, (tableWin M.wins t i).len ≠ 0 ∧
      InRange (winAddr st1.data.dmem (g 173) t i) (8 * (tableWin M.wins t i).len) q := by
    rintro q ⟨r, hr, hin⟩
    simp only [FillArgs.regions, List.mem_map] at hr
    obtain ⟨w, hw, rfl⟩ := hr
    rw [hws] at hw
    simp only [winsOf, List.mem_map, List.mem_range] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    refine ⟨i, nc_width ht ▸ hi, fun h0 => ?_, hin⟩
    unfold InRange at hin
    dsimp only at hin
    omega
  -- a byte of a nonempty window is in a buffer's block handed out
  have hwB : ∀ i, (tableWin M.wins t i).len ≠ 0 → ∀ q,
      InRange (winAddr st1.data.dmem (g 173) t i) (8 * (tableWin M.wins t i).len) q → ∃ x,
        FreshB σs T sc [] σ m0 x st1.data ∧ x ∈ M.ba.blocks (fillsTo M.b M.wins M.fill t) ∧ InRange x.1 x.2 q := by
    intro i hl q hin
    obtain ⟨hpos, hq', -⟩ := hB41.win_in hl hin
    have hx := List.mem_of_getElem? (blocks_get M.ba hpos)
    exact ⟨_, hB41.1 _ hx (by simp only; omega), hx, hq'⟩
  have hwinB : ∀ q, InRegions fa.regions q → ∃ x, FreshB σs T sc [] σ m0 x st1.data ∧
      x ∈ M.ba.blocks (fillsTo M.b M.wins M.fill t) ∧ InRange x.1 x.2 q := by
    intro q hq
    obtain ⟨i, -, hl, hin⟩ := hwin q hq
    exact hwB i hl q hin
  have hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel := ⟨hB.2.1, hB.2.2.1, hg56⟩
  have hreg0 := Fragment.region0 hA hrs0 st.data
  -- `filled`'s bytes: the frame's `1448` to `1456`
  have hfl : ∀ q, InRange (off (reg st1.data .rsi) 96) 8 q → ∃ j, 1448 ≤ j ∧ j < 1456 ∧
      q = Fragment.fragBase m0 + BitVec.ofNat 64 j := fun q hq => by
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    refine ⟨1448 + j, by omega, by omega, ?_⟩
    rw [hrsi', off, add_ofNat_add, add_ofNat_add, show 1352 + (96 + j) = 1448 + j by omega]
  -- `TABLES`' buffers it builds are memory code that dispatches may write
  have hgnew : ¬ TablesBuilt st1.data.dmem → ∀ q, InRegions (gPowBlocks st2.data.dmem) q →
      DispatchMem Sl σ pool wp T sc' st1.data q := by
    rintro hnb q ⟨b, hb, hin⟩
    have hbl : b ∈ σ'.live := gPowBlocks_live hgt2.2 b hb
    rcases hgf hnb b hb with hbn | ⟨i, hi, rfl⟩
    · rcases hrt.2.2.2.2.2.1 b hbl hbn q hin with (ho | hn | ⟨i, hi, hl⟩) | ⟨_, hx, -⟩
      · exact .inr (.inl ho)
      · exact .inr (.inr (.inl hn))
      · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hl⟩))))
      · cases hx
    · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hin⟩))))
  -- the dispatch's writes
  have hWc : ∀ q, (InRegions fa.regions q ∨ InRange (off (reg st1.data .rsi) 96) 8 q ∨
      (¬ TablesBuilt st1.data.dmem ∧ (InRange (addrOf gPowTablesLabel) 56 q ∨
        InRegions (gPowBlocks st2.data.dmem) q))) →
      Fragment.InFrag m0 2888 q ∨ (∃ b, FreshB σs T sc (tkB a) σ m0 b st1.data ∧ InRange b.1 b.2 q) ∨
      (¬ TablesBuilt st1.data.dmem ∧ (InRange (addrOf gPowTablesLabel) 56 q ∨
        InRegions (gPowBlocks st2.data.dmem) q)) := by
    rintro q (hq | hq | hq)
    · obtain ⟨x, hx, -, hin⟩ := hwinB q hq
      exact .inr (.inl ⟨x, hx.mono fun _ h => absurd h List.not_mem_nil, hin⟩)
    · obtain ⟨j, -, hj, rfl⟩ := hfl q hq
      exact .inl (inR _ (by omega))
    · exact .inr (.inr hq)
  obtain ⟨hR', hfr, -, hng⟩ := hRO₂.dispatch hSl hr1 hk0 hrsp1 hready hdp hWc hgt2 hgf hoff
  have hfbN := Fragment.fragBase_toNat (m := m0) h.frame.1
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  -- the call's ranges: the `Pool` and `filled`
  have hpoolLim : ∀ q, InRange pool 640 q → InLim ((cPd t).envAt k g st.data) climF q := fun q hq => by
    have hb : ((cPd t).envAt k g st.data).regions[19]? = some (pool, 640) := by
      rw [show ((cPd t).envAt k g st.data).regions = (cPd t).regions g from rfl, Cut.regions_get,
        show (cPd t).rs = rs3 from rfl, rs3_19, Option.map_some, h83]
    obtain ⟨q', hq', rest⟩ := inLim_of_inRange hb (hA.wf.noWrap _ _ _ hb) hq
    rw [List.mem_singleton] at hq'
    subst hq'
    exact ⟨_, by decide, rest⟩
  have hfLim : ∀ q, InRange (off (reg st1.data .rsi) 96) 8 q → InLim ((cPd t).envAt k g st.data) climF q :=
    fun q hq => by
      obtain ⟨j, hj1, hj2, rfl⟩ := hfl q hq
      refine ⟨(0, 1448, 1456), by decide, _, _, hreg0, ?_, ?_⟩ <;>
        rw [toNat_add_ofNat _ _ (by omega)] <;> dsimp only <;> omega
  have hframe : SameOutside st1.data.dmem st2.data.dmem (fun q => InLim ((cPd t).envAt k g st.data) climF q ∨
      Rc q ∨ NewIn (cFlP t) g'' rs3.length q) := fun q hq => hso q fun hx => hq (by
    rcases hx with ⟨hd, -⟩ | hw | hw | ⟨hnb, hw | hw⟩
    · by_cases hp : InRange pool 640 q
      · exact .inl (hpoolLim q hp)
      · exact .inr (.inl (.inl ⟨hd, hp⟩))
    · exact .inr (.inl (.inr (.inl hw)))
    · exact .inl (hfLim q hw)
    · exact .inr (.inl (.inr (.inr hw)))
    · by_cases hp : InRange pool 640 q
      · exact .inl (hpoolLim q hp)
      · exact .inr (.inl (.inl ⟨hgnew hnb q hw, hp⟩)))
  have hrc : ∀ q, Rc q → OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a q ∨ Unm m0 q := by
    rintro q (⟨hd, -⟩ | hq | hq)
    · rcases hRO₂.out hr1 hk0 hrsp1 hSl hready hd with ho | hu | htk
      · exact .inl (.inl ho)
      · exact .inr hu
      · exact .inl (.inr (.inl htk))
    · obtain ⟨x, hx, -, hin⟩ := hwinB q hq
      obtain ⟨j, hj, rfl⟩ := inRange_eq hin
      rcases hx.1.2.2.2.2 j hj with ho | hu | hl
      · exact .inl (.inl (outB_own h hS8 ho))
      · exact .inr hu
      · exact .inl (.inl (line_outB h hl))
    · exact .inl (.inr (.inr hq))
  have hap := fill4_ap (M := M) h hS8 hA hg h83 h87 h165 hb31 hdm hwinB hB41.2.2.1
  have hnil : ∀ x ∈ ([] : List (BitVec 64 × Nat)), x ∈ tkB a := fun _ h => absurd h List.not_mem_nil
  -- a byte of a block handed out, in no nonempty window of table `t`, kept by the call
  have hsame : ∀ {tk : List (BitVec 64 × Nat)}, (∀ y ∈ tk, y ∈ tkB a) → ∀ x, FreshB σs T sc tk σ m0 x st1.data →
      ∀ j < x.2, (∀ i < tableWidths.getD t 0, (tableWin M.wins t i).len ≠ 0 →
        ¬ InRange (winAddr st1.data.dmem (g 173) t i) (8 * (tableWin M.wins t i).len) (x.1 + BitVec.ofNat 64 j)) →
      st2.data.dmem.get? (x.1 + BitVec.ofNat 64 j) = st1.data.dmem.get? (x.1 + BitVec.ofNat 64 j) := by
    intro tk htk x hx j hj hnw
    have htk' : ∀ y ∈ tk, y ∈ a.taken := fun y hy => tkB_sub (htk y hy)
    refine hso _ fun hX => ?_
    rcases hX with ⟨hd, -⟩ | hw | hw | ⟨hnb, hw | hw⟩
    · exact (hdm _ hd).2.2.2 x (hx.mono htk) (inR _ hj)
    · obtain ⟨i, hi, hl, hin⟩ := hwin _ hw
      exact hnw i hi hl hin
    · obtain ⟨j', -, hj', he'⟩ := hfl _ hw
      exact (fresh_off h hS8 htk' hx (inR _ hj)).2 (by rw [he']; exact inR _ (by omega))
    · exact (fixed_tables h hw).not_src htk' (src_fresh hx (inR _ hj))
    · obtain ⟨b, hb, hin⟩ := hw
      have hbl : b ∈ σ'.live := gPowBlocks_live hgt2.2 b hb
      rcases hgf hnb b hb with hbn | ⟨i, hi, rfl⟩
      · exact live_apart hrt.1.2.1 (hfr tk x hx).1.1 hbl (fun e => hbn (e ▸ hx.1.1)) (inR _ hj) hin
      · have hsa := (hready.2.2.2.1 i hi).1
        exact hx.2.2 i hi _ _ hsa.2.1 hsa.2.2.1 _ (inR _ hj) hin
  -- what `X4` reads: the walk writes the frame and `IN_TASK`; the call's windows lie in S4's buffers, apart from S2's
  -- blocks (`Bufs4`) and, live and none of them (`hgnb`), from `g_powers`' buffer
  have hk4 : Keep4 g st.data g'' st2.data := by
    refine (keep4_walk h hS8 hA hA.p.1 rfl hm (writes_callS4 hok) fun _ _ => rfl).trans
      ⟨fun j hj => he j (by omega), fun q hq => ?_⟩
    obtain ⟨x, hx, hin⟩ := hq
    obtain ⟨j, hj, rfl⟩ := inRange_eq hin
    simp only [z4, List.mem_cons, List.not_mem_nil, or_false] at hx
    have hpw := hB41.2.2.1
    rcases hx with rfl | rfl | rfl
    · rcases hbufB σ hr with h0 | hF
      · simp [h0] at hj
      have hF1 := hkb1 (tkB a) _ hF hF.1.1
      refine hsame (fun _ h => h) _ hF1 j hj fun i _ hl hq => ?_
      obtain ⟨y, hy, hyb, hyq⟩ := hwB i hl _ hq
      refine live_apart hla hF1.1.1 hy.1.1 (fun e => hgnb ?_) (inR _ hj) hyq
      rw [(blocks_fillsTo _ _ _ _ t).1] at hyb
      rw [e]
      exact hyb
    · refine hsame hnil _ hb31.1 j hj fun i _ hl hq => ?_
      obtain ⟨y, -, hyb, hyq⟩ := hwB i hl _ hq
      exact (List.pairwise_cons.mp hpw).1 y (by simp only [List.mem_cons]; exact .inr (.inr hyb)) _ (inR _ hj) hyq
    · refine hsame hnil _ hb31.2.1 j hj fun i _ hl hq => ?_
      obtain ⟨y, -, hyb, hyq⟩ := hwB i hl _ hq
      exact (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 y (by simp only [List.mem_cons]; exact .inr hyb)
        _ (inR _ hj) hyq
  refine ⟨⟨hframe, hrc, hap, hk12, hsv.1⟩, fun c hc => absurd hc List.not_mem_nil, fresh2_none (Nat.le_refl _),
    alias3 hA rfl rfl (B := cFlP t) rfl (fun j hj => he j (by omega)) h87'' h165'' st2.data,
    bounds3 h hA (B := cFlP t) rfl (he 17 (by omega)) h87'' st2.data, fun q hq => ?_, ⟨⟨?_, hrt.2.2.1.2.1.pool⟩, hk4⟩⟩
  · rcases hq with hq | hq
    · exact .inl (inLim_sub (regions3 rfl rfl fun j hj => he j (by omega)) (fun q hq => climF_sub q hq) hq)
    · exact hq.elim
  obtain ⟨hO, hI, hW, hng3⟩ := hb31
  -- S4's buffers after table `t`'s fill
  have hcol : ∀ i < tableWidths.getD t 0, (tableWin M.wins t i).len ≠ 0 →
      KsAt st2.data.dmem (winAddr st1.data.dmem (g 173) t i) (M.fill t i).toList ∧
        (tableWin M.wins t i).len ≤ (M.fill t i).size := by
    intro i hi hl
    have hi' : i < fa.windows.length := by rw [hwlen, nc_width ht]; exact hi
    have hc := cols_of_post (d := st2.data.dmem) (kindOf_get ht) hh hwlen hw0 (fun i hi hk h1 h2 => by
        rw [getElem!_pos fa.windows i hi, hwget]
        exact hkin hk i h1 h2) hcols hi' (by rw [hwget]; exact hl)
    rw [hwget] at hc
    rw [hM]
    exact hc
  have hB42 := Bufs4.fill hB41 hW (hfr []) hcol (hsame hnil) fun x hx hn => hng x hx.1.1 hn (fresh_not_line hx hready)
  refine ⟨PR.move hPR (fun j hj => he j (by omega)) (hdf2.trans hB.1.symm) ⟨hR', ?_, ?_, ?_⟩ ?_, h165''⟩
  · unfold Blocks3
    rw [he 98 (by omega), he 99 (by omega), he 173 (by omega)]
    refine ⟨hfr [] _ hO, hfr [] _ hI, hfr [] _ hW, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hng _ hO.1.1 (hng3 _ (by simp)) (fresh_not_line hO hready)
    · exact hng _ hI.1.1 (hng3 _ (by simp)) (fresh_not_line hI hready)
    · exact hng _ hW.1.1 (hng3 _ (by simp)) (fresh_not_line hW hready)
  · obtain ⟨hf, hg0, hnl, hnb⟩ := hpr.1
    unfold PadLive
    rw [he 224 (by omega), he 98 (by omega), he 99 (by omega), he 173 (by omega), he 22 (by omega),
      he 26 (by omega)]
    have hf1 := hkb1 (tkB a) _ hf hf.1.1
    exact ⟨hfr _ _ hf1, hng _ hf.1.1 (by rw [hgp1]; exact hg0) (fresh_not_line hf1 hready), hnl, hnb⟩
  · rw [fillsTo_succ]
    exact Bufs4.congr (fun j hj => he j (by omega)) hB42
  · rcases hbuf with h0 | hK
    · exact .inl h0
    rcases hbufB σ hr with h0 | hF
    · exact .inl h0
    have hF2 := hfr (tkB a) _ (hkb1 (tkB a) _ hF hF.1.1)
    exact .inr ⟨hF2.1.1, hK.2.1, hF2.1.2.2.1, hF2.1.2.2.2.1, hK.2.2.2.2⟩

/-- **What table `t`'s fill call needs** at `cPd t`, from the leaf of the call (its `Match` from `st`, RDI the table,
RSI the `FillCtx` at `1344(%rsp)`, RCX the column count, RDX the windows, the `FillCtx`'s words): a context `fa` whose
windows are table `t`'s, of height `2^{taus[t]}`, `M`'s columns `tableFill`'s of it, and `TableFillPre` at the call
with the runtime along the fragment and S2's blocks. -/
def FillCall4 (rt : Runtime) (σs : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (m0 : MachineData) (R₂ : RtState → MachineData → Prop) (M : Model4) (Sl t : Nat) (g : Nat → BitVec 64)
    (st st1 : MachineState) (lf : Leaf) : Prop :=
  Match ((cPd t).envAt k g st.data) lf.S st1.data → lf.S.reg .rdi = some (tableData.getD t (.lit 0)) →
    lf.S.reg .rsi = some (.ptr 0 1352) → lf.S.reg .rcx = some (.var 222) →
    lf.S.reg .rdx = some (.ptr rWin (16 * columnBases.getD t 0)) → ctx4 t lf.S = true → inTask0 lf.S = true →
    lf.S.reg .rsp = some (.ptr 0 0) → callS4 [] [(0, 1448, 226)] (cPd t) (cFlP t) lf.S climF = true →
    ∃ (fa : FillArgs) (taus : List Nat), fa.windows = winsOf st1.data.dmem (g 173) M.wins t ∧
      fa.height = 2 ^ taus.getD t 0 ∧
      (∀ i, M.fill t i = tableFill fa.trace fa.mem fa.gpow fa.prog fa.inputs taus t i) ∧
      FillPre4 rt σs T pool wp cell tb sc a m0 R₂ M Sl t g st st1 fa

/-- **From after `padding`** (`cPd t`): table `t`'s `fill`, to `cFl t`, or a stop. -/
theorem cPd_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {Sl : Nat} (hSl : Sl + 8 ≤ S) (hfs : TableFillSpec rt Sl cell tb sc.off) (htb : sc.tbs 0 = tb)
    (hRO₂ : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂) {t : Nat} (ht : t < 6)
    (hwk : leavesOk (run code jt cuts4 (cPd t).i (cPd t).S) (leafS4Ok t (cPd t)) = true)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) (cPd t)
      (PPd R₂ σs T sc pool wp k tb m0 (tkB a) M t) g st)
    (hkin : kindOf t = .keccak → ∀ i, keccakIn ≤ i → i < keccakOut → (tableWin M.wins t i).len = 0)
    (hbufB : ∀ σ, R₂ σ st.data → g 26 = 0 ∨ FreshB σs T sc (tkB a) σ m0 (g 22, 8 * (g 26).toNat) st.data)
    (hgnb : (g 22, 8 * (g 26).toNat) ∉ M.ba.blocks M.b)
    (hcall : ∀ st1 lf, FillCall4 (k := k) rt σs T pool wp cell tb sc a m0 R₂ M Sl t g st st1 lf) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g',
      At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a)
      (fun _ _ => False) (cFl t) (PFl R₂ σs T sc pool wp k tb m0 (tkB a) M t) g' st2 ∧ Keep4 g st.data g' st2.data) ∨
      AtStop st2) st := by
  have hrs : (cPd t).rs[0]? = some (17, 2896) := rfl
  have hi : (cPd t).i = 2076 := rfl
  refine walkS4 (A := cPd t) hp hA hwk fun lf hl st1 hh => ?_
  obtain ⟨hm, -, hpc⟩ := hh
  rcases leafS4_cases hl with ⟨j, hs, hj, hrsp⟩ | ⟨-, hi', -⟩ | ⟨-, hi', -⟩ | ⟨-, hi', -⟩ | ⟨-, -, hi', -⟩ |
    ⟨-, -, hi', -⟩ | ⟨l, r, hs, hr, -, hc⟩
  · rw [hs] at hpc
    exact (stop_leaf hp hA hrs hm hrsp hj hpc).mono fun _ h => .inr h
  all_goals try (rcases hi' with hi' | hi' <;> exact absurd hi' (by rw [hi]; decide))
  have hr' : r = 2113 := hr
  subst hr'
  obtain ⟨rfl, hrsp, hrdi, hrsi, hrcx, hrdx, hctx, hit, hok⟩ := leafS4_fill hl hs
  rw [hs] at hpc
  obtain ⟨fa, taus, hws, hh, hM, hpre⟩ := hcall st1 lf hm hrdi hrsi hrcx hrdx hctx hit hrsp hok
  exact fill4 h hS8 hSl hfs htb hRO₂ ht hA hm hpc hrsp hrsi hok hws hh hM hkin hbufB hgnb hpre

end

end

end ProverAsm.Layout.X64.Build
