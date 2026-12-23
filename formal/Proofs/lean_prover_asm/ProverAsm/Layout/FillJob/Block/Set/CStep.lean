module

public import ProverAsm.Layout.FillJob.Block.Set.Next

/-!
# `SET`'s block closure: `TABLES` built

From `TABLES` built at site `s` (`cC s`), the walk tests `x / 2^16` and `TABLES`' lengths (`2^16` each): a panic at
572 for an index out of bounds (none happens, but the walk does not know the lengths); for `x < 2^16`
`TABLES[0][x]`'s load (`loC s`); else `clmul(TABLES[0][x mod 2^16], TABLES[1][x / 2^16])` (to `rC s`).

- `c16`: `x / 2^16 = 0`, as the walk tests it;
- `tables_arg`: a `TABLES` word at an index the walk computes;
- `c_step`: one walk of that shape; `cC_step`: each site's.
-/

namespace ProverAsm.Layout.FillJob.Block.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Bus.X64.LayoutTables (ClmulPost ClmulSpec clmulLabel)

@[expose] public section

/-- `x / 2^16 = 0`, as the walk tests it. -/
def c16 (s : Nat) : SBool := .cmp .eq .W32 (hiIx s) (.lit 0)

/-- The ghosts `Cfg.gC` gives past `clmul`'s call: but the product's words (44, 45), the edge's. -/
theorem gC_clmul [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {d : MachineData} {x : Nat} (h44 : x ≠ 44)
    (h45 : x ≠ 45) : Cfg.gC σ [(.rax, 44), (.rdx, 45)] [] env d x = gOf σ env x := by
  simp only [Cfg.gC, List.find?, gOf]
  rw [show (44 == x) = false from beq_false_of_ne (Ne.symm h44),
    show (45 == x) = false from beq_false_of_ne (Ne.symm h45)]

section
variable [Host] {k : Nat} {B : Blk} {g : Nat → BitVec 64} {st : MachineState} {s : Nat}
  {P : (Nat → BitVec 64) → MachineData → Prop}

/-- **A `TABLES` word**, table `t < 2`, at index `i < 2^16` computed by the walk, region `7 + t` its buffer. -/
theorem tables_arg (hpre : B.Pre) (hS8 : 8 ≤ B.S) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) H (cC s) P g st)
    (g22 : g 22 = addrOf gPowTablesLabel) (hb : Built st.data.dmem) (hcom : Com B st.data) {t : Nat} (ht : t < 2)
    {ix : Sym} {i : Nat} (hi : (ix.eval ((cC s).envAt k g st.data)).toNat = i) (hi16 : i < 2 ^ 16) :
    (Sym.loadx (7 + t) 0 (.bin .mul .W64 ix (.lit 8)) 8).eval ((cC s).envAt k g st.data) =
      kWord (LeanVM.Parameters.g ^ (2 ^ (16 * t) * i)) := by
  obtain ⟨σ, hrt⟩ := hcom.2.1
  obtain ⟨b, hu, -, -, hw, -⟩ := tables_buf hpre hS8 hrt hb (k := t) ht
  have hal : ((cC s).envAt k g st.data).load 5 (24 * t + 8) 8 =
      ((cC s).envAt k g st.data).base (7 + t) + BitVec.ofInt 64 0 := by
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · exact hA.m.aliases (.load 5 8 8) 7 0 rfl
    · exact hA.m.aliases (.load 5 32 8) 8 0 rfl
  have hu' : UsizeAt st.data.dmem (addrOf gPowTablesLabel + BitVec.ofNat 64 (24 * t + 8)) b.toNat := hu
  rw [ofInt_zero, BitVec.add_zero, ProverAsm.Bus.X64.Coarsen.load_usize (region5 rfl g22 st.data) hu',
    BitVec.ofNat_toNat, BitVec.setWidth_eq] at hal
  have h8 : (BinOp.apply .mul .W64 (ix.eval ((cC s).envAt k g st.data)) (BitVec.ofNat 64 8)).toNat = 8 * i := by
    rw [mul64, BitVec.toNat_mul, hi, BitVec.toNat_ofNat]
    omega
  show Env.load _ (7 + t) (0 + (BinOp.apply .mul .W64 (ix.eval _) (BitVec.ofNat 64 8)).toNat) 8 = _
  rw [h8, Nat.zero_add]
  exact Block.load_word (x := LeanVM.Parameters.g ^ (2 ^ (16 * t) * i)) (by rw [← hal]; exact hw i hi16)

/-- **`TABLES`' buffers**, `cC s`'s born regions 7 and 8, are off the stack below the frame. -/
theorem tables_born (hpre : B.Pre) (hS8 : 8 ≤ B.S) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) H (cC s) P g st)
    (g22 : g 22 = addrOf gPowTablesLabel) (hb : Built st.data.dmem) (hcom : Com B st.data) :
    ∀ r ∈ (cC s).born, ∀ b n, ((cC s).regions g)[r]? = some (b, n) → ∀ j < n,
      ¬ scratch B.m0 B.S (b + BitVec.ofNat 64 j) := by
  obtain ⟨σ, hrt⟩ := hcom.2.1
  intro r hr b n hbn j hj
  have hr' : r = 7 ∨ r = 8 := by simpa [cC, tablesC] using hr
  obtain ⟨t, ht, rfl⟩ : ∃ t < 2, r = 7 + t := by rcases hr' with rfl | rfl; exacts [⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩]
  obtain ⟨b', hu, -, -, -, -, -, -, hst⟩ := tables_buf hpre hS8 hrt hb (k := t) ht
  have hal : ((cC s).envAt k g st.data).load 5 (24 * t + 8) 8 =
      ((cC s).envAt k g st.data).base (7 + t) + BitVec.ofInt 64 0 := by
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · exact hA.m.aliases (.load 5 8 8) 7 0 rfl
    · exact hA.m.aliases (.load 5 32 8) 8 0 rfl
  have hu' : UsizeAt st.data.dmem (addrOf gPowTablesLabel + BitVec.ofNat 64 (24 * t + 8)) b'.toNat := hu
  rw [ofInt_zero, BitVec.add_zero, ProverAsm.Bus.X64.Coarsen.load_usize (region5 rfl g22 st.data) hu',
    BitVec.ofNat_toNat, BitVec.setWidth_eq] at hal
  have hb' : b = b' ∧ n = 8 * 2 ^ 16 := by
    have : ((cC s).envAt k g st.data).regions[7 + t]? = some (b, n) := hbn
    rw [Env.base_eq this] at hal
    refine ⟨hal.symm, ?_⟩
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;>
    · simp [cC, tablesC, Cut.regions, rowRs, baseRs] at hbn
      exact hbn.2.symm
  obtain ⟨rfl, rfl⟩ := hb'
  exact hst j hj

/-- **From `TABLES` built at site `s`**: a stop, `TABLES[0][x]`'s load (`x < 2^16`) or past `clmul`'s call. -/
theorem c_step (hp : Placed code k) (hpre : B.Pre) (hS8 : 8 ≤ B.S) {Sc : Nat} (hcl : ClmulSpec Sc)
    (hSc : Sc + 8 ≤ B.S) {S0 S1 S2 S3 S4 : SState} {σ1 σ4 : List (Nat × Sym)}
    (hw : run code (jumpTable code) cuts (cC s).i (cC s).S = some
      [⟨[(leS (.load 5 16 8) (idxOf s).2, true), (c16 s, true)], S0, .at 572⟩,
        ⟨[(leS (.load 5 16 8) (idxOf s).2, false), (c16 s, true)], S1, .at (loC s).i⟩,
        ⟨[(leS (.load 5 16 8) (loIx s), true), (c16 s, false)], S2, .at 572⟩,
        ⟨[(leS (.load 5 40 8) (hiIx s), true), (leS (.load 5 16 8) (loIx s), false), (c16 s, false)], S3, .at 572⟩,
        ⟨[(leS (.load 5 40 8) (hiIx s), false), (leS (.load 5 16 8) (loIx s), false), (c16 s, false)], S4,
          .call clmulLabel (rC s).i⟩])
    (he : (edgeOk2 σ1 (cC s) (loC s) 8 S1 dirtyAll &&
      callOk2 σ4 [(.rax, 44), (.rdx, 45)] [] (cC s) (rC s) 7 S4 dirtyAll [] []) = true)
    (hf : (frameOk true S0 && frameOk true S1 && frameOk true S2 && frameOk true S3 && frameOk true S4) = true)
    (hst : S0.reg .rsp = some (.ptr 0 8) ∧ S2.reg .rsp = some (.ptr 0 8) ∧ S3.reg .rsp = some (.ptr 0 8))
    (hrsp : S4.reg .rsp = some (.ptr 0 0))
    (hargs : S4.reg .rdi = some (.loadx 7 0 (.bin .mul .W64 (loIx s) (.lit 8)) 8) ∧
      S4.reg .rsi = some (.loadx 8 0 (.bin .mul .W64 (hiIx s) (.lit 8)) 8))
    (hk : (svKeep σ1 (17 :: 40 :: keepS) && svIs σ1 [(50, (idxOf s).2)] && svKeep σ4 (17 :: keepS)) = true)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (cC s)
      (AtSite B s 1) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g',
      (At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (loC s)
        (AtSite B s 4) g' st' ∨
      At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (rC s)
        (AtSite B s 3) g' st') ∧ g' 26 = g 26) st := by
  simp only [Bool.and_eq_true] at he hf hk
  obtain ⟨e1, e4⟩ := he
  obtain ⟨⟨⟨⟨-, f1⟩, -⟩, -⟩, f4⟩ := hf
  obtain ⟨⟨k1, i1⟩, k4⟩ := hk
  have hc : SetCut (cC s) = true := rfl
  obtain ⟨j, o, hS⟩ := AtSite.unpack hA.p
  have hS' := hS
  obtain ⟨kk, hgh, hcom, hrow, -, -, ⟨hle, hb⟩, g28, ho, hra, g37, g38⟩ := hS'
  set E := (cC s).envAt k g st.data with hE
  have hx : (idxOf s).2.eval E = BitVec.ofNat 64 (B.x j s o) := idxOf_at g28 g38
  have hx32 := x_lt hra ho s
  have hc16 : (c16 s).eval E = decide (B.x j s o / 2 ^ 16 = 0) := by
    simp only [c16, SBool.eval, Sym.eval]
    rw [hiIx_eval hx hx32]
    simp only [CmpOp.apply, low, Width.bits]
    have hlt : B.x j s o / 2 ^ 16 < 2 ^ 16 := by omega
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      omega
    · intro h
      rw [h]
  have hj32 : (g 26).toNat < 32 := by
    have := hrow.1
    have := hrow.2.1
    have : B.cnt ≤ 32 := by unfold Blk.cnt; simp only [ProverAsm.Model.Witness.Tables.runRows]; omega
    omega
  refine At2.walk hp hA hw ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hc hA hm hst.1 (by decide) hpc).mono fun _ h => .inl h,
      fun st' ⟨hm, ⟨_, c1, _⟩, hpc⟩ => ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hc hA hm hst.2.1 (by decide) hpc).mono fun _ h => .inl h,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hc hA hm hst.2.2 (by decide) hpc).mono fun _ h => .inl h,
      fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- `x < 2^16`: `TABLES[0][x]`'s load
    have hx16 : B.x j s o < 2 ^ 16 := by
      have := of_decide_eq_true (hc16.symm.trans c1)
      omega
    set g' := gOf σ1 E with hg'
    have hkp : ∀ x ∈ 17 :: 40 :: keepS, g' x = g x := fun x hx => gOf_svKeep k1 hx
    have h50 : g' 50 = BitVec.ofNat 64 (B.x j s o) := (gOf_svIs i1 (List.mem_singleton_self _)).trans hx
    have hb' : Built st'.data.dmem := built_agree hb fun q hq => t56_leaf hpre hS8 hc hA hm f1 hq
    obtain ⟨σ, hrt⟩ := hcom.2.1
    obtain ⟨b0, hu0, -⟩ := tables_buf hpre hS8 hrt hb (k := 0) (by decide)
    have hu0' := t56_usize_agree (by decide) hu0 fun q hq => t56_leaf hpre hS8 hc hA hm f1 hq
    have a40 : g' 40 = b0 := by
      rw [hkp 40 (by decide)]
      have hal : E.load 5 8 8 = E.base 7 + BitVec.ofInt 64 0 := hA.m.aliases (.load 5 8 8) 7 0 rfl
      rw [ofInt_zero, BitVec.add_zero, ProverAsm.Bus.X64.Coarsen.load_usize (region5 hc hgh.2.2.2.2 st.data) hu0,
        BitVec.ofNat_toNat, BitVec.setWidth_eq] at hal
      exact hal.symm
    have hc' : SetCut (loC s) = true := rfl
    refine .done _ (.inr ⟨g', .inl (hA.next (B := loC s) hm hpc e1 (fresh2_none (Nat.le_of_eq rfl)) (fun q hq => ?_)
      (fun q hq => ?_) (fun a h => dirty_cov (H := fun _ _ => False) (g := g) (g' := g') hc hc' (hkp 17 (by decide))
        (hkp 22 (by decide)) (fun q hq => hq) a h fun _ h => h)
      (site_keep hA.p (fun x hx => hkp x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) (com_leaf hpre hS8 hc hA hcom hm f1)
        (fun h => buf_leaf hpre hc hA h hm f1) (fun q h => reads_move hpre hS8 hc hA hm f1 h)
        fun j' o' hS2 => ?_)), hkp 26 (by decide)⟩)
    · simp only [loC, rowAl, List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append] at hq
      rcases hq with rfl | rfl
      · show g' 37 = g' 23 + BitVec.ofInt 64 0
        rw [ofInt_zero, BitVec.add_zero, hkp 37 (by decide), hkp 23 (by decide), g37]
      · show Env.load ((loC s).envAt k g' st'.data) 5 8 8 = g' 40 + BitVec.ofInt 64 0
        rw [ofInt_zero, BitVec.add_zero, a40, ProverAsm.Bus.X64.Coarsen.load_usize
          (region5 hc' ((hkp 22 (by decide)).trans hgh.2.2.2.2) st'.data) hu0', BitVec.ofNat_toNat,
          BitVec.setWidth_eq]
    · simp only [loC, jB, List.mem_append, List.mem_singleton] at hq
      rcases hq with rfl | rfl
      · show (g' 26).toNat < 32
        rw [hkp 26 (by decide)]
        exact hj32
      · show (g' 50).toNat < 65536
        rw [h50, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hx16
    · obtain ⟨rfl, rfl⟩ := SiteAt.uniq hS hS2
      exact ⟨hle, hb', h50, hx16⟩
  · -- `clmul`'s call
    have hal : ∀ d : MachineData, ∀ x, x ∈ 17 :: keepS →
        Cfg.gC σ4 [(.rax, 44), (.rdx, 45)] [] E d x = g x := fun d x hx => by
      rw [gC_clmul (by rintro rfl; exact absurd hx (by decide)) (by rintro rfl; exact absurd hx (by decide))]
      exact gOf_svKeep k4 hx
    have hrdi : reg st1.data .rdi = kWord (LeanVM.Parameters.g ^ (B.x j s o % 2 ^ 16)) := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hargs.1]
      have := tables_arg (t := 0) hpre hS8 hA hgh.2.2.2.2 hb hcom (by decide) (loIx_eval hx) (Nat.mod_lt _ (by decide))
      simpa using this
    have hrsi : reg st1.data .rsi = kWord (LeanVM.Parameters.g ^ (2 ^ 16 * (B.x j s o / 2 ^ 16))) := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hargs.2]
      have := tables_arg (t := 1) hpre hS8 hA hgh.2.2.2.2 hb hcom (by decide)
        (by rw [hiIx_eval hx hx32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
        (by omega)
      simpa using this
    refine (clmul_set hcl hSc hpre hS8 hc rfl hA hcom hb (tables_born hpre hS8 hA hgh.2.2.2.2 hb hcom) hm hpc f4
      hrsp rfl e4 (Nat.le_of_eq rfl) (fun d => hal d 17 (by decide))
      (fun d => hal d 22 (by decide)) (fun st2 q hq => ?_) (fun st2 q hq => ?_)
      fun st2 hq hcom2 hb2 hbuf2 hrd2 => ?_).mono fun _ h => .inr ⟨_, .inr h, hal _ 26 (by decide)⟩
    · simp only [rC, rowAl, List.mem_singleton] at hq
      subst hq
      show Cfg.gC σ4 [(.rax, 44), (.rdx, 45)] [] E st2.data 37 =
        Cfg.gC σ4 [(.rax, 44), (.rdx, 45)] [] E st2.data 23 + BitVec.ofInt 64 0
      rw [ofInt_zero, BitVec.add_zero, hal st2.data 37 (by decide), hal st2.data 23 (by decide), g37]
    · simp only [rC, jB, List.mem_singleton] at hq
      subst hq
      show (Cfg.gC σ4 [(.rax, 44), (.rdx, 45)] [] E st2.data 26).toNat < 32
      rw [hal st2.data 26 (by decide)]
      exact hj32
    · refine site_keep hA.p (fun x hx => hal st2.data x (List.mem_cons_of_mem _ hx)) hcom2 hbuf2 hrd2
        fun j' o' hS2 => ?_
      obtain ⟨rfl, rfl⟩ := SiteAt.uniq hS hS2
      obtain ⟨-, hrax, hrdx, -⟩ := hq
      refine ⟨hle, hb2, ?_, ?_⟩
      · show st2.data.regs.get64 .rax = _
        rw [show st2.data.regs.get64 .rax = reg st2.data .rax from rfl, hrax, hrdi, hrsi]
      · show st2.data.regs.get64 .rdx = _
        rw [show st2.data.regs.get64 .rdx = reg st2.data .rdx from rfl, hrdx, hrdi, hrsi]

/-- **From `TABLES` built, at each site.** -/
theorem cC_step (hp : Placed code k) (hpre : B.Pre) (hS8 : 8 ≤ B.S) {Sc : Nat} (hcl : ClmulSpec Sc)
    (hSc : Sc + 8 ≤ B.S) (h1 : 1 ≤ s) (h5 : s ≤ 5)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (cC s)
      (AtSite B s 1) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g',
      (At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (loC s)
        (AtSite B s 4) g' st' ∨
      At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (rC s)
        (AtSite B s 3) g' st') ∧ g' 26 = g 26) st := by
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5) with rfl | rfl | rfl | rfl | rfl
  · exact c_step hp hpre hS8 hcl hSc wC1 wC1_edges wC1_frame wC1_stops wC_rsp.1
      ⟨wC_args.1, wC_args.2.1⟩ (by decide +kernel) hA
  · exact c_step hp hpre hS8 hcl hSc wC2 wC2_edges wC2_frame wC2_stops wC_rsp.2.1
      ⟨wC_args.2.2.1, wC_args.2.2.2.1⟩ (by decide +kernel) hA
  · exact c_step hp hpre hS8 hcl hSc wC3 wC3_edges wC3_frame wC3_stops wC_rsp.2.2.1
      ⟨wC_args.2.2.2.2.1, wC_args.2.2.2.2.2.1⟩ (by decide +kernel) hA
  · exact c_step hp hpre hS8 hcl hSc wC4 wC4_edges wC4_frame wC4_stops wC_rsp.2.2.2.1
      ⟨wC_args.2.2.2.2.2.2.1, wC_args.2.2.2.2.2.2.2.1⟩ (by decide +kernel) hA
  · exact c_step hp hpre hS8 hcl hSc wC5 wC5_edges wC5_frame wC5_stops wC_rsp.2.2.2.2
      ⟨wC_args.2.2.2.2.2.2.2.2.1, wC_args.2.2.2.2.2.2.2.2.2⟩ (by decide +kernel) hA

end

end

end ProverAsm.Layout.FillJob.Block.Set
