module

public import ProverAsm.Layout.FillJob.Block.Set.SiteKit

/-!
# `SET`'s block closure: a site's start

A leaf from a cut of `SET`'s shape at site `s`'s start, its index `x` computed: `enter_g` at `gpow[x]`'s load
(`gC s`, `x` below `gpow`'s length, the word a new region of read bytes), `enter_c` with `TABLES` built (`cC s`, its
buffers born), `enter_i` at `OnceLock::initialize`'s call (to `iC s`, `TABLES` unbuilt). Each takes the target's
facts and gives the rest: the new regions, the aliases, the bounds, the dirty ranges.
-/

namespace ProverAsm.Layout.FillJob.Block.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel TablesBuilt)
open ProverAsm.Contract.Layout.GPowInit (GPowInitSpec gPowInitializeLabel)
open ProverAsm.Bus.X64.Coarsen (add64)

@[expose] public section

theorem ofInt_zero : BitVec.ofInt 64 (0 : Int) = 0#64 := rfl

/-- `8 x`, as `x * 8`. -/
theorem mul8_eq (x : Nat) : BitVec.ofNat 64 x * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_comm]

section
variable [Host] {k : Nat} {B : Blk} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {Sy : SState} {st' : MachineState} {σ : List (Nat × Sym)}

/-- `TABLES`' 56 bytes are region 5 of a cut of `SET`'s shape. -/
theorem region5 (hc : SetCut A = true) (h22 : g 22 = addrOf gPowTablesLabel) (d : MachineData) :
    (A.envAt k g d).regions[5]? = some (addrOf gPowTablesLabel, 56) := by
  show (A.regions g)[5]? = _
  rw [Cut.regions_get, setCut_rs hc (by decide), ← h22]
  rfl

/-- **A leaf at `TABLES`' built cut** `cC s`. -/
theorem enter_c (hpre : B.Pre) (hS8 : 8 ≤ B.S) (hc : SetCut A = true) {s : Nat}
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A P g st)
    (hcom : Com B st.data) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + (cC s).i)) {p : Nat} (hok : edgeOk2 σ A (cC s) p Sy dirtyAll = true)
    (hp7 : 7 ≤ p) {buf : Bool}
    (hf : frameOk buf Sy = true) (hg22 : g 22 = addrOf gPowTablesLabel) (hb : Built st.data.dmem)
    (h17 : gOf σ (A.envAt k g st.data) 17 = g 17) (h22 : gOf σ (A.envAt k g st.data) 22 = g 22)
    (h40 : gOf σ (A.envAt k g st.data) 40 = (A.envAt k g st.data).load 5 8 8)
    (h41 : gOf σ (A.envAt k g st.data) 41 = (A.envAt k g st.data).load 5 32 8)
    (h37 : gOf σ (A.envAt k g st.data) 37 = gOf σ (A.envAt k g st.data) 23)
    (h26 : (gOf σ (A.envAt k g st.data) 26).toNat < 32)
    (hP : Built st'.data.dmem → AtSite B s 1 (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (cC s) (AtSite B s 1)
      (gOf σ (A.envAt k g st.data)) st' := by
  set E := A.envAt k g st.data with hE
  set g' := gOf σ E with hg'
  have hfb : g 17 = Fragment.fragBase B.m0 := by
    show g 17 = rspOf B.m0 - BitVec.ofNat 64 8
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  obtain ⟨σr, hrt⟩ := hcom.2.1
  have hag : ∀ p, T56 p → st'.data.dmem.get? p = st.data.dmem.get? p := fun p hp =>
    t56_leaf hpre hS8 hc hA hm hf hp
  have hb' : Built st'.data.dmem := built_agree hb hag
  obtain ⟨b0, hu0, -⟩ := tables_buf hpre hS8 hrt hb (k := 0) (by decide)
  obtain ⟨b1, hu1, -⟩ := tables_buf hpre hS8 hrt hb (k := 1) (by decide)
  have hu0' := t56_usize_agree (by decide) hu0 hag
  have hu1' := t56_usize_agree (by decide) hu1 hag
  have hr5 := region5 (k := k) hc hg22 st.data
  have a40 : g' 40 = b0 := h40.trans (by
    rw [ProverAsm.Bus.X64.Coarsen.load_usize hr5 hu0, BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have a41 : g' 41 = b1 := h41.trans (by
    rw [ProverAsm.Bus.X64.Coarsen.load_usize hr5 hu1, BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hc' : SetCut (cC s) = true := rfl
  have hr5' := region5 (k := k) (A := cC s) hc' (h22.trans hg22) st'.data
  refine hA.next (B := cC s) hm hpc hok
    (fun r hr => fresh_tables hpre hS8 (com_leaf hpre hS8 hc hA hcom hm hf).2.1 hb' (h17.trans hfb)
      (h22.trans hg22) (by have h := hu0'; rw [← a40] at h; exact h) (by have h := hu1'; rw [← a41] at h; exact h) r (by omega))
    (fun q hq => ?_) (fun q hq => ?_)
    (fun a h => dirty_cov (H := fun _ _ => False) (g := g) (g' := g') hc hc' h17 h22 (fun q hq => hq) a h
      fun _ h => h) (hP hb')
  · simp only [cC, tablesC, rowAl, List.mem_cons, List.not_mem_nil, or_false, List.cons_append,
      List.nil_append] at hq
    rcases hq with rfl | rfl | rfl
    · show g' 37 = g' 23 + BitVec.ofInt 64 0
      rw [ofInt_zero, BitVec.add_zero, h37]
    · show Env.load ((cC s).envAt k g' st'.data) 5 8 8 = g' 40 + BitVec.ofInt 64 0
      rw [ofInt_zero, BitVec.add_zero, a40, ProverAsm.Bus.X64.Coarsen.load_usize hr5' hu0', BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    · show Env.load ((cC s).envAt k g' st'.data) 5 32 8 = g' 41 + BitVec.ofInt 64 0
      rw [ofInt_zero, BitVec.add_zero, a41, ProverAsm.Bus.X64.Coarsen.load_usize hr5' hu1', BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
  · simp only [cC, tablesC, List.mem_append] at hq
    rcases hq with hq | hq
    · simp only [jB, List.mem_singleton] at hq
      subst hq
      exact h26
    · exact bdOf_lt _ s q hq

/-- **A leaf at `gpow[x]`'s load** `gC s`, `x` below `gpow`'s length. -/
theorem enter_g (hpre : B.Pre) (hS8 : 8 ≤ B.S) (hc : SetCut A = true) {s : Nat}
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A P g st)
    (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + (gC s).i)) (hok : edgeOk2 σ A (gC s) 7 Sy dirtyAll = true)
    (hg22 : g 22 = addrOf gPowTablesLabel)
    (h17 : gOf σ (A.envAt k g st.data) 17 = g 17) (h22 : gOf σ (A.envAt k g st.data) 22 = g 22)
    (h37 : gOf σ (A.envAt k g st.data) 37 = gOf σ (A.envAt k g st.data) 23)
    (h26 : (gOf σ (A.envAt k g st.data) 26).toNat < 32) {x : Nat} {gb : BitVec 64}
    (hx : (idxOf s).2.eval ((gC s).envAt k (gOf σ (A.envAt k g st.data)) st'.data) = BitVec.ofNat 64 x)
    (h42 : gOf σ (A.envAt k g st.data) 42 = gb)
    (h39 : gOf σ (A.envAt k g st.data) 39 = gb + BitVec.ofNat 64 x * BitVec.ofNat 64 8)
    (hlt : x < B.a.gpow.size) (hnwG : NoWrap gb (8 * B.a.gpow.size))
    (hrG : ∀ i < 8 * B.a.gpow.size, B.a.reads (gb + BitVec.ofNat 64 i))
    (hP : AtSite B s 0 (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (gC s) (AtSite B s 0)
      (gOf σ (A.envAt k g st.data)) st' := by
  set E := A.envAt k g st.data with hE
  set g' := gOf σ E with hg'
  have hfb : g 17 = Fragment.fragBase B.m0 := by
    show g 17 = rspOf B.m0 - BitVec.ofNat 64 8
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have a39 : g' 39 = off gb (8 * x) := by rw [h39, mul8_eq]
  have hnw : NoWrap (off gb (8 * x)) 8 := by
    unfold NoWrap at hnwG ⊢
    rw [off, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hk : Kept B.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hc' : SetCut (gC s) = true := rfl
  have h0' : ((gC s).regions g')[0]? = some (Fragment.fragBase B.m0, 2336) := by
    show some (g' 17, 2336) = _
    rw [h17, hfb]
  have h5' : ((gC s).regions g')[5]? = some (addrOf gPowTablesLabel, 56) := by
    show some (g' 22, 56) = _
    rw [h22, hg22]
  have hrd : ∀ b n, ((gC s).regions g')[7]? = some (b, n) → 0 < n ∧ NoWrap b n ∧
      ∀ i < n, InRegions (fillEnvRegions .set B.y ++ fillRodata) (b + BitVec.ofNat 64 i) ∨
        B.a.reads (b + BitVec.ofNat 64 i) := by
    intro b n hb
    have hb' : (some (g' 39, 8) : Option (BitVec 64 × Nat)) = some (b, n) := hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [a39]
    refine ⟨by decide, hnw, fun i hi => .inr ?_⟩
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hrG _ (by omega)
  refine hA.next (B := gC s) hm hpc hok
    (fresh_reads hpre hS8 hk rfl (by simp [gC]) (by simp [gC]) (fun r hr hro => ?_) h0' h5' hrd)
    (fun q hq => ?_) (fun q hq => ?_)
    (fun a h => dirty_cov (H := fun _ _ => False) (g := g) (g' := g') hc hc' h17 h22 (fun q hq => hq) a h
      fun _ h => h) hP
  · have hr8 : r < 8 := hr
    have key : ∀ r < 8, r ∉ ([1, 2, 3, 4, 6, 7] : List Nat) → r = 0 ∨ r = 5 := by decide
    exact key r hr8 hro
  · simp only [gC, rowAl, List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append] at hq
    rcases hq with rfl | rfl
    · show g' 37 = g' 23 + BitVec.ofInt 64 0
      rw [ofInt_zero, BitVec.add_zero, h37]
    · show BinOp.apply .add .W64 (g' 42) (BinOp.apply .mul .W64 ((idxOf s).2.eval ((gC s).envAt k g' st'.data))
        (BitVec.ofNat 64 8)) = g' 39 + BitVec.ofInt 64 0
      rw [ofInt_zero, BitVec.add_zero, add64, mul64, hx, h42, h39]
  · simp only [gC, jB, List.mem_singleton] at hq
    subst hq
    exact h26

/-- **A leaf at `OnceLock::initialize`'s call**, `TABLES` unbuilt: at `iC s` or a stop. -/
theorem enter_i (hpre : B.Pre) (hS8 : 8 ≤ B.S) {Sc : Nat} (hgi : GPowInitSpec B.rt Sc) (hSc : Sc + 8 ≤ B.S)
    (hc : SetCut A = true) (hborn : A.born = []) {s : Nat}
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A P g st)
    (hcom : Com B st.data) {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call gPowInitializeLabel (iC s).i)) (hf : frameOk true Sy = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    (hok : callOk2 σ [] [] A (iC s) 7 Sy dirtyAll [(5, 0, 56)] [] = true)
    {v : Nat} (hw : WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 v) (hv : v ≠ 0)
    {bf : ProverAsm.Model.Witness.Tables.Buf 8}
    (hbuf : BufAt st.data.dmem (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) bf)
    (h17 : ∀ d, Cfg.gC σ [] [] (A.envAt k g st.data) d 17 = g 17)
    (h22 : ∀ d, Cfg.gC σ [] [] (A.envAt k g st.data) d 22 = g 22)
    (h37 : ∀ d, Cfg.gC σ [] [] (A.envAt k g st.data) d 37 = Cfg.gC σ [] [] (A.envAt k g st.data) d 23)
    (h26 : ∀ d, (Cfg.gC σ [] [] (A.envAt k g st.data) d 26).toNat < 32)
    (hP : ∀ st2 : MachineState, Com B st2.data → Built st2.data.dmem →
      BufAt st2.data.dmem (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) bf →
      (∀ q, B.a.reads q → st2.data.dmem.get? q = st.data.dmem.get? q) →
      AtSite B s 2 (Cfg.gC σ [] [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 =>
      At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (iC s) (AtSite B s 2)
        (Cfg.gC σ [] [] (A.envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 := by
  have hun : ¬ TablesBuilt st1.data.dmem := by
    have := (wordAt_agree hw fun i hi => t56_leaf hpre hS8 hc hA hm hf (by
      rw [show addrOf gPowTablesLabel + 48#64 + BitVec.ofNat 64 i =
        addrOf gPowTablesLabel + BitVec.ofNat 64 (48 + i) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact inRange_off _ (by omega))).2
    unfold TablesBuilt
    rw [this]
    exact hv
  have hc' : SetCut (iC s) = true := rfl
  refine init_set hgi hSc hpre hS8 hc hc' hborn hA hcom hm hpc hf hrsp rfl hok (by simp [iC, rowRs, baseRs])
    h17 h22 hun hbuf (fun st2 q hq => ?_) (fun st2 q hq => ?_) hP
  · simp only [iC, rowAl, List.mem_singleton] at hq
    subst hq
    show Cfg.gC σ [] [] (A.envAt k g st.data) st2.data 37 =
      Cfg.gC σ [] [] (A.envAt k g st.data) st2.data 23 + BitVec.ofInt 64 0
    rw [ofInt_zero, BitVec.add_zero, h37]
  · simp only [iC, jB, List.mem_singleton] at hq
    subst hq
    exact h26 st2.data

end

end

end ProverAsm.Layout.FillJob.Block.Set
