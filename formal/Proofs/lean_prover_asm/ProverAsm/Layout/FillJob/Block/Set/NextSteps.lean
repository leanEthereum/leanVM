module

public import ProverAsm.Layout.FillJob.Block.Set.Next

/-!
# `SET`'s block closure: the steps from a site's value to the next site

From each cut where site `s ≤ 4`'s value is known, the walk tests `gpow`'s length against site `s + 1`'s index and
`TABLES`' `Once` word: site `s + 1`'s start (`SiteIn`). Two shapes of walk:

- `gA_step`, from `gpow[x]`'s load at sites 1 to 3 (`gC s`): the length tested `≤` (ghost 43), the leaves
  `OnceLock::initialize`'s call, `TABLES` built, `gpow[x]`'s load;
- `nB_step`, from `gpow[x]`'s load at site 4, after `clmul` (`rC s`) and at `TABLES[0][x]`'s load (`loC s`): the
  length tested `>`, the leaves `gpow[x]`'s load, `OnceLock::initialize`'s call (none when `TABLES` is built),
  `TABLES` built.

`gC_next`, `rC_next`, `loC_next`: each site's walk, through its shape.
-/

namespace ProverAsm.Layout.FillJob.Block.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Contract.Layout.GPowInit (GPowInitSpec gPowInitializeLabel)

@[expose] public section

section
variable [Host] {k : Nat} {B : Blk}

/-- **At site `s`'s start**: `gpow[x]`'s load, `TABLES` built, or past `OnceLock::initialize`'s call. -/
def SiteIn (B : Blk) (k s : Nat) (st : MachineState) : Prop :=
  ∃ g', At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (gC s)
      (AtSite B s 0) g' st ∨
    At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (cC s)
      (AtSite B s 1) g' st ∨
    At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (iC s)
      (AtSite B s 2) g' st

variable {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
  {s ph j o : Nat}

/-- **The value and `gpow`'s length at `gpow[x]`'s load** `gC s`, `s ≤ 4`. -/
theorem gC_vl (hpre : B.Pre) (hS8 : 8 ≤ B.S) (h4 : s ≤ 4)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (gC s) P g st)
    (hS : SiteAt B s 0 j o g st.data) :
    (Sym.load 7 0 8).eval ((gC s).envAt k g st.data) = kWord (B.ctx.gAt (B.x j s o)) ∧
      (Sym.var 43).eval ((gC s).envAt k g st.data) = BitVec.ofNat 64 B.ctx.gpow.size := by
  obtain ⟨kk, hgh, -, -, -, -, hph, g28, -, -, -, g38⟩ := hS
  obtain ⟨gb, -, -, hlen, -⟩ := gpow_cut (k := k) hpre hS8 rfl hA hgh.2.2.1
  refine ⟨gC_val hA hph ?_, ?_⟩
  · rw [idxOf_eval]
    split
    · rename_i h
      show g 28 = _
      rw [g28, h]
      rfl
    · exact g38 ‹_›
  · show g 43 = _
    apply BitVec.eq_of_toNat_eq
    rw [hph.2.1 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]

/-- **The value and `gpow`'s length after `clmul`** (`rC s`). -/
theorem rC_vl (hpre : B.Pre) (hS8 : 8 ≤ B.S)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (rC s) P g st)
    (hS : SiteAt B s 3 j o g st.data) :
    (Block.redS (.var 44) (.var 45)).eval ((rC s).envAt k g st.data) = kWord (B.ctx.gAt (B.x j s o)) ∧
      (Sym.load 3 48 8).eval ((rC s).envAt k g st.data) = BitVec.ofNat 64 B.ctx.gpow.size := by
  obtain ⟨kk, hgh, -, -, -, -, hph, -⟩ := hS
  obtain ⟨gb, -, hl48, -⟩ := gpow_cut (k := k) hpre hS8 rfl hA hgh.2.2.1
  exact ⟨rC_val hph _ rfl rfl, hl48⟩

/-- **The value and `gpow`'s length at `TABLES[0][x]`'s load** (`loC s`). -/
theorem loC_vl (hpre : B.Pre) (hS8 : 8 ≤ B.S)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (loC s) P g st)
    (hS : SiteAt B s 4 j o g st.data) :
    (Sym.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8).eval ((loC s).envAt k g st.data) =
        kWord (B.ctx.gAt (B.x j s o)) ∧
      (Sym.load 3 48 8).eval ((loC s).envAt k g st.data) = BitVec.ofNat 64 B.ctx.gpow.size := by
  obtain ⟨kk, hgh, hcom, -, -, -, hph, -⟩ := hS
  obtain ⟨gb, -, hl48, -⟩ := gpow_cut (k := k) hpre hS8 rfl hA hgh.2.2.1
  exact ⟨loC_val hpre hS8 hA hgh.2.2.2.2 hcom hph, hl48⟩

/-- **From `gpow[x]`'s load at sites 1 to 3**: site `s + 1`'s start. -/
theorem gA_step (hp : Placed code k) (hpre : B.Pre) (hS8 : 8 ≤ B.S) {Sc : Nat} (hgi : GPowInitSpec B.rt Sc)
    (hSc : Sc + 8 ≤ B.S) (h1 : 1 ≤ s) (h3 : s ≤ 3) {S0 S1 S2 : SState} {σ0 σ1 σ2 : List (Nat × Sym)}
    (hw : run code (jumpTable code) cuts (gC s).i (gC s).S = some
      [⟨[(onceS, true), (leS (.var 43) (idxL (s + 1)), true)], S0, .call gPowInitializeLabel (iC (s + 1)).i⟩,
        ⟨[(onceS, false), (leS (.var 43) (idxL (s + 1)), true)], S1, .at (cC (s + 1)).i⟩,
        ⟨[(leS (.var 43) (idxL (s + 1)), false)], S2, .at (gC (s + 1)).i⟩])
    (he : (callOk2 σ0 [] [] (gC s) (iC (s + 1)) 7 S0 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σ1 (gC s) (cC (s + 1)) 7 S1 dirtyAll && edgeOk2 σ2 (gC s) (gC (s + 1)) 7 S2 dirtyAll) = true)
    (hf : (frameOk true S0 && frameOk true S1 && frameOk true S2) = true) (hrsp : S0.reg .rsp = some (.ptr 0 0))
    (hk : (svKeep σ0 (keepN s) && svKeep σ1 (keepN s) && svKeep σ2 (keepN s)) = true)
    (his : (svIs σ0 (nxIs s (.load 7 0 8) ++ []) && svIs σ1 (nxIs s (.load 7 0 8) ++ tIs) &&
      svIs σ2 (nxIs s (.load 7 0 8) ++ gIs s (.var 43))) = true)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (gC s)
      (AtSite B s 0) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ SiteIn B k (s + 1) st') st := by
  simp only [Bool.and_eq_true] at he hf hk his
  obtain ⟨⟨e0, e1⟩, e2⟩ := he
  obtain ⟨⟨f0, f1⟩, f2⟩ := hf
  obtain ⟨⟨k0, k1⟩, k2⟩ := hk
  obtain ⟨⟨i0, i1⟩, i2⟩ := his
  obtain ⟨j, o, hS⟩ := AtSite.unpack hA.p
  have hc : SetCut (gC s) = true := rfl
  have h6 : (gC s).rs[6]? = some (23, 16) := rfl
  obtain ⟨hv, h43⟩ := gC_vl hpre hS8 (by omega) hA hS
  have hS' := hS
  obtain ⟨kk, hgh, hcom, -, -, -, -, g28, ho, hra, -⟩ := hS'
  obtain ⟨gb, -, -, hlen, -⟩ := gpow_cut (k := k) hpre hS8 hc hA hgh.2.2.1
  have hcnd : (leS (.var 43) (idxL (s + 1))).eval ((gC s).envAt k g st.data) =
      decide (B.ctx.gpow.size ≤ B.x j (s + 1) o) :=
    Block.leCond_eval h43 (idxL_eval h6 hra g28 (s + 1)) hlen (by have := x_lt hra ho (s + 1); omega)
  obtain ⟨v, hw0, hb0, hon⟩ := once_cut (k := k) hc hgh.2.2.2.2 hcom
  refine At2.walk hp hA hw ⟨rfl, trivial, trivial, trivial⟩ ⟨fun st1 ⟨hm, ⟨c0, c1, _⟩, hpc⟩ => ?_,
    fun st' ⟨hm, ⟨c0, c1, _⟩, hpc⟩ => ?_, fun st' ⟨hm, ⟨c1, _⟩, hpc⟩ => ?_, trivial⟩
  · have hv0 : v ≠ 0 := by have := hon.symm.trans c0; simpa using this
    exact (next_i hpre hS8 hgi hSc hc rfl h6 hA h1 (by omega) hS hv hm hpc f0 hrsp e0 k0 i0 hw0 hv0
      (of_decide_eq_true (hcnd.symm.trans c1))).mono fun _ h =>
        h.elim (fun h => .inr ⟨_, .inr (.inr h)⟩) .inl
  · have hv0 : v = 0 := by have := hon.symm.trans c0; simpa using this
    have hT := tIs_of (A := gC s) (k := k) (g := g) (st := st) (List.all_eq_true.mpr fun q hq =>
      List.all_eq_true.mp i1 q (List.mem_append_right _ hq))
    exact .done _ (.inr ⟨_, .inr (.inl (next_c hpre hS8 hc h6 hA h1 (by omega) hS hv hm hpc e1 le_rfl f1 k1
      (List.all_eq_true.mpr fun q hq => List.all_eq_true.mp i1 q (by simpa using List.mem_append_left _ hq))
      hT.1 hT.2 (hb0 hv0) (of_decide_eq_true (hcnd.symm.trans c1))))⟩)
  · exact .done _ (.inr ⟨_, .inl (next_g hpre hS8 hc h6 hA h1 (by omega) hS hv (fun _ => h43) hm hpc e2 f2 k2 i2
      (Nat.lt_of_not_le (of_decide_eq_false (hcnd.symm.trans c1))))⟩)

/-- **From a cut with site `s ≤ 4`'s value, the length tested `>`**: site `s + 1`'s start. -/
theorem nB_step (hp : Placed code k) (hpre : B.Pre) (hS8 : 8 ≤ B.S) {Sc : Nat} (hgi : GPowInitSpec B.rt Sc)
    (hSc : Sc + 8 ≤ B.S) (hc : SetCut A = true) (h6 : A.rs[6]? = some (23, 16))
    (hret : A.ret = (iC (s + 1)).i) (h1 : 1 ≤ s) (h4 : s ≤ 4) {vS L : Sym}
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A
      (AtSite B s ph) g st)
    (hvL : ∀ j o, SiteAt B s ph j o g st.data →
      vS.eval (A.envAt k g st.data) = kWord (B.ctx.gAt (B.x j s o)) ∧
        L.eval (A.envAt k g st.data) = BitVec.ofNat 64 B.ctx.gpow.size)
    {S0 S1 S2 : SState} {σ0 σ1 σ2 : List (Nat × Sym)} {cs : List Nat} {p2 : Nat}
    (hcall : (∀ j o, SiteAt B s ph j o g st.data → Built st.data.dmem) ∨
      (A.born = [] ∧ S1.reg .rsp = some (.ptr 0 0)))
    (hw : run code (jumpTable code) cs A.i A.S = some
      [⟨[(gtS L (idxL (s + 1)), true)], S0, .at (gC (s + 1)).i⟩,
        ⟨[(onceS, true), (gtS L (idxL (s + 1)), false)], S1, .call gPowInitializeLabel (iC (s + 1)).i⟩,
        ⟨[(onceS, false), (gtS L (idxL (s + 1)), false)], S2, .at (cC (s + 1)).i⟩])
    (he : (edgeOk2 σ0 A (gC (s + 1)) 7 S0 dirtyAll &&
      callOk2 σ1 [] [] A (iC (s + 1)) 7 S1 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σ2 A (cC (s + 1)) p2 S2 dirtyAll) = true) (hp2 : 7 ≤ p2)
    (hf : (frameOk true S0 && frameOk true S1 && frameOk true S2) = true)
    (hk : (svKeep σ0 (keepN s) && svKeep σ1 (keepN s) && svKeep σ2 (keepN s)) = true)
    (his : (svIs σ0 (nxIs s vS ++ gIs s L) && svIs σ1 (nxIs s vS ++ []) && svIs σ2 (nxIs s vS ++ [])) = true)
    (hT : gOf σ2 (A.envAt k g st.data) 40 = (A.envAt k g st.data).load 5 8 8 ∧
      gOf σ2 (A.envAt k g st.data) 41 = (A.envAt k g st.data).load 5 32 8) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ SiteIn B k (s + 1) st') st := by
  simp only [Bool.and_eq_true] at he hf hk his
  obtain ⟨⟨e0, e1⟩, e2⟩ := he
  obtain ⟨⟨f0, f1⟩, f2⟩ := hf
  obtain ⟨⟨k0, k1⟩, k2⟩ := hk
  obtain ⟨⟨i0, i1⟩, i2⟩ := his
  obtain ⟨j, o, hS⟩ := AtSite.unpack hA.p
  obtain ⟨hv, hL⟩ := hvL j o hS
  have hS' := hS
  obtain ⟨kk, hgh, hcom, -, -, -, -, g28, ho, hra, -⟩ := hS'
  obtain ⟨gb, -, -, hlen, -⟩ := gpow_cut (k := k) hpre hS8 hc hA hgh.2.2.1
  have hcnd : (gtS L (idxL (s + 1))).eval (A.envAt k g st.data) =
      decide (B.x j (s + 1) o < B.ctx.gpow.size) :=
    Block.gtCond_eval hL (idxL_eval h6 hra g28 (s + 1)) hlen (by have := x_lt hra ho (s + 1); omega)
  obtain ⟨v, hw0, hb0, hon⟩ := once_cut (k := k) hc hgh.2.2.2.2 hcom
  refine At2.walk hp hA hw ⟨trivial, by show (Host.addrOf (k + A.ret)).toBitVec = _; rw [hret], trivial, trivial⟩
    ⟨fun st' ⟨hm, ⟨c0, _⟩, hpc⟩ => ?_, fun st1 ⟨hm, ⟨c0, c1, _⟩, hpc⟩ => ?_,
      fun st' ⟨hm, ⟨c0, c1, _⟩, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inr ⟨_, .inl (next_g hpre hS8 hc h6 hA h1 h4 hS hv (fun _ => hL) hm hpc e0 f0 k0 i0
      (of_decide_eq_true (hcnd.symm.trans c0)))⟩)
  · have hv0 : v ≠ 0 := by have := hon.symm.trans c0; simpa using this
    have hle := Nat.le_of_not_lt (of_decide_eq_false (hcnd.symm.trans c1))
    rcases hcall with hB | ⟨hborn, hrsp⟩
    · exact absurd ((hw0.2.symm.trans (hB j o hS).2)) hv0
    · exact (next_i hpre hS8 hgi hSc hc hborn h6 hA h1 h4 hS hv hm hpc f1 hrsp e1 k1 i1 hw0 hv0 hle).mono
        fun _ h => h.elim (fun h => .inr ⟨_, .inr (.inr h)⟩) .inl
  · have hv0 : v = 0 := by have := hon.symm.trans c0; simpa using this
    exact .done _ (.inr ⟨_, .inr (.inl (next_c hpre hS8 hc h6 hA h1 h4 hS hv hm hpc e2 hp2 f2 k2 i2 hT.1 hT.2 (hb0 hv0)
      (Nat.le_of_not_lt (of_decide_eq_false (hcnd.symm.trans c1)))))⟩)

/-- **From `gpow[x]`'s load at sites 1 to 4**: site `s + 1`'s start. -/
theorem gC_next (hp : Placed code k) (hpre : B.Pre) (hS8 : 8 ≤ B.S) {Sc : Nat} (hgi : GPowInitSpec B.rt Sc)
    (hSc : Sc + 8 ≤ B.S) (h1 : 1 ≤ s) (h4 : s ≤ 4)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (gC s)
      (AtSite B s 0) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ SiteIn B k (s + 1) st') st := by
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) with rfl | rfl | rfl | rfl
  · exact gA_step hp hpre hS8 hgi hSc le_rfl (by decide) wG1 wG1_edges wG1_frame wG_rsp.1 (by decide +kernel)
      (by decide +kernel) hA
  · exact gA_step hp hpre hS8 hgi hSc (by decide) (by decide) wG2 wG2_edges wG2_frame wG_rsp.2.1
      (by decide +kernel) (by decide +kernel) hA
  · exact gA_step hp hpre hS8 hgi hSc (by decide) le_rfl wG3 wG3_edges wG3_frame wG_rsp.2.2.1
      (by decide +kernel) (by decide +kernel) hA
  · exact nB_step hp hpre hS8 hgi hSc rfl rfl rfl (by decide) le_rfl hA (fun _ _ h => gC_vl hpre hS8 le_rfl hA h)
      (.inr ⟨rfl, wG_rsp.2.2.2⟩) wG4 wG4_edges le_rfl wG4_frame (by decide +kernel) (by decide +kernel)
      (tIs_of (by decide +kernel))

/-- **From after `clmul` at sites 1 to 4**: site `s + 1`'s start. -/
theorem rC_next (hp : Placed code k) (hpre : B.Pre) (hS8 : 8 ≤ B.S) {Sc : Nat} (hgi : GPowInitSpec B.rt Sc)
    (hSc : Sc + 8 ≤ B.S) (h1 : 1 ≤ s) (h4 : s ≤ 4)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (rC s)
      (AtSite B s 3) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ SiteIn B k (s + 1) st') st := by
  have hvL := fun j o (h : SiteAt B s 3 j o g st.data) => rC_vl hpre hS8 hA h
  have hB : ∀ j o, SiteAt B s 3 j o g st.data → Built st.data.dmem := fun _ _ h => by obtain ⟨_, _, _, _, _, _, ⟨-, hb, -⟩, -⟩ := h; exact hb
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) with rfl | rfl | rfl | rfl
  · exact nB_step hp hpre hS8 hgi hSc rfl rfl rfl le_rfl (by decide) hA hvL (.inl hB) wR1 wR1_edges le_rfl
      wR1_frame (by decide +kernel) (by decide +kernel)
      (tIs_of (by decide +kernel))
  · exact nB_step hp hpre hS8 hgi hSc rfl rfl rfl (by decide) (by decide) hA hvL (.inl hB) wR2 wR2_edges le_rfl
      wR2_frame (by decide +kernel) (by decide +kernel)
      (tIs_of (by decide +kernel))
  · exact nB_step hp hpre hS8 hgi hSc rfl rfl rfl (by decide) (by decide) hA hvL (.inl hB) wR3 wR3_edges le_rfl
      wR3_frame (by decide +kernel) (by decide +kernel)
      (tIs_of (by decide +kernel))
  · exact nB_step hp hpre hS8 hgi hSc rfl rfl rfl (by decide) le_rfl hA hvL (.inl hB) wR4 wR4_edges le_rfl
      wR4_frame (by decide +kernel) (by decide +kernel)
      (tIs_of (by decide +kernel))

/-- **From `TABLES[0][x]`'s load at sites 1 to 4**: site `s + 1`'s start. -/
theorem loC_next (hp : Placed code k) (hpre : B.Pre) (hS8 : 8 ≤ B.S) {Sc : Nat} (hgi : GPowInitSpec B.rt Sc)
    (hSc : Sc + 8 ≤ B.S) (h1 : 1 ≤ s) (h4 : s ≤ 4)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (loC s)
      (AtSite B s 4) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ SiteIn B k (s + 1) st') st := by
  have hvL := fun j o (h : SiteAt B s 4 j o g st.data) => loC_vl hpre hS8 hA h
  have hB : ∀ j o, SiteAt B s 4 j o g st.data → Built st.data.dmem := fun _ _ h => by obtain ⟨_, _, _, _, _, _, ⟨-, hb, -⟩, -⟩ := h; exact hb
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) with rfl | rfl | rfl | rfl
  · exact nB_step hp hpre hS8 hgi hSc rfl rfl rfl le_rfl (by decide) hA hvL (.inl hB) wLo1 wLo1_edges
      (by decide) wLo1_frame (by decide +kernel) (by decide +kernel)
      (tIs_lo hA (by decide +kernel) (by decide +kernel))
  · exact nB_step hp hpre hS8 hgi hSc rfl rfl rfl (by decide) (by decide) hA hvL (.inl hB) wLo2 wLo2_edges
      (by decide) wLo2_frame (by decide +kernel) (by decide +kernel)
      (tIs_lo hA (by decide +kernel) (by decide +kernel))
  · exact nB_step hp hpre hS8 hgi hSc rfl rfl rfl (by decide) (by decide) hA hvL (.inl hB) wLo3 wLo3_edges
      (by decide) wLo3_frame (by decide +kernel) (by decide +kernel)
      (tIs_lo hA (by decide +kernel) (by decide +kernel))
  · exact nB_step hp hpre hS8 hgi hSc rfl rfl rfl (by decide) le_rfl hA hvL (.inl hB) wLo4 wLo4_edges
      (by decide) wLo4_frame (by decide +kernel) (by decide +kernel)
      (tIs_lo hA (by decide +kernel) (by decide +kernel))

end

end

end ProverAsm.Layout.FillJob.Block.Set
