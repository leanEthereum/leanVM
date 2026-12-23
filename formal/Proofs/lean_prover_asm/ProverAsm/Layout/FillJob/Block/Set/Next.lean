module

public import ProverAsm.Layout.FillJob.Block.Set.OpStep
public import ProverAsm.Layout.FillJob.Block.Set.Sites

/-!
# `SET`'s block closure: from a site's value to the next site

At the cuts where site `s`'s value is known (`gC s` from `gpow`, `rC s` after `clmul`, `loC s` from `TABLES[0]`),
the walk stores the value in its ghost and starts site `s + 1`.

- `site_next`: site `s + 1`'s facts from site `s`'s, the value and the index;
- `idxL_eval`: site `n`'s index as the walks load it;
- `gC_val`, `loC_val`: the value read at `gC s` and `loC s` (`rC_val` gives `rC s`'s);
- `next_g`, `next_c`, `next_i`: a leaf from such a cut to site `s + 1`'s `gpow[x]` load, to `TABLES` built, to
  `OnceLock::initialize`'s call.
-/

namespace ProverAsm.Layout.FillJob.Block.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Contract.Layout.GPowInit (GPowInitSpec gPowInitializeLabel)
open ProverAsm.Bus.X64.Coarsen (add64)

@[expose] public section

/-- The ghosts kept from site `s`'s value to site `s + 1`: the frame's base and `keepS` but the index (38) and
site `s`'s value. -/
def keepN (s : Nat) : List Nat := 17 :: keepS.filter fun x => x != 38 && x != valG s

theorem valG_eq {s : Nat} (h1 : 1 ≤ s) (h4 : s ≤ 4) : valG s = 31 + s := by
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) with rfl | rfl | rfl | rfl <;> rfl

theorem keepN_mem {s x : Nat} (h1 : 1 ≤ s) (h4 : s ≤ 4) (hx : x ∈ keepS) (h38 : x ≠ 38) (hv : x ≠ 31 + s) :
    x ∈ keepN s := by
  simp only [keepN, List.mem_cons, List.mem_filter, valG_eq h1 h4]
  exact .inr ⟨hx, by simp [h38, hv]⟩

/-- Site `n`'s index register's value: R14's `o` at site 3, else RBX's ghost 38. -/
theorem idxOf_eval [Kraken.Labels] (env : Env) (n : Nat) :
    (idxOf n).2.eval env = if n = 3 then env.vars 28 else env.vars 38 := by
  unfold idxOf
  split <;> simp_all [Sym.eval]

section
variable [Host] {k : Nat} {B : Blk}

/-- **Site `s + 1`'s facts** from site `s`'s, its value and the next index. -/
theorem site_next {s ph' j o : Nat} {kk : LeanVM.Parameters.E} (h1 : 1 ≤ s) (h4 : s ≤ 4) {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hgh : Gh B g) (hrow : RowF B j g d) (hsf : SiteF B j s g d)
    (hop : B.ctx.prog.getD (B.row j).pc default = .set o kk)
    (hk : ∀ x ∈ keepN s, g' x = g x) (hv : g' (valG s) = kWord (B.ctx.gAt (B.x j s o)))
    (h38 : s + 1 ≠ 3 → g' 38 = BitVec.ofNat 64 (B.x j (s + 1) o)) (hcom : Com B d')
    (hbuf : BufAt d'.dmem (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) (B.bufAt j))
    (hrd : ∀ q, B.a.reads q → d'.dmem.get? q = d.dmem.get? q) (hph : PhaseF B j (s + 1) o ph' g' d') :
    AtSite B (s + 1) ph' g' d' := by
  obtain ⟨g18, g19, g20, g21, g22⟩ := hgh
  obtain ⟨g26, hjc, g27, g36, -⟩ := hrow
  obtain ⟨o', k', hop', g37, ⟨hsr, hnw, hrr⟩, g28, ho, g29, g30, g31, hvals, -⟩ := hsf
  obtain ⟨rfl, rfl⟩ : o' = o ∧ k' = kk := by
    have := hop'.symm.trans hop
    simp only [ProverAsm.Model.Witness.Tables.Op.set.injEq] at this
    exact this
  have e : ∀ x ∈ keepS, x ≠ 38 → x ≠ 31 + s → g' x = g x := fun x hx a b => hk x (keepN_mem h1 h4 hx a b)
  have e' : ∀ x ∈ keepS, x < 32 ∨ 38 < x → g' x = g x := fun x hx h => e x hx (by omega) (by omega)
  refine ⟨⟨(e' 18 (by decide) (by omega)).trans g18, (e' 19 (by decide) (by omega)).trans g19,
      (e' 20 (by decide) (by omega)).trans g20, (e' 21 (by decide) (by omega)).trans g21,
      (e' 22 (by decide) (by omega)).trans g22⟩, hcom, j,
    ⟨by rw [e' 26 (by decide) (by omega)]; exact g26, hjc, (e' 27 (by decide) (by omega)).trans g27,
      by rw [e 36 (by decide) (by omega) (by omega)]; exact g36, hbuf⟩,
    ⟨_, _, hop', by rw [e 37 (by decide) (by omega) (by omega), e' 23 (by decide) (by omega)]; exact g37,
      by rw [e' 23 (by decide) (by omega)]; exact ⟨srowAt_agree hsr fun i hi => hrd _ (hrr i hi), hnw, hrr⟩,
      (e' 28 (by decide) (by omega)).trans g28, ho, (e' 29 (by decide) (by omega)).trans g29,
      (e' 30 (by decide) (by omega)).trans g30, (e' 31 (by decide) (by omega)).trans g31, fun s' hs' hs1 => ?_,
      h38⟩, _, _, hop, hph⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hs' with hlt | rfl
  · have hmem : valG s' ∈ keepS := by
      rw [valG_eq hs1 (by omega)]
      rcases (by omega : s' = 1 ∨ s' = 2 ∨ s' = 3 ∨ s' = 4) with rfl | rfl | rfl | rfl <;> decide
    rw [e _ hmem (by rw [valG_eq hs1 (by omega)]; omega) (by rw [valG_eq hs1 (by omega)]; omega)]
    exact hvals s' hlt hs1
  · exact hv

/-- **Site `n`'s index as the walks load it** (`idxL n`), at a cut whose region 6 is the row: the index. -/
theorem idxL_eval {A : Cut2} (h6 : A.rs[6]? = some (23, 16)) {g : Nat → BitVec 64} {d : MachineData} {j o : Nat}
    (hra : RowAt B j (g 23) d) (h28 : g 28 = BitVec.ofNat 64 o) (n : Nat) :
    (idxL n).eval (A.envAt k g d) = BitVec.ofNat 64 (B.x j n o) := by
  have hb : (A.envAt k g d).base 6 = g 23 := by
    show (((A.regions g)[6]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get, h6]
    rfl
  have hsr := hra.1
  have w : ∀ {o' v : Nat}, WordAt d.dmem (g 23 + BitVec.ofNat 64 o') 4 v →
      (A.envAt k g d).load 6 o' 4 = BitVec.ofNat 64 v := fun h =>
    ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) (by rw [hb]; exact h)
  match n with
  | 0 => exact w hsr.2.2.2
  | 1 => exact w (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hsr.1)
  | 2 => exact w hsr.2.1
  | 3 => exact h28
  | 4 => exact w hsr.2.2.1
  | n + 5 => exact w hsr.2.2.2

/-- **A site's facts with its row `j` and its `Op`'s offset `o`.** -/
def SiteAt (B : Blk) (s ph j o : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ kk, Gh B g ∧ Com B d ∧ RowF B j g d ∧ SiteF B j s g d ∧ B.ctx.prog.getD (B.row j).pc default = .set o kk ∧
    PhaseF B j s o ph g d ∧ g 28 = BitVec.ofNat 64 o ∧ o < 2 ^ 32 ∧ RowAt B j (g 23) d ∧ g 37 = g 23 ∧
    (s ≠ 3 → g 38 = BitVec.ofNat 64 (B.x j s o))

/-- **A site's facts, unpacked**: one `Op` offset `o` for the site and its phase. -/
theorem AtSite.unpack {s ph : Nat} {g : Nat → BitVec 64} {d : MachineData} (h : AtSite B s ph g d) :
    ∃ j o, SiteAt B s ph j o g d := by
  obtain ⟨hgh, hcom, j, hrow, hsf, o, kk, hop, hph⟩ := h
  have hsf' := hsf
  obtain ⟨o', k', hop', g37, hra, g28, ho, -, -, -, -, g38⟩ := hsf
  obtain ⟨rfl, rfl⟩ : o' = o ∧ k' = kk := by
    have := hop'.symm.trans hop
    simp only [ProverAsm.Model.Witness.Tables.Op.set.injEq] at this
    exact this
  exact ⟨j, o', k', hgh, hcom, hrow, hsf', hop, hph, g28, ho, hra, g37, g38⟩

/-- `TABLES`' `Once` word is not `0`, as the walks test it. -/
def onceS : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.load 5 48 4) (.load 5 48 4)) (.lit 0))

/-- `a ≤ b`, unsigned, as the walks test it (`cmp`, `jbe`). -/
def leS (a b : Sym) : SBool := .or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)

/-- `a > b`, unsigned, as the walks test it (`cmp`, `ja`). -/
def gtS (a b : Sym) : SBool := .and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))

/-- What an edge from site `s`'s value sets: the value, and site `s + 1`'s index but at site 3 (`o`). -/
def nxIs (s : Nat) (v : Sym) : List (Nat × Sym) :=
  (valG s, v) :: (if s + 1 = 3 then [] else [(38, idxL (s + 1))])

/-- And to site `s + 1`'s `gpow[x]` load: `gpow`'s buffer, the word's address, `gpow`'s length `L` (but at site 5). -/
def gIs (s : Nat) (L : Sym) : List (Nat × Sym) :=
  [(42, .load 3 40 8), (39, .bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (idxL (s + 1)) (.lit 8)))] ++
    (if s + 1 = 5 then [] else [(43, L)])

/-- And to `TABLES` built: its buffers. -/
def tIs : List (Nat × Sym) := [(40, .load 5 8 8), (41, .load 5 32 8)]

section
variable {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **`ctx`'s `gpow`** at a cut of `SET`'s shape: its buffer and length as loaded. -/
theorem gpow_cut (hpre : B.Pre) (hS8 : 8 ≤ B.S) (hc : SetCut A = true)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A P g st)
    (g20 : g 20 = B.y.ctx) :
    ∃ gb : BitVec 64, (A.envAt k g st.data).load 3 40 8 = gb ∧
      (A.envAt k g st.data).load 3 48 8 = BitVec.ofNat 64 B.ctx.gpow.size ∧ B.ctx.gpow.size < 2 ^ 64 ∧
      KsAt B.m0.dmem gb B.a.gpow.toList ∧ ∀ i < 8 * B.a.gpow.size, B.a.reads (gb + BitVec.ofNat 64 i) := by
  obtain ⟨gb, hgbR, hlenR, hks, hksR⟩ := gpow_reads hpre
  have hr3 : (A.envAt k g st.data).regions[3]? = some (g 20, 96) := by
    show (A.regions g)[3]? = _
    rw [Cut.regions_get, setCut_rs hc (by decide)]
    rfl
  have hgbE : UsizeAt st.data.dmem (g 20 + BitVec.ofNat 64 40) gb.toNat := by
    rw [g20]; exact usize_cut hpre hS8 hc hA hgbR
  have hlenE : UsizeAt st.data.dmem (g 20 + BitVec.ofNat 64 48) B.a.gpow.size := by
    rw [g20]; exact usize_cut hpre hS8 hc hA hlenR
  refine ⟨gb, ?_, ProverAsm.Bus.X64.Coarsen.load_usize hr3 hlenE, hlenR.1, hks, hksR⟩
  rw [ProverAsm.Bus.X64.Coarsen.load_usize hr3 hgbE, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **`TABLES`' `Once` word** at a cut of `SET`'s shape, as the walks test it: `v`, `0` once built. -/
theorem once_cut (hc : SetCut A = true) (g22 : g 22 = addrOf gPowTablesLabel) (hcom : Com B st.data) :
    ∃ v, WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 v ∧ (v = 0 → Built st.data.dmem) ∧
      onceS.eval (A.envAt k g st.data) = !decide (v = 0) := by
  obtain ⟨σ, hrt⟩ := hcom.2.1
  obtain ⟨v, hw, hv⟩ := once_word hrt
  have hb5 : (A.envAt k g st.data).base 5 = addrOf gPowTablesLabel :=
    (Env.base_eq (region5 (k := k) hc g22 st.data)).trans rfl
  have hw' : WordAt (A.envAt k g st.data).mem0 ((A.envAt k g st.data).base 5 + BitVec.ofNat 64 48) 4 v := by
    rw [hb5]; exact hw
  refine ⟨v, hw, fun h => by subst h; exact hw, ?_⟩
  have := once_eval hw' hv
  simp only [onceS, SBool.eval] at this ⊢
  rw [this]

end

section
variable {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The value at `gpow[x]`'s load** `gC s`: `gpow[x]`. -/
theorem gC_val {s j o : Nat}
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) H (gC s) P g st)
    (hph : PhaseF B j s o 0 g st.data)
    (hx : (idxOf s).2.eval ((gC s).envAt k g st.data) = BitVec.ofNat 64 (B.x j s o)) :
    (Sym.load 7 0 8).eval ((gC s).envAt k g st.data) = kWord (B.ctx.gAt (B.x j s o)) := by
  obtain ⟨hlt, -, hks⟩ := hph
  have hal := hA.m.aliases (.bin .add .W64 (.var 42) (.bin .mul .W64 (idxOf s).2 (.lit 8))) 7 0
    (by show List.lookup _ (gC s).aliases = _; simp [gC, rowAl, List.lookup]; rfl)
  rw [ofInt_zero, BitVec.add_zero] at hal
  have hb : ((gC s).envAt k g st.data).base 7 + BitVec.ofNat 64 0 = off (g 42) (8 * B.x j s o) := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← hal]
    show BinOp.apply .add .W64 (g 42) (BinOp.apply .mul .W64 ((idxOf s).2.eval _) (BitVec.ofNat 64 8)) = _
    rw [add64, mul64, hx, mul8_eq]
  show Env.load _ 7 0 8 = _
  rw [Block.load_word (x := B.ctx.gpow[B.x j s o]) (by rw [hb]; exact gpow_word hks hlt), gAt_of_lt _ hlt]

/-- **The value at `TABLES[0][x]`'s load** `loC s`: `g^x`. -/
theorem loC_val (hpre : B.Pre) (hS8 : 8 ≤ B.S) {s j o : Nat}
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) H (loC s) P g st)
    (g22 : g 22 = addrOf gPowTablesLabel) (hcom : Com B st.data) (hph : PhaseF B j s o 4 g st.data) :
    (Sym.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8).eval ((loC s).envAt k g st.data) =
      kWord (B.ctx.gAt (B.x j s o)) := by
  obtain ⟨hle, hb, h50, hx16⟩ := hph
  obtain ⟨σ, hrt⟩ := hcom.2.1
  obtain ⟨b0, hu0, -, -, hw0, -⟩ := tables_buf hpre hS8 hrt hb (k := 0) (by decide)
  have hc : SetCut (loC s) = true := rfl
  have hal : ((loC s).envAt k g st.data).load 5 8 8 = ((loC s).envAt k g st.data).base 7 + BitVec.ofInt 64 0 :=
    hA.m.aliases (.load 5 8 8) 7 0 rfl
  have hu0' : UsizeAt st.data.dmem (addrOf gPowTablesLabel + BitVec.ofNat 64 8) b0.toNat := hu0
  rw [ofInt_zero, BitVec.add_zero, ProverAsm.Bus.X64.Coarsen.load_usize (region5 hc g22 st.data) hu0',
    BitVec.ofNat_toNat, BitVec.setWidth_eq] at hal
  have h8 : (BinOp.apply .mul .W64 (g 50) (BitVec.ofNat 64 8)).toNat = 8 * B.x j s o := by
    rw [mul64, h50, mul8_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  show Env.load _ 7 (0 + (BinOp.apply .mul .W64 (g 50) (BitVec.ofNat 64 8)).toNat) 8 = _
  have hw := hw0 (B.x j s o) hx16
  rw [show 2 ^ (16 * 0) * B.x j s o = B.x j s o by simp] at hw
  rw [h8, Nat.zero_add, Block.load_word (x := LeanVM.Parameters.g ^ B.x j s o) (by rw [← hal]; exact hw),
    gAt_of_le _ hle]

end

/-! ## A leaf from site `s`'s value to site `s + 1` -/

section
variable {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
  {Sy : SState} {σ : List (Nat × Sym)} {s ph j o : Nat} {vS : Sym}

/-- **The ghosts at a leaf to site `s + 1`**: kept, the value, the next index. -/
theorem nx_ghosts {l : List (Nat × Sym)} (h1 : 1 ≤ s) (h4 : s ≤ 4) (h6 : A.rs[6]? = some (23, 16))
    (hS : SiteAt B s ph j o g st.data)
    (hv : vS.eval (A.envAt k g st.data) = kWord (B.ctx.gAt (B.x j s o))) (hkeep : svKeep σ (keepN s) = true)
    (his : svIs σ (nxIs s vS ++ l) = true) :
    (∀ x ∈ keepN s, gOf σ (A.envAt k g st.data) x = g x) ∧
      gOf σ (A.envAt k g st.data) (valG s) = kWord (B.ctx.gAt (B.x j s o)) ∧
      (s + 1 ≠ 3 → gOf σ (A.envAt k g st.data) 38 = BitVec.ofNat 64 (B.x j (s + 1) o)) ∧
      gOf σ (A.envAt k g st.data) 17 = g 17 ∧ gOf σ (A.envAt k g st.data) 22 = g 22 ∧
      gOf σ (A.envAt k g st.data) 37 = gOf σ (A.envAt k g st.data) 23 ∧
      gOf σ (A.envAt k g st.data) 28 = BitVec.ofNat 64 o ∧ (gOf σ (A.envAt k g st.data) 26).toNat < 32 := by
  obtain ⟨-, -, -, hrow, -, -, -, g28, -, hra, g37, -⟩ := hS
  have hk : ∀ x ∈ keepN s, gOf σ (A.envAt k g st.data) x = g x := fun x hx => gOf_svKeep hkeep hx
  have kp : ∀ x ∈ keepS, x < 32 ∨ 38 < x → gOf σ (A.envAt k g st.data) x = g x := fun x hx h =>
    hk x (keepN_mem h1 h4 hx (by omega) (by omega))
  have hj32 : (g 26).toNat < 32 := by
    have := hrow.1
    have := hrow.2.1
    have : B.cnt ≤ 32 := by unfold Blk.cnt; simp only [ProverAsm.Model.Witness.Tables.runRows]; omega
    omega
  refine ⟨hk, (gOf_svIs his (List.mem_append_left _ (List.mem_cons_self ..))).trans hv, fun h => ?_,
    hk 17 (List.mem_cons_self ..), kp 22 (by decide) (by omega),
    by rw [hk 37 (keepN_mem h1 h4 (by decide) (by omega) (by omega)), kp 23 (by decide) (by omega), g37],
    (kp 28 (by decide) (by omega)).trans g28, by rw [kp 26 (by decide) (by omega)]; exact hj32⟩
  rw [gOf_svIs (e := idxL (s + 1)) his (List.mem_append_left _ (by simp [nxIs, h])), idxL_eval h6 hra g28]

/-- Site `s + 1`'s index register at a cut of its: the index. -/
theorem idxOf_next {g' : Nat → BitVec 64} {c : Cut2} {d : MachineData} (h28 : g' 28 = BitVec.ofNat 64 o)
    (h38 : s + 1 ≠ 3 → g' 38 = BitVec.ofNat 64 (B.x j (s + 1) o)) :
    (idxOf (s + 1)).2.eval (c.envAt k g' d) = BitVec.ofNat 64 (B.x j (s + 1) o) := by
  rw [idxOf_eval]
  split
  · rename_i h3
    show g' 28 = _
    rw [h28, h3]
    rfl
  · exact h38 ‹_›

/-- **A leaf to site `s + 1`'s `gpow[x]` load** (`gC (s + 1)`), `x` below `gpow`'s length. -/
theorem next_g (hpre : B.Pre) (hS8 : 8 ≤ B.S) (hc : SetCut A = true) (h6 : A.rs[6]? = some (23, 16))
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A P g st)
    (h1 : 1 ≤ s) (h4 : s ≤ 4) (hS : SiteAt B s ph j o g st.data)
    (hv : vS.eval (A.envAt k g st.data) = kWord (B.ctx.gAt (B.x j s o))) {L : Sym}
    (hL : s + 1 ≠ 5 → L.eval (A.envAt k g st.data) = BitVec.ofNat 64 B.ctx.gpow.size) {st' : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (gC (s + 1)).i))
    (hok : edgeOk2 σ A (gC (s + 1)) 7 Sy dirtyAll = true) (hf : frameOk true Sy = true)
    (hkeep : svKeep σ (keepN s) = true) (his : svIs σ (nxIs s vS ++ gIs s L) = true)
    (hlt : B.x j (s + 1) o < B.ctx.gpow.size) :
    At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (gC (s + 1))
      (AtSite B (s + 1) 0) (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hk, hval, h38, k17, k22, h37, k28, h26⟩ := nx_ghosts h1 h4 h6 hS hv hkeep his
  obtain ⟨kk, hgh, hcom, hrow, hsf, hop, -, g28, -, hra, -, -⟩ := hS
  obtain ⟨gb, hl40, -, hlen, hks, hksR⟩ := gpow_cut hpre hS8 hc hA hgh.2.2.1
  set E := A.envAt k g st.data with hE
  have mem : ∀ q ∈ gIs s L, q ∈ nxIs s vS ++ gIs s L := fun q h => List.mem_append_right _ h
  have h42 : gOf σ E 42 = gb := (gOf_svIs (e := .load 3 40 8) his (mem _ (by simp [gIs]))).trans hl40
  have h39 : gOf σ E 39 = gb + BitVec.ofNat 64 (B.x j (s + 1) o) * BitVec.ofNat 64 8 := by
    rw [gOf_svIs (e := .bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (idxL (s + 1)) (.lit 8))) his
      (mem _ (by simp [gIs]))]
    show BinOp.apply .add .W64 (E.load 3 40 8) (BinOp.apply .mul .W64 ((idxL (s + 1)).eval E)
      (BitVec.ofNat 64 8)) = _
    rw [add64, mul64, hl40, idxL_eval h6 hra g28]
  have hnwG : NoWrap gb (8 * B.a.gpow.size) := by have h := hks.1; simpa using h
  have h43 : s + 1 ≠ 5 → (gOf σ E 43).toNat = B.ctx.gpow.size := fun h5 => by
    rw [gOf_svIs (e := L) his (mem _ (by simp [gIs, h5])), hL h5, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  have hks' : KsAt st'.data.dmem (gOf σ E 42) B.ctx.gpow.toList := by
    rw [h42]
    exact ksAt_agree hks fun i hi => leaf_reads hpre hS8 hc hA hm hf
      (hksR i (by have h := hi; simp only [Array.length_toList] at h; exact h))
  exact enter_g hpre hS8 hc hA hm hpc hok hgh.2.2.2.2 k17 k22 h37 h26 (idxOf_next k28 h38) h42 h39 hlt hnwG hksR
    (site_next h1 h4 hgh hrow hsf hop hk hval h38 (com_leaf hpre hS8 hc hA hcom hm hf)
      (buf_leaf hpre hc hA hrow.2.2.2.2 hm hf) (fun q h => reads_move hpre hS8 hc hA hm hf h)
      ⟨hlt, h43, hks'⟩)

/-- `TABLES`' buffers, as an edge that sets them gives them. -/
theorem tIs_of (h : svIs σ tIs = true) :
    gOf σ (A.envAt k g st.data) 40 = (A.envAt k g st.data).load 5 8 8 ∧
      gOf σ (A.envAt k g st.data) 41 = (A.envAt k g st.data).load 5 32 8 :=
  ⟨gOf_svIs (x := 40) (e := .load 5 8 8) h (by simp [tIs]),
    gOf_svIs (x := 41) (e := .load 5 32 8) h (by simp [tIs])⟩

/-- `TABLES`' buffers from `TABLES[0][x]`'s load (`loC s`), whose region 7 is `TABLES[0]`: kept, and set. -/
theorem tIs_lo {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) H (loC s) P g st)
    (hk : svKeep σ [40] = true) (h : svIs σ [(41, .load 5 32 8)] = true) :
    gOf σ ((loC s).envAt k g st.data) 40 = ((loC s).envAt k g st.data).load 5 8 8 ∧
      gOf σ ((loC s).envAt k g st.data) 41 = ((loC s).envAt k g st.data).load 5 32 8 := by
  refine ⟨(gOf_svKeep hk (List.mem_singleton_self _)).trans ?_, gOf_svIs h (List.mem_singleton_self _)⟩
  have hal : ((loC s).envAt k g st.data).load 5 8 8 = ((loC s).envAt k g st.data).base 7 + BitVec.ofInt 64 0 :=
    hA.m.aliases (.load 5 8 8) 7 0 rfl
  rw [hal, ofInt_zero, BitVec.add_zero]
  rfl

/-- **A leaf to `TABLES` built at site `s + 1`** (`cC (s + 1)`), `gpow` at most the index. -/
theorem next_c (hpre : B.Pre) (hS8 : 8 ≤ B.S) (hc : SetCut A = true) (h6 : A.rs[6]? = some (23, 16))
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A P g st)
    (h1 : 1 ≤ s) (h4 : s ≤ 4) (hS : SiteAt B s ph j o g st.data)
    (hv : vS.eval (A.envAt k g st.data) = kWord (B.ctx.gAt (B.x j s o))) {st' : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cC (s + 1)).i))
    {p : Nat} (hok : edgeOk2 σ A (cC (s + 1)) p Sy dirtyAll = true) (hp7 : 7 ≤ p) (hf : frameOk true Sy = true)
    (hkeep : svKeep σ (keepN s) = true) (his : svIs σ (nxIs s vS ++ []) = true)
    (h40 : gOf σ (A.envAt k g st.data) 40 = (A.envAt k g st.data).load 5 8 8)
    (h41 : gOf σ (A.envAt k g st.data) 41 = (A.envAt k g st.data).load 5 32 8) (hb : Built st.data.dmem)
    (hle : B.ctx.gpow.size ≤ B.x j (s + 1) o) :
    At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (cC (s + 1))
      (AtSite B (s + 1) 1) (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hk, hval, h38, k17, k22, h37, -, h26⟩ := nx_ghosts h1 h4 h6 hS hv hkeep his
  obtain ⟨kk, hgh, hcom, hrow, hsf, hop, -⟩ := hS
  exact enter_c hpre hS8 hc hA hcom hm hpc hok hp7 hf hgh.2.2.2.2 hb k17 k22
    h40 h41 h37 h26
    fun hb' => site_next h1 h4 hgh hrow hsf hop hk hval h38 (com_leaf hpre hS8 hc hA hcom hm hf)
      (buf_leaf hpre hc hA hrow.2.2.2.2 hm hf) (fun q h => reads_move hpre hS8 hc hA hm hf h) ⟨hle, hb'⟩

/-- **A leaf to `OnceLock::initialize`'s call at site `s + 1`** (to `iC (s + 1)`), `TABLES` unbuilt. -/
theorem next_i (hpre : B.Pre) (hS8 : 8 ≤ B.S) {Sc : Nat} (hgi : GPowInitSpec B.rt Sc) (hSc : Sc + 8 ≤ B.S)
    (hc : SetCut A = true) (hborn : A.born = []) (h6 : A.rs[6]? = some (23, 16))
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A P g st)
    (h1 : 1 ≤ s) (h4 : s ≤ 4) (hS : SiteAt B s ph j o g st.data)
    (hv : vS.eval (A.envAt k g st.data) = kWord (B.ctx.gAt (B.x j s o))) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call gPowInitializeLabel (iC (s + 1)).i))
    (hf : frameOk true Sy = true) (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    (hok : callOk2 σ [] [] A (iC (s + 1)) 7 Sy dirtyAll [(5, 0, 56)] [] = true)
    (hkeep : svKeep σ (keepN s) = true) (his : svIs σ (nxIs s vS ++ []) = true)
    {v : Nat} (hw : WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 v) (hv0 : v ≠ 0)
    (hle : B.ctx.gpow.size ≤ B.x j (s + 1) o) :
    Eventually (step1 Host.exe) (fun st2 =>
      At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (iC (s + 1))
        (AtSite B (s + 1) 2) (Cfg.gC σ [] [] (A.envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 := by
  obtain ⟨hk, hval, h38, k17, k22, h37, -, h26⟩ := nx_ghosts h1 h4 h6 hS hv hkeep his
  obtain ⟨kk, hgh, hcom, hrow, hsf, hop, -⟩ := hS
  exact enter_i hpre hS8 hgi hSc hc hborn hA hcom hm hpc hf hrsp hok hw hv0 hrow.2.2.2.2 (fun _ => k17)
    (fun _ => k22) (fun _ => h37) (fun _ => h26) fun st2 hcom2 hb2 hbuf2 hrd2 =>
      site_next h1 h4 hgh hrow hsf hop hk hval h38 hcom2 hbuf2 hrd2 ⟨hle, hb2⟩

end

omit [Host] in
/-- **Site `n`'s index is below `2^32`**: a field of the row, or the `Op`'s offset. -/
theorem x_lt {j o : Nat} {a : BitVec 64} {d : MachineData} (hra : RowAt B j a d) (ho : o < 2 ^ 32) (n : Nat) :
    B.x j n o < 2 ^ 32 := by
  have hsr := hra.1
  match n with
  | 0 => exact Block.wordAt4_lt hsr.2.2.2
  | 1 => exact Block.wordAt4_lt hsr.1
  | 2 => exact Block.wordAt4_lt hsr.2.1
  | 3 => exact ho
  | 4 => exact Block.wordAt4_lt hsr.2.2.1
  | n + 5 => exact Block.wordAt4_lt hsr.2.2.2

end

end

end ProverAsm.Layout.FillJob.Block.Set
