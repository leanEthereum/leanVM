module

public import ProverAsm.Layout.FillJob.Block.Set.Enter
public import ProverAsm.Layout.FillJob.Block.Ghosts
public import ProverAsm.Layout.FillJob.Block.Reduce

/-!
# `SET`'s block closure: the sites' steps

- `site_keep`, `site_move`: a site's facts across an edge that keeps the ghosts `keepS` (the bases, the row, its `Op`, the values
  so far, the index), the bytes the claims read and the buffer, for phases with no ghost of their own (`cC`, `iC`);
- `rC_val`: after `clmul`'s return (`rC s`), the walk's reduction of the product is the site's value;
- `i_step`: after `OnceLock::initialize`'s return (`iC s`), `TABLES` built (`cC s`).
-/

namespace ProverAsm.Layout.FillJob.Block.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)

@[expose] public section

/-- The ghosts a site's facts read: the bases, the row, its `Op`, the values so far, `j`, `32 t`, the count, the
index. -/
def keepS : List Nat := [18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]

section
variable [Kraken.Labels] {B : Blk}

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

/-- **A site's row and `Op`'s offset are its ghosts'**: `j` (26) and `o` (28). -/
theorem SiteAt.uniq {s ph ph' j j' o o' : Nat} {g : Nat → BitVec 64} {d d' : MachineData}
    (h : SiteAt B s ph j o g d) (h' : SiteAt B s ph' j' o' g d') : j' = j ∧ o' = o := by
  obtain ⟨-, -, -, ⟨r26, -⟩, -, -, -, g28, ho, -⟩ := h
  obtain ⟨-, -, -, ⟨r26', -⟩, -, -, -, g28', ho', -⟩ := h'
  refine ⟨r26'.symm.trans r26, ?_⟩
  have := congrArg BitVec.toNat (g28'.symm.trans g28)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact this

/-- **A site's facts across an edge** that keeps the ghosts `keepS`, the phase's facts given. -/
theorem site_keep {s ph ph' : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData} (h : AtSite B s ph g d)
    (hg : ∀ x ∈ keepS, g' x = g x) (hcom : Com B d')
    (hbuf : ∀ {bf : ProverAsm.Model.Witness.Tables.Buf 8},
      BufAt d.dmem (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) bf →
      BufAt d'.dmem (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) bf)
    (hrd : ∀ q, B.a.reads q → d'.dmem.get? q = d.dmem.get? q)
    (hph : ∀ j o, SiteAt B s ph j o g d → PhaseF B j s o ph' g' d') : AtSite B s ph' g' d' := by
  obtain ⟨j, o, hS⟩ := AtSite.unpack h
  have hS' := hS
  obtain ⟨kk, ⟨g18, g19, g20, g21, g22⟩, -, ⟨g26, hjc, g27, g36, hbf⟩,
    ⟨o', k', hop', g37, ⟨hsr, hnw, hrr⟩, g28, ho, g29, g30, g31, hvals, g38⟩, hop, -⟩ := hS'
  have e : ∀ x ∈ keepS, g' x = g x := hg
  refine ⟨⟨(e 18 (by decide)).trans g18, (e 19 (by decide)).trans g19, (e 20 (by decide)).trans g20,
      (e 21 (by decide)).trans g21, (e 22 (by decide)).trans g22⟩, hcom, j,
    ⟨by rw [e 26 (by decide)]; exact g26, hjc, (e 27 (by decide)).trans g27, by rw [e 36 (by decide)]; exact g36,
      hbuf hbf⟩,
    ⟨o', k', hop', by rw [e 37 (by decide), e 23 (by decide)]; exact g37,
      by rw [e 23 (by decide)]; exact ⟨srowAt_agree hsr fun i hi => hrd _ (hrr i hi), hnw, hrr⟩,
      (e 28 (by decide)).trans g28, ho, (e 29 (by decide)).trans g29, (e 30 (by decide)).trans g30,
      (e 31 (by decide)).trans g31, fun s' hs' h1 => ?_, fun h3 => (e 38 (by decide)).trans (g38 h3)⟩,
    o, kk, hop, hph j o hS⟩
  have hv : valG s' ∈ keepS := by
    unfold valG
    split <;> decide
  rw [e _ hv]
  exact hvals s' hs' h1

/-- **A site's facts across an edge**, `TABLES` built, the ghosts `keepS` kept, for phases with no ghost of their
own (`cC`, `iC`). -/
theorem site_move {s ph ph' : Nat} (hph : ph = 1 ∨ ph = 2) (hph' : ph' = 1 ∨ ph' = 2) {g g' : Nat → BitVec 64}
    {d d' : MachineData} (h : AtSite B s ph g d) (hg : ∀ x ∈ keepS, g' x = g x) (hcom : Com B d')
    (hbuf : ∀ {bf : ProverAsm.Model.Witness.Tables.Buf 8},
      BufAt d.dmem (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) bf →
      BufAt d'.dmem (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) bf)
    (hrd : ∀ q, B.a.reads q → d'.dmem.get? q = d.dmem.get? q) (hb : Built d'.dmem) : AtSite B s ph' g' d' :=
  site_keep h hg hcom hbuf hrd fun j o h0 => by
    obtain ⟨-, -, -, -, -, -, h0, -⟩ := h0
    have hle : B.ctx.gpow.size ≤ B.x j s o := by rcases hph with rfl | rfl <;> exact h0.1
    rcases hph' with rfl | rfl <;> exact ⟨hle, hb⟩


/-- **The site's value after `clmul`**: the walk's reduction of the product's words (ghosts 44, 45) is
`kWord (g_at x)`. -/
theorem rC_val {s j o : Nat} {g : Nat → BitVec 64} {d : MachineData} (h : PhaseF B j s o 3 g d) (env : Env)
    (h44 : env.vars 44 = g 44) (h45 : env.vars 45 = g 45) :
    (Block.redS (.var 44) (.var 45)).eval env = kWord (B.ctx.gAt (B.x j s o)) := by
  obtain ⟨hle, -, e44, e45⟩ := h
  rw [Block.redS_eval]
  show reduceTail (env.vars 44) (env.vars 45) = _
  rw [h44, h45, e44, e45, reduceTail_clmul, gAt_of_le _ hle, kWord_gPow_split (B.x j s o)]

end

section
variable [Host] {k : Nat} {B : Blk}

/-- **After `OnceLock::initialize`'s return**: `TABLES` built. -/
theorem i_step (hpre : B.Pre) (hS8 : 8 ≤ B.S) {s : Nat} {cs : List (SBool × Bool)} {Sy : SState}
    {σ : List (Nat × Sym)}
    (hw : run code (jumpTable code) cuts (iC s).i (iC s).S = some [⟨cs, Sy, .at (cC s).i⟩])
    (hok : edgeOk2 σ (iC s) (cC s) 7 Sy dirtyAll = true) (hf : frameOk true Sy = true)
    (hkeep : svKeep σ (17 :: keepS) = true) (his : svIs σ [(40, .load 5 8 8), (41, .load 5 32 8)] = true)
    (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (iC s)
      (AtSite B s 2) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (cC s)
        (AtSite B s 1) g' st' ∧ g' 26 = g 26) st := by
  have hc : SetCut (iC s) = true := rfl
  have hP := hA.p
  obtain ⟨⟨_, _, _, _, g22⟩, hcom, j, ⟨_, _, _, _, hbuf⟩, ⟨_, _, _, g37, _⟩, _, _, _, _, hb⟩ := hP
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) hw ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf σ ((iC s).envAt k g st.data), ?_,
    gOf_svKeep hkeep (by decide)⟩, trivial⟩
  have hk : ∀ x ∈ 17 :: keepS, gOf σ ((iC s).envAt k g st.data) x = g x := fun x hx => gOf_svKeep hkeep hx
  have hcom' := com_leaf hpre hS8 hc hA hcom hm hf
  refine enter_c hpre hS8 hc hA hcom hm hpc hok le_rfl hf g22 hb (hk 17 (by decide)) (hk 22 (by decide))
    (gOf_svIs his (List.mem_cons_self ..)) (gOf_svIs his (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (by rw [hk 37 (by decide), hk 23 (by decide)]; exact g37)
    (by rw [hk 26 (by decide)]; exact (hA.m.bounds (.var 26) 32 (List.mem_cons_self ..)))
    fun hb' => site_move (.inr rfl) (.inl rfl) hA.p (fun x hx => hk x (List.mem_cons_of_mem _ hx)) hcom'
      (fun h => buf_leaf hpre hc hA h hm hf) (fun q hq => reads_move hpre hS8 hc hA hm hf hq) hb'

/-- **After `OnceLock::initialize`'s return, at each site.** -/
theorem iC_step (hpre : B.Pre) (hS8 : 8 ≤ B.S) (hp : Placed code k) {s : Nat} (hs : 1 ≤ s ∧ s ≤ 5)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (iC s)
      (AtSite B s 2) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (cC s)
        (AtSite B s 1) g' st' ∧ g' 26 = g 26) st := by
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5) with rfl | rfl | rfl | rfl | rfl
  · exact i_step hpre hS8 wI1 wI1_edges wI1_frame (by decide +kernel) (by decide +kernel) hp hA
  · exact i_step hpre hS8 wI2 wI2_edges wI2_frame (by decide +kernel) (by decide +kernel) hp hA
  · exact i_step hpre hS8 wI3 wI3_edges wI3_frame (by decide +kernel) (by decide +kernel) hp hA
  · exact i_step hpre hS8 wI4 wI4_edges wI4_frame (by decide +kernel) (by decide +kernel) hp hA
  · exact i_step hpre hS8 wI5 wI5_edges wI5_frame (by decide +kernel) (by decide +kernel) hp hA

end

end

end ProverAsm.Layout.FillJob.Block.Set
