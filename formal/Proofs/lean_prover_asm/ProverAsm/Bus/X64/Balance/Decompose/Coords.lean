module

public import ProverAsm.Bus.X64.Balance.Decompose.Owned
public import ProverAsm.Bus.X64.Balance.Decompose.Kappa
import ProverAsm.Bus.X64.Balance.Stops
import ProverAsm.Commit.X64.Absorb.Div
import ProverAsm.Bus.X64.Balance.Forms.Step

/-!
# `prove_balance`'s blocks loop: a framework block's coordinates

A block with no owner and with coordinates is walked coordinate by coordinate (the loop at 4950, `cK s`), each
`Col` or `Scaled` one a job unless claimed or already a job (`coordJob`). `KFacts s b i j`, at its coordinate `i`:
the blocks loop's facts with the jobs of the block's first `j` coordinates added (`kJobs`), the block's owner `None`,
`i` a coordinate, `κ ≤ μ`, its words (ghosts 91 to 93: the coordinates' buffer, count, `κ`), the coordinates' buffer
not wrapping and in every memory that keeps the inputs, ghost 94 coordinate `i`'s address, 95 the coordinates' end.
`PK s b i` has the first `i` coordinates' jobs.

`cK_edge`: the leaf of `cBk s`'s walk at such a block reaches `cK s` under `σBK`, writing nothing; `PBk s b` becomes
`PK s b 0`. Region 8, the first coordinate's tag, is inputs.

`cBk_walk`: `cBk s`'s walk, its five leaves: the blocks loop's head at a `None` block with no coordinates
(`cH_skip`), `cKc s` never (`cKc_none`), the coordinates loop (`cK_edge`), a panic never reached (the index past
the layout's offsets, `cBk_off_ok`) and an owned block (`cOw_edge`).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverAsm.Bus.X64.LayoutTables (and15_toNat)
open ProverAsm.Commit.X64 (word_of_bytes)
open ProverX64V3Clmul.Bus.LeafProveBalance

@[expose] public section

/-- Side `s`'s block `b`. -/
def blkOf (a : BalanceArgs) (s b : Nat) : Block := (sideBlks a s).getD b default

theorem blkOf_eq {a : BalanceArgs} {s b : Nat} (hb : b < (sideBlks a s).length) :
    blkOf a s b = (sideBlks a s)[b] := by
  rw [blkOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]

/-- **The jobs at coordinate `i` of block `b`**: the first `b` passes', then the block's first `i` coordinates'. -/
def kJobs (a : BalanceArgs) (r : List E × E × List E) (s : Nat) (cs : List ColumnClaim) (b i : Nat) :
    List (Nat × Nat) :=
  ((blkOf a s b).coords.take i).foldl (coordJob cs (r.2.2.take (blkOf a s b).kappa) (blkOf a s b).kappa)
    (blocksRun a r s cs b).2

/-- A coordinate's tag, its variant's index. -/
def coordTag : Coord → Nat
  | .const _ => 0
  | .col _ => 1
  | .scaled _ _ => 2
  | .prod _ _ _ => 3
  | .index => 4
  | .publicCol _ => 5
  | .sum _ => 6

/-- A coordinate's tag is a `usize`. -/
theorem _root_.ProverAsm.Contract.Bus.Balance.CoordAt.usize {d : DataMem} {x : BitVec 64} {c : Coord} (h : CoordAt d x c) : UsizeAt d x (coordTag c) := by
  cases c with
  | index => exact h
  | _ => exact h.1

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)

/-- **At coordinate `i` of a framework block `b` of side `s`.** -/
def KFacts (s b i j : Nat) (r : List E × E × List E) (cs : List ColumnClaim) (L : List (BitVec 64 × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BlkFacts m0 a s b (fun r cs => ((blocksRun a r s cs b).1, kJobs a r s cs b j)) r cs L g d ∧
    (sideOwners a s).getD b none = none ∧ i < (blkOf a s b).coords.length ∧ (blkOf a s b).kappa ≤ r.2.2.length ∧
    (g 92).toNat = (blkOf a s b).coords.length ∧ (g 93).toNat = (blkOf a s b).kappa ∧ (g 91).toNat % 8 = 0 ∧
    NoWrap (g 91) (32 * (blkOf a s b).coords.length) ∧
    (∀ d', InputsKept a m0 d' → CoordsAt d' (g 91) (blkOf a s b).coords) ∧ g 94 = off (g 91) (32 * i) ∧
    g 95 = BinOp.apply .add .W64 (g 91) (BinOp.apply .shl .W64 (g 92) (BitVec.ofNat 64 5))

/-- **At a framework block's coordinate** (`cK s`). -/
def PK (s b i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSide rt S σ0 m0 a s jobsW (KFacts m0 a s b i i)

end

theorem cK_regions (s : Nat) (g : Nat → BitVec 64) : (cK s).regions g =
    [(g 17, fsz + 72), (g 5, 120), (g 18, 8), (g 19, 8), (g 20, 8), (g 21, 8), (g 22, 8), (g 140, 16),
      (g 94, 8)] := rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **A block's word** at `cBk s` (region 8, the block at `x`): ghost `j` holds the `usize` there. -/
theorem blk_word {s : Nat} {g : Nat → BitVec 64} {st : MachineState} {P : (Nat → BitVec 64) → MachineData → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H (cBk s) P g st) {x : BitVec 64} (h85 : g 85 = x)
    {j o v : Nat} (hw : (⟨8, o, 8, .var j⟩ : Write) ∈ blkW) (hu : UsizeAt st.data.dmem (off x o) v) :
    g j = BitVec.ofNat 64 v := by
  have hk := hA.m.known ⟨8, o, 8, .var j⟩ (List.mem_append_right _ hw)
  rw [cBk_base (r := 8) (j := 85) (n := 40) rfl, h85] at hk
  exact (word_of_bytes (d := st.data.dmem) (a := off x o) (x := g j) fun i hi => by
    rw [off_off]; exact hk i hi).symm.trans (word_of_usizeAt hu)

/-- **A framework block's coordinates**: from `cBk s` to `cK s` under `σBK`, the owner entry's tag zero, the
coordinates' count (ghost 92) nonzero and `κ ≤ μ`; `PBk s b` to `PK s b 0`. -/
theorem cK_edge (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cBk s) (PBk rt S σ0 m0 a s b) g st) {Sy : SState}
    (hm : Match ((cBk s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cK s).i))
    (hok : quietChk σBK (cBk s) (cK s) 8 Sy = true) (htag : tagZ.eval ((cBk s).envAt k g st.data) = true)
    (h92 : g 92 ≠ 0) (hmu : (SBool.cmp .ult .W64 (.var 56) (.var 93)).eval ((cBk s).envAt k g st.data) = false) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cK s) (PK rt S σ0 m0 a s b 0)
      (gOf σBK ((cBk s).envAt k g st.data)) st' := by
  simp only [quietChk, Bool.and_eq_true, List.isEmpty_iff] at hok
  obtain ⟨⟨he, hcv⟩, hmem⟩ := hok
  have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hmem
  set env := (cBk s).envAt k g st.data with henv
  set g' := gOf σBK env with hg'
  have gne : ∀ j, j ≠ 85 → j ≠ 94 → j ≠ 95 → g' j = g j := fun j h1 h2 h3 =>
    sv_eval_of (fun q hq he => by
      simp only [σBK, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact h1 he.symm
      · exact h2 he.symm
      · exact h3 he.symm) _
  have g85 : g' 85 = g 85 := by
    show env.base 8 + BitVec.ofInt 64 0 = g 85
    rw [cBk_base (r := 8) (j := 85) (n := 40) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
  have g94 : g' 94 = g 91 := rfl
  have g95 : g' 95 = BinOp.apply .add .W64 (g 91) (BinOp.apply .shl .W64 (g 92) (BitVec.ofNat 64 5)) := rfl
  have hlt : ∀ j < 91, g' j = g j := fun j hj => if h85 : j = 85 then h85 ▸ g85 else gne j h85 (by omega) (by omega)
  have hin : InputsKept a m0 st.data.dmem := hA.p.2.1
  obtain ⟨-, -, -, σ, -, -, w, beta, zeta, sp, bytes, -, hDS, -, fs, cs, -, -, L, -, -, -, -, -, -, -, hbf⟩ :=
    hA.p
  obtain ⟨hb, h81, h85, -, -, hbo, hown, -⟩ := hbf
  obtain ⟨-, -, -, -, -, -, -, -, hsd, -⟩ := hDS
  have h85' : g 85 = off (sideBlocks m0 s).1 (40 * b) := by rw [h85, (hsd s hs).1]
  have hnone := owner_none hA h81 hbo (hown _ hin b hbo) htag
  set blk := (sideBlks a s)[b] with hblk
  obtain ⟨⟨p, ⟨cap, -, h8, h16, -, -, -, hp8⟩, hpw, -⟩, h24, -⟩ := (side_blocks h hs hin).2 b hb
  have e91 : g 91 = p := (blk_word hA h85' (j := 91) (o := 8) (by simp [blkW]) h8).trans
    (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have e92 := blk_word hA h85' (j := 92) (o := 16) (by simp [blkW]) h16
  have e93 := blk_word hA h85' (j := 93) (o := 24) (by simp [blkW]) h24
  have t92 : (g 92).toNat = blk.coords.length := by rw [e92, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16.1]
  have t93 : (g 93).toNat = blk.kappa := by rw [e93, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h24.1]
  have hpos : 0 < blk.coords.length := by
    rw [← t92]
    exact Nat.pos_of_ne_zero fun h0 => h92 (BitVec.eq_of_toNat_eq h0)
  have hle : (g 93).toNat ≤ (g 56).toNat := by
    have h1 : (low .W64 (g 56)).ult (low .W64 (g 93)) = false := hmu
    rw [low_W64, low_W64] at h1
    refine Nat.le_of_not_lt fun hl => ?_
    rw [show (g 56).ult (g 93) = true from BitVec.ult_iff_lt.mpr (BitVec.lt_def.mpr hl)] at h1
    cases h1
  -- the coordinates, in every memory that keeps the inputs
  have hcs : ∀ d, InputsKept a m0 d → CoordsAt d (g 91) blk.coords := fun d hd => by
    obtain ⟨⟨q, ⟨-, -, q8, -⟩, -, hc⟩, -⟩ := (side_blocks h hs hd).2 b hb
    have hq8 : UsizeAt st.data.dmem (off (off (sideBlocks m0 s).1 (40 * b)) 8) q.toNat :=
      UsizeAt.of_eq q8 fun i hi => by
        have hi' := block_inputs h hs hb (i := 8 + i) (by omega)
        rw [← off_off] at hi'
        exact (hin _ hi').trans (hd _ hi').symm
    rw [(blk_word hA h85' (j := 91) (o := 8) (by simp [blkW]) hq8).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])]
    exact hc
  have hP1 : PBk rt S σ0 m0 a s b g st'.data := PSideG.same (fun _ _ _ _ _ _ hd hq => by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := hq
    unfold BlkFacts
    rw [hd]
    exact ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩) hA.p hdm hm.df
  have hP' : PK rt S σ0 m0 a s b 0 g' st'.data :=
    PSide.keep h (by omega) hP1 hP1.1 hP1.2.1 (fun _ h => h) (fun _ h => h) (fun _ hne => absurd rfl hne)
      (fun j hj => hlt j (by omega)) (jobsW_ghosts (hlt 82 (by decide)) (hlt 84 (by decide)))
      fun σ r cs L hDS hB hLk hq => by
        have hnw := hB.nw
        obtain ⟨-, -, h56, -⟩ := hDS
        unfold KFacts
        rw [blkOf_eq hb]
        refine ⟨blkFacts_keep hs hlt hnw hLk hq, hnone, hpos, by rw [← t93, ← h56]; exact hle, ?_, ?_, ?_, ?_,
          fun d hd => ?_, ?_, ?_⟩
        · rw [gne 92 (by decide) (by decide) (by decide)]; exact t92
        · rw [gne 93 (by decide) (by decide) (by decide)]; exact t93
        · rw [gne 91 (by decide) (by decide) (by decide), e91]; exact hp8
        · rw [gne 91 (by decide) (by decide) (by decide), e91]; exact hpw
        · rw [gne 91 (by decide) (by decide) (by decide)]; exact hcs d hd
        · rw [g94, gne 91 (by decide) (by decide) (by decide)]; simp [off]
        · rw [g95, gne 91 (by decide) (by decide) (by decide), gne 92 (by decide) (by decide) (by decide)]
  have hin' : InputsKept a m0 st'.data.dmem := hP'.2.1
  have hk' : Kept m0.dmem st'.data.dmem := by rw [hdm]; exact hA.kept
  have h140 : g' 140 = nibAt := by
    have hal := hA.m.aliases (.label ".LCPI332_6") 7 0 rfl
    rw [cBk_base (r := 7) (j := 140) (n := 16) rfl, BitVec.ofInt_ofNat, BitVec.add_zero] at hal
    exact (gne 140 (by decide) (by decide) (by decide)).trans hal.symm
  have hF := fresh_ro (B := cK s) (d := st'.data) (g := g') (σ0 := σ0) (S := S) (pool := pool) (wp := wp) (T := T)
    (sc := sc) (a := a) (n := 9) rfl
    (fun r h2 hr => by
      rw [show (cK s).ro = c0.ro ++ [7, 8] from rfl]
      rcases Nat.lt_or_ge r 7 with h7 | h7
      · exact List.mem_append_left _ (c0_ro_got r h7 h2)
      · exact List.mem_append_right _ (by interval_cases r <;> decide))
    (by rw [cK_regions]; rfl) (by rw [cK_regions]; rfl)
    ((hlt 17 (by decide)).trans (base17 hA)) ((hlt 5 (by decide)).trans (hA.fixed.regs .rdi))
    fun r hr b' n hb' => by
      rw [cK_regions] at hb'
      have hr9 : r < 9 := Classical.byContradiction fun hc => by
        rw [List.getElem?_eq_none (by simp; omega)] at hb'
        cases hb'
      suffices hx : Mapped st'.data.dmem b' n ∧ NoWrap b' n ∧
          Apart b' n (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 72) ∧ Apart b' n (reg m0 .rdi) 120 ∧
          ∀ i < n, ¬Out σ0 S pool wp T sc a m0 (b' + BitVec.ofNat 64 i) from
        ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, fun _ => hx.2.2.2.2, fun hb => by cases hb⟩
      obtain rfl | rfl : r = 7 ∨ r = 8 := by omega
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        rw [h140]
        obtain ⟨-, hmap, hnw, -, hfr, hres, hout⟩ := nib_facts h hS
        exact ⟨fun i hi => hk' _ (hmap i hi), hnw, hfr, hres, hout⟩
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        rw [g94]
        have hnw : NoWrap (g 91) 8 := by
          have := nowrap_off8 (x := g 91) (by rw [e91]; exact hp8) 0
          simpa [off] using this
        refine input_region h hS (by decide) hnw
          (fun i hi => inputs_words (m0 := m0) (n := 1) (fun j hj d hd => ?_) (by omega)) hin'
        obtain rfl : j = 0 := by omega
        have hc := hcs d hd
        obtain ⟨c, cs', hc'⟩ := List.exists_cons_of_length_pos hpos
        rw [hc'] at hc
        exact ⟨_, by simpa using hc.1.usize⟩
  refine hA.next (σ := σBK) (p := 8) (lim := []) hm hpc he (fun r hr => hF r (by omega)) (fun q hq => ?_)
    (fun q hq => ?_) (fun x hx => ?_) hP'
  · rw [show (cK s).aliases = [nibA] from rfl, List.mem_singleton] at hq
    subst hq
    show (Kraken.Labels.label! ".LCPI332_6").toBitVec = ((cK s).envAt k g' st'.data).base 7 + BitVec.ofInt 64 0
    have : ((cK s).envAt k g' st'.data).regions[7]? = some (g' 140, 16) := by
      show ((cK s).regions g')[7]? = _
      rw [cK_regions]
      rfl
    rw [Env.base_eq this, BitVec.ofInt_ofNat, BitVec.add_zero, h140]
  · rcases List.mem_append.mp hq with hq | hq
    · exact alignD_ok h hS (region0 (c := cK s) rfl ((hlt 17 (by decide)).trans (base17 hA))) q hq
    · rw [List.mem_singleton] at hq
      subst hq
      have : ((cK s).envAt k g' st'.data).regions[7]? = some (g' 140, 16) := by
        show ((cK s).regions g')[7]? = _
        rw [cK_regions]
        rfl
      show (BinOp.apply .and .W64 (((cK s).envAt k g' st'.data).base 7 + BitVec.ofInt 64 0)
        (BitVec.ofNat 64 15)).toNat < 1
      rw [Env.base_eq this, and15_toNat, BitVec.ofInt_ofNat, BitVec.add_zero, h140, (nib_facts h hS).2.2.2.1]
      decide
  · rcases hx with hx | hx
    · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcv hx)
    · exact .inr hx

omit [Host] in
/-- A `cmp x, y; jae` not taken: `x < y`. -/
theorem cond_lt [Kraken.Labels] {env : Env} {x y : Sym}
    (h : (SBool.not (SBool.cmp .ult .W64 x y)).eval env = false) :
    (x.eval env).toNat < (y.eval env).toNat := by
  change (!((low .W64 (x.eval env)).ult (low .W64 (y.eval env)))) = false at h
  rw [low_W64, low_W64, Bool.not_eq_false'] at h
  exact BitVec.lt_def.mp (BitVec.ult_iff_lt.mp h)

/-- **`cBk s`'s panic is never reached**: block `b` is within the layout's offsets, one per block. -/
theorem cBk_off_ok {s b : Nat} (hs : s < 3) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cBk s) (PBk rt S σ0 m0 a s b) g st)
    (hc : (SBool.cmp .ult .W64 (.var 81) (.var (44 + 4 * s))).not.eval ((cBk s).envAt k g st.data) = true) :
    False := by
  obtain ⟨-, -, -, σ, -, -, w, beta, zeta, sp, bytes, -, hDS, -, fs, cs, -, -, L, -, -, -, -, -, -, -, hbf⟩ := hA.p
  obtain ⟨hb, h81, -⟩ := hbf
  obtain ⟨-, -, -, -, -, -, -, -, hsd, -⟩ := hDS
  obtain ⟨-, -, -, -, -, -, -, -, h44, -⟩ := hsd s hs
  have hge : (g (44 + 4 * s)).toNat ≤ (g 81).toNat := cond_ge hc
  have hl : (sideLay a s).offsets.length = (sideBlks a s).length := sideLay_offsets a hs
  rw [h44, h81] at hge
  exact absurd (Nat.lt_of_lt_of_le hb (hl ▸ hge)) (Nat.lt_irrefl b)

/-- **`cBk s`'s walk**: the blocks loop's head (`PH s b`, a `None` block with no coordinates), the coordinates loop
(`PK s b 0`) or an owned block (`POw s b`). Its panic (the index past the layout's offsets) is never reached
(`cBk_off_ok`). -/
theorem cBk_walk (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cBk s) (PBk rt S σ0 m0 a s b) g st) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a s b) g st) ∨
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cK s) (PK rt S σ0 m0 a s b 0) g st) ∨
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cOw s) (POw rt S σ0 m0 a s b) g st) st := by
  have go : ∀ {S0 S1 S2 S3 : SState}, run code jumpTargets cutsB (cBk s).i (cBk s).S = some
      [⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 92) (.var 92)) (.lit 0), true), (tagZ, true)], S0, .at 4871⟩,
       ⟨[(.cmp .ult .W64 (.var 56) (.var 93), true),
          (.cmp .eq .W64 (.bin .and .W64 (.var 92) (.var 92)) (.lit 0), false), (tagZ, true)], S1, .at 5036⟩,
       ⟨[(.cmp .ult .W64 (.var 56) (.var 93), false),
          (.cmp .eq .W64 (.bin .and .W64 (.var 92) (.var 92)) (.lit 0), false), (tagZ, true)], S2, .at 4950⟩,
       ⟨[((SBool.cmp .ult .W64 (.var 81) (.var (44 + 4 * s))).not, true), (tagZ, false)], S3, .at 5375⟩,
       ⟨[((SBool.cmp .ult .W64 (.var 81) (.var (44 + 4 * s))).not, false), (tagZ, false)], S3, .at 4892⟩] →
      cBkHChk s S0 = true → quietChk σBK (cBk s) (cK s) 8 S2 = true →
      quietChk σW (cBk s) (cOw s) 9 S3 = true → Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a s b) g st) ∨
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cK s) (PK rt S σ0 m0 a s b 0) g st) ∨
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cOw s) (POw rt S σ0 m0 a s b) g st) st :=
    fun hw cH0 cK0 cW =>
      At2.walk hp hA hw ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
        ⟨fun _ ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨_, cH_skip h hS hs hA hm hpc cH0 (cond_zero hc.1) hc.2.1⟩),
         fun _ ⟨_, hc, _⟩ => (cKc_none h hs hA hc.1 hc.2.2.1).elim,
         fun _ ⟨hm, hc, hpc⟩ => .done _ (.inr (.inl ⟨_, cK_edge h hS hs hA hm hpc cK0 hc.2.2.1
          (cond_nz hc.2.1) hc.1⟩)),
         fun _ ⟨_, hc, _⟩ => (cBk_off_ok hs hA hc.1).elim,
         fun _ ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr ⟨_, cOw_edge h hS hs hA hm hpc cW hc.2.1
          (cond_lt hc.1)⟩)), trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cBk0 w_cBk0_H w_cBk0_K w_cBk0_W
  · exact go w_cBk1 w_cBk1_H w_cBk1_K w_cBk1_W
  · exact go w_cBk2 w_cBk2_H w_cBk2_K w_cBk2_W
end

end

end ProverAsm.Bus.X64.Balance.Decompose
