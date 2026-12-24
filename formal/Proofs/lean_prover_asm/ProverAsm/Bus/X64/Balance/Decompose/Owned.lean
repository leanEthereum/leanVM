module

public import ProverAsm.Bus.X64.Balance.Decompose.BkNext
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Commit.X64.Absorb.Div
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Bus.X64.Balance.Stops
import ProverAsm.Bus.X64.Balance.Decompose.Kappa

/-!
# `prove_balance`'s blocks loop: an owned block

The leaf of `cBk s`'s walk at an owned block (its owner entry's tag nonzero, its index within the layout's offsets)
reaches `cOw s` under `σW` (`cOw_edge`), writing nothing: ghost 132 the owner entry's table's address, 8 bytes past
its tag, region 9 those 8 bytes, inputs (an `OptPairAt`'s `Some` word). `PBk s b` becomes `POw s b`: the block's
owner a `Some` (`owner_some`), its index within the offsets.

`cOw s`'s walk reaches `cOf s` under `σF s` (`cOf_edge`): ghost 133 the entry's column's address, 97 the block's
offset's, 98 the table (region 9's word at `cOw s`). The new regions: 9 the column's 8 bytes, inputs; 10 the offset,
8 bytes of the layout's offsets, a block the code allocated (`Held`), so born. `POw s b` becomes `POf s b`: ghost 98
the owner's table. `cOw_walk`: `cOw s`'s walk to `cOf s`; its panic (the selector's bits' bytes past `isize`) is never
reached, as `μ - κ ≤ 64` (`cOw_sel_ok`).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverAsm.Bus.X64.LayoutTables (and15_toNat load_of_bytes)
open ProverAsm.Commit.X64 (word_of_bytes)
open ProverX64V3Clmul.Bus.LeafProveBalance

@[expose] public section

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)

/-- **At an owned block `b` of side `s`, its first `b` passes done**: the blocks loop's facts, `b` within the
layout's offsets, its owner a `Some`. -/
def OwnFacts (s b : Nat) (r : List E × E × List E) (cs : List ColumnClaim) (L : List (BitVec 64 × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BlkFacts m0 a s b (fun r cs => blocksRun a r s cs b) r cs L g d ∧ b < (sideLay a s).offsets.length ∧ ∃ q, (sideOwners a s).getD b none = some q

/-- **At an owned block** (`cOw s`). -/
def POw (s b : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSide rt S σ0 m0 a s jobsW (OwnFacts m0 a s b)

/-- **At an owned block's offset**: `OwnFacts`, ghost 98 the owner's table. -/
def OfFacts (s b : Nat) (r : List E × E × List E) (cs : List ColumnClaim) (L : List (BitVec 64 × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BlkFacts m0 a s b (fun r cs => blocksRun a r s cs b) r cs L g d ∧ b < (sideLay a s).offsets.length ∧
    ∃ t c, (sideOwners a s).getD b none = some (t, c) ∧ (g 98).toNat = t

/-- **At an owned block's offset** (`cOf s`). -/
def POf (s b : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSide rt S σ0 m0 a s jobsW (OfFacts m0 a s b)

end

/-- **The blocks loop's facts** on ghosts that agree below 91, in a memory that keeps the blocks `L`. -/
theorem blkFacts_keep {m0 : MachineData} {a : BalanceArgs} {s b : Nat}
    {acc : List E × E × List E → List ColumnClaim → Array BusForm × List (Nat × Nat)} (hs : s < 3) {r : List E × E × List E}
    {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hg : ∀ j < 91, g' j = g j) (hnw : ∀ x ∈ jobsW g ++ L, NoWrap x.1 x.2)
    (hLk : ∀ q, InBlk (jobsW g ++ L) q → d'.dmem.get? q = d.dmem.get? q) (hq : BlkFacts m0 a s b acc r cs L g d) :
    BlkFacts m0 a s b acc r cs L g' d' := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, hF, hJ, q10⟩ := hq
  have hF' := hF.keep (fun x hx => hnw x (List.mem_append_right _ hx)) fun q hq => hLk q hq.right
  have hJ' := hJ.keep hnw hLk fun x hx => List.mem_append_left _ hx
  simp only [BlkFacts, JobsAt, hg 81 (by omega), hg 85 (by omega), hg (57 + 7 * s) (by omega), hg 89 (by omega),
    hg 88 (by omega), hg (78 + s) (by omega), hg 82 (by omega), hg 83 (by omega), hg 84 (by omega)]
  exact ⟨q1, q2, q3, q4, q5, q6, q7, hF', hJ', q10⟩

theorem cOw_regions (s : Nat) (g : Nat → BitVec 64) : (cOw s).regions g =
    [(g 17, fsz + 72), (g 5, 120), (g 18, 8), (g 19, 8), (g 20, 8), (g 21, 8), (g 22, 8), (g 140, 16),
      (g 85, 40), (g 132, 8)] := rfl

theorem cOf_regions (s : Nat) (g : Nat → BitVec 64) : (cOf s).regions g =
    [(g 17, fsz + 72), (g 5, 120), (g 18, 8), (g 19, 8), (g 20, 8), (g 21, 8), (g 22, 8), (g 140, 16),
      (g 85, 40), (g 133, 8), (g 97, 8)] := rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **An owned block**: from `cBk s` to `cOw s` under `σW`, the owner entry's tag nonzero and the index (ghost 81)
below the offsets' length; `PBk s b` to `POw s b`. -/
theorem cOw_edge (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cBk s) (PBk rt S σ0 m0 a s b) g st) {Sy : SState}
    (hm : Match ((cBk s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cOw s).i))
    (hok : quietChk σW (cBk s) (cOw s) 9 Sy = true) (htag : tagZ.eval ((cBk s).envAt k g st.data) = false)
    (hoff : (g 81).toNat < (g (44 + 4 * s)).toNat) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cOw s) (POw rt S σ0 m0 a s b)
      (gOf σW ((cBk s).envAt k g st.data)) st' := by
  simp only [quietChk, Bool.and_eq_true, List.isEmpty_iff] at hok
  obtain ⟨⟨he, hcv⟩, hmem⟩ := hok
  have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hmem
  set g' := gOf σW ((cBk s).envAt k g st.data) with hg'
  have gne : ∀ j, j ≠ 132 → g' j = g j := fun j hj =>
    sv_eval_of (fun q hq he => by simp only [σW, List.mem_singleton] at hq; subst hq; exact hj he.symm) _
  have g132 : g' 132 = g 90 + BitVec.ofNat 64 8 := by
    show BinOp.apply .add .W64 (g 90) (BitVec.ofNat 64 8) = _
    simp only [BinOp.apply, low_W64, ext_W64]
  obtain ⟨-, hin, -, σ, -, -, w, beta, zeta, sp, bytes, -, hDS, -, fs, cs, -, -, L, -, -, -, -, -, -, -,
    hbf⟩ := hA.p
  obtain ⟨hb, h81, h85, -, -, hbo, hown, -, -, h88⟩ := hbf
  obtain ⟨-, -, -, -, -, -, -, -, hsd, -⟩ := hDS
  obtain ⟨hX, -, -, -, -, -, -, -, h44, -⟩ := hsd s hs
  have h90 := cBk_base9 hA h81
  obtain ⟨⟨t, c⟩, hq⟩ := owner_some hA h81 hbo (hown _ hin b hbo) htag
  have hoffb : b < (sideLay a s).offsets.length := by
    show b < ((lays a).getD s ⟨0, []⟩).offsets.length
    omega
  have hP1 : PBk rt S σ0 m0 a s b g st'.data := PSideG.same (fun _ _ _ _ _ _ hd hq => by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := hq
    unfold BlkFacts
    rw [hd]
    exact ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩) hA.p hdm hm.df
  have hP2 := blk_ghosts h hs hP1 (g' := g') fun j hj => gne j (by omega)
  have hP' : POw rt S σ0 m0 a s b g' st'.data :=
    PSide.keep h (by omega) hP2 hP2.1 hP2.2.1 (fun _ h => h) (fun _ h => h) (fun _ hne => absurd rfl hne)
      (fun _ _ => rfl) rfl fun _ _ _ _ _ _ _ hq' =>
        ⟨hq', hoffb, (t, c), by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbo, Option.getD_some, hq]⟩
  have hin' : InputsKept a m0 st'.data.dmem := hP'.2.1
  have hk' : Kept m0.dmem st'.data.dmem := by rw [hdm]; exact hA.kept
  have h140 : g' 140 = nibAt := by
    have hal := hA.m.aliases (.label ".LCPI332_6") 7 0 rfl
    rw [cBk_base (r := 7) (j := 140) (n := 16) rfl, BitVec.ofInt_ofNat, BitVec.add_zero] at hal
    exact (gne 140 (by decide)).trans hal.symm
  have hx : g' 132 = off (g 88) (8 * (3 * b + 1)) := by
    rw [g132, h90, off, off, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * b + 8 = 8 * (3 * b + 1) by omega]
  have hF := fresh_bk (B := cOw s) (d := st'.data) (g := g') (σ0 := σ0) (S := S) (pool := pool) (wp := wp) (T := T)
    (sc := sc) (a := a) rfl rfl rfl (by rw [cOw_regions]; rfl) (by rw [cOw_regions]; rfl)
    ((gne 17 (by decide)).trans (base17 hA)) ((gne 5 (by decide)).trans (hA.fixed.regs .rdi))
    fun r hr b' n hb' => by
      rw [cOw_regions] at hb'
      have hr10 : r < 10 := Classical.byContradiction fun hc => by
        rw [List.getElem?_eq_none (by simp; omega)] at hb'
        cases hb'
      obtain rfl | rfl | rfl : r = 7 ∨ r = 8 ∨ r = 9 := by omega
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        rw [h140]
        obtain ⟨-, hmap, hnw, -, hfr, hres, hout⟩ := nib_facts h hS
        exact ⟨fun i hi => hk' _ (hmap i hi), hnw, hfr, hres, hout⟩
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        rw [gne 85 (by decide), h85, hX]
        exact input_region h hS (by decide) (block_nowrap h hs hb) (fun i hi => block_inputs h hs hb hi) hin'
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        rw [hx]
        refine input_region h hS (by decide) (nowrap_off8 h88 _)
          (fun i hi => inputs_words (m0 := m0) (n := 1) (fun j hj d hd => ?_) (by omega)) hin'
        obtain rfl : j = 0 := by omega
        have ho := hown d hd b hbo
        rw [hq] at ho
        obtain ⟨-, ho8, -⟩ := ho
        refine ⟨t, ?_⟩
        rw [show off (g 88) (8 * (3 * b + 1)) + BitVec.ofNat 64 (8 * 0) = off (off (g 88) (24 * b)) 8 by
          rw [off, off, off, off_off, off_off, show 8 * (3 * b + 1) + 8 * 0 = 24 * b + 8 by omega]]
        exact ho8
  refine hA.next (σ := σW) (p := 9) (lim := []) hm hpc he (fun r hr => hF r (by omega)) (fun q hq => ?_)
    (fun q hq => ?_) (fun x hx => ?_) hP'
  · have hr : ∀ r, ((cOw s).envAt k g' st'.data).base r = ((((cOw s).regions g')[r]?).map (·.1)).getD 0 :=
      fun _ => rfl
    simp only [show (cOw s).aliases = [nibA, (ownerAddr, 9, -8)] from rfl, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl
    · rw [hr, cOw_regions]
      simp [nibA, Sym.eval, h140]
    · show BinOp.apply .add .W64 (g' 88) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g' 81)
          (BinOp.apply .mul .W64 (g' 81) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = g' 132 + BitVec.ofInt 64 (-8)
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [gne 88 (by decide), gne 81 (by decide), off24 h81, g132, h90, BitVec.add_assoc,
        show BitVec.ofNat 64 8 + BitVec.ofInt 64 (-8) = 0#64 by decide, BitVec.add_zero]
  · rcases List.mem_append.mp hq with hq | hq
    · exact alignD_ok h hS (region0 (c := cOw s) rfl ((gne 17 (by decide)).trans (base17 hA))) q hq
    · rw [List.mem_singleton] at hq
      subst hq
      have : ((cOw s).envAt k g' st'.data).regions[7]? = some (g' 140, 16) := by
        show ((cOw s).regions g')[7]? = _
        rw [cOw_regions]
        rfl
      show (BinOp.apply .and .W64 (((cOw s).envAt k g' st'.data).base 7 + BitVec.ofInt 64 0)
        (BitVec.ofNat 64 15)).toNat < 1
      rw [Env.base_eq this, and15_toNat, BitVec.ofInt_ofNat, BitVec.add_zero, h140, (nib_facts h hS).2.2.2.1]
      decide
  · rcases hx with hx | hx
    · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcv hx)
    · exact .inr hx


/-- **The owner entry's column and the block's offset**: from `cOw s` to `cOf s` under `σF s`; `POw s b` to
`POf s b`. -/
theorem cOf_edge (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cOw s) (POw rt S σ0 m0 a s b) g st) {Sy : SState}
    (hm : Match ((cOw s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cOf s).i))
    (hok : edgeOk2 (σF s) (cOw s) (cOf s) 9 Sy limO = true)
    (hcv : ((cOw s).dirty ++ limO).all (covered (σF s) [] (cOw s) (cOf s)) = true) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cOf s) (POf rt S σ0 m0 a s b)
      (gOf (σF s) ((cOw s).envAt k g st.data)) st' := by
  have hw : writesWithin Sy limO = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  set env := (cOw s).envAt k g st.data with henv
  set g' := gOf (σF s) env with hg'
  have gne : ∀ j, j ≠ 133 → j ≠ 97 → j ≠ 98 → g' j = g j := fun j h1 h2 h3 =>
    sv_eval_of (fun q hq he => by
      simp only [σF, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact h1 he.symm
      · exact h2 he.symm
      · exact h3 he.symm) _
  have hlt : ∀ j < 91, g' j = g j := fun j hj => gne j (by omega) (by omega) (by omega)
  have hbase : ∀ r, env.base r = ((((cOw s).regions g)[r]?).map (·.1)).getD 0 := fun _ => rfl
  have hin : InputsKept a m0 st.data.dmem := hA.p.2.1
  obtain ⟨-, -, -, σ, -, -, w, beta, zeta, sp, bytes, -, hDS, -, fs, cs, -, -, L, -, -, -, -, -, -, -, hof⟩ :=
    hA.p
  obtain ⟨⟨hb, h81, h85, -, -, hbo, hown, -, -, h88⟩, hoffb, q, hq⟩ := hof
  obtain ⟨-, -, -, -, -, -, -, -, hsd, -⟩ := hDS
  obtain ⟨hX, -, -, -, -, -, -, hHo, -, -⟩ := hsd s hs
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbo, Option.getD_some] at hq
  obtain ⟨t, c⟩ := q
  -- the owner entry's words, in every memory that keeps the inputs
  have hent : ∀ d, InputsKept a m0 d → UsizeAt d (off (off (g 88) (24 * b)) 8) t ∧
      UsizeAt d (off (off (g 88) (24 * b)) 16) c := fun d hd => by
    have ho := hown d hd b hbo
    rw [hq] at ho
    exact ho.2
  -- ghost 132, from `cOw s`'s alias
  have h132 : g 132 = off (off (g 88) (24 * b)) 8 := by
    have hal := hA.m.aliases ownerAddr 9 (-8) rfl
    have e : env.base 9 = g 132 := by rw [hbase, cOw_regions]; rfl
    rw [e] at hal
    change BinOp.apply .add .W64 (g 88) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 81)
      (BinOp.apply .mul .W64 (g 81) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = g 132 + BitVec.ofInt 64 (-8) at hal
    simp only [BinOp.apply, low_W64, ext_W64] at hal
    rw [off24 h81] at hal
    rw [hal, off, BitVec.add_assoc, show BitVec.ofInt 64 (-8) + BitVec.ofNat 64 8 = 0#64 by decide, BitVec.add_zero]
  have h140 : g 140 = nibAt := by
    have hal := hA.m.aliases (.label ".LCPI332_6") 7 0 rfl
    have e : env.base 7 = g 140 := by rw [hbase, cOw_regions]; rfl
    rw [e, BitVec.ofInt_ofNat, BitVec.add_zero] at hal
    exact hal.symm
  -- the new ghosts
  have g133 : g' 133 = off (off (g 88) (24 * b)) 16 := by
    show BinOp.apply .add .W64 (g 132) (BitVec.ofNat 64 8) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h132, off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have g97 : g' 97 = off (g (43 + 4 * s)) (8 * b) := by
    show BinOp.apply .add .W64 (g (43 + 4 * s)) (BinOp.apply .mul .W64 (g 81) (BitVec.ofNat 64 8)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show g 81 = BitVec.ofNat 64 b by rw [← h81, BitVec.ofNat_toNat, BitVec.setWidth_eq], off,
      ← BitVec.ofNat_mul, Nat.mul_comm b 8]
  have g98 : (g' 98).toNat = t := by
    have hl : env.load 9 0 8 = BitVec.ofNat 64 t := load_of_bytes fun i hi => by
      have e : env.base 9 = g 132 := by rw [hbase, cOw_regions]; rfl
      have := bytes_of_usizeAt (hent _ hin).1 i hi
      rw [e, h132]
      show st.data.dmem.get? (off (off (g 88) (24 * b)) 8 + BitVec.ofNat 64 0 + BitVec.ofNat 64 i) = _
      simpa using this
    show (env.load 9 0 8).toNat = t
    rw [hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hent _ hin).1.1]
  -- the offset's block
  have hlen : 0 < 8 * (sideLay a s).offsets.length := by omega
  obtain ⟨K, hK, -, hnb⟩ := hHo.resolve_left (by show ¬8 * (sideLay a s).offsets.length = 0; omega)
  have hk' : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hnb8 := (hnb.sub (o := 8 * b) (n' := 8) (by show 8 * b + 8 ≤ K; have := hK; unfold sideLay at hoffb; omega)
    (by decide)).kept hk'
  have hP' : POf rt S σ0 m0 a s b g' st'.data :=
    psideO_leaf h hS (by omega) hA (region0 (c := cOw s) rfl (base17 hA)) hA.p hm hw (fun j hj => hlt j (by omega))
      (jobsW_ghosts (hlt 82 (by decide)) (hlt 84 (by decide))) fun σ r cs L hDS hB hLk hq' => by
        have hnw := hB.nw
        exact ⟨blkFacts_keep hs hlt hnw hLk hq'.1, hoffb, t, c,
          by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbo, Option.getD_some, hq], g98⟩
  have hin' : InputsKept a m0 st'.data.dmem := hP'.2.1
  have hkm : Kept m0.dmem st'.data.dmem := hA.kept.trans hk'
  have hF := fresh_ro (B := cOf s) (d := st'.data) (g := g') (σ0 := σ0) (S := S) (pool := pool) (wp := wp) (T := T)
    (sc := sc) (a := a) (n := 11) rfl
    (fun r h2 hr => by
      rw [show (cOf s).ro = c0.ro ++ [7, 8, 9, 10] from rfl]
      rcases Nat.lt_or_ge r 7 with h7 | h7
      · exact List.mem_append_left _ (c0_ro_got r h7 h2)
      · exact List.mem_append_right _ (by interval_cases r <;> decide))
    (by rw [cOf_regions]; rfl) (by rw [cOf_regions]; rfl)
    ((hlt 17 (by decide)).trans (base17 hA)) ((hlt 5 (by decide)).trans (hA.fixed.regs .rdi))
    fun r hr b' n hb' => by
      rw [cOf_regions] at hb'
      have hr11 : r < 11 := Classical.byContradiction fun hc => by
        rw [List.getElem?_eq_none (by simp; omega)] at hb'
        cases hb'
      have ro5 : r ≠ 10 → (Mapped st'.data.dmem b' n ∧ NoWrap b' n ∧
          Apart b' n (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 72) ∧ Apart b' n (reg m0 .rdi) 120 ∧
          ∀ i < n, ¬Out σ0 S pool wp T sc a m0 (b' + BitVec.ofNat 64 i)) →
          Mapped st'.data.dmem b' n ∧ NoWrap b' n ∧ Apart b' n (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 72) ∧
          Apart b' n (reg m0 .rdi) 120 ∧
          (r ∉ (cOf s).born → ∀ i < n, ¬Out σ0 S pool wp T sc a m0 (b' + BitVec.ofNat 64 i)) ∧
          (r ∈ (cOf s).born → ∀ i < n, Out σ0 S pool wp T sc a m0 (b' + BitVec.ofNat 64 i) ∨
            m0.dmem.get? (b' + BitVec.ofNat 64 i) = none) := fun hr10 ⟨q1, q2, q3, q4, q5⟩ =>
        ⟨q1, q2, q3, q4, fun _ => q5, fun hb => absurd (by simpa [cOf, bCut] using hb) hr10⟩
      obtain rfl | rfl | rfl | rfl : r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        refine ro5 (by decide) ?_
        rw [gne 140 (by decide) (by decide) (by decide), h140]
        obtain ⟨-, hmap, hnw, -, hfr, hres, hout⟩ := nib_facts h hS
        exact ⟨fun i hi => hkm _ (hmap i hi), hnw, hfr, hres, hout⟩
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        refine ro5 (by decide) ?_
        rw [hlt 85 (by decide), h85, hX]
        exact input_region h hS (by decide) (block_nowrap h hs hb) (fun i hi => block_inputs h hs hb hi) hin'
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        refine ro5 (by decide) ?_
        have e : off (off (g 88) (24 * b)) 16 = off (g 88) (8 * (3 * b + 2)) := by
          rw [off, off, off, off_off, show 24 * b + 16 = 8 * (3 * b + 2) by omega]
        rw [g133]
        refine input_region h hS (by decide) (by rw [e]; exact nowrap_off8 h88 _)
          (fun i hi => inputs_words (m0 := m0) (n := 1) (fun j hj d hd => ⟨c, ?_⟩) (by omega)) hin'
        obtain rfl : j = 0 := by omega
        simpa using (hent d hd).2
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        rw [g97]
        exact ⟨hnb8.1, hnb8.2.1, new_apartW h hS hnb8 (by decide) (r := 0) rfl,
          new_apartW h hS hnb8 (by decide) (r := 1) rfl, fun hn => absurd (List.mem_singleton_self 10) hn,
          fun _ i hi => (newW_out h hS hnb8 i hi).imp id Option.isNone_iff_eq_none.mp⟩
  refine hA.next (σ := σF s) (p := 9) (lim := limO) hm hpc hok (fun r hr => hF r (by omega)) (fun q hq => ?_)
    (fun q hq => ?_) (fun x hx => ?_) hP'
  · have hr : ∀ r, ((cOf s).envAt k g' st'.data).base r = ((((cOf s).regions g')[r]?).map (·.1)).getD 0 :=
      fun _ => rfl
    simp only [show (cOf s).aliases = [nibA, (ownerAddr, 9, -16), (offAddr s, 10, 0)] from rfl, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [hr, cOf_regions]
      simp [nibA, Sym.eval, gne 140 (by decide) (by decide) (by decide), h140]
    · show BinOp.apply .add .W64 (g' 88) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g' 81)
          (BinOp.apply .mul .W64 (g' 81) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = g' 133 + BitVec.ofInt 64 (-16)
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hlt 88 (by decide), hlt 81 (by decide), off24 h81, g133, off, BitVec.add_assoc,
        show BitVec.ofNat 64 16 + BitVec.ofInt 64 (-16) = 0#64 by decide, BitVec.add_zero]
    · show BinOp.apply .add .W64 (g' (43 + 4 * s)) (BinOp.apply .mul .W64 (g' 81) (BitVec.ofNat 64 8)) =
        g' 97 + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, hlt _ (by omega), hlt 81 (by decide)]
      rfl
  · rcases List.mem_append.mp hq with hq | hq
    · exact alignD_ok h hS (region0 (c := cOf s) rfl ((hlt 17 (by decide)).trans (base17 hA))) q hq
    · rw [List.mem_singleton] at hq
      subst hq
      have : ((cOf s).envAt k g' st'.data).regions[7]? = some (g' 140, 16) := by
        show ((cOf s).regions g')[7]? = _
        rw [cOf_regions]
        rfl
      show (BinOp.apply .and .W64 (((cOf s).envAt k g' st'.data).base 7 + BitVec.ofInt 64 0)
        (BitVec.ofNat 64 15)).toNat < 1
      rw [Env.base_eq this, and15_toNat, BitVec.ofInt_ofNat, BitVec.add_zero, gne 140 (by decide) (by decide) (by decide), h140,
        (nib_facts h hS).2.2.2.1]
      decide
  · rcases hx with hx | hx
    · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcv hx)
    · exact .inr hx

omit [Host] in
/-- `cOw s`'s walk's check, by part. -/
theorem cOwChk_parts {s : Nat} {S1 : SState} (h : cOwChk s S1 = true) :
    edgeOk2 (σF s) (cOw s) (cOf s) 9 S1 limO = true ∧
      ((cOw s).dirty ++ limO).all (covered (σF s) [] (cOw s) (cOf s)) = true := by
  simp only [cOwChk, Bool.and_eq_true] at h
  exact ⟨h.1, h.2⟩

/-- **`cOw s`'s panic is never reached**: the selector's bit count `μ - κ` (`selN`) is at most `64`, as `κ ≤ μ`
(`kappa_le_lay`) and `μ ≤ 64` (`push_mu_le`), far below the bound past which its bytes overflow `isize`. -/
theorem cOw_sel_ok (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s b : Nat} (hs : s < 3) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cOw s) (POw rt S σ0 m0 a s b) g st)
    (hc : ((SBool.cmp .ult .W64 selN (.lit 384307168202282325)).not.and
      (SBool.cmp .eq .W64 selN (.lit 384307168202282325)).not).eval ((cOw s).envAt k g st.data) = true) : False := by
  have hg := cond_gt hc
  obtain ⟨-, hin, -, σ, -, -, w, beta, zeta, sp, bytes, -, hDS, -, fs, cs, -, -, L, -, -, -, -, -, -, -, hof⟩ := hA.p
  obtain ⟨⟨hb, -, h85, -⟩, -⟩ := hof
  obtain ⟨-, -, h56, -, hzl, -, -, -, hsd, -⟩ := hDS
  have h85' : g 85 = off (sideBlocks m0 s).1 (40 * b) := by rw [h85, (hsd s hs).1]
  obtain ⟨-, h24, -⟩ := (side_blocks h hs hin).2 b hb
  have hk := hA.m.known ⟨8, 24, 8, .var 93⟩ (List.mem_append_right _ (by simp [blkW]))
  have hb8 : ((cOw s).envAt k g st.data).base 8 = g 85 :=
    Env.base_eq (by show ((cOw s).regions g)[8]? = _; rw [Cut.regions_get]; rfl)
  rw [hb8, h85'] at hk
  have w1 := word_of_usizeAt h24
  have w2 := word_of_bytes (d := st.data.dmem) (a := off (off (sideBlocks m0 s).1 (40 * b)) 24) (x := g 93)
    fun i hi => by rw [off_off]; exact hk i hi
  rw [w2] at w1
  have h93 : (g 93).toNat = ((sideBlks a s)[b]'hb).kappa := by
    rw [w1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h24.1]
  have hL := pre_bounded h
  have hκ := kappa_le_lay hL hs hb
  rw [sideLay_mu hL hs] at hκ
  have hμ := push_mu_le hL
  have hle : (g 93).toNat ≤ (g 56).toNat := by rw [h93, h56, hzl]; exact hκ
  have hsub : (selN.eval ((cOw s).envAt k g st.data)).toNat = (g 56).toNat - (g 93).toNat := by
    show (BinOp.apply .sub .W64 (g 56) (g 93)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)
  have hN : ((Sym.lit 384307168202282325).eval ((cOw s).envAt k g st.data)).toNat = 384307168202282325 := by
    show (BitVec.ofNat 64 384307168202282325).toNat = _
    rw [BitVec.toNat_ofNat]
  rw [hsub, hN, h56, hzl] at hg
  omega

/-- **`cOw s`'s walk**: `cOf s` (`POf s b`). Its panic is never reached (`cOw_sel_ok`). -/
theorem cOw_walk (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cOw s) (POw rt S σ0 m0 a s b) g st) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cOf s) (POf rt S σ0 m0 a s b) g st) st := by
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w_cOw0 ⟨trivial, trivial, trivial⟩
      ⟨fun _ ⟨_, hc, _⟩ => (cOw_sel_ok h hs hA hc.1).elim,
       fun _ ⟨hm, _, hpc⟩ => .done _ ⟨_, cOf_edge h hS (by decide) hA hm hpc (cOwChk_parts w_cOw0_ok).1
        (cOwChk_parts w_cOw0_ok).2⟩, trivial⟩
  · refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w_cOw1 ⟨trivial, trivial, trivial⟩
      ⟨fun _ ⟨_, hc, _⟩ => (cOw_sel_ok h hs hA hc.1).elim,
       fun _ ⟨hm, _, hpc⟩ => .done _ ⟨_, cOf_edge h hS (by decide) hA hm hpc (cOwChk_parts w_cOw1_ok).1
        (cOwChk_parts w_cOw1_ok).2⟩, trivial⟩
  · refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w_cOw2 ⟨trivial, trivial, trivial⟩
      ⟨fun _ ⟨_, hc, _⟩ => (cOw_sel_ok h hs hA hc.1).elim,
       fun _ ⟨hm, _, hpc⟩ => .done _ ⟨_, cOf_edge h hS (by decide) hA hm hpc (cOwChk_parts w_cOw2_ok).1
        (cOwChk_parts w_cOw2_ok).2⟩, trivial⟩
end

end

end ProverAsm.Bus.X64.Balance.Decompose
