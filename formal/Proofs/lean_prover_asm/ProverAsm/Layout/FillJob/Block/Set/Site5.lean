module

public import ProverAsm.Layout.FillJob.Block.Set.NextSteps
public import ProverAsm.Layout.FillJob.Block.Set.Hd

/-!
# `SET`'s block closure: site 5 and the row's stores

With site 5's value known (`gC 5`, `rC 5`, `loC 5`) the walk stores the row's eight values in the buffer's row `j`
(`row_stores`: the buffer `bufAt (j + 1)`), then ends the block (`j + 1 = cnt`, `post_leaf` with `blockOut`) or goes
to the next row's head (`enter_loop`).

- `bufAt_succ`, `blockOut_eq`: the buffer after row `j`, and after the block's rows;
- `rowS_eval`: the walk's stored values are the row's (`setRowOf`);
- `s5_step`: one walk of that shape; `gC5_step`, `rC5_step`, `loC5_step`: each.
-/

namespace ProverAsm.Layout.FillJob.Block.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Model.Witness.Tables (runRows setRow colsBlock setRowOf)
open ProverAsm.Bus.X64.Coarsen (add64 eq64)

@[expose] public section

/-- The block's end, as the walks test it: `cnt = j + 1`. -/
def endS : SBool := .cmp .eq .W64 (.var 36) (.bin .add .W64 (.var 26) (.lit 1))

/-- `colsBlock`'s rows `0 … j`: rows `0 … j - 1`, then row `j`. -/
theorem colsBlock_succ {N : Nat} (row : Nat → Array LeanVM.Parameters.K) (start j : Nat)
    (buf : ProverAsm.Model.Witness.Tables.Buf N) :
    colsBlock row start (j + 1) buf = setRow (colsBlock row start j buf) j (row (start + j)) := by
  simp only [colsBlock, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

namespace Blk

variable (B : Blk)

/-- **The buffer after row `j`.** -/
theorem bufAt_succ (j : Nat) : B.bufAt (j + 1) = setRow (B.bufAt j) j (B.rowFn (B.start + j)) :=
  colsBlock_succ _ _ _ _

/-- **The block's buffer** (`blockOut`), the block holding a trace row: after its `cnt` rows. -/
theorem blockOut_eq [Kraken.Labels] (h : B.start < fillRows .set B.a.trace) : blockOut .set B.a B.t = B.bufAt B.cnt := by
  unfold blockOut
  simp only [Blk.start] at h
  simp only [h, ite_true]
  rfl

end Blk

section
variable [Host] {k : Nat} {B : Blk} {g : Nat → BitVec 64} {st : MachineState}
  {P : (Nat → BitVec 64) → MachineData → Prop}

/-- **The row's stored values** at site 5, its value `v`: the row's (`setRowOf`), column by column. -/
theorem rowS_eval {A : Cut2} {j o : Nat} {ph : Nat} (hS : SiteAt B 5 ph j o g st.data) {vS : Sym}
    (hv : vS.eval (A.envAt k g st.data) = kWord (B.ctx.gAt (B.x j 5 o))) {c : Nat} (hc : c < 8) :
    ((rowS vS).getD c (.lit 0)).eval (A.envAt k g st.data) = kWord ((B.rowFn (B.start + j)).getD c 0) := by
  obtain ⟨kk, -, -, -, ⟨o', k', hop', -, -, -, -, g29, g30, g31, hvals, -⟩, hop, -⟩ := hS
  obtain ⟨rfl, rfl⟩ : o' = o ∧ k' = kk := by
    have := hop'.symm.trans hop
    simp only [ProverAsm.Model.Witness.Tables.Op.set.injEq] at this
    exact this
  have hrow : B.rowFn (B.start + j) = #[B.ctx.gAt (B.row j).pc, B.ctx.gAt (B.row j).fp, B.ctx.gAt o', k'.limb 0,
      k'.limb 1, k'.limb 2, B.ctx.gAt (B.row j).r, B.ctx.gAt (B.row j).bytecodeRead] := by
    show setRowOf B.ctx (B.row j) = _
    unfold setRowOf
    rw [hop']
  rw [hrow]
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hvals 1 (by decide) le_rfl
  · exact hvals 2 (by decide) (by decide)
  · exact hvals 3 (by decide) (by decide)
  · exact g29
  · exact g30
  · exact g31
  · exact hvals 4 (by decide) (by decide)
  · exact hv

/-- **The row's stores**: from a cut of `SET`'s shape at row `j` (ghost 26), the buffer `bufAt j`, a leaf that
stores the row's values `vs` at `288 + 256 c + 8 j` of the frame region leaves the buffer `bufAt (j + 1)`. -/
theorem row_stores (hpre : B.Pre) {A : Cut2} (hc : SetCut A = true)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A P g st)
    {Sy : SState} {d : MachineData} (hm : Match (A.envAt k g st.data) Sy d) {vs : List Sym} (hl : vs.length = 8)
    (hst : Block.storesOk Sy.mem 0 288 (.var 26) vs = true) {j : Nat} (h26 : (g 26).toNat = j) (hj : j < 32)
    (hbuf : BufAt st.data.dmem (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) (B.bufAt j))
    (hvs : ∀ c < 8, (vs.getD c (.lit 0)).eval (A.envAt k g st.data) = kWord ((B.rowFn (B.start + j)).getD c 0)) :
    BufAt d.dmem (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) (B.bufAt (j + 1)) := by
  have hnw : NoWrap (rspOf B.m0) FillJobSet.frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS0 := hpre.2.2.2.2.1.1
  have hnw' : (rspOf B.m0).toNat + 2328 ≤ 2 ^ 64 := hnw
  have hnwB : NoWrap (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) (256 * 8) := by
    show (rspOf B.m0 + BitVec.ofNat 64 280).toNat + 256 * 8 ≤ 2 ^ 64
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 280 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  have hB := (Block.bufB_iff hnwB).mp hbuf
  rw [Block.bufB_iff hnwB, Blk.bufAt_succ]
  intro c hc8 kx hk u hu
  have hfr := frame_region hc hA st.data
  have hb0 : (A.envAt k g st.data).base 0 = Fragment.fragBase B.m0 := Env.base_eq hfr
  have ha : ∀ n, rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff + BitVec.ofNat 64 n =
      Fragment.fragBase B.m0 + BitVec.ofNat 64 (288 + n) := fun n => by
    rw [Fragment.fragBase_add B.m0 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
      show 288 + n - 8 = FillJobSet.bufOff + n by simp only [FillJobSet.bufOff]; omega]
  have hk32 : kx < 32 := hk
  rw [ha, show 288 + (256 * c + 8 * kx + u) = 288 + 256 * c + 8 * kx + u by omega,
    Block.store_byte hm hfr hst (by omega) hk32 hu (by omega), Block.cellOf_setRow _ _ hc8 hk]
  have h26' : (Sym.var 26).eval (A.envAt k g st.data) = g 26 := rfl
  rw [h26']
  by_cases hkj : kx = j
  · subst hkj
    have : g 26 = BitVec.ofNat 64 kx := by
      apply BitVec.eq_of_toNat_eq
      rw [h26, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [this, ↓reduceIte, hvs c hc8]
  · have : g 26 ≠ BitVec.ofNat 64 kx := fun h => hkj (by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      omega)
    simp only [this, hkj, ↓reduceIte]
    congr 2
    refine Block.load8_of_bytes fun v hv => ?_
    rw [hb0, show 288 + 256 * c + 8 * kx + v = 288 + (256 * c + 8 * kx + v) by omega, ← ha]
    exact hB c hc8 kx hk v hv

/-- **From site 5's value**: the row's stores, then the block's end or the next row's head (row `j + 1`). -/
theorem s5_step (hp : Placed code k) (hpre : B.Pre) (hS8 : 8 ≤ B.S) {A : Cut2} (hc : SetCut A = true) {ph : Nat}
    {cs : List Nat} {S0 : SState} {σ : List (Nat × Sym)} {vS : Sym}
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A
      (AtSite B 5 ph) g st)
    (hv : ∀ j o, SiteAt B 5 ph j o g st.data →
      vS.eval (A.envAt k g st.data) = kWord (B.ctx.gAt (B.x j 5 o)))
    (hw : run code (jumpTable code) cs A.i A.S = some
      [⟨[(endS, true)], S0, .at FillPieces.setTl⟩, ⟨[(endS, false)], S0, .at loopC.i⟩])
    (he : edgeOk2 σ A loopC 6 S0 dirtyAll = true) (hf : frameOk false S0 = true)
    (hst : Block.storesOk S0.mem 0 288 (.var 26) (rowS vS) = true) (hrsp : S0.reg .rsp = some (.ptr 0 8))
    (hk : svKeep σ [17, 18, 19, 20, 21, 22, 27, 36] = true)
    (his : svIs σ [(26, .bin .add .W64 (.var 26) (.lit 1)),
      (24, chunkOf (.bin .add .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var 27)))] = true) :
    Eventually (step1 Host.exe) (fun st' => Done B k st' ∨ ∃ g',
      At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) loopC (AtLoop B) g' st' ∧
        (g' 26).toNat = (g 26).toNat + 1) st := by
  obtain ⟨j, o, hS⟩ := AtSite.unpack hA.p
  have hS' := hS
  obtain ⟨kk, hgh, hcom, ⟨g26, hjc, g27, g36, hbuf⟩, -⟩ := hS'
  set E := A.envAt k g st.data with hE
  have hsc := start_cnt hpre
  have hj32 : j < 32 := by
    have : B.cnt ≤ 32 := by unfold Blk.cnt; simp only [runRows]; omega
    omega
  have hst' : ∀ {d : MachineData}, Match E S0 d →
      BufAt d.dmem (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) (B.bufAt (j + 1)) := fun hm =>
    row_stores hpre hc hA hm rfl hst g26 hj32 hbuf fun c hc => rowS_eval hS (hv j o hS) hc
  have hce : endS.eval E = decide (B.cnt = j + 1) := by
    show CmpOp.apply .eq .W64 (g 36) (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1)) = _
    rw [eq64, add64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [g36, BitVec.toNat_add, g26, BitVec.toNat_ofNat] at this
      omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [g36, BitVec.toNat_add, g26, BitVec.toNat_ofNat]
      omega
  have hlt : B.start < fillRows .set B.a.trace := by
    have : B.cnt ≤ fillRows .set B.a.trace - B.start := by unfold Blk.cnt; omega
    omega
  refine At2.walk hp hA hw ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, ⟨c0, _⟩, hpc⟩ => ?_, fun st' ⟨hm, ⟨c1, _⟩, hpc⟩ => ?_, trivial⟩
  · -- the block's end
    have hn : B.cnt = j + 1 := of_decide_eq_true (hce.symm.trans c0)
    refine .done _ (.inl (.inl ⟨hpc, post_leaf hpre hS8 hc hA hcom hm hf hrsp ?_⟩))
    rw [Blk.blockOut_eq B hlt, hn]
    exact hst' hm
  · -- the next row's head
    have hn : B.cnt ≠ j + 1 := of_decide_eq_false (hce.symm.trans c1)
    have hkp : ∀ x ∈ [17, 18, 19, 20, 21, 22, 27, 36], gOf σ E x = g x := fun x hx => gOf_svKeep hk hx
    have e26 : gOf σ E 26 = BitVec.ofNat 64 (j + 1) := by
      rw [gOf_svIs (e := .bin .add .W64 (.var 26) (.lit 1)) his (by simp)]
      show BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1) = _
      apply BitVec.eq_of_toNat_eq
      rw [add64, BitVec.toNat_add, g26, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine .done _ (.inr ⟨_, enter_loop hpre hS8 hc hA hcom hgh hm hpc he hf (j := j + 1) (by omega)
      (fun x hx => hkp x (by simp at hx ⊢; omega)) e26 ((hkp 27 (by simp)).trans g27)
      (by rw [hkp 36 (by simp)]; exact g36) ?_ (hst' hm), ?_⟩)
    · rw [gOf_svIs (e := chunkOf (.bin .add .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var 27))) his (by simp)]
      have hs : (g 26 + BitVec.ofNat 64 1 + g 27).toNat = B.start + (j + 1) := by
        rw [BitVec.toNat_add, BitVec.toNat_add, g26, g27, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      show BinOp.apply .add .W64 (E.load 4 8 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1)) (g 27))
          (BitVec.ofNat 64 14))
        (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 26)
          (BitVec.ofNat 64 1)) (g 27)) (BitVec.ofNat 64 14)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      rw [add64, add64, add64, mul64, mul64, add64, shr14, chunk_off, hs]
    · rw [e26, g26, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **From `gpow[x]`'s load at site 5.** -/
theorem gC5_step (hp : Placed code k) (hpre : B.Pre) (hS8 : 8 ≤ B.S)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (gC 5)
      (AtSite B 5 0) g st) :
    Eventually (step1 Host.exe) (fun st' => Done B k st' ∨ ∃ g',
      At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) loopC (AtLoop B) g' st' ∧
        (g' 26).toNat = (g 26).toNat + 1) st :=
  s5_step hp hpre hS8 rfl hA (fun _ _ h => by
      obtain ⟨-, -, -, -, -, -, hph, g28, -, -, -, g38⟩ := h
      exact gC_val hA hph (idxOf_at g28 g38))
    wG5 wG5_edges wG5_frame w5_stores.1 w5_stores.2.2.2.1 (by decide +kernel) (by decide +kernel)

/-- **From after `clmul` at site 5.** -/
theorem rC5_step (hp : Placed code k) (hpre : B.Pre) (hS8 : 8 ≤ B.S)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (rC 5)
      (AtSite B 5 3) g st) :
    Eventually (step1 Host.exe) (fun st' => Done B k st' ∨ ∃ g',
      At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) loopC (AtLoop B) g' st' ∧
        (g' 26).toNat = (g 26).toNat + 1) st :=
  s5_step hp hpre hS8 rfl hA (fun _ _ h => by
      obtain ⟨-, -, -, -, -, -, hph, -⟩ := h
      exact rC_val hph _ rfl rfl)
    wR5 wR5_edges wR5_frame w5_stores.2.1 w5_stores.2.2.2.2.1 (by decide +kernel) (by decide +kernel)

/-- **From `TABLES[0][x]`'s load at site 5.** -/
theorem loC5_step (hp : Placed code k) (hpre : B.Pre) (hS8 : 8 ≤ B.S)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (loC 5)
      (AtSite B 5 4) g st) :
    Eventually (step1 Host.exe) (fun st' => Done B k st' ∨ ∃ g',
      At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) loopC (AtLoop B) g' st' ∧
        (g' 26).toNat = (g 26).toNat + 1) st :=
  s5_step hp hpre hS8 rfl hA (fun _ _ h => by
      obtain ⟨-, hgh, hcom, -, -, -, hph, -⟩ := h
      exact loC_val hpre hS8 hA hgh.2.2.2.2 hcom hph)
    wLo5 wLo5_edges wLo5_frame w5_stores.2.2.1 w5_stores.2.2.2.2.2 (by decide +kernel) (by decide +kernel)

end

end

end ProverAsm.Layout.FillJob.Block.Set
