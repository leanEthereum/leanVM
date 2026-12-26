module

public import ProverAsm.Bus.X64.BalanceCallees.TasksNext.Exit
public import ProverAsm.Bus.X64.BalanceCallees.TasksNext.Vals
public import ProverAsm.Bus.X64.BalanceCallees.TasksNext.DivW

/-!
# `FlatMap<…build_leaves…>::next`: the next group

At `B` the zip has given group `idx` (`PB`): the walk from `B` (`wB`) reads its size `n` and its shape's `κ`, and
panics for an empty group, or for `κ < 4` (the clamp's assertion); it sets a front iterator of sixteen rows for more
than 16384 blocks, else divides `32768` by `n` (`step_divw`; the ghosts `32`, `33` the results, `At2.update`) and
the walk after the `div` (`wD`) sets the front iterator of `taskRows n κ` rows. Either goes on at `C` (`new_front`),
whose run the front iterator then yields (`b_step`).
-/

namespace ProverAsm.Bus.X64.BalanceCallees.TasksNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Bus.BalanceCallees
open ProverX64V3Clmul.Shim.Callees
open ProverAsm.Model.Bus.Leaves hiding off
open ProverAsm.Bus.X64.LayoutTables (usize_leaf wrote wrote_spec untouched edgeOk2_within and64)

@[expose] public section

/-- **At `B`**: DF clear, the runtime as at the entry, the zip past group `idx` (the iterator `⟨sp, gp, idx + 1⟩`
with no front iterator), whose tasks and those of the groups past it are the tasks `it` has; the ghosts `20`, `21`,
`25` the addresses of the group's size and of its shape's `κ`, and `idx`. -/
def PB [Kraken.Labels] (rt : Runtime) (σ : RtState) (shapes : List (Nat × Nat)) (groups : List (List LeafBlock))
    (it : TasksIt) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ RtAt rt σ m0 [] σ d ∧ ∃ idx, idx < shapes.length ∧
    TasksItAt d.dmem (reg m0 .rsi) shapes groups ⟨it.sp, it.gp, idx + 1, none⟩ ∧
    (tasks (shapes.drop idx) (groups.drop idx)).map (fun t ↦ (t.1 + idx, t.2)) = it.rest shapes groups ∧
    g 20 = off it.gp (24 * idx + 16) ∧ g 21 = off it.sp (16 * idx) ∧ g 25 = BitVec.ofNat 64 idx

end

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {shapes : List (Nat × Nat)}
  {groups : List (List LeafBlock)} {it : TasksIt} {m0 : MachineData}

theorem PB_setG {g : Nat → BitVec 64} {d : MachineData} {j : Nat} {x : BitVec 64}
    (hj : j ≠ 20 ∧ j ≠ 21 ∧ j ≠ 25) (h : PB rt σ shapes groups it m0 g d) :
    PB rt σ shapes groups it m0 (setG g j x) d := by
  obtain ⟨h1, h2, idx, h3, h4, h5, h20, h21, h25⟩ := h
  exact ⟨h1, h2, idx, h3, h4, h5, (setG_ne (by omega)).trans h20, (setG_ne (by omega)).trans h21,
    (setG_ne (by omega)).trans h25⟩

omit [Host] in
/-- `B`'s regions: the entry's, then the group's size and the shape's `κ`. -/
theorem regionsB {g : Nat → BitVec 64} (hf : Fixed m0 112 g) :
    B.regions g = frameRs 112 objs m0 ++ [(g 20, 8), (g 21, 8)] := by
  rw [← regions3 hf]
  rfl

omit [Host] in
/-- A leaf's word at a region's offset, from what it wrote. -/
theorem usize_wrote [Kraken.Labels] {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d) {r : Nat}
    {b : BitVec 64} {sz o v : Nat} {s : Sym} (hb : env.regions[r]? = some (b, sz)) (ho : o + 8 ≤ sz)
    (hw : wrote Sy r o s = true) (hs : s.eval env = BitVec.ofNat 64 v) (hv : v < 2 ^ 64) :
    UsizeAt d.dmem (off b o) v := by
  have := usize_leaf hm hb ho (wrote_spec hw)
  rwa [hs, ofNat_toNat_lt hv] at this

omit [Host] in
/-- The regions `0` to `2` of an environment whose regions are the entry's and more. -/
theorem regions_limI {env : Env} {rest : List (BitVec 64 × Nat)}
    (h : env.regions = frameRs 112 objs m0 ++ rest) :
    ∀ q ∈ limI, env.regions[q.1]? = (frameRs 112 objs m0)[q.1]? := by
  intro q hq
  simp only [limI, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> rw [h] <;> rfl

/-- **The runtime across a walk** writing in its ranges `L` over regions `0` to `2`. -/
theorem rtAt_leaf (hpre : TasksNextPre rt S σ shapes groups it m0) (hS : 112 ≤ S) {env : Env}
    {L : List (Nat × Nat × Nat)} (he : ∀ q ∈ L, env.regions[q.1]? = (frameRs 112 objs m0)[q.1]?)
    (hL : L.all (okq 112 objs [1, 2]) = true) {d d' : MachineData} (hrt : RtAt rt σ m0 [] σ d)
    (hso : SameOutside d.dmem d'.dmem (InLim env L)) (hk : Kept d.dmem d'.dmem) : RtAt rt σ m0 [] σ d' := by
  have tr : ∀ a, InLim env L a → InLim { env with regions := frameRs 112 objs m0 } L a :=
    fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => ⟨q, hq, b, sz, (he q hq) ▸ hb, h1, h2⟩
  exact hrt.frame hso hk (fun a ha => inLim_ent (fpre_of hpre) (oldOk_nil _ _ _) hS rfl hL (tr a ha))
    (fun l hl i hi ha => inLim_not_got (fpre_of hpre) hS rfl hL l hl i hi (tr _ ha))

/-- **A new front iterator**: a leaf of a walk from `B` that set the front iterator of group `idx`, `rows` rows and
`k + 1` steps, leaves the iterator at RSI over the tasks `it` has. -/
theorem new_front (hpre : TasksNextPre rt S σ shapes groups it m0) (hS : 112 ≤ S) {env : Env} {Sy : SState}
    {d d' : MachineData} {idx : Nat}
    (hreg : env.regions = frameRs 112 objs m0 ++ [(off it.gp (24 * idx + 16), 8), (off it.sp (16 * idx), 8)])
    (hmem : env.mem0 = d.dmem) (hwf : env.WFRo) (hm : Match env Sy d') (hlim : writesWithin Sy limI = true)
    (hi : idx < shapes.length) (hit : TasksItAt d.dmem (reg m0 .rsi) shapes groups ⟨it.sp, it.gp, idx + 1, none⟩)
    (hrest : (tasks (shapes.drop idx) (groups.drop idx)).map (fun t ↦ (t.1 + idx, t.2)) = it.rest shapes groups)
    {R K R1 : Sym} {rows n : Nat} (u1 : untouched Sy 2 0 56 = true) (u2 : untouched Sy 2 97 55 = true)
    (w56 : wrote Sy 2 56 (.var 25) = true) (w64 : wrote Sy 2 64 R = true) (w72 : wrote Sy 2 72 (.lit 0) = true)
    (w80 : wrote Sy 2 80 K = true) (w88 : wrote Sy 2 88 R1 = true) (w96 : findWrite 2 96 Sy.mem = some (.lit 1, 0))
    (h25 : env.vars 25 = BitVec.ofNat 64 idx) (hR : R.eval env = BitVec.ofNat 64 rows)
    (hK : K.eval env = BitVec.ofNat 64 (n + 1)) (hR1 : R1.eval env = BitVec.ofNat 64 (rows - 1))
    (hrows : ∀ h : idx < groups.length, rows = taskRows groups[idx].length shapes[idx].1)
    (hn : n + 1 = stepsOf shapes[idx].1 rows) (h0 : 0 < rows) (hlt : (n + 1) * rows < 2 ^ 64) :
    TasksItAt d'.dmem (reg m0 .rsi) shapes groups ⟨it.sp, it.gp, idx + 1, some (idx, rows, 0, n + 1)⟩ ∧
      TasksIt.rest shapes groups ⟨it.sp, it.gp, idx + 1, some (idx, rows, 0, n + 1)⟩ = it.rest shapes groups := by
  have hb2 : env.regions[2]? = some (reg m0 .rsi, 152) := by rw [hreg]; rfl
  obtain ⟨h0', h16, h32, h40, h48, -, -, h144, hsp, hlen, hnws, hnwg, hbs, hbg⟩ := hit
  rw [← hmem] at h0' h16 h32 h40 h48 h144 hbs hbg
  have hso := hm.sameOutside_within hwf hlim
  have hwr : ∀ p, InLim env limI p → Wr S m0 p := fun p hp => inLim_wr hpre hS (regions_limI hreg) (by decide) hp
  have hbs' := bufs_keep hpre (show BufsAt env.mem0 it shapes groups from ⟨hbs, hbg⟩) hso hwr
  have keep {w v : Nat} (h2 : w + 8 ≤ 56) (h : UsizeAt env.mem0 (off (reg m0 .rsi) w) v) :
      UsizeAt d'.dmem (off (reg m0 .rsi) w) v :=
    usize_untouched hm hb2 u1 (Nat.zero_le _) h2 (by decide) h
  have hl64 := h40.1
  have hr : rows ≤ (n + 1) * rows := Nat.le_mul_of_pos_left _ (by omega)
  have hn1 : n + 1 ≤ (n + 1) * rows := Nat.le_mul_of_pos_right _ h0
  have k0 : UsizeAt d'.dmem (reg m0 .rsi) it.sp.toNat := by
    simpa only [off, BitVec.add_zero] using keep (w := 0) (by omega) (by simpa only [off, BitVec.add_zero] using h0')
  refine ⟨⟨k0, keep (by omega) h16, keep (by omega) h32,
      keep (by omega) h40, keep (by omega) h48, hi,
      ⟨usize_wrote hm hb2 (by decide) w56 (by rw [Sym.eval, h25]) (by omega),
        usize_wrote hm hb2 (by decide) w64 hR (by omega), usize_wrote hm hb2 (by decide) w72 rfl (by decide),
        usize_wrote hm hb2 (by decide) w80 hK (by omega), usize_wrote hm hb2 (by decide) w88 hR1 (by omega), h0,
        by omega, .inr (byte_wrote hm hb2 w96 (by decide) (by decide))⟩,
      bytes_untouched hm hb2 u2 (by omega) (by simp) (by decide) h144, hsp, hlen, hnws, hnwg, hbs'.1, hbs'.2⟩, ?_⟩
  rw [← hrest, tasks_drop hi hlen, ← hrows (hlen ▸ hi), ← hn]
  rfl

omit [Host] in
/-- The low word of a value below `2^16`. -/
theorem low16_ofNat {n : Nat} (h : n < 2 ^ 16) : (low .W16 (BitVec.ofNat 64 n)).toNat = n := by
  simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
  exact Nat.mod_eq_of_lt h

/-- **The next group**: from `B`, the return with the group's first run, or a panic. -/
theorem b_step (hp : Placed ProverX64V3Clmul.Bus.LeafLeafBlockNext.code k) (hS : 112 ≤ S)
    (hpre : TasksNextPre rt S σ shapes groups it m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 112 (Out σ S 112 m0 []) NoH B (PB rt σ shapes groups it m0) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun s => Done rt S σ shapes groups it m0 s ∨ AtStop s) st := by
  obtain ⟨hdf, hrt, idx, hi, hit, hrest, h20, h21, h25⟩ := hA.p
  have hlen : groups.length = shapes.length := hit.2.2.2.2.2.2.2.2.2.1
  have hgi : idx < groups.length := hlen ▸ hi
  have hbs := hit.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbg := hit.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨n, hn⟩ : ∃ n, groups[idx].length = n := ⟨_, rfl⟩
  obtain ⟨κ, hκe⟩ : ∃ κ, shapes[idx].1 = κ := ⟨_, rfl⟩
  have hκ : κ < 64 := hκe ▸ hpre.2.2.2.2.2.1 _ (List.getElem_mem hi)
  have hn64 : n < 2 ^ 64 := hn ▸ (hbg idx hgi).1
  let raxV := BinOp.apply .merge .W16 (g 27) (BitVec.ofNat 64 32768)
  let g1 := setG (setG g 32 (raxV.replaceLow (BitVec.ofNat 16 (32768 / n)))) 33
    ((BitVec.ofNat 64 0).replaceLow (BitVec.ofNat 16 (32768 % n)))
  have hA1 : At2 k m0 112 (Out σ S 112 m0 []) NoH B (PB rt σ shapes groups it m0) g1 st (rtRel σ.own) :=
    At2.update (At2.update hA (by decide) (by decide) B_free.1 (fun _ => Iff.rfl) (PB_setG (by decide) hA.p))
      (by decide) (by decide) B_free.2 (fun _ => Iff.rfl) (PB_setG (by decide) (PB_setG (by decide) hA.p))
  have eg {j : Nat} (h1 : j ≠ 32) (h2 : j ≠ 33) : g1 j = g j := (setG_ne h2).trans (setG_ne h1)
  have e32 : g1 32 = raxV.replaceLow (BitVec.ofNat 16 (32768 / n)) := (setG_ne (by decide)).trans setG_eq
  have e33 : g1 33 = (BitVec.ofNat 64 0).replaceLow (BitVec.ofNat 16 (32768 % n)) := setG_eq
  let env1 := B.envAt k g1 st.data
  have hreg : env1.regions = frameRs 112 objs m0 ++ [(off it.gp (24 * idx + 16), 8), (off it.sp (16 * idx), 8)] := by
    show B.regions g1 = _
    rw [regionsB hA1.fixed, eg (by decide) (by decide), eg (by decide) (by decide), h20, h21]
  have e3 : env1.load 3 0 8 = BitVec.ofNat 64 n :=
    load_usize (b := off it.gp (24 * idx + 16)) (by rw [hreg]; rfl)
      (by rw [off, BitVec.add_zero, ← hn]; exact hbg idx hgi)
  have e4 : env1.load 4 0 8 = BitVec.ofNat 64 κ :=
    load_usize (b := off it.sp (16 * idx)) (by rw [hreg]; rfl)
      (by rw [off, BitVec.add_zero, ← hκe]; exact hbs idx hi)
  have hv25 : env1.vars 25 = BitVec.ofNat 64 idx := (eg (by decide) (by decide)).trans h25
  have hk64 : 2 ^ κ < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hκ
  -- a leaf at `C`
  have toC : ∀ {Sy : SState} {st' : MachineState} {σc : List (Nat × Sym)} {R K R1 : Sym} {rows n' : Nat},
      Match env1 Sy st'.data → st'.pc = Host.addrOf (k + C.i) → edgeOk2 σc B C 3 Sy limI = true →
      (B.dirty ++ limI).all (covered σc [] B C) = true →
      untouched Sy 2 0 56 = true → untouched Sy 2 97 55 = true → wrote Sy 2 56 (.var 25) = true →
      wrote Sy 2 64 R = true → wrote Sy 2 72 (.lit 0) = true → wrote Sy 2 80 K = true → wrote Sy 2 88 R1 = true →
      findWrite 2 96 Sy.mem = some (.lit 1, 0) →
      R.eval env1 = BitVec.ofNat 64 rows → K.eval env1 = BitVec.ofNat 64 (n' + 1) →
      R1.eval env1 = BitVec.ofNat 64 (rows - 1) → rows = taskRows n κ → n' + 1 = stepsOf κ rows → 0 < rows →
      (n' + 1) * rows < 2 ^ 64 → gOf σc env1 40 = BitVec.ofNat 64 (rows - 1) →
      gOf σc env1 41 = BitVec.ofNat 64 (n' + 1) →
      Eventually (step1 Host.exe) (fun s => Done rt S σ shapes groups it m0 s ∨ AtStop s) st' := by
    intro Sy st' σc R K R1 rows n' hm hpc hok hcov u1 u2 w56 w64 w72 w80 w88 w96 hR hK hR1 hrows hn' h0 hlt g40 g41
    have hwl := edgeOk2_within hok
    obtain ⟨hit', hrest'⟩ := new_front hpre hS hreg rfl hA1.wf hm hwl hi hit hrest u1 u2 w56 w64 w72 w80 w88 w96
      hv25 hR hK hR1 (fun _ => by rw [hn, hκe]; exact hrows) (by rw [hκe]; exact hn') h0 hlt
    have hA2 : At2 k m0 112 (Out σ S 112 m0 []) NoH C (PC rt σ shapes groups it m0) (gOf σc env1) st'
        (rtRel σ.own) :=
      hA1.next hm hpc hok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
        (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)) .inr)
        ⟨hm.df.trans hdf, rtAt_leaf hpre hS (regions_limI hreg) (by decide) hrt
          (hm.sameOutside_within hA1.wf hwl) (hm.kept_ro hA1.wf), ⟨it.sp, it.gp, idx + 1, some (idx, rows, 0, n' + 1)⟩,
          idx, rows, 0, n', rfl, rfl, rfl, hit', hrest',
          g40, g41⟩
    exact (c_step hp hS hpre hA2).mono fun _ h => .inl h
  have small {b : Bool} (h : (SBool.cmp .ult .W64 kS (.lit 4)).eval env1 = b) (hb : b = false) : 4 ≤ κ := by
    rw [small_eval e4 hκ, hb] at h
    simpa using h
  refine At2.walk hp hA1 wB ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (panic_walk hp hA1.wf panics_free.1 wPE hpc hm).mono fun _ h => .inr ⟨_, by simp [stopEntries], h⟩
  · exact (panic_walk hp hA1.wf panics_free.2.1 wPK hpc hm).mono fun _ h => .inr ⟨_, by simp [stopEntries], h⟩
  · -- more than 16384 blocks: sixteen rows
    have h4 := small hc.2.1 rfl
    have hbig : 16384 < n := by
      have h := hc.2.2.1
      change ((SBool.cmp .ult .W64 (.load 3 0 8) (.lit 16384)).not.and
        (SBool.cmp .eq .W64 (.load 3 0 8) (.lit 16384)).not).eval env1 = true at h
      simp only [SBool.eval, Sym.eval, e3, ult_apply (b := 16384) hn64 (by decide), eq_apply (b := 16384) hn64 (by decide)] at h
      simp at h
      omega
    have hs := steps16_eval e4 hκ h4
    obtain ⟨n', hn'⟩ : ∃ n', 2 ^ (κ - 4) = n' + 1 := ⟨2 ^ (κ - 4) - 1, by have := Nat.one_le_two_pow (n := κ - 4); omega⟩
    have hst : n' + 1 = stepsOf κ 16 := by
      rw [← hn', stepsOf, show (16 : Nat) = 2 ^ 4 from rfl, div_ceil_pow _ _ h4]
    have hlt : (n' + 1) * 16 < 2 ^ 64 := by
      rw [← hn', show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add, Nat.sub_add_cancel h4]; exact hk64
    obtain ⟨u1, u2, w56, w64, w72, w80, w88, w96⟩ := wB_C
    exact toC hm hpc eC16 eC16_cov u1 u2 w56 w64 w72 w80 w88 w96 rfl (hs.trans (by rw [hn'])) rfl
      (taskRows_big hbig h4).symm hst (by decide) hlt rfl (hs.trans (by rw [hn']))
  · -- no step: unreachable
    have h4 := small hc.2.1 rfl
    have h := hc.1
    change ((SBool.cmp .eq .W64 steps16S (.lit 0)).not).eval env1 = false at h
    simp only [SBool.eval, Sym.eval, steps16_eval e4 hκ h4] at h
    rw [eq_apply (a := 2 ^ (κ - 4)) (b := 0)
      (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.sub_le κ 4)) hk64) (by decide)] at h
    simp at h
  · -- at most 16384 blocks: the `div`
    have hbig : n ≤ 16384 := by
      have h := hc.1
      change ((SBool.cmp .ult .W64 (.load 3 0 8) (.lit 16384)).not.and
        (SBool.cmp .eq .W64 (.load 3 0 8) (.lit 16384)).not).eval env1 = false at h
      simp only [SBool.eval, Sym.eval, e3, ult_apply (b := 16384) hn64 (by decide), eq_apply (b := 16384) hn64 (by decide)] at h
      simp at h
      omega
    have hn0 : n ≠ 0 := by
      have h := hc.2.1
      change (SBool.cmp .eq .W64 (.bin .and .W64 (.load 3 0 8) (.load 3 0 8)) (.lit 0)).eval env1 = false at h
      simp only [SBool.eval, Sym.eval, e3, and64, eq_apply (b := 0) hn64 (by decide)] at h
      simpa using h
    obtain ⟨d, pc⟩ := st'
    change pc = Host.addrOf (k + 46) at hpc
    subst hpc
    obtain ⟨hr1, hr2, hr3⟩ := wB_div
    have hrax := hm.regs .rax _ hr1
    have hrdx := hm.regs .rdx _ hr2
    have hrbp := hm.regs .rbp _ hr3
    have erax : raxDiv.eval env1 = raxV := by
      show BinOp.apply .merge .W16 (g1 27) (BitVec.ofNat 64 32768) = _
      rw [eg (by decide) (by decide)]
    have erbp : (Sym.load 3 0 8).eval env1 = BitVec.ofNat 64 n := e3
    rw [erax] at hrax
    rw [erbp] at hrbp
    have hlr : (low .W16 raxV).toNat = 32768 := by
      show (low .W16 ((g 27).replaceLow (low .W16 (BitVec.ofNat 64 32768)))).toNat = _
      rw [low_replaceLow16]; rfl
    have hlb := low16_ofNat (show n < 2 ^ 16 by omega)
    have hq : 32768 / n < 2 ^ 16 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
    refine Eventually.bind (step_divw (r := .rbp) (i := 32) (j := 33) (placed_infix hp code46) hm
      (by rw [hrdx]; rfl) (by rw [hrbp]; intro h; have := congrArg BitVec.toNat h; rw [hlb] at this; exact hn0 this)
      (by rw [hrax, hrbp, hlr, hlb]; exact hq) (by show g1 32 = _; rw [e32, hrax, hrbp, hlr, hlb])
      (by show g1 33 = _; rw [e33, hrax, hrbp, hrdx, hlr, hlb]; rfl)) fun s' ⟨hps, hms⟩ => ?_
    refine walk_then hp wD hA1.wf ⟨trivial, trivial, trivial, trivial⟩ (by rw [hps]) hms
      ⟨fun s'' ⟨hm', _, hpc'⟩ => ?_, fun s'' ⟨hm', hc', hpc'⟩ => ?_, fun s'' ⟨hm', hc', hpc'⟩ => ?_, trivial⟩
    · exact (panic_walk hp hA1.wf panics_free.2.2 wPD hpc' hm').mono fun _ h => .inr ⟨_, by simp [stopEntries], h⟩
    · have h4 := small hc'.2.1 rfl
      obtain ⟨hr, hr1⟩ := rows_eval e4 hκ h4 e32 (by omega) hbig
      obtain ⟨hs, hs1⟩ := steps_eval e4 hκ h4 e32 (by omega) hbig
      obtain ⟨ρ, hρ, h4ρ, hρκ⟩ := taskRows_pow n κ h4
      obtain ⟨n', hn'⟩ : ∃ n', stepsOf κ (taskRows n κ) = n' + 1 := ⟨_, (Nat.sub_add_cancel hs1).symm⟩
      have hlt : (n' + 1) * taskRows n κ < 2 ^ 64 := by
        rw [← hn', hρ, stepsOf, div_ceil_pow _ _ hρκ, ← Nat.pow_add, Nat.sub_add_cancel hρκ]; exact hk64
      obtain ⟨u1, u2, w56, w64, w72, w80, w88, w96⟩ := wD_C
      exact toC hm' hpc' eCD eCD_cov u1 u2 w56 w64 w72 w80 w88 w96 hr (hs.trans (by rw [hn'])) hr1 rfl hn'.symm
        (by rw [hρ]; exact Nat.two_pow_pos _) hlt hr1 (hs.trans (by rw [hn']))
    · have h4 := small hc'.2.1 rfl
      obtain ⟨hs, hs1⟩ := steps_eval e4 hκ h4 e32 (by omega) hbig
      have h := hc'.1
      change ((SBool.cmp .eq .W64 stepsS (.lit 0)).not).eval env1 = false at h
      obtain ⟨ρ, hρ, h4ρ, hρκ⟩ := taskRows_pow n κ h4
      have hs64 : stepsOf κ (taskRows n κ) < 2 ^ 64 := by
        rw [hρ, stepsOf, div_ceil_pow _ _ hρκ]
        exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.sub_le κ ρ)) hk64
      simp only [SBool.eval, Sym.eval, hs] at h
      rw [eq_apply (b := 0) hs64 (by decide)] at h
      simp at h
      omega

end

end ProverAsm.Bus.X64.BalanceCallees.TasksNext
