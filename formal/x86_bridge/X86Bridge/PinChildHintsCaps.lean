module

public import X86Bridge.PinChildHintsAnn
public import X86Bridge.PinAnnLayout

/-!
# C9: `gen_verify`'s caps

`gen_verify` refuses a child whose stream passes `STREAM_CAP` or one of whose bus sides' stacked leaf cubes passes
`MU_CAP` variables (`leaf::layout(blocks).mu`, the model's `log2_ceil` of `stack_offsets`' total over the side's
blocks' kappas, `sidesL`). `formal/`'s `fitsGuestCaps` reads the same caps on the announced layout's
`busLayout` depths. The sides' block sizes are `sideNs` on both sides: `[0, log_memory, log_bytecode]` (no framework on
the count side), then each table's blocks at its height, in table order (`kappas_push`/`_pull`/`_count` for the
model, `logRows_push`/`_pull`/`_count` for `formal/`'s `busBlocks`). `capsX_eq`: the model's test is the negation of
`formal/`'s, at a layout `build_layout` returns at the model's sizes.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.FvEntry
open X86.Pilot.NewCall0CModel (Sm pushL pullL countL sidesL sideL tauL)
open X86.Pilot.LayoutOf (BlockM)

/-! ## The sides' block sizes -/

/-- A side's block sizes: the framework's `fw`, then table `t`'s `n[t]` blocks at height `τ t`. -/
def sideNs (fw n : List ℕ) (τ : ℕ → ℕ) : List ℕ :=
  fw ++ (List.range 6).flatMap fun t => List.replicate (n.getD t 0) (τ t)

/-- Push and pull blocks per table (`flushes.push`/`pull`), and count blocks per table (`count_columns()`). -/
def flushN : List ℕ := [5, 5, 3, 5, 5, 28]
def countN : List ℕ := [4, 4, 2, 4, 4, 27]

theorem pushLens : tables.map (·.flushes.push.length) = flushN := by decide +kernel
theorem pullLens : tables.map (·.flushes.pull.length) = flushN := by decide +kernel
theorem countLens : tables.map (·.countColumns.length) = countN := by
  simp [tables, Table.countColumns, arithColumns, setColumns, derefColumns, jumpColumns, keccakColumns, laneNames,
    decimalNumeral, List.range_succ, countN]
theorem opcodes : tables.map (·.opcode) = [0, 1, 2, 3, 4, 5] := by decide +kernel

/-! ## The model's kappas -/

theorem map_const_range {α : Type} (n : ℕ) (a : α) : (List.range n).map (fun _ => a) = List.replicate n a := by
  rw [List.map_const', List.length_range]

theorem kappas_pushT (g : ℕ → BitVec 64) (rows : ℕ → ℕ) (fl : ℕ → X86.Pilot.LayoutOf.FlushM) (t : ℕ) :
    (X86.Pilot.LayoutOf.pushT g rows fl t).map (·.kappa) =
      List.replicate (X86.Pilot.LayoutOf.flN.getD t 0) (BitVec.ofNat 64 (X86.Pilot.LayoutOf.tau rows t)) := by
  simp only [X86.Pilot.LayoutOf.pushT, List.map_map]
  exact map_const_range _ _

theorem kappas_pullT (g : ℕ → BitVec 64) (rows : ℕ → ℕ) (fl : ℕ → X86.Pilot.LayoutOf.FlushM) (t : ℕ) :
    (X86.Pilot.LayoutOf.pullT g rows fl t).map (·.kappa) =
      List.replicate (X86.Pilot.LayoutOf.flN.getD t 0) (BitVec.ofNat 64 (X86.Pilot.LayoutOf.tau rows t)) := by
  simp only [X86.Pilot.LayoutOf.pullT, List.map_map]
  exact map_const_range _ _

theorem kappas_countT (g : ℕ → BitVec 64) (rows : ℕ → ℕ) (t : ℕ) :
    (X86.Pilot.LayoutOf.countT g rows t).map (·.kappa) =
      List.replicate (X86.Pilot.LayoutOf.ccEnd.getD t 0 - X86.Pilot.LayoutOf.ccStart.getD t 0)
        (BitVec.ofNat 64 (X86.Pilot.LayoutOf.tau rows t)) := by
  simp only [X86.Pilot.LayoutOf.countT, List.map_map]
  exact map_const_range _ _

theorem flN_eq : X86.Pilot.LayoutOf.flN = flushN := rfl

theorem ccN_eq (t : ℕ) :
    X86.Pilot.LayoutOf.ccEnd.getD t 0 - X86.Pilot.LayoutOf.ccStart.getD t 0 = countN.getD t 0 := by
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | _ + 6 => rfl

/-- **The push side's kappas** (`layout_of`'s `push`): the framework's `0`, `log_memory`, `kbc`, then each table's. -/
theorem kappas_push {hV : X86.XHostV} (d : DataMem) (kb : ℕ) (sm : Sm) :
    (pushL d (BitVec.ofNat 64 kb) sm).map (·.kappa) =
      (sideNs [0, sm.lm, kb] flushN (tauL sm)).map (BitVec.ofNat 64) := by
  simp only [pushL, X86.Pilot.LayoutOf.pushM, List.map_append, List.map_flatMap, kappas_pushT, sideNs, flN_eq]
  simp only [List.map_replicate]
  rfl

theorem kappas_pull {hV : X86.XHostV} (d : DataMem) (kb : ℕ) (sm : Sm) :
    (pullL d (BitVec.ofNat 64 kb) sm).map (·.kappa) =
      (sideNs [0, sm.lm, kb] flushN (tauL sm)).map (BitVec.ofNat 64) := by
  simp only [pullL, X86.Pilot.LayoutOf.pullM, List.map_append, List.map_flatMap, kappas_pullT, sideNs, flN_eq]
  simp only [List.map_replicate]
  rfl

theorem kappas_count {hV : X86.XHostV} (d : DataMem) (kb : ℕ) (sm : Sm) :
    (countL d (BitVec.ofNat 64 kb) sm).map (·.kappa) = (sideNs [] countN (tauL sm)).map (BitVec.ofNat 64) := by
  simp only [X86.Pilot.NewCall0CModel.countL, X86.Pilot.LayoutOf.countM, List.map_flatMap, kappas_countT, sideNs,
    List.nil_append, ccN_eq]
  simp only [List.map_replicate]
  rfl

/-! ## `formal/`'s block sizes -/

theorem logRows_side {α : Type} (f : Table → List α) (n : List ℕ) (hn : tables.map (fun t => (f t).length) = n)
    (hs rows : List ℕ) (hl : hs.length = 6) (hr : rows.length = 6) (blk : Table → ℕ → ℕ → α → BusBlock)
    (hblk : ∀ t h r a, (blk t h r a).logRows = h) :
    ((List.zip tables (List.zip hs rows)).flatMap fun p => (f p.1).map (blk p.1 p.2.1 p.2.2)).map (·.logRows) =
      (List.range 6).flatMap fun t => List.replicate (n.getD t 0) (hs.getD t 0) := by
  match hs, rows, hl, hr with
  | [h0, h1, h2, h3, h4, h5], [r0, r1, r2, r3, r4, r5], _, _ =>
    obtain ⟨t0, t1, t2, t3, t4, t5, ht⟩ : ∃ t0 t1 t2 t3 t4 t5, tables = [t0, t1, t2, t3, t4, t5] :=
      ⟨_, _, _, _, _, _, rfl⟩
    rw [ht] at hn ⊢
    subst hn
    simp [List.map_map, Function.comp_def, hblk, List.range_succ, List.map_const']

/-- **What `build_layout` returning gives of the bus blocks**: `busBlocks` at the heights and the row counts. -/
theorem buildLayout_blocks {bytecode : List K} {lm : ℕ} {rows : List ℕ} {L : LeanVM.Protocol.Verifier.Layout}
    (h : buildLayout bytecode lm rows = some L) :
    L.push = (busBlocks L.tableLogHeights rows).1 ∧ L.pull = (busBlocks L.tableLogHeights rows).2.1 ∧
      L.count = (busBlocks L.tableLogHeights rows).2.2 := by
  unfold buildLayout at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · obtain rfl := Option.some.inj h
      exact ⟨rfl, rfl, rfl⟩
    · exact absurd h (by simp)

/-! ## Depths -/

theorem sum_pow_le (ns : List ℕ) (h : ∀ n ∈ ns, n ≤ 30) : (ns.map (2 ^ ·)).sum ≤ ns.length * 2 ^ 30 := by
  induction ns with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 : 2 ^ a ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (h a (by simp))
    have h2 := ih fun n hn => h n (by simp [hn])
    rw [Nat.succ_mul]
    omega

/-- **A side's depth in the model**: `log2_ceil` of `stack_offsets`' total over its kappas, `formal/`'s
`stack_offsets` depth over the same sizes, each at most `30` and fewer than `2^30` of them. -/
theorem side_depth (ns : List ℕ) (bs : List BlockM) (hk : bs.map (·.kappa) = ns.map (BitVec.ofNat 64))
    (h30 : ∀ n ∈ ns, n ≤ 30) (hlen : ns.length ≤ 2 ^ 30) :
    (X86.Pilot.Mso.log2Ceil (sideL bs).tot).toNat = (stackOffsets ns).2 := by
  have hs := sum_pow_le ns h30
  have hs' : (ns.map (2 ^ ·)).sum < 2 ^ 64 := by
    have : ns.length * 2 ^ 30 ≤ 2 ^ 30 * 2 ^ 30 := Nat.mul_le_mul_right _ hlen
    omega
  unfold sideL X86.Pilot.LayoutOf.offsets
  rw [hk, log2Ceil_mso, stackOffsets_tot, stackOffsets_total]
  unfold wtS
  rw [sum_range_getD (fun x => 2 ^ (x.toNat % 64)), List.map_map]
  have e : (ns.map ((fun x : BitVec 64 => 2 ^ (x.toNat % 64)) ∘ BitVec.ofNat 64)) = ns.map (2 ^ ·) := by
    refine List.map_congr_left fun k hk' => ?_
    have := h30 k hk'
    simp only [Function.comp_apply, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  rw [e, Nat.mod_eq_of_lt hs']

theorem busLayout_depth (fw : List ℕ) (bs : List BusBlock) :
    (busLayout fw bs).depth = (stackOffsets (fw ++ bs.map (·.logRows))).2 := rfl

theorem sideNs_le {fw n : List ℕ} {τ : ℕ → ℕ} (hfw : ∀ x ∈ fw, x ≤ 30) (hτ : ∀ t < 6, τ t ≤ 30) :
    ∀ x ∈ sideNs fw n τ, x ≤ 30 := by
  intro x hx
  simp only [sideNs, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_replicate] at hx
  rcases hx with hx | ⟨t, ht, -, rfl⟩
  · exact hfw x hx
  · exact hτ t ht

theorem sideNs_congr (fw n : List ℕ) {τ τ' : ℕ → ℕ} (h : ∀ t < 6, τ t = τ' t) :
    sideNs fw n τ = sideNs fw n τ' := by
  unfold sideNs
  congr 1
  exact List.flatMap_congr fun t ht => by rw [h t (List.mem_range.mp ht)]

theorem sideNs_length (fw n : List ℕ) (τ : ℕ → ℕ) :
    (sideNs fw n τ).length = fw.length + ((List.range 6).map (n.getD · 0)).sum := by
  simp [sideNs, List.length_flatMap]

/-- What `build_layout` at the model's sizes gives the caps: the heights are the model's `taus`, all at most `30`,
`log_memory` and `log_bytecode` the model's, and the three sides' block sizes. -/
structure CapsL (kb : ℕ) (sm : Sm) (L : LeanVM.Protocol.Verifier.Layout) : Prop where
  taus : (List.range 6).map (tauL sm) = L.tableLogHeights
  tau : ∀ t < 6, tauL sm t = L.tableLogHeights.getD t 0
  tau30 : ∀ t < 6, tauL sm t ≤ 30
  lm : L.logMemory = sm.lm
  lb : L.logBytecode = kb
  lm30 : sm.lm ≤ 30
  kb30 : kb ≤ 30
  push : L.push.map (·.logRows) = (sideNs [] flushN (tauL sm))
  pull : L.pull.map (·.logRows) = (sideNs [] flushN (tauL sm))
  count : L.count.map (·.logRows) = (sideNs [] countN (tauL sm))

theorem capsL_of {bytecode : List K} {kb : ℕ} {sm : Sm} {L : LeanVM.Protocol.Verifier.Layout}
    (hkb : log2Strict bytecode.length = some (kb + 4)) (hL : buildLayout bytecode sm.lm sm.rows = some L) :
    CapsL kb sm L := by
  obtain ⟨-, -, htaus, hlm, hlb⟩ := layoutOf_pin hkb hL
  obtain ⟨r0, r1, r2, r3, r4, r5, hrs, hr, -, hlm30, hkb30, -, -, hh, -⟩ := buildLayout_some hkb hL
  have htau : ∀ t < 6, tauL sm t = L.tableLogHeights.getD t 0 := by
    intro t ht
    rw [← htaus]
    simp [X86.Model.LeanVmCore.Layout.layoutOf, ht, tauL]
  have h30 : ∀ r ∈ [r0, r1, r2, r3, r4, r5], log2Ceil r ≤ 30 := fun r h => log2Ceil_le (hr r (hrs ▸ h))
  have htau30 : ∀ t < 6, tauL sm t ≤ 30 := by
    intro t ht
    rw [htau t ht, hh]
    have := h30 r0 (by simp); have := h30 r1 (by simp); have := h30 r2 (by simp)
    have := h30 r3 (by simp); have := h30 r4 (by simp); have := h30 r5 (by simp)
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp <;> omega
  obtain ⟨hpu, hpl, hco⟩ := buildLayout_blocks hL
  have hlen : L.tableLogHeights.length = 6 := by rw [hh]; rfl
  have hrl : sm.rows.length = 6 := by rw [hrs]; rfl
  refine ⟨htaus, htau, htau30, hlm, hlb, hlm30, hkb30, ?_, ?_, ?_⟩
  · rw [hpu, sideNs_congr [] flushN htau]
    exact logRows_side _ flushN pushLens _ _ hlen hrl (fun t h n c => ⟨h, n, c, t.opcode⟩) fun _ _ _ _ => rfl
  · rw [hpl, sideNs_congr [] flushN htau]
    exact logRows_side _ flushN pullLens _ _ hlen hrl (fun t h n c => ⟨h, n, c, t.opcode⟩) fun _ _ _ _ => rfl
  · rw [hco, sideNs_congr [] countN htau]
    exact logRows_side _ countN countLens _ _ hlen hrl (fun t h n l => ⟨h, n, [Form.col l], t.opcode⟩)
      fun _ _ _ _ => rfl

section
variable {hV : X86.XHostV} {bytecode : List K} {kb : ℕ} {sm : Sm} {L : LeanVM.Protocol.Verifier.Layout}

theorem fw_side (C : CapsL kb sm L) (bs : List BusBlock) (n : List ℕ)
    (h : bs.map (·.logRows) = sideNs [] n (tauL sm)) :
    [0, L.logMemory, L.logBytecode] ++ bs.map (·.logRows) = sideNs [0, sm.lm, kb] n (tauL sm) := by
  rw [h, C.lm, C.lb]
  rfl

theorem sideNs_bnd (C : CapsL kb sm L) (fw n : List ℕ) (hfw : ∀ x ∈ fw, x ≤ 30) (hl : fw.length ≤ 3)
    (hn : ((List.range 6).map (n.getD · 0)).sum ≤ 51) :
    (∀ x ∈ sideNs fw n (tauL sm), x ≤ 30) ∧ (sideNs fw n (tauL sm)).length ≤ 2 ^ 30 := by
  refine ⟨sideNs_le hfw C.tau30, ?_⟩
  rw [sideNs_length]
  omega

/-- **The sides' depths**: the model's `leaf::layout` `mu`s are `formal/`'s `busLayout` depths, at a layout
`build_layout` returns at the model's sizes. -/
theorem caps_depths (hkb : log2Strict bytecode.length = some (kb + 4))
    (hL : buildLayout bytecode sm.lm sm.rows = some L) (d : DataMem) :
    (X86.Pilot.Mso.log2Ceil (sideL (pushL d (BitVec.ofNat 64 kb) sm)).tot).toNat =
        (busLayout [0, L.logMemory, L.logBytecode] L.push).depth ∧
      (X86.Pilot.Mso.log2Ceil (sideL (pullL d (BitVec.ofNat 64 kb) sm)).tot).toNat =
        (busLayout [0, L.logMemory, L.logBytecode] L.pull).depth ∧
      (X86.Pilot.Mso.log2Ceil (sideL (countL d (BitVec.ofNat 64 kb) sm)).tot).toNat =
        (busLayout [] L.count).depth := by
  have C := capsL_of hkb hL
  have hfw : ∀ x ∈ [0, sm.lm, kb], x ≤ 30 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    have := C.lm30; have := C.kb30
    omega
  have bP := sideNs_bnd C [0, sm.lm, kb] flushN hfw (by simp) (by decide)
  have bC := sideNs_bnd C [] countN (by simp) (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [busLayout_depth, fw_side C _ _ C.push]
    exact side_depth _ _ (kappas_push d kb sm) bP.1 bP.2
  · rw [busLayout_depth, fw_side C _ _ C.pull]
    exact side_depth _ _ (kappas_pull d kb sm) bP.1 bP.2
  · rw [busLayout_depth, List.nil_append, C.count]
    exact side_depth _ _ (kappas_count d kb sm) bC.1 bC.2

/-- **C9: `gen_verify`'s `mu` test is `fitsGuestCaps`' negated**, at a layout `build_layout` returns at the model's
sizes. -/
theorem capsX_eq (hkb : log2Strict bytecode.length = some (kb + 4))
    (hL : buildLayout bytecode sm.lm sm.rows = some L) (d : DataMem) :
    ((sidesL d (BitVec.ofNat 64 kb) sm).any fun bs => decide (40 < (X86.Pilot.Mso.log2Ceil (sideL bs).tot).toNat)) =
      !([busLayout [0, L.logMemory, L.logBytecode] L.push, busLayout [0, L.logMemory, L.logBytecode] L.pull,
        busLayout [] L.count].all fun b => decide (b.depth ≤ muCap)) := by
  obtain ⟨h1, h2, h3⟩ := caps_depths (hV := hV) hkb hL d
  have e : ∀ a : ℕ, (!decide (a ≤ muCap)) = decide (40 < a) := fun a => by
    have hm : muCap = 40 := rfl
    by_cases h : a ≤ 40
    · rw [decide_eq_true (hm ▸ h : a ≤ muCap), decide_eq_false (by omega)]
      rfl
    · rw [decide_eq_false (hm ▸ h : ¬a ≤ muCap), decide_eq_true (by omega)]
      rfl
  simp only [sidesL, List.any_cons, List.any_nil, List.all_cons, List.all_nil, h1, h2, h3, Bool.or_false,
    Bool.and_true, Bool.not_and]
  rw [e, e, e]


/-- `capsX_eq` read the other way: `fitsGuestCaps`' depth test is the model's refusal negated. -/
theorem capsAll_eq (hkb : log2Strict bytecode.length = some (kb + 4))
    (hL : buildLayout bytecode sm.lm sm.rows = some L) (d : DataMem) :
    ([busLayout [0, L.logMemory, L.logBytecode] L.push, busLayout [0, L.logMemory, L.logBytecode] L.pull,
        busLayout [] L.count].all fun b => decide (b.depth ≤ muCap)) =
      !((sidesL d (BitVec.ofNat 64 kb) sm).any fun bs =>
        decide (40 < (X86.Pilot.Mso.log2Ceil (sideL bs).tot).toNat)) := by
  rw [capsX_eq (hV := hV) hkb hL d, Bool.not_not]

end

end X86Bridge.Pin

end
