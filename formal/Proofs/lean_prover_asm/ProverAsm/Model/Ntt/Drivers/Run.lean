module

public import ProverAsm.Model.Ntt.Drivers.View

/-!
# `run_layers` on a sub-block

`AdditiveNttF64::run_layers(buf, src, log_d, num_ntts, first_layer, outer_log, sub_idx, live)`
(`crates/prover/pcs/src/ntt/layers.rs`) runs the layers `first_layer, …, log_d - 1` of a domain of
`2^log_d` rows on its sub-block `sub_idx` of `2^outer_log`, in a buffer of its own: a block of layer
`L` in the buffer, `b`, is block `sub_idx·2^(L-outer_log) + b` of the domain, whose twiddle it takes.
The sweeps are the fused ones of `run_layers` on the whole domain (`radixLayers`, `fusedPass`). With
`src`, the first sweep reads `src` and writes `buf`. With `live`, a sweep runs only the blocks of its
first layer that hold a row of `live` (`for_each_block`), and the others keep what `buf` held.

`runLayersSub_view`: on a group of the domain (`view`), `run_layers` is the domain's layers on the
group. `runLayersSub_live`: with `live`, the rows of `live` come out as without it.

The twiddles a call reads are `AdditiveNttF64::twiddle`'s of the table's own domain, `2^D` rows; the
`log_d` of a call sets only its geometry, so a gathered pass's group is the domain `2^(layer+g)`
rows of a call while the table's domain is `2^D`.
-/

@[expose] public section

namespace ProverAsm.Model.Ntt

open LeanVM.Parameters LeanVM.Prover

/-- One sweep of `run_layers` from layer `layer`, on sub-block `sub` of `2^outer` of a domain of
`2^logD` rows: radix 8, radix 4 or a lone layer, as `radixLayers` says, block `b` of the buffer with
the domain's block `sub·2^(layer-outer) + b`'s twiddles. -/
def sweep (t : AdditiveNtt) (logD outer sub layer : Nat) (f : Buf) : Buf :=
  let c := layer - outer
  let gl := fun b ↦ sub * 2 ^ c + b
  let radix := radixLayers (logD - layer)
  if radix = 3 then
    fusedPass 3 radix8Schedule (fun b ↦ (t.radix8 layer (gl b)).toArray) (logD - outer) c f
  else if radix = 2 then
    fusedPass 2 radix4Schedule
      (fun b ↦ #[t.twiddle layer (gl b), t.twiddle (layer + 1) (2 * gl b),
        t.twiddle (layer + 1) (2 * gl b + 1)])
      (logD - outer) c f
  else layerPass (fun b ↦ t.twiddle layer (gl b)) (logD - outer) c f

/-- `for_each_block`'s choice: whether row `p`'s block of `2^k` rows holds a row of `live` (every
block, with no `live`). `live` is sorted, so `chunk_by` visits each such block once. -/
def liveBlock (live : Option (List Nat)) (k p : Nat) : Bool :=
  match live with
  | none => true
  | some rows => rows.any fun q ↦ q / 2 ^ k == p / 2 ^ k

/-- A sweep's buffer with `live`: the swept rows in the blocks of `2^k` rows `live` touches, the
buffer's rows `old` elsewhere. -/
def liveMask (live : Option (List Nat)) (k : Nat) (swept old : Buf) : Buf :=
  fun p l ↦ if liveBlock live k p then swept p l else old p l

theorem liveMask_none (k : Nat) (swept old : Buf) : liveMask none k swept old = swept := rfl

/-- `run_layers`' loop from layer `layer`, `fuel` sweeps at most: `inp` is what the next sweep reads
and `old` what the buffer holds where it skips a block. -/
def runLayersLoop (t : AdditiveNtt) (logD outer sub : Nat) (live : Option (List Nat)) :
    Nat → Nat → Buf → Buf → Buf
  | 0, _, inp, _ => inp
  | fuel + 1, layer, inp, old =>
    if layer < logD then
      let out := liveMask live (logD - layer) (sweep t logD outer sub layer inp) old
      runLayersLoop t logD outer sub live fuel (layer + radixLayers (logD - layer)) out out
    else inp

/-- `run_layers(buf, src, log_d, _, first_layer, outer_log, sub_idx, live)`: the buffer after it.
With `src` and no layer to run, the buffer is a copy of `src`. -/
def runLayersSub (t : AdditiveNtt) (buf : Buf) (src : Option Buf) (logD first outer sub : Nat)
    (live : Option (List Nat)) : Buf :=
  runLayersLoop t logD outer sub live (logD - first) first (src.getD buf) buf

/-! ## A sweep is the layers it fuses -/

theorem layers_one (tw : Nat → Nat → K) (N L : Nat) (f : Buf) :
    layers tw N L 1 f = layerPass (tw L) N L f := rfl

theorem layers_two (tw : Nat → Nat → K) (N L : Nat) (f : Buf) :
    layers tw N L 2 f = layerPass (tw (L + 1)) N (L + 1) (layerPass (tw L) N L f) := rfl

theorem layers_three (tw : Nat → Nat → K) (N L : Nat) (f : Buf) :
    layers tw N L 3 f =
      layerPass (tw (L + 2)) N (L + 2) (layerPass (tw (L + 1)) N (L + 1) (layerPass (tw L) N L f)) := rfl

theorem radixLayers_pos (left : Nat) (h : 0 < left) : 0 < radixLayers left := by
  unfold radixLayers; split <;> omega

theorem radixLayers_le (left : Nat) : radixLayers left ≤ left := by
  unfold radixLayers; split <;> omega

theorem radixLayers_le_three (left : Nat) : radixLayers left ≤ 3 := by
  unfold radixLayers; split <;> omega

/-- **A sweep is the layers it fuses**, with the sub-block's twiddles. -/
theorem sweep_eq (dim logD outer sub layer : Nat) (hdim : logD ≤ dim) (ho : outer ≤ layer)
    (hl : layer < logD) (f : Buf) :
    sweep (AdditiveNtt.standard dim) logD outer sub layer f =
      layers (groupTw (AdditiveNtt.standard dim).twiddle outer sub) (logD - outer) (layer - outer)
        (radixLayers (logD - layer)) f := by
  have hr1 := radixLayers_pos (logD - layer) (by omega)
  have hr2 := radixLayers_le (logD - layer)
  have hr3 := radixLayers_le_three (logD - layer)
  unfold sweep
  dsimp only
  obtain ⟨c, rfl⟩ : ∃ c, layer = outer + c := ⟨layer - outer, by omega⟩
  rw [show outer + c - outer = c by omega]
  split_ifs with h3 h2
  · rw [h3, layers_three, ← fused8_eq _ _ _ (by omega)]
    congr 1
    funext b
    rw [radix8_eq dim (outer + c) _ (by omega)]
    simp only [groupTw]
    ring_nf
  · rw [h2, layers_two, ← fused4_eq _ _ _ (by omega)]
    congr 1
    funext b
    simp only [groupTw]
    ring_nf
  · rw [show radixLayers (logD - (outer + c)) = 1 by omega, layers_one]
    rfl

/-! ## `run_layers` is the layers -/

/-- **Without `live`, `run_layers`' loop is the layers**, with the sub-block's twiddles. -/
theorem runLayersLoop_none (dim logD outer sub : Nat) (hdim : logD ≤ dim) :
    ∀ (fuel layer : Nat) (inp old : Buf), outer ≤ layer → logD - layer ≤ fuel →
      runLayersLoop (AdditiveNtt.standard dim) logD outer sub none fuel layer inp old =
        layers (groupTw (AdditiveNtt.standard dim).twiddle outer sub) (logD - outer) (layer - outer)
          (logD - layer) inp
  | 0, layer, inp, old, _, h => by rw [runLayersLoop, show logD - layer = 0 by omega, layers]
  | fuel + 1, layer, inp, old, ho, h => by
    rw [runLayersLoop]
    split_ifs with hl
    · have hr := radixLayers_pos (logD - layer) (by omega)
      have hr' := radixLayers_le (logD - layer)
      rw [liveMask_none, runLayersLoop_none dim logD outer sub hdim fuel _ _ _ (by omega) (by omega),
        sweep_eq dim logD outer sub layer hdim ho hl]
      generalize radixLayers (logD - layer) = a at hr hr' ⊢
      rw [show layer + a - outer = layer - outer + a by omega, ← layers_add,
        show a + (logD - (layer + a)) = logD - layer by omega]
    · rw [show logD - layer = 0 by omega, layers]

/-- **`run_layers` on a group of a domain is the domain's layers on the group**, with the twiddles of a
table of `standard(dim)` (`dim` at least the domain's `D`): a sub-block (`s = 0`) or a gathered group (rows
`2^s` apart), its input the group of `f` in the buffer's `2^(logD-outer)` rows. -/
theorem runLayersSub_viewIn (dim D logD first outer sub s : Nat) (r σ : Nat → Nat) (hr : ∀ j, r j < 2 ^ s)
    (hD : logD + s = D) (hdim : D ≤ dim) (ho : outer ≤ first) (hf : first ≤ logD) (buf : Buf)
    (src : Option Buf) (f : Buf)
    (hin : ∀ i < 2 ^ (logD - outer), ∀ j, src.getD buf i j = view D outer s sub r σ f i j) :
    ∀ i < 2 ^ (logD - outer), ∀ j, runLayersSub (AdditiveNtt.standard dim) buf src logD first outer sub none i j =
      view D outer s sub r σ (layers (AdditiveNtt.standard dim).twiddle D first (logD - first) f) i j := by
  intro i hi j
  rw [runLayersSub, runLayersLoop_none dim logD outer sub (by omega) _ _ _ _ ho le_rfl,
    layers_congr_lt _ _ _ _ (by omega) _ (view D outer s sub r σ f) hin i hi j,
    show logD - outer = D - outer - s by omega,
    view_layers _ D outer s sub r σ hr _ _ f (by omega), show outer + (first - outer) = first by omega]

/-- **`run_layers` on a group of the domain is the domain's layers on the group**: a sub-block
(`s = 0`) or a gathered group (rows `2^s` apart), its input the group of `f` in the buffer's
`2^(logD-outer)` rows. -/
theorem runLayersSub_view (D logD first outer sub s : Nat) (r σ : Nat → Nat) (hr : ∀ j, r j < 2 ^ s)
    (hD : logD + s = D) (ho : outer ≤ first) (hf : first ≤ logD) (buf : Buf) (src : Option Buf)
    (f : Buf) (hin : ∀ i < 2 ^ (logD - outer), ∀ j, src.getD buf i j = view D outer s sub r σ f i j) :
    ∀ i < 2 ^ (logD - outer), ∀ j, runLayersSub (AdditiveNtt.standard D) buf src logD first outer sub none i j =
      view D outer s sub r σ (layers (AdditiveNtt.standard D).twiddle D first (logD - first) f) i j :=
  runLayersSub_viewIn D D logD first outer sub s r σ hr hD le_rfl ho hf buf src f hin

/-! ## `live` -/

theorem liveBlock_mono {live : Option (List Nat)} {k a p : Nat} (h : liveBlock live k p = true) :
    liveBlock live (k + a) p = true := by
  cases live with
  | none => rfl
  | some rows =>
    simp only [liveBlock, List.any_eq_true, beq_iff_eq] at *
    obtain ⟨q, hq, hb⟩ := h
    exact ⟨q, hq, SameBlock.mono (k := k) (a := a) (p := p) (q := q) hb⟩

theorem liveBlock_of_sameBlock {live : Option (List Nat)} {k p q : Nat} (hq : SameBlock k p q)
    (h : liveBlock live k p = true) : liveBlock live k q = true := by
  cases live with
  | none => rfl
  | some rows =>
    simp only [liveBlock, List.any_eq_true, beq_iff_eq] at *
    obtain ⟨x, hx, hb⟩ := h
    exact ⟨x, hx, hb.trans hq.symm⟩

/-- A sweep at row `p` reads only `p`'s block of its first layer. -/
theorem sweep_congr (dim logD outer sub layer : Nat) (hdim : logD ≤ dim) (ho : outer ≤ layer)
    (hl : layer < logD) (f g : Buf) (p l : Nat)
    (h : ∀ q, SameBlock (logD - layer) p q → f q l = g q l) :
    sweep (AdditiveNtt.standard dim) logD outer sub layer f p l =
      sweep (AdditiveNtt.standard dim) logD outer sub layer g p l := by
  rw [sweep_eq dim logD outer sub layer hdim ho hl, sweep_eq dim logD outer sub layer hdim ho hl]
  refine layers_congr _ _ _ _ f g p l ?_ fun q hq ↦ h q ?_
  · have := radixLayers_le (logD - layer); omega
  · rwa [show logD - outer - (layer - outer) = logD - layer by omega] at hq

/-- **With `live`, the rows of `live` come out as without it**: from inputs that agree on the blocks
holding a row of `live`. -/
theorem runLayersLoop_live (dim logD outer sub : Nat) (hdim : logD ≤ dim) (rows : List Nat) :
    ∀ (fuel layer : Nat) (inp old inp' old' : Buf), outer ≤ layer →
      (∀ q l, liveBlock (some rows) (logD - layer) q = true → inp q l = inp' q l) →
      ∀ p ∈ rows, ∀ l,
        runLayersLoop (AdditiveNtt.standard dim) logD outer sub (some rows) fuel layer inp old p l =
          runLayersLoop (AdditiveNtt.standard dim) logD outer sub none fuel layer inp' old' p l
  | 0, layer, inp, old, inp', old', _, h, p, hp, l => by
    simp only [runLayersLoop]
    exact h p l (by simp only [liveBlock, List.any_eq_true, beq_iff_eq]; exact ⟨p, hp, rfl⟩)
  | fuel + 1, layer, inp, old, inp', old', ho, h, p, hp, l => by
    simp only [runLayersLoop]
    split_ifs with hl
    · refine runLayersLoop_live dim logD outer sub hdim rows fuel _ _ _ _ _ (by omega)
        (fun q l' hq ↦ ?_) p hp l
      have hr := radixLayers_le (logD - layer)
      have hq' : liveBlock (some rows) (logD - layer) q = true := by
        have := liveBlock_mono (a := radixLayers (logD - layer)) hq
        rwa [show logD - (layer + radixLayers (logD - layer)) + radixLayers (logD - layer) =
          logD - layer by omega] at this
      simp only [liveMask, hq', ↓reduceIte]
      exact sweep_congr dim logD outer sub layer hdim ho hl _ _ q l' fun q' hq'' ↦
        h q' l' (liveBlock_of_sameBlock hq'' hq')
    · exact h p l (by simp only [liveBlock, List.any_eq_true, beq_iff_eq]; exact ⟨p, hp, by simp⟩)

/-- **`run_layers` with `live` on a group of the domain**, with the twiddles of a table of `standard(dim)`
(`dim` at least the domain's `D`): the rows of `live` are the domain's layers on the group, whatever `buf`
held where `src` is read. -/
theorem runLayersSub_liveIn (dim D logD first outer sub s : Nat) (r σ : Nat → Nat) (hr : ∀ j, r j < 2 ^ s)
    (hD : logD + s = D) (hdim : D ≤ dim) (ho : outer ≤ first) (hf : first ≤ logD) (buf : Buf)
    (src : Option Buf) (f : Buf) (rows : List Nat) (hin : ∀ q l, liveBlock (some rows) (logD - first) q = true →
      src.getD buf q l = view D outer s sub r σ f q l) :
    ∀ p ∈ rows, ∀ l, runLayersSub (AdditiveNtt.standard dim) buf src logD first outer sub (some rows) p l =
      view D outer s sub r σ (layers (AdditiveNtt.standard dim).twiddle D first (logD - first) f) p l := by
  intro p hp l
  rw [runLayersSub, runLayersLoop_live dim logD outer sub (by omega) rows _ _ _ _
    (view D outer s sub r σ f) buf ho hin p hp l, runLayersLoop_none dim logD outer sub (by omega) _ _ _ _ ho
    le_rfl, show logD - outer = D - outer - s by omega, view_layers _ D outer s sub r σ hr _ _ f (by omega),
    show outer + (first - outer) = first by omega]

/-- **`run_layers` with `live` on a group of the domain**: the rows of `live` are the domain's
layers on the group, whatever `buf` held where `src` is read. -/
theorem runLayersSub_live (D logD first outer sub s : Nat) (r σ : Nat → Nat) (hr : ∀ j, r j < 2 ^ s)
    (hD : logD + s = D) (ho : outer ≤ first) (hf : first ≤ logD) (buf : Buf) (src : Option Buf)
    (f : Buf) (rows : List Nat) (hin : ∀ q l, liveBlock (some rows) (logD - first) q = true →
      src.getD buf q l = view D outer s sub r σ f q l) :
    ∀ p ∈ rows, ∀ l, runLayersSub (AdditiveNtt.standard D) buf src logD first outer sub (some rows) p l =
      view D outer s sub r σ (layers (AdditiveNtt.standard D).twiddle D first (logD - first) f) p l :=
  runLayersSub_liveIn D D logD first outer sub s r σ hr hD le_rfl ho hf buf src f rows hin

end ProverAsm.Model.Ntt

end
