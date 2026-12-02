module

public import X86Bridge.PinChildHintsCaps
public import X86Bridge.WitXMem

/-!
# `gen_verify`, composed: C9 and C10, with C11 to C13 as statements

`NewCall0CModel.gv d kbc P sm` against `formal/`'s `fitsGuestCaps` and `childHints`, at the summary `sm` of a replay
whose sizes give the layout `L` the stream announces (`ann_of_rpl`):

- C10, the head of the hints: the stream zero-padded to `STREAM_CAP` (`streamV_vE`), `zc_tau_max` and `table_logs`
  (the model's `taus` are `L`'s heights, `CapsL.taus`; `count` by the image's `g_pow`, `hc`);
- C9, the caps (`capsX_eq`, and the stream's length);
- C11 to C13 as the statements `ColAgr`, `BlockAgr` (the two group orders' cells) and `MhAgr` (`merkle_hints` pushes
  `formal/`'s `merkleHints` onto any streams).

`gv_ret`: on a proof that fits the caps, `gv` returns streams that read as `pushStrm (childHints ..)`. `gv_acc`: where
`gv` returns, the proof fits the caps.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.FvEntry LeanVM.Guest.Prover
open X86Bridge.Hash (eOf)
open X86Bridge.BatchAD (vE)
open X86Bridge.Wit (strmE pushStrm pushFrom hPushE strmE_hPush)
open X86.Pilot.NewCall0CModel (CP Sm sidesL sideL tauL streamV grpOrd colMs blockMs ksL mh gv)
open X86.Pilot.NewCall0XModel (cnt nm)
open LeanVM.Node

/-! ## The statements of C11 to C13 -/

section
variable (hV : X86.XHostV)

/-- **C11's statement**: `col_group_order`'s cells are `formal/`'s `colGroupOrder`. -/
def ColAgr (d : DataMem) (kbc : BitVec 64) (sm : Sm) (L : LeanVM.Protocol.Verifier.Layout) : Prop :=
  (grpOrd d (colMs kbc (X86.Pilot.LayoutOf.placements (ksL kbc sm)))).map vE = colGroupOrder L

/-- **C12's statement**: `block_group_order`'s cells are `formal/`'s `blockGroupOrder`. -/
def BlockAgr (d : DataMem) (kbc : BitVec 64) (sm : Sm) (L : LeanVM.Protocol.Verifier.Layout) : Prop :=
  (grpOrd d (blockMs (sidesL d kbc sm))).map vE = blockGroupOrder L

end

/-- The queries `merkleHints` reads off the openings (`childQueries`). -/
def qsOf (O : List (List Opening)) : List (ℕ × List ℕ) :=
  O.map fun phase ↦ ((phase.head?.map (·.path.length)).getD 0, phase.map (·.leafIndex))

theorem childQueries_eq (c : Child) : childQueries c = qsOf c.proof.openings := rfl

/-- **C13's statement**: `merkle_hints` pushes `formal/`'s Merkle hints of the openings `O` onto any streams. -/
def MhAgr (P : CP) (O : List (List Opening)) : Prop :=
  ∀ hs, strmE (mh P hs) = pushFrom (strmE hs) (merkleHints true (qsOf O) O)

/-! ## C10: the stream, `zc_tau_max`, `table_logs` -/

/-- **The padded stream**: the stream's cells, then zeros up to `STREAM_CAP`. -/
theorem streamV_vE {z : X86.Pilot.RVKc.Strm} {S : List E} (hz : ZRel z S) (h : S.length ≤ streamCap) :
    (streamV z).map vE = S ++ List.replicate (streamCap - S.length) 0 := by
  have hc : streamCap = 8192 := rfl
  apply List.ext_getElem
  · simp [streamV, hc]
    omega
  · intro j h1 h2
    simp only [streamV, List.getElem_map, List.getElem_range]
    by_cases hj : j < S.length
    · rw [List.getElem_append_left hj, ite_eq_left (by rw [hz.len]; exact hj), Wit.vE_app]
      exact hz.el j hj
    · rw [List.getElem_append_right (by omega), List.getElem_replicate, ite_eq_right (by rw [hz.len]; exact hj),
        BatchAD.vE_zero]

theorem foldl_max_le (b : ℕ) : ∀ (l : List ℕ) (a : ℕ), a ≤ b → (∀ x ∈ l, x ≤ b) → l.foldl max a ≤ b
  | [], _, ha, _ => ha
  | x :: l, a, ha, hl => foldl_max_le b l (max a x) (by have := hl x (by simp); omega)
      fun y hy => hl y (by simp [hy])

section
variable {hV : X86.XHostV} {d : DataMem} (hc : ∀ n, n < 2 ^ 32 → vE (cnt d n) = count n)
  {kb : ℕ} {sm : Sm} {L : LeanVM.Protocol.Verifier.Layout}
include hc

omit hc in
theorem heights_le (C : CapsL kb sm L) : ∀ x ∈ L.tableLogHeights, x ≤ 30 := by
  rw [← C.taus]
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  exact C.tau30 t (List.mem_range.mp ht)

/-- **`zc_tau_max`**: `count` of the largest height. -/
theorem zc_vE (C : CapsL kb sm L) :
    [cnt d (((List.range 6).map (tauL sm)).foldl max 0)].map vE = [count (L.tableLogHeights.foldl max 0)] := by
  rw [C.taus, List.map_singleton, hc]
  have := foldl_max_le 30 L.tableLogHeights 0 (Nat.zero_le _) (heights_le C)
  omega

/-- **`table_logs`**: each height's `count`. -/
theorem logs_vE (C : CapsL kb sm L) :
    (((List.range 6).map (tauL sm)).map (cnt d)).map vE = L.tableLogHeights.map count := by
  rw [C.taus, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  have := heights_le C x hx
  exact (hc x (by omega) :)

end

/-! ## `gen_verify` -/

/-- `fitsGuestCaps` at the announced layout. -/
theorem fits_eq {bytecode : List K} {p : Proof} {L : LeanVM.Protocol.Verifier.Layout} {r : ℕ}
    (hann : announcedLayoutAndRate bytecode p.stream = some (L, r)) :
    fitsGuestCaps bytecode p = (decide (p.stream.length ≤ streamCap) &&
      [busLayout [0, L.logMemory, L.logBytecode] L.push, busLayout [0, L.logMemory, L.logBytecode] L.pull,
        busLayout [] L.count].all fun b => decide (b.depth ≤ muCap)) := by
  unfold fitsGuestCaps
  rw [hann]

/-- **`childHints`** at the announced layout: the five heads, then the queries. -/
theorem childHints_eq {bytecode : List K} {c : Child} {L : LeanVM.Protocol.Verifier.Layout} {r : ℕ}
    (hann : announcedLayoutAndRate bytecode c.proof.stream = some (L, r)) :
    childHints bytecode c = [("stream", c.proof.stream ++ List.replicate (streamCap - c.proof.stream.length) 0),
      ("zc_tau_max", [count (L.tableLogHeights.foldl max 0)]), ("table_logs", L.tableLogHeights.map count),
      ("col_group_order", colGroupOrder L), ("block_group_order", blockGroupOrder L)] ++
      merkleHints true (qsOf c.proof.openings) c.proof.openings := by
  unfold childHints
  rw [hann]
  rfl

section
variable {hV : X86.XHostV} {d : DataMem} (hc : ∀ n, n < 2 ^ 32 → vE (cnt d n) = count n)
  {kb : ℕ} {P : CP} {S : List E} {bytecode : List K} {sm : Sm} {L : LeanVM.Protocol.Verifier.Layout} {r : ℕ}

/-- **C9, the refusal**: where `gen_verify` returns, the proof fits the guest's caps. -/
theorem gv_acc (hz : ZRel P.z S) (hkb : log2Strict bytecode.length = some (kb + 4))
    (hL : buildLayout bytecode sm.lm sm.rows = some L) {p : Proof} (hp : p.stream = S)
    (hann : announcedLayoutAndRate bytecode p.stream = some (L, r))
    (hs : (gv d (BitVec.ofNat 64 kb) P sm).isSome) : fitsGuestCaps bytecode p = true := by
  unfold gv at hs
  split at hs
  · exact absurd hs (by simp)
  · rename_i hn
    rw [fits_eq hann, capsAll_eq (hV := hV) hkb hL d, hp]
    have h1 : ¬ 8192 < S.length := fun h => hn (Or.inl (by rw [hz.len]; exact h))
    have h2 := fun h => hn (Or.inr h)
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    exact ⟨by show S.length ≤ 8192; omega, Bool.eq_false_iff.mpr h2⟩

include hc

/-- **C9 and C10, with C11 to C13**: on a proof that fits the guest's caps, `gen_verify` returns streams that read as
`formal/`'s `childHints`. -/
theorem gv_ret (hz : ZRel P.z S) (hkb : log2Strict bytecode.length = some (kb + 4))
    (hL : buildLayout bytecode sm.lm sm.rows = some L) {c : Child} (hp : c.proof.stream = S)
    (hann : announcedLayoutAndRate bytecode c.proof.stream = some (L, r))
    (hfit : fitsGuestCaps bytecode c.proof = true)
    (hcol : ColAgr hV d (BitVec.ofNat 64 kb) sm L) (hblk : BlockAgr hV d (BitVec.ofNat 64 kb) sm L)
    (hmh : MhAgr P c.proof.openings) :
    ∃ hs, gv d (BitVec.ofNat 64 kb) P sm = some hs ∧ strmE hs = pushStrm (childHints bytecode c) := by
  have C := capsL_of hkb hL
  rw [fits_eq hann, capsAll_eq (hV := hV) hkb hL d, hp] at hfit
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hfit
  obtain ⟨hlen, hany⟩ := hfit
  have hcap : streamCap = 8192 := rfl
  unfold gv
  rw [ite_eq_right (by rw [hz.len, hany]; simp only [Bool.false_eq_true, or_false]; show ¬ 8192 < _; omega)]
  refine ⟨_, rfl, ?_⟩
  rw [hmh, childHints_eq hann, pushStrm, Wit.pushFrom_append]
  refine congrArg (fun x => pushFrom x _) ?_
  simp only [strmE_hPush, pushFrom, List.foldl_cons, List.foldl_nil]
  rw [streamV_vE hz hlen, zc_vE hc C, logs_vE hc C, hcol, hblk, hp]
  rfl

end

end X86Bridge.Pin

end
