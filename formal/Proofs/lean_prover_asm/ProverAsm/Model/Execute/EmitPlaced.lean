module

public import ProverAsm.Model.Execute.EmitKeccak
public import ProverAsm.Model.Execute.PlaceFills
import Mathlib.Tactic.SplitIfs

/-!
# A placed write's fill limbs

`keccakPlaced`: the fill limbs of a placed `KECCAK` write (`KeccakPlaced`) hold. The statement's
step writes the cells `fp + out + k` with their bytes, the output's value spliced in at byte `2c`
(`exec_keccak_placed`); a write keeps the values the memory holds (`put_get`); the image holds the
written values (`PartFacts.readV`); so the statement's fills of the image's cells are those
`isa::place_value` computes from the cells' values before the step (`Bytes.placeFills_splice`).
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Prover

@[expose] public section

/-! ## The statement's writes -/

/-- **A write** sets its cell and keeps every value the memory holds. -/
theorem put_get {m m' : Exec.Mem} (hw : SpecMem.WF m) {c : Nat} {v : E} (h : m.put c v = .ok m') :
    SpecMem.WF m' ∧ m'.get c = some v ∧ ∀ x w, m.get x = some w → m'.get x = some w := by
  rw [Exec.Mem.put_eq] at h
  rcases hc : m.cellD c with _ | w | k <;> rw [hc] at h
  · cases h
    refine ⟨hw.ensure c |>.setCell_lit (by
        show (m.cellD c).cls? = none; rw [hc]; rfl) v, ?_, fun x w hx ↦ ?_⟩
    · simp only [Exec.Mem.get_setCell_lit, ↓reduceIte]
    · rw [Exec.Mem.get_setCell_lit]
      split_ifs with hxc
      · subst hxc; rw [SpecMem.get_eq, hc] at hx; cases hx
      · rw [Exec.Mem.get_ensure]; exact hx
  · dsimp only at h
    split_ifs at h with hwv
    cases h
    refine ⟨hw.ensure c, ?_, fun x w hx ↦ by rw [Exec.Mem.get_ensure]; exact hx⟩
    rw [Exec.Mem.get_ensure, SpecMem.get_eq, hc, hwv]
  · have hck : m.clsOf c = some k := Exec.Mem.clsOf_eq_some.2 hc
    dsimp only at h
    rcases hj : (m.vals[k]?).join with _ | w <;> simp only [hj] at h
    · cases h
      have hsv : ∀ i, ({ m.ensure c with vals := m.vals.set! k (some v) } : Exec.Mem).get i =
          ((m.ensure c).setVal k (some v)).get i := fun _ ↦ rfl
      refine ⟨(hw.ensure c).setVal k (some v), ?_, fun x w hx ↦ ?_⟩
      · simp only [hsv, Exec.Mem.setVal_get, Exec.Mem.clsOf_ensure, SpecMem.ensure_vals, hck,
          (hw.cls c k hck).1, and_self, ↓reduceIte]
      · rw [hsv, Exec.Mem.setVal_get]
        split_ifs with hx'
        · rw [Exec.Mem.clsOf_ensure] at hx'
          rw [Exec.Mem.get_of_clsOf hx'.1, hj] at hx; cases hx
        · rw [Exec.Mem.get_ensure]; exact hx
    · split_ifs at h with hwv
      cases h
      refine ⟨hw.ensure c, ?_, fun x w hx ↦ by rw [Exec.Mem.get_ensure]; exact hx⟩
      rw [Exec.Mem.get_ensure, Exec.Mem.get_of_clsOf hck, hj, hwv]

/-- Writes in turn set their cells and keep every value the memory holds. -/
theorem foldlM_put_get (f : Nat → E) :
    ∀ (l : List (Nat × Nat)) {m m' : Exec.Mem}, SpecMem.WF m →
      l.foldlM (fun m (p : Nat × Nat) ↦ m.put p.1 (f p.2)) m = .ok m' →
      (∀ p ∈ l, m'.get p.1 = some (f p.2)) ∧ ∀ x w, m.get x = some w → m'.get x = some w
  | [], m, m', _, h => by cases h; exact ⟨fun _ hp ↦ (by cases hp), fun _ _ hx ↦ hx⟩
  | p :: l, m, m', hw, h => by
    obtain ⟨a, k⟩ := p
    rw [List.foldlM_cons] at h
    simp only [bind, Except.bind] at h
    rcases hp : m.put a (f k) with e | m1 <;> rw [hp] at h
    · cases h
    obtain ⟨hw1, hg1, hk1⟩ := put_get hw hp
    obtain ⟨hl, hk⟩ := foldlM_put_get f l hw1 h
    refine ⟨fun p hp' ↦ ?_, fun x w hx ↦ hk x w (hk1 x w hx)⟩
    rcases List.mem_cons.1 hp' with rfl | hp'
    · exact hk _ _ hg1
    · exact hl p hp'

theorem get_foldl_ensure (cells : List Nat) (m : Exec.Mem) (x : Nat) :
    (cells.foldl Exec.Mem.ensure m).get x = m.get x := by
  induction cells generalizing m with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih]; rfl

/-- The bytes of a placed write: the low limbs of the cells `cells` of `mem`, the value `val`
spliced in at byte `o`. -/
def placedBytes' (mem : Exec.Mem) (cells : List Nat) (o : Nat) (val : List UInt8) : List UInt8 :=
  let bytes := cells.flatMap fun a ↦ K.toBytes ((mem.peek a).limb 0) ++ K.toBytes ((mem.peek a).limb 1)
  bytes.take o ++ val ++ bytes.drop (o + keccakValueBytes)

/-- **The statement's placed write**: a `KECCAK` with a placed write at byte `2c` that runs writes
cell `fp + out + k` with limbs `2k` and `2k + 1` of the cells' bytes, the output's value spliced
in, for each of its `placedCells c` cells. -/
theorem exec_keccak_placed {C : Exec.Ctx} {u v : Exec.St} {ins : Array Nat} {out : Nat}
    {flags : KeccakFlags} (hwf : SpecMem.WF u.mem) (h : Exec.runOp C u (.keccak ins out flags) = .ok v)
    {c : Fin 8} (hpl : flags.place = some c) :
    ∃ val : List UInt8, val.length = 20 ∧ ∀ k < placedCells c,
      v.mem.get (u.fp + (out + k)) = some (E.ofLimbs
        (K.ofLane (littleEndianLane (placedBytes' u.mem
          ((List.range (placedCells c)).map fun k ↦ u.fp + (out + k)) (2 * c.val) val) (2 * k)))
        (K.ofLane (littleEndianLane (placedBytes' u.mem
          ((List.range (placedCells c)).map fun k ↦ u.fp + (out + k)) (2 * c.val) val) (2 * k + 1)))
        0) := by
  simp only [Exec.runOp, bind, Except.bind] at h
  rcases h1 : ins.toList.mapM (Exec.cellAt u.fp) with e | cells <;> rw [h1] at h
  · cases h
  dsimp only at h
  rcases h2 : cells.mapM u.mem.read with e | words <;> rw [h2] at h
  · cases h
  dsimp only at h
  split at h
  · rename_i input _
    rcases h3 : Exec.cellAt u.fp out with e | b <;> rw [h3] at h
    · cases h
    dsimp only [Exec.St.withMem] at h
    simp only [hpl] at h
    rcases h4 : (List.range (placedCells c)).mapM (fun k ↦ Exec.cellAt u.fp (out + k)) with
      e | outs <;> rw [h4] at h
    · cases h
    have houts : outs = (List.range (placedCells c)).map fun k ↦ u.fp + (out + k) :=
      except_mapM_map (fun _ _ hb ↦ (cellAt_ok hb).1) h4
    subst houts
    dsimp only at h
    generalize hF : List.foldlM (m := Except Exec.Fault) _ u.mem _ = F at h
    rcases F with e | mf
    · cases h
    cases h
    have hmf := hF
    refine ⟨outputValue (keccakF1600 input), ?_, fun k hk ↦ ?_⟩
    · unfold outputValue keccakValueBytes
      simp [wordBytes]
    obtain ⟨hl, -⟩ := foldlM_put_get (fun k ↦ E.ofLimbs
      (K.ofLane (littleEndianLane (placedBytes' u.mem
        ((List.range (placedCells c)).map fun k ↦ u.fp + (out + k)) (2 * c.val)
        (outputValue (keccakF1600 input))) (2 * k)))
      (K.ofLane (littleEndianLane (placedBytes' u.mem
        ((List.range (placedCells c)).map fun k ↦ u.fp + (out + k)) (2 * c.val)
        (outputValue (keccakF1600 input))) (2 * k + 1))) 0) _ hwf hmf
    show (cells.foldl Exec.Mem.ensure mf).get _ = _
    rw [get_foldl_ensure]
    exact hl (u.fp + (out + k), k) (by simp [List.mem_zipIdx_iff_getElem?, hk])
  · cases h

/-! ## The fills -/

theorem range_flatMap_pair {α : Type} (F : Nat → α) :
    ∀ n, (List.range n).flatMap (fun k ↦ [F (2 * k), F (2 * k + 1)]) = (List.range (2 * n)).map F
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, range_flatMap_pair F n,
      show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ, List.range_succ]
    simp

theorem length_flatMap_pair : ∀ l : List (K × K),
    (l.flatMap fun (a, b) ↦ [a.lane, b.lane]).length = 2 * l.length
  | [] => rfl
  | _ :: l => by rw [List.flatMap_cons, List.length_append, length_flatMap_pair l]; simp; omega

/-- **A placed write's fill limbs** hold. -/
theorem keccakPlaced (hg : GInj) {T : Type} [GPowTable T] [LawfulGPowTable T] : KeccakPlaced T where
  placed {names C plan ks m r u v mo tail b8 cap out x flags ins y prog memIdx κ img st c} hsz hcode
      hC hor hrel hx hy hf hpl := by
    dsimp only
    have hfp : r.fp = u.fp := hrel.1.fp
    have hn : flags.written = placedCells c := by simp [KeccakFlagBits.written, hpl]
    obtain ⟨val, hval, hput⟩ := exec_keccak_placed hrel.1.mem.wf hx hpl
    -- the limbs before the write
    let prior : List (K × K) := ((List.range flags.written).map fun j ↦ r.fp + out + j).map
      fun a ↦ ((m.word a).c0, (m.word a).c1)
    let L := prior.flatMap fun (a, b) ↦ [a.lane, b.lane]
    have hL : L.length = 2 * placedCells c := by
      rw [show L.length = 2 * prior.length from length_flatMap_pair prior]
      simp [prior, hn]
    have hP : ((List.range (placedCells c)).map fun k ↦ u.fp + (out + k)).flatMap
        (fun a ↦ K.toBytes ((u.mem.peek a).limb 0) ++ K.toBytes ((u.mem.peek a).limb 1)) =
        Bytes.lanesBytes L := by
      simp only [L, prior, Bytes.lanesBytes, hn, List.flatMap_map, List.flatMap_assoc,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine List.flatMap_congr fun j _ ↦ ?_
      rw [(memFacts T).word hrel.1.mem, hfp, Nat.add_assoc]
      rfl
    have hB : placedBytes' u.mem ((List.range (placedCells c)).map fun k ↦ u.fp + (out + k))
        (2 * c.val) val = Bytes.splice L (2 * c.val) val := by
      unfold placedBytes' Bytes.splice
      rw [hP]; rfl
    -- the image holds the written cells
    have hout : outsIn memIdx img u.fp out flags = (List.range (placedCells c)).map fun k ↦
        E.ofLimbs (K.ofLane (littleEndianLane (Bytes.splice L (2 * c.val) val) (2 * k)))
          (K.ofLane (littleEndianLane (Bytes.splice L (2 * c.val) val) (2 * k + 1))) 0 := by
      unfold outsIn
      rw [hn]
      refine List.map_congr_left fun k hk ↦ ?_
      have hk := List.mem_range.1 hk
      obtain ⟨hlt, hres⟩ := keccak_outs hg hf hC hx k (by rw [hn]; exact hk)
      unfold readIn
      rw [hres, Option.map_some, Option.getD_some]
      obtain ⟨h', himg⟩ := hf.readV _ _ (hput k hk)
      rw [← hB, ← himg]
      congr 2
      omega
    have ho : 2 * c.val + 20 ≤ 8 * L.length := by
      rw [hL]; unfold placedCells placedCellsAt keccakValueBytes; have := c.isLt; omega
    have h := Bytes.placeFills_splice prior hval ho
    refine Eq.trans (congrArg (placeFills (2 * c.val)) ?_) h
    rw [hout, hL, ← range_flatMap_pair, List.flatMap_map]
    rfl

end

end ProverAsm.Model.Execute
