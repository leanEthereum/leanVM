module

public import X86Bridge.WireBytes

/-!
# `AggregateProof::to_bytes` and `Proof::write_bytes`: the x86 encoding is `formal/`'s

`ToBytes`' contract (`formal/x86`, `X86.Pilot.ToBytesDefs`) returns `ToBytes.enc m`: the deferred point's count and
elements, then `proofBytes` of the stream and the phases read off `self` (`streamOf`, `phasesOf`, `pathAt`), where
`phaseBytes` and `proofBytes` transcribe `write_phase` and `Proof::write_bytes` over the structure in memory: a leaf
word a `BitVec 64`, a sibling its 32 bytes. Here:

* `phaseBytes_eq`: `phaseBytes` is `formal/`'s `phaseToBytes` of the paths as openings (`openingOf`: the words as `K`,
  the siblings as digests), for paths whose siblings are 32 bytes and reach the first path's height;
* `proofBytes_eq`: `proofBytes` is `Proof.toBytes`;
* `proof_enc_eq`: under `ToBytes.Pre`, `enc m` is `formal/`'s `AggregateProof.toBytes` of the proof `self` holds
  (`aggProofOf m`); `proof_post_bytes` reads the returned vector's bytes off `ToBytes.Post`.
-/

@[expose] public section

namespace X86Bridge.Wire

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.FvEntry
open X86
open X86.Pilot.ToBytes (Path)
open X86Bridge.Hash (eOf)

/-! ## `dedup_by_key` -/

/-- `dedup_by_key` commutes with a map that keeps the key. -/
theorem dedupByKey_map {α β γ : Type} [DecidableEq γ] (f : α → β) (k : α → γ) (k' : β → γ)
    (hk : ∀ a, k' (f a) = k a) : ∀ l : List α,
    LeanVM.Protocol.Compile.dedupByKey k' (l.map f) = (X86.Pilot.ToBytes.dedupByKey k l).map f
  | [] => rfl
  | a :: rest => by
    have ih := dedupByKey_map f k k' hk rest
    rw [List.map_cons, LeanVM.Protocol.Compile.dedupByKey, X86.Pilot.ToBytes.dedupByKey, ih]
    generalize X86.Pilot.ToBytes.dedupByKey k rest = r
    rcases r with _ | ⟨b, kept⟩
    · rfl
    · rw [List.map_cons]
      dsimp only
      rw [hk, hk]
      by_cases h : k a = k b
      · rw [ite_eq_left h, ite_eq_left h]
        rfl
      · rw [ite_eq_right h, ite_eq_right h]
        rfl

/-- `dedup_by_key` keeps a sublist. -/
theorem mem_dedupByKey {α β : Type} [DecidableEq β] (k : α → β) : ∀ (l : List α) (x : α),
    x ∈ X86.Pilot.ToBytes.dedupByKey k l → x ∈ l
  | [], _, h => h
  | a :: rest, x, h => by
    have ih := mem_dedupByKey k rest
    rw [X86.Pilot.ToBytes.dedupByKey] at h
    revert ih h
    generalize X86.Pilot.ToBytes.dedupByKey k rest = r
    intro h ih
    rcases r with _ | ⟨b, kept⟩
    · rw [List.mem_singleton.mp h]
      exact List.mem_cons_self
    · dsimp only at h
      by_cases hk : k a = k b
      · rw [ite_eq_left hk] at h
        rcases List.mem_cons.mp h with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (ih x (List.mem_cons_of_mem b hx))
      · rw [ite_eq_right hk] at h
        rcases List.mem_cons.mp h with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (ih x hx)

/-! ## A phase -/

/-- **A path as `formal/`'s opening**: its position, its leaf's `K` words, its siblings' digests. -/
def openingOf (p : Path) : Opening :=
  ⟨p.idx, p.leaf.map BF64.ofBitVec, p.sibs.map LeanVM.Protocol.Verifier.digestOfBytes⟩

/-- A level's carried siblings, over siblings mapped by `g` and bytes `h` that undo it on the level's nodes. -/
theorem carried_map {α β : Type} (N : List (Nat × α)) (g : α → β) (h : β → List UInt8)
    (h0 : α → List UInt8)
    (hh : ∀ x ∈ N, h (g x.2) = h0 x.2) :
    let M := N.map fun x => (x.1, g x.2);
    (M.filter fun x => decide (x.1 ^^^ 1 ∉ M.map Prod.fst)).flatMap (fun x => h x.2) =
      (N.filter fun x => decide (x.1 ^^^ 1 ∉ N.map Prod.fst)).flatMap fun x => h0 x.2 := by
  intro M
  have hfst : M.map Prod.fst = N.map Prod.fst := by
    rw [List.map_map]
    rfl
  rw [hfst, List.filter_map, List.flatMap_map]
  exact flatMap_congr fun x hx => hh x (List.mem_filter.mp hx).1

/-- One level of a phase's siblings. -/
theorem level_eq (distinct : List Path) (level : Nat) (hl : ∀ p ∈ distinct, level < p.sibs.length)
    (hs : ∀ p ∈ distinct, ∀ s ∈ p.sibs, s.length = 32) :
    (let nodes := X86.Pilot.ToBytes.dedupByKey Prod.fst
        (distinct.map fun p => (p.idx >>> level, p.sibs.getD level []));
      (nodes.filter fun (node, _) => node ^^^ 1 ∉ nodes.map Prod.fst).flatMap Prod.snd) =
    (let nodes := LeanVM.Protocol.Compile.dedupByKey Prod.fst ((distinct.map openingOf).map fun path =>
        (path.leafIndex >>> level, path.path.getD level default));
      (nodes.filter fun (node, _) => node ^^^ 1 ∉ nodes.map Prod.fst).flatMap fun (_, sibling) =>
        digestBytes sibling) := by
  have hF : (distinct.map openingOf).map (fun path => (path.leafIndex >>> level, path.path.getD level default)) =
      (distinct.map fun p => (p.idx >>> level, p.sibs.getD level [])).map fun x =>
        (x.1, LeanVM.Protocol.Verifier.digestOfBytes x.2) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun p hp => ?_
    have hlt := hl p hp
    show (p.idx >>> level, (p.sibs.map LeanVM.Protocol.Verifier.digestOfBytes).getD level default) =
      (p.idx >>> level, LeanVM.Protocol.Verifier.digestOfBytes (p.sibs.getD level []))
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some, Option.getD_some]
  simp only []
  rw [hF, dedupByKey_map (fun x : Nat × List UInt8 => (x.1, LeanVM.Protocol.Verifier.digestOfBytes x.2)) Prod.fst
    Prod.fst (fun _ => rfl)]
  refine (carried_map _ LeanVM.Protocol.Verifier.digestOfBytes digestBytes id (fun x hx => ?_)).symm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (mem_dedupByKey _ _ _ hx)
  have hlt := hl p hp
  refine digestBytes_digestOfBytes _ (hs p hp _ ?_)
  show p.sibs.getD level [] ∈ p.sibs
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact List.getElem_mem hlt

/-- **`write_phase` is `formal/`'s `phaseToBytes`**, for paths whose siblings are 32 bytes each and at least the first
path's height. -/
theorem phaseBytes_eq (paths : List Path)
    (hh : ∀ p ∈ paths, (paths.head?.map fun q => q.sibs.length).getD 0 ≤ p.sibs.length)
    (hs : ∀ p ∈ paths, ∀ s ∈ p.sibs, s.length = 32) :
    X86.Pilot.ToBytes.phaseBytes paths = LeanVM.Prover.phaseToBytes (paths.map openingOf) := by
  have hH : ((paths.map openingOf).head?.map fun q => q.path.length) = paths.head?.map fun q => q.sibs.length := by
    rw [List.head?_map, Option.map_map]
    congr 1
    funext q
    simp [openingOf]
  have hW : ((paths.map openingOf).head?.map fun q => q.leaf.length) = paths.head?.map fun q => q.leaf.length := by
    rw [List.head?_map, Option.map_map]
    congr 1
    funext q
    simp [openingOf]
  have hD : LeanVM.Protocol.Compile.dedupByKey Opening.leafIndex
        ((paths.map openingOf).mergeSort fun a b => decide (a.leafIndex ≤ b.leafIndex)) =
      (X86.Pilot.ToBytes.dedupByKey Path.idx (paths.mergeSort fun a b => decide (a.idx ≤ b.idx))).map openingOf := by
    rw [← List.map_mergeSort (f := openingOf) (r := fun a b => decide (a.idx ≤ b.idx)) (fun _ _ _ _ => rfl),
      dedupByKey_map openingOf Path.idx Opening.leafIndex (fun _ => rfl)]
  have hz : ((fun w : K => decide (w = 0)) ∘ BF64.ofBitVec) = fun w : BitVec 64 => decide (w = 0) := by
    funext w
    refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
    have := congrArg BF64.toBitVec h
    simpa using this
  generalize hd : X86.Pilot.ToBytes.dedupByKey Path.idx (paths.mergeSort fun a b => decide (a.idx ≤ b.idx)) =
    distinct at hD
  have hmem : ∀ p ∈ distinct, p ∈ paths := fun p hp => by
    rw [← hd] at hp
    exact List.mem_mergeSort.mp (mem_dedupByKey _ _ _ hp)
  have hZ : ((distinct.map openingOf).map fun path => (path.leaf.takeWhile fun w => decide (w = 0)).length) =
      distinct.map fun p => (p.leaf.takeWhile fun w => decide (w = 0)).length := by
    rw [List.map_map]
    refine List.map_congr_left fun p _ => ?_
    show ((p.leaf.map BF64.ofBitVec).takeWhile fun w => decide (w = 0)).length = _
    rw [List.takeWhile_map, List.length_map, hz]
  unfold X86.Pilot.ToBytes.phaseBytes LeanVM.Prover.phaseToBytes
  simp only []
  rw [hH, hW, hD, hd, hZ, List.length_map, List.flatMap_map, List.flatMap_map]
  congr 1
  · congr 1
    refine flatMap_congr fun p _ => ?_
    rw [show (openingOf p).leaf = p.leaf.map BF64.ofBitVec from rfl, ← List.map_drop, List.flatMap_map]
    exact flatMap_congr fun w _ => le8_toBytes w
  · refine flatMap_congr fun level hlv => level_eq distinct level (fun p hp => ?_) (fun p hp => hs p (hmem p hp))
    exact Nat.lt_of_lt_of_le (List.mem_range.mp hlv) (hh p (hmem p hp))

/-- **`Proof::write_bytes` is `formal/`'s `Proof.toBytes`**, for phases as `phaseBytes_eq` takes them. -/
theorem proofBytes_eq (stream : List (BitVec 64 × BitVec 64)) (phases : List (List Path))
    (hh : ∀ ph ∈ phases, ∀ p ∈ ph, (ph.head?.map fun q => q.sibs.length).getD 0 ≤ p.sibs.length)
    (hs : ∀ ph ∈ phases, ∀ p ∈ ph, ∀ s ∈ p.sibs, s.length = 32) :
    X86.Pilot.ToBytes.proofBytes stream phases =
      Proof.toBytes ⟨stream.map fun e => eOf e.1 e.2, phases.map fun ph => ph.map openingOf⟩ := by
  unfold X86.Pilot.ToBytes.proofBytes Proof.toBytes
  dsimp only
  rw [List.length_map, List.length_map, List.flatMap_map, List.flatMap_map]
  congr 1
  · congr 2
    exact flatMap_congr fun (e : BitVec 64 × BitVec 64) _ => (toBytes_eOf e.1 e.2).symm
  · exact flatMap_congr fun ph hph => phaseBytes_eq ph (hh ph hph) (hs ph hph)

/-! ## The contract -/

section
open X86.Pilot.ToBytes

/-- The deferred point `self` holds. -/
def pointOf (m : MachineData) : List E :=
  (List.range (pointN m)).map fun i =>
    eOf (word m.dmem (pointP m + BitVec.ofNat 64 (16 * i))) (word m.dmem (pointP m + BitVec.ofNat 64 (16 * i + 8)))

/-- **The proof `self` holds**, as `formal/`'s `AggregateProof`. -/
def aggProofOf (m : MachineData) : AggregateProof :=
  ⟨pointOf m, ⟨(streamOf m).map fun e => eOf e.1 e.2, (phasesOf m).map fun ph => ph.map openingOf⟩⟩

theorem pathAt_sibs (d : DataMem) (a : BitVec 64) : ∀ s ∈ (pathAt d a).sibs, s.length = 32 := fun s hs => by
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hs
  exact X86.Pilot.ByteVecKit.bytesOf_length _ _ _

variable {hA : X86.AllocModel}

theorem phases_ok {m : MachineData} (h : Pre m) :
    ∀ ph ∈ phasesOf m, ∀ p ∈ ph, (ph.head?.map fun q => q.sibs.length).getD 0 ≤ p.sibs.length := by
  intro ph hph p hp
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hph
  have hok := h.phase k (List.mem_range.mp hk)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  obtain ⟨n, hn⟩ : ∃ n, phN m k = n + 1 := ⟨phN m k - 1, by have := hok.pos; omega⟩
  have hhead : (phaseOf m k).head? = some (pathAt m.dmem (pA m k 0)) := by
    rw [phaseOf, hn, List.range_succ_eq_map, List.map_cons]
    rfl
  rw [hhead]
  exact (hok.paths i (List.mem_range.mp hi)).height

/-- **`AggregateProof::to_bytes`' bytes are `formal/`'s `AggregateProof.toBytes`** of the proof `self` holds. -/
theorem proof_enc_eq {m : MachineData} (h : Pre m) : enc m = (aggProofOf m).toBytes := by
  unfold enc AggregateProof.toBytes aggProofOf
  dsimp only
  rw [bytesOf_elems h.point.map, proofBytes_eq _ _ (phases_ok h) (fun ph hph p hp => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hph
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
      exact pathAt_sibs _ _),
    le8_u64]
  simp only [pointOf, List.length_map, List.length_range, pointN, List.append_assoc]

/-- **The returned vector holds `formal/`'s encoding**: its length word and its bytes. -/
theorem proof_post_bytes {m m' : MachineData} (h : Pre m) (hq : Post m m') :
    word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (aggProofOf m).toBytes.length ∧
      bytesOf m'.dmem (outP m m') (aggProofOf m).toBytes.length = (aggProofOf m).toBytes := by
  rw [← proof_enc_eq h]
  exact ⟨hq.1, hq.2.1⟩

end

end X86Bridge.Wire

end
