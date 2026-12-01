module

public import X86Bridge.WitMatchTop
public import X86Bridge.WitRun

/-!
# Lemmas for `NodeRel` from the model's pins

The converse directions of the facts `hints_honest` reads off a successful `run`: the checks `run` makes are
`aggregate`'s (`sorted_map_eq`, `getD_find_da`), a callee model defined on a shape is defined (`mapM_exists_idx`,
`sums_ex`, `witX_some`, `witS_some`, `batch_some`), and a decoded DA root is 32 bytes (`decodeW_da_len`).
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (Fns In Region Defer ChildV)
open X86.Pilot.FvPModel (xElem sElem)
open X86Bridge.BatchAD (vE)

/-! ## The sortedness checks -/

theorem ltB_eq : ∀ (a b : List UInt8), X86.Pilot.NodeAggModel.ltB a b = (compareBytes a b == .lt)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [X86.Pilot.NodeAggModel.ltB, compareBytes]
    by_cases h1 : x < y
    · simp [h1]
    · by_cases h2 : y < x
      · simp [h1, h2]
      · simp [h1, h2, ltB_eq xs ys]

/-- **The model's sortedness check on keys is `formal/`'s.** -/
theorem sorted_map_eq {α : Type} (key : α → List UInt8) :
    ∀ l : List α, X86.Pilot.NodeAggModel.sorted (l.map key) = strictlySorted key l
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    have ih := sorted_map_eq key (b :: t)
    simp only [X86.Pilot.NodeAggModel.sorted, strictlySorted, List.map_cons, List.tail_cons, List.zip_cons_cons,
      List.all_cons, ltB_eq] at ih ⊢
    rw [ih]

/-- **The children's sortedness**, the model's and `formal/`'s. -/
theorem sorted_children_iff {I : In} {d : Input} {table : Array K} {seed : Digest}
    {chs : List (Child × Array E × Array E)} (R : ChRel I d table seed chs) :
    (∀ c ∈ I.children, X86.Pilot.NodeAggModel.sorted c.xmss = true ∧ X86.Pilot.NodeAggModel.sorted c.sphincs = true) ↔
      (d.children.all fun x => strictlySorted xmssKey x.1.leanXmss && strictlySorted sphincsKey x.1.leanSphincs) =
        true := by
  have hx : ∀ c ∈ I.children, c.xmss ∈ I.children.map (·.xmss) := fun c hc => List.mem_map_of_mem hc
  rw [List.all_eq_true]
  constructor
  · intro h x hx'
    have a1 : (x.1.leanXmss.map xmssKey) ∈ I.children.map (·.xmss) := by
      rw [R.xmss]
      exact List.mem_map.mpr ⟨x.1.leanXmss, List.mem_map.mpr ⟨x, hx', rfl⟩, rfl⟩
    have a2 : (x.1.leanSphincs.map sphincsKey) ∈ I.children.map (·.sphincs) := by
      rw [R.sph]
      exact List.mem_map.mpr ⟨x.1.leanSphincs, List.mem_map.mpr ⟨x, hx', rfl⟩, rfl⟩
    obtain ⟨c1, hc1, e1⟩ := List.mem_map.mp a1
    obtain ⟨c2, hc2, e2⟩ := List.mem_map.mp a2
    have s1 := (h c1 hc1).1
    have s2 := (h c2 hc2).2
    rw [e1, sorted_map_eq] at s1
    rw [e2, sorted_map_eq] at s2
    simp [s1, s2]
  · intro h c hc
    have a1 : c.xmss ∈ (d.children.map (·.1.leanXmss)).map (List.map xmssKey) := by
      rw [← R.xmss]
      exact hx c hc
    have a2 : c.sphincs ∈ (d.children.map (·.1.leanSphincs)).map (List.map sphincsKey) := by
      rw [← R.sph]
      exact List.mem_map_of_mem hc
    obtain ⟨l1, hl1, e1⟩ := List.mem_map.mp a1
    obtain ⟨l2, hl2, e2⟩ := List.mem_map.mp a2
    obtain ⟨x1, hx1, rfl⟩ := List.mem_map.mp hl1
    obtain ⟨x2, hx2, rfl⟩ := List.mem_map.mp hl2
    have s1 := h x1 hx1
    have s2 := h x2 hx2
    simp only [Bool.and_eq_true] at s1 s2
    rw [← e1, sorted_map_eq]
    rw [← e2, sorted_map_eq]
    exact ⟨s1.1, s2.2⟩

/-! ## The published DA root -/

/-- **The first child with a root**, as `run` picks it and as `find?` does. -/
theorem getD_find_da {α β : Type} (g : α → Option β) (dflt : α) (hd : g dflt = none) :
    ∀ l : List α, g (l.getD ((l.findIdx? (fun x => (g x).isSome)).getD l.length) dflt) =
      (l.find? (fun x => (g x).isSome)).bind g
  | [] => by simp [hd]
  | a :: l => by
    by_cases h : (g a).isSome = true
    · simp [List.findIdx?_cons, h]
    · have ih := getD_find_da g dflt hd l
      cases hf : l.findIdx? (fun x => (g x).isSome) with
      | none => simpa [List.findIdx?_cons, List.find?_cons, h, hf] using ih
      | some j => simpa [List.findIdx?_cons, List.find?_cons, h, hf] using ih

theorem find_map_bind2 {α β γ : Type} (g : α → Option β) (h : β → γ) :
    ∀ l : List α, ((l.find? (fun x => (g x).isSome)).bind g).map h =
      ((l.map fun x => (g x).map h).find? Option.isSome).bind id
  | [] => rfl
  | a :: l => by
    have ih := find_map_bind2 g h l
    cases hg : g a with
    | none => simpa [List.find?_cons, hg] using ih
    | some b => simp [hg]

/-- **The model's root read as `formal/`'s**: the first child's with a root, in the input's digests. -/
theorem da_root_eq {I : In} {d : Input} {table : Array K} {seed : Digest}
    {chs : List (Child × Array E × Array E)} (R : ChRel I d table seed chs) :
    ((I.children.find? (·.da.isSome)).bind (·.da)).map digestOfBytes =
      (d.children.find? fun x => x.1.daCommitment.isSome).bind fun a => a.1.daCommitment :=
  calc ((I.children.find? (·.da.isSome)).bind (·.da)).map digestOfBytes
      = ((I.children.map fun c => c.da.map digestOfBytes).find? Option.isSome).bind id :=
        find_map_bind2 ChildV.da digestOfBytes I.children
    _ = ((d.children.map fun x => x.1.daCommitment).find? Option.isSome).bind id := by rw [R.da]
    _ = _ := find_map_bind (fun x : AggregateClaims × AggregateProof => x.1.daCommitment) d.children

/-! ## Existence from the pins -/

theorem mapM_exists_idx {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (∀ k (hk : k < l.length), (f l[k]).isSome) → ∃ bs, l.mapM f = some bs
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    have h0 : (f a).isSome = true := h 0 (Nat.succ_pos _)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h0
    obtain ⟨bs, hbs⟩ := mapM_exists_idx f l (fun k hk => h (k + 1) (by simp only [List.length_cons]; omega))
    exact ⟨b :: bs, by simp [List.mapM_cons, hb, hbs]⟩

/-- **The sums and values of a list of points**, where `SumsPin` holds and each point is the table's length. -/
theorem sums_ex {F : Fns} {table : Array K} (hs : SumsPin F table) {α : Type} (pt : α → List X86.Model.V) :
    ∀ l : List α, (∀ a ∈ l, (pt a).length = Nat.log2 table.size) → ∃ ss vs,
      l.mapM (fun a => F.sums (table.toList.map (·.toBitVec)) (pt a)) = some ss ∧
      (l.zip ss).mapM (fun (p, s) => (F.value (pt p) s).map fun v => (pt p, v)) = some vs
  | [], _ => ⟨[], [], rfl, rfl⟩
  | a :: l, h => by
    obtain ⟨s, v, h1, h2, -, -⟩ := hs (pt a) (h a (by simp))
    obtain ⟨ss, vs, e1, e2⟩ := sums_ex hs pt l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨s :: ss, (pt a, v) :: vs, ?_, ?_⟩
    · simp [List.mapM_cons, h1, e1]
    · simp [List.zip_cons_cons, List.mapM_cons, h2, e2]

/-- **A raw leanXMSS signer's task is defined** where its hints build. -/
theorem witX_some {hHost : XHost} {F : Fns} (hp : WitPin hHost F) {s : List UInt8 × List UInt8 × List UInt8}
    (h1 : s.1.length = 32) (h2 : s.2.1.length = 32) (h3 : s.2.2.length = 2404)
    (hex : ∃ p : MachineData × BitVec 64, X86.Code.ImageLoaded p.1 ∧ Mapped p.1.dmem p.2 2468 ∧
      X86.Pilot.ADCallees.bytesAt p.1.dmem p.2 2468 = xElem s)
    (hb : xmssHintsBuild (xSigner s) = true) : ∃ hs, F.witX (xElem s) = some hs := by
  have e := witXc_formal h1 h2 h3 hex
  rw [← hp.1] at e
  simp only [hb, ↓reduceIte] at e
  cases h : F.witX (xElem s) with
  | none => simp [h] at e
  | some hs => exact ⟨hs, rfl⟩

/-- **A raw leanSPHINCS signer's task is defined** where its hints build. -/
theorem witS_some {hHost : XHost} {F : Fns} (hp : WitPin hHost F) {s : List UInt8 × List UInt8 × List UInt8}
    (h1 : s.1.length = 32) (h2 : s.2.1.length = 32) (h3 : s.2.2.length = 7740)
    (hex : ∃ p : MachineData × BitVec 64, X86.Code.ImageLoaded p.1 ∧ Mapped p.1.dmem p.2 7804 ∧
      X86.Pilot.ADCallees.bytesAt p.1.dmem p.2 7804 = sElem s)
    (hb : sphincsHintsBuild (sSigner s) = true) : ∃ hs, F.witS (sElem s) = some hs := by
  have e := witSc_formal h1 h2 h3 hex
  rw [← hp.2] at e
  simp only [hb, ↓reduceIte] at e
  cases h : F.witS (sElem s) with
  | none => simp [h] at e
  | some hs => exact ⟨hs, rfl⟩

/-- **The batching is defined** where `formal/`'s is, on the shape. -/
theorem batch_some {F : Fns} (hp : BatchPin F) {table : Array K} {children : List ChildClaims}
    {sums : List (Array E)} {pis : List (List X86.Model.V)} {claims : List Defer} {ss : List X86.Model.V}
    (hs : BatchShape children sums pis claims ss) (hd : BatchDims table claims ss)
    {hints : BatchingHints} {reduced : DeferredBytecodeClaim}
    (hf : Batch.aggregateDeferredClaims table children sums = some (hints, reduced)) :
    ∃ bh defer, F.batch (table.toList.map (·.toBitVec)) pis claims ss = some (bh, defer) := by
  have e := hp table children sums pis claims ss hs hd
  rw [hf, Option.map_some] at e
  cases h : F.batch (table.toList.map (·.toBitVec)) pis claims ss with
  | none => simp [h] at e
  | some r => exact ⟨r.1, r.2, rfl⟩

/-- **The batching `formal/` accepts is accepted by the model** (the converse of `batch_some`): where the model
returns, `formal/` does. -/
theorem batch_agg_some {F : Fns} (hp : BatchPin F) {table : Array K} {children : List ChildClaims}
    {sums : List (Array E)} {pis : List (List X86.Model.V)} {claims : List Defer} {ss : List X86.Model.V}
    (hs : BatchShape children sums pis claims ss) (hd : BatchDims table claims ss)
    {bh : List X86.Pilot.ADCallees.Strm} {defer : Defer}
    (hb : F.batch (table.toList.map (·.toBitVec)) pis claims ss = some (bh, defer)) :
    ∃ hints reduced, Batch.aggregateDeferredClaims table children sums = some (hints, reduced) := by
  have e := hp table children sums pis claims ss hs hd
  rw [hb, Option.map_some] at e
  cases h : Batch.aggregateDeferredClaims table children sums with
  | none => simp [h] at e
  | some r => exact ⟨r.1, r.2, rfl⟩

/-! ## The decoded DA roots -/

theorem daW_len {rest : List UInt8} {da : Option (List UInt8)} (h : X86Bridge.Decode.daW rest = some da) :
    ∀ r, da = some r → r.length = 32 := by
  intro r hr
  unfold X86Bridge.Decode.daW at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp at hr
  · rename_i root
    by_cases hl : root.length = 32
    · simp only [hl, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Option.some.injEq] at hr
      subst hr
      exact hl
    · simp [hl] at h
  · simp at h

theorem claimsFromBytesW_da {b : List UInt8} {c : X86Bridge.Decode.ClaimsW}
    (h : X86Bridge.Decode.claimsFromBytesW b = some c) : ∀ r, c.da = some r → r.length = 32 := by
  unfold X86Bridge.Decode.claimsFromBytesW at h
  simp only [X86Bridge.Decode.bindO_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨p1, h1, p2, h2, da, h3, h⟩ := h
  rw [← h]
  exact daW_len h3

theorem childW_da {vars : ℕ} {r : List UInt8} {x : X86Bridge.Decode.ClaimsW × X86Bridge.Decode.ProofW}
    {r' : List UInt8} (h : (X86Bridge.Decode.childW vars).run r = some (x, r')) :
    ∀ r, x.1.da = some r → r.length = 32 := by
  simp only [X86Bridge.Decode.childW, StateT.run_bind, X86Bridge.Decode.bindO_iff] at h
  obtain ⟨p1, h1, h⟩ := h
  cases h2 : X86Bridge.Decode.claimsFromBytesW p1.1 with
  | none => simp [h2] at h
  | some cl =>
    cases h3 : (X86Bridge.Decode.proofW vars).run p1.2 with
    | none => simp [h2, h3] at h
    | some p3 =>
      simp [h2, h3] at h
      rw [← h.1]
      exact claimsFromBytesW_da h2

/-- **A decoded child's DA root is 32 bytes.** -/
theorem decodeW_da_len {vars : ℕ} {input : List UInt8} {i : X86Bridge.Decode.InputW}
    (h : X86Bridge.Decode.decodeW vars input = some i) :
    ∀ ch ∈ i.children, ∀ r, ch.1.da = some r → r.length = 32 := by
  unfold X86Bridge.Decode.decodeW at h
  cases h0 : (X86Bridge.Decode.inputW vars).run input with
  | none => simp [h0] at h
  | some p =>
    obtain ⟨d, rest⟩ := p
    cases rest with
    | cons _ _ => simp [h0] at h
    | nil =>
      simp only [h0, Option.some.injEq] at h
      subst h
      simp only [X86Bridge.Decode.inputW, StateT.run_bind, X86Bridge.Decode.bindO_iff, StateT.run_pure,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h0
      obtain ⟨a1, -, a2, h2, a3, h3, a4, h4, h⟩ := h0
      rw [← h.1]
      intro c hc
      simp only [X86Bridge.Decode.childrenW, StateT.run_bind, X86Bridge.Decode.bindO_iff] at h2
      obtain ⟨q1, -, h2⟩ := h2
      exact X86Bridge.Decode.loopW_forall (fun x => ∀ r, x.1.da = some r → r.length = 32)
        (X86Bridge.Decode.childW vars) (fun _ _ _ => childW_da) _ [] _ _ _ h2
        (fun x hx => absurd hx List.not_mem_nil) c hc

end X86Bridge.Wit

end
