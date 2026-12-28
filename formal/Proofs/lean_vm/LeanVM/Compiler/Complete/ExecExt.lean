/-
  LeanVM.Compiler.Complete.ExecExt

  `ExecHyps.ext` from the run's own memory: a run exact on the memory it is valid on, whose pops
  there are the streams and whose heap hints write in its data, is exact on the honest memory
  extended by its hints' words, and pops the streams there.
-/

module

public import LeanVM.Compiler.Complete.ExecSpec
public import LeanVM.Compiler.Complete.CoreHonest
public import LeanVM.Guest.Memory.HintsIn
public import LeanVM.Guest.Pops

/-!
# The extension words of a run

`ext_of_run`: for a run `T` with `RunHyps` on the memory `M`, its heap hints writing in its data or
`main`'s header (`Tree.HintsIn`), no `log2Ceil` over heap bits on its paths, exact on `M` and its
pops on `M` the streams, the words `X` its hints write to the heap, read off `M`
(`readerWrites M.read (hintWords …)`), are `ExecHyps.ext`'s words: each is at a word of the data or
the header (`hints_insts`) and `M`'s word there, and at each choice `ν` of the temporaries at which
the honest memory extended by `X` is consistent (`Guest.Memory.HonestX`), the extension reads `M`'s
word at each of them (`HonestX.read_X`). A tree's pops and exactness read the reader only at its
hints' heap words (`pops_rd`, `exact_rd`; a `log2Ceil` over heap bits would read other words), and
do not see its temporaries (`pops_retemp`, `exact_retemp`: no hint names a temporary), so the
re-chosen run on the extension pops and is exact as the run on `M`.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory
open LeanVM.Guest.Memory (HonestX hintWords readerWrites hintDest? destHeap? hints_insts splice)

@[expose] public section

/-- A `log2Ceil` hint over heap bits. -/
def heapLog2 : Atom → Bool
  | .hint (.log2Ceil (.heap ..) ..) => true
  | _ => false

/-! ## The values a hint names -/

section Uses

variable {rd : Reader} {σ σ' : Val}

theorem Dest.words_congr : ∀ {d : Dest}, (∀ v ∈ destUses d, σ' v = σ v) → d.words rd σ' = d.words rd σ
  | .stack _, h => List.map_congr_left fun v hv ↦ h v hv
  | .heap p _ _, h => by simp only [Dest.words, h p (by simp [destUses])]

/-- **A hint's exactness reads only the values it names.** -/
theorem Hint.Exact.congr : ∀ {h : Core.Hint}, (∀ v ∈ hintUses h, σ' v = σ v) → h.Exact rd σ → h.Exact rd σ'
  | .witness .., _, _ => trivial
  | .alloc .., _, _ => trivial
  | .allocDyn .., _, _ => trivial
  | .bits v _ _ d, hu, hx => by
    have hv := hu v (by simp [hintUses])
    have hd := Dest.words_congr (rd := rd) (d := d) fun w hw ↦ hu w (by simp [hintUses, hw])
    simp only [Core.Hint.Exact] at hx ⊢
    rw [hd, hv, hx]
  | .bitsExp v _ d, hu, hx => by
    have hv := hu v (by simp [hintUses])
    have hd := Dest.words_congr (rd := rd) (d := d) fun w hw ↦ hu w (by simp [hintUses, hw])
    obtain ⟨n, h1, h2, h3⟩ := hx
    exact ⟨n, h1, by rw [hv, h2], by rw [hd, h3]⟩
  | .digitsExp v _ _ _ _ sc d, hu, hx => by
    have hv := hu v (by simp [hintUses])
    have hd := Dest.words_congr (rd := rd) (d := d) fun w hw ↦ hu w (by simp [hintUses, hw])
    obtain ⟨n, st, h1, h2, h3, h4⟩ := hx
    refine ⟨n, st, h1, by rw [hv, h2], ?_, by rw [hd, h4]⟩
    cases sc with
    | none => exact h3
    | some c => exact ⟨h3.1, by rw [hu c (by simp [hintUses]), h3.2]⟩
  | .windowsExp v _ _ _ d, hu, hx => by
    have hv := hu v (by simp [hintUses])
    have hd := Dest.words_congr (rd := rd) (d := d) fun w hw ↦ hu w (by simp [hintUses, hw])
    simp only [Core.Hint.Exact] at hx ⊢
    rw [hd, hv, hx]
  | .limbs v ds, hu, hx => by
    have hv := hu v (by simp [hintUses])
    have hd : ds.map σ' = ds.map σ := List.map_congr_left fun w hw ↦ hu w (by simp [hintUses, hw])
    simp only [Core.Hint.Exact] at hx ⊢
    rw [hd, hv, hx]
  | .log2Ceil b _ _ dst, hu, hx => by
    have hv := hu dst (by simp [hintUses])
    have hd := Dest.words_congr (rd := rd) (d := b) fun w hw ↦ hu w (by simp [hintUses, hw])
    simp only [Core.Hint.Exact] at hx ⊢
    rw [hd, hv, hx]
  | .inverse x d, hu, hx => by
    have hx' := hu x (by simp [hintUses])
    have hd := hu d (by simp [hintUses])
    simp only [Core.Hint.Exact] at hx ⊢
    rw [hd, hx', hx]

theorem Ev.Exact.congr {e : Ev} (hu : ∀ v ∈ e.uses, σ' v = σ v) (hx : e.Exact rd σ) : e.Exact rd σ' := by
  rcases e with a | _ | _ | _
  · cases a with
    | hint h => exact Hint.Exact.congr (h := h) hu hx
    | _ => trivial
  all_goals trivial

/-- **A path's entries depend only on the values its events name.** -/
theorem splice_congr : ∀ {es : List Ev} (ks : List (List Pop)), EvAgree σ σ' es →
    splice rd σ' es ks = splice rd σ es ks
  | [], _, _ => rfl
  | .atom a :: es, ks, h => by
    have ih := splice_congr (es := es) ks fun e he ↦ h e (List.mem_cons_of_mem _ he)
    have hu : ∀ v ∈ atomUses a, σ' v = σ v := fun v hv ↦ h _ List.mem_cons_self v hv
    rw [splice, splice, ih]
    congr 1
    cases a
    case hint hh =>
      cases hh
      case witness s d =>
        simp only [Atom.pops, Core.Hint.pops]
        rw [Dest.words_congr (rd := rd) (d := d) fun v hv ↦ hu v (by simp [atomUses, hintUses, hv])]
      all_goals rfl
    all_goals rfl
  | .inK _ :: es, ks, h => by
    rw [splice, splice, splice_congr ks fun e he ↦ h e (List.mem_cons_of_mem _ he)]
  | .call .. :: es, ks, h => by
    rw [splice, splice, splice_congr ks.tail fun e he ↦ h e (List.mem_cons_of_mem _ he)]
  | .skip .. :: es, ks, h => by
    rw [splice, splice, splice_congr ks.tail fun e he ↦ h e (List.mem_cons_of_mem _ he)]

end Uses

/-! ## Re-chosen temporaries -/

section Retemp

variable {P : Core.Program} {fs : FnId → ℕ} {ν : ℕ → FnId → Val → V → E} {rd : Reader}

/-- A re-chosen node's events agree with the node's on the values they name. -/
theorem evAgree_node (hF : P.Fresh) {f : FnId} {σ : Val} {pos : ℕ × ℕ} {e : Ev}
    (he : e ∈ (Memory.Tree.node f σ [] []).events P) : ∀ v ∈ e.uses, retempVal P ν pos.1 f σ v = σ v := by
  intro v hv
  unfold Tree.events at he
  simp only [Tree.name, Tree.val] at he
  cases hf : P.find? f with
  | none => simp [hf] at he
  | some fn =>
    simp only [hf] at he
    cases hw : walk σ fn.body with
    | ret es vs => simp only [hw] at he; exact evAgree_retemp hF hf hw e he v hv
    | fall _ => simp [hw] at he
    | stuck => simp [hw] at he

mutual
/-- **A re-chosen tree pops what the tree pops.** -/
theorem pops_retemp (hF : P.Fresh) : ∀ (t : Tree) (pos : ℕ × ℕ), (t.retemp P fs ν pos).pops P rd = t.pops P rd
  | .node f σ bufs kids, pos => by
    rw [retemp_node, Tree.pops, Tree.pops, events_retemp hF (bufs' := bufs) (ks' := kids),
      popsKids_retempKids hF]
    exact splice_congr _ fun e he v hv ↦ evAgree_node hF (pos := pos)
      (by rw [events_eq_node (bufs' := bufs) (ks' := kids)]; exact he) v hv
  | .phantom f σ, pos => by rw [retemp_phantom]

/-- `pops_retemp` for the callees. -/
theorem popsKids_retempKids (hF : P.Fresh) : ∀ (ps : List (ℕ × ℕ)) (ks : List Tree),
    Tree.popsKids P rd (Tree.retempKids P fs ν ps ks) = Tree.popsKids P rd ks
  | _, [] => by rw [retempKids_nil]
  | [], k :: ks => by rw [Tree.retempKids]
  | p :: ps, k :: ks => by
    rw [retempKids_cons, Tree.popsKids, Tree.popsKids, pops_retemp hF k p, popsKids_retempKids hF ps ks]
end

mutual
/-- **An exact tree's re-choice is exact.** -/
theorem exact_retemp (hF : P.Fresh) : ∀ (t : Tree) (pos : ℕ × ℕ), t.Exact P rd →
    (t.retemp P fs ν pos).Exact P rd
  | .node f σ bufs kids, pos, h => by
    rw [Tree.Exact] at h
    rw [retemp_node, Tree.Exact]
    refine ⟨fun e he ↦ ?_, exactKids_retempKids hF _ kids h.2⟩
    rw [events_retemp hF (bufs' := bufs) (ks' := kids)] at he
    exact Ev.Exact.congr (evAgree_node hF (pos := pos)
      (by rw [events_eq_node (bufs' := bufs) (ks' := kids)]; exact he)) (h.1 e he)
  | .phantom f σ, pos, _ => by rw [retemp_phantom, Tree.Exact]; trivial

/-- `exact_retemp` for the callees. -/
theorem exactKids_retempKids (hF : P.Fresh) : ∀ (ps : List (ℕ × ℕ)) (ks : List Tree), Tree.ExactKids P rd ks →
    Tree.ExactKids P rd (Tree.retempKids P fs ν ps ks)
  | _, [], h => by rw [retempKids_nil]; exact h
  | [], k :: ks, h => by rw [Tree.retempKids]; exact h
  | p :: ps, k :: ks, h => by
    rw [Tree.ExactKids] at h
    rw [retempKids_cons, Tree.ExactKids]
    exact ⟨exact_retemp hF k p h.1, exactKids_retempKids hF ps ks h.2⟩
end

end Retemp

/-! ## The reader -/

section Reader

variable {rd rd' : Reader} {σ : Val}

/-- An event's entries read the reader only at its hint's heap words. -/
theorem Ev.pops_rd {e : Ev} (h : ∀ a ∈ e.hintAddrs σ, rd a = rd' a) : e.pops rd σ = e.pops rd' σ := by
  rcases e with a | _ | _ | _
  · cases a
    case hint hh =>
      cases hh
      case witness s d =>
        cases d with
        | stack vs => rfl
        | heap p off len =>
          simp only [Ev.pops, Atom.pops, Core.Hint.pops, Dest.words, List.cons.injEq, Prod.mk.injEq,
            true_and, and_true]
          refine List.map_congr_left fun k hk ↦ ?_
          have hm : (σ p).limb 0 * addressOfIndex (off + k) ∈
              Ev.hintAddrs σ (.atom (.hint (.witness s (.heap p off len)))) := by
            simp only [Ev.hintAddrs, hintDest?, destHeap?, Option.bind_some]
            exact List.mem_map.mpr ⟨k, hk, rfl⟩
          rw [h _ hm]
      all_goals rfl
    all_goals rfl
  all_goals rfl

/-- A heap destination's words read the reader only at the hint's heap words. -/
theorem Dest.words_rd {h : Core.Hint} {d : Dest} (hd : hintDest? h = some d)
    (hr : ∀ a ∈ (Ev.atom (.hint h)).hintAddrs σ, rd a = rd' a) : d.words rd σ = d.words rd' σ := by
  cases d with
  | stack vs => rfl
  | heap p off len =>
    simp only [Dest.words]
    refine List.map_congr_left fun k hk ↦ ?_
    have hm : (σ p).limb 0 * addressOfIndex (off + k) ∈ Ev.hintAddrs σ (.atom (.hint h)) := by
      simp only [Ev.hintAddrs, hd, destHeap?, Option.bind_some]
      exact List.mem_map.mpr ⟨k, hk, rfl⟩
    rw [hr _ hm]

/-- **An event's exactness reads the reader only at its hint's heap words**, but a `log2Ceil`
over heap bits. -/
theorem Ev.exact_rd {e : Ev} (h : ∀ a ∈ e.hintAddrs σ, rd a = rd' a)
    (hl : ∀ a, e = .atom a → heapLog2 a = false) (hx : e.Exact rd σ) : e.Exact rd' σ := by
  rcases e with a | _ | _ | _
  · cases a
    case hint hh =>
      cases hh with
      | witness => trivial
      | alloc => trivial
      | allocDyn => trivial
      | bits v start nbits d =>
        have hd := Dest.words_rd (h := .bits v start nbits d) rfl h
        simp only [Ev.Exact, Atom.Exact, Core.Hint.Exact] at hx ⊢
        rw [← hd, hx]
      | bitsExp v nbits d =>
        have hd := Dest.words_rd (h := .bitsExp v nbits d) rfl h
        obtain ⟨n, h1, h2, h3⟩ := hx
        exact ⟨n, h1, h2, by rw [← hd, h3]⟩
      | digitsExp v nbits ndigits digitBits start sc d =>
        have hd := Dest.words_rd (h := .digitsExp v nbits ndigits digitBits start sc d) rfl h
        obtain ⟨n, st, h1, h2, h3, h4⟩ := hx
        exact ⟨n, st, h1, h2, h3, by rw [← hd, h4]⟩
      | windowsExp v start width count d =>
        have hd := Dest.words_rd (h := .windowsExp v start width count d) rfl h
        simp only [Ev.Exact, Atom.Exact, Core.Hint.Exact] at hx ⊢
        rw [← hd, hx]
      | limbs => exact hx
      | log2Ceil b nbits floor dst =>
        cases b with
        | stack ws => exact hx
        | heap p off len => exact absurd (hl _ rfl) (by simp [heapLog2])
      | inverse => exact hx
    all_goals trivial
  all_goals trivial

theorem splice_rd : ∀ {es : List Ev} (ks : List (List Pop)), (∀ e ∈ es, ∀ a ∈ e.hintAddrs σ, rd a = rd' a) →
    splice rd σ es ks = splice rd' σ es ks
  | [], _, _ => rfl
  | .atom a :: es, ks, h => by
    rw [splice, splice, splice_rd ks fun e he ↦ h e (List.mem_cons_of_mem _ he)]
    exact congrArg (· ++ _) (Ev.pops_rd (e := .atom a) (h _ List.mem_cons_self))
  | .inK _ :: es, ks, h => by
    rw [splice, splice, splice_rd ks fun e he ↦ h e (List.mem_cons_of_mem _ he)]
  | .call .. :: es, ks, h => by
    rw [splice, splice, splice_rd ks.tail fun e he ↦ h e (List.mem_cons_of_mem _ he)]
  | .skip .. :: es, ks, h => by
    rw [splice, splice, splice_rd ks.tail fun e he ↦ h e (List.mem_cons_of_mem _ he)]

variable {P : Core.Program} {fs : FnId → ℕ} {lp : FnId → Bool} {H : Memory.Inst → ℕ → E × E}

/-- What the reader change needs of an instance: the same words at its hints' heap words, and no
`log2Ceil` over heap bits on its path. -/
def RdOk (P : Core.Program) (rd rd' : Reader) (I : Memory.Inst) : Prop :=
  (∀ a ∈ I.hintAddrs P, rd a = rd' a) ∧ ∀ a, Ev.atom a ∈ I.t.events P → heapLog2 a = false

theorem rdOk_node {I : Memory.Inst} {f : FnId} {σ' : Val} {bufs : List ℕ} {kids : List Tree}
    (ht : I.t = .node f σ' bufs kids) (h : RdOk P rd rd' I) :
    ∀ e ∈ I.t.events P, ∀ a ∈ e.hintAddrs σ', rd a = rd' a := by
  intro e he a ha
  refine h.1 a ?_
  unfold Memory.Inst.hintAddrs
  rw [ht]
  exact List.mem_flatMap.mpr ⟨e, ht ▸ he, ha⟩

mutual
/-- **A tree's pops read the reader only at its instances' hints' heap words.** -/
theorem pops_rd : ∀ (t : Tree) (p : ℕ × ℕ) (hdr : E × E),
    (∀ I ∈ t.insts fs lp H p hdr, RdOk P rd rd' I) → t.pops P rd = t.pops P rd'
  | .node f σ bufs kids, p, hdr, h => by
    rw [insts_node] at h
    have h0 := h _ List.mem_cons_self
    rw [Tree.pops, Tree.pops, popsKids_rd kids _ _ _ length_kidPos_kids
      fun I hI ↦ h I (List.mem_cons_of_mem _ hI)]
    exact splice_rd _ (rdOk_node rfl h0)
  | .phantom .., _, _, _ => by rw [Tree.pops, Tree.pops]

/-- `pops_rd` for the callees. -/
theorem popsKids_rd : ∀ (ks : List Tree) (J : Memory.Inst) (j : ℕ) (ps : List (ℕ × ℕ)), ps.length = ks.length →
    (∀ I ∈ Tree.instsKids fs lp H J j ps ks, RdOk P rd rd' I) → Tree.popsKids P rd ks = Tree.popsKids P rd' ks
  | [], _, _, _, _, _ => by rw [Tree.popsKids, Tree.popsKids]
  | _ :: _, _, _, [], hl, _ => by simp at hl
  | k :: ks, J, j, p :: ps, hl, h => by
    rw [instsKids_cons] at h
    rw [Tree.popsKids, Tree.popsKids,
      pops_rd k p _ fun I hI ↦ h I (List.mem_append_left _ hI),
      popsKids_rd ks J (j + 1) ps (by simpa using hl) fun I hI ↦ h I (List.mem_append_right _ hI)]
end

mutual
/-- **A tree's exactness reads the reader only at its instances' hints' heap words**, none of
them reading heap bits for a `log2Ceil`. -/
theorem exact_rd : ∀ (t : Tree) (p : ℕ × ℕ) (hdr : E × E),
    (∀ I ∈ t.insts fs lp H p hdr, RdOk P rd rd' I) → t.Exact P rd → t.Exact P rd'
  | .node f σ bufs kids, p, hdr, h, hx => by
    rw [insts_node] at h
    have h0 := h _ List.mem_cons_self
    rw [Tree.Exact] at hx ⊢
    exact ⟨fun e he ↦ Ev.exact_rd (rdOk_node rfl h0 e he)
        (fun a hea ↦ h0.2 a (hea ▸ he)) (hx.1 e he),
      exactKids_rd kids _ _ _ length_kidPos_kids (fun I hI ↦ h I (List.mem_cons_of_mem _ hI)) hx.2⟩
  | .phantom .., _, _, _, _ => by rw [Tree.Exact]; trivial

/-- `exact_rd` for the callees. -/
theorem exactKids_rd : ∀ (ks : List Tree) (J : Memory.Inst) (j : ℕ) (ps : List (ℕ × ℕ)), ps.length = ks.length →
    (∀ I ∈ Tree.instsKids fs lp H J j ps ks, RdOk P rd rd' I) → Tree.ExactKids P rd ks →
      Tree.ExactKids P rd' ks
  | [], _, _, _, _, _, _ => by rw [Tree.ExactKids]; trivial
  | _ :: _, _, _, [], hl, _, _ => by simp at hl
  | k :: ks, J, j, p :: ps, hl, h, hx => by
    rw [instsKids_cons] at h
    rw [Tree.ExactKids] at hx ⊢
    exact ⟨exact_rd k p _ (fun I hI ↦ h I (List.mem_append_left _ hI)) hx.1,
      exactKids_rd ks J (j + 1) ps (by simpa using hl) (fun I hI ↦ h I (List.mem_append_right _ hI)) hx.2⟩
end

end Reader

/-! ## The extension words -/

variable {κ₀ : ℕ} {W : World κ₀}

/-- **`ExecHyps.ext` from the run's own memory**: a run with `RunHyps` on `M`, its heap hints in its
data or `main`'s header, no `log2Ceil` over heap bits on its paths, exact on `M` and its pops on `M`
the streams; the words its hints write, read off `M`. -/
theorem ext_of_run (hW : W.Compiled) (hC : ∀ tf ∈ W.p, FnConds W tf) {hdr : E × E} {T : Tree}
    {M : MemoryImage (logMem (T.total W.fsB))} (hR : RunHyps W hdr T M)
    (hhint : T.HintsIn W.core W.fsB W.cellB (fun i => i < 2) (0, T.block W.fsB W.core.loop))
    (hlog : ∀ I ∈ honestInsts W.core W.fsB W.hdrB hdr T, ∀ a, Ev.atom a ∈ I.t.events W.core →
      heapLog2 a = false)
    (hx : T.Exact W.core M.read) {streams : List (String × List (List E))}
    (hst : StreamsOf (T.pops W.core M.read) streams) :
    ∃ X : List Write, (∀ q ∈ X, (∃ i, q.1 = addressOfIndex i ∧
      (T.Data W.core W.fsB W.cellB (0, T.block W.fsB W.core.loop) i ∨ i < 2)) ∧ M.read q.1 = some q.2) ∧
    ∀ ν (rd : Reader), HonestX W.core W.fsB W.hdrB W.cellsB hdr (reT W T ν) rd [] [] X →
      (reT W T ν).Exact W.core (honestXT W hdr T ν X).read ∧
      StreamsOf ((reT W T ν).pops W.core (honestXT W hdr T ν X).read) streams := by
  have hd := dischargeHyps_core hW hC (hdrB_keeps W) hR.valid hR.bufs hR.placed hR.loads hR.hdr0 hR.hdr1 hR.size
    hR.eqns
  have hle := le_two_pow_logMem (T.total W.fsB)
  -- each hint word: a word of the data or the header, which `M` holds
  have hA : ∀ a ∈ hintWords W.core W.fsB W.hdrB hdr T, ∃ i, a = addressOfIndex i ∧
      (T.Data W.core W.fsB W.cellB (0, T.block W.fsB W.core.loop) i ∨ i < 2) ∧ i < T.total W.fsB := by
    intro a ha
    obtain ⟨I, hI, haI⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, rfl, hdi⟩ := hints_insts T _ _ hdr hhint I hI a haI
    refine ⟨i, rfl, hdi, ?_⟩
    rcases hdi with hdi | hdi
    · exact hd.data_lt hdi
    · have := hd.two_le_total; omega
  have hM : ∀ a ∈ hintWords W.core W.fsB W.hdrB hdr T, ∃ w, M.read a = some w := by
    intro a ha
    obtain ⟨i, rfl, -, hi⟩ := hA a ha
    exact ⟨_, MemoryImage.read_gpow hd.lt_64 M ⟨i, by omega⟩⟩
  refine ⟨readerWrites M.read (hintWords W.core W.fsB W.hdrB hdr T), fun q hq ↦ ?_, fun ν rd hX ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    obtain ⟨i, rfl, hdi, -⟩ := hA a ha
    obtain ⟨w, hw⟩ := hM _ ha
    exact ⟨⟨i, rfl, hdi⟩, by rw [hw]; rfl⟩
  -- the extension holds `M`'s word at each hint word
  have hag : ∀ a ∈ hintWords W.core W.fsB W.hdrB hdr T, M.read a = (honestXT W hdr T ν
      (readerWrites M.read (hintWords W.core W.fsB W.hdrB hdr T))).read a := by
    intro a ha
    obtain ⟨w, hw⟩ := hM a ha
    have := hX.read_X (List.mem_map.mpr ⟨a, ha, rfl⟩)
    rw [hw] at this ⊢
    exact this.symm
  have hok : ∀ I ∈ T.insts W.fsB W.core.loop W.hdrB (0, T.block W.fsB W.core.loop) hdr,
      RdOk W.core M.read (honestXT W hdr T ν (readerWrites M.read (hintWords W.core W.fsB W.hdrB hdr T))).read I :=
    fun I hI ↦ ⟨fun a ha ↦ hag a (List.mem_flatMap.mpr ⟨I, hI, ha⟩), hlog I hI⟩
  refine ⟨exact_retemp hd.fresh T _ (exact_rd T _ hdr hok hx), ?_⟩
  rw [pops_retemp hd.fresh T _, ← pops_rd T _ hdr hok]
  exact hst

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.ext_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.ext_of_run
