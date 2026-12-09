/-
  LeanVM.Guest.Memory.Twin

  Two trees of one shape (`Tree.Twin`): the same functions, buffers and callees, their valuations
  related node by node. Their instances correspond (`insts_twin`), at the same frames and headers, and
  so do the re-chosen temporaries (`twin_retemp`) and two re-tokenings of one tree with creators
  (`twin_toTree`).
-/

module

public import LeanVM.Guest.Memory.Retok

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

variable (S : Bool → FnId → Val → Val → Prop)

mutual
/-- **Two trees of one shape**, the valuations of each node and phantom related by `S`. -/
def Tree.Twin : Tree → Tree → Prop
  | .node f σ b ks, .node f' σ' b' ks' => f' = f ∧ b' = b ∧ S true f σ σ' ∧ Tree.TwinKids ks ks'
  | .phantom f σ, .phantom f' σ' => f' = f ∧ S false f σ σ'
  | _, _ => False

/-- `Tree.Twin` of the callees, in order. -/
def Tree.TwinKids : List Tree → List Tree → Prop
  | [], [] => True
  | k :: ks, k' :: ks' => k.Twin k' ∧ Tree.TwinKids ks ks'
  | _, _ => False
end

/-- **Two instances of one shape**: twin trees at the same frame, region, header, callees' frames and
buffers. -/
def Inst.Twin (I I' : Inst) : Prop :=
  I.t.Twin S I'.t ∧ I'.fp = I.fp ∧ I'.cur = I.cur ∧ I'.hdr = I.hdr ∧ I'.kidFps = I.kidFps ∧
    I'.bufBases = I.bufBases

mutual
/-- **A tree with creators**: a predicate of each node and phantom with its creators. -/
def CTree.Every (Q : Bool → FnId → Val → (V → ℕ) → Prop) : CTree → Prop
  | .node f σ ci _ kids => Q true f σ ci ∧ CTree.EveryKids Q kids
  | .phantom f σ ci => Q false f σ ci

/-- `CTree.Every` of each. -/
def CTree.EveryKids (Q : Bool → FnId → Val → (V → ℕ) → Prop) : List CTree → Prop
  | [] => True
  | k :: ks => k.Every Q ∧ CTree.EveryKids Q ks
end

variable {S}

theorem twin_node {f f' : FnId} {σ σ' : Val} {b b' : List ℕ} {ks ks' : List Tree} :
    (Tree.node f σ b ks).Twin S (.node f' σ' b' ks') ↔ f' = f ∧ b' = b ∧ S true f σ σ' ∧ Tree.TwinKids S ks ks' := by
  rw [Tree.Twin]

theorem twin_phantom {f f' : FnId} {σ σ' : Val} :
    (Tree.phantom f σ).Twin S (.phantom f' σ') ↔ f' = f ∧ S false f σ σ' := by
  rw [Tree.Twin]

theorem twinKids_cons {k k' : Tree} {ks ks' : List Tree} :
    Tree.TwinKids S (k :: ks) (k' :: ks') ↔ k.Twin S k' ∧ Tree.TwinKids S ks ks' := by
  rw [Tree.TwinKids]

theorem twin_name : ∀ {t t' : Tree}, t.Twin S t' → t'.name = t.name
  | .node .., .node .., h => by rw [twin_node] at h; rw [Tree.name, Tree.name, h.1]
  | .phantom .., .phantom .., h => by rw [twin_phantom] at h; rw [Tree.name, Tree.name, h.1]
  | .node .., .phantom .., h => absurd h (by simp [Tree.Twin])
  | .phantom .., .node .., h => absurd h (by simp [Tree.Twin])

theorem twin_fsz {fs : FnId → ℕ} : ∀ {t t' : Tree}, t.Twin S t' → t'.fsz fs = t.fsz fs
  | .node .., .node .., h => by rw [twin_node] at h; rw [Tree.fsz, Tree.fsz, h.1]
  | .phantom .., .phantom .., h => by rw [twin_phantom] at h; rw [Tree.fsz, Tree.fsz, h.1]
  | .node .., .phantom .., h => absurd h (by simp [Tree.Twin])
  | .phantom .., .node .., h => absurd h (by simp [Tree.Twin])

section Sz

variable {fs : FnId → ℕ} {lp : FnId → Bool}

mutual
theorem twin_sz : ∀ {t t' : Tree}, t.Twin S t' → t'.sz fs lp = t.sz fs lp
  | .node f σ b ks, .node f' σ' b' ks', h => by
      rw [twin_node] at h
      obtain ⟨rfl, rfl, -, hk⟩ := h
      rw [Tree.sz, Tree.sz, total_node, total_node, block_node, block_node,
        ← sum_map_sz (lp := lp), ← sum_map_sz (lp := lp) ks, twinKids_map_sz hk]
  | .phantom f σ, .phantom f' σ', h => by
      rw [twin_phantom] at h
      obtain ⟨rfl, -⟩ := h
      simp only [Tree.sz]
      rw [Tree.total, Tree.total, block_phantom, block_phantom]
  | .node .., .phantom .., h => absurd h (by simp [Tree.Twin])
  | .phantom .., .node .., h => absurd h (by simp [Tree.Twin])

theorem twinKids_map_sz : ∀ {ks ks' : List Tree}, Tree.TwinKids S ks ks' →
    ks'.map (Tree.sz fs lp) = ks.map (Tree.sz fs lp)
  | [], [], _ => rfl
  | k :: ks, k' :: ks', h => by
      rw [twinKids_cons] at h
      rw [List.map_cons, List.map_cons, twin_sz h.1, twinKids_map_sz h.2]
  | [], _ :: _, h => absurd h (by simp [Tree.TwinKids])
  | _ :: _, [], h => absurd h (by simp [Tree.TwinKids])
end

theorem twin_total {t t' : Tree} (h : t.Twin S t') : t'.total fs = t.total fs :=
  congrArg Prod.fst (twin_sz (lp := fun _ => false) h)

theorem twin_block {t t' : Tree} (h : t.Twin S t') : t'.block fs lp = t.block fs lp :=
  congrArg Prod.snd (twin_sz h)

end Sz

/-! ## Instances -/

section Insts

variable {fs : FnId → ℕ} {lp : FnId → Bool} {H H' : Inst → ℕ → E × E}

mutual
/-- **The instances of twin trees correspond**, at the same frames, when the headers of twin instances'
callees agree. -/
theorem insts_twin (hH : ∀ I I' i, Inst.Twin S I I' → H' I' i = H I i) :
    ∀ (t t' : Tree) (pos : ℕ × ℕ) (hdr : E × E), t.Twin S t' →
      ∀ I ∈ t.insts fs lp H pos hdr, ∃ I' ∈ t'.insts fs lp H' pos hdr, Inst.Twin S I I'
  | .node f σ b ks, .node f' σ' b' ks', pos, hdr, h, I, hI => by
      have h0 := h
      rw [twin_node] at h
      obtain ⟨hf, hb, -, hk⟩ := h
      subst f' b'
      rw [insts_node, List.mem_cons] at hI
      have hm := twinKids_map_sz (fs := fs) (lp := lp) hk
      set J : Inst := ⟨.node f σ b ks, pos.1, pos.2, hdr,
        (kidPos fs lp pos f b (ks.map (Tree.sz fs lp))).map Prod.fst, bases pos.2 b⟩ with hJ
      set J' : Inst := ⟨.node f σ' b ks', pos.1, pos.2, hdr,
        (kidPos fs lp pos f b (ks.map (Tree.sz fs lp))).map Prod.fst, bases pos.2 b⟩ with hJ'
      have hJJ : Inst.Twin S J J' := ⟨h0, rfl, rfl, rfl, rfl, rfl⟩
      rcases hI with rfl | hI
      · exact ⟨J', by rw [insts_node, hm]; exact List.mem_cons_self, hJJ⟩
      · obtain ⟨I', hI', hT⟩ := instsKids_twin hH ks ks' _ J J' 0 hk hJJ I hI
        refine ⟨I', ?_, hT⟩
        rw [insts_node, hm]
        exact List.mem_cons_of_mem _ hI'
  | .phantom f σ, .phantom f' σ', pos, hdr, h, I, hI => by
      have h0 := h
      rw [twin_phantom] at h
      obtain ⟨hf, -⟩ := h
      subst f'
      rw [insts_phantom, List.mem_singleton] at hI
      subst hI
      exact ⟨⟨.phantom f σ', pos.1, pos.2, hdr, [], []⟩, by rw [insts_phantom]; exact List.mem_singleton_self _,
        h0, rfl, rfl, rfl, rfl, rfl⟩
  | .node .., .phantom .., _, _, h, _, _ => absurd h (by simp [Tree.Twin])
  | .phantom .., .node .., _, _, h, _, _ => absurd h (by simp [Tree.Twin])

/-- `insts_twin` for the callees at `ps`. -/
theorem instsKids_twin (hH : ∀ I I' i, Inst.Twin S I I' → H' I' i = H I i) :
    ∀ (ks ks' : List Tree) (ps : List (ℕ × ℕ)) (J J' : Inst) (j : ℕ), Tree.TwinKids S ks ks' → Inst.Twin S J J' →
      ∀ I ∈ Tree.instsKids fs lp H J j ps ks, ∃ I' ∈ Tree.instsKids fs lp H' J' j ps ks', Inst.Twin S I I'
  | [], _, _, _, _, _, _, _, I, hI => by rw [instsKids_nil] at hI; exact (List.not_mem_nil hI).elim
  | _ :: _, _, [], _, _, _, _, _, I, hI => by rw [instsKids_nil_left] at hI; exact (List.not_mem_nil hI).elim
  | k :: ks, k' :: ks', p :: ps, J, J', j, hk, hJ, I, hI => by
      rw [twinKids_cons] at hk
      rw [instsKids_cons, List.mem_append] at hI
      rw [instsKids_cons]
      rcases hI with hI | hI
      · obtain ⟨I', hI', h⟩ := insts_twin hH k k' p (H J j) hk.1 I hI
        rw [hH J J' j hJ]
        exact ⟨I', List.mem_append_left _ hI', h⟩
      · obtain ⟨I', hI', h⟩ := instsKids_twin hH ks ks' ps J J' (j + 1) hk.2 hJ I hI
        exact ⟨I', List.mem_append_right _ hI', h⟩
  | _ :: _, [], _ :: _, _, _, _, hk, _, _, _ => absurd hk (by simp [Tree.TwinKids])
end

end Insts

/-! ## Symmetry, re-choices -/

mutual
theorem twin_flip : ∀ {t t' : Tree}, t.Twin S t' → t'.Twin (fun b f σ σ' => S b f σ' σ) t
  | .node f σ b ks, .node f' σ' b' ks', h => by
      rw [twin_node] at h
      obtain ⟨rfl, rfl, hs, hk⟩ := h
      rw [twin_node]
      exact ⟨rfl, rfl, hs, twinKids_flip hk⟩
  | .phantom f σ, .phantom f' σ', h => by
      rw [twin_phantom] at h
      obtain ⟨rfl, hs⟩ := h
      rw [twin_phantom]
      exact ⟨rfl, hs⟩
  | .node .., .phantom .., h => absurd h (by simp [Tree.Twin])
  | .phantom .., .node .., h => absurd h (by simp [Tree.Twin])

theorem twinKids_flip : ∀ {ks ks' : List Tree}, Tree.TwinKids S ks ks' →
    Tree.TwinKids (fun b f σ σ' => S b f σ' σ) ks' ks
  | [], [], _ => by rw [Tree.TwinKids]; trivial
  | k :: ks, k' :: ks', h => by
      rw [twinKids_cons] at h
      rw [twinKids_cons]
      exact ⟨twin_flip h.1, twinKids_flip h.2⟩
  | [], _ :: _, h => absurd h (by simp [Tree.TwinKids])
  | _ :: _, [], h => absurd h (by simp [Tree.TwinKids])
end

theorem instTwin_flip {I I' : Inst} (h : Inst.Twin S I I') : Inst.Twin (fun b f σ σ' => S b f σ' σ) I' I :=
  ⟨twin_flip h.1, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

section Retemp

variable {P : Core.Program} {fs : FnId → ℕ} {ν ν' : ℕ → FnId → Val → V → E} {S' : Bool → FnId → Val → Val → Prop}

mutual
/-- **Twin trees with their temporaries re-chosen** are twins, the re-chosen valuations of twin nodes
related. -/
theorem twin_retemp (hn : ∀ fp f σ σ', S true f σ σ' → S' true f (retempVal P ν fp f σ) (retempVal P ν' fp f σ'))
    (hp : ∀ f σ σ', S false f σ σ' → S' false f σ σ') :
    ∀ (t t' : Tree) (pos : ℕ × ℕ), t.Twin S t' → (t.retemp P fs ν pos).Twin S' (t'.retemp P fs ν' pos)
  | .node f σ b ks, .node f' σ' b' ks', pos, h => by
      rw [twin_node] at h
      obtain ⟨rfl, rfl, hs, hk⟩ := h
      rw [retemp_node, retemp_node, twin_node, twinKids_map_sz hk]
      exact ⟨rfl, rfl, hn _ _ _ _ hs, twinKids_retemp hn hp ks ks' _ (by rw [length_kidPos, List.length_map]) hk⟩
  | .phantom f σ, .phantom f' σ', pos, h => by
      rw [twin_phantom] at h
      obtain ⟨rfl, hs⟩ := h
      rw [retemp_phantom, retemp_phantom, twin_phantom]
      exact ⟨rfl, hp _ _ _ hs⟩
  | .node .., .phantom .., _, h => absurd h (by simp [Tree.Twin])
  | .phantom .., .node .., _, h => absurd h (by simp [Tree.Twin])

theorem twinKids_retemp (hn : ∀ fp f σ σ', S true f σ σ' → S' true f (retempVal P ν fp f σ) (retempVal P ν' fp f σ'))
    (hp : ∀ f σ σ', S false f σ σ' → S' false f σ σ') :
    ∀ (ks ks' : List Tree) (ps : List (ℕ × ℕ)), ps.length = ks.length → Tree.TwinKids S ks ks' →
      Tree.TwinKids S' (Tree.retempKids P fs ν ps ks) (Tree.retempKids P fs ν' ps ks')
  | [], [], ps, _, _ => by rw [retempKids_nil, retempKids_nil, Tree.TwinKids]; trivial
  | k :: ks, k' :: ks', [], hl, _ => absurd hl (by simp)
  | k :: ks, k' :: ks', p :: ps, hl, h => by
      rw [twinKids_cons] at h
      rw [retempKids_cons, retempKids_cons, twinKids_cons]
      exact ⟨twin_retemp hn hp k k' p h.1, twinKids_retemp hn hp ks ks' ps (by simpa using hl) h.2⟩
  | [], _ :: _, _, _, h => absurd h (by simp [Tree.TwinKids])
  | _ :: _, [], _, _, h => absurd h (by simp [Tree.TwinKids])

end

mutual
/-- A weaker relation of the valuations. -/
theorem twin_mono (hp : ∀ b f σ σ', S b f σ σ' → S' b f σ σ') : ∀ {t t' : Tree}, t.Twin S t' → t.Twin S' t'
  | .node f σ b ks, .node f' σ' b' ks', h => by
      rw [twin_node] at h ⊢
      exact ⟨h.1, h.2.1, hp _ _ _ _ h.2.2.1, twinKids_mono hp h.2.2.2⟩
  | .phantom f σ, .phantom f' σ', h => by
      rw [twin_phantom] at h ⊢
      exact ⟨h.1, hp _ _ _ _ h.2⟩
  | .node .., .phantom .., h => absurd h (by simp [Tree.Twin])
  | .phantom .., .node .., h => absurd h (by simp [Tree.Twin])

theorem twinKids_mono (hp : ∀ b f σ σ', S b f σ σ' → S' b f σ σ') :
    ∀ {ks ks' : List Tree}, Tree.TwinKids S ks ks' → Tree.TwinKids S' ks ks'
  | [], [], _ => by rw [Tree.TwinKids]; trivial
  | k :: ks, k' :: ks', h => by
      rw [twinKids_cons] at h ⊢
      exact ⟨twin_mono hp h.1, twinKids_mono hp h.2⟩
  | [], _ :: _, h => absurd h (by simp [Tree.TwinKids])
  | _ :: _, [], h => absurd h (by simp [Tree.TwinKids])
end

end Retemp

section ToTree

variable {tk : FnId → V → Bool} {W W' : ℕ → E} {Q : Bool → FnId → Val → (V → ℕ) → Prop}

mutual
/-- **Two re-tokenings of one tree with creators are twins**, related where each node's creators are. -/
theorem twin_toTree (hQ : ∀ b f σ ci, Q b f σ ci → S b f (tokVal tk W f σ ci) (tokVal tk W' f σ ci)) :
    ∀ c : CTree, c.Every Q → (c.toTree tk W).Twin S (c.toTree tk W')
  | .node f σ ci b ks, h => by
      rw [CTree.Every] at h
      rw [toTree_node, toTree_node, twin_node]
      exact ⟨rfl, rfl, hQ _ _ _ _ h.1, twinKids_toTree hQ ks h.2⟩
  | .phantom f σ ci, h => by
      rw [CTree.Every] at h
      rw [toTree_phantom, toTree_phantom, twin_phantom]
      exact ⟨rfl, hQ _ _ _ _ h⟩

theorem twinKids_toTree (hQ : ∀ b f σ ci, Q b f σ ci → S b f (tokVal tk W f σ ci) (tokVal tk W' f σ ci)) :
    ∀ cs : List CTree, CTree.EveryKids Q cs →
      Tree.TwinKids S (cs.map (CTree.toTree tk W)) (cs.map (CTree.toTree tk W'))
  | [], _ => by rw [List.map_nil, List.map_nil, Tree.TwinKids]; trivial
  | c :: cs, h => by
      rw [CTree.EveryKids] at h
      rw [List.map_cons, List.map_cons, twinKids_cons]
      exact ⟨twin_toTree hQ c h.1, twinKids_toTree hQ cs h.2⟩
end

end ToTree

end

end LeanVM.Guest.Memory
