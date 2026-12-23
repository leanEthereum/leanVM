module

public import Elf.X64.Sym.Cfg.At2

/-!
# A cut re-anchored at other memory

Between two of a call's segments other threads write shared memory: the machine stands at a cut, its
registers and its own frame unchanged, its memory another (`d'`). `At2.reanchor`: a cut whose template reads
no memory (`symFree`: its registers, words, aliases and bounds) holds at `d'` for the entry state `m0` with
its memory `d'`, when `d'` keeps every byte that was data memory, agrees with the old memory on the template's
words and holds the return address at the entry's stack pointer, given the new frame's outer and born
conditions and facts. The ghosts stay. `At2.reanchorAt`: the same with an entry memory `dA` other than `d'`,
agreeing with it outside the new frame's outer memory and heap part. `At2.drift`: the same entry and outer
memory, the memory changed only in the cut's dirty ranges.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

mutual
/-- A symbolic value that reads no memory. -/
def symFree : Sym → Bool
  | .load .. | .loadx .. => false
  | .bin _ _ a b => symFree a && symFree b
  | .un _ _ a => symFree a
  | .tern _ _ a b c => symFree a && symFree b && symFree c
  | .ite c a b => sboolFree c && symFree a && symFree b
  | _ => true

/-- A symbolic boolean that reads no memory. -/
def sboolFree : SBool → Bool
  | .not b => sboolFree b
  | .and b c | .or b c | .beq b c => sboolFree b && sboolFree c
  | .ite c a b => sboolFree c && sboolFree a && sboolFree b
  | .cmp _ _ a b => symFree a && symFree b
  | .msb _ a => symFree a
  | _ => true
end

section
variable [Kraken.Labels] {env : Env} {d : DataMem}

mutual
/-- A value that reads no memory is the same whatever the memory. -/
theorem symFree_eval : ∀ {s : Sym}, symFree s = true → s.eval { env with mem0 := d } = s.eval env
  | .lit _, _ | .reg _, _ | .var _, _ | .ptr _ _, _ | .label _, _ | .retAddr, _ | .vreg _ _, _ => rfl
  | .load .., h | .loadx .., h => by simp [symFree] at h
  | .bin op w a b, h => by
    simp only [symFree, Bool.and_eq_true] at h
    show op.apply w _ _ = op.apply w _ _
    rw [symFree_eval h.1, symFree_eval h.2]
  | .un op w a, h => by
    simp only [symFree] at h
    show op.apply w _ = op.apply w _
    rw [symFree_eval h]
  | .tern op w a b c, h => by
    simp only [symFree, Bool.and_eq_true] at h
    show op.apply w _ _ _ = op.apply w _ _ _
    rw [symFree_eval h.1.1, symFree_eval h.1.2, symFree_eval h.2]
  | .ite c a b, h => by
    simp only [symFree, Bool.and_eq_true] at h
    show (if c.eval _ then a.eval _ else b.eval _) = if c.eval _ then a.eval _ else b.eval _
    rw [sboolFree_eval h.1.1, symFree_eval h.1.2, symFree_eval h.2]

/-- A boolean that reads no memory is the same whatever the memory. -/
theorem sboolFree_eval : ∀ {b : SBool}, sboolFree b = true → b.eval { env with mem0 := d } = b.eval env
  | .lit _, _ | .flagCF, _ | .flagZF, _ | .flagSF, _ | .flagOF, _ => rfl
  | .not b, h => by
    simp only [sboolFree] at h
    show (!b.eval _) = !b.eval _
    rw [sboolFree_eval h]
  | .and b c, h => by
    simp only [sboolFree, Bool.and_eq_true] at h
    show (b.eval _ && c.eval _) = (b.eval _ && c.eval _)
    rw [sboolFree_eval h.1, sboolFree_eval h.2]
  | .or b c, h => by
    simp only [sboolFree, Bool.and_eq_true] at h
    show (b.eval _ || c.eval _) = (b.eval _ || c.eval _)
    rw [sboolFree_eval h.1, sboolFree_eval h.2]
  | .beq b c, h => by
    simp only [sboolFree, Bool.and_eq_true] at h
    show (b.eval _ == c.eval _) = (b.eval _ == c.eval _)
    rw [sboolFree_eval h.1, sboolFree_eval h.2]
  | .ite c a b, h => by
    simp only [sboolFree, Bool.and_eq_true] at h
    show (if c.eval _ then a.eval _ else b.eval _) = if c.eval _ then a.eval _ else b.eval _
    rw [sboolFree_eval h.1.1, sboolFree_eval h.1.2, sboolFree_eval h.2]
  | .cmp op w a b, h => by
    simp only [sboolFree, Bool.and_eq_true] at h
    show op.apply w _ _ = op.apply w _ _
    rw [symFree_eval h.1, symFree_eval h.2]
  | .msb w a, h => by
    simp only [sboolFree] at h
    show (low w (a.eval _)).msb = (low w (a.eval _)).msb
    rw [symFree_eval h]
end

end

/-- A key `lookup` finds is a key of the list. -/
theorem mem_of_lookup {α β : Type} [BEq α] (heq : ∀ a b : α, (a == b) = true → a = b) {a : α} {b : β} :
    ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by cases h
  | (a', b') :: l, h => by
    unfold List.lookup at h
    split at h
    · rename_i he
      cases h
      rw [heq _ _ he]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup heq h)

/-- A template whose registers, words, aliases and bounds read no memory. -/
def MemFree (C : Cut2) : Prop :=
  (∀ p ∈ C.regs, symFree p.2 = true) ∧ (∀ w ∈ C.words, symFree w.v = true) ∧
    (∀ q ∈ C.aliases, symFree q.1 = true) ∧ (∀ q ∈ C.bounds, symFree q.1 = true) ∧ C.vregs = []

instance (C : Cut2) : Decidable (MemFree C) := by unfold MemFree; infer_instance

section
variable [Host] {k fsz : Nat} {m0 : MachineData} {Out Out' : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {C : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A cut at other memory, from another anchor**: a template that reads no memory (`hC`) holds at `d'` for
the entry state `m0` with the entry's memory `dA`, when `d'` keeps the old memory's data memory and `dA`'s,
agrees with `dA` outside the new frame's outer memory and heap part (a byte the cut's own run changed, as
the block's flag a claim set, stays outer), agrees with the old memory on the template's words, and `dA`
holds the return address at the entry's stack pointer, given the new frame's outer and born conditions and
facts. -/
theorem At2.reanchorAt (hA : At2 k m0 fsz Out H C P g st) (hC : MemFree C) {dA d' : DataMem}
    (hk : Kept st.data.dmem d') (hkA : Kept dA d')
    (hfr : SameOutside dA d' fun a => H' g a ∨ Out' a)
    (hag : ∀ w ∈ C.words, ∀ i < w.n,
      d'.get? ((C.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
        st.data.dmem.get? ((C.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)))
    (hret : word dA (rspOf m0) = g 16)
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (C.regions g)[r]? = some (b, n) →
      r ∉ C.born → ∀ i < n, ¬Out' (b + BitVec.ofNat 64 i))
    (hborn : ∀ r ∈ C.born, ∀ b n, (C.regions g)[r]? = some (b, n) → ∀ i < n,
      Out' (b + BitVec.ofNat 64 i) ∨ dA.get? (b + BitVec.ofNat 64 i) = none)
    (hP : P' g { st.data with dmem := d' }) :
    At2 k { m0 with dmem := dA } fsz Out' H' C P' g ⟨{ st.data with dmem := d' }, st.pc⟩ := by
  obtain ⟨hregs, hwords, hal, hbd, hvr⟩ := hC
  have henv : C.envAt k g { st.data with dmem := d' } = { C.envAt k g st.data with mem0 := d' } := rfl
  have hm := hA.m
  have hwf := hA.wf
  refine ⟨hA.pc, ⟨hA.fixed.regs, hret.symm, hA.fixed.base⟩, ?_, ?_, hkA,
    fun a ha => hfr a fun h => ha (.inr (h.elim (.inl) (.inr ∘ .inl))), hout, hborn, hP⟩
  · rw [henv]
    exact ⟨hwf.noWrap, fun r b n h i hi => hk _ (hwf.mapped r b n h i hi), hwf.disjointOf⟩
  · rw [henv]
    refine
      { regs := fun r v h => ?_
        flags := ?_
        regions := hm.regions
        mem := fun _ _ _ _ _ _ => rfl
        labels := hm.labels
        bounds := fun x n h => ?_
        aliases := fun x r o h => ?_
        outside := fun _ _ => rfl
        known := fun w hw i hi => ?_
        roRegions := hm.roRegions
        vregs := fun r ls h => ?_
        df := hm.df }
    · have hv := hm.regs r v h
      have hf : symFree v = true := by
        change (init (C.rs.map (·.2)) C.regs C.labels C.bounds C.aliases).reg r = some v at h
        unfold SState.reg init at h
        rw [allRegs_map_getElem?] at h
        cases hl : C.regs.lookup r with
        | none => rw [hl] at h; cases h; rfl
        | some u => rw [hl] at h; cases h; exact hregs _ (mem_of_lookup (fun _ _ => Reg64.eq_of_beq) hl)
      rw [symFree_eval hf]
      exact hv
    · obtain ⟨h1, h2, h3, h4⟩ := hm.flags
      exact ⟨fun b h => by cases h; exact h1 _ rfl, fun b h => by cases h; exact h2 _ rfl,
        fun b h => by cases h; exact h3 _ rfl, fun b h => by cases h; exact h4 _ rfl⟩
    · rw [symFree_eval (hbd _ h)]
      exact hm.bounds x n h
    · rw [symFree_eval (hal _ (mem_of_lookup (fun _ _ h => by simpa using h) h))]
      exact hm.aliases x r o h
    · show d'.get? ((C.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval { C.envAt k g st.data with mem0 := d' }) i)
      rw [symFree_eval (hwords w hw), hag w hw i hi]
      exact hm.known w hw i hi
    · change vlookup r C.vregs = some ls at h
      rw [hvr] at h
      cases h


/-- **A cut after a change in its dirty ranges**: a template that reads no memory (`hC`) holds, for the same
entry and outer memory, at memory `d'` that keeps the old memory's data memory, agrees with it outside the
cut's dirty ranges and on the template's words, and meets the cut's facts. -/
theorem At2.drift (hA : At2 k m0 fsz Out H C P g st) (hC : MemFree C) {d' : DataMem}
    (hk : Kept st.data.dmem d')
    (hd : ∀ a, ¬ InLim (C.envAt k g st.data) C.dirty a → d'.get? a = st.data.dmem.get? a)
    (hag : ∀ w ∈ C.words, ∀ i < w.n,
      d'.get? ((C.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
        st.data.dmem.get? ((C.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)))
    (hP : P g { st.data with dmem := d' }) :
    At2 k m0 fsz Out H C P g ⟨{ st.data with dmem := d' }, st.pc⟩ := by
  have h := At2.reanchorAt hA hC (dA := m0.dmem) (Out' := Out)
    (H' := fun g' a => H g' a ∨ InLim (C.envAt k g' st.data) C.dirty a ∨ Unm m0 a) hk (hA.kept.trans hk)
    (fun a ha => by
      rw [hd a fun h => ha (.inl (.inr (.inl h)))]
      refine hA.frame a fun h => ?_
      rcases h with h | h | h | h
      · exact ha (.inl (.inr (.inl h)))
      · exact ha (.inl (.inl h))
      · exact ha (.inr h)
      · exact ha (.inl (.inr (.inr h))))
    hag hA.fixed.ret.symm hA.outer hA.born hP
  exact { h with
    frame := h.frame.mono fun a h => by
      rcases h with h | (h | h | h) | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr (.inr h))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h)) }

/-- **A cut at other memory**: `At2.reanchorAt` with the machine's memory `d'` as the entry's. -/
theorem At2.reanchor (hA : At2 k m0 fsz Out H C P g st) (hC : MemFree C) {d' : DataMem}
    (hk : Kept st.data.dmem d')
    (hag : ∀ w ∈ C.words, ∀ i < w.n,
      d'.get? ((C.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
        st.data.dmem.get? ((C.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)))
    (hret : word d' (rspOf m0) = g 16)
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (C.regions g)[r]? = some (b, n) →
      r ∉ C.born → ∀ i < n, ¬Out' (b + BitVec.ofNat 64 i))
    (hborn : ∀ r ∈ C.born, ∀ b n, (C.regions g)[r]? = some (b, n) → ∀ i < n,
      Out' (b + BitVec.ofNat 64 i) ∨ d'.get? (b + BitVec.ofNat 64 i) = none)
    (hP : P' g { st.data with dmem := d' }) :
    At2 k { m0 with dmem := d' } fsz Out' H' C P' g ⟨{ st.data with dmem := d' }, st.pc⟩ :=
  At2.reanchorAt hA hC hk (fun _ h => h) (fun _ _ => rfl) hag hret hout hborn hP
end

end

end ProverAsm.Commit.X64.Keep
