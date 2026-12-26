module

public import Elf.X64.Sym.Cfg.At2

/-!
# A cut's ghosts it does not use

A symbolic value that mentions no ghost `j` with `p j` (`avS p`) has the same value in two
environments whose ghosts differ only there (`avS_eval`). A state all of whose values do so
(`stAv p`) matches a machine in one environment when it does in the other (`Match.revar`), and so
does a cut (`At2.revar`): the cut's facts move to other ghosts, or to another entry state, when the
cut uses none of the ghosts that change.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

mutual

/-- The value mentions no ghost `j` with `p j`. -/
def avS (p : Nat → Bool) : Sym → Bool
  | .var i => !p i
  | .loadx _ _ i _ => avS p i
  | .bin _ _ a b => avS p a && avS p b
  | .un _ _ a => avS p a
  | .tern _ _ a b c => avS p a && avS p b && avS p c
  | .ite c a b => avB p c && avS p a && avS p b
  | _ => true

/-- The boolean mentions no ghost `j` with `p j`. -/
def avB (p : Nat → Bool) : SBool → Bool
  | .not b => avB p b
  | .and b c => avB p b && avB p c
  | .or b c => avB p b && avB p c
  | .beq b c => avB p b && avB p c
  | .ite c a b => avB p c && avB p a && avB p b
  | .cmp _ _ a b => avS p a && avS p b
  | .msb _ a => avS p a
  | _ => true

end

/-- Every value of the state mentions no ghost `j` with `p j`. -/
def stAv (p : Nat → Bool) (S : SState) : Bool :=
  S.regs.all (fun o => o.all (avS p)) &&
    [S.flags.cf, S.flags.zf, S.flags.sf, S.flags.of].all (fun o => o.all (avB p)) &&
    S.mem.all (fun w => avS p w.v) && S.bounds.all (fun q => avS p q.1) &&
    S.aliases.all (fun q => avS p q.1) && S.known.all (fun w => avS p w.v) &&
    S.vregs.all (fun q => q.2.all (avS p))

section
variable [Kraken.Labels] {E : Env} {v : Nat → BitVec 64} {p : Nat → Bool}

mutual

theorem avS_eval (hv : ∀ j, p j = false → v j = E.vars j) :
    ∀ s : Sym, avS p s = true → s.eval { E with vars := v } = s.eval E
  | .lit _, _ => rfl
  | .reg _, _ => rfl
  | .var i, h => by
    simp only [avS, Bool.not_eq_true'] at h
    exact hv i h
  | .ptr _ _, _ => rfl
  | .label _, _ => rfl
  | .load _ _ _, _ => rfl
  | .loadx r o i n, h => by
    simp only [avS] at h
    simp only [Sym.eval]
    rw [avS_eval hv i h]
    rfl
  | .retAddr, _ => rfl
  | .vreg _ _, _ => rfl
  | .bin op w a b, h => by
    simp only [avS, Bool.and_eq_true] at h
    simp only [Sym.eval]
    rw [avS_eval hv a h.1, avS_eval hv b h.2]
  | .un op w a, h => by
    simp only [avS] at h
    simp only [Sym.eval]
    rw [avS_eval hv a h]
  | .tern op w a b c, h => by
    simp only [avS, Bool.and_eq_true] at h
    simp only [Sym.eval]
    rw [avS_eval hv a h.1.1, avS_eval hv b h.1.2, avS_eval hv c h.2]
  | .ite c a b, h => by
    simp only [avS, Bool.and_eq_true] at h
    simp only [Sym.eval]
    rw [avB_eval hv c h.1.1, avS_eval hv a h.1.2, avS_eval hv b h.2]

theorem avB_eval (hv : ∀ j, p j = false → v j = E.vars j) :
    ∀ s : SBool, avB p s = true → s.eval { E with vars := v } = s.eval E
  | .lit _, _ => rfl
  | .not b, h => by
    simp only [avB] at h
    simp only [SBool.eval]
    rw [avB_eval hv b h]
  | .and b c, h => by
    simp only [avB, Bool.and_eq_true] at h
    simp only [SBool.eval]
    rw [avB_eval hv b h.1, avB_eval hv c h.2]
  | .or b c, h => by
    simp only [avB, Bool.and_eq_true] at h
    simp only [SBool.eval]
    rw [avB_eval hv b h.1, avB_eval hv c h.2]
  | .beq b c, h => by
    simp only [avB, Bool.and_eq_true] at h
    simp only [SBool.eval]
    rw [avB_eval hv b h.1, avB_eval hv c h.2]
  | .ite c a b, h => by
    simp only [avB, Bool.and_eq_true] at h
    simp only [SBool.eval]
    rw [avB_eval hv c h.1.1, avB_eval hv a h.1.2, avB_eval hv b h.2]
  | .cmp op w a b, h => by
    simp only [avB, Bool.and_eq_true] at h
    simp only [SBool.eval]
    rw [avS_eval hv a h.1, avS_eval hv b h.2]
  | .msb w a, h => by
    simp only [avB] at h
    simp only [SBool.eval]
    rw [avS_eval hv a h]
  | .flagCF, _ => rfl
  | .flagZF, _ => rfl
  | .flagSF, _ => rfl
  | .flagOF, _ => rfl

end

omit [Kraken.Labels] in
theorem findWrite_val {r i : Nat} :
    ∀ {ws : List Write} {x : Sym} {t : Nat}, findWrite r i ws = some (x, t) → ∃ w ∈ ws, w.v = x
  | [], _, _, h => by cases h
  | w :: ws, x, t, h => by
    rw [findWrite_cons] at h
    split at h
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨w, List.mem_cons_self .., rfl⟩
    · obtain ⟨w', hw', hx⟩ := findWrite_val h
      exact ⟨w', List.mem_cons_of_mem _ hw', hx⟩

omit [Kraken.Labels] in
theorem lookup_mem' {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} :
    ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by cases h
  | (a', b') :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i he
      obtain rfl := beq_iff_eq.mp he
      obtain rfl := Option.some.inj h
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_mem' h)

/-- **A match in other ghosts** that the state does not mention. -/
theorem Match.revar {S : SState} {d : MachineData} (hm : Match E S d) (h : stAv p S = true)
    (hv : ∀ j, p j = false → v j = E.vars j) : Match { E with vars := v } S d := by
  simp only [stAv, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hr, hf⟩, hmem⟩, hb⟩, ha⟩, hk⟩, hvr⟩ := h
  have hfl : ∀ o ∈ [S.flags.cf, S.flags.zf, S.flags.sf, S.flags.of], ∀ b, o = some b →
      b.eval { E with vars := v } = b.eval E := fun o ho b hb => by
    have := hf o ho
    rw [hb] at this
    exact avB_eval hv b (by simpa using this)
  obtain ⟨f1, f2, f3, f4⟩ := hm.flags
  exact {
    regs := fun r x hx => by
      rw [hm.regs r x hx]
      refine (avS_eval hv x ?_).symm
      have hmem' : some x ∈ S.regs := by
        unfold SState.reg at hx
        cases h' : S.regs[r.idx]? with
        | none => rw [h'] at hx; cases hx
        | some o => rw [h'] at hx; cases hx; exact List.mem_of_getElem? h'
      simpa using hr _ hmem'
    flags := ⟨fun b hb => by rw [f1 b hb, hfl _ (by simp) b hb],
      fun b hb => by rw [f2 b hb, hfl _ (by simp) b hb],
      fun b hb => by rw [f3 b hb, hfl _ (by simp) b hb],
      fun b hb => by rw [f4 b hb, hfl _ (by simp) b hb]⟩
    regions := hm.regions
    mem := fun r b n hr i hi => by
      rw [hm.mem r b n hr i hi]
      unfold memByte
      cases hw : findWrite r i S.mem with
      | none => rfl
      | some q =>
        obtain ⟨w, hw', hx⟩ := findWrite_val hw
        simp only
        rw [avS_eval hv q.1 (by rw [← hx]; exact hmem w hw')]
    labels := hm.labels
    bounds := fun x n hx => by rw [avS_eval hv x (hb _ hx)]; exact hm.bounds x n hx
    aliases := fun x r o hx => by
      rw [avS_eval hv x (ha _ (lookup_mem' hx))]; exact hm.aliases x r o hx
    outside := hm.outside
    known := fun w hw i hi => by rw [avS_eval hv w.v (hk w hw)]; exact hm.known w hw i hi
    roRegions := hm.roRegions
    vregs := fun r ls hls j hj => by
      rw [hm.vregs r ls hls j hj]
      refine (avS_eval hv _ ?_).symm
      have hall := hvr _ (vlookup_mem hls)
      unfold vlaneAt
      rw [List.getD_eq_getElem?_getD]
      cases hg : ls[j]? with
      | none => rfl
      | some x => exact hall x (List.mem_of_getElem? hg)
    df := hm.df }

end

section
variable [Host] {k : Nat} {m0 m0' : MachineData} {fsz : Nat} {Out Out' : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st : MachineState}
  {p : Nat → Bool}

/-- The cut's environment in other ghosts, its regions' bases the same. -/
theorem envAt_revar (hrs : ∀ q ∈ c.rs, g' q.1 = g q.1) (d : MachineData) :
    c.envAt k g' d = { c.envAt k g d with vars := g' } := by
  have : c.regions g' = c.regions g := List.map_congr_left fun q hq => by rw [hrs q hq]
  unfold Cut.envAt Cut.env
  rw [this]
  rfl

/-- **At a cut in other ghosts and another entry state**: the cut's regions' bases kept, its state
mentioning none of the ghosts that change; the new entry's memory the machine's, its outer memory
within the old one's; no born region. -/
theorem At2.revar {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H c P g st rel) (hfx : Fixed m0' fsz g')
    (hrs : ∀ q ∈ c.rs, g' q.1 = g q.1) (hv : ∀ j, p j = false → g' j = g j)
    (hav : stAv p c.S = true) (hb : c.born = []) (hd : m0'.dmem = st.data.dmem)
    (hout : ∀ a, Out' a → Out a) (hP : P' g' st.data) : At2 k m0' fsz Out' H' c P' g' st rel := by
  have he := envAt_revar (k := k) hrs st.data
  have hreg : c.regions g' = c.regions g := List.map_congr_left fun q hq => by rw [hrs q hq]
  refine ⟨hA.pc, hfx, ?_, ?_, by rw [hd]; exact Kept.toRel fun _ h => h, fun a _ => by rw [hd],
    fun r b n hr hnb i hi h => hA.outer r b n (by rwa [hreg] at hr) hnb i hi (hout _ h),
    fun r hr => absurd (hb ▸ hr) List.not_mem_nil, hP⟩
  · rw [he]; exact ⟨hA.wf.1, hA.wf.2, hA.wf.3⟩
  · rw [he]; exact Match.revar hA.m hav hv

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
