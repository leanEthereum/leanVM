module

public import ProverAsm.Keccak.X64.HashMany.PartWord
public import ProverAsm.Keccak.X64.HashMany.Retarget

/-!
# The partial word's head

The facts of the partial word's cuts, the return address's slot below the frame as a new region
(`fresh_ret`), and the head: from `partC` to `p1C` (`part_head`), R13 first made the literal
`32 w` (`At2.retarget`).
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open ProverAsm.Model.Keccak.Sponge

@[expose] public section

section
variable [Kraken.Labels]

/-- The tail's bytes after its whole words, `len % 136 % 8`. -/
def partN (m0 : MachineData) : Nat := lenN m0 % 136 % 8

/-- The facts of the partial word's cuts: the direction flag clear, the aligned frame and the return
address's slot below it, the state, group `G` at the tail with every whole word XORed in, the
lanes' offset `32 w`. -/
def PwBase (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) (G : Nat) : Prop :=
  d.df = false ∧ g 40 = alignedBase m0 ∧ g 64 = alignedBase m0 - BitVec.ofNat 64 8 ∧
    (∀ i < 25, g (100 + i) = ldOff m0.dmem (reg m0 .rcx) (8 * i) 8) ∧
    TailAt m0 g d G (wordsN m0) ∧ g 88 = BitVec.ofNat 64 (32 * wordsN m0)

/-- Partial word `j` of group `G`: input `j`'s bytes after its whole words, zero past its end. -/
def partW (m0 : MachineData) (G j : Nat) : BitVec 64 :=
  (fromLeBytes (inputJ m0 G j) (blkN m0 + 8 * wordsN m0)).toBitVec

/-- **After the head's load**: lane `w` of the four states at ghosts 94 to 97. -/
def P1P (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ G, PwBase m0 g d G ∧ ∀ j < 4, g (94 + j) = g (200 + 4 * wordsN m0 + j)

/-- **After call `n`**: the first `n` partial words at ghosts 80 on, after the last also at ghosts 84
to 86. -/
def McP (n : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ G, PwBase m0 g d G ∧ (∀ j < 4, g (94 + j) = g (200 + 4 * wordsN m0 + j)) ∧
    (∀ j < n, g (80 + j) = partW m0 G j) ∧ (n = 4 → ∀ j < 3, g (84 + j) = partW m0 G j)

/-- **At the padding's head**: lane `w` of the four states with the partial words XORed in at
ghosts 90 to 93. -/
def PadP (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ G, PwBase m0 g d G ∧ ∀ j < 4, g (90 + j) =
    laneAt (xorWords (tailSt m0 G j) (inputJ m0 G j) (blkN m0) (wordsN m0 + 1)) (wordsN m0)

end

theorem pwRs_eq : pwRs = rsE ++ [(40, 3136), (64, 8)] := by decide +kernel

theorem pw_regions {c : Cut} (hc : c.rs = pwRs) (g : Nat → BitVec 64) :
    (c.regions g)[0]? = some (g 17, 56) ∧ (c.regions g)[9]? = some (g 40, 3136) ∧
      (c.regions g)[10]? = some (g 64, 8) ∧ (c.regions g)[11]? = none := by
  simp only [Cut.regions_get, hc, pwRs_eq, rsE]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem lookup_none' {l : List (Nat × Sym)} {j : Nat} (h : ∀ p ∈ l, p.1 ≠ j) : sv l j = .var j := by
  rw [sv, lookup_none h]; rfl

theorem sv_pc_ne {w j : Nat} (h1 : j ≠ 64) (h2 : j ≠ 88) (h3 : j < 94 ∨ 98 ≤ j) :
    sv (σpc w) j = .var j :=
  lookup_none' fun p hp => by
    simp only [σpc, List.cons_append, List.nil_append, List.mem_cons, List.mem_map,
      List.mem_range] at hp
    rcases hp with rfl | rfl | ⟨i, hi, rfl⟩
    · exact fun e => h1 e.symm
    · exact fun e => h2 e.symm
    · dsimp only; omega

theorem sv_pc_lane (w : Nat) {j : Nat} (hj : j < 4) : sv (σpc w) (94 + j) = .var (200 + 4 * w + j) := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

section
variable [Host] {S : Nat} {m0 : MachineData}

/-- The entry's regions 1 to 8 (the state, the tables and the GOT's word) are buffers apart from
the stack, at any cut with the entry's first nine regions over ghosts with the entry's values. -/
theorem frame_buf (hpre : HashManyPre S m0) {c : Cut} {g : Nat → BitVec 64}
    (hrs : ∀ r < 9, c.rs[r]? = rsE[r]?) (hg : ∀ j ∈ [2, 18, 19, 20, 21, 22, 23, 24],
      g j = entryG m0 48 labsE j)
    {r : Nat} (hr0 : r ≠ 0) (hr9 : r < 9) {b : BitVec 64} {sz : Nat}
    (h : (c.regions g)[r]? = some (b, sz)) : BufAt m0 (hashManyStack S) b sz := by
  obtain ⟨-, -, htab, -, -, -, -, hbs, -, -, -, -, hgot⟩ := hpre
  obtain ⟨q, hq, rfl, rfl⟩ := region_of h
  rw [hrs r hr9] at hq
  have he : (entryC.regions (entryG m0 48 labsE))[r]? = some (g q.1, q.2) := by
    rw [Cut.regions_get, entryC_rs, hq]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    match r, hq with
    | 1, hq => cases hq; exact (hg 2 (by simp)).symm
    | 2, hq => cases hq; exact (hg 18 (by simp)).symm
    | 3, hq => cases hq; exact (hg 19 (by simp)).symm
    | 4, hq => cases hq; exact (hg 20 (by simp)).symm
    | 5, hq => cases hq; exact (hg 21 (by simp)).symm
    | 6, hq => cases hq; exact (hg 22 (by simp)).symm
    | 7, hq => cases hq; exact (hg 23 (by simp)).symm
    | 8, hq => cases hq; exact (hg 24 (by simp)).symm
    | 0, _ => exact absurd rfl hr0
    | r + 9, _ => exact absurd hr9 (by omega)
  exact entry_buf htab hbs hgot hr0 he

/-- **The return address's slot below the frame**, a new region 10, born in the outer memory. -/
theorem fresh_ret (hpre : HashManyPre S m0) {d : MachineData} (hk : Kept m0.dmem d.dmem)
    {B : Cut2} (hrs : B.rs = pwRs) (hborn : B.born = [10])
    {g' : Nat → BitVec 64} (h17 : g' 17 + BitVec.ofNat 64 48 = rspOf m0)
    (h40 : g' 40 = alignedBase m0) (h64 : g' 64 = alignedBase m0 - BitVec.ofNat 64 8)
    (hbuf : ∀ r, r ≠ 0 → r < 9 → ∀ b sz, (B.regions g')[r]? = some (b, sz) →
      BufAt m0 (hashManyStack S) b sz) :
    Fresh2 m0 d (Out S m0) B g' 10 := by
  have hpre' := hpre
  obtain ⟨-, ⟨hnR, hR8, hmap⟩, -⟩ := hpre'
  obtain ⟨hb1, hb2, -⟩ := aligned_bounds (m0 := m0) (hashManyStack_eq S) hnR
  have hn := hashManyStack_eq S
  have hRn : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat =
      (rspOf m0).toNat - hashManyStack S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e8 : (alignedBase m0 - BitVec.ofNat 64 8).toNat = (alignedBase m0).toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨r0, r9, r10, r11⟩ := pw_regions (c := B.toCut) hrs g'
  intro r hr b n hb
  have hr10 : r = 10 := by
    refine Nat.le_antisymm ?_ hr
    refine Nat.le_of_not_lt fun h => ?_
    rw [Cut.regions_get, hrs, List.getElem?_eq_none (by rw [pwRs_eq]; simp [rsE]; omega)] at hb
    cases hb
  subst hr10
  rw [r10] at hb
  cases hb
  rw [h64]
  have hidx : ∀ i < 8, alignedBase m0 - BitVec.ofNat 64 8 + BitVec.ofNat 64 i =
      rspOf m0 - BitVec.ofNat 64 (hashManyStack S) +
        BitVec.ofNat 64 ((alignedBase m0).toNat - 8 - ((rspOf m0).toNat - hashManyStack S) + i) := by
    intro i hi
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), e8, hRn]
    omega
  refine ⟨fun i hi => hk _ (by rw [hidx i hi]; exact hmap _ (by omega)), by unfold NoWrap; omega,
    fun r2 b2 n2 hne h2 _ => ?_, fun h => absurd (by rw [hborn]; exact List.mem_singleton_self _) h,
    fun _ i hi => .inl ?_⟩
  · obtain ⟨q, hq, rfl, rfl⟩ := region_of h2
    rw [hrs, pwRs_eq] at hq
    match r2, hq with
    | 0, hq =>
      simp only [rsE, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hq
      subst hq
      have : (g' 17).toNat = (rspOf m0).toNat - 48 := by
        have := congrArg BitVec.toNat h17
        rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
        have := (g' 17).isLt
        omega
      unfold Apart; dsimp only; omega
    | 9, hq =>
      simp [rsE] at hq
      subst hq
      unfold Apart; dsimp only; rw [h40, e8]; omega
    | 10, _ => exact absurd rfl hne
    | 1, hq | 2, hq | 3, hq | 4, hq | 5, hq | 6, hq | 7, hq | 8, hq =>
      exact bufAt_apart (hbuf _ (by decide) (by decide) _ _ h2) hnR
        (by rw [e8]; omega) (by rw [e8]; omega)
    | r + 11, hq => simp [rsE] at hq
  · rw [out_iff hnR, toNat_add_ofNat _ _ (by omega), e8]
    omega

/-- The ghosts of the entry's regions 1 to 8 at a cut with the entry's first nine regions and
labels: the entry's values. -/
theorem frame_ghosts {k : Nat} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz Out H c P g st)
    (hrs : ∀ r < 9, c.rs[r]? = rsE[r]?) (hlab : c.labels = frameC.labels) :
    ∀ j ∈ [2, 18, 19, 20, 21, 22, 23, 24], g j = entryG m0 48 labsE j := by
  have hb : ∀ r < 9, ∀ q, rsE[r]? = some q → (c.envAt k g st.data).base r = g q.1 := by
    intro r hr q hq
    exact Env.base_eq (env := c.envAt k g st.data) (n := q.2)
      (show (c.regions g)[r]? = _ by rw [Cut.regions_get, hrs r hr, hq]; rfl)
  have hl : ∀ j < 7, ∀ l, labsE[j]? = some l →
      (c.envAt k g st.data).base (2 + j) = (Kraken.Labels.label! l.1).toBitVec := by
    intro j hj l hlj
    refine hA.m.labels l.1 (2 + j) ?_
    show c.labels.lookup l.1 = some (2 + j)
    rw [hlab]
    match j, hlj with
    | 0, hlj | 1, hlj | 2, hlj | 3, hlj | 4, hlj | 5, hlj | 6, hlj => cases hlj; decide
    | j + 7, hlj => simp [labsE] at hlj
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [entryG_low (by decide)]; exact (hA.fixed.regs .rcx).trans rfl
  · rw [← hb 2 (by decide) (18, 192) rfl, hl 0 (by decide) _ rfl]
    exact (entryG_lab (m0 := m0) (i := 0) (by decide)).symm
  · rw [← hb 3 (by decide) (19, 32) rfl, hl 1 (by decide) _ rfl]
    exact (entryG_lab (m0 := m0) (i := 1) (by decide)).symm
  · rw [← hb 4 (by decide) (20, 32) rfl, hl 2 (by decide) _ rfl]
    exact (entryG_lab (m0 := m0) (i := 2) (by decide)).symm
  · rw [← hb 5 (by decide) (21, 8) rfl, hl 3 (by decide) _ rfl]
    exact (entryG_lab (m0 := m0) (i := 3) (by decide)).symm
  · rw [← hb 6 (by decide) (22, 8) rfl, hl 4 (by decide) _ rfl]
    exact (entryG_lab (m0 := m0) (i := 4) (by decide)).symm
  · rw [← hb 7 (by decide) (23, 8) rfl, hl 5 (by decide) _ rfl]
    exact (entryG_lab (m0 := m0) (i := 5) (by decide)).symm
  · rw [← hb 8 (by decide) (24, 8) rfl, hl 6 (by decide) _ rfl]
    exact (entryG_lab (m0 := m0) (i := 6) (by decide)).symm

omit [Host] in
theorem inLim_mono {E E' : Env} {l l' : List (Nat × Nat × Nat)}
    (h : ∀ q ∈ l, E.regions[q.1]? ≠ none → q ∈ l' ∧ E'.regions[q.1]? = E.regions[q.1]?) {a : BitVec 64}
    (ha : InLim E l a) : InLim E' l' a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  obtain ⟨hq', he⟩ := h q hq (by rw [hb]; simp)
  exact ⟨q, hq', b, sz, by rw [he]; exact hb, h1, h2⟩

omit [Host] in
theorem pw_rsE {c : Cut} (hc : c.rs = pwRs) : ∀ r < 9, c.rs[r]? = rsE[r]? := fun r hr => by
  rw [hc, pwRs_eq, List.getElem?_append_left (by simp [rsE]; omega)]

omit [Host] in
theorem partC_rsE : ∀ r < 9, partC.rs[r]? = rsE[r]? := fun r hr => by
  rw [show partC.rs = frameC.rs from rfl, frameC_rs, List.getElem?_append_left (by simp [rsE]; omega)]

/-- The out buffer is apart from the partial word's writes. -/
theorem out_not_pw (hpre : HashManyPre S m0) {E : Env}
    (h9 : E.regions[9]? = some (alignedBase m0, 3136))
    (h10 : E.regions[10]? = none ∨ E.regions[10]? = some (alignedBase m0 - BitVec.ofNat 64 8, 8))
    {i : Nat} (hi : i < outLenN m0) : ¬InLim E pwLim (reg m0 .r8 + BitVec.ofNat 64 i) := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  simp only [pwLim, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact frame_not_out hpre h9 hi ⟨(9, 0, 3136), List.mem_singleton_self _, b, sz, hb, h1, h2⟩
  · obtain ⟨-, hst, -, -, -, -, -, -, ⟨-, hnw, hap⟩, -⟩ := hpre
    obtain ⟨hnR, -, -⟩ := hst
    obtain ⟨hb1, hb2, -⟩ := aligned_bounds (m0 := m0) (hashManyStack_eq S) hnR
    rcases h10 with h10 | h10 <;> rw [h10] at hb <;> cases hb
    unfold NoWrap at hnw
    unfold Apart stackOf at hap
    have hRn : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat =
        (rspOf m0).toNat - hashManyStack S := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have e8 : (alignedBase m0 - BitVec.ofNat 64 8).toNat = (alignedBase m0).toNat - 8 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have : (reg m0 .r8 + BitVec.ofNat 64 i).toNat = (reg m0 .r8).toNat + i := by
      unfold outLenN at hi; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    dsimp only at h1 h2
    rw [e8, this] at h1 h2
    unfold outLenN at hi
    have := hashManyStack_eq S
    omega

end

section
variable [Host] {k S : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **The partial word's head**: from `partC` to `p1C`, lane `w` of the four states loaded. -/
theorem part_head {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) partC (PartP m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr (fun st' =>
      ∃ g', At2 k m0 48 (Out S m0) (outH m0) p1C (P1P m0) g' st' ∧ NoNew m0 st'.data ∧
        g' 30 = g 30) st := by
  obtain ⟨hdf, h40, hst, G, hT⟩ := hA.p
  obtain ⟨hG, hGA, hout, h78, hl⟩ := hT
  have hw : wordsN m0 < 17 := by unfold wordsN; omega
  have hB : At2 k m0 48 (Out S m0) (outH m0) (pcW (wordsN m0)) (PartP m0) g st := by
    refine At2.retarget hA rfl fun q hq => ?_
    simp only [pcW, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hA.m.regs _ _ rfl
    · exact hA.m.regs _ _ rfl
    · exact hA.m.regs _ _ rfl
    · exact hA.m.regs _ _ rfl
    · exact (hA.m.regs .r13 (.var 78) rfl).trans h78
    · exact hA.m.regs _ _ rfl
  have hfg := frame_ghosts hB partC_rsE rfl
  obtain ⟨l, hl', hok⟩ := pc_ok _ hw
  simp only [pcOk, Bool.and_eq_true] at hok
  obtain ⟨hall, he⟩ := hok
  have he2 := edgeOk2_of_edgeOkF he
  have hstop : ∀ lf ∈ l, lf.stop = .at 287 ∧ lf.S = leafSt l (.at 287) := fun lf hlf => by
    have := List.all_eq_true.mp hall lf hlf
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this
  refine At2.walkR hR.lift hp hB (cut_in0 hpre hB rfl rfl (fun _ hr => hr) h40) hl'
    (allOf_retOk (List.all_eq_true.mpr fun lf hlf => by
    rw [(hstop lf hlf).1]; rfl)) (allOf_of_forall fun lf hlf st' hh => ?_)
  obtain ⟨hm, -, hpc⟩ := hh
  rw [(hstop lf hlf).2] at hm
  rw [(hstop lf hlf).1] at hpc
  have hww : writesWithin (leafSt l (.at 287)) pwLim = true := by
    simp only [edgeOk2, Bool.and_eq_true] at he2
    exact he2.1.1.2
  have hk1 := hm.kept_ro hB.wf
  have hso := hm.sameOutside_within hB.wf hww
  have hg : ∀ j, j ≠ 64 → j ≠ 88 → (j < 94 ∨ 98 ≤ j) →
      gOf (σpc (wordsN m0)) ((pcW (wordsN m0)).envAt k g st.data) j = g j :=
    fun j h1 h2 h3 => by simp only [gOf, sv_pc_ne h1 h2 h3]; rfl
  have hlow : ∀ j < 50, gOf (σpc (wordsN m0)) ((pcW (wordsN m0)).envAt k g st.data) j = g j :=
    fun j hj => hg j (by omega) (by omega) (by omega)
  have h64 : gOf (σpc (wordsN m0)) ((pcW (wordsN m0)).envAt k g st.data) 64 =
      alignedBase m0 - BitVec.ofNat 64 8 := by
    show BinOp.apply .sub .W64 (g 40) (BitVec.ofNat 64 8) = _
    simp only [BinOp.apply, low_W64, ext_W64, h40]
  have h40' := (hlow 40 (by decide)).trans h40
  have hreg9 : ((pcW (wordsN m0)).envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
    show ((pcW (wordsN m0)).regions g)[9]? = _
    rw [Cut.regions_get, show (pcW (wordsN m0)).rs = frameC.rs from rfl, frameC_rs]
    simp [rsE, h40]
  have hreg10 : ((pcW (wordsN m0)).envAt k g st.data).regions[10]? = none := by
    show ((pcW (wordsN m0)).regions g)[10]? = _
    rw [Cut.regions_get, show (pcW (wordsN m0)).rs = frameC.rs from rfl, frameC_rs]
    simp [rsE]
  obtain ⟨b0, b9, b10, -⟩ := pw_regions (c := p1C.toCut) rfl
    (gOf (σpc (wordsN m0)) ((pcW (wordsN m0)).envAt k g st.data))
  have hsameR : ∀ r < 10, (p1C.envAt k (gOf (σpc (wordsN m0))
      ((pcW (wordsN m0)).envAt k g st.data)) st'.data).regions[r]? =
      ((pcW (wordsN m0)).envAt k g st.data).regions[r]? := by
    intro r hr
    show (p1C.regions _)[r]? = ((pcW (wordsN m0)).regions g)[r]?
    rw [Cut.regions_get, Cut.regions_get, show (pcW (wordsN m0)).rs = frameC.rs from rfl,
      show p1C.rs = pwRs from rfl, pwRs_eq, frameC_rs]
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ =>
      simp only [rsE, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some]
      rw [hlow _ (by decide)]
  refine .done _ ⟨_, hB.next (B := p1C) hm hpc he2 ?_ ?_ ?_ ?_ ?_, hn.of_match hB.wf rfl hm,
    hlow 30 (by decide)⟩
  · refine fresh_ret hpre (hB.kept.trans hk1) rfl rfl
      (by rw [hlow 17 (by decide)]; exact hB.fixed.base) h40' h64
      fun r hr0 hr9 b sz h => frame_buf hpre (pw_rsE rfl) (fun j hj => ?_) hr0 hr9 h
    rw [hlow j (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega)]
    exact hfg j hj
  · intro q hq
    simp only [p1C, pwCut, List.mem_singleton] at hq
    subst hq
    show Env.base _ 9 + BitVec.ofInt 64 (-8) = Env.base _ 10 + BitVec.ofInt 64 0
    rw [Env.base_eq b9, Env.base_eq b10, h40', h64,
      show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide, ← BitVec.sub_eq_add_neg,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · intro q hq
    have hq' : q ∈ (pcW (wordsN m0)).S.bounds := by
      simpa [pcW, partC, p1C, pwCut, frameC, Cut2.S, init] using hq
    have h0 := hB.m.bounds _ _ hq'
    have hsame : ∀ r < 10, (p1C.envAt k (gOf (σpc (wordsN m0))
        ((pcW (wordsN m0)).envAt k g st.data)) st'.data).base r =
        ((pcW (wordsN m0)).envAt k g st.data).base r := fun r hr => by
      unfold Env.base; rw [hsameR r hr]
    simp only [p1C, pwCut, frameC, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only [alignFact, Sym.eval] at h0 ⊢
    · rw [hsame 9 (by decide)]; exact h0
    · rw [hsame 3 (by decide)]; exact h0
    · rw [hsame 4 (by decide)]; exact h0
  · rintro a (h | h)
    · refine .inl (inLim_mono (fun q hq hne => ?_) h)
      simp only [show (pcW (wordsN m0)).dirty = [(0, 0, 48), (9, 0, 3136)] from rfl, pwLim,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨by decide, hsameR 0 (by decide)⟩
      · exact ⟨by decide, hsameR 9 (by decide)⟩
      · exact ⟨by decide, hsameR 9 (by decide)⟩
      · exact absurd hreg10 hne
    · exact .inr h
  · refine ⟨G, ⟨hm.df.trans hdf, h40', h64,
      fun i hi => by rw [hg _ (by omega) (by omega) (by omega)]; exact hst i hi,
      ⟨hG, groupAt_of_low hlow hGA, bytes_kept hso hout fun i hi => out_not_pw hpre hreg9
        (.inl hreg10) (by rw [groupsOut_length] at hi; unfold outLenN at hG ⊢; omega),
        by rw [hg 78 (by decide) (by decide) (by omega)]; exact h78, fun i hi j hj => ?_⟩, rfl⟩,
      fun j hj => ?_⟩
    · rw [hg _ (by omega) (by omega) (by omega)]; exact hl i hi j hj
    · show (sv (σpc (wordsN m0)) (94 + j)).eval _ = _
      rw [sv_pc_lane _ hj, hg _ (by omega) (by omega) (by omega)]; rfl

end

end

end ProverAsm.Keccak.X64.HashMany
