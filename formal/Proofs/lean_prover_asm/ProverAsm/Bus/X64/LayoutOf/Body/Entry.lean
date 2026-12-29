module

public import ProverAsm.Bus.X64.LayoutOf.Body.Step
public import NativeRustcX64.KeccakF.Bytes
public import ProverX64V3Clmul.Runtime.Common
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverAsm.Runtime.OnceSlot
public import ProverAsm.Runtime.X64.GotSlots
import ProverAsm.Heavy

/-!
# `layout_of`'s body: the entry

`entryC cs als`: the entry cut. Its fixed regions are the frame, the result (RDI), the row counts (RCX), the GOT slots
`gots` of the runtime's functions, and the constants `cs` that the code reads, each a region at its label with its bytes
known; `als` says which constants are aligned. `Ctx.atEntry`: the machine is at this cut when the body starts.

The bytes of the read-only regions stay as the entry had them (`Ro`, `AtB.rowsAt`): the body writes none of them, and
the runtime owns none.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.KeccakGkr (inRange_num scratchRet_iff toNat_sub_of_le)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The runtime's functions that the body calls through their GOT slots. -/
def gots : List Label := ["malloc", "calloc", "free", "memcpy"]

/-- The little-endian word of the 8 bytes of `l` from `o`. -/
def leWord (l : List UInt8) (o : Nat) : Nat :=
  (List.range 8).foldr (fun i acc ↦ (l.getD (o + i) 0).toNat + 256 * acc) 0

/-- The label regions: the GOT slots, then the constants. -/
def labs (cs : List (Label × List UInt8)) : List (Label × Nat) := gotLabs gots ++ cs.map fun t ↦ (t.1, t.2.length)

/-- The words of the constants `cs`, the first in region `r`. -/
def constWords : Nat → List (Label × List UInt8) → List Write
  | _, [] => []
  | r, t :: cs => (List.range (t.2.length / 8)).map (fun w ↦ ⟨r, 8 * w, 8, .lit (leWord t.2 (8 * w))⟩) ++
      constWords (r + 1) cs

/-- The entry cut, `ret` the directive after its first call. -/
def entryC (cs : List (Label × List UInt8)) (als : List (Nat × Nat)) (ret : Nat) : Cut2 :=
  Cut2.entry fsz [(5, 208), (2, 48)] (labs cs) (gotWords 2 gots ++ constWords 7 cs) ret
    (List.range' 2 (5 + cs.length)) (als.map fun a ↦ alignFact (7 + a.1) a.2)

/-- The number of fixed regions with the constants `cs`. -/
def nbC (cs : List (Label × List UInt8)) : Nat := 7 + cs.length

section
variable [Kraken.Labels]

/-- **A read-only range** of the body: data memory at the entry that nobody writes. -/
def Ro (S : Nat) (σ0 : RtState) (m0 : MachineData) (b : BitVec 64) (n : Nat) : Prop :=
  0 < n ∧ NoWrap b n ∧ ∀ a, InRange b n a → (m0.dmem.get? a).isSome ∧ ¬ Src σ0 m0 a ∧ ¬ scratchRet m0 S a ∧
    ¬ InRange (reg m0 .rdi) 208 a

/-- What the entry asks of the constants: they are objects of the image, whole words, aligned as `als` says. -/
def constsOk (cs : List (Label × List UInt8)) (als : List (Nat × Nat)) : Bool :=
  cs.all (fun t ↦ decide (t ∈ layoutImage.tables) && decide (0 < t.2.length)) &&
    als.all fun a ↦ match cs[a.1]? with
      | some t => decide ((t.1, a.2) ∈ layoutImage.aligns) && decide (a.2 ∈ [8, 16, 32])
      | none => false

end

end

public section

/-- The bytes of a little-endian word. -/
theorem byteOf_leWord (l : List UInt8) (o : Nat) {i : Nat} (hi : i < 8) :
    byteOf (BitVec.ofNat 64 (leWord l o)) i = l.getD (o + i) 0 := by
  have hb : ∀ j, (l.getD (o + j) 0).toNat < 256 := fun j ↦ (l.getD (o + j) 0).toNat_lt
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have h4 := hb 4; have h5 := hb 5; have h6 := hb 6; have h7 := hb 7
  have e : leWord l o = (l.getD (o + 0) 0).toNat + 256 * ((l.getD (o + 1) 0).toNat + 256 * ((l.getD (o + 2) 0).toNat +
      256 * ((l.getD (o + 3) 0).toNat + 256 * ((l.getD (o + 4) 0).toNat + 256 * ((l.getD (o + 5) 0).toNat +
      256 * ((l.getD (o + 6) 0).toNat + 256 * ((l.getD (o + 7) 0).toNat + 256 * 0))))))) := rfl
  apply UInt8.toNat_inj.mp
  unfold byteOf
  rw [BitVec.toNat_ofNat, UInt8.toNat_ofNat', e]
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reduceMul, Nat.reducePow] <;> omega

/-- The bytes of a word in memory. -/
theorem byte_of_wordAt {d : DataMem} {a v : BitVec 64} (h : ProverAsm.Runtime.WordAt d a 8 v.toNat) {i : Nat}
    (hi : i < 8) : d.get? (a + BitVec.ofNat 64 i) = some (byteOf v i) := by
  rw [ProverAsm.Runtime.WordAt.get? h hi, byteOf, Nat.pow_mul]

theorem mem_constWords {w : Write} : ∀ {cs : List (Label × List UInt8)} {r : Nat}, w ∈ constWords r cs →
    ∃ j t o, cs[j]? = some t ∧ w = ⟨r + j, o, 8, .lit (leWord t.2 o)⟩ ∧ o + 8 ≤ t.2.length
  | [], _, h => nomatch h
  | t :: cs, r, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
      have := List.mem_range.mp hk
      exact ⟨0, t, 8 * k, rfl, rfl, by omega⟩
    · obtain ⟨j, t', o, h1, h2, h3⟩ := mem_constWords h
      exact ⟨j + 1, t', o, h1, by rw [h2, Nat.add_assoc, Nat.add_comm 1 j], h3⟩

variable [Host] {k nb : Nat} {rt : Runtime} {S lb lm : Nat} {σ0 : RtState} {rows : Vector Nat 6} {m0 : MachineData}
  {cs : List (Label × List UInt8)} {als : List (Nat × Nat)} {A : Cut2}
  {bx : (Nat → BitVec 64) → List Blk} {P : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

theorem Ctx.ro_rows (C : Ctx rt S σ0 lb lm rows m0) : Ro S σ0 m0 (reg m0 .rcx) 48 := by
  obtain ⟨hrt, -, -, -, hw, ⟨hr, hap⟩, -⟩ := C.pre.1
  obtain ⟨⟨hnw, hoff⟩, ho, -⟩ := hr _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  obtain ⟨⟨hnw0, -⟩, -, -⟩ := hr _ List.mem_cons_self
  have hap' := (List.pairwise_cons.mp hap).1 _ (List.mem_singleton_self _)
  obtain ⟨s1, s2, s3, s4⟩ := C.stack
  refine ⟨by decide, hnw, fun a ha ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := range_offset ha
  have hm : (m0.dmem.get? (reg m0 .rcx + BitVec.ofNat 64 i)).isSome := by
    have h := (hw (i / 8) (by omega)).2 (i % 8) (show i % 8 < 8 by omega)
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at h
    rw [h]
    rfl
  refine ⟨hm, fun h ↦ h.elim (ho i hi) fun h ↦ ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hm h, fun h ↦ ?_,
    fun h ↦ apart_no_byte (b := (reg m0 .rdi, 208)) (b' := (reg m0 .rcx, 48)) hnw0 hnw hap' h ha⟩
  have h1 := (ProverX64V3Clmul.Runtime.inRange_iff hnw).mp ha
  rw [scratchRet_iff s1 s2] at h
  unfold Apart at hoff
  rw [toNat_sub_of_le s1] at hoff
  simp only at h1 hoff
  omega

theorem Ctx.ro_got (C : Ctx rt S σ0 lb lm rows m0) {l : Label} (hl : l ∈ runtimeSyms) :
    Ro S σ0 m0 (gotAddr l) 8 := by
  obtain ⟨-, -, -, hsc, ⟨hg, -⟩, hgo⟩ := C.rtPre
  obtain ⟨⟨hm, -⟩, hnw, ho⟩ := hg l hl
  obtain ⟨hr, -⟩ := C.pre.1.2.2.2.2.2.1
  refine ⟨by decide, hnw, fun a ha ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := range_offset ha
  exact ⟨hm i hi, fun h ↦ h.elim (ho i hi) fun h ↦ ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome (hm i hi) h,
    hgo l hl i hi, fun h ↦ (hr _ List.mem_cons_self).2.2 l hl i hi h⟩

theorem Ctx.ro_const (C : Ctx rt S σ0 lb lm rows m0) {t : Label × List UInt8} (ht : t ∈ layoutImage.tables)
    (h0 : 0 < t.2.length) : Ro S σ0 m0 (Kraken.label! t.1).toBitVec t.2.length := by
  have hf := mem_fixed_table ht
  refine ⟨h0, C.pre.2.noWrap hf, fun a ha ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := C.pre.2.off _ hf a ha
  have hm : (m0.dmem.get? a).isSome := by
    obtain ⟨i, hi, rfl⟩ := range_offset ha
    exact C.pre.2.map _ hf i hi
  exact ⟨hm, fun h ↦ h.elim h1 fun h ↦ ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hm h, h2,
    fun h ↦ h3 ⟨_, List.mem_cons_self, h⟩⟩

/-- **A read-only byte keeps the entry's value.** -/
theorem Ro.same {b : BitVec 64} {n : Nat} (h : Ro S σ0 m0 b n) {pad b' : List Blk} {Q : DataMem → Prop} {σ : RtState}
    {d : MachineData} (H : Held rt S σ0 m0 b' pad Q σ d) {a : BitVec 64} (ha : InRange b n a) :
    d.dmem.get? a = m0.dmem.get? a := by
  obtain ⟨-, h2, h3, h4⟩ := h.2.2 a ha
  exact H.same h2 fun h ↦ h.elim (fun h ↦ h3 (scratchRet_of_scratch h)) h4

/-- **The row counts at a cut.** -/
theorem AtB.rowsAt (C : Ctx rt S σ0 lb lm rows m0) (hA : AtB k nb rt S σ0 m0 A bx P g st) :
    Words6At st.data.dmem (reg m0 .rcx) rows := by
  obtain ⟨σ, H⟩ := hA.p
  intro i hi
  have hw := C.pre.1.2.2.2.2.1 i hi
  refine ⟨hw.1, fun j hj ↦ (C.ro_rows.same H ?_).trans (hw.2 j hj)⟩
  have hj' : j < 8 := hj
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_base (by omega)

/-! ## The entry cut -/

theorem entry_ghost {labs : List (Label × Nat)} {j : Nat} {q : Label × Nat} (h : labs[j]? = some q) :
    entryG m0 fsz labs (18 + j) = (Kraken.label! q.1).toBitVec := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
  unfold entryG
  rw [dite_eq_left ⟨by omega, by omega⟩]
  simp only [show 18 + j - 18 = j by omega]

theorem seven_add (j : Nat) : 7 + j = 1 + [((5 : Nat), (208 : Nat)), (2, 48)].length + (4 + j) := by
  simp only [List.length_cons, List.length_nil]
  omega

/-- The regions of the entry cut. -/
theorem entry_region {ret r : Nat} {b : BitVec 64} {n : Nat}
    (h : ((entryC cs als ret).regions (entryG m0 fsz (labs cs)))[r]? = some (b, n)) :
    (r = 0 ∧ b = base m0 ∧ n = fsz + 8) ∨ (r = 1 ∧ b = reg m0 .rdi ∧ n = 208) ∨
      (r = 2 ∧ b = reg m0 .rcx ∧ n = 48) ∨
      ∃ j q, r = 3 + j ∧ (labs cs)[j]? = some q ∧ b = (Kraken.label! q.1).toBitVec ∧ n = q.2 := by
  rw [Cut.regions_get] at h
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only [entryC, Cut2.entry, Cut.entry] at hp
  match r with
  | 0 =>
    cases hp
    exact .inl ⟨rfl, entryG_low (by decide), rfl⟩
  | 1 =>
    cases hp
    exact .inr (.inl ⟨rfl, (entryG_low (by decide)).trans (fixedG_reg m0 fsz .rdi), rfl⟩)
  | 2 =>
    cases hp
    exact .inr (.inr (.inl ⟨rfl, (entryG_low (by decide)).trans (fixedG_reg m0 fsz .rcx), rfl⟩))
  | j + 3 =>
    simp only [List.getElem?_cons_succ, List.cons_append, List.nil_append, List.getElem?_mapIdx] at hp
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
    exact .inr (.inr (.inr ⟨j, q, by omega, hq, entry_ghost hq, rfl⟩))

/-- Every label region is read-only. -/
theorem Ctx.ro_lab (C : Ctx rt S σ0 lb lm rows m0) (hcs : constsOk cs als = true) {q : Label × Nat}
    (hq : q ∈ labs cs) : Ro S σ0 m0 (Kraken.label! q.1).toBitVec q.2 := by
  simp only [constsOk, Bool.and_eq_true] at hcs
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq
    refine C.ro_got (l := l) ?_
    simp only [gots, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> decide
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    have := List.all_eq_true.mp hcs.1 t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact C.ro_const this.1 this.2

/-- **The body starts at its entry cut.** -/
theorem Ctx.atEntry (C : Ctx rt S σ0 lb lm rows m0) (hcs : constsOk cs als = true) (ret : Nat)
    (hP : ∀ d, P (entryG m0 fsz (labs cs)) d) (hbx : bx (entryG m0 fsz (labs cs)) = []) :
    AtB k (nbC cs) rt S σ0 m0 (entryC cs als ret) bx P (entryG m0 fsz (labs cs)) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨s1, s2, s3, s4⟩ := C.stack
  have hres := (C.pre.1.2.2.2.2.2.1.1 _ List.mem_cons_self).1.1
  have hfr : ∀ a, InRange (base m0) (fsz + 8) a → scratchRet m0 S a ∧
      ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - fsz) a := fun a ha ↦ by
    rw [inRange_num s4 (by omega)] at ha
    rw [scratchRet_iff s1 s2, inRange_num (toNat_sub_of_le s1) (by omega)]
    omega
  have hro : ∀ {r b n}, ((entryC cs als ret).regions (entryG m0 fsz (labs cs)))[r]? = some (b, n) → 2 ≤ r →
      Ro S σ0 m0 b n := fun h h2 ↦ by
    rcases entry_region h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, rfl, rfl⟩ | ⟨j, q, -, hq, rfl, rfl⟩
    · omega
    · omega
    · exact C.ro_rows
    · exact C.ro_lab hcs (List.mem_of_getElem? hq)
  -- each region: not wrapping, mapped, off the outer memory
  have hreg : ∀ {r b n}, ((entryC cs als ret).regions (entryG m0 fsz (labs cs)))[r]? = some (b, n) →
      0 < n ∧ NoWrap b n ∧ ∀ a, InRange b n a → (m0.dmem.get? a).isSome ∧ ¬ Out S σ0 m0 a := fun {r b n} h ↦ by
    by_cases h2 : 2 ≤ r
    · obtain ⟨h0, hw, hb⟩ := hro h h2
      refine ⟨h0, hw, fun a ha ↦ ?_⟩
      obtain ⟨h1, h2, h3, -⟩ := hb a ha
      refine ⟨h1, fun h ↦ h.elim h2 fun h ↦ h3 ?_⟩
      rw [inRange_num (toNat_sub_of_le s1) (by omega)] at h
      rw [scratchRet_iff s1 s2]
      omega
    · rcases entry_region h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨j, q, rfl, -⟩
      · refine ⟨by decide, by unfold NoWrap; omega, fun a ha ↦ ?_⟩
        obtain ⟨h1, h2⟩ := hfr a ha
        obtain ⟨h3, h4, -⟩ := C.stack_byte h1
        exact ⟨h3, fun h ↦ h.elim h4 h2⟩
      · refine ⟨by decide, hres, fun a ha ↦ ?_⟩
        obtain ⟨h1, h2, -⟩ := C.res_byte ha
        refine ⟨h1, fun h ↦ h.elim h2 fun h ↦ ?_⟩
        have hoff := (C.pre.1.2.2.2.2.2.1.1 _ List.mem_cons_self).1.2
        rw [inRange_num (toNat_sub_of_le s1) (by omega)] at h
        have ha' := (ProverX64V3Clmul.Runtime.inRange_iff hres).mp ha
        unfold Apart at hoff
        rw [toNat_sub_of_le s1] at hoff
        simp only at ha' hoff
        omega
      · omega
      · omega
  -- a writable region shares no byte with another
  have hdis : ∀ {r r2 b n b2 n2}, r < 2 → r ≠ r2 →
      ((entryC cs als ret).regions (entryG m0 fsz (labs cs)))[r]? = some (b, n) →
      ((entryC cs als ret).regions (entryG m0 fsz (labs cs)))[r2]? = some (b2, n2) → Apart b n b2 n2 :=
    fun {r r2 b n b2 n2} hr hne h h' ↦ by
    obtain ⟨p1, w1, -⟩ := hreg h
    obtain ⟨p2, w2, -⟩ := hreg h'
    refine apart_of_disjoint w1 w2 p1 p2 fun a ha ha' ↦ ?_
    by_cases h2 : 2 ≤ r2
    · obtain ⟨-, -, hb⟩ := hro h' h2
      obtain ⟨-, -, h3, h4⟩ := hb a ha'
      rcases entry_region h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨j, q, rfl, -⟩
      · exact h3 (hfr a ha).1
      · exact h4 ha
      · omega
      · omega
    · have hx : ∀ a, InRange (base m0) (fsz + 8) a → ¬ InRange (reg m0 .rdi) 208 a := fun a h1 h2 ↦ by
        have hoff := (C.pre.1.2.2.2.2.2.1.1 _ List.mem_cons_self).1.2
        rw [inRange_num s4 (by omega)] at h1
        have h2' := (ProverX64V3Clmul.Runtime.inRange_iff hres).mp h2
        unfold Apart at hoff
        rw [toNat_sub_of_le s1] at hoff
        simp only at h2' hoff
        omega
      rcases entry_region h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨j, q, rfl, -⟩ <;>
        rcases entry_region h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨j', q', rfl, -⟩ <;>
        first
          | exact absurd rfl hne
          | exact hx a ha ha'
          | exact hx a ha' ha
          | omega
  have hrw : ∀ r, r ∉ (entryC cs als ret).ro → r < 2 ∨ 7 + cs.length ≤ r := fun r hr ↦ by
    by_contra hc
    refine hr (List.mem_range'.mpr ⟨r - 2, by omega, by omega⟩)
  have hlt : ∀ {r b n}, ((entryC cs als ret).regions (entryG m0 fsz (labs cs)))[r]? = some (b, n) →
      r < 7 + cs.length := fun h ↦ by
    have := regions_lt h
    simpa [entryC, Cut2.entry, Cut.entry, labs, gotLabs, gots, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using this
  refine At2.toRel (At2.entry2b ⟨fun r b n h ↦ (hreg h).2.1, fun r b n h i hi ↦ ((hreg h).2.2 _ (inRange_base hi)).1,
    fun r r2 b b2 n n2 hr hne h h' ↦ ?_⟩ (fun w hw i hi ↦ ?_)
    (fun r b n h i hi ↦ ((hreg h).2.2 _ (inRange_base hi)).2) (fun q hq ↦ ?_) ⟨σ0, ?_⟩)
  · exact hdis ((hrw r hr).resolve_right (Nat.not_le.mpr (hlt h))) hne h h'
  · rcases List.mem_append.mp hw with hw | hw
    · -- a GOT slot
      simp only [gotWords, List.mem_mapIdx] at hw
      obtain ⟨j, hj, rfl⟩ := hw
      have hq : (labs cs)[j]? = some (gotLabel gots[j], 8) := by
        rw [labs, List.getElem?_append_left (by simpa [gotLabs] using hj)]
        simp [gotLabs, List.getElem?_eq_getElem hj]
      have hb := entry_label_base (fsz := fsz) (rest := [(5, 208), (2, 48)]) (labs := labs cs)
        (lw := gotWords 2 gots ++ constWords 7 cs) (ret := ret) (ro := List.range' 2 (5 + cs.length))
        (bd := als.map fun a ↦ alignFact (7 + a.1) a.2) (m0 := m0) (k := k) (List.getElem?_eq_some_iff.mp hq).1
      have hmem : gots[j] ∈ runtimeSyms :=
        (by decide : ∀ l ∈ gots, l ∈ runtimeSyms) _ (List.getElem_mem hj)
      have hs := C.rtPre.2.2.2.2.1.1 _ hmem
      simp only at hi ⊢
      refine (congrArg _ (congrArg (· + _) hb)).trans ?_
      rw [(List.getElem?_eq_some_iff.mp hq).2, Nat.zero_add]
      exact byte_of_wordAt hs.1 hi
    · -- a constant
      obtain ⟨j, t, o, hj, rfl, hot⟩ := mem_constWords hw
      have hq : (labs cs)[4 + j]? = some (t.1, t.2.length) := by
        rw [labs, List.getElem?_append_right (by simp [gotLabs, gots])]
        simp [gotLabs, gots, hj]
      have hb := entry_label_base (fsz := fsz) (rest := [(5, 208), (2, 48)]) (labs := labs cs)
        (lw := gotWords 2 gots ++ constWords 7 cs) (ret := ret) (ro := List.range' 2 (5 + cs.length))
        (bd := als.map fun a ↦ alignFact (7 + a.1) a.2) (m0 := m0) (k := k) (List.getElem?_eq_some_iff.mp hq).1
      have ht : t ∈ layoutImage.tables := by
        simp only [constsOk, Bool.and_eq_true] at hcs
        have := List.all_eq_true.mp hcs.1 t (List.mem_of_getElem? hj)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1
      simp only at hi ⊢
      rw [show 7 + j = 1 + [((5 : Nat), (208 : Nat)), (2, 48)].length + (4 + j) from seven_add _]
      refine (congrArg _ (congrArg (· + _) hb)).trans ?_
      rw [(List.getElem?_eq_some_iff.mp hq).2]
      refine ((C.pre.2.file.table t ht).1 (o + i) (by omega)).trans ?_
      show some _ = some (byteOf (BitVec.ofNat 64 (leWord t.2 o)) i)
      rw [byteOf_leWord _ _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
  · -- an alignment
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    simp only [constsOk, Bool.and_eq_true] at hcs
    have h := List.all_eq_true.mp hcs.2 a ha
    split at h
    · rename_i t ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hq : (labs cs)[4 + a.1]? = some (t.1, t.2.length) := by
        rw [labs, List.getElem?_append_right (by simp [gotLabs, gots])]
        simp [gotLabs, gots, ht]
      have hb := entry_label_base (fsz := fsz) (rest := [(5, 208), (2, 48)]) (labs := labs cs)
        (lw := gotWords 2 gots ++ constWords 7 cs) (ret := ret) (ro := List.range' 2 (5 + cs.length))
        (bd := als.map fun a ↦ alignFact (7 + a.1) a.2) (m0 := m0) (k := k) (List.getElem?_eq_some_iff.mp hq).1
      rw [(List.getElem?_eq_some_iff.mp hq).2] at hb
      have hal := C.pre.2.link.align _ h.1
      simp only [alignFact, Sym.eval]
      rw [show 7 + a.1 = 1 + [((5 : Nat), (208 : Nat)), (2, 48)].length + (4 + a.1) from seven_add _]
      refine lt_of_eq_of_lt (congrArg (fun x : BitVec 64 ↦ (BinOp.apply .and .W64 (x + BitVec.ofInt 64 0)
        (BitVec.ofNat 64 (a.2 - 1))).toNat) hb) ?_
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
      rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
      have h2 := h.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      have hpow : ∃ e, a.2 = 2 ^ e ∧ e < 64 := by
        rcases h2 with h | h | h
        · exact ⟨3, h, by decide⟩
        · exact ⟨4, h, by decide⟩
        · exact ⟨5, h, by decide⟩
      obtain ⟨e, he, he64⟩ := hpow
      have hlt : 2 ^ e < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) he64
      rw [he] at hal ⊢
      rw [Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]
      exact lt_of_eq_of_lt hal (by decide)
    · cases h
  · have hbl : blks (nbC cs) (entryC cs als ret) (entryG m0 fsz (labs cs)) = [] := by
      refine List.drop_eq_nil_of_le ?_
      simp [entryC, Cut2.entry, Cut.entry, Cut.regions, labs, gotLabs, gots, nbC]
      omega
    rw [hbx, hbl]
    exact C.held hP

end

#guard_axioms Ctx.atEntry

end ProverAsm.Bus.X64.LayoutOf.Body
