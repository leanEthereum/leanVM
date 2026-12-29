module

public import ProverAsm.Bus.X64.LayoutTables.Named.Cuts
public import ProverAsm.Bus.X64.LayoutTables.ContractForm
public import ProverAsm.Bus.X64.LayoutTables.Term.Alloc
public import ProverAsm.Bus.X64.LayoutTables.Heap

/-!
# `named`: memory and the entry state

The function's frame is 80 bytes (`Term.Ctx` with `F = 80` and no callee-only regions). The result, the GOT slots,
the names' table and the names' bytes are the function's to read (`Mine`): no cut's dirty range reaches them.

Every cut's first four regions are `rs0`, its label regions the GOT slots and its dirty ranges on the frame or the
slot (`NStd`): their bases (`base0`), and with name `i`'s `&str` at region 4 a standard cut (`std_cut`: `N = 5`,
the result `W = [1]`).

`Made σ d buf names xs`: the copies so far. The runtime at `σ`; the buffer's first slots the strings `names`
holding the first names; the call's new live blocks the buffer's, the names' and the spare ones `xs` (a copy not
yet in its slot), each handed out during the call.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Named

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.LayoutTables.Term (Ctx Ctx.of_pre Out Hp Mine StdCut DirtyOk mine_of_region not_inRegions_nil
  base17)

set_option Elab.async false

@[expose] public section

/-- A cut's first regions are `rs0`, its label regions the GOT slots, and its dirty ranges are on the
frame or born regions. -/
def NStd (c : Cut2) : Bool := c.rs.take 4 == rs0 && c.labels == labs && DirtyOk 80 c

/-! ## The entry state -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cs : List String} {ps : List (BitVec 64)}
  {m0 : MachineData}

/-- The entry state, unpacked. -/
theorem pre_parts (hpre : NamedPre rt S σ0 cs ps m0) :
    RtPre rt S σ0 m0 ∧ m0.df = false ∧ StrsAt m0.dmem (reg m0 .rsi) cs ps ∧
      (reg m0 .rdx).toNat = cs.length ∧ 0 < cs.length ∧ 24 * cs.length < 2 ^ 63 ∧
      Mapped m0.dmem (reg m0 .rdi) 24 ∧ Regions σ0 m0 S [(reg m0 .rdi, 24)] ∧
      ReadOnly σ0 S (strsRegions (reg m0 .rsi) cs ps) [(reg m0 .rdi, 24)] m0 := hpre

/-- **The frame's context.** -/
theorem ctx (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S) : Ctx 80 S [] σ0 m0 :=
  Ctx.of_pre (pre_parts hpre).1 hS fun _ h => (not_inRegions_nil h).elim

/-- **The result is the function's** until the exit: its 24 bytes. -/
theorem res_mine (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S) {i : Nat} (hi : i < 24) :
    Mine [] σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, -, hmap, ⟨hall, -⟩, -⟩ := pre_parts hpre
  obtain ⟨hoff, hown, -⟩ := hall _ List.mem_cons_self
  exact mine_of_region (ctx hpre hS) hmap hoff hown (fun _ _ => not_inRegions_nil) hi

/-- **What the function reads is its to read**: the names' table and the names' bytes. -/
theorem ro_mine (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S) {r : BitVec 64 × Nat}
    (hr : r ∈ strsRegions (reg m0 .rsi) cs ps) {i : Nat} (hi : i < r.2) :
    Mine [] σ0 S m0 (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hmap, hoff, hown, -⟩ := (pre_parts hpre).2.2.2.2.2.2.2.2 r hr
  exact mine_of_region (ctx hpre hS) hmap hoff hown (fun _ _ => not_inRegions_nil) hi

/-- What the function reads is apart from the result. -/
theorem ro_apart (hpre : NamedPre rt S σ0 cs ps m0) {r : BitVec 64 × Nat}
    (hr : r ∈ strsRegions (reg m0 .rsi) cs ps) : Apart r.1 r.2 (reg m0 .rdi) 24 :=
  ((pre_parts hpre).2.2.2.2.2.2.2.2 r hr).2.2.2 _ List.mem_cons_self

/-- What the function reads does not wrap. -/
theorem ro_noWrap (hpre : NamedPre rt S σ0 cs ps m0) {r : BitVec 64 × Nat}
    (hr : r ∈ strsRegions (reg m0 .rsi) cs ps) : NoWrap r.1 r.2 :=
  ((pre_parts hpre).2.2.2.2.2.2.2.2 r hr).2.1.1

omit [Host] in
/-- The names' table is a region the function reads. -/
theorem tbl_mem : (reg m0 .rsi, 16 * cs.length) ∈ strsRegions (reg m0 .rsi) cs ps := List.mem_cons_self

omit [Host] in
/-- Name `j`'s bytes are a region the function reads. -/
theorem str_mem {a : BitVec 64} {j : Nat} (hj : j < cs.length) (hj' : j < ps.length) :
    (ps[j], cs[j].utf8ByteSize) ∈ strsRegions a cs ps := by
  refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(ps[j], cs[j]), ?_, rfl⟩)
  have hz : j < (ps.zip cs).length := by simp only [List.length_zip]; omega
  have := List.getElem_mem hz
  rwa [List.getElem_zip] at this

omit [Host] in
/-- A GOT slot of `syms` is a runtime slot. -/
theorem syms_runtime {l : Label} (hl : l ∈ syms) : l ∈ runtimeSyms := by
  simp only [syms, List.mem_cons, List.not_mem_nil] at hl
  rcases hl with rfl | rfl | hl <;> simp_all [runtimeSyms]

/-- **The GOT slots are the function's to read.** -/
theorem got_mine (hpre : NamedPre rt S σ0 cs ps m0) {l : Label} (hl : l ∈ syms) {i : Nat}
    (hi : i < 8) : Mine [] σ0 S m0 (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hrt, -⟩ := pre_parts hpre
  have hm := syms_runtime hl
  exact ⟨by rw [GotSlots.byte hrt.2.2.2.2.1 hm hi]; rfl, (hrt.2.2.2.2.1.1 _ hm).2.2 i hi,
    hrt.2.2.2.2.2 _ hm i hi, not_inRegions_nil⟩

/-- Name `i`'s `&str`, 16 bytes into the table, does not wrap. -/
theorem name_noWrap (hpre : NamedPre rt S σ0 cs ps m0) {i : Nat} (hi : i < cs.length) :
    (reg m0 .rsi).toNat + 16 * cs.length ≤ 2 ^ 64 ∧
      (reg m0 .rsi + BitVec.ofNat 64 (16 * i)).toNat = (reg m0 .rsi).toNat + 16 * i := by
  have h := ro_noWrap hpre (tbl_mem (m0 := m0) (cs := cs) (ps := ps))
  unfold NoWrap at h
  exact ⟨h, toNat_add_ofNat _ _ (by dsimp only at h; omega)⟩

/-- **Name `i`'s `&str` is the function's to read.** -/
theorem name_mine (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S) {i : Nat} (hi : i < cs.length) {j : Nat}
    (hj : j < 16) : Mine [] σ0 S m0 (reg m0 .rsi + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ro_mine hpre hS (tbl_mem (m0 := m0) (cs := cs) (ps := ps)) (by dsimp only; omega)

end

/-! ## The regions every cut has -/

/-- The bases of the regions every cut has, by the ghosts. -/
def Bases [Kraken.Labels] (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 17 = rspOf m0 - BitVec.ofNat 64 80 ∧ g 5 = reg m0 .rdi ∧ g 18 = gotAddr "malloc" ∧ g 19 = gotAddr "memcpy"

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {cs : List String} {ps : List (BitVec 64)}
  {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

set_option linter.deprecated false in
omit [Host] in
theorem rs_get (hc : NStd c = true) {i : Nat} (hi : i < 4) : c.rs[i]? = rs0[i]? := by
  simp only [NStd, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1.1, List.getElem?_take, if_pos hi]

theorem region_get (hc : NStd c = true) {d : MachineData} {i : Nat} (hi : i < 4) :
    (c.envAt k g d).regions[i]? = (rs0[i]?).map fun p => (g p.1, p.2) := by
  show (c.regions g)[i]? = _
  rw [Cut.regions_get, rs_get hc hi]

omit [Host] in
theorem std0_dirty (hc : NStd c = true) : DirtyOk 80 c = true := by
  simp only [NStd, Bool.and_eq_true] at hc
  exact hc.2

/-- **The bases of the regions every cut has.** -/
theorem base0 (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : NStd c = true) :
    Bases m0 g := by
  have hl : c.labels = labs := by
    simp only [NStd, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.2
  have hlab : ∀ l j, labs.lookup l = some j →
      (c.envAt k g st.data).base j = (Kraken.Labels.label! l).toBitVec :=
    fun l j hj => hA.m.labels l j (by
      show c.S.labels.lookup l = _; simp only [Cut2.S, init]; rw [hl]; exact hj)
  have h2 := hlab (gotLabel "malloc") 2 rfl
  have h3 := hlab (gotLabel "memcpy") 3 rfl
  rw [Env.base_eq (region_get (k := k) (g := g) (d := st.data) hc (i := 2) (by decide))] at h2
  rw [Env.base_eq (region_get (k := k) (g := g) (d := st.data) hc (i := 3) (by decide))] at h3
  exact ⟨base17 hA, hA.fixed.regs .rdi, h2, h3⟩

/-- **A `NStd` cut is standard**, its region 4 (if any) name `i`'s `&str`. -/
theorem std_cut (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S) (hc : NStd c = true) (hg : Bases m0 g)
    (hname : ∀ x sz, c.rs[4]? = some (x, sz) →
      x = 21 ∧ sz = 16 ∧ ∃ i < cs.length, g 21 = reg m0 .rsi + BitVec.ofNat 64 (16 * i)) :
    StdCut 80 5 [1] [] σ0 S m0 c g := by
  obtain ⟨h17, h5, h18, h19⟩ := hg
  obtain ⟨hrt, -, -, -, -, -, -, ⟨hall, -⟩, -⟩ := pre_parts hpre
  have hreg : ∀ i, i < 4 → (c.regions g)[i]? = (rs0[i]?).map fun p => (g p.1, p.2) :=
    fun i hi => by rw [Cut.regions_get, rs_get hc hi]
  refine ⟨by rw [hreg 0 (by decide), ← h17]; rfl, fun i b sz hi0 hi hb => ?_, fun i hi b sz hb => ?_,
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; decide⟩
  · match i, hi0, hi with
    | 1, _, _ =>
      rw [hreg 1 (by decide)] at hb
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h5]
      exact ⟨by decide, (hall _ List.mem_cons_self).1.1, fun j hj => res_mine hpre hS hj⟩
    | 2, _, _ =>
      rw [hreg 2 (by decide)] at hb
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h18]
      exact ⟨by decide, (hrt.2.2.2.2.1.1 _ (syms_runtime (by simp [syms]))).2.1,
        fun j hj => got_mine hpre (by simp [syms]) hj⟩
    | 3, _, _ =>
      rw [hreg 3 (by decide)] at hb
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h19]
      exact ⟨by decide, (hrt.2.2.2.2.1.1 _ (syms_runtime (by simp [syms]))).2.1,
        fun j hj => got_mine hpre (by simp [syms]) hj⟩
    | 4, _, _ =>
      rw [Cut.regions_get] at hb
      obtain ⟨⟨x, sz'⟩, hx, he⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨rfl, rfl, i, hi, h21⟩ := hname x sz' hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨hnw, ht⟩ := name_noWrap hpre hi
      refine ⟨by decide, ?_, fun j hj => ?_⟩
      · unfold NoWrap; rw [h21, ht]; omega
      · rw [h21]; exact name_mine hpre hS hi hj
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    rw [hreg 1 (by decide)] at hb
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h5]
    exact (hall _ List.mem_cons_self).2.2

end

/-! ## The copies so far -/

/-- **The copies so far**: the runtime at `σ`; the buffer's first slots the strings `names`, holding the first
names; the call's new live blocks (newest first) the spare blocks `xs`, the buffer's and the names'. -/
def Made [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (cs : List String) (σ : RtState)
    (d : MachineData) (buf : BitVec 64) (names : List Buf) (xs : List (BitVec 64 × Nat)) : Prop :=
  RtOk rt σ0 m0 σ d ∧ names.length ≤ cs.length ∧
    (∀ j (h : j < names.length) (h' : j < cs.length), StringAt d.dmem (off buf (24 * j)) names[j] cs[j]) ∧
    ∃ bs, bs.Perm (xs ++ (buf, 24 * cs.length) :: names.flatMap (·.block 1)) ∧ σ.live = bs ++ σ0.live ∧
      ∀ b ∈ bs, NewBlk σ0 m0 σ d b.1 b.2

/-- The bytes `Made` keeps: the filled slots and the names' blocks. -/
def kept (buf : BitVec 64) (names : List Buf) : List (BitVec 64 × Nat) :=
  (buf, 24 * names.length) :: names.flatMap (·.block 1)

section
variable [Kraken.Labels] {rt : Runtime} {σ0 σ : RtState} {m0 d d' : MachineData} {cs : List String}
  {buf : BitVec 64} {names : List Buf} {xs : List (BitVec 64 × Nat)}

/-- A block of the copies' or a spare one is live and new. -/
theorem made_live (hB : Made rt σ0 m0 cs σ d buf names xs) {b : BitVec 64 × Nat}
    (hb : b ∈ xs ++ (buf, 24 * cs.length) :: names.flatMap (·.block 1)) :
    b ∈ σ.live ∧ NewBlk σ0 m0 σ d b.1 b.2 := by
  obtain ⟨-, -, -, bs, hperm, hl, hnew⟩ := hB
  have hb' := hperm.symm.subset hb
  exact ⟨by rw [hl]; exact List.mem_append_left _ hb', hnew b hb'⟩

/-- **A byte of the copies' blocks or the spare ones** was the runtime's or not data memory at the entry, is not
the runtime's now, and is data memory. -/
theorem made_byte (hB : Made rt σ0 m0 cs σ d buf names xs) {p : BitVec 64}
    (hp : InRegions (xs ++ (buf, 24 * cs.length) :: names.flatMap (·.block 1)) p) :
    (σ0.own p ∨ Unm m0 p) ∧ ¬σ.own p ∧ (d.dmem.get? p).isSome := by
  obtain ⟨b, hb, hr⟩ := hp
  have hb' := (made_live hB hb).2
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b.1) (a := p) (n := b.2)
    (by unfold InRange at hr; rw [BitVec.toNat_sub] at hr; have := hb'.2.1; unfold NoWrap at this; omega)
    (by unfold InRange at hr; rw [BitVec.toNat_sub] at hr; have := hb'.2.1; unfold NoWrap at this; omega)
  exact ⟨(hb'.2.2 i hi).1, (hb'.2.2 i hi).2, hb'.1 i hi⟩

/-- **A byte that was data memory at the entry, not the runtime's, is none of the copies'.** -/
theorem not_made (hB : Made rt σ0 m0 cs σ d buf names xs) {p : BitVec 64}
    (hm : (m0.dmem.get? p).isSome) (ho : ¬σ0.own p) :
    ¬InRegions (xs ++ (buf, 24 * cs.length) :: names.flatMap (·.block 1)) p := fun hp =>
  (made_byte hB hp).1.elim ho fun hu => by
    unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at hm; cases hm

/-- The copies' blocks and the spare ones are pairwise apart. -/
theorem made_pairwise (hB : Made rt σ0 m0 cs σ d buf names xs) :
    (xs ++ (buf, 24 * cs.length) :: names.flatMap (·.block 1)).Pairwise
      (fun b b' => Apart b.1 b.2 b'.1 b'.2) := by
  obtain ⟨hrt, -, -, bs, hperm, hl, -⟩ := hB
  have hd := hrt.1.2.1.2.1
  unfold LiveDisjoint at hd
  rw [hl] at hd
  exact (hperm.pairwise_iff fun {x y} (h : Apart x.1 x.2 y.1 y.2) => by
    unfold Apart at h ⊢; omega).1 (List.pairwise_append.mp hd).1

omit [Kraken.Labels] in
/-- The bytes `Made` keeps are among its blocks': a filled slot's in the buffer. -/
theorem kept_sub (hn : names.length ≤ cs.length) {p : BitVec 64} (hp : InRegions (kept buf names) p) :
    InRegions (xs ++ (buf, 24 * cs.length) :: names.flatMap (·.block 1)) p := by
  obtain ⟨b, hb, hr⟩ := hp
  rcases List.mem_cons.mp hb with rfl | hb
  · refine inRegions_right ⟨_, List.mem_cons_self, ?_⟩
    unfold InRange at hr ⊢
    dsimp only at hr ⊢
    omega
  · exact inRegions_right ⟨b, List.mem_cons_of_mem _ hb, hr⟩

omit [Kraken.Labels] in
/-- **The filled slots across memory that changed off the bytes `Made` keeps.** -/
theorem slots_move
    (hstr : ∀ j (h : j < names.length) (h' : j < cs.length), StringAt d.dmem (off buf (24 * j)) names[j] cs[j])
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ p, R p → ¬InRegions (kept buf names) p) :
    ∀ j (h : j < names.length) (h' : j < cs.length), StringAt d'.dmem (off buf (24 * j)) names[j] cs[j] := by
  intro j hj hj'
  refine (hstr j hj hj').move (fun i hi => hs _ fun hr => hR _ hr ⟨_, List.mem_cons_self, ?_⟩)
    fun p ⟨b, hb, hr⟩ => hs p fun hR' => hR p hR'
      ⟨b, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨names[j], List.getElem_mem hj, hb⟩), hr⟩
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_add (by omega)

/-- **A spare block holds none of the bytes the copies keep.** -/
theorem spare_not_kept (hB : Made rt σ0 m0 cs σ d buf names xs) {x : BitVec 64 × Nat} (hx : x ∈ xs)
    {p : BitVec 64} (hp : InRange x.1 x.2 p) : ¬InRegions (kept buf names) p := fun hin => by
  obtain ⟨b, hb, hr⟩ := kept_sub (xs := []) hB.2.1 hin
  rw [List.nil_append] at hb
  have hpw := made_pairwise hB
  rw [List.pairwise_append] at hpw
  have hap := hpw.2.2 x hx b hb
  have hnx := (made_live hB (List.mem_append_left _ hx)).2.2.1
  have hnb := (made_live hB (List.mem_append_right _ hb)).2.2.1
  unfold Apart at hap
  unfold NoWrap at hnx hnb
  rw [inRange_iff hnx] at hp
  rw [inRange_iff hnb] at hr
  omega

/-- **The copies across memory that changed off the bytes they keep**, the runtime at `σ`. -/
theorem Made.frame (hB : Made rt σ0 m0 cs σ d buf names xs) (hrt : RtOk rt σ0 m0 σ d')
    (hk : Kept d.dmem d'.dmem) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ p, R p → ¬InRegions (kept buf names) p) : Made rt σ0 m0 cs σ d' buf names xs := by
  obtain ⟨-, hn, hstr, bs, hperm, hl, hnew⟩ := hB
  exact ⟨hrt, hn, slots_move hstr hs hR, bs, hperm, hl, fun b hb => (hnew b hb).kept hk⟩

/-- **The copies across a call** that keeps data memory outside the runtime's (`RtPost.keep`), writes off the bytes they
keep, owns only what the runtime owned or what was not data memory, and adds the new live blocks `ns`. -/
theorem Made.call (hB : Made rt σ0 m0 cs σ d buf names xs) {σ' : RtState} (hrt : RtOk rt σ0 m0 σ' d')
    (hk : KeptRel (rtRel σ.own) d.dmem d'.dmem) (hown : ∀ a, σ'.own a → σ.own a ∨ (d.dmem.get? a).isNone)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ p, R p → ¬InRegions (kept buf names) p) {ns : List (BitVec 64 × Nat)}
    (hl : σ'.live = ns ++ σ.live) (hn : ∀ b ∈ ns, NewBlk σ0 m0 σ' d' b.1 b.2) :
    Made rt σ0 m0 cs σ' d' buf names (ns ++ xs) := by
  obtain ⟨-, hn0, hstr, bs, hperm, hl0, hnew⟩ := hB
  refine ⟨hrt, hn0, slots_move hstr hs hR, ns ++ bs,
    by rw [List.append_assoc]; exact hperm.append_left _, by rw [hl, hl0, List.append_assoc],
    fun b hb => ?_⟩
  rcases List.mem_append.mp hb with hb | hb
  · exact hn b hb
  · exact (hnew b hb).step_rt hk hown fun i hi => (hnew b hb).2.2 i hi |>.2

/-- **A name's copy in its slot**: the slot after the filled ones holds the string `nb`, whose block is the spare
one; the writes off the bytes `Made` keeps. -/
theorem Made.push (hB : Made rt σ0 m0 cs σ d buf names xs) (hrt : RtOk rt σ0 m0 σ d')
    (hk : Kept d.dmem d'.dmem) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ p, R p → ¬InRegions (kept buf names) p) {nb : Buf} (hi : names.length < cs.length)
    (hstr : StringAt d'.dmem (off buf (24 * names.length)) nb cs[names.length])
    (hxs : xs.Perm (nb.block 1)) : Made rt σ0 m0 cs σ d' buf (names ++ [nb]) [] := by
  obtain ⟨-, -, hstr0, bs, hperm, hl, hnew⟩ := hB
  have hs0 := slots_move hstr0 hs hR
  refine ⟨hrt, by simp only [List.length_append, List.length_singleton]; omega, fun j hj hj' => ?_, bs,
    hperm.trans ((hxs.append_right _).trans (List.perm_append_comm.trans
      (List.Perm.of_eq (by simp [List.flatMap_append])))), hl, fun b hb => (hnew b hb).kept hk⟩
  simp only [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge j names.length with hj0 | hj0
  · rw [List.getElem_append_left hj0]
    exact hs0 j hj0 hj'
  · obtain rfl : j = names.length := by omega
    rw [List.getElem_concat_length rfl]
    exact hstr

end

/-! ## The cuts' invariants -/

section
variable [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (cs : List String)
  (ps : List (BitVec 64))

/-- After `malloc(24 · n)`: the runtime at some `σ1`, and RAX (ghost 20) null with the live blocks as they were,
or the buffer, a new live block of `24 · n` bytes. -/
def PPm : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ ∃ σ1, RtOk rt σ0 m0 σ1 d ∧ ((g 20 = 0 ∧ σ1.live = σ0.live) ∨
    (g 20 ≠ 0 ∧ σ1.live = (g 20, 24 * cs.length) :: σ0.live ∧
      NewBlk σ0 m0 σ1 d (g 20) (24 * cs.length) ∧ (g 20).toNat % 8 = 0))

/-- Name `i`'s place: its index (23), its `&str` (21) and its slot (22) in the buffer (20). -/
def Pos (i : Nat) (g : Nat → BitVec 64) : Prop :=
  i < cs.length ∧ (g 23).toNat = i ∧ g 21 = reg m0 .rsi + BitVec.ofNat 64 (16 * i) ∧
    g 22 = g 20 + BitVec.ofNat 64 (24 * i) ∧ g 20 ≠ 0 ∧ (g 20).toNat % 8 = 0

/-- The loop at name `i`, the spare blocks `xs`: the first `i` names copied. -/
def Loop (i : Nat) (xs : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ Pos m0 cs i g ∧ ∃ σ names, names.length = i ∧ Made rt σ0 m0 cs σ d (g 20) names xs

/-- Name `i` has a positive length (24) below `2 ^ 63`, its bytes at `ps[i]`. -/
def Len (i : Nat) (g : Nat → BitVec 64) : Prop :=
  ∃ s p, cs[i]? = some s ∧ ps[i]? = some p ∧ (g 24).toNat = s.utf8ByteSize ∧ 0 < s.utf8ByteSize ∧
    s.utf8ByteSize < 2 ^ 63

/-- At `lh`: the loop at name `i`. -/
def PH (i : Nat) : (Nat → BitVec 64) → MachineData → Prop := Loop rt σ0 m0 cs i []

/-- At `lp`: a positive length. -/
def PP (i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => Loop rt σ0 m0 cs i [] g d ∧ Len cs ps i g

/-- After `malloc(len)`: the name's bytes (26), and RAX (25) null with no spare block, or the copy's new block. -/
def PK (i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => Len cs ps i g ∧ ps[i]? = some (g 26) ∧
    ((g 25 = 0 ∧ Loop rt σ0 m0 cs i [] g d) ∨ (g 25 ≠ 0 ∧ Loop rt σ0 m0 cs i [(g 25, (g 24).toNat)] g d))

/-- At `lq`: the copy's new block. -/
def PQ (i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => Len cs ps i g ∧ ps[i]? = some (g 26) ∧ g 25 ≠ 0 ∧ Loop rt σ0 m0 cs i [(g 25, (g 24).toNat)] g d

/-- At `lc`: the copy holds the name's bytes. -/
def PC (i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => Len cs ps i g ∧ g 25 ≠ 0 ∧ Loop rt σ0 m0 cs i [(g 25, (g 24).toNat)] g d ∧
    ∀ s, cs[i]? = some s → BytesAt d.dmem (g 25) s.toUTF8.toList

end

section
variable [Host]

/-- Where a run of `named` ends: the return with `NamedPost`, or a stop entry. -/
def Done (rt : Runtime) (S : Nat) (σ0 : RtState) (cs : List String) (m0 : MachineData) (st : MachineState) :
    Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ NamedPost rt S σ0 cs m0 st.data) ∨ AtStop st

end

end

end ProverAsm.Bus.X64.LayoutTables.Named
