module

public import ProverAsm.Bus.X64.LayoutTables.FormAdd.Facts
public import ProverAsm.Bus.X64.LayoutTables.FormAdd.Tree
import Elf.X64.Sym.Cfg.RtPost

/-!
# `add`'s memory along the drop of `other`

After `add_scaled` the result's tree `n` (in `self`, then copied to the result) is built, and `other`'s tree is
dropped a key and a node at a time. `MemAt σ a L d`: the runtime at `σ` owns what `σX` does or was not data
memory (`RtOk`); its live blocks are the result's tree's, `other`'s still live (`L`, as at the entry) and the
others of the entry; the form at `a` holds `f.add g` with its tree's blocks handed out as `FormAddPost` states
(`ResBlk`).

`MemAt.frame`: across writes to bytes of no live block, of no form, none the runtime's (the frame).
`MemAt.call`: across a callee (`dying_next`, `free`) that frees the blocks `D` of `L` and writes the frame.
-/

namespace ProverAsm.Bus.X64.LayoutTables.FormAdd

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (Front FrontAt count inRange_nat inRange_off apart_of_mem
  nodup_of_apart apart_symm)
open ProverAsm.Bus.X64.LayoutOf.DropForms (keysFrom)

set_option Elab.async false

@[expose] public section

/-- `a ↦ off a i` over a list of the bytes `i`. -/
abbrev byteAt (b : BitVec 64 × Nat) (i : Nat) : BitVec 64 := b.1 + BitVec.ofNat 64 i

section
variable [Kraken.Labels]

/-- **The result's blocks** at `σ` in `d`: data memory, not wrapping, each byte the runtime's at the entry, not
data memory then or `self`'s tree's, none the runtime's now, off the stack; pairwise apart. -/
def ResBlk (σ0 : RtState) (S : Nat) (tf : Option Node) (m0 : MachineData) (σ : RtState) (n : Option Node)
    (d : MachineData) : Prop :=
  (∀ b ∈ formBlocks n, Mapped d.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ ∀ i < b.2,
    (σ0.own (byteAt b i) ∨ Unm m0 (byteAt b i) ∨ InRegions (formBlocks tf) (byteAt b i)) ∧
      ¬σ.own (byteAt b i) ∧ ¬scratchRet m0 S (byteAt b i)) ∧
    (formBlocks n).Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)

/-- **The memory at `σ`**, the result at `a`, `other`'s live blocks `L`; the result's tree occupied when `self`'s
was. -/
def MemAt (rt : Runtime) (S : Nat) (σ0 : RtState) (f g : FormRs) (tf tg : Option Node) (m0 : MachineData)
    (σ : RtState) (a : BitVec 64) (L : List (BitVec 64 × Nat)) (d : MachineData) : Prop :=
  ∃ n rest Fd, RtOk rt (σX σ0 (gone tf tg)) m0 σ d ∧ σ0.live.Perm (gone tf tg ++ rest) ∧
    σ.live.Perm (formBlocks n ++ L ++ rest) ∧ (L ++ Fd).Perm (formBlocks tg) ∧
    (∀ b ∈ L, ∀ i < b.2, d.dmem.get? (byteAt b i) = m0.dmem.get? (byteAt b i)) ∧
    FormAt d.dmem a (f.add g) n ∧ ResBlk σ0 S tf m0 σ n d ∧
    HeightKept m0.dmem d.dmem (reg m0 .rsi) a g (f.add g).terms.length ∧ (Occupied tf → Occupied n)

end

/-- Erasing `D` from a list that is `D` and `r`. -/
theorem foldl_erase_perm {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (D : List α) {l r : List α}, l.Perm (D ++ r) → (D.foldl List.erase l).Perm r
  | [], _, _, h => h
  | x :: D, l, r, h => by
    rw [List.foldl_cons]
    refine foldl_erase_perm D ((h.erase x).trans ?_)
    simp

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

omit [Host] in
/-- `other`'s blocks are among the trees'. -/
theorem tg_gone {b : BitVec 64 × Nat} (hb : b ∈ formBlocks tg) : b ∈ gone tf tg := List.mem_append_right _ hb

omit [Host] in
/-- A live block of `other`'s tree. -/
theorem live_tg {L Fd : List (BitVec 64 × Nat)} (hp : (L ++ Fd).Perm (formBlocks tg)) {b : BitVec 64 × Nat}
    (hb : b ∈ L) : b ∈ formBlocks tg :=
  hp.mem_iff.mp (List.mem_append_left _ hb)

omit [Host] in
/-- The result's 24 bytes at `a`, `self` or the result: an object of the precondition's. -/
theorem a_objs {a : BitVec 64} (ha : a = reg m0 .rdi ∨ a = reg m0 .rsi) : (a, 24) ∈ objs tf tg m0 := by
  rcases ha with rfl | rfl
  · exact rdi_objs
  · exact rsi_objs

omit [Host] in
theorem a_forms {a : BitVec 64} (ha : a = reg m0 .rdi ∨ a = reg m0 .rsi) :
    (a, 24) ∈ [(reg m0 .rdi, 24), (reg m0 .rsi, 24), (reg m0 .rdx, 24)] := by
  rcases ha with rfl | rfl <;> simp

/-- **No byte of the three forms is the runtime's** at a `σ` of a `MemAt`. -/
theorem forms_not_own (hpre : FormAddPre rt S σ0 f g tf tg m0) {σ : RtState} {d : MachineData}
    (hrt : RtOk rt (σX σ0 (gone tf tg)) m0 σ d) :
    NotOwned σ [(reg m0 .rdi, 24), (reg m0 .rsi, 24), (reg m0 .rdx, 24)] := fun p ⟨x, hx, hin⟩ h => by
  have hnw := (objs_offStack hpre (List.mem_append_left _ hx)).1
  obtain ⟨i, hi, rfl⟩ := addr_of_range (inRange_nat hnw hin).1 (inRange_nat hnw hin).2
  rcases hrt.2 _ h with (h | h) | h
  · exact (pre_parts hpre).2.2.2.2.2.2.2 _ ⟨x, hx, hin⟩ h
  · exact form_not_gone hpre hx hi h
  · have := ((pre_parts hpre).2.2.2.2.2.2.1 _ hx).1 i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **A byte of the result's form is the runtime's at no `σ` of a `MemAt`**. -/
theorem a_not_own (hpre : FormAddPre rt S σ0 f g tf tg m0) {σ : RtState} {d : MachineData}
    (hrt : RtOk rt (σX σ0 (gone tf tg)) m0 σ d) {a : BitVec 64} (ha : a = reg m0 .rdi ∨ a = reg m0 .rsi)
    {i : Nat} (hi : i < 24) : ¬σ.own (a + BitVec.ofNat 64 i) :=
  forms_not_own hpre hrt _ ⟨_, a_forms ha, inRange_off (n := 24) hi (by decide)⟩

omit [Host] in
/-- **The result's form across a change** that copies its 24 bytes from `a` to `a'` and keeps its tree's
blocks. -/
theorem res_move {a a' : BitVec 64} {n : Option Node} {d d' : MachineData} (hF : FormAt d.dmem a (f.add g) n)
    (hH : HeightKept m0.dmem d.dmem (reg m0 .rsi) a g (f.add g).terms.length)
    (hs : ∀ i < 24, d'.dmem.get? (a' + BitVec.ofNat 64 i) = d.dmem.get? (a + BitVec.ofNat 64 i))
    (hb : ∀ p, InRegions (formBlocks n) p → d'.dmem.get? p = d.dmem.get? p) :
    FormAt d'.dmem a' (f.add g) n ∧
      HeightKept m0.dmem d'.dmem (reg m0 .rsi) a' g (f.add g).terms.length :=
  ⟨hF.move hs hb, fun h1 h2 i hi => by
    obtain ⟨h, hu, hle⟩ := hH h1 h2 i hi
    refine ⟨h, UsizeAt.move hu fun j hj => ?_, hle⟩
    rw [off, off, addr_add, addr_add]
    exact hs _ (by omega)⟩

/-- A tree block's byte is in none of the three forms. -/
theorem gone_not_form (hpre : FormAddPre rt S σ0 f g tf tg m0) {x : BitVec 64 × Nat}
    (hx : x ∈ [(reg m0 .rdi, 24), (reg m0 .rsi, 24), (reg m0 .rdx, 24)]) {b : BitVec 64 × Nat}
    (hb : b ∈ gone tf tg) {i : Nat} (hi : i < b.2) : ¬InRange x.1 x.2 (byteAt b i) :=
  not_in_apart (apart_symm ((List.pairwise_append.mp (objs_pairwise hpre)).2.2 x hx b hb))
    (gone_facts hpre hb).2.2.1 (objs_offStack hpre (List.mem_append_left _ hx)).1 hi

/-- `self`'s tree's blocks and `other`'s are apart. -/
theorem tf_tg_apart (hpre : FormAddPre rt S σ0 f g tf tg m0) {b c : BitVec 64 × Nat} (hb : b ∈ formBlocks tf)
    (hc : c ∈ formBlocks tg) : Apart b.1 b.2 c.1 c.2 :=
  (List.pairwise_append.mp (gone_pairwise hpre)).2.2 b hb c hc

/-- **A byte of a result's block is in no block of `other`'s tree.** -/
theorem res_not_tg (hpre : FormAddPre rt S σ0 f g tf tg m0) {p : BitVec 64}
    (hp : σ0.own p ∨ Unm m0 p ∨ InRegions (formBlocks tf) p) {c : BitVec 64 × Nat} (hc : c ∈ formBlocks tg) :
    ¬InRange c.1 c.2 p := fun hin => by
  obtain ⟨hl, hmap, hnw, -⟩ := gone_facts hpre (tg_gone (tf := tf) hc)
  obtain ⟨i, hi, rfl⟩ := addr_of_range (inRange_nat hnw hin).1 (inRange_nat hnw hin).2
  rcases hp with h | h | ⟨b, hb, hin'⟩
  · exact hpre.1.2.2.1.1 c hl i hi h
  · have := hmap i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this
  · exact not_in_apart (apart_symm (tf_tg_apart hpre hb hc)) hnw (gone_facts hpre (List.mem_append_left _ hb)).2.2.1
      hi hin'

/-- **A byte of a result's block is in none of the three forms.** -/
theorem res_not_form (hpre : FormAddPre rt S σ0 f g tf tg m0) {p : BitVec 64}
    (hp : σ0.own p ∨ Unm m0 p ∨ InRegions (formBlocks tf) p) {x : BitVec 64 × Nat}
    (hx : x ∈ [(reg m0 .rdi, 24), (reg m0 .rsi, 24), (reg m0 .rdx, 24)]) : ¬InRange x.1 x.2 p := fun hin => by
  have hnw := (objs_offStack hpre (List.mem_append_left _ hx)).1
  obtain ⟨i, hi, rfl⟩ := addr_of_range (inRange_nat hnw hin).1 (inRange_nat hnw hin).2
  rcases hp with h | h | h
  · exact (pre_parts hpre).2.2.2.2.2.2.2 _ ⟨x, hx, hin⟩ h
  · have := ((pre_parts hpre).2.2.2.2.2.2.1 x hx).1 i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this
  · exact form_not_gone hpre hx hi (by
      obtain ⟨b, hb, hb'⟩ := h
      exact ⟨b, List.mem_append_left _ hb, hb'⟩)

/-- **`MemAt` across writes** to the stack and to the 24 bytes at `a'`, the result's form copied there from
`a`. -/
theorem MemAt.frame (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S) {σ : RtState} {a a' : BitVec 64}
    {L : List (BitVec 64 × Nat)} {d d' : MachineData} (h : MemAt rt S σ0 f g tf tg m0 σ a L d)
    (ha' : a' = reg m0 .rdi ∨ a' = reg m0 .rsi) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hR : ∀ x, R x → scratchRet m0 S x ∨ InRange a' 24 x)
    (hcp : ∀ i < 24, d'.dmem.get? (a' + BitVec.ofNat 64 i) = d.dmem.get? (a + BitVec.ofNat 64 i)) :
    MemAt rt S σ0 f g tf tg m0 σ a' L d' := by
  have hC := ctx hpre hS
  obtain ⟨n, rest, Fd, hrt, h0, h1, hp, hkeep, hF, ⟨hres, hpw⟩, hH, hocc⟩ := h
  have hf' := a_forms (m0 := m0) ha'
  have hnw' := (objs_offStack hpre (a_objs (tf := tf) (tg := tg) ha')).1
  have hnR : ∀ x, R x → ¬σ.own x := fun x hx ho => by
    rcases hR x hx with h | h
    · obtain ⟨hm, hn⟩ := stack_ok hC h
      rcases hrt.2 x ho with h' | h'
      · exact hn h'
      · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm; cases hm
    · obtain ⟨i, hi, rfl⟩ := addr_of_range (inRange_nat hnw' h).1 (inRange_nat hnw' h).2
      exact a_not_own hpre hrt ha' hi ho
  have hR0 : ∀ x, R x → (m0.dmem.get? x).isSome := fun x hx => by
    rcases hR x hx with h | h
    · exact (stack_ok hC h).1
    · obtain ⟨i, hi, rfl⟩ := addr_of_range (inRange_nat hnw' h).1 (inRange_nat hnw' h).2
      exact ((pre_parts hpre).2.2.2.2.2.2.1 _ hf').1 i hi
  refine ⟨n, rest, Fd, hrt.frame0 hs hk hR0 hnR fun l hl t ht hx => ?_, h0, h1, hp, fun b hb i hi => ?_,
    (res_move hF hH hcp fun p hp' => hs p fun hx => ?_).1, ⟨fun b hb => ?_, hpw⟩,
    (res_move hF hH hcp fun p hp' => hs p fun hx => ?_).2, hocc⟩
  · rcases hR _ hx with h | h
    · exact hC.got l hl t ht h
    · exact ((pre_parts hpre).2.2.2.2.2.2.1 _ hf').2 l hl t ht h
  · have hbg := tg_gone (tf := tf) (live_tg hp hb)
    rw [hs _ fun hx => (hR _ hx).elim (gone_not_stack hpre hbg hi) (gone_not_form hpre hf' hbg hi)]
    exact hkeep b hb i hi
  · obtain ⟨b, hb, i, hi, rfl⟩ := InRegions.cases hp'
    have := (hres b hb).2.2 i hi
    exact (hR _ hx).elim this.2.2 (res_not_form hpre this.1 hf')
  · exact ⟨fun i hi => hk _ ((hres b hb).1 i hi), (hres b hb).2.1, (hres b hb).2.2⟩
  · obtain ⟨b, hb, i, hi, rfl⟩ := InRegions.cases hp'
    have := (hres b hb).2.2 i hi
    exact (hR _ hx).elim this.2.2 (res_not_form hpre this.1 hf')

/-- `other`'s tree's blocks: pairwise apart, none empty. -/
theorem tg_pairwise (hpre : FormAddPre rt S σ0 f g tf tg m0) :
    (formBlocks tg).Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) :=
  (List.pairwise_append.mp (gone_pairwise hpre)).2.1

/-- **`MemAt` across a callee** entered 128 bytes below the entry's RSP with `S'` bytes of stack, which frees the
blocks `D` of `L` (the runtime from `σ` to `σ'`), and writes bytes `Fr` of the stack it leaves not the runtime's. -/
theorem MemAt.call (hpre : FormAddPre rt S σ0 f g tf tg m0) {S' : Nat} (hSr : S' + 128 ≤ S) {σ σ' : RtState}
    {a : BitVec 64} (ha : a = reg m0 .rdi ∨ a = reg m0 .rsi) {L D L' : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} (h : MemAt rt S σ0 f g tf tg m0 σ a L d1) (hD : L.Perm (D ++ L'))
    {Fr G : BitVec 64 → Prop} (hpost : RtPostGive rt S' σ σ' G (InRegions D) d1 d2) (hh : HoleKept d1 d2)
    (hG : ∀ p, G p → Fr p ∨ InRegions D p)
    (hFr : ∀ p, Fr p → scratchRet m0 S p) (hFo : ∀ p, Fr p → ¬σ'.own p)
    (hlive : σ'.live = D.foldl List.erase σ.live) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 128)
    (hk0 : KeptRel (rtRel (σX σ0 (gone tf tg)).own) m0.dmem d1.dmem) :
    MemAt rt S σ0 f g tf tg m0 σ' a L' d2 := by
  have hC := ctx hpre (by omega)
  obtain ⟨n, rest, Fd, hrt, h0, h1, hp, hkeep, hF, ⟨hres, hpw⟩, hH, hocc⟩ := h
  have hf := a_forms (m0 := m0) ha
  have hao := (objs_offStack hpre (a_objs (tf := tf) (tg := tg) ha))
  have hk2 := hpost.keepGive
  -- `D`'s blocks and `L'`'s, `other`'s
  have hDL : ∀ y ∈ D, y ∈ L := fun y hy => hD.mem_iff.mpr (List.mem_append_left _ hy)
  have hLL : ∀ y ∈ L', y ∈ L := fun y hy => hD.mem_iff.mpr (List.mem_append_right _ hy)
  have hDt : ∀ y ∈ D, y ∈ formBlocks tg := fun y hy => live_tg hp (hDL y hy)
  have hnd : (L ++ Fd).Nodup := hp.nodup_iff.mpr ((List.nodup_append.mp (gone_nodup hpre)).2.1)
  have hndD : (D ++ L').Nodup := hD.nodup_iff.mp (List.nodup_append.mp hnd).1
  -- a byte the callee may write: in `D`, on the stack, the runtime's or unmapped
  have hnD : ∀ p, (σ0.own p ∨ Unm m0 p ∨ InRegions (formBlocks tf) p) → ¬InRegions D p :=
    fun p hp' ⟨y, hy, hin⟩ => res_not_tg hpre hp' (hDt y hy) hin
  have hscr : ∀ p, scratch d1 S' p → scratchRet m0 S p := fun p hp' =>
    (callee_out hC (Sr := S') (by omega) hrsp hp').2.2
  -- the result's bytes and its blocks' are kept
  have haK : ∀ i < 24, d2.dmem.get? (a + BitVec.ofNat 64 i) = d1.dmem.get? (a + BitVec.ofNat 64 i) := by
    intro i hi
    have hns := not_scratchRet_of_apart hao.1 hao.2 hC.stk.1 hC.stk.2.1 hi
    refine hpost.2.2.2.1 _ fun hx => ?_
    rcases hx with h | h | h | h
    · exact a_not_own hpre hrt ha hi h
    · exact hns (hscr _ h)
    · rcases hG _ h with h | ⟨y, hy, hin⟩
      · exact hns (hFr _ h)
      · exact form_not_gone hpre hf hi ⟨y, tg_gone (tf := tf) (hDt y hy), hin⟩
    · have := hk0.getRt (fun ho => ho.elim (fun h => (pre_parts hpre).2.2.2.2.2.2.2 _
        ⟨_, hf, inRange_off (n := 24) hi (by decide)⟩ h) fun h => form_not_gone hpre hf hi h)
        (((pre_parts hpre).2.2.2.2.2.2.1 _ hf).1 i hi)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  have hbK : ∀ p, InRegions (formBlocks n) p → d2.dmem.get? p = d1.dmem.get? p := by
    intro p hp'
    obtain ⟨b, hb, i, hi, rfl⟩ := InRegions.cases hp'
    obtain ⟨hor, hno, hns⟩ := (hres b hb).2.2 i hi
    refine hpost.2.2.2.1 _ fun hx => ?_
    rcases hx with h | h | h | h
    · exact hno h
    · exact hns (hscr _ h)
    · rcases hG _ h with h | h
      · exact hns (hFr _ h)
      · exact hnD _ hor h
    · have := (hres b hb).1 i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  obtain ⟨hF', hH'⟩ := res_move (a' := a) hF hH haK hbK
  refine ⟨n, rest, D ++ Fd, ⟨hpost.rtAt, fun p ho => ?_, hrt.hole.trans hh, hpost.threads.1.trans hrt.threads.1,
    hpost.threads.2.trans hrt.threads.2⟩, h0, ?_, ?_,
    fun b hb i hi => ?_, hF', ⟨fun b hb =>
        ⟨fun i hi => hk2.getRt (fun h => h.elim ((hres b hb).2.2 i hi).2.1 (hnD _ ((hres b hb).2.2 i hi).1))
            ((hres b hb).1 i hi),
      (hres b hb).2.1,
      fun i hi => ⟨((hres b hb).2.2 i hi).1, fun ho => ?_, ((hres b hb).2.2 i hi).2.2⟩⟩, hpw⟩, hH', hocc⟩
  · rcases hpost.2.2.2.2.1 p ho with h | h | h
    · exact hrt.2 p h
    · exact (hk0.isNoneRt h)
    · rcases hG _ h with h | ⟨y, hy, hin⟩
      · exact absurd ho (hFo p h)
      · exact .inl (.inr ⟨y, tg_gone (hDt y hy), hin⟩)
  · rw [hlive]
    refine foldl_erase_perm D (List.perm_iff_count.mpr fun x => ?_)
    have e1 := List.perm_iff_count.mp h1 x
    have e2 := List.perm_iff_count.mp hD x
    simp only [List.count_append] at e1 e2 ⊢
    omega
  · refine (List.perm_iff_count.mpr fun x => ?_).trans hp
    have e2 := List.perm_iff_count.mp hD x
    simp only [List.count_append] at e2 ⊢
    omega
  · have hbL := hLL b hb
    have hbt := live_tg hp hbL
    have hbg := tg_gone (tf := tf) hbt
    obtain ⟨-, hmap, hnw, -⟩ := gone_facts hpre hbg
    have hns := gone_not_stack hpre hbg hi
    rw [← hkeep b hbL i hi]
    refine hpost.2.2.2.1 _ fun hx => ?_
    rcases hx with h | h | h | h
    · exact hrt.1.2.1.1 b (h1.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ hbL))) i hi h
    · exact hns (hscr _ h)
    · rcases hG _ h with h | ⟨y, hy, hin⟩
      · exact hns (hFr _ h)
      · have hne : y ≠ b := (List.nodup_append.mp hndD).2.2 y hy b hb
        exact not_in_apart (apart_symm (apart_of_mem (tg_pairwise hpre) (hDt y hy) hbt hne)) hnw
          (gone_facts hpre (tg_gone (tf := tf) (hDt y hy))).2.2.1 hi hin
    · have := (hrt.1.2.1.2.2 b (h1.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ hbL)))).1 i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · rcases hpost.2.2.2.2.1 _ ho with h | h | h
    · exact ((hres b hb).2.2 i hi).2.1 h
    · have := (hres b hb).1 i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
    · rcases hG _ h with h | h
      · exact ((hres b hb).2.2 i hi).2.2 (hFr _ h)
      · exact hnD _ ((hres b hb).2.2 i hi).1 h

end

end

end ProverAsm.Bus.X64.LayoutTables.FormAdd
