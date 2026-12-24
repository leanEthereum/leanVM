module

public import ProverAsm.Bus.X64.LayoutTables.Clone.Facts
public import ProverAsm.Bus.X64.LayoutTables.Col.Alloc

/-!
# `clone_subtree`: the copy so far, and the return

`Built`: the runtime at `σ`, the copy so far `t` (a root at height `h`) in memory, the call's new
live blocks its blocks and the spare blocks `xs` (a key's buffer not yet in the tree). Memory that
changes off the tree's blocks keeps it (`Built.frame`): a copy's byte was the runtime's or not data
memory at the entry, and is not the runtime's now (`built_byte`), so it is none of the frame's, the
stack's, the result's or the source's (`not_built`).

At a `ret` the result holds the copy's root, height and count (`exit_post`): `ClonePost`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame

set_option Elab.async false

@[expose] public section

/-- A node's keys. -/
def keysOf : Node → List (Buf × List Nat × E)
  | .mk _ ks _ => ks

/-- A node's children. -/
def edgesOf : Node → List Node
  | .mk _ _ es => es

/-- **The copy so far**: the runtime at `σ`; the tree `t`, a root at height `h`, in memory; the
call's new live blocks (newest first) the tree's and the spare blocks `xs`. -/
def Built [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (σ : RtState)
    (d : MachineData) (h : Nat) (t : Node) (xs : List (BitVec 64 × Nat)) : Prop :=
  RtOk rt σ0 m0 σ d ∧ NodeAt d.dmem h none t ∧ ∃ bs, bs.Perm (xs ++ t.blocks) ∧
    σ.live.Perm (bs ++ σ0.live) ∧ ∀ b ∈ bs, NewBlk σ0 m0 σ d b.1 b.2

/-- Where a run of `clone_subtree` ends: the return with `ClonePost`, or a stop entry. -/
def Done [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (h : Nat) (n : Node) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ClonePost rt S σ0 h n m0 st.data) ∨ AtStop st

section
variable [Kraken.Labels] {rt : Runtime} {σ0 σ : RtState} {m0 d d' : MachineData} {h : Nat} {t : Node}
  {xs : List (BitVec 64 × Nat)}

/-- **A byte of the copy's blocks or the spare ones** was the runtime's or not data memory at the
entry, is not the runtime's now, and is data memory. -/
theorem built_byte (hB : Built rt σ0 m0 σ d h t xs) {p : BitVec 64}
    (hp : InRegions (xs ++ t.blocks) p) :
    (σ0.own p ∨ Unm m0 p) ∧ ¬σ.own p ∧ (d.dmem.get? p).isSome := by
  obtain ⟨-, -, bs, hperm, -, hnew⟩ := hB
  obtain ⟨b, hb, hr⟩ := hp
  have hb' := hnew b (hperm.symm.subset hb)
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b.1) (a := p) (n := b.2)
    (by unfold InRange at hr; rw [BitVec.toNat_sub] at hr; have := hb'.2.1; unfold NoWrap at this; omega)
    (by unfold InRange at hr; rw [BitVec.toNat_sub] at hr; have := hb'.2.1; unfold NoWrap at this; omega)
  exact ⟨(hb'.2.2 i hi).1, (hb'.2.2 i hi).2, hb'.1 i hi⟩

/-- **A byte that was data memory at the entry, not the runtime's, is none of the copy's.** -/
theorem not_built (hB : Built rt σ0 m0 σ d h t xs) {p : BitVec 64}
    (hm : (m0.dmem.get? p).isSome) (ho : ¬σ0.own p) : ¬InRegions (xs ++ t.blocks) p := fun hp =>
  (built_byte hB hp).1.elim ho fun hu => by
    unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at hm; cases hm

omit [Kraken.Labels] in
theorem inRegions_right {xs ys : List (BitVec 64 × Nat)} {p : BitVec 64} (h : InRegions ys p) :
    InRegions (xs ++ ys) p := by
  obtain ⟨b, hb, hr⟩ := h
  exact ⟨b, List.mem_append_right _ hb, hr⟩

omit [Kraken.Labels] in
theorem inRegions_left {xs ys : List (BitVec 64 × Nat)} {p : BitVec 64} (h : InRegions xs p) :
    InRegions (xs ++ ys) p := by
  obtain ⟨b, hb, hr⟩ := h
  exact ⟨b, List.mem_append_left _ hb, hr⟩

/-- **The copy across memory that changed off its blocks**, the runtime as it was. -/
theorem Built.frame (hB : Built rt σ0 m0 σ d h t xs) (hrt : RtOk rt σ0 m0 σ d')
    (hk : Kept d.dmem d'.dmem) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ p, R p → ¬InRegions t.blocks p) : Built rt σ0 m0 σ d' h t xs := by
  obtain ⟨-, hn, bs, hperm, hl, hnew⟩ := hB
  exact ⟨hrt, nodeAt_congr h hn (hs.mono fun p hp hin => hR p hp hin), bs, hperm,
    hl, fun b hb => (hnew b hb).kept hk⟩

/-- **The copy across a call** that keeps data memory, writes off the copy's blocks, owns only what
the runtime owned or what was not data memory, and adds the new live blocks `ns`. -/
theorem built_call (hB : Built rt σ0 m0 σ d h t xs) {σ' : RtState} (hrt : RtOk rt σ0 m0 σ' d')
    (hk : Kept d.dmem d'.dmem) (hown : ∀ a, σ'.own a → σ.own a ∨ (d.dmem.get? a).isNone)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ p, R p → ¬InRegions (xs ++ t.blocks) p) {ns : List (BitVec 64 × Nat)}
    (hl : σ'.live.Perm (ns ++ σ.live)) (hn : ∀ b ∈ ns, NewBlk σ0 m0 σ' d' b.1 b.2) :
    Built rt σ0 m0 σ' d' h t (ns ++ xs) := by
  obtain ⟨-, hnode, bs, hperm, hl0, hnew⟩ := hB
  refine ⟨hrt, nodeAt_congr h hnode (hs.mono fun p hp hin => hR p hp (inRegions_right hin)), ns ++ bs,
    by rw [List.append_assoc]; exact hperm.append_left _, by rw [List.append_assoc]; exact hl.trans (hl0.append_left ns),
    fun b hb => ?_⟩
  rcases List.mem_append.mp hb with hb | hb
  · exact hn b hb
  · exact (hnew b hb).step hk hown

/-- A block of the copy or a spare one is live and new. -/
theorem built_live (hB : Built rt σ0 m0 σ d h t xs) {b : BitVec 64 × Nat} (hb : b ∈ xs ++ t.blocks) :
    b ∈ σ.live ∧ NewBlk σ0 m0 σ d b.1 b.2 := by
  obtain ⟨-, -, bs, hperm, hl, hnew⟩ := hB
  have hb' := hperm.symm.subset hb
  exact ⟨hl.symm.subset (List.mem_append_left _ hb'), hnew b hb'⟩

/-- The copy with its spare blocks in another order. -/
theorem Built.perm (hB : Built rt σ0 m0 σ d h t xs) {xs' : List (BitVec 64 × Nat)} (hx : xs.Perm xs') :
    Built rt σ0 m0 σ d h t xs' := by
  obtain ⟨hrt, hn, bs, hperm, hl, hnew⟩ := hB
  exact ⟨hrt, hn, bs, hperm.trans (hx.append_right _), hl, hnew⟩

/-- The copy's blocks and the spare ones are apart and do not wrap. -/
theorem built_ok (hB : Built rt σ0 m0 σ d h t xs) : BlocksOk (xs ++ t.blocks) := by
  obtain ⟨hrt, -, bs, hperm, hl, hnew⟩ := hB
  have hd := hrt.1.2.1.2.1
  unfold LiveDisjoint at hd
  rw [(hl.pairwise_iff fun {x y} (h : Apart x.1 x.2 y.1 y.2) => by unfold Apart at h ⊢; omega)] at hd
  refine ⟨(hperm.pairwise_iff fun {x y} (h : Apart x.1 x.2 y.1 y.2) => by
    unfold Apart at h ⊢; omega).1 (List.pairwise_append.mp hd).1, fun b hb => (hnew b (hperm.symm.subset hb)).2.1⟩

/-- **A key appended to the copy** (and below a leaf a child after it, its blocks the spare ones
with the key's buffer): the length, the key, the value and the edge written. -/
theorem built_push {a : BitVec 64} {ks : List (Buf × List Nat × E)} {es cs : List Node}
    {key : Buf × List Nat × E} (hB : Built rt σ0 m0 σ d h (.mk a ks es) xs) (hi : ks.length < 11)
    (hcs : (h = 0 → cs = []) ∧ (0 < h → cs.length = 1)) (hrt : RtOk rt σ0 m0 σ d')
    (hk : Kept d.dmem d'.dmem) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem fun q => R q ∨ InW a (appendW ks.length cs) q)
    (hR : ∀ q, R q → ¬InRegions (Node.mk a ks es).blocks q)
    (hlen : WordAt d'.dmem (off a 538) 2 (ks.length + 1))
    (hkey : UsizesAt d'.dmem (off a (8 + 24 * ks.length)) key.1 key.2.1)
    (hv : EsAt d'.dmem (off a (272 + 24 * ks.length)) [key.2.2])
    (hc : ∀ c ∈ cs, UsizeAt d'.dmem (off a (552 + 8 * ks.length)) c.addr.toNat ∧
      NodeAt d'.dmem (h - 1) (some (a, ks.length + 1)) c)
    (hxs : xs.Perm (key.1.block 8 ++ (cs.map Node.blocks).flatten)) :
    Built rt σ0 m0 σ d' h (.mk a (ks ++ [key]) (es ++ cs)) [] := by
  have hok := built_ok hB
  obtain ⟨-, hn, bs, hperm, hl, hnew⟩ := hB
  have hes : es = [] → cs = [] := fun he => by
    rcases Nat.eq_zero_or_pos h with h0 | hh
    · exact hcs.1 h0
    · rw [NodeAt.eq_def] at hn
      have := (hn.2.2.2.2.2 hh).1
      simp [he] at this
  refine ⟨hrt, nodeAt_push hn ⟨hok.1.sublist (List.sublist_append_right _ _),
      fun b hb => hok.2 b (List.mem_append_right _ hb)⟩ hi hcs hlen hkey hv hc
      (hs.mono fun q hq => hq.imp (fun hq hin => hR q hq hin) id), bs, ?_, hl,
      fun b hb => (hnew b hb).kept hk⟩
  rw [List.nil_append]
  exact hperm.trans ((hxs.append_right _).trans (List.perm_append_comm.trans
    (blocks_push_perm a ks key hes).symm))

end

/-! ## The return -/

/-- The ranges of a cut and of the exit's writes: on the frame below the return address, on the
result, or on a born region. -/
def ExOk (c : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  (c.dirty ++ lim).all fun q => (q.1 == 0 && decide (q.2.2 ≤ 192)) || (q.1 == 1 && decide (q.2.2 ≤ 24)) ||
    (c.born.contains q.1 && decide (q.2.2 ≤ sizeAt c.toCut q.1))

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {h : Nat}
  {par : Option (BitVec 64 × Nat)} {n : Node} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- A new block's byte is not on the stack. -/
theorem new_not_stack (hC : Ctx rt 192 S [] σ0 m0) {σ : RtState} {d : MachineData} {b : BitVec 64}
    {sz : Nat} (hb : NewBlk σ0 m0 σ d b sz) {i : Nat} (hi : i < sz) :
    ¬scratchRet m0 S (b + BitVec.ofNat 64 i) := fun hs => by
  obtain ⟨hm, ho⟩ := stack_ok hC hs
  rcases (hb.2.2 i hi).1 with h' | h'
  · exact ho h'
  · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm; cases hm

/-- **The exit's frame**: memory changes only on the runtime's memory, the scratch stack, the
result and what was not data memory. -/
theorem exit_frame (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 c = true)
    {lim : List (Nat × Nat × Nat)} (hx : ExOk c lim = true)
    (hs : SameOutside m0.dmem st'.data.dmem (fun q => InLim (c.envAt k g st.data) (c.dirty ++ lim) q ∨
      Hp σ0 m0 g q ∨ Out 192 [] σ0 S m0 q ∨ Unm m0 q)) :
    SameOutside m0.dmem st'.data.dmem (fun a => σ0.own a ∨ scratch m0 S a ∨
      InRange (reg m0 .rdi) 24 a ∨ (m0.dmem.get? a).isNone) := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  obtain ⟨h17, h5, -⟩ := base0 hA hc
  have hlo := rsp_sub (x := rspOf m0) (n := 192) (by omega)
  have hout : ∀ q, Out 192 [] σ0 S m0 q → σ0.own q ∨ scratch m0 S q ∨ InRange (reg m0 .rdi) 24 q ∨
      (m0.dmem.get? q).isNone := fun q hq => by
    rcases out_scratch hC hq with hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact (not_inRegions_nil hq).elim
  refine hs.mono fun a ha => ?_
  rcases ha with ha | ha | ha | ha
  · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
    have hnw := hA.wf.noWrap q.1 b sz hb
    simp only [ExOk, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, List.contains_eq_mem] at hx
    rcases hx q hq with (⟨hq0, hqs⟩ | ⟨hq1, hqs⟩) | ⟨hborn, hqs⟩
    · rw [hq0, region_get hc (by decide)] at hb
      simp only [rs0, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h17, hlo] at h1 h2
      refine .inr (.inl ?_)
      unfold scratch
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
      omega
    · rw [hq1, region_get hc (by decide)] at hb
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h5] at h1 h2 hnw
      exact .inr (.inr (.inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)))
    · have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
      rw [sizeAt_of hb'] at hqs
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
      rcases hA.born q.1 hborn b sz hb' i hi with h' | h'
      · exact hout _ h'
      · exact .inr (.inr (.inr (by rw [h']; rfl)))
  · exact ha.elim .inl fun h' => .inr (.inr (.inr h'))
  · exact hout a ha
  · exact .inr (.inr (.inr ha))

/-- **The return**: the copy `t` at height `h` holding the source's entries, the result its root,
height and count; then `ClonePost`. -/
theorem exit_post (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 c = true)
    {lim : List (Nat × Nat × Nat)} (hx : ExOk c lim = true)
    (hpc : st'.pc = retOf m0) (hrsp : rspOf st'.data = rspOf m0 + 8#64) (hsv : Saved m0 st'.data)
    (hs : SameOutside m0.dmem st'.data.dmem (fun q => InLim (c.envAt k g st.data) (c.dirty ++ lim) q ∨
      Hp σ0 m0 g q ∨ Out 192 [] σ0 S m0 q ∨ Unm m0 q))
    {σ : RtState} {t : Node} (hB : Built rt σ0 m0 σ st'.data h t [])
    (r0 : UsizeAt st'.data.dmem (reg m0 .rdi) t.addr.toNat)
    (r8 : UsizeAt st'.data.dmem (off (reg m0 .rdi) 8) h)
    (r16 : UsizeAt st'.data.dmem (off (reg m0 .rdi) 16) (count n))
    (hent : t.entries = n.entries) (hdf : st'.data.df = false) :
    Done rt S σ0 h n m0 st' := by
  have hC := ctx hpre hS
  obtain ⟨hrt, hnode, bs, hperm, hl, hnew⟩ := hB
  rw [List.nil_append] at hperm
  refine .inl ⟨hpc, hrsp, σ, t, bs, ⟨hsv, hrt.1.1, hrt.1.2.1, exit_frame hpre hS hA hc hx hs,
    fun a ha => (hrt.2 a ha).elim .inl fun hu => .inr (.inl hu), hrt.1.2.2⟩, fun p hp ho => ?_,
    fun p hp => (hrt.2 p hp).elim .inl .inr, r0, r8, r16, hnode, hent, hperm,
    ⟨fun b hb => ⟨(hnew b hb).1, (hnew b hb).2.1, fun i hi => ⟨((hnew b hb).2.2 i hi).1.imp id .inl,
      ((hnew b hb).2.2 i hi).2, new_not_stack hC (hnew b hb) hi⟩⟩, ?_, .of_eq hl⟩, hdf⟩
  · obtain ⟨i, hi, rfl⟩ := addr_of_range (b := reg m0 .rdi) (a := p) (n := 24)
      (by unfold InRange at hp; rw [BitVec.toNat_sub] at hp
          have := ((pre_parts hpre).2.2.2.2.2.2.2.2.2.1 _ List.mem_cons_self).1.1
          unfold NoWrap at this; dsimp only at this; omega)
      (by unfold InRange at hp; rw [BitVec.toNat_sub] at hp
          have := ((pre_parts hpre).2.2.2.2.2.2.2.2.2.1 _ List.mem_cons_self).1.1
          unfold NoWrap at this; dsimp only at this; omega)
    exact mine_not_own hrt (res_mine hpre hS hi) ho
  · have hd := hrt.1.2.1.2.1
    unfold LiveDisjoint at hd
    rw [(hl.pairwise_iff fun {x y} (h : Apart x.1 x.2 y.1 y.2) => by unfold Apart at h ⊢; omega)] at hd
    exact (List.pairwise_append.mp hd).1

end

end

end ProverAsm.Bus.X64.LayoutTables.Clone
