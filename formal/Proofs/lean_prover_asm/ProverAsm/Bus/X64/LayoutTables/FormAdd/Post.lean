module

public import ProverAsm.Bus.X64.LayoutTables.FormAdd.Loop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.FormAdd.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.AddAdd

/-!
# `add`: the result and the iterator

From `post` the result's three words copied from `self` to RDI, and `other` turned into its `IntoIter` on the
frame (`post_step`): taken for an empty form (its root word `0`), else the lazy root, its height and length.
`post`'s regions (`post_regs`), `other`'s words as at the entry (`post_load`), the leaf's memory (`post_mem1`)
and the edge's coverage (`post_cov`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.FormAdd

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Bus.X64.LayoutOf.DyingNext (Front IterAt FrontAt count restBlocks c_zero load_usize frontAt_congr)
open ProverX64V3Clmul.Verifier.AddAdd

set_option Elab.async false

@[expose] public section

/-- A tree's root is one of its blocks. -/
theorem root_mem (n : Node) : ∃ sz, (n.addr, sz) ∈ n.blocks := by
  obtain ⟨a, keys, edges⟩ := n
  exact ⟨Node.size edges, by simp [Node.blocks, Node.addr]⟩

/-- A loaded word's value. -/
theorem toNat_load [Kraken.Labels] {env : Env} {r o v : Nat} (h : env.load r o 8 = BitVec.ofNat 64 v)
    (hv : v < 2 ^ 64) : ((Sym.load r o 8).eval env).toNat = v := by
  show (env.load r o 8).toNat = v
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop} {gh : Nat → BitVec 64} {st : MachineState}

/-- **A tree's root is not at `0`.** -/
theorem tg_addr (hpre : FormAddPre rt S σ0 f g tf tg m0) {n : Node} (hn : tg = some n) : n.addr ≠ 0 := by
  obtain ⟨sz, hb⟩ := root_mem n
  have hg : (n.addr, sz) ∈ gone tf tg := tg_gone (by rw [hn]; exact hb)
  exact (hpre.1.2.2.1.2.2 _ (gone_facts hpre hg).1).2.2.1

/-- `post`'s regions: the frame, `other`, the GOT slot, the result, `self`. -/
theorem post_regs (hA : At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) post P gh st
    (rtRel (σX σ0 (gone tf tg)).own)) :
    post.regions gh = [(rspOf m0 - BitVec.ofNat 64 128, 136), (reg m0 .rdx, 24), (gotAddr "free", 8),
      (reg m0 .rdi, 24), (reg m0 .rsi, 24)] := by
  obtain ⟨h17, h3, h18⟩ := base3 hA (by decide +kernel)
  have h5 : gh 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have h4 : gh 4 = reg m0 .rsi := hA.fixed.regs .rsi
  show [(gh 17, 136), (gh 3, 24), (gh 18, 8), (gh 5, 24), (gh 4, 24)] = _
  rw [h17, h3, h18, h5, h4]

/-- A byte of `post`'s dirty ranges and of the leaf's (`lim` within the frame and the result): the frame's,
the result's or `self`'s. -/
theorem post_dirty (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S)
    (hA : At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) post P gh st (rtRel (σX σ0 (gone tf tg)).own))
        {d : MachineData}
    {lim : List (Nat × Nat × Nat)} (hl : lim ⊆ [(0, 8, 80), (3, 0, 24)]) {a : BitVec 64}
    (h : InLim (post.envAt k gh d) (post.dirty ++ lim) a) :
    ((rspOf m0).toNat - 128 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 128 + 128) ∨ InRange (reg m0 .rdi) 24 a ∨
      InRange (reg m0 .rsi) 24 a := by
  have hb := base_toNat hpre hS
  have hrg := post_regs hA
  obtain ⟨q, hq, b, sz, hb', hlo, hhi⟩ := h
  have hb'' : (post.regions gh)[q.1]? = some (b, sz) := hb'
  rw [hrg] at hb''
  have hq' : q ∈ [(0, 0, 128), (3, 0, 24), (4, 0, 24), (0, 8, 80)] := by
    rcases List.mem_append.mp hq with hq | hq
    · simp only [post, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; tauto
    · have := hl hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢; tauto
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
  rcases hq' with rfl | rfl | rfl | rfl <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq, Prod.mk.injEq] at hb'' <;> obtain ⟨rfl, rfl⟩ := hb'' <;> dsimp only at hlo hhi
  · rw [hb] at hlo hhi; exact .inl ⟨by omega, by omega⟩
  · exact .inr (.inl ((inRange_iff (objs_offStack hpre rdi_objs).1).mpr ⟨by omega, hhi⟩))
  · exact .inr (.inr ((inRange_iff (objs_offStack hpre rsi_objs).1).mpr ⟨by omega, hhi⟩))
  · rw [hb] at hlo hhi; exact .inl ⟨by omega, by omega⟩

/-- **`other`'s words at `post`**, as at the entry. -/
theorem post_load (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S)
    (hA : At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) post P gh st (rtRel (σX σ0 (gone tf tg)).own)) {o v : Nat}
        (ho : o + 8 ≤ 24)
    (hu : UsizeAt m0.dmem (reg m0 .rdx + BitVec.ofNat 64 o) v) :
    (post.envAt k gh st.data).load 1 o 8 = BitVec.ofNat 64 v := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hother : ∀ i < 24, st.data.dmem.get? (reg m0 .rdx + BitVec.ofNat 64 i) =
      m0.dmem.get? (reg m0 .rdx + BitVec.ofNat 64 i) := fun i hi => by
    have hmn := other_mine hpre hS hi
    refine hA.frame _ fun h => ?_
    rcases h with h | (h | h) | h | h
    · rcases post_dirty (lim := []) hpre hS hA (List.nil_subset _) (by rwa [List.append_nil]) with h | h | h
      · exact hmn.2.2.1 (frame_stack hC (by omega) (by omega))
      · exact hmn.2.2.2 ⟨(reg m0 .rdi, 24), List.mem_cons_self, h⟩
      · exact hmn.2.2.2 ⟨(reg m0 .rsi, 24), List.mem_cons_of_mem _ List.mem_cons_self, h⟩
    · exact h.elim hmn.2.1 hmn.not_unm
    · exact hmn.2.2.2 h
    · exact Mine.not_out hC hmn h
    · exact hmn.not_unm h
  have r1 : (post.envAt k gh st.data).regions[1]? = some (reg m0 .rdx, 24) := by
    show (post.regions gh)[1]? = _; rw [post_regs hA]; rfl
  refine load_usize ?_
  rw [Env.base_eq r1]
  exact UsizeAt.move hu fun j hj => by rw [addr_add]; exact hother (o + j) (by omega)

/-- **The memory after `post`'s leaf**: the frame from offset 8 and the result written, the result copied from
`self`. -/
theorem post_mem1 (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S)
    (hA : At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) post P gh st (rtRel (σX σ0 (gone tf tg)).own))
        {σ : RtState}
    (hM : MemAt rt S σ0 f g tf tg m0 σ (reg m0 .rsi) (formBlocks tg) st.data) {Sy : SState} {st1 : MachineState}
    (hm : Match (post.envAt k gh st.data) Sy st1.data) (hw : writesWithin Sy [(0, 8, 80), (3, 0, 24)] = true)
    (hcp : copied Sy 3 0 4 0 3 = true) :
    MemAt rt S σ0 f g tf tg m0 σ (reg m0 .rdi) (formBlocks tg) st1.data := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  have r3 : (post.envAt k gh st.data).regions[3]? = some (reg m0 .rdi, 24) := by
    show (post.regions gh)[3]? = _; rw [post_regs hA]; rfl
  have r4 : (post.envAt k gh st.data).regions[4]? = some (reg m0 .rsi, 24) := by
    show (post.regions gh)[4]? = _; rw [post_regs hA]; rfl
  have hs : SameOutside st.data.dmem st1.data.dmem (fun x => scratchRet m0 S x ∨ InRange (reg m0 .rdi) 24 x) := by
    intro a ha
    refine hm.sameOutside_within hA.wf hw a fun h => ha ?_
    rcases post_dirty hpre hS hA (List.Subset.refl _) (inLim_append.mpr (.inr h)) with h' | h' | h'
    · exact .inl (frame_stack hC (by omega) (by omega))
    · exact .inr h'
    · -- the leaf writes no byte of `self`
      exfalso
      obtain ⟨q, hq, b, sz, hb', hlo, hhi⟩ := h
      have hb'' : (post.regions gh)[q.1]? = some (b, sz) := hb'
      rw [post_regs hA] at hb''
      have hb := base_toNat hpre hS
      have hap := (forms_apart hpre).1
      have hnw3 := (objs_offStack hpre rdi_objs).1
      have hnw4 := (objs_offStack hpre rsi_objs).1
      have h4 := (inRange_iff hnw4).mp h'
      have hfr := apart_frame hC (objs_offStack hpre rsi_objs).2
      dsimp only at h4 hnw3 hnw4 hfr
      unfold Apart at hap hfr
      unfold NoWrap at hnw3 hnw4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hb'' <;> obtain ⟨rfl, rfl⟩ := hb'' <;> dsimp only at hlo hhi
      · rw [hb] at hlo hhi hfr; omega
      · omega
  refine MemAt.frame hpre hS hM (.inl rfl) hs (hm.kept_ro hA.wf) (fun x hx => hx) ?_
  have hcs := copy_same (od := 0) (os := 0) (w := 3) hm r3 (by decide) hcp (by
    rw [Env.base_eq r4]
    exact fun i hi => by rw [addr_add]; exact hA.wf.mapped 4 _ _ r4 (0 + i) (by omega))
  rw [Env.base_eq r4, BitVec.add_zero, BitVec.add_zero] at hcs
  exact hcs

/-- **The edge from `post` to `lp`**: its dirty bytes the frame's or the heap part's. -/
theorem post_cov (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S)
    (hA : At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) post P gh st (rtRel (σX σ0 (gone tf tg)).own))
        {st1 : MachineState}
    (a : BitVec 64)
    (h : InLim (post.envAt k gh st.data) (post.dirty ++ [(0, 8, 80), (3, 0, 24)]) a ∨ HpA σ0 tf tg m0 gh a) :
    InLim (lp.envAt k (gOf [] (post.envAt k gh st.data)) st1.data) lp.dirty a ∨
      HpA σ0 tf tg m0 (gOf [] (post.envAt k gh st.data)) a := by
  have h17 := (base3 hA (by decide +kernel)).1
  have hlp0 : (lp.envAt k (gOf [] (post.envAt k gh st.data)) st1.data).regions[0]? =
      some (rspOf m0 - BitVec.ofNat 64 128, 136) := by
    show some (gOf [] (post.envAt k gh st.data) 17, 136) = _
    rw [ProverAsm.Bus.X64.LayoutOf.DyingNext.gOf_cut rfl, h17]
  have hb := base_toNat hpre hS
  rcases h with h | h
  · rcases post_dirty hpre hS hA (List.Subset.refl _) h with h | h | h
    · exact .inl ⟨(0, 0, 128), List.mem_singleton_self _, _, _, hlp0, by dsimp only; omega,
        by dsimp only; omega⟩
    · exact .inr (.inr ⟨(reg m0 .rdi, 24), List.mem_cons_self, h⟩)
    · exact .inr (.inr ⟨(reg m0 .rsi, 24), List.mem_cons_of_mem _ List.mem_cons_self, h⟩)
  · exact .inr h

/-- **The edge from `post` to `lp`**, given `lp`'s facts. -/
theorem post_next (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S)
    (hA : At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) post P gh st (rtRel (σX σ0 (gone tf tg)).own))
        {Sy : SState} {st1 : MachineState}
    (hm : Match (post.envAt k gh st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + lp.i))
    (hok : edgeOk2 [] post lp 1 Sy [(0, 8, 80), (3, 0, 24)] = true) {fr : Front}
    (hP : PLp rt S σ0 f g tf tg m0 fr 0 (gOf [] (post.envAt k gh st.data)) st1.data) :
    At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) lp (PLp rt S σ0 f g tf tg m0 fr 0)
      (gOf [] (post.envAt k gh st.data)) st1 (rtRel (σX σ0 (gone tf tg)).own) :=
  hA.next hm hpc hok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (post_cov hpre hS hA) hP

sym_walk wPost := run code (jumpTable code) cuts post.i post.S

/-- **From `post`**: the result copied to RDI, `other`'s iterator on the frame. -/
theorem post_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : FormAddPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) post (PPost rt S σ0 f g tf tg m0) gh st
        (rtRel (σX σ0 (gone tf tg)).own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ fr gh', At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) lp
      (PLp rt S σ0 f g tf tg m0 fr 0) gh' st' (rtRel (σX σ0 (gone tf tg)).own)) st := by
  have r0 : (post.envAt k gh st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 128, 136) := by
    show (post.regions gh)[0]? = _; rw [post_regs hA]; rfl
  obtain ⟨hdf, σ, hM⟩ := hA.p
  have hF := (pre_parts hpre).2.2.2.2.1
  have e : ∀ o, off (itA m0) o = rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 (8 + o) := fun o => by
    rw [off, addr_add]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPost ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- an empty `other`: the iterator taken
    have hM1 := post_mem1 hpre hS hA hM hm (by decide +kernel) (by decide +kernel)
    have hc0 := hcd.1
    dsimp only at hc0
    rw [c_zero] at hc0
    have htg : tg = none := by
      rcases htg : tg with _ | n
      · rfl
      · rw [htg] at hF
        obtain ⟨hh, h0, -⟩ := hF
        rw [toNat_load (post_load (o := 0) hpre hS hA (by decide) (by rw [BitVec.add_zero]; exact h0)) h0.1]
          at hc0
        exact absurd (BitVec.eq_of_toNat_eq (by simpa using hc0)) (tg_addr hpre htg)
    subst htg
    refine .done _ ⟨.taken, _, post_next (fr := .taken) hpre hS hA hm hpc (by decide +kernel)
      ⟨(df_leaf hm).trans hdf, σ, [], hM1, ⟨?_, ?_⟩, .inl ⟨rfl, rfl, rfl⟩, List.Perm.refl _⟩⟩
    · exact usize_leaf (off := 8) (v := .lit 0) hm r0 (by decide) (wrote_spec (by decide +kernel))
    · rw [e]
      exact usize_leaf (off := 72) (v := .lit 0) hm r0 (by decide) (wrote_spec (by decide +kernel))
  · -- the lazy root
    have hM1 := post_mem1 hpre hS hA hM hm (by decide +kernel) (by decide +kernel)
    have hc0 := hcd.1
    dsimp only at hc0
    rw [c_zero] at hc0
    rcases htg : tg with _ | n
    · rw [htg] at hF
      rw [toNat_load (post_load (o := 0) hpre hS hA (by decide) (by rw [BitVec.add_zero]; exact hF.1)) hF.1.1]
        at hc0
      exact absurd hc0 (by decide)
    subst htg
    obtain ⟨hh, h0, h8, h16, hn, hen⟩ := hF
    have l0 := toNat_load (post_load (o := 0) hpre hS hA (by decide) (by rw [BitVec.add_zero]; exact h0)) h0.1
    have l8 := toNat_load (post_load (o := 8) hpre hS hA (by decide) h8) h8.1
    have l16 := toNat_load (post_load (o := 16) hpre hS hA (by decide) h16) h16.1
    have hcnt : count n = g.terms.length := by unfold count; rw [hen]
    obtain ⟨-, -, -, -, -, -, -, hkeep, -⟩ := id hM1
    refine .done _ ⟨.root n hh, _, post_next (fr := .root n hh) hpre hS hA hm hpc (by decide +kernel)
      ⟨(df_leaf hm).trans hdf, σ, _, hM1,
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, .inr ⟨n, hh, rfl, hn, .inl ⟨rfl, rfl⟩⟩, start_perm n⟩⟩
    · exact usize_leaf (off := 8) (v := .lit 1) hm r0 (by decide) (wrote_spec (by decide +kernel))
    · rw [e]
      exact usize_leaf (off := 16) (v := .lit 0) hm r0 (by decide) (wrote_spec (by decide +kernel))
    · rw [e, ← l0]
      exact usize_leaf (off := 24) (v := .load 1 0 8) hm r0 (by decide) (wrote_spec (by decide +kernel))
    · rw [e, ← l8]
      exact usize_leaf (off := 32) (v := .load 1 8 8) hm r0 (by decide) (wrote_spec (by decide +kernel))
    · rw [e, hcnt, ← l16]
      exact usize_leaf (off := 72) (v := .load 1 16 8) hm r0 (by decide) (wrote_spec (by decide +kernel))
    · exact frontAt_congr n (front_root hn) fun b hb i hi => hkeep b (rest_sub hb) i hi

end

end

end ProverAsm.Bus.X64.LayoutTables.FormAdd
