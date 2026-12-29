module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.World

/-!
# `Form::add_scaled`: the return

`Done`: where a run ends, the return with `AddScaledPost` or a stop entry. `ret_done`: a `ret` leaf from a
cut whose world holds `f.addScaled g 1` and no spare block is `AddScaledPost`. Memory changes only on the
runtime's memory, the scratch stack, `self`, its tree's blocks at the entry and what was unmapped
(`exit_frame`, the outer memory `xs0`); the world's blocks are `tf`'s or handed out since the entry.
`fk_count`: after all of `other`'s entries `self` holds `f.addScaled g 1`; `addScaled_nil`: an empty
`other` leaves `self` as it was.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (count)

set_option Elab.async false

@[expose] public section

/-- Where a run of `add_scaled` ends: the return with `AddScaledPost`, or a stop entry. -/
def Done [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (f g : FormRs) (tf : Option Node)
    (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ AddScaledPost rt S σ0 f g tf m0 st.data) ∨ AtStop st

/-- **After all of `other`'s entries** `self` holds `f.addScaled g 1`. -/
theorem fk_count {f g : FormRs} {t : Node} (ht : t.entries = g.terms) : fk f g (count t) = f.addScaled g 1 := by
  unfold fk count
  rw [ht, List.take_length]

/-- **An empty `other`** leaves `self` as it was. -/
theorem addScaled_nil {f g : FormRs} (hg : g.terms = []) : f.addScaled g 1 = f := by
  unfold FormRs.addScaled
  rw [hg]
  rfl

/-- No entry of `other` added: `self` as it was. -/
theorem fk_zero (f g : FormRs) : fk f g 0 = f := by
  unfold fk
  exact addScaled_nil rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g' : Nat → BitVec 64}
  {st st' : MachineState}

/-- A leaf's ranges, for the exit: on the frame below the return address, or on a born region, each within
its region. -/
def ExOk (c : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  (c.dirty ++ lim).all fun q => (q.1 == 0 && decide (q.2.2 ≤ 368)) ||
    (c.born.contains q.1 && decide (q.2.2 ≤ sizeAt c.toCut q.1))

/-- **The exit's frame**: memory changes only on the runtime's memory, the scratch stack, `self`, its tree's
blocks at the entry and what was not data memory. -/
theorem exit_frame (hS : 368 ≤ S) (hC : Ctx rt 368 S (xs0 m0 tf) σ0 m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) c P g' st (rtRel σ0.own))
        (hc : c.rs[0]? = some (17, 376))
    {lim : List (Nat × Nat × Nat)} (hx : ExOk c lim = true)
    (h : SameOutside m0.dmem st'.data.dmem (fun q => InLim (c.envAt k g' st.data) (c.dirty ++ lim) q ∨
      Hp σ0 m0 g' q ∨ Out 368 (xs0 m0 tf) σ0 S m0 q ∨ Unm m0 q)) :
    SameOutside m0.dmem st'.data.dmem (fun a => σ0.own a ∨ scratch m0 S a ∨
      (InRange (reg m0 .rdi) 24 a ∨ InRegions (formBlocks tf) a) ∨ (m0.dmem.get? a).isNone) := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hlo := rsp_sub (x := rspOf m0) (n := 368) (by omega)
  have hxs : ∀ a, InRegions (xs0 m0 tf) a → InRange (reg m0 .rdi) 24 a ∨ InRegions (formBlocks tf) a :=
    fun a ⟨r, hr, hin⟩ => (List.mem_cons.mp hr).elim (fun he => by subst he; exact .inl hin)
      fun hr => .inr ⟨r, hr, hin⟩
  have hout : ∀ a, Out 368 (xs0 m0 tf) σ0 S m0 a → σ0.own a ∨ scratch m0 S a ∨
      (InRange (reg m0 .rdi) 24 a ∨ InRegions (formBlocks tf) a) ∨ (m0.dmem.get? a).isNone := fun a h =>
    (out_scratch hC h).elim .inl fun h => h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inl (hxs a h)))
  refine h.mono fun a h => ?_
  rcases h with h | h | h | h
  · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    have hnw := hA.wf.noWrap q.1 b sz hb
    have hb' : (c.regions g')[q.1]? = some (b, sz) := hb
    simp only [ExOk, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, List.contains_eq_mem] at hx
    rcases hx q hq with ⟨hq0, hqs⟩ | ⟨hborn, hqs⟩
    · rw [hq0, Cut.regions_get, hc] at hb'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [base17 hA, hlo] at h1 h2
      refine .inr (.inl ?_)
      unfold scratch
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
      omega
    · rw [sizeAt_of hb'] at hqs
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
      rcases hA.born q.1 hborn b sz hb' i hi with h | h
      · exact hout _ h
      · exact .inr (.inr (.inr (by rw [h]; rfl)))
  · exact h.elim .inl fun h => .inr (.inr (.inr h))
  · exact hout a h
  · exact .inr (.inr (.inr h))

omit [Host] in
/-- `entryAdd` gives an entry. -/
theorem entryAdd_ne : ∀ (ts : List (List Nat × E)) (m : List Nat) (v : E), entryAdd ts m v ≠ []
  | [], _, _ => by simp [entryAdd]
  | (m', c) :: rest, m, v => by simp only [entryAdd]; split <;> simp

omit [Host] in
/-- A sum with `other`'s terms has terms. -/
theorem addScaled_ne {f g : FormRs} {w : E} (hg : g.terms ≠ []) : (f.addScaled g w).terms ≠ [] := by
  obtain ⟨fs⟩ := f
  obtain ⟨gs⟩ := g
  show gs.foldl (fun acc t ↦ entryAdd acc t.1 (w * t.2)) fs ≠ []
  obtain ⟨t, rest, rfl⟩ := List.exists_cons_of_ne_nil hg
  rw [List.foldl_cons]
  have key : ∀ (l : List (List Nat × E)) (acc : List (List Nat × E)), acc ≠ [] →
      l.foldl (fun acc t ↦ entryAdd acc t.1 (w * t.2)) acc ≠ [] := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons t' l ih => exact fun acc _ => ih _ (entryAdd_ne _ _ _)
  exact key rest _ (entryAdd_ne _ _ _)

/-- **The return**: a `ret` leaf from a cut whose region 0 is the frame, its writes on the frame or born
regions, the world after it holding `f.addScaled g 1` and no spare block. -/
theorem ret_world (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) c P g' st (rtRel σ0.own))
        (hc : c.rs[0]? = some (17, 376))
    {Sy : SState} (hm : Match (c.envAt k g' st.data) Sy st'.data) {a : Sym}
    (hpc : st'.pc = Int64.ofBitVec (a.eval (c.envAt k g' st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk 368 c.toCut Sy a lim = true) (hx : ExOk c lim = true) {σ : RtState} {n : Option Node}
    (hW : World rt σ0 m0 tf σ (f.addScaled g 1) n [] st'.data) : Done rt S σ0 f g tf m0 st' := by
  have hC := ctx hpre hS
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hok
  obtain ⟨hrt, hdf, hfa, -, hsw, hnew, hpw, hht⟩ := hW
  have hfr := exit_frame hS hC hA hc hx e4
  have hk : KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  -- a byte of `self` or of `tf`'s blocks: data memory at the entry, not the runtime's, off the stack
  have hxs := fun p (hp : InRegions (xs0 m0 tf) p) => hC.xs p hp
  have hnown : ∀ p, InRegions (xs0 m0 tf) p → ¬σ.own p := fun p hp ho => by
    obtain ⟨hm0, ho0, -⟩ := hxs p hp
    rcases hrt.2 p ho with h | h
    · exact ho0 h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm0; cases hm0
  rw [List.append_nil] at hsw hpw
  refine .inl ⟨e1, e2, σ, n, ⟨saved_rt _ e3 fun p h => .inl h, hrt.1.1, hrt.1.2.1, hfr, fun p ho => ?_, hrt.1.2.2,
      hrt.threads⟩,
    hfa, hsw, fun b hb => ?_, hpw, fun h0 hle => ?_, hht.2.2,
    fun p ⟨r, hr, hin⟩ => hnown p ⟨r, by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self, hin⟩, hdf,
    hrt.hole⟩
  · exact (hrt.2 p ho).imp_right .inl
  · rcases hnew b (List.mem_append_left _ hb) with hb | hb
    · have hx : ∀ i < b.2, InRegions (xs0 m0 tf) (b.1 + BitVec.ofNat 64 i) := fun i hi =>
        ⟨b, List.mem_cons_of_mem _ hb, Clone.inRange_add hi⟩
      refine ⟨fun i hi => hk.getRt (hxs _ (hx i hi)).2.1 (hxs _ (hx i hi)).1,
          (blk_ok hpre (List.mem_append_left _ hb)).2.2.1,
        fun i hi => ⟨.inr (.inr ⟨b, hb, Clone.inRange_add hi⟩), hnown _ (hx i hi), (hxs _ (hx i hi)).2.2⟩⟩
    · exact ⟨hb.1, hb.2.1, fun i hi =>
        ⟨(hb.2.2 i hi).1.imp id .inl, (hb.2.2 i hi).2, fun hs => by
          obtain ⟨hm0, ho0⟩ := stack_ok hC hs
          rcases (hb.2.2 i hi).1 with h | h
          · exact ho0 h
          · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm0; cases hm0⟩⟩
  · rcases h0 with h0 | ⟨h0, hg⟩
    · exact (hht.1 h0).resolve_right (by omega)
    · rcases hht.2.1 h0 with h | h | rfl
      · exact h
      · omega
      · exact absurd hfa.2.2 (addScaled_ne hg)

/-- **The return** from a cut whose region 0 is the frame (a `Std0` cut's, `rs0_of_std`, or the entry's),
its writes on the frame, the world holding `f.addScaled g 1` and no spare block. -/
theorem ret_done (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) c P g' st (rtRel σ0.own))
        (hc : c.rs[0]? = some (17, 376))
    {Sy : SState} (hm : Match (c.envAt k g' st.data) Sy st'.data) {a : Sym}
    (hpc : st'.pc = Int64.ofBitVec (a.eval (c.envAt k g' st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk 368 c.toCut Sy a lim = true) (hx : ExOk c lim = true)
    (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 376)) = true) {σ : RtState} {n : Option Node}
    (hW : World rt σ0 m0 tf σ (f.addScaled g 1) n [] st.data) : Done rt S σ0 f g tf m0 st' :=
  ret_world hpre hS hA hc hm hpc hok hx (world_leaf0 hpre hS hA hc hm
    (by simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2) hl hW)

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
