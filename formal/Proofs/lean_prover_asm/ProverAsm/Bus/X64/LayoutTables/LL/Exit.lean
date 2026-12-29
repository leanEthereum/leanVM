module

public import ProverAsm.Bus.X64.LayoutTables.LL.Sum

/-!
# `layout_limb`: the return

`post_of`: the postcondition from the facts at the return, the result holding the form `f` of height `0`, its
tree's blocks the call's new live blocks. `exit_rec`: the return from a cut whose only record (at the frame's `o`,
of height `0`) the leaf copies to the result.
-/

namespace ProverAsm.Bus.X64.LayoutTables.LL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape live_pairwise)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {e o miss : Option Nat} {m0 : MachineData}

/-- Where a run of `layout_limb` ends: the return with the result `f` (`FormPost`, of height `0`), or a stop
entry. -/
def Done (rt : Runtime) (S : Nat) (σ0 : RtState) (f : FormRs) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    (FormPost rt S σ0 (reg m0 .rdi) f m0 st.data ∧ HeightsAt st.data.dmem (reg m0 .rdi) 1 0)) ∨ AtStop st

/-- **The postcondition** from the facts at the return. -/
theorem post_of (h : LayoutLimbPre rt S σ0 e o miss m0) (hC : Ctx 544 S [] σ0 m0) {f : FormRs} {σ : RtState}
    {n : Option Node} {d : MachineData} (hrt : RtOk rt σ0 m0 σ d) (hlv : σ.live.Perm (formBlocks n ++ σ0.live))
    (hnb : ∀ x ∈ formBlocks n, NewBlk σ0 m0 σ d x.1 x.2) (hres : FormAt d.dmem (reg m0 .rdi) f n)
    (hht : HeightsAt d.dmem (reg m0 .rdi) 1 0) (hsv : SavedRel (rtRel σ0.own) m0 d)
    (hfr : SameOutside m0.dmem d.dmem (fun a => σ0.own a ∨ scratch m0 S a ∨ InRange (reg m0 .rdi) 24 a ∨
      InRegions [] a ∨ (m0.dmem.get? a).isNone)) (hdf : d.df = false) :
    FormPost rt S σ0 (reg m0 .rdi) f m0 d ∧ HeightsAt d.dmem (reg m0 .rdi) 1 0 := by
  have hnwR : NoWrap (reg m0 .rdi) 24 := (res_off h).1.1
  have hpw : (formBlocks n).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := live_pairwise hrt hlv
  refine ⟨⟨σ, n, ⟨rtPost_saved hsv fun _ h => h, hrt.1.1, hrt.1.2.1, hfr.mono fun a h => ?_,
      fun a ha => ?_, hrt.1.2.2, hrt.threads⟩, hres,
    ⟨fun x hx => ⟨(hnb x hx).1, (hnb x hx).2.1, fun i hi => ⟨?_, ((hnb x hx).2.2 i hi).2,
      newBlk_not_stack hC (hnb x hx) hi⟩⟩, hpw, hlv⟩,
    fun i hi => by obtain ⟨v, hv, hle⟩ := hht i hi; exact ⟨v, hv, by omega⟩, fun p hp ho => ?_, hdf, hrt.hole⟩,
    hht⟩
  · rcases h with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact absurd h not_inRegions_nil
    · exact .inr (.inr (.inr h))
  · rcases hrt.2 a ha with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rcases ((hnb x hx).2.2 i hi).1 with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · obtain ⟨r, hr, hpr⟩ := hp
    rw [List.mem_singleton] at hr
    subst hr
    rw [inRange_iff hnwR] at hpr
    obtain ⟨i, hi, rfl⟩ := addr_of_range hpr.1 hpr.2
    exact mine_not_own hrt (res_mine h hC hi) ho

/-- The result's region at a `Std` cut: region 1. -/
theorem res_region {c : Cut2} (hc : Std c = true) {P0 : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtLL k S σ0 m0 c P0 g st) {d : MachineData} :
    (c.envAt k g d).regions[1]? = some (reg m0 .rdi, 24) := by
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  show (c.regions g)[1]? = _
  rw [region_get hc (by decide), ← h5]
  rfl

/-- **The return after a leaf that copies the only record (at the frame's `o`, of height `0`) to the result**:
`hcp`, the copy in the leaf's memory; the record left alone. -/
theorem exit_rec (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {c : Cut2} (hc : Std c = true)
    {P : (Nat → BitVec 64) → Prop} {od : Nat} {hz : List Nat} (hod : od ∈ hz) (hod' : od + 24 ≤ 552) {f : FormRs}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 c (fun g d => Held rt σ0 m0 544 P (rL [(od, f)] hz) [] g d) g st) (h22 : MissG m0 g)
    {Sy : SState} {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hex : exitOk 544 c.toCut Sy (.var 16) [(1, 0, 24)] = true) (hx : ExOk 544 [1] c [(1, 0, 24)] = true)
    (hun : untouched Sy 0 od 24 = true)
    (hcp : Same st'.data.dmem st'.data.dmem (frB 544 m0 + BitVec.ofNat 64 od) (reg m0 .rdi) 24) :
    Done rt S σ0 f m0 st' := by
  have hC := ctx h hS
  have hstdC := std_cut h hC hA hc h22
  have hstd := hstdC.regsOk
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hb1 := res_region hc hA (d := st.data)
  obtain ⟨hdf, -, -, σ, s, hrt, hperm, hnb, hat⟩ := hA.p
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hex
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hw := exitOk_within hex
  have hs := hm.sameOutside_within hA.wf hw
  have hrm : ∀ i < 24, Mine [] σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi => res_mine h hC hi
  have hgot : GotApart (reg m0 .rdi) 24 := (res_off h).2.2
  have hlim : ∀ a, InLim (c.envAt k g st.data) [(1, 0, 24)] a → ∃ i < 24, a = reg m0 .rdi + BitVec.ofNat 64 i := by
    intro a ⟨q, hq, b, sz, hb, h1, h2⟩
    rw [List.mem_singleton] at hq
    subst hq
    rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := reg m0 .rdi) (a := a) (n := 24) (by omega) (by omega)
    exact ⟨i, hi, rfl⟩
  have hrt' : RtOk rt σ0 m0 σ st'.data :=
    Tables.RtOk.write hrt hs hk (holeKept_of_match hm hA.wf rfl) fun a ha => by
      obtain ⟨i, hi, rfl⟩ := hlim a ha
      exact ⟨mine_not_own hrt (hrm i hi), fun l hl t ht he => hgot l hl t ht (he ▸ inRange_add hi)⟩
  -- the record, its tree's blocks kept
  have hl1 : s.forms.length = 1 := hat.2.2.2.1
  obtain ⟨n, hn⟩ : ∃ n, s.forms = [n] := by
    rcases h' : s.forms with _ | ⟨n, _ | ⟨_, _⟩⟩ <;> rw [h'] at hl1 <;> simp at hl1
    exact ⟨n, rfl⟩
  have hrec := hat.2.2.2.2 0 (by simp) (by simp [hn])
  simp only [hn] at hrec
  obtain ⟨hf, hz0⟩ := hrec
  have ht0 : s.t = [] := List.length_eq_zero_iff.mp hat.1.1.1
  have hv0 : s.vecs = [] := List.length_eq_zero_iff.mp hat.1.2.1
  have hbs : s.blocks (rL [(od, f)] hz) = formBlocks n := by
    simp [GShape.blocks, Tables.tabsBlocks, ht0, hv0, hn]
  rw [hbs] at hperm hnb
  have hnb0 : ∀ x ∈ formBlocks n, NewBlk σ0 m0 σ st.data x.1 x.2 := fun x hx => hnb x (List.mem_append_right _ hx)
  have hag : Agree st.data.dmem st'.data.dmem (formBlocks n) := fun a ha => hs a fun hl => by
    obtain ⟨i, hi, rfl⟩ := hlim a hl
    exact mine_not_new hnb0 (hrm i hi) ha
  have hsr : Same st.data.dmem st'.data.dmem (frB 544 m0 + BitVec.ofNat 64 od) (frB 544 m0 + BitVec.ofNat 64 od)
      24 := untouched_same hm hb0 (by omega) hun
  have hf' : FormAt st.data.dmem (frB 544 m0 + BitVec.ofNat 64 od) f n := hf
  have hres : FormAt st'.data.dmem (reg m0 .rdi) f n :=
    (hf'.move hsr hag).move hcp fun _ _ => rfl
  have hht : HeightsAt st'.data.dmem (reg m0 .rdi) 1 0 :=
    Tables.HeightsAt.move_one (Tables.HeightsAt.move_one (hz0 hod) hsr) hcp
  have hfr := exit_frame (R := InRange (reg m0 .rdi) 24) hC hA hstdC (fun i hi b n hb j hj => by
      rw [List.mem_singleton] at hi
      subst hi
      have hb' : (c.envAt k g st.data).regions[1]? = some (b, n) := hb
      rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact inRange_add hj) hx e4
  have hlv : σ.live.Perm (formBlocks n ++ σ0.live) := by simpa using hperm
  exact .inl ⟨e1, e2, post_of h hC hrt' hlv (fun x hx => (hnb0 x hx).kept hk) hres hht e3 hfr
    ((df_leaf hm).trans hdf)⟩

/-- **The sum written to the result**: the leaf writes the words the cut knows at the frame's 216 (ghosts 71 to
73) to the result and leaves the frame's 216 alone. -/
theorem sum_copy {c : Cut2} (hc : Std c = true) {P0 : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtLL k S σ0 m0 c P0 g st) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) (hb0 : (c.envAt k g st.data).regions[0]? = some (frB 544 m0, 552))
    (hun : untouched Sy 0 216 24 = true)
    (hres : wrote Sy 1 0 (.var 71) = true ∧ wrote Sy 1 8 (.var 72) = true ∧ wrote Sy 1 16 (.var 73) = true)
    (hk : ∀ w ∈ sumW, w ∈ c.words) :
    Same d1.dmem d1.dmem (frB 544 m0 + BitVec.ofNat 64 216) (reg m0 .rdi) 24 := by
  have hb1 := res_region hc hA (d := st.data)
  have key : ∀ j < 3, wrote Sy 1 (8 * j) (.var (71 + j)) = true ∧
      (⟨0, 216 + 8 * j, 8, .var (71 + j)⟩ : Write) ∈ c.words := fun j hj => by
    interval_cases j
    · exact ⟨hres.1, hk _ (by simp [sumW])⟩
    · exact ⟨hres.2.1, hk _ (by simp [sumW])⟩
    · exact ⟨hres.2.2, hk _ (by simp [sumW])⟩
  intro i hi
  obtain ⟨j, t, ht, rfl⟩ : ∃ j t, t < 8 ∧ i = 8 * j + t := ⟨i / 8, i % 8, Nat.mod_lt _ (by decide), by omega⟩
  obtain ⟨hw, hkw⟩ := key j (by omega)
  have h1 := bytes_at hm hb1 (off := 8 * j) (w := 8) (by omega) (wrote_spec hw) t ht
  have h2 := hA.m.known _ hkw t ht
  have hs := untouched_same hm hb0 (o := 216) (n := 24) (by decide) hun (8 * j + t) hi
  rw [Env.base_eq hb0] at h2
  rw [← addr_add, h1, hs, addr_add, show 216 + (8 * j + t) = 216 + 8 * j + t by omega]
  exact h2.symm

end

end

end ProverAsm.Bus.X64.LayoutTables.LL
