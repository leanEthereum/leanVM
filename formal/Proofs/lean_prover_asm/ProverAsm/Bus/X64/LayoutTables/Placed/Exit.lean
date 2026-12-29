module

public import ProverAsm.Bus.X64.LayoutTables.Placed.KC

/-!
# `placed`: the return

At the loop's head after the eight writes (`cL`, `c = 8`), the leaf copies the form at the frame's 40 to the result
and returns (`l_exit`, `l_copy`). The result then holds the form, its tree's blocks the frame's records' (new for
`σB`, so handed out of the runtime's memory, unmapped memory or `base`'s tree); its height at most `1` by `XR`
(`RecOK.heights`, at most 70 terms). `exit_post` is `KeccakPlacedPost`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Placed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape live_pairwise)
open ProverX64V3Clmul.Verifier.FlushesKeccakClosure8

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {place : List Nat} {fb : FormRs}
  {tb : Option Node} {m0 : MachineData}

/-- Where a run of `placed` ends: the return with `KeccakPlacedPost`, or a stop entry. -/
def Done (rt : Runtime) (S : Nat) (σ0 : RtState) (place : List Nat) (fb : FormRs) (tb : Option Node)
    (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ KeccakPlacedPost rt S σ0 place fb tb m0 st.data) ∨
    AtStop st

/-- **The return**, from the loop's head at `c = 8` (leaf `S0`): the result holds the form `F` at the frame's 40. -/
theorem exit_post (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hS : 384 ≤ S) {P : (Nat → BitVec 64) → Prop}
    {F : FormRs} (hF : F = keccakPlacedRs place fb (reg m0 .rcx).toNat) (hlen : F.terms.length ≤ 70)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 cL (fun g d => Held rt (σT σ0 tb) m0 384 P (rP [(40, F)]) [] g d ∧
      XR m0 True 40 d) g st) {st' : MachineState} (hm : Match (cL.envAt k g st.data) wL.S0 st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (cL.envAt k g st.data))) :
    Done rt S σ0 place fb tb m0 st' := by
  have hC := ctx h hS
  have hstdC := std_cut h hC hA (by decide)
  have hstd := hstdC.regsOk
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have hb3 : (cL.envAt k g st.data).regions[3]? = some (reg m0 .rdi, 24) := by
    show (cL.regions g)[3]? = _
    rw [region_get (by decide) (by decide), ← h5]
    rfl
  obtain ⟨⟨hdf, -, -, σ, s, hrt, hperm, hnb, hat⟩, hX⟩ := hA.p
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc l_exit
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hw := exitOk_within l_exit
  have hs := hm.sameOutside_within hA.wf hw
  -- the result's bytes: the function's, apart from the GOT slots
  have hrm : ∀ i < 24, Mine [] (σT σ0 tb) S m0 (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi =>
    arg_mine h hC (r := (reg m0 .rdi, 24)) (by simp) hi
  have hgot : GotApart (reg m0 .rdi) 24 := (h.2.2.2.2.2.2.2.2.1 (reg m0 .rdi, 24) (by simp)).2
  have hnwR : NoWrap (reg m0 .rdi) 24 := ((args_facts h).1 (reg m0 .rdi, 24) (by simp)).1
  have hlim : ∀ a, InLim (cL.envAt k g st.data) [(3, 0, 24)] a → ∃ i < 24, a = reg m0 .rdi + BitVec.ofNat 64 i := by
    intro a ⟨q, hq, b, sz, hb, h1, h2⟩
    rw [List.mem_singleton] at hq
    subst hq
    rw [hb3, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := reg m0 .rdi) (a := a) (n := 24) (by omega) (by omega)
    exact ⟨i, hi, rfl⟩
  have hrt' : RtOk rt (σT σ0 tb) m0 σ st'.data :=
    Tables.RtOk.write hrt hs hk (holeKept_of_match hm hA.wf rfl) fun a ha => by
      obtain ⟨i, hi, rfl⟩ := hlim a ha
      exact ⟨mine_not_own hrt (hrm i hi), fun l hl t ht he => hgot l hl t ht (he ▸ inRange_add hi)⟩
  -- the frame's form, its tree's blocks kept
  have hl1 : s.forms.length = 1 := hat.2.2.2.1
  obtain ⟨n, hn⟩ : ∃ n, s.forms = [n] := by
    rcases h' : s.forms with _ | ⟨n, _ | ⟨_, _⟩⟩ <;> rw [h'] at hl1 <;> simp at hl1
    exact ⟨n, rfl⟩
  have hf : FormAt st.data.dmem (off (frB 384 m0) 40) F n := by
    have := (hat.2.2.2.2 0 (by simp) (by simp [hn])).1
    simp only [hn] at this
    exact this
  have ht0 : s.t = [] := List.length_eq_zero_iff.mp hat.1.1.1
  have hv0 : s.vecs = [] := List.length_eq_zero_iff.mp hat.1.2.1
  have hbs : s.blocks (rP [(40, F)]) = formBlocks n := by simp [GShape.blocks, Tables.tabsBlocks, ht0, hv0, hn]
  rw [hbs] at hperm hnb
  have hnb0 : ∀ x ∈ formBlocks n, NewBlk (σT σ0 tb) m0 σ st.data x.1 x.2 := fun x hx =>
    hnb x (List.mem_append_right _ hx)
  have hag : Agree st.data.dmem st'.data.dmem (formBlocks n) := fun a ha => hs a fun hl => by
    obtain ⟨i, hi, rfl⟩ := hlim a hl
    exact mine_not_new hnb0 (hrm i hi) ha
  have hcp : Same st.data.dmem st'.data.dmem (off (frB 384 m0) 40) (reg m0 .rdi) 24 := by
    have hmap : Mapped (cL.envAt k g st.data).mem0
        ((cL.envAt k g st.data).base 0 + BitVec.ofNat 64 40) (8 * 3) := fun j hj => by
      rw [Env.base_eq hb0, addr_add]
      exact hA.wf.mapped 0 _ _ hb0 _ (by omega)
    have := copy_same hm hb3 (od := 0) (by omega) l_copy hmap
    rw [Env.base_eq hb0, BitVec.add_zero] at this
    exact this
  have hres : FormAt st'.data.dmem (reg m0 .rdi) F n := hf.move hcp hag
  have hht : HeightsAt st'.data.dmem (reg m0 .rdi) 1 1 := ((hX trivial).move hf hcp hag).heights hres hlen
  -- the memory of the entry, outside what the function may write
  have hfr := exit_frame (R := InRange (reg m0 .rdi) 24) hC hA hstdC (fun i hi b n hb j hj => by
      rw [List.mem_singleton] at hi
      subst hi
      have hb' : (cL.envAt k g st.data).regions[3]? = some (b, n) := hb
      rw [hb3, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact inRange_add hj) (by decide) e4
  have hlv : σ.live.Perm (formBlocks n ++ (σT σ0 tb).live) := by simpa using hperm
  have hpw : (formBlocks n).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := by
    have := live_pairwise hrt hperm
    simpa using this
  have hnb' : ∀ x ∈ formBlocks n, NewBlk (σT σ0 tb) m0 σ st'.data x.1 x.2 := fun x hx => (hnb0 x hx).kept hk
  have hsw : SwapLive σ0 σ (formBlocks tb) (formBlocks n) := ⟨_, live_perm h, hlv⟩
  refine .inl ⟨e1, e2, σ, n, ⟨saved_rt _ e3 fun _ h => h, hrt'.1.1, hrt'.1.2.1, hfr.mono fun a h => ?_,
      fun a ha => ?_, hrt'.1.2.2, hrt'.threads⟩,
    hF ▸ hres, hsw, fun x hx => ⟨(hnb' x hx).1, (hnb' x hx).2.1, fun i hi =>
      ⟨?_, ((hnb' x hx).2.2 i hi).2, newBlk_not_stack hC (hnb' x hx) hi⟩⟩, hpw, hht, fun p hp ho => ?_,
      (df_leaf hm).trans hdf, hrt'.hole⟩
  · rcases h with (h | h) | h | h | h | h
    · exact .inl h
    · exact .inr (.inr (.inl (.inr (.inr h))))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (.inl h)))
    · exact absurd h not_inRegions_nil
    · exact .inr (.inr (.inr h))
  · rcases hrt'.2 a ha with (h | h) | h
    · exact .inl h
    · exact .inr (.inr (.inr (.inr h)))
    · exact .inr (.inl h)
  · rcases ((hnb' x hx).2.2 i hi).1 with (h | h) | h
    · exact .inl h
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  · obtain ⟨r, hr, hpr⟩ := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [inRange_iff hnwR] at hpr
      obtain ⟨i, hi, rfl⟩ := addr_of_range hpr.1 hpr.2
      exact mine_not_own hrt' (hrm i hi) ho
    · have hnw : NoWrap (reg m0 .rdx) 24 := ((args_facts h).1 (reg m0 .rdx, 24) (by simp)).1
      rw [inRange_iff hnw] at hpr
      obtain ⟨i, hi, rfl⟩ := addr_of_range hpr.1 hpr.2
      exact mine_not_own hrt' (arg_mine h hC (r := (reg m0 .rdx, 24)) (by simp) hi) ho

end

end

end ProverAsm.Bus.X64.LayoutTables.Placed
