module

public import ProverAsm.Bus.X64.Sort.InsBlocks.Head

/-!
# `insertion_sort_shift_left<&LeafBlock>`: the outer compare

`c_step`: `tmp`'s key not below `v[i - 1]`'s, the step is done (`outer_next` at the hole `i`): the return at the
slice's end, else the next step; below, the inner loop at `i`.
-/

namespace ProverAsm.Bus.X64.Sort.InsBlocks

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure03

set_option Elab.async false

@[expose] public section

sym_walk wC := run code (jumpTable code) cuts c.i c.S

/-- The edge from `c` or `t` to `h`: the next step. -/
def σNext : List (Nat × Sym) :=
  [(19, .bin .add .W64 (.var 19) (.lit 8)), (20, .var 19), (21, .bin .add .W64 (.lit 8) (.var 21))]

/-- The edge from `c` to `i`: `v[i - 1]` to store at `i`. -/
def σCI : List (Nat × Sym) := [(26, .var 21), (27, .var 23), (28, .bin .add .W64 (.var 5) (.var 21))]

/-- Where a run of `insertion_sort_shift_left<&LeafBlock>` ends. -/
abbrev DoneB [Host] (rt : Runtime) (S : Nat) (σ : RtState) (ps : List Nat) (key : Nat → Nat) (m0 : MachineData) :
    MachineState → Prop :=
  Done rt S σ UsizeAt 8 (· = stableSort key ps) ps m0

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {ps : List Nat} {key : Nat → Nat}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **A block's `offset`, loaded** at a cut through a region at its address. -/
theorem key_load {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} (hpre : Pre rt S σ ps key m0)
    (hA : At2 k m0 0 (Out S m0) (Hs m0 ps.length) c P g st) (hd : c.dirty = []) {r : Nat} {p : Nat} (hp : p ∈ ps)
    (hb : (c.envAt k g st.data).regions[r]? = some (off (BitVec.ofNat 64 p) 32, 8)) :
    (c.envAt k g st.data).load r 0 8 = BitVec.ofNat 64 (key p) :=
  Coarsen.load_usize hb (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact key_at hpre hA hd hp)

/-- **The return**: the slice sorted, `L` the stable sort. -/
theorem post_sorted {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} (hpre : Pre rt S σ ps key m0)
    (hA : At2 k m0 0 (Out S m0) (Hs m0 ps.length) c P g st) (hrs0 : c.rs[0]? = some (17, 8)) (hd : c.dirty = [])
    {lim : List (Nat × Nat × Nat)}
    (hlim : ∀ a, InLim (c.envAt k g st.data) lim a → InRange (reg m0 .rdi) (8 * ps.length) a)
    {d : MachineData} (hsv : Saved m0 d) (hdf : d.df = false) (hk : Kept m0.dmem d.dmem)
    (hso : SameOutside m0.dmem d.dmem (fun q => InLim (c.envAt k g st.data) (c.dirty ++ lim) q ∨
      Hs m0 ps.length g q ∨ Out S m0 q ∨ Unm m0 q))
    (hinv : rt.Inv σ d.dmem) {L : List Nat} (hv : ElemsAt UsizeAt 8 d.dmem (reg m0 .rdi) L)
    (hlen : L.length = ps.length) (hp : (L.take ps.length).Perm (ps.take ps.length))
    (hs : (L.take ps.length).Pairwise (R key)) :
    SortPost rt S σ UsizeAt 8 (· = stableSort key ps) ps m0 d := by
  obtain ⟨hp', hs'⟩ := outer_last hlen hp hs
  exact post_of (sortPre hpre) (Nat.zero_le S) hA hrs0 (by rw [hd]; rfl) hlim hsv hdf hk hso hinv hv hp'
    (eq_stableSort (fun a b h1 h2 => Nat.lt_asymm h1 h2) (ps_lt hpre) hp' hs')

/-- **The outer compare**: not below, the next step or the return; below, the inner loop. -/
theorem c_step (hp : Placed code k) (hpre : Pre rt S σ ps key m0)
    (hA : At2 k m0 0 (Out S m0) (Hs m0 ps.length) c (PC rt σ ps key m0) g st) :
    Eventually (step1 Host.exe) (fun st' => DoneB rt S σ ps key m0 st' ∨
      (∃ g', At2 k m0 0 (Out S m0) (Hs m0 ps.length) h (PH rt σ ps key m0) g' st' ∧
        (g 19).toNat < (g' 19).toNat) ∨
      ∃ g', At2 k m0 0 (Out S m0) (Hs m0 ps.length) InsBlocks.i (PI rt σ ps key m0) g' st' ∧
        g' 19 = g 19 ∧ (g' 26).toNat ≤ 8 * ps.length) st := by
  obtain ⟨⟨hdf, hinv, h18⟩, i, L, hO, hv, h22, h23, h24, h25⟩ := hA.p
  obtain ⟨hi1, hin, h19, h20, h21, hlen, hdrop, hperm, hsort⟩ := hO
  have hend := slice_end (sortPre hpre)
  have hmi := mem_of_outer hdrop hperm (r := i) (by omega)
  have hmp := mem_of_outer hdrop hperm (r := i - 1) (by omega)
  have hLi : L.getD i 0 < 2 ^ 64 := by rw [← h22]; exact (g 22).isLt
  have hLp : L.getD (i - 1) 0 < 2 ^ 64 := by rw [← h23]; exact (g 23).isLt
  have hki := (key_at hpre hA rfl hmi).1
  have hkp := (key_at hpre hA rfl hmp).1
  have hl1 : (c.envAt k g st.data).load 1 0 8 = BitVec.ofNat 64 (key (L.getD i 0)) :=
    key_load hpre hA rfl hmi (by show some (g 24, 8) = _; rw [h24, eq_ofNat_of hLi h22])
  have hl2 : (c.envAt k g st.data).load 2 0 8 = BitVec.ofNat 64 (key (L.getD (i - 1) 0)) :=
    key_load hpre hA rfl hmp (by show some (g 25, 8) = _; rw [h25, eq_ofNat_of hLp h23])
  have hnot : (SBool.not (SBool.cmp .ult .W64 (.load 1 0 8) (.load 2 0 8))).eval (c.envAt k g st.data) =
      !decide (key (L.getD i 0) < key (L.getD (i - 1) 0)) := by
    simp only [SBool.eval, Sym.eval, Coarsen.ult64]
    rw [hl1, hl2, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hki, Nat.mod_eq_of_lt hkp]
  have hend' : 8 * ps.length < 2 ^ 64 := by omega
  have hec := end_cond (env := c.envAt k g st.data) (i := i) h19 h18 hend' hin (by decide)
  -- not below: the step is done, the hole at `i`
  have hdone : ¬key (L.getD i 0) < key (L.getD (i - 1) 0) →
      L.drop (i + 1) = ps.drop (i + 1) ∧ (L.take (i + 1)).Perm (ps.take (i + 1)) ∧
        (L.take (i + 1)).Pairwise (R key) := fun hn => by
    have := outer_next (h := i) (ps_lt hpre) hlen (by omega) hdrop hperm hsort le_rfl (fun _ => by omega)
      (fun r h1 h2 => absurd h2 (by omega))
    rw [holeAt_self0 (by omega)] at this
    exact this.2
  have e19 : g 19 = reg m0 .rdi + BitVec.ofNat 64 (8 * i) := h19
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the return
    have hw : writesWithin wC.S0 [] = true := by decide +kernel
    obtain ⟨hinv', hv'⟩ := leaf_fr (sortPre hpre) (Nat.zero_le S) usizeAt_local hA rfl hm hw (by decide) hinv
      hlen hv
    have hn : ¬key (L.getD i 0) < key (L.getD (i - 1) 0) := by
      have := hc.2.1; dsimp only at this; rw [hnot] at this; simpa using this
    have hlast : i + 1 = ps.length := by
      have := hc.1; dsimp only at this; rw [hec] at this; simpa using this
    obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := []) (by decide +kernel)
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    obtain ⟨-, hp', hs'⟩ := hdone hn
    rw [hlast] at hp' hs'
    exact .done _ (.inl (.inl ⟨e1, e2, post_sorted hpre hA rfl rfl (lim := [])
      (fun a ⟨_, hq, _⟩ => by cases hq) e3 ((Coarsen.df_leaf hm).trans hdf) hk e4 hinv' hv' hlen hp' hs'⟩))
  · -- the next step
    have hw : writesWithin wC.S1 [] = true := by decide +kernel
    obtain ⟨hinv', hv'⟩ := leaf_fr (sortPre hpre) (Nat.zero_le S) usizeAt_local hA rfl hm hw (by decide) hinv
      hlen hv
    have hn : ¬key (L.getD i 0) < key (L.getD (i - 1) 0) := by
      have := hc.2.1; dsimp only at this; rw [hnot] at this; simpa using this
    have hnext : i + 1 < ps.length := by
      have := hc.1; dsimp only at this; rw [hec] at this
      have : i + 1 ≠ ps.length := by simpa using this
      omega
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e19' : gOf σNext (c.envAt k g st.data) 19 = reg m0 .rdi + BitVec.ofNat 64 (8 * (i + 1)) := by
      show BinOp.apply .add .W64 (g 19) (BitVec.ofNat 64 8) = _
      rw [Coarsen.add64, e19, bump8, Nat.mul_succ]
    have e20' : gOf σNext (c.envAt k g st.data) 20 = reg m0 .rdi + BitVec.ofNat 64 (8 * i) := e19
    have e21' : gOf σNext (c.envAt k g st.data) 21 = BitVec.ofNat 64 (8 * (i + 1)) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 21) = _
      rw [Coarsen.add64, h21, ← BitVec.ofNat_add]
      congr 1; omega
    obtain ⟨hd1, hd2, hd3⟩ := hdone hn
    refine .done _ (.inr (.inl ⟨_, hA.next (B := h) hm hpc (σ := σNext) (p := 1) (lim := []) (by decide +kernel)
      (fresh (sortPre hpre) (Nat.zero_le S) (areas_ok hpre) hk
        (show some (g 17, 8) = _ by rw [base17 hA]) rfl (fun r b n hr hb => ?_)
        (fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro => ?_))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i + 1, L,
        ⟨by omega, hnext, e19', by rw [e20', Nat.add_sub_cancel], e21', hlen, hd1, hd2, hd3⟩, hv'⟩, ?_⟩))
    · have hr3 := regions_lt (B := h.toCut) hb
      have : r = 1 := by simp [h] at hr3; omega
      subst this
      have hb' : (some (gOf σNext (c.envAt k g st.data) 20, 16) : Option (BitVec 64 × Nat)) = some (b, n) := hb
      rw [e20', Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, _, List.mem_cons_self, _, by omega, rfl⟩
    · have h1 := regions_lt (B := h.toCut) hb
      have h2 := regions_lt (B := h.toCut) hb2
      simp [h] at h1 h2
      omega
    · simp only [h, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show gOf σNext (c.envAt k g st.data) 20 = gOf σNext (c.envAt k g st.data) 20 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      · show gOf σNext (c.envAt k g st.data) 19 = gOf σNext (c.envAt k g st.data) 20 + BitVec.ofInt 64 8
        rw [e19', e20', show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, bump8, Nat.mul_succ]
    · rw [e19', e19, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
  · -- below: the inner loop at `i`
    have hw : writesWithin wC.S2 [] = true := by decide +kernel
    obtain ⟨hinv', hv'⟩ := leaf_fr (sortPre hpre) (Nat.zero_le S) usizeAt_local hA rfl hm hw (by decide) hinv
      hlen hv
    have hl : key (L.getD i 0) < key (L.getD (i - 1) 0) := by
      have := hc.1; dsimp only at this; rw [hnot] at this; simpa using this
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e28 : gOf σCI (c.envAt k g st.data) 28 = reg m0 .rdi + BitVec.ofNat 64 (8 * i) := by
      show BinOp.apply .add .W64 (g 5) (g 21) = _
      rw [Coarsen.add64, h21, show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs .rdi]
    refine .done _ (.inr (.inr ⟨_, hA.next (B := InsBlocks.i) hm hpc (σ := σCI) (p := 1) (lim := []) (by decide +kernel)
      (fresh (sortPre hpre) (Nat.zero_le S) (areas_ok hpre) hk
        (show some (g 17, 8) = _ by rw [base17 hA]) rfl (fun r b n hr hb => ?_)
        (fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro => ?_))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i, L, i, L.getD i 0,
        ⟨⟨hi1, hin, h19, h20, h21, hlen, hdrop, hperm, hsort⟩, hi1, le_rfl, h22,
          fun r h1 h2 => by rw [show r = i - 1 by omega]; exact hl⟩,
        h21, by rw [holeAt_self0 (by omega)]; exact hv', h23, e28⟩, rfl, ?_⟩))
    · have hr3 := regions_lt (B := InsBlocks.i.toCut) hb
      have : r = 1 := by simp [InsBlocks.i] at hr3; omega
      subst this
      have hb' : (some (gOf σCI (c.envAt k g st.data) 28, 8) : Option (BitVec 64 × Nat)) = some (b, n) := hb
      rw [e28, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, _, List.mem_cons_self, _, by omega, rfl⟩
    · have h1 := regions_lt (B := InsBlocks.i.toCut) hb
      have h2 := regions_lt (B := InsBlocks.i.toCut) hb2
      simp [InsBlocks.i] at h1 h2
      omega
    · simp only [InsBlocks.i, List.mem_singleton] at hq
      subst hq
      show BinOp.apply .add .W64 (g 5) (g 21) = gOf σCI (c.envAt k g st.data) 28 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    · show (g 21).toNat ≤ _
      rw [h21, BitVec.toNat_ofNat]
      omega

end

end

end ProverAsm.Bus.X64.Sort.InsBlocks
