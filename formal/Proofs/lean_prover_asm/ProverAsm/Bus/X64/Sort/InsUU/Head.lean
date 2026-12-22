module

public import ProverAsm.Bus.X64.Sort.InsUU.Facts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.InsUU.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Std.UsizeUsizeLt4

/-!
# `insertion_sort_shift_left<(usize, usize)>`: the entry and the outer loop's head

`entry_step`: the slice's end and the step's pointers, then the outer loop's head at step `1`, the slice as it was.
`h_step`: `tmp = v[i]` against `v[i - 1]`: not below, the step is done (`outer_next` at the hole `i`), the return at the
slice's end, else the next step; below, the inner loop at `i`.
-/

namespace ProverAsm.Bus.X64.Sort.InsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverX64V3Clmul.Std.UsizeUsizeLt4

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wH := run code (jumpTable code) cuts h.i h.S

/-- The edge from the entry to `h`: the slice's end, the step's pointers at `1`. -/
def σE : List (Nat × Sym) :=
  [(18, .bin .add .W64 (.var 5) (.bin .shl .W64 (.var 4) (.lit 4))), (19, .var 5),
    (20, .bin .add .W64 (.var 5) (.lit 16)), (21, .lit 16)]

/-- The edge from `h` or `t` to `h`: the next step. -/
def σNext : List (Nat × Sym) :=
  [(19, .var 20), (20, .bin .add .W64 (.var 20) (.lit 16)), (21, .bin .add .W64 (.lit 16) (.var 21))]

/-- The edge from `h` to `i`: `tmp`, the hole at `i`. -/
def σHI : List (Nat × Sym) := [(22, .load 1 16 8), (23, .load 1 24 8), (24, .var 21), (25, .var 19)]

/-- Where a run of `insertion_sort_shift_left<(usize, usize)>` ends. -/
abbrev DoneU [Host] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List (Nat × Nat)) (m0 : MachineData) :
    MachineState → Prop :=
  Done rt S σ PairAt 16 (List.Pairwise LexLe) xs m0

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List (Nat × Nat)} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **From the entry**: the outer loop's head at step `1`. -/
theorem entry_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) :
    Eventually (step1 Host.exe)
      (fun st => ∃ g, At2 k m0 0 (Out S m0) (Hs m0 xs.length) h (PH rt σ xs m0) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hpre (Nat.zero_le S)
  obtain ⟨hrt, hxs, hrsi, hn2, hend, -, -, hdf⟩ := pre_parts hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hw : writesWithin wEntry.S0 [] = true := by decide +kernel
  obtain ⟨hinv, hv⟩ := leaf_fr hpre (Nat.zero_le S) pairAt_local hA rfl hm hw (by decide) hrt.2.1 rfl hxs
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have e5 : g0 m0 0 5 = reg m0 .rdi := g0_reg .rdi
  have e4 : g0 m0 0 4 = reg m0 .rsi := g0_reg .rsi
  have e19 : gOf σE (entry.envAt k (g0 m0 0) m0) 19 = reg m0 .rdi := e5
  have e20 : gOf σE (entry.envAt k (g0 m0 0) m0) 20 = reg m0 .rdi + BitVec.ofNat 64 16 := by
    show BinOp.apply .add .W64 (g0 m0 0 5) (BitVec.ofNat 64 16) = _
    rw [Coarsen.add64, e5]
  refine .done _ ⟨_, hA.next (B := h) hm hpc (σ := σE) (p := 1) (lim := []) (by decide +kernel)
    (fresh hpre (Nat.zero_le S) (areas_ok hpre) hk
      (show some (g0 m0 0 17, 8) = _ by rw [g0_17]) rfl (fun r b n hr hb => ?_)
      (fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro => ?_))
    (fun q hq => ?_) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv, ?_⟩, 1, xs,
      ⟨le_rfl, by omega, e20, rfl, rfl, rfl, .refl _, pairwise_take_one xs⟩, e19.trans (by simp), hv⟩⟩
  · have hr2 := regions_lt (B := h.toCut) hb
    have : r = 1 := by simp [h] at hr2; omega
    subst this
    have hb' : (some (gOf σE (entry.envAt k (g0 m0 0) m0) 19, 32) : Option (BitVec 64 × Nat)) = some (b, n) := hb
    rw [e19, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact ⟨by decide, _, List.mem_cons_self, 0, by omega,
      by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]⟩
  · have h1 := regions_lt (B := h.toCut) hb
    have h2 := regions_lt (B := h.toCut) hb2
    simp [h] at h1 h2
    omega
  · simp only [h, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show gOf σE (entry.envAt k (g0 m0 0) m0) 19 = gOf σE (entry.envAt k (g0 m0 0) m0) 19 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · show gOf σE (entry.envAt k (g0 m0 0) m0) 20 = gOf σE (entry.envAt k (g0 m0 0) m0) 19 + BitVec.ofInt 64 16
      rw [e19, e20]; rfl
  · show BinOp.apply .add .W64 (g0 m0 0 5) (BinOp.apply .shl .W64 (g0 m0 0 4) (BitVec.ofNat 64 4)) = _
    rw [Coarsen.add64, Coarsen.shl4, e5, e4]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [Coarsen.shl4_toNat _ (by rw [hrsi]; omega), hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **The return**: the slice sorted. -/
theorem post_sorted {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} (hpre : Pre rt S σ xs m0)
    (hA : At2 k m0 0 (Out S m0) (Hs m0 xs.length) c P g st) (hrs0 : c.rs[0]? = some (17, 8)) (hd : c.dirty = [])
    {lim : List (Nat × Nat × Nat)}
    (hlim : ∀ a, InLim (c.envAt k g st.data) lim a → InRange (reg m0 .rdi) (16 * xs.length) a)
    {d : MachineData} (hsv : Saved m0 d) (hdf : d.df = false) (hk : Kept m0.dmem d.dmem)
    (hso : SameOutside m0.dmem d.dmem (fun q => InLim (c.envAt k g st.data) (c.dirty ++ lim) q ∨
      Hs m0 xs.length g q ∨ Out S m0 q ∨ Unm m0 q))
    (hinv : rt.Inv σ d.dmem) {L : List (Nat × Nat)} (hv : ElemsAt PairAt 16 d.dmem (reg m0 .rdi) L)
    (hlen : L.length = xs.length) (hp : (L.take xs.length).Perm (xs.take xs.length))
    (hs : (L.take xs.length).Pairwise LexLe) :
    SortPost rt S σ PairAt 16 (List.Pairwise LexLe) xs m0 d := by
  obtain ⟨hp', hs'⟩ := outer_last hlen hp hs
  exact post_of hpre (Nat.zero_le S) hA hrs0 (by rw [hd]; rfl) hlim hsv hdf hk hso hinv hv hp' hs'

/-- **The outer loop's head**: not below, the next step or the return; below, the inner loop at `i`. -/
theorem h_step (hp : Placed code k) (hpre : Pre rt S σ xs m0)
    (hA : At2 k m0 0 (Out S m0) (Hs m0 xs.length) h (PH rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (fun st' => DoneU rt S σ xs m0 st' ∨
      (∃ g', At2 k m0 0 (Out S m0) (Hs m0 xs.length) h (PH rt σ xs m0) g' st' ∧
        (g 20).toNat < (g' 20).toNat) ∨
      ∃ g', At2 k m0 0 (Out S m0) (Hs m0 xs.length) InsUU.i (PI rt σ xs m0) g' st' ∧ g' 20 = g 20) st := by
  obtain ⟨⟨hdf, hinv, h18⟩, i, L, hO, h19, hv⟩ := hA.p
  obtain ⟨hi1, hin, h20, h21, hlen, hdrop, hperm, hsort⟩ := hO
  have hend := slice_end hpre
  have hb1 : (h.envAt k g st.data).regions[1]? = some (reg m0 .rdi + BitVec.ofNat 64 (16 * (i - 1)), 32) := by
    show some (g 19, 32) = _; rw [h19]
  obtain ⟨lp0, lp1⟩ := pair_loads (j := 0) hb1 hv (by omega)
  obtain ⟨lt0, lt1⟩ := pair_loads (j := 1) hb1 hv (by omega)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.add_zero, Nat.zero_add] at lp0 lp1 lt0 lt1
  rw [show i - 1 + 1 = i by omega] at lt0 lt1
  have hxi := pair_lt hv (r := i) (by omega)
  have hxp := pair_lt hv (r := i - 1) (by omega)
  have hnot := condH (env := h.envAt k g st.data) (a0 := .load 1 16 8) (a1 := .load 1 24 8) (b0 := .load 1 0 8)
    (b1 := .load 1 8 8) hxi hxp lt0 lt1 lp0 lp1
  simp only [lessF] at hnot
  have hec := end_cond (env := h.envAt k g st.data) (a := 20) (e := 18) (i := i) h20 h18 (by omega) hin (by decide)
  -- not below: the step is done, the hole at `i`
  have hdone : LexLe (L.getD (i - 1) default) (L.getD i default) →
      L.drop (i + 1) = xs.drop (i + 1) ∧ (L.take (i + 1)).Perm (xs.take (i + 1)) ∧
        (L.take (i + 1)).Pairwise LexLe := fun hn => by
    have := outer_next (h := i) hlen (by omega) hdrop hperm hsort le_rfl (fun _ => hn)
      (fun r h1 h2 => absurd h2 (by omega))
    rw [holeAt_self (by omega)] at this
    exact this.2
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wH ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the return
    have hw : writesWithin wH.S0 [] = true := by decide +kernel
    obtain ⟨hinv', hv'⟩ := leaf_fr hpre (Nat.zero_le S) pairAt_local hA rfl hm hw (by decide) hinv hlen hv
    have hn : LexLe (L.getD (i - 1) default) (L.getD i default) := by
      have := hc.2.1; dsimp only at this; rw [hnot] at this; simpa using this
    have hlast : i + 1 = xs.length := by
      have := hc.1; dsimp only at this; rw [hec] at this; simpa using this
    obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := []) (by decide +kernel)
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    obtain ⟨-, hp', hs'⟩ := hdone hn
    rw [hlast] at hp' hs'
    exact .done _ (.inl (.inl ⟨e1, e2, post_sorted hpre hA rfl rfl (lim := [])
      (fun a ⟨_, hq, _⟩ => by cases hq) e3 ((Coarsen.df_leaf hm).trans hdf) hk e4 hinv' hv' hlen hp' hs'⟩))
  · -- the next step
    have hw : writesWithin wH.S1 [] = true := by decide +kernel
    obtain ⟨hinv', hv'⟩ := leaf_fr hpre (Nat.zero_le S) pairAt_local hA rfl hm hw (by decide) hinv hlen hv
    have hn : LexLe (L.getD (i - 1) default) (L.getD i default) := by
      have := hc.2.1; dsimp only at this; rw [hnot] at this; simpa using this
    have hnext : i + 1 < xs.length := by
      have := hc.1; dsimp only at this; rw [hec] at this
      have : i + 1 ≠ xs.length := by simpa using this
      omega
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e19' : gOf σNext (h.envAt k g st.data) 19 = reg m0 .rdi + BitVec.ofNat 64 (16 * i) := h20
    have e20' : gOf σNext (h.envAt k g st.data) 20 = reg m0 .rdi + BitVec.ofNat 64 (16 * (i + 1)) := by
      show BinOp.apply .add .W64 (g 20) (BitVec.ofNat 64 16) = _
      rw [Coarsen.add64, h20, addr_add, Nat.mul_succ]
    have e21' : gOf σNext (h.envAt k g st.data) 21 = BitVec.ofNat 64 (16 * (i + 1)) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 21) = _
      rw [Coarsen.add64, h21, ← BitVec.ofNat_add]
      congr 1; omega
    obtain ⟨hd1, hd2, hd3⟩ := hdone hn
    refine .done _ (.inr (.inl ⟨_, hA.next (B := h) hm hpc (σ := σNext) (p := 1) (lim := []) (by decide +kernel)
      (fresh hpre (Nat.zero_le S) (areas_ok hpre) hk
        (show some (g 17, 8) = _ by rw [base17 hA]) rfl (fun r b n hr hb => ?_)
        (fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro => ?_))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i + 1, L,
        ⟨by omega, hnext, e20', e21', hlen, hd1, hd2, hd3⟩, by rw [e19', Nat.add_sub_cancel], hv'⟩, ?_⟩))
    · have hr3 := regions_lt (B := h.toCut) hb
      have : r = 1 := by simp [h] at hr3; omega
      subst this
      have hb' : (some (gOf σNext (h.envAt k g st.data) 19, 32) : Option (BitVec 64 × Nat)) = some (b, n) := hb
      rw [e19', Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, _, List.mem_cons_self, _, by omega, rfl⟩
    · have h1 := regions_lt (B := h.toCut) hb
      have h2 := regions_lt (B := h.toCut) hb2
      simp [h] at h1 h2
      omega
    · simp only [h, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show gOf σNext (h.envAt k g st.data) 19 = gOf σNext (h.envAt k g st.data) 19 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      · show gOf σNext (h.envAt k g st.data) 20 = gOf σNext (h.envAt k g st.data) 19 + BitVec.ofInt 64 16
        rw [e19', e20', show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, addr_add, Nat.mul_succ]
    · rw [e20', h20, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
  · -- below: the inner loop at `i`
    have hw : writesWithin wH.S2 [] = true := by decide +kernel
    obtain ⟨hinv', hv'⟩ := leaf_fr hpre (Nat.zero_le S) pairAt_local hA rfl hm hw (by decide) hinv hlen hv
    have hl : ¬LexLe (L.getD (i - 1) default) (L.getD i default) := by
      have := hc.1; dsimp only at this; rw [hnot] at this; simpa using this
    have hle := (lexLe_total (L.getD i default) (L.getD (i - 1) default)).resolve_right hl
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e25 : gOf σHI (h.envAt k g st.data) 25 = reg m0 .rdi + BitVec.ofNat 64 (16 * (i - 1)) := h19
    refine .done _ (.inr (.inr ⟨_, hA.next (B := InsUU.i) hm hpc (σ := σHI) (p := 1) (lim := [])
      (by decide +kernel)
      (fresh hpre (Nat.zero_le S) (areas_ok hpre) hk
        (show some (g 17, 8) = _ by rw [base17 hA]) rfl (fun r b n hr hb => ?_)
        (fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro => ?_))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i, L, i, L.getD i default,
        ⟨⟨hi1, hin, h20, h21, hlen, hdrop, hperm, hsort⟩, hi1, le_rfl,
          ⟨ofNat_toNat_of hxi.1 lt0, ofNat_toNat_of hxi.2 lt1⟩,
          fun r h1 h2 => by rw [show r = i - 1 by omega]; exact hle⟩,
        h21, e25, by rw [holeAt_self (by omega)]; exact hv'⟩, rfl⟩))
    · have hr3 := regions_lt (B := InsUU.i.toCut) hb
      have : r = 1 := by simp [InsUU.i] at hr3; omega
      subst this
      have hb' : (some (gOf σHI (h.envAt k g st.data) 25, 32) : Option (BitVec 64 × Nat)) = some (b, n) := hb
      rw [e25, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, _, List.mem_cons_self, _, by omega, rfl⟩
    · have h1 := regions_lt (B := InsUU.i.toCut) hb
      have h2 := regions_lt (B := InsUU.i.toCut) hb2
      simp [InsUU.i] at h1 h2
      omega
    · simp only [InsUU.i, List.mem_singleton] at hq
      subst hq
      show BinOp.apply .add .W64 (g 5) (g 21) = gOf σHI (h.envAt k g st.data) 25 + BitVec.ofInt 64 16
      rw [Coarsen.add64, show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs .rdi, h21, e25,
        show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, addr_add]
      congr 2; omega

end

end

end ProverAsm.Bus.X64.Sort.InsUU
