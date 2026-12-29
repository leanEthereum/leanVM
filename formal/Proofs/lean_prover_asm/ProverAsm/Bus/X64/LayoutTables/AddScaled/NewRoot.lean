module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafInv
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Clone
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Search
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.Clone
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: an empty `self`'s first entry

`er2_step`: `malloc(544)`'s block becomes `self`'s root, a leaf of one key, the clone with `E::ZERO`;
`self`'s height `0`, its length `1`. The entry's key is then found at index `0` (`HitAt`), the value's
update next (`v`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.FormAddScaled
open ProverAsm.Bus.X64.LayoutOf.DyingNext (load_usize)
open ProverAsm.Bus.X64.LayoutTables.Clone (entries_mk blocks_mk)

set_option Elab.async false

@[expose] public section

/-- The ghosts at `v`: the new leaf (30), the key's index in it (49). -/
abbrev σer2 : List (Nat × Sym) := [(30, .ptr 6 0), (49, .lit 0)]

/-- The leaf's ranges: `self` and the new leaf. -/
abbrev limEr2 : List (Nat × Nat × Nat) := [(5, 0, 24), (6, 0, 544)]

sym_walk wEr2 := run code jt cuts er2.i er2.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The new root**: a leaf of one key, the clone with `E::ZERO`; the key found at index `0`. -/
theorem er2_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) er2 (PEr rt σ0 m0 f g tf tg true) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) v (PV rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .v g'' < μ .er2 g') st := by
  have hc : Std0 er2 = true := by decide +kernel
  obtain ⟨t, h, kk, kb, m, c, xs, hG, hcase⟩ := hA.p
  obtain ⟨-, -, σ, hW, hCl, hSp⟩ := hcase.resolve_left fun h => Bool.noConfusion h.2
  obtain ⟨h29, hcw, hxs, h8, h28a⟩ := hCl
  have hV := hG.2.2.2.1.1.1
  have hcap : m.length < 2 ^ 63 := Nat.lt_of_le_of_lt hV.2.2.2.1 hV.2.2.2.2.1
  have hnb : NewBlk σ0 m0 σ st.data (g' 39) 544 := hSp _ List.mem_cons_self
  have hnw : NoWrap (g' 39) 544 := hnb.2.1
  have hpw : ((g' 39, 544) :: xs).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := hW.2.2.2.2.2.2.1
  -- the clone's buffer: a spare block, or the dangling `8`
  have hxm : ∀ i, i < m.length → (g' 28, 8 * m.length) ∈ xs := fun i hi => by
    rw [hxs]; simp [Buf.block, show m.length ≠ 0 by omega]
  have hp0 : g' 28 ≠ 0 := by
    rcases Nat.eq_zero_or_pos m.length with h0 | hpos
    · rw [h8 (List.eq_nil_of_length_eq_zero h0)]; decide
    · obtain ⟨r, hr⟩ := swapLive_spare hW.2.2.2.2.1
      exact (hW.1.1.2.1.2.2 _ (hr.mem_iff.mpr (List.mem_append_left _
        (List.mem_cons_of_mem _ (hxm 0 hpos))))).2.2.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wEr2 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _
      ⟨gOf σer2 (er2.envAt k g' st.data), ?_, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩, trivial⟩
  have hw : writesWithin wEr2.S0 limEr2 = true := by decide +kernel
  have hs := hm.sameOutside_within hA.wf hw
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hb5 : (er2.envAt k g' st.data).regions[5]? = some (reg m0 .rdi, 24) := self_region hA hc
  have hb6 : (er2.envAt k g' st.data).regions[6]? = some (g' 39, 544) := rfl
  -- what the leaf writes: `self` and the new leaf
  have hR : ∀ p, InLim (er2.envAt k g' st.data) limEr2 p → InRange (reg m0 .rdi) 24 p ∨ InRange (g' 39) 544 p := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> dsimp only at hb h1 h2
    · rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨i, hi, rfl⟩ := addr_of_range (by omega) h2
      exact .inl (Clone.inRange_add hi)
    · rw [hb6, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨i, hi, rfl⟩ := addr_of_range (by omega) h2
      exact .inr (Clone.inRange_add hi)
  have hRw : ∀ p, InLim (er2.envAt k g' st.data) limEr2 p →
      InRange (reg m0 .rdi) 24 p ∨ InRegions (formBlocks none ++ ((g' 39, 544) :: xs)) p := fun p hp =>
    (hR p hp).imp_right fun h => ⟨(g' 39, 544), List.mem_append_right _ List.mem_cons_self, h⟩
  -- a word the leaf wrote
  have hu : ∀ r b n o (s : Sym) w, (er2.envAt k g' st.data).regions[r]? = some (b, n) → o + 8 ≤ n →
      wrote wEr2.S0 r o s = true → (s.eval (er2.envAt k g' st.data)).toNat = w →
      UsizeAt st'.data.dmem (off b o) w := fun r b n o s w hb ho hwr he =>
    he ▸ usize_leaf hm hb ho (wrote_spec hwr)
  have hz : ∀ o, o + 8 ≤ 544 → wrote wEr2.S0 6 o (.lit 0) = true → UsizeAt st'.data.dmem (off (g' 39) o) 0 :=
    fun o ho hwr => hu 6 _ 544 o _ 0 hb6 ho hwr rfl
  have hbase6 : (er2.envAt k g' st.data).base 6 = g' 39 := Env.base_eq hb6
  have hptr : ((Sym.ptr 6 0).eval (er2.envAt k g' st.data)).toNat = (g' 39).toNat := by
    show ((er2.envAt k g' st.data).base 6 + BitVec.ofInt 64 0).toNat = _
    rw [hbase6, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  -- the leaf in memory
  have hkey : UsizesAt st'.data.dmem (off (g' 39) 8) ⟨m.length, g' 28⟩ m := by
    refine ⟨⟨hu 6 _ 544 8 (.var 29) _ hb6 (by omega) (by decide +kernel) h29, ?_, ?_, Nat.le_refl _, hcap, hp0,
      h28a⟩, fun i hi => ?_⟩
    · rw [off_add]; exact hu 6 _ 544 16 (.var 28) _ hb6 (by omega) (by decide +kernel) rfl
    · rw [off_add]; exact hu 6 _ 544 24 (.var 29) _ hb6 (by omega) (by decide +kernel) h29
    · -- the clone's words: off the leaf's writes
      have hx := hxm i hi
      refine Clone.usizeAt_congr hs (hcw i hi) fun u hu8 hl => ?_
      have hin : InRegions (formBlocks none ++ ((g' 39, 544) :: xs)) (off (g' 28) (8 * i) + BitVec.ofNat 64 u) :=
        ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ hx), by
          rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact Clone.inRange_add (by omega)⟩
      rcases hR _ hl with h1 | h1
      · exact world_not_self hpre hS hW hin h1
      · have hap := (List.pairwise_cons.mp hpw).1 _ hx
        have hnx := world_nowrap hpre hW (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at h1
        exact not_inRange_of_apart hnx hnw (apart_symm hap) (by dsimp only; omega) h1
  have hval : EsAt st'.data.dmem (off (g' 39) 272) [0] := by
    refine esAt_of_limbs (by unfold NoWrap at hnw ⊢; rw [off, toNat_add_ofNat _ _ (by omega)]; omega) fun j => ?_
    have hw0 : ∀ i < 3, wrote wEr2.S0 6 (272 + 8 * i) (.lit 0) = true := by decide +kernel
    have hj0 : ((0 : E).limb j).lane.toNat = 0 := by
      match j with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
    rw [hj0, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hz (272 + 8 * j.val) (by omega) (hw0 j.val j.isLt)
  have hn : NodeAt st'.data.dmem 0 none (.mk (g' 39) [(⟨m.length, g' 28⟩, m, 0)] []) := by
    have hw2 : ((List.range 2).all fun t => findWrite 6 (538 + t) wEr2.S0.mem == some (Sym.lit 1, t)) = true := by
      decide +kernel
    have hw2' : ∀ t < 2, findWrite 6 (538 + t) wEr2.S0.mem = some (Sym.lit 1, t) := fun t ht => by
      simpa using List.all_eq_true.mp hw2 t (List.mem_range.mpr ht)
    refine nodeAt_leaf_of (by simp) (ProverAsm.Runtime.wordAt_of_digits (v := 1) (by decide) fun t ht =>
      (bytes_at hm hb6 (by omega) hw2' t ht).trans (by interval_cases t <;> rfl)) ?_ fun j hj => ?_
    · have := hz 0 (by omega) (by decide +kernel)
      rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      exact this
    · obtain rfl : j = 0 := by simpa using hj
      exact ⟨hkey, hval⟩
  -- `self`: the new root, height `0`, length `1`
  obtain ⟨-, u16, hf0⟩ := hW.2.2.1
  have h16 : (er2.envAt k g' st.data).load 5 16 8 = BitVec.ofNat 64 0 :=
    load_usize (by rw [Env.base_eq hb5]; exact u16)
  have hfa : FormAt st'.data.dmem (reg m0 .rdi) ⟨[(m, 0)]⟩ (some (.mk (g' 39) [(⟨m.length, g' 28⟩, m, 0)] [])) := by
    refine ⟨0, ?_, hu 5 _ 24 8 (.lit 0) 0 hb5 (by omega) (by decide +kernel) rfl,
      hu 5 _ 24 16 (.bin .add .W64 (.load 5 16 8) (.lit 1)) 1 hb5 (by omega) (by decide +kernel) ?_, hn,
      by rw [entries_mk]; rfl⟩
    · have := hu 5 _ 24 0 _ _ hb5 (by omega) (by decide +kernel) hptr
      rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      exact this
    · show (BinOp.apply .add .W64 ((er2.envAt k g' st.data).load 5 16 8) (BitVec.ofNat 64 1)).toNat = 1
      rw [h16]; rfl
  have hbl : formBlocks (some (.mk (g' 39) [(⟨m.length, g' 28⟩, m, 0)] [])) ++ [] =
      formBlocks none ++ ((g' 39, 544) :: xs) := by
    rw [hxs]; simp [formBlocks, blocks_mk, Node.size]
  have hW' : World rt σ0 m0 tf σ ⟨[(m, 0)]⟩ (some (.mk (g' 39) [(⟨m.length, g' 28⟩, m, 0)] [])) [] st'.data := by
    -- `self`'s height word `0`, written
    have hHk : HeightsAt st'.data.dmem (reg m0 .rdi) 1 0 := ?_
    refine ⟨hW.1.frame hs hk (holeKept_of_match hm hA.wf rfl)
        (fun p hp => (world_byte hpre hS hA.kept hW (hRw p hp)).2.1)
        (fun l hl i hi hp => world_not_got hpre hW (hRw _ hp) hl hi rfl),
      by rw [df_leaf hm]; exact hW.2.1, hfa, List.pairwise_singleton _ _, by rw [hbl]; exact hW.2.2.2.2.1,
      fun b hb => (hW.2.2.2.2.2.1 b (by rw [← hbl]; exact hb)).imp id fun h => h.kept hk,
      by rw [hbl]; exact hW.2.2.2.2.2.2.1, fun _ => .inl hHk, fun _ => .inl hHk,
      fun _ => occupied_some_mk.mpr ⟨fun h => absurd rfl h, fun _ h => absurd h List.not_mem_nil⟩⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨0, hu 5 _ 24 8 (.lit 0) 0 hb5 (by omega) (by decide +kernel) rfl, le_rfl⟩
  -- the ghosts
  have hg : ∀ j, j ≠ 30 → j ≠ 49 → gOf σer2 (er2.envAt k g' st.data) j = g' j := fun j h1 h2 => by
    rw [gOf, sv_of_not_mem _ (by simp; omega)]; rfl
  have g30 : gOf σer2 (er2.envAt k g' st.data) 30 = g' 39 := by
    show (er2.envAt k g' st.data).base 6 + BitVec.ofInt 64 0 = _
    rw [hbase6, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hG' : Got m0 g tg t h kk kb m c (gOf σer2 (er2.envAt k g' st.data)) := by
    obtain ⟨hO, hkk, hgk, hus, hlim, hfr, h22⟩ := hG
    refine ⟨hO, hkk, hgk, hus, ?_, ?_, ?_⟩
    · rw [hg 25 (by decide) (by decide), hg 26 (by decide) (by decide), hg 27 (by decide) (by decide)]
      exact hlim
    · rw [hg 23 (by decide) (by decide), hg 24 (by decide) (by decide)]; exact hfr
    · rw [hg 22 (by decide) (by decide)]; exact h22
  have g49 : gOf σer2 (er2.envAt k g' st.data) 49 = 0#64 := rfl
  have hHit : HitAt rt σ0 m0 f g tf tg t h kk c (.mk (g' 39) [(⟨m.length, g' 28⟩, m, 0)] []) []
      (.mk (g' 39) [(⟨m.length, g' 28⟩, m, 0)] []) (gOf σer2 (er2.envAt k g' st.data)) st'.data := by
    refine ⟨kb, m, σ, ⟨[(m, 0)]⟩, hG', hW', by rw [entries_mk]; rfl, rfl, g30, ⟨0, trivial, shape_of_nodeAt hn⟩, ?_⟩
    rw [g49]
    refine ⟨Nat.zero_lt_one, rfl, ?_⟩
    -- the value plus `c`: the entry `k` added into an empty form
    show (Node.mk (g' 39) [(⟨m.length, g' 28⟩, m, 0 + 1 * c)] []).entries = _
    rw [fk_succ f g hG.2.2.1, hf0, entries_mk]
    rfl
  have hP : PV rt σ0 m0 f g tf tg (gOf σer2 (er2.envAt k g' st.data)) st'.data := ⟨t, h, kk, c, _, [], _, hHit⟩
  have hok : edgeOk2 σer2 er2 v 6 wEr2.S0 limEr2 = true := by decide +kernel
  have hfr : Fresh2 m0 st'.data (Out 368 (xs0 m0 tf) σ0 S m0) v (gOf σer2 (er2.envAt k g' st.data)) 6 :=
    fresh2_none (Nat.le_of_eq rfl)
  have hal : ∀ q ∈ v.aliases, q.1.eval (v.envAt k (gOf σer2 (er2.envAt k g' st.data)) st'.data) =
      (v.envAt k (gOf σer2 (er2.envAt k g' st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 :=
    fun q hq => by cases hq
  have hbd : ∀ q ∈ v.bounds, (q.1.eval (v.envAt k (gOf σer2 (er2.envAt k g' st.data)) st'.data)).toNat < q.2 :=
    fun q hq => by cases hq
  have hpc' : st'.pc = Host.addrOf (k + v.i) := hpc
  have hm' : Match (er2.envAt k g' st.data) wEr2.S0 st'.data := hm
  -- the frame: `self` and the frame stay dirty, the new leaf the heap part
  have hcov : ∀ p, InLim (er2.envAt k g' st.data) (er2.dirty ++ limEr2) p ∨ Hp σ0 m0 g' p →
      InLim (v.envAt k (gOf σer2 (er2.envAt k g' st.data)) st'.data) v.dirty p ∨
        Hp σ0 m0 (gOf σer2 (er2.envAt k g' st.data)) p := by
    intro p hp
    rcases hp with ⟨q, hq, b, sz, hb, h1, h2⟩ | hp
    · have hall : ∀ q ∈ er2.dirty ++ limEr2, q ∈ [(0, 0, 368), (5, 0, 24)] ∨ q = (6, 0, 544) := by
        decide +kernel
      rcases hall q hq with hq' | rfl
      · exact .inl (covered_all (ex := []) (fun _ _ => rfl) (l := [(0, 0, 368), (5, 0, 24)]) (by decide +kernel)
          ⟨q, hq', b, sz, hb, h1, h2⟩)
      · dsimp only at hb h1 h2
        rw [hb6, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        obtain ⟨i, hi, rfl⟩ := addr_of_range (by omega) h2
        exact .inr (hnb.2.2 i hi).1
    · exact .inr hp
  exact At2.next (H' := Hp σ0 m0) hA hm' hpc' hok hfr hal hbd hcov hP

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
