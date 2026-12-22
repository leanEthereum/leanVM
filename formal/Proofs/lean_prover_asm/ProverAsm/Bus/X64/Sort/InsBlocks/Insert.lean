module

public import ProverAsm.Bus.X64.Sort.InsBlocks.Inner

/-!
# `insertion_sort_shift_left<&LeafBlock>`: the insert

`t_step`: `tmp` stored in the hole at `h`, the step done (`outer_next`): the return at the slice's end, else the next
step.
-/

namespace ProverAsm.Bus.X64.Sort.InsBlocks

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure03

set_option Elab.async false

@[expose] public section

sym_walk wT := run code (jumpTable code) cuts t.i t.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {ps : List Nat} {key : Nat → Nat}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **The insert**: `tmp` in the hole; the return at the slice's end, else the next step. -/
theorem t_step (hp : Placed code k) (hpre : Pre rt S σ ps key m0)
    (hA : At2 k m0 0 (Out S m0) (Hs m0 ps.length) t (PT rt σ ps key m0) g st) :
    Eventually (step1 Host.exe) (fun st' => DoneB rt S σ ps key m0 st' ∨
      ∃ g', At2 k m0 0 (Out S m0) (Hs m0 ps.length) h (PH rt σ ps key m0) g' st' ∧
        (g 19).toNat < (g' 19).toNat) st := by
  obtain ⟨⟨hdf, hinv, h18⟩, i, L, q, y, hO, hqi, hv, h22, h29, hlo, hhi⟩ := hA.p
  obtain ⟨hi1, hin, h19, h20, h21, hlen, hdrop, hperm, hsort⟩ := hO
  have hend := slice_end (sortPre hpre)
  have hlenH : (holeAt L q i y).length = ps.length := by rw [holeAt_length hqi (by omega), hlen]
  have hb1 : (t.envAt k g st.data).regions[1]? = some (reg m0 .rdi + BitVec.ofNat 64 (8 * q), 8) := by
    show some (g 29, 8) = _; rw [h29]
  have hset : (holeAt L q i y).set q (g 22).toNat = holeAt L q i (L.getD i 0) := by
    rw [holeAt_set hqi (by omega), h22]
  obtain ⟨hlen', hd1, hd2, hd3⟩ := outer_next (ps_lt hpre) hlen (by omega) hdrop hperm hsort hqi hlo hhi
  have hlim : ∀ a, InLim (t.envAt k g st.data) [(1, 0, 8)] a → InRange (reg m0 .rdi) (8 * ps.length) a :=
    fun a ⟨q', hq, b, sz, hb, h1, h2⟩ => by
      rw [List.mem_singleton] at hq
      subst hq
      rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
      rw [inRange_iff (by omega)]
      omega
  have hec := end_cond (env := t.envAt k g st.data) (i := i) h19 h18 (by omega) hin (by decide)
  have e19 : g 19 = reg m0 .rdi + BitVec.ofNat 64 (8 * i) := h19
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wT ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the return
    obtain ⟨hinv', hv'⟩ := leaf_store hpre hA hb1 (by rw [hlenH]; omega) hlenH hm (by decide +kernel) (v := 22)
      (by decide +kernel) hinv hv
    rw [hset] at hv'
    have hlast : i + 1 = ps.length := by
      have := hc.1; dsimp only at this; rw [hec] at this; simpa using this
    obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := [(1, 0, 8)]) (by decide +kernel)
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    rw [hlast] at hd2 hd3
    exact .done _ (.inl (.inl ⟨e1, e2, post_sorted hpre hA rfl rfl hlim e3 ((Coarsen.df_leaf hm).trans hdf) hk e4
      hinv' hv' hlen' hd2 hd3⟩))
  · -- the next step
    obtain ⟨hinv', hv'⟩ := leaf_store hpre hA hb1 (by rw [hlenH]; omega) hlenH hm (by decide +kernel) (v := 22)
      (by decide +kernel) hinv hv
    rw [hset] at hv'
    have hnext : i + 1 < ps.length := by
      have := hc.1; dsimp only at this; rw [hec] at this
      have : i + 1 ≠ ps.length := by simpa using this
      omega
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e19' : gOf σNext (t.envAt k g st.data) 19 = reg m0 .rdi + BitVec.ofNat 64 (8 * (i + 1)) := by
      show BinOp.apply .add .W64 (g 19) (BitVec.ofNat 64 8) = _
      rw [Coarsen.add64, e19, bump8, Nat.mul_succ]
    have e20' : gOf σNext (t.envAt k g st.data) 20 = reg m0 .rdi + BitVec.ofNat 64 (8 * i) := e19
    have e21' : gOf σNext (t.envAt k g st.data) 21 = BitVec.ofNat 64 (8 * (i + 1)) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 21) = _
      rw [Coarsen.add64, h21, ← BitVec.ofNat_add]
      congr 1; omega
    refine .done _ (.inr ⟨_, hA.next (B := h) hm hpc (σ := σNext) (p := 1) (lim := [(1, 0, 8)])
      (by decide +kernel)
      (fresh (sortPre hpre) (Nat.zero_le S) (areas_ok hpre) hk
        (show some (g 17, 8) = _ by rw [base17 hA]) rfl (fun r b n hr hb => ?_)
        (fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro => ?_))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := σNext) (ex := []) (B := InsBlocks.h) (r := 1)
        (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) hb1
        (Hb := Hs m0 ps.length (gOf σNext (t.envAt k g st.data)))
        (slice_blk hpre (by omega) _) h) .inr)
      ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i + 1, holeAt L q i (L.getD i 0),
        ⟨by omega, hnext, e19', by rw [e20', Nat.add_sub_cancel], e21', hlen', hd1, hd2, hd3⟩, hv'⟩, ?_⟩)
    · have hr3 := regions_lt (B := h.toCut) hb
      have : r = 1 := by simp [h] at hr3; omega
      subst this
      have hb' : (some (gOf σNext (t.envAt k g st.data) 20, 16) : Option (BitVec 64 × Nat)) = some (b, n) := hb
      rw [e20', Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, _, List.mem_cons_self, _, by omega, rfl⟩
    · have h1 := regions_lt (B := h.toCut) hb
      have h2 := regions_lt (B := h.toCut) hb2
      simp [h] at h1 h2
      omega
    · simp only [h, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show gOf σNext (t.envAt k g st.data) 20 = gOf σNext (t.envAt k g st.data) 20 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      · show gOf σNext (t.envAt k g st.data) 19 = gOf σNext (t.envAt k g st.data) 20 + BitVec.ofInt 64 8
        rw [e19', e20', show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, bump8, Nat.mul_succ]
    · rw [e19', e19, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega

end

end

end ProverAsm.Bus.X64.Sort.InsBlocks
