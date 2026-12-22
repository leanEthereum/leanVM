module

public import ProverAsm.Bus.X64.Sort.InsUU.Inner

/-!
# `insertion_sort_shift_left<(usize, usize)>`: the insert

`t_step`: `tmp` stored in the hole at `h`, the step done (`outer_next`): the return at the slice's end, else the next
step.
-/

namespace ProverAsm.Bus.X64.Sort.InsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverX64V3Clmul.Std.UsizeUsizeLt4

set_option Elab.async false

@[expose] public section

sym_walk wT := run code (jumpTable code) cuts t.i t.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List (Nat × Nat)} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The insert**: `tmp` in the hole; the return at the slice's end, else the next step. -/
theorem t_step (hp : Placed code k) (hpre : Pre rt S σ xs m0)
    (hA : At2 k m0 0 (Out S m0) (Hs m0 xs.length) t (PT rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (fun st' => DoneU rt S σ xs m0 st' ∨
      ∃ g', At2 k m0 0 (Out S m0) (Hs m0 xs.length) h (PH rt σ xs m0) g' st' ∧
        (g 20).toNat < (g' 20).toNat) st := by
  obtain ⟨⟨hdf, hinv, h18⟩, i, L, q, y, hO, hqi, hT, h26, hv, hlo, hhi⟩ := hA.p
  obtain ⟨hi1, hin, h20, h21, hlen, hdrop, hperm, hsort⟩ := hO
  have hend := slice_end hpre
  have hlenH : (holeAt L q i y).length = xs.length := by rw [holeAt_length hqi (by omega), hlen]
  have hb1 : (t.envAt k g st.data).regions[1]? = some (reg m0 .rdi + BitVec.ofNat 64 (16 * q), 16) := by
    show some (g 26, 16) = _; rw [h26]
  have hLi : (L.getD i default).1 < 2 ^ 64 ∧ (L.getD i default).2 < 2 ^ 64 := by
    rw [← hT.1, ← hT.2]; exact ⟨(g 22).isLt, (g 23).isLt⟩
  have hstore : ∀ (st' : MachineState) (Sy : SState), Match (t.envAt k g st.data) Sy st'.data →
      writesWithin Sy [(1, 0, 0 + 16)] = true →
      (∀ t < 8, findWrite 1 (0 + t) Sy.mem = some (.var 22, t)) →
      (∀ t < 8, findWrite 1 (0 + 8 + t) Sy.mem = some (.var 23, t)) →
      rt.Inv σ st'.data.dmem ∧
        ElemsAt PairAt 16 st'.data.dmem (reg m0 .rdi) (holeAt L q i (L.getD i default)) := by
    intro st' Sy hm hw hw1 hw2
    obtain ⟨hinv', hv'⟩ := pair_store (q := q) hpre hA hb1 (by omega) le_rfl (by rw [hlenH]; omega) hlenH hm hw
      hw1 hw2 hinv hv
    simp only [Sym.eval, Coarsen.envAt_vars] at hv'
    rw [hT.1, hT.2, Prod.mk.eta, holeAt_set hqi (by omega)] at hv'
    exact ⟨hinv', hv'⟩
  obtain ⟨hlen', hd1, hd2, hd3⟩ := outer_next hlen (by omega) hdrop hperm hsort hqi hlo hhi
  have hlim : ∀ a, InLim (t.envAt k g st.data) [(1, 0, 16)] a → InRange (reg m0 .rdi) (16 * xs.length) a :=
    fun a ⟨q', hq, b, sz, hb, h1, h2⟩ => by
      rw [List.mem_singleton] at hq
      subst hq
      rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
      rw [inRange_iff (by omega)]
      omega
  have hec := end_cond (env := t.envAt k g st.data) (a := 20) (e := 18) (i := i) h20 h18 (by omega) hin (by decide)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wT ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the return
    obtain ⟨hinv', hv'⟩ := hstore st' _ hm (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hlast : i + 1 = xs.length := by
      have := hc.1; dsimp only at this; rw [hec] at this; simpa using this
    obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := [(1, 0, 16)]) (by decide +kernel)
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    rw [hlast] at hd2 hd3
    exact .done _ (.inl (.inl ⟨e1, e2, post_sorted hpre hA rfl rfl hlim e3 ((Coarsen.df_leaf hm).trans hdf) hk e4
      hinv' hv' hlen' hd2 hd3⟩))
  · -- the next step
    obtain ⟨hinv', hv'⟩ := hstore st' _ hm (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hnext : i + 1 < xs.length := by
      have := hc.1; dsimp only at this; rw [hec] at this
      have : i + 1 ≠ xs.length := by simpa using this
      omega
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e19' : gOf σNext (t.envAt k g st.data) 19 = reg m0 .rdi + BitVec.ofNat 64 (16 * i) := h20
    have e20' : gOf σNext (t.envAt k g st.data) 20 = reg m0 .rdi + BitVec.ofNat 64 (16 * (i + 1)) := by
      show BinOp.apply .add .W64 (g 20) (BitVec.ofNat 64 16) = _
      rw [Coarsen.add64, h20, addr_add, Nat.mul_succ]
    have e21' : gOf σNext (t.envAt k g st.data) 21 = BitVec.ofNat 64 (16 * (i + 1)) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 21) = _
      rw [Coarsen.add64, h21, ← BitVec.ofNat_add]
      congr 1; omega
    refine .done _ (.inr ⟨_, hA.next (B := h) hm hpc (σ := σNext) (p := 1) (lim := [(1, 0, 16)])
      (by decide +kernel)
      (fresh hpre (Nat.zero_le S) (areas_ok hpre) hk
        (show some (g 17, 8) = _ by rw [base17 hA]) rfl (fun r b n hr hb => ?_)
        (fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro => ?_))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := σNext) (ex := []) (B := InsUU.h) (r := 1)
        (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) hb1
        (Hb := Hs m0 xs.length (gOf σNext (t.envAt k g st.data)))
        (slice_heap hpre (by omega) _) h) .inr)
      ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i + 1, holeAt L q i (L.getD i default),
        ⟨by omega, hnext, e20', e21', hlen', hd1, hd2, hd3⟩, by rw [e19', Nat.add_sub_cancel], hv'⟩, ?_⟩)
    · have hr3 := regions_lt (B := h.toCut) hb
      have : r = 1 := by simp [h] at hr3; omega
      subst this
      have hb' : (some (gOf σNext (t.envAt k g st.data) 19, 32) : Option (BitVec 64 × Nat)) = some (b, n) := hb
      rw [e19', Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, _, List.mem_cons_self, _, by omega, rfl⟩
    · have h1 := regions_lt (B := h.toCut) hb
      have h2 := regions_lt (B := h.toCut) hb2
      simp [h] at h1 h2
      omega
    · simp only [h, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show gOf σNext (t.envAt k g st.data) 19 = gOf σNext (t.envAt k g st.data) 19 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      · show gOf σNext (t.envAt k g st.data) 20 = gOf σNext (t.envAt k g st.data) 19 + BitVec.ofInt 64 16
        rw [e19', e20', show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, addr_add, Nat.mul_succ]
    · rw [e20', h20, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega

end

end

end ProverAsm.Bus.X64.Sort.InsUU
