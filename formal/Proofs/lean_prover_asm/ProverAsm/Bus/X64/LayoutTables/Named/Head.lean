module

public import ProverAsm.Bus.X64.LayoutTables.Named.Edge
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Named.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.TablesClosure1

/-!
# `named`: the loop's head

At name `i` (`lh_step`), the name's length: negative (`js`), `raw_vec::handle_error` (a stop entry); zero, the
empty string (capacity `0`, the dangling pointer `1`) in the slot, then name `i + 1` or the return; positive,
`lp` for its `malloc`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Named

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.LayoutTables.Term (Out Hp WriteOk df_leaf)
open ProverX64V3Clmul.Verifier.TablesClosure1

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {cs : List String}
  {ps : List (BitVec 64)} {m0 : MachineData}

sym_walk wH := run code jt cuts lh.i lh.S

/-- The edge from `lh` to `lp`: the name's length. -/
def σL : List (Nat × Sym) := [(24, .load 4 8 8)]

/-- **The loop's head at name `i`**: a negative length stops; an empty name fills its slot, then name `i + 1`
or the return; a positive length goes to `lp`. -/
theorem lh_step (hp : Placed code k) (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S) {i : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) lh (PH rt σ0 m0 cs i) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 cs m0 st' ∨
      (∃ g', At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) lh (PH rt σ0 m0 cs (i + 1)) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) lp (PP rt σ0 m0 cs ps i) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hdf, hpos, σ, names, hn, hB⟩ := hA.p
  have hg := base0 hA mk_nstd
  obtain ⟨-, -, ⟨hpl, hstr⟩, hrdx, -, h63, -⟩ := pre_parts hpre
  have hi := hpos.1
  have hip : i < ps.length := by omega
  have l8 : (lh.envAt k g st.data).load 4 8 8 = BitVec.ofNat 64 cs[i].utf8ByteSize :=
    (name_loads hpre hS hA hpos hip).2
  have hL := (hstr i hi hip).2.1.1
  have hz := fun {b : Bool} (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 4 8 8) (.load 4 8 8)) (.lit 0)).eval
      (lh.envAt k g st.data) = b) => zero_test (.load 4 8 8) h
  have hmsb := msb_test (env := lh.envAt k g st.data) (x := .load 4 8 8) l8 hL
  have hlast := last_test (env := lh.envAt k g st.data) (a := g 3) (b := g 23) (n := cs.length) (i := i)
    (by rw [show g 3 = reg m0 .rdx from hA.fixed.regs .rdx]; exact hrdx) hpos.2.1 (by omega) rfl rfl
  have hb5 : (lh.envAt k g st.data).regions[5]? = some (g 22, 24) := rfl
  have hzero : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 4 8 8) (.load 4 8 8)) (.lit 0)).eval
      (lh.envAt k g st.data) = b → (b = true ↔ cs[i].utf8ByteSize = 0) := fun h => by
    rw [hz h, show (Sym.load 4 8 8).eval (lh.envAt k g st.data) = _ from l8, ← BitVec.toNat_inj,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]
    rfl
  -- the empty name's slot
  have hempty : cs[i].utf8ByteSize = 0 → ∀ {Sy : SState} {st' : MachineState},
      Match (lh.envAt k g st.data) Sy st'.data → ∀ {lim : List (Nat × Nat × Nat)},
      writesWithin Sy lim = true → WriteOk 5 [1] lh lim = true → LimFR lim = true →
      wrote Sy 5 0 (.load 4 8 8) = true → wrote Sy 5 8 (.lit 1) = true → wrote Sy 5 16 (.load 4 8 8) = true →
      Made rt σ0 m0 cs σ st'.data (g 20) (names ++ [⟨cs[i].utf8ByteSize, 1⟩]) [] := by
    intro hL0 Sy st' hm lim hw hwk hl w0 w8 w16
    have e8 : ((Sym.load 4 8 8).eval (lh.envAt k g st.data)).toNat = cs[i].utf8ByteSize := by
      show ((lh.envAt k g st.data).load 4 8 8).toNat = _
      rw [l8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]
    have hs := slot_string (s := cs[i]) (p := 1) hm hb5 hpos e8 rfl e8 (wrote_spec w0) (wrote_spec w8)
      (wrote_spec w16) (by omega) (by decide) fun t ht => by
        rw [String.length_toList_toUTF8] at ht; omega
    exact push_made hpre hS hA hpos hB hn hm hw hwk hl hs (by simp [Buf.block, hL0])
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wH ⟨rfl, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, _, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (.inr (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)))
  · -- an empty name, not the last
    have hL0 := (hzero hc.2.1).mp rfl
    have hj1 : i + 1 < cs.length := by
      have := hc.1
      dsimp only at this
      rw [hlast] at this
      simp at this
      omega
    have hB' := hempty hL0 hm (lim := [(5, 0, 24)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact .done _ (.inr (.inl ⟨_, head_next hpre hS hA hpos hj1 hm hpc (lim := [(5, 0, 24)]) (by decide +kernel)
      (by decide +kernel) hB' (by simp [hn]) ((df_leaf hm).trans hdf)⟩))
  · -- an empty name, the last: the return
    have hL0 := (hzero hc.2.1).mp rfl
    have hj1 : i + 1 = cs.length := by
      have := hc.1
      dsimp only at this
      rw [hlast] at this
      simp at this
      omega
    have hB' := hempty hL0 hm (lim := [(1, 0, 24), (5, 0, 24)]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact .done _ (.inl (exit_leaf hpre hS hA hm hpc (lim := [(1, 0, 24), (5, 0, 24)]) (by decide +kernel)
      (by decide +kernel) hpos hB' (by simp [hn, hj1]) (wrote_spec (by decide +kernel))
      (wrote_spec (by decide +kernel)) (wrote_spec (by decide +kernel)) ((df_leaf hm).trans hdf)))
  · -- a positive length: `lp`
    have hL0 : cs[i].utf8ByteSize ≠ 0 := fun h => by
      have := (hzero hc.1).mpr h
      cases this
    have hL63 : cs[i].utf8ByteSize < 2 ^ 63 := by
      have := hc.2.1
      dsimp only at this
      rw [hmsb] at this
      simpa using this
    obtain ⟨hrt', hB', -⟩ := made_leaf hpre hS hA hpos hB hn hm (lim := []) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    refine .done _ (.inr (.inr ⟨_, hA.next (B := lp) hm hpc (σ := σL) (p := 6) (lim := []) (by decide +kernel)
      (fresh2_none (by decide)) mk_aliases (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨(df_leaf hm).trans hdf, hpos, σ, names, hn, hB'⟩, cs[i], ps[i], List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hip, ?_, by omega, hL63⟩⟩))
    show ((lh.envAt k g st.data).load 4 8 8).toNat = _
    rw [l8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]

end

end

end ProverAsm.Bus.X64.LayoutTables.Named
