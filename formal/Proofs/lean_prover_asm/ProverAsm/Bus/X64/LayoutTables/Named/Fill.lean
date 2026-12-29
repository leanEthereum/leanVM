module

public import ProverAsm.Bus.X64.LayoutTables.Named.Copy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Named.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.TablesClosure1

/-!
# `named`: a copied name's slot

After `memcpy` (`lc_step`): the slot gets the copy's capacity, block and length, then the next name or the return.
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

/-- **A spare block across a leaf** that writes the frame, the result and the slot. -/
theorem spare_leaf (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S) {i : Nat} {regs : List (Reg64 × Sym)}
    {words : List Write} {ret : Nat} {g : Nat → BitVec 64} {P : (Nat → BitVec 64) → MachineData → Prop}
    {st : MachineState} (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) (mk i regs words ret) P g st (rtRel σ0.own))
        {j : Nat}
    (hpos : Pos m0 cs j g) {σ : RtState} {names : List Buf} {xs : List (BitVec 64 × Nat)}
    (hB : Made rt σ0 m0 cs σ st.data (g 20) names xs) {x : BitVec 64 × Nat} (hx : x ∈ xs) (hx0 : 0 < x.2)
    {Sy : SState} {st' : MachineState} (hm : Match ((mk i regs words ret).envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : LimFR lim = true) :
    ∀ t < x.2, st'.data.dmem.get? (x.1 + BitVec.ofNat 64 t) = st.data.dmem.get? (x.1 + BitVec.ofNat 64 t) := by
  have hg := base0 hA mk_nstd
  have hnx := (made_live hB (List.mem_append_left _ hx)).2
  intro t ht
  refine (hm.sameOutside_within hA.wf hw) _ fun hq => ?_
  rcases lim_data hpre hS hg hl hq with ⟨hm0, ho⟩ | ⟨u, hu, he⟩
  · rcases (hnx.2.2 t ht).1 with h | h
    · exact ho h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm0; cases hm0
  · have hap := spare_apart (k := k) (D := st.data) hpre hS hg hpos hB hx hx0
      (i := i) (regs := regs) (words := words) (ret := ret) (r := 5)
      (by show ((mk i regs words ret).regions g)[5]? = _; rw [mk_regions]; rfl)
    exact not_apart_of (inRange_add ht) (he ▸ inRange_add hu) hnx.2.1
      (hA.wf.noWrap 5 _ _ (by show ((mk i regs words ret).regions g)[5]? = _; rw [mk_regions]; rfl)) hap

sym_walk wC := run code jt cuts lc.i lc.S

/-- **After `memcpy`**: the copy in the slot, then the next name or the return. -/
theorem lc_step (hp : Placed code k) (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S) {i : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) lc (PC rt σ0 m0 cs ps i) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 cs m0 st' ∨
      ∃ g', At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) lh (PH rt σ0 m0 cs (i + 1)) g' st' (rtRel σ0.own)) st := by
  obtain ⟨⟨s, q, hs, hq, h24, hL0, hL63⟩, h0, ⟨hdf, hpos, σ, names, hn, hB⟩, hby⟩ := hA.p
  have hi := hpos.1
  have hsi : cs[i] = s := (List.getElem?_eq_some_iff.mp hs).2
  have hrdx := (pre_parts hpre).2.2.2.1
  have hlast := last_test (env := lc.envAt k g st.data) (a := g 3) (b := g 23) (n := cs.length) (i := i)
    (by rw [show g 3 = reg m0 .rdx from hA.fixed.regs .rdx]; exact hrdx) hpos.2.1 (by omega) rfl rfl
  have hb5 : (lc.envAt k g st.data).regions[5]? = some (g 22, 24) := rfl
  have hxin : (g 25, (g 24).toNat) ∈ [(g 25, (g 24).toNat)] := List.mem_singleton_self _
  have hxs : [(g 25, (g 24).toNat)].Perm ((⟨s.utf8ByteSize, g 25⟩ : Buf).block 1) := by
    simp [Buf.block, h24, show s.utf8ByteSize ≠ 0 by omega]
  -- the slot filled
  have hfill : ∀ {Sy : SState} {st' : MachineState}, Match (lc.envAt k g st.data) Sy st'.data →
      ∀ {lim : List (Nat × Nat × Nat)}, writesWithin Sy lim = true → WriteOk 5 [1] lc lim = true →
      LimFR lim = true → wrote Sy 5 0 (.var 24) = true → wrote Sy 5 8 (.var 25) = true →
      wrote Sy 5 16 (.var 24) = true →
      Made rt σ0 m0 cs σ st'.data (g 20) (names ++ [⟨s.utf8ByteSize, g 25⟩]) [] := by
    intro Sy st' hm lim hw hwk hl w0 w8 w16
    have hby' : BytesAt st'.data.dmem (g 25) s.toUTF8.toList := fun t ht => by
      rw [spare_leaf hpre hS hA hpos hB hxin (by rw [h24]; omega) hm hw hl t (by
        rw [h24]; rw [String.length_toList_toUTF8] at ht; exact ht)]
      exact hby s hs t ht
    have hstr := slot_string (s := s) (p := g 25) (cap := .var 24) (ptr := .var 25) (len := .var 24) hm hb5 hpos
      h24 rfl h24 (wrote_spec w0) (wrote_spec w8) (wrote_spec w16) hL63 h0 hby'
    exact push_made hpre hS hA hpos hB hn hm hw hwk hl (by rw [hsi]; exact hstr) hxs
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wC ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hj1 : i + 1 < cs.length := by
      have := hc.1
      dsimp only at this
      rw [hlast] at this
      simp at this
      omega
    have hB' := hfill hm (lim := [(5, 0, 24)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact .done _ (.inr ⟨_, head_next hpre hS hA hpos hj1 hm hpc (lim := [(5, 0, 24)]) (by decide +kernel)
      (by decide +kernel) hB' (by simp [hn]) ((df_leaf hm).trans hdf)⟩)
  · have hj1 : i + 1 = cs.length := by
      have := hc.1
      dsimp only at this
      rw [hlast] at this
      simp at this
      omega
    have hB' := hfill hm (lim := [(1, 0, 24), (5, 0, 24)]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact .done _ (.inl (exit_leaf hpre hS hA hm hpc (lim := [(1, 0, 24), (5, 0, 24)]) (by decide +kernel)
      (by decide +kernel) hpos hB' (by simp [hn, hj1]) (wrote_spec (by decide +kernel))
      (wrote_spec (by decide +kernel)) (wrote_spec (by decide +kernel)) ((df_leaf hm).trans hdf)))

end

end

end ProverAsm.Bus.X64.LayoutTables.Named
