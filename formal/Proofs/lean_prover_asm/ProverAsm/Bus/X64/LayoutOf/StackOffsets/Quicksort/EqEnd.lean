module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.EqF

/-!
# `quicksort`'s equal partition: the single-word loop's store and the pivot's turn

`f2_step`: the single-word loop's store, then the loop again (`f0`), the pivot's turn (`ep`) or, at
`cur`'s end, the left part's copy (`cp2`). `ep_step`: the pivot to the left part, then the scan past
it (`e0` or `f0`) or, the pivot `cur`'s last word, the copy. As `q5_step` and `pv_step`; the pivot's
bounds checks and the turn again are refuted.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-- The pivot goes left: the left part past it is the left part up to it and the pivot. -/
theorem take_ep {sizes cur : List Nat} {pp : Nat} (h : pp < cur.length) :
    (cur.take (pp + 1)).filter (qE sizes cur pp) =
      (cur.take pp).filter (qE sizes cur pp) ++ [cur.getD pp 0] := by
  rw [take_succ_getD h, List.filter_append, List.filter_singleton]
  simp only [qE, leP_self, Bool.cond_true]

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-! ## The single-word loop's store -/

/-- **A leaf of the equal partition's single-word loop's store**: the word stored, `v` kept, the
parts after `i + 1` words; the left count after them. -/
theorem f2_store (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) f2
      (Pq rt σ S m0 f2 (PQ5W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t)) g st (rtRel σ.own))
    (hm : Match (f2.envAt k g st.data) Sy st'.data)
    (hww : writesWithin Sy [(0, 0, 128), (9, 0, 8)] = true) (hW : WritesW Sy 9 0 (.var 35)) :
    LF L ℓ m0 sizes xs A cur B e c g st'.data ∧
      Parts m0 (qE sizes cur pp) cur.length (cur.take (i + 1)) st'.data ∧
      (add64 (.var 32) (.un (.zext .W8) .W32 (.var 55))).eval (f2.envAt k g st.data) =
        BitVec.ofNat 64 ((cur.take (i + 1)).filter (qE sizes cur pp)).length := by
  obtain ⟨-, -, -, -, hP⟩ := hA.p
  obtain ⟨hlf, -, hpv, -, -, -, -, -, e32, -, hit, ht, hparts, -, e35, -, -, e55, e57⟩ := hP
  have htn : t ≤ cur.length := by have := hpv.1; rcases ht with h | ⟨h, -⟩ <;> omega
  have hperm := hlf.2.1.2.2.2.1
  set E := f2.envAt k g st.data with hE
  set q := qE sizes cur pp
  set x := cur.getD i 0
  have hwx := cur_word hpre hperm (getD_mem (show i < cur.length by omega))
  have hlr0 := List.length_eq_length_filter_add (l := cur.take i) q
  rw [List.length_take, Nat.min_eq_left (by omega)] at hlr0
  have hslot0 : slot q cur.length (cur.take i) x < cur.length := by
    unfold slot; split <;> omega
  obtain ⟨hlfs, hparts'⟩ := q_store hpre hS hA frameCut_f2 hm hww hW hlf hparts
    (by simp only [List.length_take]; omega) hslot0
    (show E.regions[9]? = some (_, 8) by rw [← e57]; rfl) e35 hwx.2
  have hT : cur.take (i + 1) = cur.take i ++ [x] := take_succ_getD (by omega)
  rw [← hT] at hparts'
  refine ⟨hlfs, hparts', ?_⟩
  rw [ev_add, ev_zext8 (E := E) (a := .var 55) (c := q x) e55, BitVec.add_comm,
    show (Sym.var 32).eval E = g 32 from rfl, e32, cnt_succ, ← hT]

/-- **The equal partition's single-word loop after its store**: the scan after `i + 1` words, at a
leaf of `f2` whose edge advances the scan's word and left count and keeps the loop's ghosts. -/
theorem f2_scan (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} {σ' : List (Nat × Sym)}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) f2
      (Pq rt σ S m0 f2 (PQ5W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t)) g st (rtRel σ.own))
    (hm : Match (f2.envAt k g st.data) Sy st'.data)
    (hww : writesWithin Sy [(0, 0, 128), (9, 0, 8)] = true) (hW : WritesW Sy 9 0 (.var 35))
    (h30 : sv σ' 30 = add64 (.lit 8) (.var 30))
    (h32 : sv σ' 32 = add64 (.var 32) (.un (.zext .W8) .W32 (.var 55)))
    (hfix : (lfJ ++ [28, 31, 34, 43, 44]).all (fun j => decide (sv σ' j = Sym.var j)) = true) :
    ScanW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (i + 1) t
      (gOf σ' (f2.envAt k g st.data)) st'.data := by
  obtain ⟨hlfs, hparts', hcnt⟩ := f2_store hS hpre hA hm hww hW
  obtain ⟨-, -, -, -, hP⟩ := hA.p
  obtain ⟨-, hℓ0, hpv, e28, e43, e44, e30, e31, -, e34, hit, ht, -⟩ := hP
  set E := f2.envAt k g st.data with hE
  set g' := gOf σ' E with hg'
  have f : ∀ j, j ∈ lfJ ++ [28, 31, 34, 43, 44] → g' j = g j := fix_of hfix
  have fl : ∀ j, j ∈ lfJ → g' j = g j := fun j hj => f j (List.mem_append_left _ hj)
  refine ⟨hlfs.ghosts fl, hℓ0, hpv.ghosts fl, by rw [f 28 (by decide)]; exact e28,
    by rw [f 43 (by decide)]; exact e43, by rw [f 44 (by decide)]; exact e44, ?_,
    by rw [f 31 (by decide)]; exact e31, by rw [hg', gOf_sv h32, hcnt],
    by rw [f 34 (by decide)]; exact e34, hit, ht.imp_right fun h => ⟨h.1, by omega⟩, hparts'⟩
  rw [hg', gOf_sv h30, ev_add, ← hg', f 22 (by decide), BitVec.add_comm]
  show g 30 + BitVec.ofNat 64 8 = _
  rw [e30, addr_add, Nat.mul_add]

/-- **The equal partition's single-word loop's store**, then the loop again (`f0`), the pivot's
turn (`ep`) or, at `cur`'s end, the left part's copy (`cp2`). -/
theorem f2_step (hp : Placed code k) (hS : 128 ≤ S) (hcpy : MemcpySpec (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) f2
      (Pq rt σ S m0 f2 (PQ5W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) f0
        (Pq rt σ S m0 f0 (PB0W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (i + 1) t)) g st (rtRel σ.own)) ∨
      (t = pp ∧ ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ep
        (Pq rt σ S m0 ep (PEP L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) cp2
        (Pq rt σ S m0 cp2 (PCP2 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) ∨ Stp st) st := by
  obtain ⟨-, -, hreg, -, hP⟩ := hA.p
  obtain ⟨hlf, hℓ0, hpv, e28, e43, e44, e30, e31, -, e34, hit, ht, -, e33, -⟩ := _root_.id hP
  have htn : t ≤ cur.length := by have := hpv.1; rcases ht with h | ⟨h, -⟩ <;> omega
  obtain ⟨-, ⟨-, e23, -⟩, -⟩ := _root_.id hlf
  set E := f2.envAt k g st.data with hE
  have h22 : (g 22).toNat + 8 * cur.length < 2 ^ 64 := (pe_of hpre hA hlf hpv).1
  have hn64 : cur.length < 2 ^ 64 := by omega
  have v1 : nxt1.eval E = g 22 + BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [nxt1, ev_add]
    show BitVec.ofNat 64 8 + g 30 = _
    rw [e30, BitVec.add_comm, addr_add, Nat.mul_add]
  have c1 : (SBool.cmp .ult .W64 nxt1 (.var 33)).eval E = decide (i + 1 < t) := by
    rw [ev_ult, v1, show (Sym.var 33).eval E = g 33 from rfl, e33, ult_v (by omega) (by omega)]
    simp only [decide_eq_decide]; omega
  have c3 : (SBool.cmp .eq .W64 (.var 34) (.var 23)).eval E = decide (t = cur.length) := by
    rw [ev_eq64, show (Sym.var 34).eval E = g 34 from rfl, show (Sym.var 23).eval E = g 23 from rfl,
      e34, e23]
    simp only [decide_eq_decide]
    exact ⟨fun h => by
      have := congrArg BitVec.toNat h
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt hn64] at this, fun h => by rw [h]⟩
  have hwr := wrF2
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wF2 ⟨rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    trivial⟩
  · -- `cur`'s end: the left part's copy (`cp2`)
    have h3 : (SBool.cmp .eq .W64 (.var 34) (.var 23)).eval E = true := hc.1
    have h2 : (!(SBool.cmp .ult .W64 nxt1 (.var 33)).eval E) = true := hc.2.1
    rw [c3] at h3
    rw [c1] at h2
    have htn' := of_decide_eq_true h3
    have hge : ¬i + 1 < t := by simpa using h2
    obtain ⟨hlfs, hparts', hcnt⟩ := f2_store hS hpre hA hm hwr.1 hwr.2.2.2.1
    rw [show i + 1 = cur.length by omega, List.take_length] at hparts' hcnt
    have hcl : ∀ r ∈ f2.born, ∃ n, (r, 0, n) ∈
        [((5 : Nat), (0 : Nat), (8 : Nat)), (6, 0, 8), (9, 0, 8)] ∧ Cfg.sizeAt f2.toCut r ≤ n := by
      intro r hr
      rw [show f2.born = [5, 6, 9] from rfl] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact ⟨8, by decide, by decide⟩
    refine Eventually.mono (to_cp hpre hS hcpy hA frameCut_f2 frameCut_cp2 rfl rfl rfl (by decide)
      (by decide) rfl rfl hm hpc okF2Cp2 hcl (by decide) argsF2Cp2 hlfs hℓ0 hpv e28 e43 e44 hparts'
      (by decide)
      (by rw [gOf_sv (σ' := σF2Cp2) (j := 32) (s := add64 (.var 32) (.un (.zext .W8) .W32 (.var 55)))
        rfl, hcnt])
      (by rw [ev_mul8, hcnt, ofNat_mul8']) fun _ _ h => h) fun st2 h =>
      h.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr h))
  · -- the pivot next: its turn (`ep`)
    have h3 : (SBool.cmp .eq .W64 (.var 34) (.var 23)).eval E = false := hc.1
    have h2 : (!(SBool.cmp .ult .W64 nxt1 (.var 33)).eval E) = true := hc.2.1
    rw [c3] at h3
    rw [c1] at h2
    have htn' : t ≠ cur.length := of_decide_eq_false h3
    have hge : ¬i + 1 < t := by simpa using h2
    have hpt : pp = t := (ht.resolve_right fun h => htn' h.1).symm
    subst hpt
    have hk' := keeps_leaf hpre hS hA frameCut_f2 hreg.bornVS hm (ww_of_edgeOkF okF2Ep).1
    have hsc := f2_scan (σ' := σF2Ep) hS hpre hA hm hwr.2.1 hwr.2.2.2.2.1 rfl rfl (by decide)
    rw [show i + 1 = pp by omega] at hsc
    obtain ⟨-, -, hcnt⟩ := f2_store hS hpre hA hm hwr.2.1 hwr.2.2.2.2.1
    rw [show i + 1 = pp by omega] at hcnt
    refine .done _ (.inr (.inl ⟨rfl, _, to_ep hpre hS hA frameCut_f2 hm hpc okF2Ep hk' ⟨hsc, ?_⟩⟩))
    rw [gOf_sv (σ' := σF2Ep) (j := 57) (s := add64 (.var 3)
        (.bin .mul .W64 (add64 (.var 32) (.un (.zext .W8) .W32 (.var 55))) (.lit 8))) rfl,
      ev_add, ev_mulLit (a := add64 (.var 32) (.un (.zext .W8) .W32 (.var 55))) hcnt,
      show (Sym.var 3).eval E = reg m0 .rdx from hA.fixed.regs .rdx, Nat.mul_comm]
  · -- a word left before the scan's end: the loop again (`f0`)
    have h1 : (!(SBool.cmp .ult .W64 nxt1 (.var 33)).eval E) = false := hc.1
    rw [c1] at h1
    have hlt : i + 1 < t := by simpa using h1
    have hk' := keeps_leaf hpre hS hA frameCut_f2 hreg.bornVS hm (ww_of_edgeOkF okF2F0).1
    have f : ∀ j, j ∈ [22, 33] → gOf σF2F0 E j = g j := fix_of (by decide)
    exact .done _ (.inl ⟨_, to_f0 hpre hS hA frameCut_f2 hm hpc okF2F0 hk'
      ⟨f2_scan (σ' := σF2F0) hS hpre hA hm hwr.2.2.1 hwr.2.2.2.2.2 rfl rfl (by decide),
        by rw [f 33 (by decide), f 22 (by decide)]; exact e33, hlt⟩⟩)

/-! ## The pivot's turn -/

/-- **A leaf of the equal partition's pivot's turn**: the pivot stored at its slot after the left
part, `v` kept, the parts after `pp + 1` words. -/
theorem ep_store (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) ep
      (Pq rt σ S m0 ep (PEP L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own))
    (hm : Match (ep.envAt k g st.data) Sy st'.data)
    (hww : writesWithin Sy [(0, 0, 128), (6, 0, 8)] = true) (hW : WritesW Sy 6 0 (.load 5 0 8)) :
    LF L ℓ m0 sizes xs A cur B e c g st'.data ∧
      Parts m0 (qE sizes cur pp) cur.length (cur.take (pp + 1)) st'.data := by
  obtain ⟨-, -, -, -, hP⟩ := hA.p
  obtain ⟨⟨hlf, -, hpv, -, -, -, -, -, -, -, -, -, hparts⟩, e57⟩ := hP
  obtain ⟨-, ⟨e22, -, hv, hperm, -⟩, -⟩ := _root_.id hlf
  have hpp := hpv.1
  set E := ep.envAt k g st.data with hE
  set q := qE sizes cur pp
  set x := cur.getD pp 0
  have hvc : UsizesAt st.data.dmem (g 22) cur := by
    rw [e22]; exact (UsizesAt.split (UsizesAt.split hv).1).2
  have hwx := cur_word hpre hperm (getD_mem hpp)
  have hlr0 := List.length_eq_length_filter_add (l := cur.take pp) q
  rw [List.length_take, Nat.min_eq_left hpp.le] at hlr0
  have hqx : q x = true := leP_self _
  have hslot : slot q cur.length (cur.take pp) x = ((cur.take pp).filter q).length := by
    simp only [slot, hqx, ↓reduceIte]
  obtain ⟨hlfs, hparts'⟩ := q_store hpre hS hA frameCut_ep hm hww hW hlf hparts
    (by simp only [List.length_take]; omega) (by rw [hslot]; omega)
    (show E.regions[6]? = some (_, 8) by rw [hslot, ← e57]; rfl)
    (Sort4.load_elem (show E.regions[5]? = some (g 22 + BitVec.ofNat 64 (8 * pp), 8) by
      rw [← hpv.2]; rfl) hvc hpp) hwx.2
  exact ⟨hlfs, by rwa [← take_succ_getD hpp] at hparts'⟩

/-- **The scan past the equal partition's pivot**: the scan after `pp + 1` words to `cur`'s end, at
a leaf of `ep` whose edge advances the scan's word and left count, lowers RCX a word, sets the end to
`n` and reads the pivot's word again. -/
theorem ep_scan (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    {σ' : List (Nat × Sym)}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) ep
      (Pq rt σ S m0 ep (PEP L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own))
    (hm : Match (ep.envAt k g st.data) Sy st'.data)
    (hww : writesWithin Sy [(0, 0, 128), (6, 0, 8)] = true) (hW : WritesW Sy 6 0 (.load 5 0 8))
    (h30 : sv σ' 30 = add64 (.lit 8) (.var 30))
    (h31 : sv σ' 31 = add64 (.lit 18446744073709551608) (.var 31))
    (h32 : sv σ' 32 = add64 (.var 32) (.lit 1)) (h34 : sv σ' 34 = .var 23)
    (h28 : sv σ' 28 = .load 5 0 8) (h43 : sv σ' 43 = .load 4 0 8) (h44 : sv σ' 44 = .load 4 8 8)
    (hfix : lfJ.all (fun j => decide (sv σ' j = Sym.var j)) = true) :
    ScanW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (pp + 1) cur.length
      (gOf σ' (ep.envAt k g st.data)) st'.data := by
  obtain ⟨hlfs, hparts'⟩ := ep_store hS hpre hA hm hww hW
  obtain ⟨-, -, -, -, hP⟩ := hA.p
  obtain ⟨⟨hlf, hℓ0, hpv, -, -, -, e30, e31, e32, -, -, -, -⟩, -⟩ := hP
  obtain ⟨hclo, ⟨e22, e23, hv, -⟩, -⟩ := _root_.id hlf
  have hkeep := keeps_at hpre hS hA frameCut_ep
  have hpp := hpv.1
  set E := ep.envAt k g st.data with hE
  set g' := gOf σ' E with hg'
  have hvc : UsizesAt st.data.dmem (g 22) cur := by
    rw [e22]; exact (UsizesAt.split (UsizesAt.split hv).1).2
  have L5 : E.load 5 0 8 = BitVec.ofNat 64 (cur.getD pp 0) :=
    Sort4.load_elem (show E.regions[5]? = some (g 22 + BitVec.ofNat 64 (8 * pp), 8) by
      rw [← hpv.2]; rfl) hvc hpp
  have fl : ∀ j, j ∈ lfJ → g' j = g j := fix_of hfix
  have hlq := List.length_filter_le (qE sizes cur pp) (cur.take pp)
  rw [List.length_take, Nat.min_eq_left hpp.le] at hlq
  refine ⟨hlfs.ghosts fl, hℓ0, hpv.ghosts fl, (gOf_sv h28).trans L5,
    (gOf_sv h43).trans (load_sp hpre rfl hclo.2.2.2.1 hkeep),
    (gOf_sv h44).trans (load_slen hpre rfl hclo.2.2.2.1 hkeep), ?_, ?_, ?_,
    (gOf_sv h34).trans e23, by omega, .inr ⟨rfl, by omega⟩, hparts'⟩
  · rw [hg', gOf_sv h30, ev_add, ← hg', fl 22 (by decide), BitVec.add_comm]
    show g 30 + BitVec.ofNat 64 8 = _
    rw [e30, addr_add, Nat.mul_add]
  · rw [hg', gOf_sv h31, ev_add]
    show BitVec.ofNat 64 18446744073709551608 + g 31 = _
    rw [e31, show cur.length - pp = cur.length - (pp + 1) + 1 by omega, sub8]
  · rw [hg', gOf_sv h32, ev_add]
    show g 32 + BitVec.ofNat 64 1 = _
    rw [e32, take_ep hpp, List.length_append, List.length_singleton, BitVec.ofNat_add]

/-- **The equal partition's pivot's turn**: the pivot to the left part, then the scan past it in the
unrolled loop (`e0`) or the single-word loop (`f0`) or, the pivot `cur`'s last word, the left part's
copy (`cp2`). The pivot's bounds checks are refuted, and so is the turn again (`n ≠ n`). -/
theorem ep_step (hp : Placed code k) (hS : 128 ≤ S) (hcpy : MemcpySpec (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) ep
      (Pq rt σ S m0 ep (PEP L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) e0
        (Pq rt σ S m0 e0 (PA0W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (pp + 1)
          cur.length)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) f0
        (Pq rt σ S m0 f0 (PB0W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (pp + 1)
          cur.length)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) cp2
        (Pq rt σ S m0 cp2 (PCP2 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) ∨ Stp st) st := by
  obtain ⟨-, -, hreg, -, hP⟩ := hA.p
  obtain ⟨⟨hlf, hℓ0, hpv, e28, e43, e44, e30, -, e32, -, -, -, -⟩, -⟩ := _root_.id hP
  obtain ⟨hclo, ⟨e22, -, hv, hperm, -⟩, -⟩ := _root_.id hlf
  have hpp := hpv.1
  have hkeep := keeps_at hpre hS hA frameCut_ep
  set E := ep.envAt k g st.data with hE
  set q := qE sizes cur pp
  have hpe := pe_of hpre hA hlf hpv
  have h22 : (g 22).toNat + 8 * cur.length < 2 ^ 64 := hpe.1
  have hn64 : cur.length < 2 ^ 64 := by omega
  have e23 : (Sym.var 23).eval E = BitVec.ofNat 64 cur.length := hpe.2.2.2.1
  have hvc : UsizesAt st.data.dmem (g 22) cur := by
    rw [e22]; exact (UsizesAt.split (UsizesAt.split hv).1).2
  have L5 : E.load 5 0 8 = BitVec.ofNat 64 (cur.getD pp 0) :=
    Sort4.load_elem (show E.regions[5]? = some (g 22 + BitVec.ofNat 64 (8 * pp), 8) by
      rw [← hpv.2]; rfl) hvc hpp
  have v1 : nxt1.eval E = g 22 + BitVec.ofNat 64 (8 * (pp + 1)) := by
    rw [nxt1, ev_add]
    show BitVec.ofNat 64 8 + g 30 = _
    rw [e30, BitVec.add_comm, addr_add, Nat.mul_add]
  have cN : (SBool.cmp .ult .W64 nxt1 endN).eval E = decide (pp + 1 < cur.length) := by
    rw [ev_ult, v1, endN, ev_vAt e23, show E.vars 22 = g 22 from rfl, ult_v (by omega) (by omega)]
    simp only [decide_eq_decide]; omega
  have cA : (SBool.cmp .ult .W64 nxt1 endA).eval E = decide (pp + 1 < cur.length - 3) := by
    rw [ev_ult, v1, endA, ev_vAt (ev_sat3 e23 hn64), show E.vars 22 = g 22 from rfl,
      ult_v (by omega) (by omega)]
    simp only [decide_eq_decide]; omega
  have hbd : ((Sym.load 5 0 8).eval E).toNat < ((Sym.load 4 8 8).eval E).toNat := by
    have hw := cur_word hpre hperm (getD_mem hpp)
    show (E.load 5 0 8).toNat < (E.load 4 8 8).toNat
    rw [L5, load_slen hpre rfl hclo.2.2.2.1 hkeep, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hw.2, Nat.mod_eq_of_lt (slen_lt hpre)]
    exact hw.1
  have hwr := wrEp
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEp
    ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the pivot `cur`'s last word: the left part's copy (`cp2`)
    have h2 : (!(SBool.cmp .ult .W64 nxt1 endN).eval E) = true := hc.2.1
    rw [cN] at h2
    have hge : ¬pp + 1 < cur.length := by simpa using h2
    obtain ⟨hlfs, hparts'⟩ := ep_store hS hpre hA hm hwr.1 hwr.2.2.2.2.2.2.1
    rw [show pp + 1 = cur.length by omega, List.take_length] at hparts'
    have hcnt : (cur.filter q).length = ((cur.take pp).filter q).length + 1 := by
      have := take_ep (sizes := sizes) hpp
      rw [show pp + 1 = cur.length by omega, List.take_length] at this
      rw [this, List.length_append, List.length_singleton]
    have hcl : ∀ r ∈ ep.born, ∃ n, (r, 0, n) ∈ [((5 : Nat), (0 : Nat), (8 : Nat)), (6, 0, 8)] ∧
        Cfg.sizeAt ep.toCut r ≤ n := by
      intro r hr
      rw [show ep.born = [5, 6] from rfl] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨8, by decide, by decide⟩
    have h32' : (add64 (.var 32) (.lit 1)).eval E = BitVec.ofNat 64 (cur.filter q).length := by
      rw [ev_add, hcnt, BitVec.ofNat_add]
      show g 32 + BitVec.ofNat 64 1 = _
      rw [e32]
    refine Eventually.mono (to_cp hpre hS hcpy hA frameCut_ep frameCut_cp2 rfl rfl rfl (by decide)
      (by decide) rfl rfl hm hpc okEpCp2 hcl (by decide) argsEpCp2 hlfs hℓ0 hpv e28 e43 e44 hparts'
      (by decide) ((gOf_sv (σ' := σEpCp2) (j := 32) (s := add64 (.var 32) (.lit 1)) rfl).trans h32')
      (by rw [ev_mul8, h32', ofNat_mul8']) fun _ _ h => h) fun st2 h =>
      h.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr h))
  · -- the turn again: refuted, `n = n`
    have h1 : (SBool.cmp .eq .W64 (.var 23) (.var 23)).eval E = false := hc.1
    rw [ev_eq64] at h1
    simp at h1
  · exact (panic_false hc.1 hbd).elim
  · -- a word past the pivot, fewer than four: the single-word loop (`f0`)
    have h2 : (!(SBool.cmp .ult .W64 nxt1 endN).eval E) = false := hc.2.1
    rw [cN] at h2
    have hlt : pp + 1 < cur.length := by simpa using h2
    have hk' := keeps_leaf hpre hS hA frameCut_ep hreg.bornVS hm (ww_of_edgeOkF okEpF0).1
    have f : ∀ j, j ∈ [22] → gOf σEpF0 E j = g j := fix_of (by decide)
    exact .done _ (.inr (.inl ⟨_, to_f0 hpre hS hA frameCut_ep hm hpc okEpF0 hk'
      ⟨ep_scan (σ' := σEpF0) hS hpre hA hm hwr.2.2.2.1 hwr.2.2.2.2.2.2.2.1 rfl rfl rfl rfl rfl rfl
        rfl (by decide),
        by rw [gOf_sv (σ' := σEpF0) (j := 33) (s := endN) rfl, endN, ev_vAt e23, f 22 (by decide)]; rfl,
        hlt⟩⟩))
  · exact (panic_false hc.1 hbd).elim
  · -- four words past the pivot: the unrolled loop (`e0`)
    have h2 : (!(SBool.cmp .ult .W64 nxt1 endA).eval E) = false := hc.2.1
    rw [cA] at h2
    have hlt : pp + 1 < cur.length - 3 := by simpa using h2
    have hk' := keeps_leaf hpre hS hA frameCut_ep hreg.bornVS hm (ww_of_edgeOkF okEpE0).1
    have f : ∀ j, j ∈ [22] → gOf σEpE0 E j = g j := fix_of (by decide)
    exact .done _ (.inl ⟨_, to_e0 hpre hS hA frameCut_ep hm hpc okEpE0 hk'
      ⟨ep_scan (σ' := σEpE0) hS hpre hA hm hwr.2.2.2.2.2.1 hwr.2.2.2.2.2.2.2.2 rfl rfl rfl rfl rfl
        rfl rfl (by decide),
        by
          rw [gOf_sv (σ' := σEpE0) (j := 33) (s := endA) rfl, endA, ev_vAt (ev_sat3 e23 hn64),
            f 22 (by decide)]
          rfl,
        by omega⟩⟩)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
