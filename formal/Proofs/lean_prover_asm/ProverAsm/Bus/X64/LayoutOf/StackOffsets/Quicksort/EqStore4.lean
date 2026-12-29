module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.EqStore

/-!
# `quicksort`'s equal partition: the unrolled loop's last store

`r4_step`: the fourth store, then the unrolled loop again (`e0`), the single-word loop (`f0`), the
pivot's turn (`ep`) or, at `cur`'s end, `memcpy` of the left part to `cur`'s start (`cp2`, `PCP2`).
As `q4_step`; the pivot's bounds check before the single-word loop is refuted.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

theorem frameCut_cp2 : FrameCut cp2 := ⟨rfl, fun q hq => by simpa [cp2, cpCut] using hq⟩

/-- **After the equal partition's left part's copy** (`cp2`). -/
abbrev PCP2 [Kraken.Labels] (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PCPW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp g d

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **A leaf of the fourth store**: the word stored, `v` kept, the parts after `i + 4` words; the left
count after them. -/
theorem r4_store (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) r4
      (Pq rt σ S m0 r4 (PQW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t 4)) g st (rtRel σ.own))
    (hm : Match (r4.envAt k g st.data) Sy st'.data)
    (hww : writesWithin Sy [(0, 0, 128), (12, 0, 8)] = true) (hW : WritesW Sy 12 0 (.var 35)) :
    LF L ℓ m0 sizes xs A cur B e c g st'.data ∧
      Parts m0 (qE sizes cur pp) cur.length (cur.take (i + 4)) st'.data ∧
      (add64 (.var 32) (.un (.zext .W8) .W32 (.var 55))).eval (r4.envAt k g st.data) =
        BitVec.ofNat 64 ((cur.take (i + 4)).filter (qE sizes cur pp)).length := by
  obtain ⟨-, -, -, -, hP⟩ := hA.p
  obtain ⟨hlf, -, hpv, -, -, -, -, -, e32, -, ht, hparts, -, hi4, -, -, e35, -, -, -, -, -,
    -, e55, e57⟩ := hP
  rw [show i + 4 - 1 = i + 3 from rfl] at e32 hparts e35 e55 e57
  have htn : t ≤ cur.length := by have := hpv.1; rcases ht with h | ⟨h, -⟩ <;> omega
  have hperm := hlf.2.1.2.2.2.1
  set E := r4.envAt k g st.data with hE
  set q := qE sizes cur pp
  set x := cur.getD (i + 3) 0
  have hwx := cur_word hpre hperm (getD_mem (show i + 3 < cur.length by omega))
  have hlr0 := List.length_eq_length_filter_add (l := cur.take (i + 3)) q
  rw [List.length_take, Nat.min_eq_left (by omega)] at hlr0
  have hslot0 : slot q cur.length (cur.take (i + 3)) x < cur.length := by
    unfold slot; split <;> omega
  obtain ⟨hlfs, hparts'⟩ := q_store hpre hS hA frameCut_rCut hm hww hW hlf hparts
    (by simp only [List.length_take]; omega) hslot0 (show E.regions[12]? = some (_, 8) by rw [← e57]; rfl)
    e35 hwx.2
  have hT : cur.take (i + 4) = cur.take (i + 3) ++ [x] := take_succ_getD (by omega)
  rw [← hT] at hparts'
  refine ⟨hlfs, hparts', ?_⟩
  rw [ev_add, ev_zext8 (E := E) (a := .var 55) (c := q x) e55, BitVec.add_comm,
    show (Sym.var 32).eval E = g 32 from rfl, e32, cnt_succ, ← hT]

/-- **The equal partition's unrolled loop after its fourth store**: the scan after `i + 4` words, at
a leaf of `r4` whose edge advances the scan's word and left count and keeps the loop's ghosts. -/
theorem r4_scan (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} {σ' : List (Nat × Sym)}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) r4
      (Pq rt σ S m0 r4 (PQW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t 4)) g st (rtRel σ.own))
    (hm : Match (r4.envAt k g st.data) Sy st'.data)
    (hww : writesWithin Sy [(0, 0, 128), (12, 0, 8)] = true) (hW : WritesW Sy 12 0 (.var 35))
    (h30 : sv σ' 30 = add64 (.lit 32) (.var 30))
    (h32 : sv σ' 32 = add64 (.var 32) (.un (.zext .W8) .W32 (.var 55)))
    (hfix : (lfJ ++ [31, 34]).all (fun j => decide (sv σ' j = Sym.var j)) = true)
    (h28 : gOf σ' (r4.envAt k g st.data) 28 = BitVec.ofNat 64 (cur.getD pp 0))
    (h43 : gOf σ' (r4.envAt k g st.data) 43 = sp)
    (h44 : gOf σ' (r4.envAt k g st.data) 44 = BitVec.ofNat 64 sizes.length) :
    ScanW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (i + 4) t
      (gOf σ' (r4.envAt k g st.data)) st'.data := by
  obtain ⟨hlfs, hparts', hcnt⟩ := r4_store hS hpre hA hm hww hW
  obtain ⟨-, -, -, -, hP⟩ := hA.p
  obtain ⟨-, hℓ0, hpv, -, -, -, e30, e31, -, e34, ht, -, -, hi4, -⟩ := hP
  simp only [↓reduceIte] at e31
  set E := r4.envAt k g st.data with hE
  set g' := gOf σ' E with hg'
  have f : ∀ j, j ∈ lfJ ++ [31, 34] → g' j = g j := fix_of hfix
  have fl : ∀ j, j ∈ lfJ → g' j = g j := fun j hj => f j (List.mem_append_left _ hj)
  refine ⟨hlfs.ghosts fl, hℓ0, hpv.ghosts fl, h28, h43, h44, ?_, ?_,
    by rw [hg', gOf_sv h32, hcnt], by rw [f 34 (by decide)]; exact e34, hi4,
    ht.imp_right fun h => ⟨h.1, by omega⟩, hparts'⟩
  · rw [hg', gOf_sv h30, ev_add, ← hg', f 22 (by decide), BitVec.add_comm]
    show g 30 + BitVec.ofNat 64 32 = _
    rw [e30, addr_add, Nat.mul_add]
  · rw [f 31 (by decide), e31, Nat.sub_sub]

/-- **The equal partition's unrolled loop's fourth store**, then its next round (`e0`), the
single-word loop (`f0`), the pivot's turn (`ep`) or, at `cur`'s end, the left part's copy (`cp2`).
The pivot's bounds check is refuted. -/
theorem r4_step (hp : Placed code k) (hS : 128 ≤ S) (hcpy : MemcpySpec (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) r4
      (Pq rt σ S m0 r4 (PQW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t 4)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) e0
        (Pq rt σ S m0 e0 (PA0W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (i + 4) t)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) f0
        (Pq rt σ S m0 f0 (PB0W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (i + 4) t)) g st (rtRel σ.own)) ∨
      (t = pp ∧ ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ep
        (Pq rt σ S m0 ep (PEP L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) cp2
        (Pq rt σ S m0 cp2 (PCP2 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) ∨ Stp st) st := by
  obtain ⟨-, -, hreg, -, hP⟩ := hA.p
  obtain ⟨hlf, hℓ0, hpv, e28, e43, e44, e30, e31, e32, e34, ht, -, e33, hi4, -⟩ := _root_.id hP
  simp only [↓reduceIte] at e31
  have htn : t ≤ cur.length := by have := hpv.1; rcases ht with h | ⟨h, -⟩ <;> omega
  obtain ⟨hclo, ⟨e22, e23, -, hperm, -⟩, -⟩ := _root_.id hlf
  have hkeep := keeps_at hpre hS hA frameCut_rCut
  set E := r4.envAt k g st.data with hE
  set q := qE sizes cur pp
  have hpe := pe_of hpre hA hlf hpv
  have hvc : UsizesAt st.data.dmem (g 22) cur := by
    rw [e22]; exact (UsizesAt.split (UsizesAt.split hlf.2.1.2.2.1).1).2
  have L5 : E.load 5 0 8 = BitVec.ofNat 64 (cur.getD pp 0) :=
    Sort4.load_elem (show E.regions[5]? = some (g 22 + BitVec.ofNat 64 (8 * pp), 8) by
      rw [← hpv.2]; rfl) hvc hpv.1
  have h22 : (g 22).toNat + 8 * cur.length < 2 ^ 64 := hpe.1
  have hn64 : cur.length < 2 ^ 64 := by omega
  have v4 : nxt4.eval E = g 22 + BitVec.ofNat 64 (8 * (i + 4)) := by
    change (add64 (.lit 32) (.var 30)).eval E = _
    rw [ev_add]
    show BitVec.ofNat 64 32 + g 30 = _
    rw [e30, BitVec.add_comm, addr_add, Nat.mul_add]
  have c1 : (SBool.cmp .ult .W64 nxt4 (.var 33)).eval E = decide (i + 4 < t - 3) := by
    rw [ev_ult, v4, show (Sym.var 33).eval E = g 33 from rfl, e33, ult_v (by omega) (by omega)]
    simp only [decide_eq_decide]; omega
  have c2 : (SBool.cmp .ult .W64 nxt4 endS).eval E = decide (i + 4 < t) := by
    rw [ev_ult, v4, ev_endS e34, show E.vars 22 = g 22 from rfl, ult_v (by omega) (by omega)]
    simp only [decide_eq_decide]; omega
  have c3 : (SBool.cmp .eq .W64 (.var 34) (.var 23)).eval E = decide (t = cur.length) := by
    rw [ev_eq64, show (Sym.var 34).eval E = g 34 from rfl, show (Sym.var 23).eval E = g 23 from rfl,
      e34, e23]
    simp only [decide_eq_decide]
    exact ⟨fun h => by
      have := congrArg BitVec.toNat h
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt hn64] at this, fun h => by rw [h]⟩
  have hwr := wrR4
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wR4
    ⟨trivial, rfl, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- four more words before the scan's end: the next round (`e0`)
    have h1 : (SBool.cmp .ult .W64 nxt4 (.var 33)).eval E = true := hc.1
    rw [c1] at h1
    have hlt := of_decide_eq_true h1
    have hk' := keeps_leaf hpre hS hA frameCut_rCut hreg.bornVS hm (ww_of_edgeOkF okR4E0).1
    have f : ∀ j, j ∈ [22, 28, 33, 43, 44] → gOf σR4E0 E j = g j := fix_of (by decide)
    exact .done _ (.inl ⟨_, to_e0 hpre hS hA frameCut_rCut hm hpc okR4E0 hk'
      ⟨r4_scan (σ' := σR4E0) hS hpre hA hm hwr.1 hwr.2.2.2.2.2.1 rfl rfl (by decide)
        (by rw [f 28 (by decide)]; exact e28)
        (by rw [f 43 (by decide)]; exact e43) (by rw [f 44 (by decide)]; exact e44),
        by rw [f 33 (by decide), f 22 (by decide)]; exact e33, by omega⟩⟩)
  · -- `cur`'s end: the left part's copy (`cp2`)
    have h3 : (SBool.cmp .eq .W64 (.var 34) (.var 23)).eval E = true := hc.1
    have h2 : (!(SBool.cmp .ult .W64 nxt4 endS).eval E) = true := hc.2.1
    rw [c3] at h3
    rw [c2] at h2
    have htn' := of_decide_eq_true h3
    have hge : ¬i + 4 < t := by simpa using h2
    obtain ⟨hlfs, hparts', hcnt⟩ := r4_store hS hpre hA hm hwr.2.1 hwr.2.2.2.2.2.2.1
    rw [show i + 4 = cur.length by omega, List.take_length] at hparts' hcnt
    have hcl : ∀ r ∈ r4.born, ∃ n, (r, 0, n) ∈
        [((5 : Nat), (0 : Nat), (8 : Nat)), (6, 0, 32), (12, 0, 8)] ∧ Cfg.sizeAt r4.toCut r ≤ n := by
      intro r hr
      rw [show r4.born = [5, 6, 12] from rfl] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨8, by decide, by decide⟩
      · exact ⟨32, by decide, by decide⟩
      · exact ⟨8, by decide, by decide⟩
    refine Eventually.mono (to_cp hpre hS hcpy hA frameCut_rCut frameCut_cp2 rfl rfl rfl (by decide)
      (by decide) rfl rfl hm hpc okR4Cp2 hcl (by decide) argsR4Cp2 hlfs hℓ0 hpv e28 e43 e44 hparts'
      (by decide)
      (by rw [gOf_sv (σ' := σR4Cp2) (j := 32) (s := add64 (.var 32) (.un (.zext .W8) .W32 (.var 55)))
        rfl, hcnt])
      (by rw [ev_mul8, hcnt, ofNat_mul8']) fun _ _ h => h) fun st2 h =>
      h.elim (fun h => .inr (.inr (.inr (.inl h)))) fun h => .inr (.inr (.inr (.inr h)))
  · -- the pivot next: its turn (`ep`)
    have h3 : (SBool.cmp .eq .W64 (.var 34) (.var 23)).eval E = false := hc.1
    have h2 : (!(SBool.cmp .ult .W64 nxt4 endS).eval E) = true := hc.2.1
    rw [c3] at h3
    rw [c2] at h2
    have htn' : t ≠ cur.length := of_decide_eq_false h3
    have hge : ¬i + 4 < t := by simpa using h2
    have hpt : pp = t := (ht.resolve_right fun h => htn' h.1).symm
    subst hpt
    have hk' := keeps_leaf hpre hS hA frameCut_rCut hreg.bornVS hm (ww_of_edgeOkF okR4Ep).1
    have f : ∀ j, j ∈ [28, 43, 44] → gOf σR4Ep E j = g j := fix_of (by decide)
    have hsc := r4_scan (σ' := σR4Ep) hS hpre hA hm hwr.2.2.1 hwr.2.2.2.2.2.2.2.1 rfl rfl (by decide)
      (by rw [f 28 (by decide)]; exact e28)
      (by rw [f 43 (by decide)]; exact e43) (by rw [f 44 (by decide)]; exact e44)
    rw [show i + 4 = pp by omega] at hsc
    obtain ⟨-, -, hcnt⟩ := r4_store hS hpre hA hm hwr.2.2.1 hwr.2.2.2.2.2.2.2.1
    rw [show i + 4 = pp by omega] at hcnt
    refine .done _ (.inr (.inr (.inl ⟨rfl, _, to_ep hpre hS hA frameCut_rCut hm hpc okR4Ep hk' ⟨hsc, ?_⟩⟩)))
    rw [gOf_sv (σ' := σR4Ep) (j := 57) (s := add64 (.var 3)
        (.bin .mul .W64 (add64 (.var 32) (.un (.zext .W8) .W32 (.var 55))) (.lit 8))) rfl,
      ev_add, ev_mulLit (a := add64 (.var 32) (.un (.zext .W8) .W32 (.var 55))) hcnt,
      show (Sym.var 3).eval E = reg m0 .rdx from hA.fixed.regs .rdx, Nat.mul_comm]
  · -- the pivot's bounds check: refuted
    refine (panic_false hc.1 ?_).elim
    have hw := cur_word hpre hperm (getD_mem hpv.1)
    show (E.load 5 0 8).toNat < (E.load 4 8 8).toNat
    rw [L5, load_slen hpre rfl hclo.2.2.2.1 hkeep, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hw.2, Nat.mod_eq_of_lt (slen_lt hpre)]
    exact hw.1
  · -- a word left before the scan's end: the single-word loop (`f0`)
    have h2 : (!(SBool.cmp .ult .W64 nxt4 endS).eval E) = false := hc.2.1
    rw [c2] at h2
    have hlt : i + 4 < t := by simpa using h2
    have hk' := keeps_leaf hpre hS hA frameCut_rCut hreg.bornVS hm (ww_of_edgeOkF okR4F0).1
    have f : ∀ j, j ∈ [22] → gOf σR4F0 E j = g j := fix_of (by decide)
    exact .done _ (.inr (.inl ⟨_, to_f0 hpre hS hA frameCut_rCut hm hpc okR4F0 hk'
      ⟨r4_scan (σ' := σR4F0) hS hpre hA hm hwr.2.2.2.2.1 hwr.2.2.2.2.2.2.2.2 rfl rfl (by decide)
        ((gOf_sv (σ' := σR4F0) (j := 28) (s := .load 5 0 8) rfl).trans L5)
        ((gOf_sv (σ' := σR4F0) (j := 43) (s := .load 4 0 8) rfl).trans
          (load_sp hpre rfl hclo.2.2.2.1 hkeep))
        ((gOf_sv (σ' := σR4F0) (j := 44) (s := .load 4 8 8) rfl).trans
          (load_slen hpre rfl hclo.2.2.2.1 hkeep)),
        by rw [gOf_sv (σ' := σR4F0) (j := 33) (s := endS) rfl, ev_endS e34, f 22 (by decide)]; rfl,
        hlt⟩⟩))

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
