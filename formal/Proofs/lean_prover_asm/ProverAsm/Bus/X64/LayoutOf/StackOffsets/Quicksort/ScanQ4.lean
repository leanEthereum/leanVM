module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.ScanQs
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Memcpy

/-!
# `quicksort`'s first partition: the unrolled loop's last store

`q4_step`: the fourth store, then the unrolled loop again (`a0`), the single-word loop (`b0`), the
pivot's turn (`pv`) or, at the scan's end, `memcpy` of the left part to `cur`'s start (`cp1`,
`PCP1`). The pivot's bounds check before the single-word loop is refuted.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-- Two addresses of `cur` compared. -/
theorem ult_v {a : BitVec 64} {x y : Nat} (hx : a.toNat + x < 2 ^ 64) (hy : a.toNat + y < 2 ^ 64) :
    decide ((a + BitVec.ofNat 64 x).toNat < (a + BitVec.ofNat 64 y).toNat) = decide (x < y) := by
  rw [toNat_add_ofNat _ _ hx, toNat_add_ofNat _ _ hy]
  by_cases h : x < y <;> simp [h]

/-- `cur`'s end, `v + 8 t`, as the code computes it. -/
def endS : Sym := add64 (.var 22) (.bin .mul .W64 (.var 34) (.lit 8))

section
variable [Kraken.Labels] {E : Env}

theorem ev_endS {t : Nat} (h : E.vars 34 = BitVec.ofNat 64 t) :
    endS.eval E = E.vars 22 + BitVec.ofNat 64 (8 * t) := by
  rw [endS, ev_add, ev_mulLit (a := .var 34) h, Nat.mul_comm]
  rfl

end

theorem frameCut_cp1 : FrameCut cp1 := ⟨rfl, fun q hq => by simpa [cp1, cpCut] using hq⟩

/-- `v`'s facts (`Sub`) with `cur`'s words replaced by `w`. -/
def SubW (m0 : MachineData) (sizes xs A cur B w : List Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  g 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length) ∧ g 23 = BitVec.ofNat 64 cur.length ∧
    UsizesAt d.dmem (reg m0 .rdi) (A ++ w ++ B) ∧ (A ++ cur ++ B).Perm xs ∧
    keySort sizes xs = A ++ keySort sizes cur ++ B

/-- `cur`'s words after the left part `l = filter q cur` is copied to its start. -/
abbrev lcopy (q : Nat → Bool) (cur : List Nat) : List Nat :=
  cur.filter q ++ cur.drop (cur.filter q).length

/-- **After a partition's scan**, with the side `q`, `cur`'s words `w`: the loop's facts with `w` in
place of `cur`, the scan of `cur` done (the scratch's parts), `sizes` (ghosts 43, 44), the left part's
length (ghost 32). -/
def PCW [Kraken.Labels] (q : Nat → Bool) (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp : Nat) (w : List Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Clo m0 e c g ∧ SubW m0 sizes xs A cur B w g d ∧ 33 ≤ cur.length ∧
    g 25 = BitVec.ofNat 64 ℓ ∧ ℓ < 2 ^ 32 ∧ ℓ ≤ L ∧ Anc m0 sizes cur g ∧ 1 ≤ ℓ ∧ Piv cur pp g ∧
    g 28 = BitVec.ofNat 64 (cur.getD pp 0) ∧ g 43 = sp ∧ g 44 = BitVec.ofNat 64 sizes.length ∧
    g 32 = BitVec.ofNat 64 (cur.filter q).length ∧
    Parts m0 q cur.length cur d

/-- **After a partition's left part's copy**: `cur`'s start the left part. -/
abbrev PCPW [Kraken.Labels] (q : Nat → Bool) (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PCW q L ℓ m0 sizes xs A cur B e c sp pp (lcopy q cur) g d

/-- **After the first partition's left part's copy** (`cp1`). -/
abbrev PCP1 [Kraken.Labels] (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PCPW (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp g d

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **A leaf of the fourth store**: the word stored, `v` kept, the parts after `i + 4` words; the left
count after them (`cnt4`). -/
theorem q4_store (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) q4
      (Pq rt σ S m0 q4 (PQ L ℓ m0 sizes xs A cur B e c sp pp i t 4)) g st (rtRel σ.own))
    (hm : Match (q4.envAt k g st.data) Sy st'.data)
    (hww : writesWithin Sy [(0, 0, 128), (11, 0, 8)] = true) (hW : WritesW Sy 11 0 (.var 35)) :
    LF L ℓ m0 sizes xs A cur B e c g st'.data ∧
      Parts m0 (qP sizes cur pp) cur.length (cur.take (i + 4)) st'.data ∧
      (add64 (.var 32) (.un (.zext .W8) .W32 (.var 55))).eval (q4.envAt k g st.data) =
        BitVec.ofNat 64 ((cur.take (i + 4)).filter (qP sizes cur pp)).length := by
  obtain ⟨-, -, -, -, hP⟩ := hA.p
  obtain ⟨hlf, -, hpv, -, -, -, -, -, e32, -, ht, hparts, -, hi4, -, -, e35, -, -, -, -, -,
    -, e55, e57⟩ := hP
  rw [show i + 4 - 1 = i + 3 from rfl] at e32 hparts e35 e55 e57
  have htn : t ≤ cur.length := by have := hpv.1; rcases ht with h | ⟨h, -⟩ <;> omega
  have hperm := hlf.2.1.2.2.2.1
  set E := q4.envAt k g st.data with hE
  set q := qP sizes cur pp
  set x := cur.getD (i + 3) 0
  have hwx := cur_word hpre hperm (getD_mem (show i + 3 < cur.length by omega))
  have hlr0 := List.length_eq_length_filter_add (l := cur.take (i + 3)) q
  rw [List.length_take, Nat.min_eq_left (by omega)] at hlr0
  have hslot0 : slot q cur.length (cur.take (i + 3)) x < cur.length := by
    unfold slot; split <;> omega
  obtain ⟨hlfs, hparts'⟩ := q_store hpre hS hA frameCut_q4 hm hww hW hlf hparts
    (by simp only [List.length_take]; omega) hslot0 (show E.regions[11]? = some (_, 8) by rw [← e57]; rfl)
    e35 hwx.2
  have hT : cur.take (i + 4) = cur.take (i + 3) ++ [x] := take_succ_getD (by omega)
  rw [← hT] at hparts'
  refine ⟨hlfs, hparts', ?_⟩
  rw [ev_add, ev_zext8 (E := E) (a := .var 55) (c := q x) e55, BitVec.add_comm,
    show (Sym.var 32).eval E = g 32 from rfl, e32, cnt_succ, ← hT]

/-- **The unrolled loop after its fourth store**: the scan after `i + 4` words, at a leaf of `q4`
whose edge advances the scan's word and left count and keeps the loop's ghosts. -/
theorem q4_scan (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} {σ' : List (Nat × Sym)}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) q4
      (Pq rt σ S m0 q4 (PQ L ℓ m0 sizes xs A cur B e c sp pp i t 4)) g st (rtRel σ.own))
    (hm : Match (q4.envAt k g st.data) Sy st'.data)
    (hww : writesWithin Sy [(0, 0, 128), (11, 0, 8)] = true) (hW : WritesW Sy 11 0 (.var 35))
    (h30 : sv σ' 30 = add64 (.lit 32) (.var 30))
    (h32 : sv σ' 32 = add64 (.var 32) (.un (.zext .W8) .W32 (.var 55)))
    (hfix : (lfJ ++ [28, 31, 34]).all (fun j => decide (sv σ' j = Sym.var j)) = true)
    (h43 : gOf σ' (q4.envAt k g st.data) 43 = sp)
    (h44 : gOf σ' (q4.envAt k g st.data) 44 = BitVec.ofNat 64 sizes.length) :
    Scan L ℓ m0 sizes xs A cur B e c sp pp (i + 4) t (gOf σ' (q4.envAt k g st.data)) st'.data := by
  obtain ⟨hlfs, hparts', hcnt⟩ := q4_store hS hpre hA hm hww hW
  obtain ⟨-, -, -, -, hP⟩ := hA.p
  obtain ⟨-, hℓ0, hpv, e28, -, -, e30, e31, -, e34, ht, -, -, hi4, -⟩ := hP
  simp only [↓reduceIte] at e31
  set E := q4.envAt k g st.data with hE
  set g' := gOf σ' E with hg'
  have f : ∀ j, j ∈ lfJ ++ [28, 31, 34] → g' j = g j := fix_of hfix
  have fl : ∀ j, j ∈ lfJ → g' j = g j := fun j hj => f j (List.mem_append_left _ hj)
  refine ⟨hlfs.ghosts fl, hℓ0, hpv.ghosts fl, by rw [f 28 (by decide)]; exact e28, h43, h44, ?_, ?_,
    by rw [hg', gOf_sv h32, hcnt], by rw [f 34 (by decide)]; exact e34, hi4,
    ht.imp_right fun h => ⟨h.1, by omega⟩, hparts'⟩
  · rw [hg', gOf_sv h30, ev_add, ← hg', f 22 (by decide), BitVec.add_comm]
    show g 30 + BitVec.ofNat 64 32 = _
    rw [e30, addr_add, Nat.mul_add]
  · rw [f 31 (by decide), e31, Nat.sub_sub]

/-- A byte of the scratch is not in a range of `v`'s words. -/
theorem s_not_vw (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {o w : Nat} (h : o + w ≤ xs.length)
    {a : BitVec 64} (ha : InRange (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) a) :
    ¬InRange (reg m0 .rdi + BitVec.ofNat 64 (8 * o)) (8 * w) a := fun hv => by
  obtain ⟨hall, hpw⟩ := rsAll_ok hpre
  have hap : Apart (reg m0 .rdi) (8 * xs.length) (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) :=
    List.rel_of_pairwise_cons hpw (a' := (reg m0 .rdx, _)) (by simp)
  have hend := v_end hpre
  have hnw := (s_region hpre).1.1
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [inRange_iff (by omega)] at ha
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hv
  omega

/-- **The scratch's parts across `memcpy`** into `v`. -/
theorem Parts.keep_v (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {q : Nat → Bool} {n : Nat}
    {ys : List Nat} {d d' : MachineData} (h : Parts m0 q n ys d) (hys : ys.length ≤ n)
    (hn : n ≤ (reg m0 .rcx).toNat) {o w : Nat} (how : o + w ≤ xs.length)
    (hk : ∀ a, VS m0 a → ¬InRange (reg m0 .rdi + BitVec.ofNat 64 (8 * o)) (8 * w) a →
      d'.dmem.get? a = d.dmem.get? a) : Parts m0 q n ys d' :=
  h.keepS hpre hys hn fun a ha => hk a (.inr ha) (s_not_vw hpre how ha)

/-- **A partition's left part's copy**: from a leaf of the scan at its end that calls `memcpy` with
the left part (side `q`), `cur`'s first `l` words, to the cut after the call (`Bc`, `cp1` or `cp2`,
with the loop's regions and aliases only) with facts `Q'` that follow from `PCPW`. -/
theorem to_cp (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S)
    (hcpy : MemcpySpec (S - 128)) {A' Bc : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own)) (hcA : FrameCut A')
    (hcB : FrameCut Bc) (hrsB : Bc.rs = rs0) (halB : Bc.aliases = clos2 ++ []) (hbB : Bc.born = [])
    (hroB : 0 ∉ Bc.ro ∧ 1 ∈ Bc.ro ∧ 2 ∈ Bc.ro ∧ 3 ∈ Bc.ro ∧ 4 ∈ Bc.ro)
    (hdB : (0, 0, 128) ∈ Bc.dirty) (hbdB : Bc.bounds = []) {ic : Nat} (hiB : Bc.i = ic)
    (hm : Match (A'.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A'.envAt k g st.data) k st1 (.call "memcpy" ic))
    {σ' : List (Nat × Sym)} {clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ' [] [] A' Bc 5 Sy (writable A') clim [] = true)
    (hcl : ∀ r ∈ A'.born, ∃ n, (r, 0, n) ∈ clim ∧ Cfg.sizeAt A'.toCut r ≤ n)
    (hclv : ∀ q ∈ clim, q.1 ∈ A'.born ∧ q.2.2 ≤ Cfg.sizeAt A'.toCut q.1)
    {rdx : Sym} (hargs : CpyArgs Sy (.var 22) rdx)
    {ℓ pp : Nat} {A cur B : List Nat} {q : Nat → Bool}
    (hlf : LF L ℓ m0 sizes xs A cur B e c g st1.data) (hℓ0 : 1 ≤ ℓ) (hpv : Piv cur pp g)
    (e28 : g 28 = BitVec.ofNat 64 (cur.getD pp 0)) (e43 : g 43 = sp)
    (e44 : g 44 = BitVec.ofNat 64 sizes.length) (hparts : Parts m0 q cur.length cur st1.data)
    (hfix : (lfJ ++ [28, 43, 44]).all (fun j => decide (sv σ' j = Sym.var j)) = true)
    (h32 : gOf σ' (A'.envAt k g st.data) 32 = BitVec.ofNat 64 (cur.filter q).length)
    (hrdx : rdx.eval (A'.envAt k g st.data) = BitVec.ofNat 64 (8 * (cur.filter q).length))
    (hQ' : ∀ g' d, PCPW q L ℓ m0 sizes xs A cur B e c sp pp g' d → Q' g' d) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g', At2 k m0 128 (Out σ S m0) (Hv m0) Bc (Pq rt σ S m0 Bc Q') g' st2 (rtRel σ.own)) ∨ Stp st2) st1 := by
  obtain ⟨-, -, hregA, -, -⟩ := hA.p
  obtain ⟨a1, a2, a3, a4⟩ := hargs
  set E := A'.envAt k g st.data with hE
  set l := cur.filter q
  have hperm := hlf.2.1.2.2.2.1
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hll : l.length ≤ cur.length := List.length_filter_le _ _
  have hrcx := (pre_parts hpre).2.2.2.2.2.2.1
  have hend := v_end hpre
  set g' := gOf σ' E with hg'
  have f : ∀ j, j ∈ lfJ ++ [28, 43, 44] → g' j = g j := fix_of hfix
  have fl : ∀ j, j ∈ lfJ → g' j = g j := fun j hj => f j (List.mem_append_left _ hj)
  obtain ⟨-, hfx⟩ := ww_of_callOk2 hok
  have e17' : g' 17 = rspOf m0 - BitVec.ofNat 64 128 := by
    rw [← base17 hA]
    show (sv σ' 17).eval _ = _
    rw [fixed_sv hfx (by decide)]
    rfl
  have hlf' := hlf.ghosts fl
  obtain ⟨hclo', ⟨e22', e23', -, -, hks⟩, h33, e25', hℓ, hℓL, hanc'⟩ := hlf'
  obtain ⟨hreg', hba'⟩ := rs0_regsOk hpre hrsB hroB hbB e17' hclo'
  have hys : UsizesAt st1.data.dmem (reg m0 .rdx) l := by
    have := hparts.1; unfold Piece at this; rwa [Nat.mul_zero, BitVec.add_zero] at this
  refine memcpy_at hpre hS hcpy hA hcA hcB hdB hbdB hm a1 hpc hiB hok
    (fun r b n hr hb i hi => inLim_born hA.wf hcl hr hb hi)
    (fun a h => inLim_vs hA.wf hregA.bornVS hclv h) (o := A.length) rfl (by omega) (by omega)
    ((hm.regs .rdi _ a2).trans hlf.2.1.1) ((hm.regs .rsi _ a3).trans (hA.fixed.regs .rdx))
    ((hm.regs .rdx _ a4).trans hrdx) hys hreg' hba'
    (fun d2 hk2 a ha => clos2_al hpre (B := Bc) (by rw [hrsB]; rfl) e17' hclo' hk2 a
      (by rw [halB] at ha; rwa [List.append_nil] at ha))
    fun d2 hnew hout hkeep2 => hQ' _ _ ⟨hclo', ⟨e22', e23', ?_, hperm, hks⟩, h33, e25', hℓ, hℓL,
      hanc', hℓ0, hpv.ghosts fl, (f 28 (by decide)).trans e28, (f 43 (by decide)).trans e43,
      (f 44 (by decide)).trans e44, h32,
      hparts.keep_v hpre (by omega) (by omega) (o := A.length) (w := l.length) (by omega) hout⟩
  have hsplit : A ++ cur ++ B = A ++ cur.take l.length ++ (cur.drop l.length ++ B) := by
    conv_lhs => rw [← List.take_append_drop l.length cur]
    simp only [List.append_assoc]
  have hv := hlf.2.1.2.2.1
  rw [hsplit] at hv
  rw [show A ++ lcopy q cur ++ B = A ++ l ++ (cur.drop l.length ++ B) by
    simp only [lcopy, List.append_assoc]; rfl]
  refine UsizesAt.splice hv hnew (by rw [List.length_take]; omega) fun t ht hout' => ?_
  simp only [List.length_append, List.length_take, List.length_drop] at ht hout'
  refine hout _ (v_vs hpre (by omega)) fun h => ?_
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by omega)] at h
  omega


/-- `v + 8 (i + 4)`, the unrolled loop's next word, as the code computes it. -/
def nxt4 : Sym := .bin .add .W64 (.lit 32) (.var 30)

/-- **The unrolled loop's fourth store**, then its next round (`a0`), the single-word loop (`b0`),
the pivot's turn (`pv`) or, at `cur`'s end, the left part's copy (`cp1`). The pivot's bounds check
is refuted. -/
theorem q4_step (hp : Placed code k) (hS : 128 ≤ S) (hcpy : MemcpySpec (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) q4
      (Pq rt σ S m0 q4 (PQ L ℓ m0 sizes xs A cur B e c sp pp i t 4)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) a0
        (Pq rt σ S m0 a0 (PA0 L ℓ m0 sizes xs A cur B e c sp pp (i + 4) t)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) b0
        (Pq rt σ S m0 b0 (PB0 L ℓ m0 sizes xs A cur B e c sp pp (i + 4) t)) g st (rtRel σ.own)) ∨
      (t = pp ∧ ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) pv
        (Pq rt σ S m0 pv (PPV L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) cp1
        (Pq rt σ S m0 cp1 (PCP1 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) ∨ Stp st) st := by
  obtain ⟨-, -, hreg, -, hP⟩ := hA.p
  obtain ⟨hlf, hℓ0, hpv, e28, e43, e44, e30, e31, e32, e34, ht, -, e33, hi4, -⟩ := _root_.id hP
  simp only [↓reduceIte] at e31
  have htn : t ≤ cur.length := by have := hpv.1; rcases ht with h | ⟨h, -⟩ <;> omega
  obtain ⟨hclo, ⟨e22, e23, -, hperm, -⟩, -⟩ := _root_.id hlf
  have hkeep := keeps_at hpre hS hA frameCut_q4
  set E := q4.envAt k g st.data with hE
  set q := qP sizes cur pp
  have hpe := pe_of hpre hA hlf hpv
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
  have hwr := wrQ4
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wQ4
    ⟨trivial, rfl, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- four more words before the scan's end: the next round (`a0`)
    have h1 : (SBool.cmp .ult .W64 nxt4 (.var 33)).eval E = true := hc.1
    rw [c1] at h1
    have hlt := of_decide_eq_true h1
    have hk' := keeps_leaf hpre hS hA frameCut_q4 hreg.bornVS hm (ww_of_edgeOkF okQ4A0).1
    have f : ∀ j, j ∈ [22, 33, 43, 44] → gOf σQ4A0 E j = g j := fix_of (by decide)
    exact .done _ (.inl ⟨_, to_a0 hpre hS hA frameCut_q4 hm hpc okQ4A0 hk'
      ⟨q4_scan (σ' := σQ4A0) hS hpre hA hm hwr.1 hwr.2.2.2.2.2.1 rfl rfl (by decide)
        (by rw [f 43 (by decide)]; exact e43) (by rw [f 44 (by decide)]; exact e44),
        by rw [f 33 (by decide), f 22 (by decide)]; exact e33, by omega⟩⟩)
  · -- `cur`'s end: the left part's copy (`cp1`)
    have h3 : (SBool.cmp .eq .W64 (.var 34) (.var 23)).eval E = true := hc.1
    have h2 : (!(SBool.cmp .ult .W64 nxt4 endS).eval E) = true := hc.2.1
    rw [c3] at h3
    rw [c2] at h2
    have htn' := of_decide_eq_true h3
    have hge : ¬i + 4 < t := by simpa using h2
    obtain ⟨hlfs, hparts', hcnt⟩ := q4_store hS hpre hA hm hwr.2.1 hwr.2.2.2.2.2.2.1
    rw [show i + 4 = cur.length by omega, List.take_length] at hparts' hcnt
    have hcl : ∀ r ∈ q4.born, ∃ n, (r, 0, n) ∈ [((5 : Nat), (0 : Nat), (32 : Nat)), (11, 0, 8)] ∧
        Cfg.sizeAt q4.toCut r ≤ n := by
      intro r hr
      rw [show q4.born = [5, 11] from rfl] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨32, by decide, by decide⟩
      · exact ⟨8, by decide, by decide⟩
    refine Eventually.mono (to_cp hpre hS hcpy hA frameCut_q4 frameCut_cp1 rfl rfl rfl (by decide)
      (by decide) rfl rfl hm hpc okQ4Cp1 hcl (by decide)
      argsQ4Cp1 hlfs hℓ0 hpv e28 e43 e44 hparts' (by decide)
      (by rw [gOf_sv (σ' := σQ4Cp1) (j := 32) (s := add64 (.var 32) (.un (.zext .W8) .W32 (.var 55))) rfl, hcnt])
      (by rw [ev_mul8, hcnt, ofNat_mul8']) fun _ _ h => h) fun st2 h =>
      h.elim (fun h => .inr (.inr (.inr (.inl h)))) fun h => .inr (.inr (.inr (.inr h)))
  · -- the pivot next: its turn (`pv`)
    have h3 : (SBool.cmp .eq .W64 (.var 34) (.var 23)).eval E = false := hc.1
    have h2 : (!(SBool.cmp .ult .W64 nxt4 endS).eval E) = true := hc.2.1
    rw [c3] at h3
    rw [c2] at h2
    have htn' : t ≠ cur.length := of_decide_eq_false h3
    have hge : ¬i + 4 < t := by simpa using h2
    have hpt : pp = t := (ht.resolve_right fun h => htn' h.1).symm
    subst hpt
    have hk' := keeps_leaf hpre hS hA frameCut_q4 hreg.bornVS hm (ww_of_edgeOkF okQ4Pv).1
    have f : ∀ j, j ∈ [43, 44] → gOf σQ4Pv E j = g j := fix_of (by decide)
    have hsc := q4_scan (σ' := σQ4Pv) hS hpre hA hm hwr.2.2.1 hwr.2.2.2.2.2.2.2.1 rfl rfl (by decide)
      (by rw [f 43 (by decide)]; exact e43) (by rw [f 44 (by decide)]; exact e44)
    rw [show i + 4 = pp by omega] at hsc
    obtain ⟨-, -, hcnt⟩ := q4_store hS hpre hA hm hwr.2.2.1 hwr.2.2.2.2.2.2.2.1
    rw [show i + 4 = pp by omega] at hcnt
    have hlr := List.length_eq_length_filter_add (l := cur.take pp) q
    rw [List.length_take, Nat.min_eq_left (by omega)] at hlr
    refine .done _ (.inr (.inr (.inl ⟨rfl, _, to_pv hpre hS hA frameCut_q4 hm hpc okQ4Pv hk' ⟨hsc, ?_⟩⟩)))
    rw [gOf_sv (σ' := σQ4Pv) (j := 57) (s := add64 (add64 (.var 31) (mul8 (add64 (.var 32) (.un (.zext .W8) .W32
        (.var 55)))))
      (.lit 18446744073709551608)) rfl, ev_add, ev_add, ev_mul8, hcnt, ofNat_mul8',
      show (Sym.var 31).eval E = g 31 from rfl, e31,
      show (Sym.lit 18446744073709551608).eval E = BitVec.ofNat 64 18446744073709551608 from rfl,
      addr_add (reg m0 .rdx) (8 * (cur.length - i - 4)),
      show 8 * (cur.length - i - 4) + 8 * ((cur.take pp).filter q).length =
        8 * ((cur.length - 1 - ((cur.take pp).filter fun x => !q x).length) + 1) by omega, sub8']
  · -- the pivot's bounds check: refuted
    refine (panic_false hc.1 ?_).elim
    have hw := cur_word hpre hperm (getD_mem hpv.1)
    show (g 28).toNat < (E.load 4 8 8).toNat
    rw [e28, load_slen hpre rfl hclo.2.2.2.1 hkeep, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hw.2, Nat.mod_eq_of_lt (slen_lt hpre)]
    exact hw.1
  · -- a word left before the scan's end: the single-word loop (`b0`)
    have h2 : (!(SBool.cmp .ult .W64 nxt4 endS).eval E) = false := hc.2.1
    rw [c2] at h2
    have hlt : i + 4 < t := by simpa using h2
    have hk' := keeps_leaf hpre hS hA frameCut_q4 hreg.bornVS hm (ww_of_edgeOkF okQ4B0).1
    have f : ∀ j, j ∈ [22] → gOf σQ4B0 E j = g j := fix_of (by decide)
    exact .done _ (.inr (.inl ⟨_, to_b0 hpre hS hA frameCut_q4 hm hpc okQ4B0 hk'
      ⟨q4_scan (σ' := σQ4B0) hS hpre hA hm hwr.2.2.2.2.1 hwr.2.2.2.2.2.2.2.2 rfl rfl (by decide)
        ((gOf_sv (σ' := σQ4B0) (j := 43) (s := .load 4 0 8) rfl).trans
          (load_sp hpre rfl hclo.2.2.2.1 hkeep))
        ((gOf_sv (σ' := σQ4B0) (j := 44) (s := .load 4 8 8) rfl).trans
          (load_slen hpre rfl hclo.2.2.2.1 hkeep)),
        by rw [gOf_sv (σ' := σQ4B0) (j := 33) (s := endS) rfl, ev_endS e34, f 22 (by decide)]; rfl,
        hlt⟩⟩))

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
