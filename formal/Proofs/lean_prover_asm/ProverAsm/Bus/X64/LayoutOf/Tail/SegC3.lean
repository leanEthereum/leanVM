module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegC2
import ProverAsm.Heavy

/-!
# `layout_of`, directives 353 to 398: one round of the loop over the tables

`round_step`: from the head with `n` tables done, the two calls and the pair's words, to the head with `n + 1`, or after
the sixth to the cut 398.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks Same Al8 leafWord inRegions_one inRegions_nil inRegions_append
  inRegions_perm off_off)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutTables (FormssAt FormssShape)
open ProverAsm.Model.Layout.Verifier (FormRs tablesRs)

set_option linter.unusedSectionVars false

public section

theorem off_at_zero (a : BitVec 64) : off a 0 = a := BitVec.add_zero a

/-- Two headers with the same values have the same bytes. -/
theorem hdr_same {d d' : DataMem} {a p : BitVec 64} {c n : Nat} (h : HdrAt d a c p n) (h' : HdrAt d' a c p n) :
    Same d d' a a 24 := fun i hi ↦ by
  by_cases h1 : i < 8
  · exact same_word h.1 h'.1 i h1
  by_cases h2 : i < 16
  · have : d'.get? (off (off a 8) (i - 8)) = d.get? (off (off a 8) (i - 8)) := same_word h.2.1 h'.2.1 _ (by omega)
    rwa [off_off, show 8 + (i - 8) = i by omega] at this
  · have : d'.get? (off (off a 16) (i - 16)) = d.get? (off (off a 16) (i - 16)) := same_word h.2.2 h'.2.2 _ (by omega)
    rwa [off_off, show 16 + (i - 16) = i by omega] at this

theorem same_append {d d' : DataMem} {a : BitVec 64} {n m : Nat} (h : Same d d' a a n)
    (h' : Same d d' (off a n) (off a n) m) : Same d d' a a (n + m) := fun i hi ↦ by
  by_cases h1 : i < n
  · exact h i h1
  · have : d'.get? (off (off a n) (i - n)) = d.get? (off (off a n) (i - n)) := h' _ (by omega)
    rwa [off_off, show n + (i - n) = i by omega] at this

/-- The open ranges, one by one. -/
theorem opC_mem {a p x : BitVec 64} : InRegions (opC a p) x ↔ InRange (off a 48) 48 x ∨ InRange p 48 x := by
  unfold opC
  rw [← List.singleton_append, inRegions_append, inRegions_one, inRegions_one]

/-- A byte of a range by its place. -/
theorem same_in {d d' : DataMem} {a x : BitVec 64} {n : Nat} (h : Same d d' a a n) (hx : InRange a n x) :
    d'.get? x = d.get? x := by
  have : d'.get? (off a (x - a).toNat) = d.get? (off a (x - a).toNat) := h _ hx
  rwa [show off a (x - a).toNat = x by
    unfold off
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega] at this

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k n : Nat} {σ0 : RtState} {m0 : MachineData}
  {bl hT hp B : List Blk} {P : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

theorem blks_p353 (g : Nat → BitVec 64) : blks (nbT []) p353 g = [(g 95, 48), (g 94, 48)] := rfl
theorem blks_c360 (g : Nat → BitVec 64) : blks (nbT []) c360 g = [(g 95, 48), (g 94, 48)] := rfl
theorem blks_c366 (g : Nat → BitVec 64) : blks (nbT []) c366 g = [(g 95, 48), (g 94, 48)] := rfl

/-- The two headers of the flushes, at a leaf. -/
theorem fw_hdr {A : Cut2} {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hw : fw.all (wordOk [] [] A.toCut A.toCut Sy) = true) {b : BitVec 64} (hr : (A.regions g)[8]? = some (b, 48))
    {s1 s2 : FormssShape} {n1 n2 : Nat} (hF : FwP s1 s2 n1 n2 g) :
    HdrAt st'.data.dmem b s1.buf.cap s1.buf.ptr n1 ∧ HdrAt st'.data.dmem (off b 24) s2.buf.cap s2.buf.ptr n2 := by
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hF
  have w : ∀ w ∈ fw, wordOk [] [] A.toCut A.toCut Sy w = true := List.all_eq_true.mp hw
  have u0 := leafWord hm (w ⟨8, 0, 8, .var 99⟩ (by decide)) hr
  have u1 := leafWord hm (w ⟨8, 8, 8, .var 100⟩ (by decide)) hr
  have u2 := leafWord hm (w ⟨8, 16, 8, .var 101⟩ (by decide)) hr
  have u3 := leafWord hm (w ⟨8, 24, 8, .var 102⟩ (by decide)) hr
  have u4 := leafWord hm (w ⟨8, 32, 8, .var 103⟩ (by decide)) hr
  have u5 := leafWord hm (w ⟨8, 40, 8, .var 104⟩ (by decide)) hr
  rw [off_at_zero] at u0
  refine ⟨⟨v1 ▸ u0, v2 ▸ u1, v3 ▸ u2⟩, v4 ▸ u3, ?_, ?_⟩
  · rw [off_off]
    exact v5 ▸ u4
  · rw [off_off]
    exact v6 ▸ u5

/-- The pair's two headers, at a leaf. -/
theorem pw_hdr {A : Cut2} {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hw : pw.all (wordOk [] [] A.toCut A.toCut Sy) = true) {b : BitVec 64} (hr : (A.regions g)[9]? = some (b, 48)) :
    HdrAt st'.data.dmem b (g 105).toNat (g 106) (g 107).toNat ∧
      HdrAt st'.data.dmem (off b 24) (g 108).toNat (g 109) (g 110).toNat := by
  have w : ∀ w ∈ pw, wordOk [] [] A.toCut A.toCut Sy w = true := List.all_eq_true.mp hw
  have u0 := leafWord hm (w ⟨9, 0, 8, .var 105⟩ (by decide)) hr
  have u1 := leafWord hm (w ⟨9, 8, 8, .var 106⟩ (by decide)) hr
  have u2 := leafWord hm (w ⟨9, 16, 8, .var 107⟩ (by decide)) hr
  have u3 := leafWord hm (w ⟨9, 24, 8, .var 108⟩ (by decide)) hr
  have u4 := leafWord hm (w ⟨9, 32, 8, .var 109⟩ (by decide)) hr
  have u5 := leafWord hm (w ⟨9, 40, 8, .var 110⟩ (by decide)) hr
  rw [off_at_zero] at u0
  refine ⟨⟨u0, u1, u2⟩, u3, ?_, ?_⟩
  · rw [off_off]
    exact u4
  · rw [off_off]
    exact u5

/-- **The round's result from the memories**: `d0` at the head, `d` at the end. All the blocks but the pairs' buffer
have their bytes, the two header pairs have their words, and the new tuples are there. -/
theorem round_facts (hP : Keeps 40 bl P) (hn : n < 6) {g' : Nat → BitVec 64} {d0 d : DataMem} {s1 s2 : FormssShape}
    {came1 came2 : List Blk} (hL : LpP P hT hp B n g d0) (hkg : KG 40 g g') (h90 : g' 90 = g 90) (h91 : g' 91 = g 91)
    (h93 : g' 93 = g 93) (h94 : g' 94 = off (g 94) 48) (h98 : g' 98 = off (g 98) 104) (h97 : g' 97 = off (g 97) 1)
    (hw1 : (g 93).toNat + 288 ≤ 2 ^ 64)
    (hoth : ∀ x, InRegions (hT ++ B ++ (hp ++ bl)) x → ¬ InRange (g 93) 288 x)
    (hag : AgrO ([(g 93, 288)] ++ hp ++ (hT ++ B ++ bl)) (opC (off (g 91) (104 * n)) (off (g 93) (48 * n))) d0 d)
    (hin : ∀ x, InRange (off (off (g 91) (104 * n)) 48) 48 x → InRegions B x)
    (f1 : HdrAt d0 (off (off (g 91) (104 * n)) 48) s1.buf.cap s1.buf.ptr (tablesRs[n]'hn).flushes.push.length)
    (f2 : HdrAt d0 (off (off (off (g 91) (104 * n)) 48) 24) s2.buf.cap s2.buf.ptr (tablesRs[n]'hn).flushes.pull.length)
    (f1' : HdrAt d (off (off (g 91) (104 * n)) 48) s1.buf.cap s1.buf.ptr (tablesRs[n]'hn).flushes.push.length)
    (f2' : HdrAt d (off (off (off (g 91) (104 * n)) 48) 24) s2.buf.cap s2.buf.ptr (tablesRs[n]'hn).flushes.pull.length)
    (hv1 : VecE TupE 24 d (off (g 93) (48 * n)) (coordsRs (tablesRs[n]'hn).flushes.push) came1)
    (hv2 : VecE TupE 24 d (off (off (g 93) (48 * n)) 24) (coordsRs (tablesRs[n]'hn).flushes.pull) came2) :
    LpP P hT (hp ++ (came1 ++ came2)) B (n + 1) g' d := by
  obtain ⟨q1, ⟨q2, q3⟩, q4, q5, q6, q7, q8, q9, q10⟩ := hL
  have hW : Same d0 d (off (off (g 91) (104 * n)) 48) (off (off (g 91) (104 * n)) 48) 48 :=
    same_append (n := 24) (m := 24) (hdr_same f1 f1') (hdr_same f2 f2')
  have i2 : ∀ x, InRange (off (g 93) (48 * n)) 48 x → InRange (g 93) 288 x :=
    fun x hx ↦ part_in hw1 (by omega) (by decide) hx
  have hA : Agr (hT ++ B ++ (hp ++ bl)) d0 d := fun x hx ↦ by
    by_cases h1 : InRange (off (off (g 91) (104 * n)) 48) 48 x
    · exact same_in hW h1
    · refine hag x ?_ fun h ↦ ?_
      · simp only [inRegions_append] at hx ⊢
        tauto
      · rcases opC_mem.mp h with h | h
        · exact h1 h
        · exact hoth x hx (i2 x h)
  subst q10
  refine ⟨hP g g' d0 d hkg (hA.sub fun b hb ↦ ?_) q1, ⟨by rw [h90, h91]; exact q2, ?_⟩, ?_, h93 ▸ q5, h93 ▸ q6, ?_, ?_,
      ?_, ?_⟩
  · exact List.mem_append_right _ (List.mem_append_right _ hb)
  · rw [h91]
    exact arr_agr tableE_movable q3 (c := (g 90).toNat) q2.1 (hA.sub fun b hb ↦ List.mem_append_left _ hb)
  · rw [h93]
    refine arrAt_snoc (n := n) (q4.move pairE_movable (fun i hi ↦ ?_) fun y hy ↦ hA y ?_) (by rw [prs_len]; exact hn) ?_
    · have hi' : i < 48 * n := by
        rw [List.length_take, prs_len] at hi
        omega
      have hx : InRange (off (g 93) 0) (48 * n) (off (g 93) i) := by
        rw [off_at_zero]
        exact inRange_base hi'
      refine hag _ (inRegions_append.mpr (.inl (inRegions_append.mpr (.inl (inRegions_one.mpr
        (inRange_base (by omega))))))) fun h ↦ ?_
      rcases opC_mem.mp h with h | h
      · exact hoth _ (inRegions_append.mpr (.inl (inRegions_append.mpr (.inr (hin _ h)))))
          (inRange_base (by omega))
      · exact part_off hw1 (o := 0) (m := 48 * n) (o' := 48 * n) (m' := 48) (by omega) (by omega) (by omega) (by decide)
          (.inl (by omega)) hx h
    · exact inRegions_append.mpr (.inr (inRegions_append.mpr (.inl hy)))
    · have : prs[n]'(by rw [prs_len]; exact hn) = (coordsRs (tablesRs[n]'hn).flushes.push,
          coordsRs (tablesRs[n]'hn).flushes.pull) := List.getElem_map ..
      rw [this]
      exact ⟨came1, came2, rfl, hv1, hv2⟩
  · rw [h94, q7, off_off, h93, show 48 * n + 48 = 48 * (n + 1) by omega]
  · rw [h98, q8, off_off, h91, show 104 * n + 88 + 104 = 104 * (n + 1) + 88 by omega]
  · rw [h97, show off (g 97) 1 = g 97 + BitVec.ofNat 64 1 from rfl, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega),
      q9]
  · unfold bufT
    rw [h90, h91]

/-- The loop's test. -/
theorem cnt_eq {env : Env}
    (h : (SBool.cmp .eq .W64 (.lit 6) (.bin .add .W64 (.var 97) (.lit 1))).not.eval env = false) :
    (off (env.vars 97) 1).toNat = 6 := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, Bool.not_eq_false', beq_iff_eq] at h
  exact (congrArg BitVec.toNat h).symm

theorem cnt_ne {env : Env} (h : (SBool.cmp .eq .W64 (.lit 6) (.bin .add .W64 (.var 97) (.lit 1))).not.eval env = true) :
    (off (env.vars 97) 1).toNat ≠ 6 := fun h' ↦ by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, Bool.not_eq_true',
      beq_eq_false_iff_ne] at h
  exact h (BitVec.eq_of_toNat_eq h').symm

/-- **One round of the loop.** -/
theorem round_step (e : TailEnv Stp rt S Sc σ0 m0 k) (hF : FromTo Stp rt Sc) (hP : Keeps 40 bl P) (hn : n < 6)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] c353 (fun _ ↦ [(g 93, 288)] ++ hp ++ (hT ++ B ++ bl)) (LpP P hT hp B n) g
      st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ (hp' : List Blk) (g' : Nat → BitVec 64),
      AtO (lz rt S σ0 m0) k (nbT []) [1] (if n + 1 = 6 then c398 else c353)
        (fun _ ↦ [(g' 93, 288)] ++ hp' ++ (hT ++ B ++ bl)) (LpP P hT hp' B (n + 1)) g' st1) ∨ Stp st1) st := by
  have hL := hA.facts
  obtain ⟨-, ⟨q2, -⟩, -, -, -, q7, -, q9, q10⟩ := hL
  obtain ⟨s1, s2, hx, g1, hsub, -, f1, f2, b1, b2, hA1⟩ := open_step e hn hA
  have e72 : off (off (g 91) (104 * n)) 72 = off (off (off (g 91) (104 * n)) 48) 24 := by rw [off_off _ 48 24]
  rw [e72] at f2
  obtain ⟨-, σh, Hh⟩ := hA.p
  have m1 : (g 93, 288) ∈ [(g 93, 288)] ++ hp ++ (hT ++ B ++ bl) :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))
  have m2 : (g 91, 104 * (g 90).toNat) ∈ [(g 93, 288)] ++ hp ++ (hT ++ B ++ bl) := by
    subst q10
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hap : Apart (g 93) 288 (g 91) (104 * (g 90).toNat) := by
    have hpw := (Hh.live.pairwise_iff (fun h ↦ by unfold Apart at h ⊢; omega)).mp Hh.apart.2.1
    refine (List.pairwise_append.mp (List.pairwise_append.mp hpw).1).2.2 (g 93, 288) (List.mem_append_left _
      (List.mem_singleton_self _)) (g 91, 104 * (g 90).toNat) ?_
    subst q10
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨-, i1, i2⟩ := opC_in Hh m1 m2 hap q2.1 hn
  have iB : ∀ x, InRange (off (off (g 91) (104 * n)) 48) 48 x → InRegions B x := fun x hx ↦ by
    rw [q10]
    exact inRegions_one.mpr (i1 x hx)
  have hoth : ∀ x, InRegions (hT ++ B ++ (hp ++ bl)) x → ¬ InRange (g 93) 288 x := fun x hx h ↦
    Hh.off_other (l := hT ++ B ++ (hp ++ bl)) (r := [(g 93, 288)]) (List.perm_iff_count.mpr fun y ↦ by
      simp only [List.count_append]; omega) hx (inRegions_one.mpr h)
  set a := off (g 91) (104 * n) with ha
  set p := off (g 93) (48 * n) with hpp
  have w1 := Hh.wrap m1
  obtain ⟨⟨kg, eq1, e95, -⟩, hf⟩ := hA1.facts
  have opR : ∀ x, InRegions (opC a p) x → InRegions ([(g 93, 288)] ++ hp ++ (B ++ bl)) x := fun x h ↦ by
    rcases opC_mem.mp h with h | h
    · exact inRegions_append.mpr (.inr (inRegions_append.mpr (.inl (iB x h))))
    · exact inRegions_append.mpr (.inl (inRegions_append.mpr (.inl (inRegions_one.mpr (i2 x h)))))
  have hop1 : blks (nbT []) p353 g1 = opC a p := by
    rw [blks_p353, e95, eq1 94 (by decide), q7]
    rfl
  -- the first call
  refine Eventually.bind (p := fun st1 ↦ (∃ came1 g2, AtO (lz rt S σ0 m0) k (nbT []) [1] c360
    (fun _ ↦ came1 ++ ([(g 93, 288)] ++ hp ++ (hT ++ B ++ bl))) (fun G d ↦ (∀ i < 105, G i = g1 i) ∧
      AgrO ([(g 93, 288)] ++ hp ++ (hT ++ B ++ bl)) (opC a p) st.data.dmem d ∧
      VgP 105 (coordsRs (tablesRs[n]'hn).flushes.push) came1 G d) g2 st1) ∨ Stp st1) ?_ fun st1 h1 ↦ ?_
  · refine At2.walk e.hp hA1 (cuts := []) (jt := J) w353 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    have hw := (fw_hdr hm wd353 (b := off a 48) (by rw [← e95]; rfl) hf).1
    exact from_call (o := 488) (j := 105) (ps := 100) (ns := 101) (L := hT) (R := [(g 93, 288)] ++ hp ++ (B ++ bl)) e
      hF hA1 hop1 hm hpc (by decide +kernel) ck353 (by decide) (by decide) rg353.1 rg353.2 ed353 hf.2.1 hf.2.2.1
      ⟨_, List.getElem_mem hn, .inl rfl⟩ f1 hw (List.perm_iff_count.mpr fun y ↦ by
        simp only [List.count_append]; omega) (fun b hb ↦ hsub b (b1 b hb)) opR
  rcases h1 with ⟨came1, g2, hA2⟩ | hs
  swap
  · exact .done _ (.inr hs)
  obtain ⟨j2, ag2, vg1⟩ := hA2.facts
  have hf2 : FwP s1 s2 (tablesRs[n]'hn).flushes.push.length (tablesRs[n]'hn).flushes.pull.length g2 := by
    unfold FwP
    rw [j2 99 (by decide), j2 100 (by decide), j2 101 (by decide), j2 102 (by decide), j2 103 (by decide),
      j2 104 (by decide)]
    exact hf
  have e95' : g2 95 = off a 48 := (j2 95 (by decide)).trans e95
  have hop2 : blks (nbT []) c360 g2 = opC a p := by
    rw [blks_c360, e95', j2 94 (by decide), eq1 94 (by decide), q7]
    rfl
  have hb8 : (c360.regions g2)[8]? = some (off a 48, 48) := by rw [← e95']; rfl
  have hTq : ∀ x, InRegions hT x → ¬ InRegions (opC a p) x := fun x hx h ↦
    Hh.off_other (l := hT) (r := [(g 93, 288)] ++ hp ++ (B ++ bl)) (List.perm_iff_count.mpr fun y ↦ by
      simp only [List.count_append]; omega) hx (opR x h)
  have hTm : ∀ b ∈ hT, b ∈ [(g 93, 288)] ++ hp ++ (hT ++ B ++ bl) := fun b hb ↦
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hb))
  have f2' : FormssAt st1.data.dmem (off (off a 48) 24) (tablesRs[n]'hn).flushes.pull s2 := by
    have hw := (fw_hdr hA2.m wdS360 hb8 hf2).2
    exact formss_words f2 hw.1 hw.2.1 hw.2.2 (ag2.sub (fun b hb ↦ hTm b (hsub b (b2 b hb))) fun x ⟨b, hb, hx⟩ ↦
      hTq x ⟨b, hsub b (b2 b hb), hx⟩)
  -- the second call
  refine Eventually.bind (p := fun st2 ↦ (∃ came2 g3, AtO (lz rt S σ0 m0) k (nbT []) [1] c366
    (fun _ ↦ came2 ++ (came1 ++ ([(g 93, 288)] ++ hp ++ (hT ++ B ++ bl)))) (fun G d ↦ (∀ i < 108, G i = g2 i) ∧
      AgrO (came1 ++ ([(g 93, 288)] ++ hp ++ (hT ++ B ++ bl))) (opC a p) st1.data.dmem d ∧
      VgP 108 (coordsRs (tablesRs[n]'hn).flushes.pull) came2 G d) g3 st2) ∨ Stp st2) ?_ fun st2 h2 ↦ ?_
  · refine At2.walk e.hp hA2 (cuts := []) (jt := J) w360 ⟨rfl, trivial⟩ ⟨fun st2 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    exact from_call (o := 592) (j := 108) (ps := 103) (ns := 104) (L := hT)
      (R := came1 ++ ([(g 93, 288)] ++ hp ++ (B ++ bl))) e hF hA2 hop2 hm hpc (by decide +kernel) ck360 (by decide)
      (by decide) rg360.1 rg360.2 ed360 hf2.2.2.2.2.1 hf2.2.2.2.2.2 ⟨_, List.getElem_mem hn, .inr rfl⟩ f2'
      (fw_hdr hm wd360 hb8 hf2).2 (List.perm_iff_count.mpr fun y ↦ by simp only [List.count_append]; omega)
      (fun b hb ↦ hsub b (b2 b hb)) fun x h ↦ inRegions_append.mpr (.inr (opR x h))
  rcases h2 with ⟨came2, g3, hA3⟩ | hs
  swap
  · exact .done _ (.inr hs)
  obtain ⟨j3, ag3, vg2⟩ := hA3.facts
  have j13 : ∀ i < 105, g3 i = g1 i := fun i hi ↦ (j3 i (by omega)).trans (j2 i hi)
  have hf3 : FwP s1 s2 (tablesRs[n]'hn).flushes.push.length (tablesRs[n]'hn).flushes.pull.length g3 := by
    unfold FwP
    rw [j13 99 (by decide), j13 100 (by decide), j13 101 (by decide), j13 102 (by decide), j13 103 (by decide),
      j13 104 (by decide)]
    exact hf
  have hb8 : (c366.regions g3)[8]? = some (off a 48, 48) := by rw [← e95, ← j13 95 (by decide)]; rfl
  have h94 : g3 94 = p := (j13 94 (by decide)).trans ((eq1 94 (by decide)).trans q7)
  have hb9 : (c366.regions g3)[9]? = some (p, 48) := by rw [← h94]; rfl
  have hop3 : blks (nbT []) c366 g3 = opC a p := by
    rw [blks_c366, j13 95 (by decide), e95, h94]
    rfl
  have kg3 : KG 40 g g3 := kg.trans fun j _ hj ↦ j13 j (by omega)
  -- the closing edge
  have close : ∀ {X : Cut2} {σs : List (Nat × Sym)} {Sy : SState} {st3 : MachineState}, eCk
      [] σs c366 X Sy limP = true →
      (∀ g, blks (nbT []) X g = []) → Match (c366.envAt k g3 st2.data) Sy st3.data → st3.pc = Host.addrOf (k + X.i) →
      (pw ++ fw).all (wordOk [] [] c366.toCut c366.toCut Sy) = true → newG σs [] [] = true →
      gOf σs (c366.envAt k g3 st2.data) 90 = g3 90 → gOf σs (c366.envAt k g3 st2.data) 91 = g3 91 →
      gOf σs (c366.envAt k g3 st2.data) 93 = g3 93 → gOf σs (c366.envAt k g3 st2.data) 94 = off (g 94) 48 →
      gOf σs (c366.envAt k g3 st2.data) 98 = off (g 98) 104 → gOf σs (c366.envAt k g3 st2.data) 97 = off (g 97) 1 →
      ∃ (hp' : List Blk) (g' : Nat → BitVec 64), AtO (lz rt S σ0 m0) k (nbT []) [1] X
        (fun _ ↦ [(g' 93, 288)] ++ hp' ++ (hT ++ B ++ bl)) (LpP P hT hp' B (n + 1)) g' st3 := by
    intro X σs Sy st3 hck hX hm hpc hw hng h90 h91 h93 h94' h98 h97
    have hk := bAnd hck
    rw [List.all_append] at hw
    obtain ⟨hwp, hwf⟩ := bAnd hw
    have e93 : gOf σs (c366.envAt k g3 st2.data) 93 = g 93 := h93.trans ((j13 93 (by decide)).trans (eq1 93
        (by decide)))
    refine ⟨hp ++ (came1 ++ came2), _, AtO.edge (B := X) (σs := σs) e.ok hA3 hm hpc hk.1 hk.2 fun σ H ↦ ?_⟩
    rw [hX, e93]
    rw [hop3] at H
    refine H.move (List.perm_iff_count.mpr fun y ↦ by simp only [List.count_append]; omega) opIn_nil fun d hd ↦ ?_
    have hd' : Agr (came2 ++ (came1 ++ ([(g 93, 288)] ++ hp ++ (hT ++ B ++ bl)))) st3.data.dmem d := fun x hx ↦
      hd x (by simp only [inRegions_append] at hx ⊢; tauto) fun h ↦ (inRegions_nil h).elim
    obtain ⟨-, r2, r3⟩ := H.box _ fun _ _ _ ↦ rfl
    have hc1 : ∀ x, InRegions came1 x → ¬ InRegions (opC a p) x := fun x hx h ↦
      H.off_other (l := came1) (r := came2 ++ ([(g 93, 288)] ++ hp ++ (hT ++ B ++ bl))) (List.perm_iff_count.mpr
        fun y ↦ by simp only [List.count_append]; omega) hx (by
          have := opR x h
          simp only [inRegions_append] at this ⊢
          tauto)
    have mvH : ∀ {b : BitVec 64} {c m : Nat} {q : BitVec 64}, (∀ i < 24, InRegions (opC a p) (off b i)) →
        HdrAt st3.data.dmem b c q m → HdrAt d b c q m := fun {b c m q} hb h ↦
      h.move fun i hi ↦ hd' _ (inRegions_append.mpr (.inr (inRegions_append.mpr (.inr (by
        have := opR _ (hb i hi)
        simp only [inRegions_append] at this ⊢
        tauto)))))
    have o1 : ∀ i < 48, InRegions (opC a p) (off (off a 48) i) := fun i hi ↦
      opC_mem.mpr (.inl (inRange_base hi))
    have o2 : ∀ i < 48, InRegions (opC a p) (off p i) := fun i hi ↦
      opC_mem.mpr (.inr (inRange_base hi))
    have up : ∀ {b : BitVec 64}, (∀ i < 48, InRegions (opC a p) (off b i)) →
        ∀ i < 24, InRegions (opC a p) (off (off b 24) i) := fun {b} h i hi ↦ by
      rw [off_off]
      exact h _ (by omega)
    obtain ⟨z1, z2⟩ := fw_hdr hm hwf hb8 hf3
    obtain ⟨z3, z4⟩ := pw_hdr hm hwp hb9
    refine round_facts hP hn hA.facts (kg3.trans fun j _ hj ↦ gOf_low hng hj) ?_ ?_ e93 h94' h98 h97 w1 hoth ?_ iB
      (formss_hdr f1).1 (formss_hdr f2).1 (mvH (fun i hi ↦ o1 i (by omega)) z1) (mvH (up o1) z2) ?_ ?_
    · exact h90.trans ((j13 90 (by decide)).trans (eq1 90 (by decide)))
    · exact h91.trans ((j13 91 (by decide)).trans (eq1 91 (by decide)))
    · exact ag2.trans fun x hx hn ↦ (hd' x (inRegions_append.mpr (.inr (inRegions_append.mpr (.inr hx))))).trans
        (r2 x (inRegions_append.mpr (.inr hx)) hn)
    · have hl : (g3 107).toNat = (coordsRs (tablesRs[n]'hn).flushes.push).length := by
        rw [j3 107 (by decide)]
        exact vg1.2
      refine ⟨_, _, hl ▸ mvH (fun i hi ↦ o2 i (by omega)) z3, ?_⟩
      rw [j3 105 (by decide), j3 106 (by decide)]
      exact vg1.1.move tupE_movable fun y hy ↦ (hd' y (inRegions_append.mpr (.inr (inRegions_append.mpr
        (.inl hy))))).trans (r2 y (inRegions_append.mpr (.inl hy)) (hc1 y hy))
    · exact ⟨_, _, r3.2 ▸ mvH (up o2) z4, r3.1.move tupE_movable fun y hy ↦
        hd' y (inRegions_append.mpr (.inl hy))⟩
  have hg97 : g3 97 = g 97 := (j13 97 (by decide)).trans (eq1 97 (by decide))
  have hn1 : (off (g3 97) 1).toNat = n + 1 := by
    rw [hg97, show off (g 97) 1 = g 97 + BitVec.ofNat 64 1 from rfl, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega),
        q9]
  have e94 : off (g3 94) 48 = off (g 94) 48 := congrArg (off · 48) ((j13 94 (by decide)).trans (eq1 94 (by decide)))
  have e98 : off (g3 95) 144 = off (g 98) 104 := by
    rw [j13 95 (by decide), e95, hA.facts.2.2.2.2.2.2.1, off_off, off_off, off_off]
  refine At2.walk e.hp hA3 (cuts := [353, 398]) (jt := J) w366 ⟨trivial, trivial, trivial⟩ ⟨fun st3 ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st3 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h6 : ¬ n + 1 = 6 := fun h ↦ cnt_ne hc.1 (h ▸ hn1)
    rw [ite_eq_right h6]
    exact .done _ (.inl (close ck366a (fun _ ↦ rfl) hm hpc w366a (by decide) rfl rfl rfl e94 e98
      (congrArg (off · 1) hg97)))
  · have h6 : n + 1 = 6 := hn1.symm.trans (cnt_eq (env := c366.envAt k g3 st2.data) hc.1)
    rw [ite_eq_left h6]
    exact .done _ (.inl (close ck366b (fun _ ↦ rfl) hm hpc w366b (by decide) rfl rfl rfl e94 e98
      (congrArg (off · 1) hg97)))

/-- **The loop**, from `n` tables done to its end. -/
theorem loop_step (e : TailEnv Stp rt S Sc σ0 m0 k) (hF : FromTo Stp rt Sc) (hP : Keeps 40 bl P) :
    ∀ (j n : Nat) (hp : List Blk) (g : Nat → BitVec 64) (st : MachineState), n + j = 5 →
      AtO (lz rt S σ0 m0) k (nbT []) [1] c353 (fun _ ↦ [(g 93, 288)] ++ hp ++ (hT ++ B ++ bl)) (LpP P hT hp B n) g st →
      Eventually (step1 Host.exe) (fun st1 ↦ (∃ (hp' : List Blk) (g' : Nat → BitVec 64),
        AtO (lz rt S σ0 m0) k (nbT []) [1] c398 (fun _ ↦ [(g' 93, 288)] ++ hp' ++ (hT ++ B ++ bl))
          (LpP P hT hp' B 6) g' st1) ∨ Stp st1) st
  | 0, n, _, _, _, hj, hA => by
    obtain rfl : n = 5 := by omega
    exact round_step e hF hP (by decide) hA
  | j + 1, n, _, _, _, hj, hA => by
    refine Eventually.bind (round_step e hF hP (n := n) (by omega) hA) fun st1 h ↦ ?_
    rcases h with ⟨hp', g', hB⟩ | h
    · rw [ite_eq_right (by omega)] at hB
      exact loop_step e hF hP j (n + 1) hp' g' st1 (by omega) hB
    · exact .done _ (.inr h)

end

#guard_axioms round_facts
#guard_axioms loop_step

end ProverAsm.Bus.X64.LayoutOf.Tail
