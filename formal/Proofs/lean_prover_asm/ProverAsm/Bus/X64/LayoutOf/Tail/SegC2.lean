module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegC1
public import ProverAsm.Bus.X64.LayoutOf.Tail.Open
import ProverAsm.Heavy

/-!
# `layout_of`, directives 353 to 366: the coordinates of one table

`open_step`: the table's flushes and the pair's place open, the six words of the flushes known. `from_step`: a call of
`from_iter`. The state between is `OpP`: outside the two ranges the blocks have the bytes that they had at the loop's
head.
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

@[expose] public section

/-- The open ranges: the flushes of the table at `a`, the place `p` of the pair. -/
def opC (a p : BitVec 64) : List Blk := [(off a 48, 48), (p, 48)]

/-- **A round of the loop**, its places open: `g0` the ghosts and `d0` the memory at the head. -/
def OpP (bl : List Blk) (a p : BitVec 64) (g0 : Nat → BitVec 64) (d0 : DataMem) (g : Nat → BitVec 64) (d : DataMem) :
    Prop :=
  KG 40 g0 g ∧ (∀ j ∈ [90, 91, 93, 94, 97], g j = g0 j) ∧ g 95 = off a 48 ∧ AgrO bl (opC a p) d0 d

/-- The words of the two headers. -/
def FwP (s1 s2 : FormssShape) (n1 n2 : Nat) (g : Nat → BitVec 64) : Prop :=
  (g 99).toNat = s1.buf.cap ∧ g 100 = s1.buf.ptr ∧ (g 101).toNat = n1 ∧ (g 102).toNat = s2.buf.cap ∧
    g 103 = s2.buf.ptr ∧ (g 104).toNat = n2

/-- A `Vec<Vec<Coord>>` whose header is the ghosts from `j` on. -/
def VgP (j : Nat) (css : Css) (hb : List Blk) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  BufAt TupE 24 d (g j).toNat (g (j + 1)) css hb ∧ (g (j + 2)).toNat = css.length

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k n : Nat} {σ0 : RtState} {m0 : MachineData}
  {bl hT hp B : List Blk} {P : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- The two ranges are parts of their blocks. -/
theorem opC_in {z : Pm} {bl : List Blk} {op : List Blk} {Q : DataMem → Prop} {σ : RtState} {d : MachineData}
    {q pT : BitVec 64} {cap : Nat} (H : HeldO z bl op Q σ d) (h1 : (q, 288) ∈ bl) (h2 : (pT, 104 * cap) ∈ bl)
    (hap : Apart q 288 pT (104 * cap)) (hc : 6 ≤ cap) (hn : n < 6) :
    OpIn bl (opC (off pT (104 * n)) (off q (48 * n))) ∧
      (∀ x, InRange (off (off pT (104 * n)) 48) 48 x → InRange pT (104 * cap) x) ∧
      ∀ x, InRange (off q (48 * n)) 48 x → InRange q 288 x := by
  have w1 := H.wrap h1
  have w2 := H.wrap h2
  simp only at w1 w2
  have i1 : ∀ x, InRange (off (off pT (104 * n)) 48) 48 x → InRange pT (104 * cap) x := fun x hx ↦ by
    rw [off_off] at hx
    exact part_in w2 (by omega) (by decide) hx
  have i2 : ∀ x, InRange (off q (48 * n)) 48 x → InRange q 288 x := fun x hx ↦ part_in w1 (by omega) (by decide) hx
  have v1 : NoWrap (off (off pT (104 * n)) 48) 48 := by
    rw [off_off]
    exact part_wrap w2 (by omega) (by decide)
  have v2 : NoWrap (off q (48 * n)) 48 := part_wrap w1 (by omega) (by decide)
  refine ⟨⟨fun r hr ↦ ?_, List.pairwise_pair.mpr ?_⟩, i1, i2⟩
  · simp only [opC, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨Nat.succ_pos 47, v1, fun x hx ↦ ⟨_, h2, i1 x hx⟩⟩
    · exact ⟨Nat.succ_pos 47, v2, fun x hx ↦ ⟨_, h1, i2 x hx⟩⟩
  · refine apart_of_disjoint v1 v2 (Nat.succ_pos 47) (Nat.succ_pos 47) fun x hx hx' ↦ ?_
    have := ProverAsm.Bus.X64.LayoutOf.Body.apart_no_byte (b := (q, 288)) (b' := (pT, 104 * cap)) w1 w2 hap (i2 x hx')
    exact this (i1 x hx)

/-- **The table and the pair's place open.** -/
theorem open_step (e : TailEnv Stp rt S Sc σ0 m0 k) (hn : n < 6)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] c353 (fun _ ↦ [(g 93, 288)] ++ hp ++ (hT ++ B ++ bl)) (LpP P hT hp B n) g
      st) :
    ∃ (s1 s2 : FormssShape) (hx : List Blk) (g1 : Nat → BitVec 64), (∀ b ∈ hx, b ∈ hT) ∧
      TableE st.data.dmem (off (g 91) (104 * n)) (tablesRs[n]'hn) hx ∧
      FormssAt st.data.dmem (off (off (g 91) (104 * n)) 48) (tablesRs[n]'hn).flushes.push s1 ∧
      FormssAt st.data.dmem (off (off (g 91) (104 * n)) 72) (tablesRs[n]'hn).flushes.pull s2 ∧
      (∀ b ∈ s1.blocks, b ∈ hx) ∧ (∀ b ∈ s2.blocks, b ∈ hx) ∧
      AtO (lz rt S σ0 m0) k (nbT []) [1] p353 (fun _ ↦ [(g 93, 288)] ++ hp ++ (hT ++ B ++ bl))
        (fun g' d ↦ OpP ([(g 93, 288)] ++ hp ++ (hT ++ B ++ bl)) (off (g 91) (104 * n)) (off (g 93) (48 * n)) g
          st.data.dmem g' d ∧ FwP s1 s2 (tablesRs[n]'hn).flushes.push.length
              (tablesRs[n]'hn).flushes.pull.length g') g1 st
        := by
  obtain ⟨q1, ⟨q2, q3⟩, q4, q5, q6, q7, q8, q9, q10⟩ := hA.facts
  obtain ⟨h1, hx, h2, rfl, -, hE, -⟩ := arrAt_get q3 (n := n) hn
  obtain ⟨s1, s2, f1, f2, b1, b2⟩ := table_flushes hE
  subst q10
  set BL := [(g 93, 288)] ++ hp ++ (h1 ++ (hx ++ h2) ++ bufT g ++ bl) with hBL
  have m1 : (g 93, 288) ∈ BL := List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))
  have m2 : (g 91, 104 * (g 90).toNat) ∈ BL := List.mem_append_right _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_singleton_self _)))
  -- the first edge: the regions
  have hk := bAnd cko
  have e95 : gOf σo (c353.envAt k g st.data) 95 = off (off (g 91) (104 * n)) 48 := by
    show BinOp.apply .sub .W64 (g 98) (BitVec.ofNat 64 40) = _
    rw [q8, off_off]
    simp only [BinOp.apply, low_W64, ext_W64, off]
    rw [show 104 * n + 88 = 104 * n + 48 + 40 by omega, BitVec.ofNat_add (104 * n + 48) 40, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hA1 : AtO (lz rt S σ0 m0) k (nbT []) [1] o353 (fun _ ↦ BL)
      (OpP BL (off (g 91) (104 * n)) (off (g 93) (48 * n)) g st.data.dmem) (gOf σo (c353.envAt k g st.data)) st := by
    refine AtO.edge (B := o353) (σs := σo) e.ok hA hA.m hA.pc hk.1 hk.2 fun σ H ↦ ?_
    have hop : blks (nbT []) o353 (gOf σo (c353.envAt k g st.data)) = opC (off (g 91) (104 * n)) (off (g 93)
        (48 * n)) := by
      show [(gOf σo (c353.envAt k g st.data) 95, 48), (g 94, 48)] = _
      rw [e95, q7]
      rfl
    rw [hop]
    have hap : Apart (g 93) 288 (g 91) (104 * (g 90).toNat) := by
      have hpw := (H.live.pairwise_iff (fun h ↦ by unfold Apart at h ⊢; omega)).mp H.apart.2.1
      exact (List.pairwise_append.mp (List.pairwise_append.mp hpw).1).2.2 _ (List.mem_append_left _
        (List.mem_singleton_self _)) _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
    exact H.move .rfl (opC_in H m1 m2 hap q2.1 hn).1 fun d hd ↦ ⟨fun j _ hj ↦ gOf_low (by decide) hj, by
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> rfl, e95, hd⟩
  -- the second: the words as ghosts
  generalize gOf σo (c353.envAt k g st.data) = g1 at hA1
  obtain ⟨-, σ1, H1⟩ := hA1.p
  obtain ⟨p1, p2, p3, p4⟩ := H1.box _ fun _ _ _ ↦ rfl
  have hk := bAnd ckld
  have hA2 : AtO (lz rt S σ0 m0) k (nbT []) [1] o353 (fun _ ↦ BL)
      (OpP BL (off (g 91) (104 * n)) (off (g 93) (48 * n)) g st.data.dmem) (gOf σld (o353.envAt k g1 st.data)) st := by
    refine AtO.edge (B := o353) (σs := σld) e.ok hA1 hA1.m hA1.pc hk.1 hk.2 fun σ H ↦ ?_
    refine H.move .rfl H.opn fun d hd ↦ ?_
    obtain ⟨r1, r2, r3, r4⟩ := H.box d hd
    exact ⟨r1.trans fun j _ hj ↦ gOf_low (by decide) hj, fun j hj ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact r2 _ (by decide), r3, r4⟩
  have hb8 : (o353.envAt k g1 st.data).base 8 = off (off (g 91) (104 * n)) 48 := by
    rw [← p3]
    exact Env.base_eq (env := o353.envAt k g1 st.data) (n := 48) rfl
  obtain ⟨u0, u1, u2⟩ := (formss_hdr f1).1
  obtain ⟨u3, u4, u5⟩ := (formss_hdr f2).1
  have u0 : UsizeAt st.data.dmem (off (off (off (g 91) (104 * n)) 48) 0) s1.buf.cap := by
    rwa [show ∀ a : BitVec 64, off a 0 = a from BitVec.add_zero]
  have e72 : off (off (g 91) (104 * n)) 72 = off (off (off (g 91) (104 * n)) 48) 24 := by rw [off_off _ 48 24]
  rw [e72] at u3
  rw [e72, off_off] at u4 u5
  have hF : FwP s1 s2 (tablesRs[n]'hn).flushes.push.length (tablesRs[n]'hn).flushes.pull.length
      (gOf σld (o353.envAt k g1 st.data)) :=
    ⟨load_of hb8 u0, BitVec.eq_of_toNat_eq (load_of hb8 u1), load_of hb8 u2, load_of hb8 u3,
      BitVec.eq_of_toNat_eq (load_of hb8 u4), load_of hb8 u5⟩
  generalize gOf σld (o353.envAt k g1 st.data) = g2 at hA2 hF
  obtain ⟨-, σ2, H2⟩ := hA2.p
  obtain ⟨-, -, p3', -⟩ := H2.box _ fun _ _ _ ↦ rfl
  have hb8' : (o353.envAt k g2 st.data).base 8 = off (off (g 91) (104 * n)) 48 := by
    rw [← p3']
    exact Env.base_eq (env := o353.envAt k g2 st.data) (n := 48) rfl
  refine ⟨s1, s2, hx, g2, fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb), hE, f1, f2, b1, b2, ?_⟩
  have hA3 : AtO (lz rt S σ0 m0) k (nbT []) [1] p353 (fun _ ↦ BL)
      (OpP BL (off (g 91) (104 * n)) (off (g 93) (48 * n)) g st.data.dmem) g2 st :=
    AtO.reword (A := o353) hA2 p353.words fun w hw ↦ by
      have hw' : w ∈ o353.words ∨ w ∈ fw := by
        have : ∀ w ∈ p353.words, w ∈ o353.words ∨ w ∈ fw := by decide +kernel
        exact this w hw
      refine hw'.imp_right fun h ↦ ?_
      obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hF
      simp only [fw, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨rfl, ?_⟩ <;> simp only [hb8']
      · exact v1.symm ▸ u0
      · exact (congrArg BitVec.toNat v2).symm ▸ u1
      · exact v3.symm ▸ u2
      · exact v4.symm ▸ u3
      · exact (congrArg BitVec.toNat v5).symm ▸ u4
      · exact v6.symm ▸ u5
  refine ⟨hA3.pc, hA3.fixed, hA3.wf, hA3.m, hA3.kept, hA3.frame, hA3.outer, hA3.born, hA3.p.1, σ2, ?_⟩
  exact H2.move .rfl H2.opn fun d hd ↦ ⟨H2.box d hd, hF⟩

/-- **A call of `from_iter`** at the cut `A` with the ranges `op` open: the tuples `fss` with the header at `ah`, the
result in the slot `o` of the frame, whose words are the ghosts from `j` on. The blocks `L` have what the function
reads, and the open ranges are in the others, `R`. -/
theorem from_call (e : TailEnv Stp rt S Sc σ0 m0 k) (hF : FromTo Stp rt Sc) {A B : Cut2} {BL L R op : List Blk}
    {PA : (Nat → BitVec 64) → DataMem → Prop} {Sy : SState} {st1 : MachineState} {o j ps ns : Nat} {ah : BitVec 64}
    {fss : List (List FormRs)} {s : FormssShape}
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] A (fun _ ↦ BL) PA g st) (hop : blks (nbT []) A g = op)
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call fromLabel B.i))
    (hr : rsOk 912 (nbT []) A = true)
    (hck : kCk [] [] [] [(0, o, j), (0, o + 8, j + 1), (0, o + 16, j + 2)] A B Sy limF [(0, o, o + 24)] = true)
    (ho : 8 ≤ o) (ho' : o + 24 ≤ 912) (hrdi : Sy.reg .rdi = some (.ptr 0 (o : Int))) (hrsi : Sy.reg .rsi = some
        (.var ps))
    (hrdx : Sy.reg .rdx = some (endE ps ns)) (hps : g ps = s.buf.ptr) (hns : (g ns).toNat = fss.length)
    (hfs : ∃ t ∈ tablesRs, fss = t.flushes.push ∨ fss = t.flushes.pull) (hE : FormssAt st.data.dmem ah fss s)
    (hw : HdrAt st1.data.dmem ah s.buf.cap s.buf.ptr fss.length) (hp : BL.Perm (L ++ R)) (hL : ∀ b ∈ s.blocks, b ∈ L)
    (hR : ∀ x, InRegions op x → InRegions R x) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ came g', AtO (lz rt S σ0 m0) k (nbT []) [1] B (fun _ ↦ came ++ BL)
      (fun G d ↦ (∀ i < j, G i = g i) ∧ AgrO BL op st.data.dmem d ∧ VgP j (coordsRs fss) came G d) g' st2) ∨ Stp st2)
      st1 := by
  have hb0 := hA.b0 hr
  have hk := bAnd hck
  have rdi : reg st1.data .rdi = off (lz rt S σ0 m0).base o := reg_ptr hm o hrdi hb0
  have rsi : reg st1.data .rsi = s.buf.ptr := (hm.regs .rsi _ hrsi).trans hps
  have rdx : reg st1.data .rdx = off s.buf.ptr (24 * fss.length) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx, end_eval (l := fss.length) hns]
    exact congrArg (off · _) hps
  have hlim : ∀ {a}, InLim (A.envAt k g st.data) [(0, o, o + 24)] a ↔ InRange (off (lz rt S σ0 m0).base o) 24 a :=
    e.lim (o := o) (n := 24) hA hr ho' (Nat.succ_pos 23)
  -- the state as a snapshot
  have hS : AtO (lz rt S σ0 m0) k (nbT []) [1] A (fun _ ↦ BL) (fun G d ↦ G = g ∧ AgrO BL op st.data.dmem d) g st := by
    obtain ⟨hwr, σ, H⟩ := hA.p
    refine ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hwr, σ, H.move .rfl H.opn fun d hd ↦
      ⟨rfl, ?_⟩⟩
    rw [hop] at hd
    exact hd
  have hin : ∀ {b x}, b ∈ s.blocks → InRange b.1 b.2 x → InRegions L x := fun hb hx ↦ ⟨_, hL _ hb, hx⟩
  refine (AtO.callK (B := B) (P' := fun came G d ↦ (∀ i < j, G i = g i) ∧ AgrO BL op st.data.dmem d ∧
    VgP j (coordsRs fss) came G d) e.ok hS hm hpc (hF fss s) hk.1 hk.2 e.hS (gv := []) (rest := BL) .rfl (fun a h ↦ ?_)
    (fun hsp b hb ↦ ?_) (List.pairwise_singleton _ _) (fun a ha ↦ ?_)
    (fun a ha ↦ e.mine ho' (Nat.succ_pos 23) (hlim.mp ha)) (fun σ H hsp ↦ ?_)
    fun σ came d2 H hq hs hn' d' hd' ↦ ?_)
  · rw [hop] at h
    exact (inRegions_perm hp).mpr (inRegions_append.mpr (.inr (hR a h)))
  · obtain rfl := List.mem_singleton.mp hb
    exact e.ob hsp (o := o) ho ho' (Nat.succ_pos 23) rdi
  · exact hlim.mpr ((congrArg (InRange · 24 a) rdi).mp (inRegions_one.mp ha))
  · obtain ⟨-, hag⟩ := H.box _ fun _ _ _ ↦ rfl
    refine ⟨hfs, (congrArg (·.toNat % 16) hsp).trans e.base_al.1, rsi, rdx, ⟨ah, ?_⟩, fun b hb ↦
      H.block (hp.mem_iff.mpr (List.mem_append_left _ (hL b hb))), fun x ⟨b, hb, hx⟩ ↦ ?_⟩
    · refine formss_words hE hw.1 hw.2.1 hw.2.2 (hag.sub (fun b hb ↦ hp.mem_iff.mpr (List.mem_append_left _ (hL b hb)))
        fun a ⟨b, hb, ha⟩ h ↦ H.off_other hp (hin hb ha) (hR a h))
    · have hb' : InRegions BL x := (inRegions_perm hp).mpr (inRegions_append.mpr (.inl (hin hb hx)))
      obtain ⟨c1, c2⟩ := H.quiet e.ok hsp e.hS hb'
      exact ⟨c1, fun h ↦ c2 (e.mine ho' (Nat.succ_pos 23) ((congrArg (InRange · 24 x) rdi).mp h))⟩
  · obtain ⟨cap, p, hh, hbuf⟩ := hq
    rw [rdi] at hh
    obtain ⟨-, hag⟩ := H.box _ fun _ _ _ ↦ rfl
    have hsv : ∀ i < j, gC [] [] [(0, o, j), (0, o + 8, j + 1), (0, o + 16, j + 2)] (A.envAt k g st.data) d2 i = g i :=
        fun i hi ↦ by
      unfold gC
      rw [List.find?_nil, List.find?_cons_of_neg (by simp; omega), List.find?_cons_of_neg (by simp; omega),
        List.find?_cons_of_neg (by simp; omega), List.find?_nil]
      rfl
    have e0 : (gC [] [] [(0, o, j), (0, o + 8, j + 1), (0, o + 16, j + 2)] (A.envAt k g st.data) d2 j).toNat = cap := by
      unfold gC
      rw [List.find?_nil, List.find?_cons_of_pos (by simp)]
      simp only [hb0]
      exact word_of hh.1
    have e1 : gC [] [] [(0, o, j), (0, o + 8, j + 1), (0, o + 16, j + 2)] (A.envAt k g st.data) d2 (j + 1) = p := by
      unfold gC
      rw [List.find?_nil, List.find?_cons_of_neg (by simp), List.find?_cons_of_pos (by simp)]
      simp only [hb0]
      have := hh.2.1
      rw [off_off] at this
      exact BitVec.eq_of_toNat_eq (word_of this)
    have e2 : (gC [] [] [(0, o, j), (0, o + 8, j + 1), (0, o + 16, j + 2)] (A.envAt k g st.data) d2 (j + 2)).toNat =
        (coordsRs fss).length := by
      unfold gC
      rw [List.find?_nil, List.find?_cons_of_neg (by simp), List.find?_cons_of_neg (by simp),
        List.find?_cons_of_pos (by simp)]
      simp only [hb0]
      have := hh.2.2
      rw [off_off] at this
      exact word_of this
    rw [hop] at hd'
    refine ⟨hsv, fun a ha hn ↦ ?_, ?_, e2⟩
    · exact (hd' a (inRegions_append.mpr (.inr ha)) hn).trans ((hs a ha).trans (hag a ha hn))
    · rw [e0, e1]
      refine hbuf.move tupE_movable fun y hy ↦ hd' y (inRegions_append.mpr (.inl hy)) fun h ↦
        hn' y hy ((inRegions_perm hp).mpr (inRegions_append.mpr (.inr (hR y h))))

end

#guard_axioms open_step

end ProverAsm.Bus.X64.LayoutOf.Tail
