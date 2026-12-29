module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.MergeLoop

/-!
# `drift::sort`'s physical merge from the end

`Y` the shorter run, in the scratch. At `md`, `a` words of `X` and `b` of `Y` left (`MdAt`): the
bounds checks of the two last words (the panics refuted), then at `md1` their sizes'
words and `is_less(Y[b-1], X[a-1])` (`lessBit_key`), the greater written at the output word
(`Merge.back_step`), one run one word shorter. With either run done, the scratch's rest fills the gap
(`to_mf`). `md_run`: by induction on the words left, the merge reaches `mf`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05
open ProverAsm.Commit.X64 (ult_toNat eq_toNat)
open ScratchSort (Hv BornApart FrameByte RegionOk)

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-! ## Lists -/

theorem getD_mid' (W M D : List Nat) {p : Nat} (hp : p < M.length) :
    (W ++ (M ++ D)).getD (W.length + p) 0 = M.getD p 0 := by
  rw [← List.append_assoc, getD_mid _ _ _ hp]

theorem getD_take {X : List Nat} {a p : Nat} (hp : p < a) : (X.take a).getD p 0 = X.getD p 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hp]

theorem getD_getElem {X : List Nat} {p : Nat} (hp : p < X.length) : X.getD p 0 = X[p] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; rfl

theorem getD_mem {X : List Nat} {p : Nat} (hp : p < X.length) : X.getD p 0 ∈ X := by
  rw [getD_getElem hp]; exact List.getElem_mem _

theorem usizes_take {d : DataMem} {b : BitVec 64} {ys : List Nat} (h : UsizesAt d b ys) (n : Nat) :
    UsizesAt d b (ys.take n) := by
  refine ⟨by have := h.1; unfold NoWrap at this ⊢; simp only [List.length_take]; omega, fun i hi => ?_⟩
  simp only [List.length_take] at hi
  simpa [List.getElem_take] using h.2 i (by omega)

theorem take_last {X : List Nat} {a : Nat} (ha : 0 < a) (haX : a ≤ X.length) :
    X.take a = X.take (a - 1) ++ [X.getD (a - 1) 0] := by
  rw [getD_getElem (by omega), ← List.take_succ_eq_append_getElem (by omega), Nat.sub_add_cancel ha]

/-- **The merge from the end's step, on lists**: the output word, the `(a + b)`th, rewritten with the
merge's word `z`; the run it came from one word shorter. -/
theorem md_lists {W X G N R M : List Nat} {a b z : Nat} (q : Bool) (ha : 0 < a) (haX : a ≤ X.length)
    (hb : 0 < b) (hG : G.length = b) (hM : M.drop (a + b - 1) = z :: M.drop (a + b))
    (hz : q = true → z = X.getD (a - 1) 0) :
    ∃ P w0 G', P.length = W.length + (a + b - 1) ∧ G'.length = (if q then b else b - 1) ∧
      W ++ X.take a ++ G ++ M.drop (a + b) ++ N ++ R = P ++ [w0] ++ (M.drop (a + b) ++ N ++ R) ∧
      W ++ X.take (if q then a - 1 else a) ++ G' ++ M.drop ((if q then a - 1 else a) + (if q then b else b - 1)) ++
        N ++ R = P ++ [z] ++ (M.drop (a + b) ++ N ++ R) := by
  have hG0 : G ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨G0, w0, rfl⟩ : ∃ G0 w0, G = G0 ++ [w0] :=
    ⟨G.dropLast, G.getLast hG0, (List.dropLast_append_getLast hG0).symm⟩
  simp only [List.length_append, List.length_singleton] at hG
  cases q
  · refine ⟨W ++ X.take a ++ G0, w0, G0, by simp; omega, by simp; omega, by simp, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show a + (b - 1) = a + b - 1 by omega, hM]
    simp
  · have hX := take_last ha haX
    refine ⟨W ++ X.take (a - 1) ++ [X.getD (a - 1) 0] ++ G0, w0, X.getD (a - 1) 0 :: G0, by simp; omega,
      by simp; omega, by rw [hX]; simp, ?_⟩
    simp only [↓reduceIte]
    rw [show a - 1 + b = a + b - 1 by omega, hM, hz rfl]
    simp

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {sizes xs : List Nat}
  {c sp : BitVec 64} {m0 : MachineData} {k : Nat}

omit [Host] in
theorem ofInt8 : BitVec.ofInt 64 8 = BitVec.ofNat 64 8 := rfl

/-- **The merge from the end's born words**: the scratch's (60), the left run's (61), the output (58),
in the scratch and `v`, pairwise apart. -/
theorem MdAt.regs (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {B : Cut2} (hro : 4 ∉ B.ro ∧ 5 ∉ B.ro ∧ 6 ∉ B.ro)
    (hbn : B.born = [4, 5, 6]) {g : Nat → BitVec 64} {d : DataMem} {W X Y N R : List Nat} {a b : Nat}
    (h : MdAt m0 sizes g d W X Y N R a b)
    (hlen : W.length + X.length + Y.length + N.length + R.length = xs.length) :
    RegionOk 816 σ S m0 B 4 (g 60) 8 ∧ RegionOk 816 σ S m0 B 5 (g 61) 8 ∧ RegionOk 816 σ S m0 B 6 (g 58) 8 ∧
      Apart (g 60) 8 (g 61) 8 ∧ Apart (g 60) 8 (g 58) 8 ∧ Apart (g 61) 8 (g 58) 8 := by
  have hb := pre_base hpre
  have hend := hb.v_end
  obtain ⟨ha0, haX, hb0, hbY, hYk, -, -, -, -, g61, -, g60, g58⟩ := h
  have hborn : ∀ r, r = 4 ∨ r = 5 ∨ r = 6 → r ∈ B.born := fun r hr => by
    rw [hbn]; rcases hr with rfl | rfl | rfl <;> decide
  rw [g60, g61, g58]
  exact ⟨swin_regionOk hpre hro.1 (hborn 4 (by decide)) (by decide) (by omega),
    ScratchSort.vwin_regionOk hb hro.2.1 (hborn 5 (by decide)) (by decide) (by omega),
    ScratchSort.vwin_regionOk hb hro.2.2 (hborn 6 (by decide)) (by decide) (by omega),
    sv_apart hpre (by decide) (by omega) (by omega), sv_apart hpre (by decide) (by omega) (by omega),
    words_apart (by omega) (by omega)⟩

/-- **The merge from the end's aliases**: the scratch's end (59) and the left run's end (57) a word past
their last words, the output (58). -/
theorem MdAt.al {B : Cut2} {g : Nat → BitVec 64} {d : DataMem} {e : MachineData} {W X Y N R : List Nat}
    {a b : Nat} (h : MdAt m0 sizes g d W X Y N R a b) {L : List (Nat × Nat)}
    (hrs : B.rs = rs0 ++ (60, 8) :: (61, 8) :: (58, 8) :: L) :
    ∀ q ∈ [(Sym.var 59, 4, (8 : Int)), (.var 57, 5, 8), (.var 58, 6, 0)],
      q.1.eval (B.envAt k g e) = (B.envAt k g e).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨ha0, -, hb0, -, -, -, -, -, g57, g61, g59, g60, -⟩ := h
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show g 59 = _
    rw [ScratchSort.base_of (B := B) (r := 4) (j := 60) (n := 8) (by rw [hrs]; rfl), g59, g60, ofInt8, off_add,
      show 8 * (b - 1) + 8 = 8 * b by omega]
  · show g 57 = _
    rw [ScratchSort.base_of (B := B) (r := 5) (j := 61) (n := 8) (by rw [hrs]; rfl), g57, g61, ofInt8, off_add,
      show 8 * (W.length + (a - 1)) + 8 = 8 * (W.length + a) by omega]
  · show g 58 = _
    rw [ScratchSort.base_of (B := B) (r := 6) (j := 58) (n := 8) (by rw [hrs]; rfl),
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- `MdAt` across a leaf that keeps the pointers and every byte of `v` and the scratch. -/
theorem MdAt.keep (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {g g' : Nat → BitVec 64} {d d' : DataMem}
    {W X Y N R : List Nat} {a b : Nat} (h : MdAt m0 sizes g d W X Y N R a b)
    (hlen : W.length + X.length + Y.length + N.length + R.length = xs.length)
    (e : ∀ j, 57 ≤ j → j ≤ 61 → g' j = g j) (hk : ∀ a, ScratchSort.VS m0 a → d'.get? a = d.get? a) :
    MdAt m0 sizes g' d' W X Y N R a b := by
  have hb := pre_base hpre
  have hend := hb.v_end
  have hnws := hb.s_region.1.1
  unfold NoWrap at hnws
  have hML := merge_length sizes X Y
  obtain ⟨ha0, haX, hb0, hbY, hYk, ⟨G, hG, hv⟩, hscr, hT, g57, g61, g59, g60, g58⟩ := h
  refine ⟨ha0, haX, hb0, hbY, hYk, ⟨G, hG, StackOffsets.UsizesAt.of_eq hv fun i hi => hk _ (.inl ?_)⟩,
    StackOffsets.UsizesAt.of_eq hscr fun i hi => hk _ (.inr ?_), hT, (e 57 (by decide) (by decide)).trans g57,
    (e 61 (by decide) (by decide)).trans g61, (e 59 (by decide) (by decide)).trans g59,
    (e 60 (by decide) (by decide)).trans g60, (e 58 (by decide) (by decide)).trans g58⟩
  · simp only [List.length_append, List.length_take, List.length_drop] at hi
    rw [hb.2.2.1, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega

/-- **A leaf to the merge from the end** (`md`), its state given. -/
theorem to_md (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own)) (hcA : FrameCut A)
    (hm : Match (A.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + md.i))
    {σ' : List (Nat × Sym)} (hok : edgeOkF 18 σ' A md 4 Sy (writable A) = true) (hclo : Clo m0 c g)
    (e : ∀ j < 29, gOf σ' (A.envAt k g st.data) j = g j) {W X Y N R rs ds : List Nat} {a b : Nat}
    (hctx : MCtx m0 sizes xs eager c sp (gOf σ' (A.envAt k g st.data)) s.data.dmem W X Y N R rs ds)
    (hmd : MdAt m0 sizes (gOf σ' (A.envAt k g st.data)) s.data.dmem W X Y N R a b) :
    At2 k m0 816 (Out σ S m0) (Hv m0) md (Pq rt σ S m0 md (PMd m0 sizes xs eager c sp))
      (gOf σ' (A.envAt k g st.data)) s (rtRel σ.own) := by
  have hlen := hctx.2.2.2.2.2.2.1.length_eq
  simp only [List.length_append] at hlen
  obtain ⟨r4, r5, r6, a45, a46, a56⟩ := hmd.regs hpre (B := md) (by decide) rfl hlen
  refine run_next hS hpre hA hcA frameCut_md (by decide) hm hpc hok hclo e (by decide) (by decide) (by decide)
    (ext_ok (L := [(60, 8), (61, 8), (58, 8)]) rfl fun i hi => ?_) (born3 (L := []) rfl rfl a45 a46 a56)
    (al := [(.var 59, 4, 8), (.var 57, 5, 8), (.var 58, 6, 0)] ++ cAl) rfl (fun q hq => ?_) rfl
    ⟨W, X, Y, N, R, rs, ds, a, b, hctx, hmd⟩
  · match i, hi with
    | 0, _ => exact r4
    | 1, _ => exact r5
    | 2, _ => exact r6
  · rcases List.mem_append.mp hq with hq | hq
    · exact hmd.al (L := []) rfl q hq
    · exact cAl_ok (B := md) rfl hctx.1 hctx.2.2.2.2.2.1 q hq

omit [Host] in
/-- The physical merge's walks' stacks: `mc`'s two leaves, `md`'s, `md1`'s three, `mu`'s, `mu1`'s
three, `mf`'s two. -/
theorem phys_stack : StackKept wMc.S0 = true ∧ StackKept wMc.S1 = true ∧ StackKept wMd.S1 = true ∧
    StackKept wMd1.S0 = true ∧ StackKept wMd1.S1 = true ∧ StackKept wMd1.S2 = true ∧ StackKept wMu.S1 = true ∧
    StackKept wMu1.S0 = true ∧ StackKept wMu1.S1 = true ∧ StackKept wMu1.S2 = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hs⟩ := wMerge_stack
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := hs
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- **From `md`**: the two last words, indices of `sizes` (the panics refuted), to `md1`. -/
theorem md_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) md (Pq rt σ S m0 md (PMd m0 sizes xs eager c sp)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) md1 (Pq rt σ S m0 md1 (PMd1 m0 sizes xs eager c sp)) g' st
          (rtRel σ.own) ∧ KeepM g g' ∧
        mdLeft g' = mdLeft g) st := by
  have hb := pre_base hpre
  have hend := hb.v_end
  obtain ⟨-, -, -, -, W, X, Y, N, R, rs, ds, a, b, hctx, hmd⟩ := hA.p
  obtain ⟨hclo, -, -, g66, g67, h68, hperm, -, -, hst, hds, -⟩ := id hctx
  obtain ⟨ha0, haX, hb0, hbY, hYk, ⟨G, hG, hv⟩, hscr, hT, g57, g61, g59, g60, g58⟩ := id hmd
  have hlen := hperm.length_eq
  simp only [List.length_append] at hlen
  have hML := merge_length sizes X Y
  set E := md.envAt k g st.data with hE
  have hk := ScratchSort.keeps_at hb hS hA frameCut_md
  obtain ⟨hsz, -, -, hslen⟩ := sizes_facts hpre hk
  have hr0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [← ScratchSort.base17 hA]; exact regions_of (B := md) (r := 0) rfl
  have hv' : UsizesAt st.data.dmem (reg m0 .rdi)
      (W ++ (X.take a ++ (G ++ ((mergeXY sizes X Y).drop (a + b) ++ N ++ R)))) := by
    simpa only [List.append_assoc] using hv
  have L4 : E.load 4 0 8 = BitVec.ofNat 64 (Y.getD (b - 1) 0) :=
    load_word (regions_of (B := md) (r := 4) (j := 60) rfl) hscr (i := b - 1) (by rw [g60, BitVec.add_zero])
      (by omega)
  have L5 : E.load 5 0 8 = BitVec.ofNat 64 (X.getD (a - 1) 0) := by
    rw [load_word (regions_of (B := md) (r := 5) (j := 61) rfl) hv' (i := W.length + (a - 1))
      (by rw [g61, BitVec.add_zero]) (by simp; omega), getD_mid' _ _ _ (by simp; omega), getD_take (by omega)]
  have hYi : Y.getD (b - 1) 0 < sizes.length :=
    hpre.2.2.2.1 _ (hperm.subset (by
      have := getD_mem (show b - 1 < Y.length by omega); simp only [List.mem_append]; tauto))
  have hXi : X.getD (a - 1) 0 < sizes.length :=
    hpre.2.2.2.1 _ (hperm.subset (by
      have := getD_mem (show a - 1 < X.length by omega); simp only [List.mem_append]; tauto))
  have hlt : ∀ {u : Sym} {y : Nat}, u.eval E = BitVec.ofNat 64 y → y < sizes.length →
      (u.eval E).toNat < ((Sym.var 67).eval E).toNat := fun hx hy => by
    show (Sym.eval E _).toNat < (g 67).toNat
    rw [hx, g67, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslen, Nat.mod_eq_of_lt (by omega)]
    exact hy
  have e : ∀ j < 62, gOf σMd1 E j = g j := fun j hj => gOf_none (by revert hj; revert j; decide)
  have e66 : gOf σMd1 E 66 = g 66 := gOf_none (by decide)
  have e67 : gOf σMd1 E 67 = g 67 := gOf_none (by decide)
  have e68 : gOf σMd1 E 68 = g 68 := gOf_none (by decide)
  have g64 : gOf σMd1 E 64 = sp + BitVec.ofNat 64 (X.getD (a - 1) 0) * BitVec.ofNat 64 8 := by
    show BinOp.apply .add .W64 (g 66) (BinOp.apply .mul .W64 (E.load 5 0 8) (BitVec.ofNat 64 8)) = _
    rw [g66, L5]; simp only [BinOp.apply, low_W64, ext_W64]
  have g65 : gOf σMd1 E 65 = sp + BitVec.ofNat 64 (Y.getD (b - 1) 0) * BitVec.ofNat 64 8 := by
    show BinOp.apply .add .W64 (g 66) (BinOp.apply .mul .W64 (E.load 4 0 8) (BitVec.ofNat 64 8)) = _
    rw [g66, L4]; simp only [BinOp.apply, low_W64, ext_W64]
  have hsp : (sp, 8 * sizes.length) ∈ rsMine sizes sp (reg m0 .r9) c := by simp [rsMine]
  obtain ⟨-, -, sMd, -⟩ := phys_stack
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMd ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hc, _⟩ => (Quicksort.panic_false hc.1 (hlt L4 hYi)).elim,
      fun s ⟨_, hc, _⟩ => (Quicksort.panic_false hc.1 (hlt L5 hXi)).elim,
      fun s ⟨hm, hc, hpc⟩ => .done _ ⟨gOf σMd1 E, ?_, ⟨gOf_none (by decide), gOf_none (by decide)⟩, ?_⟩, trivial⟩
  · have hctx' := MCtx.next hctx (fun j hj => e j (by omega)) (e66.trans g66) (e67.trans g67) (e68.trans h68)
      (stackAt_leaf hm hr0 sMd hst hds)
    have hmd' := MdAt.keep hpre hmd hlen (fun j _ hj => e j (by omega))
      fun a ha => vs_kept0 hS hpre hA frameCut_md hm wMerge_frame.2.2.1 ha
    obtain ⟨r4, r5, r6, a45, a46, a56⟩ := hmd'.regs hpre (B := md1) (by decide) rfl hlen
    refine run_next hS hpre hA frameCut_md frameCut_md1 (by decide) hm hpc okMdMd1 hclo (fun j hj => e j (by omega))
      (by decide) (by decide) (by decide)
      (ext_ok (L := [(60, 8), (61, 8), (58, 8), (64, 8), (65, 8)]) rfl fun i hi => ?_)
      (born3 (L := [(64, 8), (65, 8)]) rfl rfl a45 a46 a56)
      (al := [(.var 59, 4, 8), (.var 57, 5, 8), (.var 58, 6, 0), (szG (.var 63), 7, 0), (szG (.var 62), 8, 0)] ++ cAl)
      rfl (fun q hq => ?_) rfl ⟨W, X, Y, N, R, rs, ds, a, b, hctx', hmd', L4, L5, g64, g65⟩
    · match i, hi with
      | 0, _ => exact r4
      | 1, _ => exact r5
      | 2, _ => exact r6
      | 3, _ =>
        show RegionOk 816 σ S m0 md1 7 (gOf σMd1 E 64) 8
        rw [g64]; exact ScratchSort.size_regionOk hb hsp (by decide) (by decide) hXi
      | 4, _ =>
        show RegionOk 816 σ S m0 md1 8 (gOf σMd1 E 65) 8
        rw [g65]; exact ScratchSort.size_regionOk hb hsp (by decide) (by decide) hYi
    · simp only [List.cons_append, List.mem_cons] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | hq
      · exact hmd'.al (L := [(64, 8), (65, 8)]) rfl _ (by simp)
      · exact hmd'.al (L := [(64, 8), (65, 8)]) rfl _ (by simp)
      · exact hmd'.al (L := [(64, 8), (65, 8)]) rfl _ (by simp)
      · show BinOp.apply .add .W64 (gOf σMd1 E 66) (BinOp.apply .mul .W64 (gOf σMd1 E 63) (BitVec.ofNat 64 8)) = _
        rw [ScratchSort.base_of (B := md1) (r := 7) (j := 64) (n := 8) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
          BitVec.add_zero, g64, e66, g66]
        show BinOp.apply .add .W64 sp (BinOp.apply .mul .W64 (E.load 5 0 8) (BitVec.ofNat 64 8)) = _
        rw [L5]; simp only [BinOp.apply, low_W64, ext_W64]
      · show BinOp.apply .add .W64 (gOf σMd1 E 66) (BinOp.apply .mul .W64 (gOf σMd1 E 62) (BitVec.ofNat 64 8)) = _
        rw [ScratchSort.base_of (B := md1) (r := 8) (j := 65) (n := 8) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
          BitVec.add_zero, g65, e66, g66]
        show BinOp.apply .add .W64 sp (BinOp.apply .mul .W64 (E.load 4 0 8) (BitVec.ofNat 64 8)) = _
        rw [L4]; simp only [BinOp.apply, low_W64, ext_W64]
      · exact cAl_ok (B := md1) rfl hctx'.1 hctx'.2.2.2.2.2.1 q hq
  · unfold mdLeft; rw [e 57 (by decide), e 59 (by decide), e 3 (by decide)]

/-- **From `md1`**: `is_less(Y[b-1], X[a-1])`, the greater word written at the output (the merge's
word `a + b - 1`); the next step (`md`), or, a run done, the scratch's rest copied (`mf`). -/
theorem md1_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    (hcpy : MemcpySpec (S - 816)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) md1 (Pq rt σ S m0 md1 (PMd1 m0 sizes xs eager c sp)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) md (Pq rt σ S m0 md (PMd m0 sizes xs eager c sp)) g' st
          (rtRel σ.own) ∧ KeepM g g' ∧
        mdLeft g' < mdLeft g) ∨
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mf (Pq rt σ S m0 mf (PMf m0 sizes xs eager c)) g' st
          (rtRel σ.own) ∧ KeepM g g') ∨
      Stp st) st := by
  have hb := pre_base hpre
  have hend := hb.v_end
  have hnws := hb.s_region.1.1
  unfold NoWrap at hnws
  obtain ⟨-, -, -, -, W, X, Y, N, R, rs, ds, a, b, hctx, hmd, g62, g63, g64, g65⟩ := hA.p
  obtain ⟨hclo, -, -, g66, g67, h68, hperm, -, -, hst, hds, -, -, -, -, -, -, hX, hY, -, -, h55⟩ := id hctx
  obtain ⟨ha0, haX, hb0, hbY, hYk, ⟨G, hG, hv⟩, hscr, hT, g57, g61, g59, g60, g58⟩ := id hmd
  have hlen := hperm.length_eq
  simp only [List.length_append] at hlen
  have hML := merge_length sizes X Y
  set E := md1.envAt k g st.data with hE
  have hk := ScratchSort.keeps_at hb hS hA frameCut_md1
  obtain ⟨hsz, -, -, hslen⟩ := sizes_facts hpre hk
  have hr0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [← ScratchSort.base17 hA]; exact regions_of (B := md1) (r := 0) rfl
  have hYi : Y.getD (b - 1) 0 < sizes.length :=
    hpre.2.2.2.1 _ (hperm.subset (by
      have := getD_mem (show b - 1 < Y.length by omega); simp only [List.mem_append]; tauto))
  have hXi : X.getD (a - 1) 0 < sizes.length :=
    hpre.2.2.2.1 _ (hperm.subset (by
      have := getD_mem (show a - 1 < X.length by omega); simp only [List.mem_append]; tauto))
  have L7 : E.load 7 0 8 = BitVec.ofNat 64 (sizes.getD (X.getD (a - 1) 0) 0) :=
    Sort4.load_size (by rw [regions_of (B := md1) (r := 7) (j := 64) rfl, g64]) hsz hXi
  have L8 : E.load 8 0 8 = BitVec.ofNat 64 (sizes.getD (Y.getD (b - 1) 0) 0) :=
    Sort4.load_size (by rw [regions_of (B := md1) (r := 8) (j := 65) rfl, g65]) hsz hYi
  obtain ⟨q, hq⟩ : ∃ q, decide (KeyLt sizes (Y.getD (b - 1) 0) (X.getD (a - 1) 0)) = q := ⟨_, rfl⟩
  have hflag : mdFlag.eval E = Sort4.bitv q := by
    rw [← hq]
    exact lessBit_key (sx := .load 8 0 8) (sy := .load 7 0 8) (a := .var 62) (b := .var 63) sizes (by omega)
      (by omega) (ScratchSort.size_lt hsz _) (ScratchSort.size_lt hsz _) g62 g63 L8 L7
  -- The merge's word `a + b - 1`, the runs left.
  obtain ⟨hj', hMz, hMt⟩ := Merge.back_step sizes hX hY (M := mergeXY sizes X Y) (j := a + b) (by omega) hT ha0
    haX hb0 hbY
  have hisl : Sort4.isLess sizes Y[b - 1] X[a - 1] = q := by
    rw [Quicksort.isLess_eq_keyLt, ← getD_getElem (show b - 1 < Y.length by omega),
      ← getD_getElem (show a - 1 < X.length by omega), hq]
  rw [hisl] at hMt
  rw [hisl, ← getD_getElem (show b - 1 < Y.length by omega), ← getD_getElem (show a - 1 < X.length by omega)]
    at hMz
  obtain ⟨a', ha'⟩ : ∃ a', a' = if q then a - 1 else a := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', b' = if q then b else b - 1 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = if q then X.getD (a - 1) 0 else Y.getD (b - 1) 0 := ⟨_, rfl⟩
  rw [← ha', ← hb'] at hMt
  rw [← hz] at hMz
  have hab : a' + b' = a + b - 1 := by subst ha' hb'; cases q <;> simp <;> omega
  rw [← hab] at hMt
  have ha'X : a' ≤ X.length := by subst ha'; cases q <;> simp <;> omega
  have hb'Y : b' ≤ Y.length := by subst hb'; cases q <;> simp <;> omega
  have hz64 : z < 2 ^ 64 := by rw [hz]; split <;> omega
  have hMd : (mergeXY sizes X Y).drop (a + b - 1) = z :: (mergeXY sizes X Y).drop (a + b) := by
    rw [List.drop_eq_getElem_cons hj', hMz, show a + b - 1 + 1 = a + b by omega]
  obtain ⟨P, w0, G', hP, hG', hold, hnew⟩ := md_lists (W := W) (N := N) (R := R) q ha0 haX hb0 hG hMd
    fun h => by rw [hz, h]; rfl
  rw [← hb'] at hG'
  rw [← ha', ← hb'] at hnew
  -- The step's memory: the output word written, the scratch kept.
  have hout : mdOut.eval E = BitVec.ofNat 64 z := by
    show (if (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (mdFlag.eval E) (mdFlag.eval E)) (BitVec.ofNat 64 0))) = true
      then g 63 else g 62) = _
    rw [hflag, sel_bitv, Bool.not_not, g62, g63, hz]
    cases q <;> rfl
  have hmem : ∀ {s : MachineState} {Sy : SState}, Match E Sy s.data →
      (∀ t < 8, findWrite 6 t Sy.mem = some (mdOut, t)) → writesWithin Sy lim6 = true →
      UsizesAt s.data.dmem (reg m0 .rdi) (W ++ X.take a' ++ G' ++ (mergeXY sizes X Y).drop (a' + b') ++ N ++ R) ∧
        UsizesAt s.data.dmem (reg m0 .rdx) Y := by
    intro s Sy hm hw hww
    have hword := Coarsen.usize_leaf (off := 0) hm (regions_of (B := md1) (r := 6) (j := 58) rfl) (by decide)
      fun t ht => by rw [Nat.zero_add]; exact hw t ht
    rw [hout, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz64, g58, BitVec.add_zero] at hword
    have hLlen : (P ++ [w0] ++ ((mergeXY sizes X Y).drop (a + b) ++ N ++ R)).length = xs.length := by
      rw [← hold]; simp only [List.length_append, List.length_take, List.length_drop]; omega
    simp only [List.length_append, List.length_singleton, List.length_drop] at hLlen
    rw [hold] at hv
    have hR6 : ∀ a, ScratchSort.VS m0 a → ¬InRange (g 58) 8 a → s.data.dmem.get? a = st.data.dmem.get? a :=
      fun a ha hn => vs_kept hS hpre hA frameCut_md1 (j6 := 58) rfl hm hww ha hn
    have hap : Apart (reg m0 .rdi) (8 * xs.length) (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) :=
      List.rel_of_pairwise_cons hb.regions.2 (List.mem_cons_self ..)
    unfold Apart at hap
    refine ⟨?_, StackOffsets.UsizesAt.of_eq hscr fun i hi => hR6 _ (.inr ?_) fun h => ?_⟩
    · rw [hnew]
      refine UsizesAt.set1 hv (by rw [hP]; exact hword) fun t ht hout' => hR6 _ (.inl ?_) fun h => ?_
      · simp only [List.length_append, List.length_drop] at ht
        rw [hb.2.2.1, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
        omega
      · rw [hP] at hout'
        simp only [List.length_append, List.length_drop] at ht
        rw [g58, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)] at h
        omega
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · rw [g58, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)] at h
      omega
  -- The step's pointers.
  have e57 : mdRbp.eval E = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + a')) := by
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (g 57))
      (BinOp.apply .mul .W64 (UnOp.apply (.zext .W8) .W32 (BinOp.apply .merge .W8 (mdFlag.eval E)
        (BinOp.apply .xor .W8 (mdFlag.eval E) (BitVec.ofNat 64 1)))) (BitVec.ofNat 64 8)) = _
    rw [hflag, notB_bitv, zext_bitv, g57, show W.length + a = W.length + (a - 1) + 1 by omega, dstep8]
    congr 3
    subst ha'; cases q <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> omega
  have e59 : mdR13.eval E = reg m0 .rdx + BitVec.ofNat 64 (8 * b') := by
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (g 59))
      (BinOp.apply .mul .W64 (UnOp.apply (.zext .W8) .W32 (mdFlag.eval E)) (BitVec.ofNat 64 8)) = _
    rw [hflag, zext_bitv, g59, show 8 * b = 8 * (b - 1 + 1) by omega, dstep8]
    congr 3
    subst hb'; cases q <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hg3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have c55 : CmpOp.apply .eq .W64 (mdRbp.eval E) (g 55) = decide (a' = 0) := by
    rw [e57, h55, show 8 * W.length = 8 * (W.length + 0) by rfl, addr_inj (by omega) (by omega)]
    simp
  have c3 : CmpOp.apply .eq .W64 (mdR13.eval E) (g 3) = decide (b' = 0) := by
    rw [e59, hg3, add_eq_self _ (by omega)]
  have hMtk : (mergeXY sizes X Y).take (a' + b') = X.take a' ++ Y.take b' → X.take a' ++ Y.take b' ++
      (mergeXY sizes X Y).drop (a' + b') = mergeXY sizes X Y := fun h => by rw [← h, List.take_append_drop]
  obtain ⟨sMd10, sMd11, sMd12⟩ : StackKept wMd1.S0 = true ∧ StackKept wMd1.S1 = true ∧ StackKept wMd1.S2 = true :=
    ⟨phys_stack.2.2.2.1, phys_stack.2.2.2.2.1, phys_stack.2.2.2.2.2.1⟩
  obtain ⟨w0o, w1o, w2o, w0w, w1w, w2w⟩ := wMd1_out
  obtain ⟨c0sp, c0di, c0si, c0dx, c2sp, c2di, c2si, c2dx⟩ := wMd1_call
  -- A run done: the scratch's rest copied.
  have hfin : ∀ {s : MachineState} {Sy : SState}, Match E Sy s.data →
      Stop.Ok E k s (.call "memcpy" 305) → callOk2 [] [] [] md1 mf 4 Sy (writable md1) clim3 [] = true →
      StackKept Sy = true → (∀ t < 8, findWrite 6 t Sy.mem = some (mdOut, t)) → writesWithin Sy lim6 = true →
      Sy.reg .rsp = some (.ptr 0 0) → Sy.reg .rdi = some mdRbp → Sy.reg .rsi = some (.var 3) →
      Sy.reg .rdx = some (.bin .sub .W64 mdR13 (.var 3)) → (a' = 0 ∨ b' = 0) →
      Eventually (step1 Host.exe) (fun st =>
        (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mf (Pq rt σ S m0 mf (PMf m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
          KeepM g g') ∨ Stp st) s := by
    intro s Sy hm hpc hok hsk hw hww hsp hdi hsi hdx h0
    obtain ⟨hv', hscr'⟩ := hmem hm hw hww
    refine to_mf hS hpre hcpy hA frameCut_md1 (j4 := 60) (j5 := 61) (j6 := 58) (L := [(64, 8), (65, 8)]) rfl rfl hm
      hsp hpc hok (MCtx.next hctx (fun _ _ => rfl) g66 g67 h68 (stackAt_leaf hm hr0 hsk hst hds)) hv'
      (ys := Y.take b') (o := 0) (by rw [hG', List.length_take]; omega)
      (by rw [Nat.mul_zero, BitVec.add_zero]; exact usizes_take hscr' b') (by simp; omega) (hMtk ?_) ?_ ?_ ?_
    · rw [hMt]
      rcases h0 with h0 | h0
      · rw [h0, List.take_zero, List.nil_merge, List.nil_append]
      · rw [h0, List.take_zero, List.merge_right, List.append_nil]
    · show s.data.regs.get64 .rdi = _
      rw [hm.regs .rdi _ hdi, e57, List.length_take, Nat.min_eq_left ha'X]
    · show s.data.regs.get64 .rsi = _
      rw [hm.regs .rsi _ hsi, Nat.mul_zero, BitVec.add_zero]; exact hg3
    · show s.data.regs.get64 .rdx = _
      rw [hm.regs .rdx _ hdx, List.length_take, Nat.min_eq_left hb'Y]
      show BinOp.apply .sub .W64 (mdR13.eval E) (g 3) = _
      rw [e59, hg3, sub_base]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMd1 ⟨rfl, trivial, rfl, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨gOf σMdN E, ?_, ⟨gOf_none (by decide), gOf_none
        (by decide)⟩, ?_⟩),
      fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the left run done
    have h1 : CmpOp.apply .eq .W64 (mdRbp.eval E) (g 55) = true := hc.1
    rw [c55, decide_eq_true_eq] at h1
    exact (hfin hm hpc okMd1Mf sMd10 w0o w0w c0sp c0di c0si c0dx (.inl h1)).mono
      fun _ h => h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h)
  · -- the next step
    have h1 : (!(CmpOp.apply .eq .W64 (mdR13.eval E) (g 3))) = true := hc.1
    have h2 : CmpOp.apply .eq .W64 (mdRbp.eval E) (g 55) = false := hc.2.1
    rw [c3] at h1
    rw [c55] at h2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1 h2
    obtain ⟨hv', hscr'⟩ := hmem hm w1o w1w
    have e : ∀ j < 57, gOf σMdN E j = g j := fun j hj => gOf_none (by revert hj; revert j; decide)
    have e57' : gOf σMdN E 57 = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + a')) := e57
    have e59' : gOf σMdN E 59 = reg m0 .rdx + BitVec.ofNat 64 (8 * b') := e59
    refine to_md hS hpre hA frameCut_md1 hm hpc okMd1Md hclo (fun j hj => e j (by omega))
      (MCtx.next hctx (fun j hj => e j (by omega)) ((gOf_none (by decide)).trans g66)
        ((gOf_none (by decide)).trans g67) ((gOf_none (by decide)).trans h68) (stackAt_leaf hm hr0 sMd11 hst hds))
      ⟨by omega, ha'X, by omega, hb'Y, hYk, ⟨G', hG', hv'⟩, hscr', hMt, e57', ?_, e59', ?_, ?_⟩
    · show BinOp.apply .add .W64 (mdRbp.eval E) (BitVec.ofNat 64 18446744073709551608) = _
      rw [e57, show W.length + a' = W.length + (a' - 1) + 1 by omega, add_m8]
    · show BinOp.apply .add .W64 (mdR13.eval E) (BitVec.ofNat 64 18446744073709551608) = _
      rw [e59, show 8 * b' = 8 * (b' - 1 + 1) by omega, add_m8]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (g 58) = _
      rw [g58, show W.length + (a + b - 1) = W.length + (a' + b' - 1) + 1 by omega, dec8_addr]
  · unfold mdLeft
    show (mdRbp.eval E).toNat + (mdR13.eval E - gOf σMdN E 3).toNat < _
    rw [show gOf σMdN E 3 = g 3 from gOf_none (by decide), e57, e59, g57, g59, hg3, BitVec.add_comm (reg m0 .rdx),
      BitVec.add_sub_cancel, BitVec.add_comm (reg m0 .rdx), BitVec.add_sub_cancel, toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · -- the right run done
    have h1 : (!(CmpOp.apply .eq .W64 (mdR13.eval E) (g 3))) = false := hc.1
    rw [c3, Bool.not_eq_false', decide_eq_true_eq] at h1
    exact (hfin hm hpc okMd1Mf2 sMd12 w2o w2w c2sp c2di c2si c2dx (.inr h1)).mono
      fun _ h => h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h)

/-- **The merge from the end runs to `mf`**: by induction on the words left. -/
theorem md_run (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    (hcpy : MemcpySpec (S - 816)) :
    ∀ n {g : Nat → BitVec 64} {st : MachineState}, mdLeft g = n →
      At2 k m0 816 (Out σ S m0) (Hv m0) md (Pq rt σ S m0 md (PMd m0 sizes xs eager c sp)) g st (rtRel σ.own) →
      Eventually (step1 Host.exe) (fun st =>
        (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mf (Pq rt σ S m0 mf (PMf m0 sizes xs eager c)) g' st
            (rtRel σ.own) ∧ KeepM g g') ∨
        Stp st) st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g st hn hA
    refine Eventually.bind (md_step hp hS hpre hA) fun s ⟨g1, hB, e1, hl⟩ => ?_
    refine Eventually.bind (md1_step (Stp := Stp) hp hS hpre hcpy hB) fun s' h => ?_
    rcases h with ⟨g2, hA2, e2, hl2⟩ | ⟨g2, h, e2⟩ | h
    · exact (ih _ (by omega) rfl hA2).mono fun _ h =>
        h.imp (fun ⟨g3, h3, e3⟩ => ⟨g3, h3, e1.trans (e2.trans e3)⟩) id
    · exact .done _ (.inl ⟨g2, h, e1.trans e2⟩)
    · exact .done _ (.inr h)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
