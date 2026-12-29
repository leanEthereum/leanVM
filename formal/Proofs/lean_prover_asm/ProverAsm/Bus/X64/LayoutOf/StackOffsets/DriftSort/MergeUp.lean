module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.MergeDown

/-!
# `drift::sort`'s physical merge from the start

`X` the shorter run (or as long as `Y`), in the scratch. At `mu`, `a` words of `X` and `b` of `Y`
taken (`MuAt`): the bounds checks of the two next words (the panics refuted), then at `mu1` their
sizes' words and `is_less(Y[b], X[a])` (`lessBit_key`), the lesser written at the output word
(`Merge.front_step`). With either run done, the scratch's rest fills the gap (`to_mf`). `mu_run`: by
induction on the words left, the merge reaches `mf`. `mc_step`: after the shorter run's copy, the
merge from the start or from the end.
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

/-! ## Lists and addresses -/

/-- `8 + (p + 8 n)`: `p + 8 (n + 1)`. -/
theorem inc8 (p : BitVec 64) (n : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 8) (p + BitVec.ofNat 64 (8 * n)) = p + BitVec.ofNat 64 (8 * (n + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, Nat.mul_add, Nat.mul_one, ← off_add]

/-- `(p + 8 n) - (p + 8 m)`: `8 (n - m)`. -/
theorem sub_addr (p : BitVec 64) {n m : Nat} (h : m ≤ n) :
    p + BitVec.ofNat 64 (8 * n) - (p + BitVec.ofNat 64 (8 * m)) = BitVec.ofNat 64 (8 * (n - m)) := by
  rw [show 8 * n = 8 * m + 8 * (n - m) by omega, ← off_add,
    show p + BitVec.ofNat 64 (8 * m) + BitVec.ofNat 64 (8 * (n - m)) =
      BitVec.ofNat 64 (8 * (n - m)) + (p + BitVec.ofNat 64 (8 * m)) from BitVec.add_comm _ _, BitVec.add_sub_cancel]

/-- Words from the `a`th of a list at its address. -/
theorem usizes_drop {d : DataMem} {b : BitVec 64} {ys : List Nat} (h : UsizesAt d b ys) (a : Nat) (ha : a ≤ ys.length) :
    UsizesAt d (b + BitVec.ofNat 64 (8 * a)) (ys.drop a) := by
  rcases Nat.eq_or_lt_of_le ha with rfl | hlt
  · rw [List.drop_length]
    have := h.1
    unfold NoWrap at this
    refine ⟨?_, fun i hi => absurd hi (by simp)⟩
    unfold NoWrap
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
    exact Nat.le_of_lt (BitVec.isLt _)
  · have := UsizesAt.window h (o := a) (m := ys.length - a) (by omega) (by omega)
    rwa [List.take_of_length_le (by simp)] at this

/-- **The merge from the start's step, on lists**: the output word, the `(a + b)`th, rewritten with
the merge's word `z`; `X[a]` taken when `q` is false, `Y[b]` when true. -/
theorem mu_lists {W X Y G N R M : List Nat} {a b z : Nat} (q : Bool) (ha : a < X.length) (hb : b < Y.length)
    (hG : G.length = X.length - a) (hM : M.drop (a + b) = z :: M.drop (a + b + 1))
    (hz : q = true → z = Y.getD b 0) :
    ∃ P w0 G', P.length = W.length + (a + b) ∧
      G'.length = X.length - (if q then a else a + 1) ∧
      W ++ M.take (a + b) ++ G ++ Y.drop b ++ N ++ R = P ++ [w0] ++ (G' ++ Y.drop (if q then b + 1 else b) ++ N ++ R) ∧
      W ++ M.take ((if q then a else a + 1) + (if q then b + 1 else b)) ++ G' ++ Y.drop (if q then b + 1 else b) ++
        N ++ R = P ++ [z] ++ (G' ++ Y.drop (if q then b + 1 else b) ++ N ++ R) := by
  have hG0 : G ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨w0, G0, rfl⟩ : ∃ w0 G0, G = w0 :: G0 := ⟨G.head hG0, G.tail, (List.cons_head_tail hG0).symm⟩
  simp only [List.length_cons] at hG
  have hl : a + b < M.length := by
    by_contra hn
    rw [List.drop_eq_nil_of_le (by omega)] at hM
    cases hM
  have hTk : M.take (a + b + 1) = M.take (a + b) ++ [z] := by
    rw [List.take_succ_eq_append_getElem hl]
    congr 2
    rw [List.drop_eq_getElem_cons hl] at hM
    exact (List.cons.inj hM).1
  cases q
  · refine ⟨W ++ M.take (a + b), w0, G0, by simp; omega, by simp; omega, by simp, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show a + 1 + b = a + b + 1 by omega, hTk]
    simp
  · have hY : Y.drop b = Y.getD b 0 :: Y.drop (b + 1) := by
      rw [List.drop_eq_getElem_cons hb, getD_getElem hb]
    refine ⟨W ++ M.take (a + b), w0, G0 ++ [Y.getD b 0], by simp; omega, by simp; omega, by rw [hY]; simp, ?_⟩
    simp only [↓reduceIte]
    rw [show a + (b + 1) = a + b + 1 by omega, hTk, hz rfl]
    simp

/-- `p + 8 i` equals `p + 8 j` only for `i = j`, both below `2^61`. -/
theorem addr_eq (p : BitVec 64) {i j : Nat} (hi : 8 * i < 2 ^ 64) (hj : 8 * j < 2 ^ 64) :
    CmpOp.apply .eq .W64 (p + BitVec.ofNat 64 (8 * i)) (p + BitVec.ofNat 64 (8 * j)) = decide (i = j) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have h' : BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (8 * j) := by
      have := congrArg (· - p) h
      simpa [BitVec.add_comm p, BitVec.add_sub_cancel] using this
    have := congrArg BitVec.toNat h'
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
    omega
  · rintro rfl; rfl

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {sizes xs : List Nat}
  {c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **The merge from the start's born words**: the right run's (57), the scratch's (59), the output
(58), in `v` and the scratch, pairwise apart. -/
theorem MuAt.regs (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {B : Cut2} (hro : 4 ∉ B.ro ∧ 5 ∉ B.ro ∧ 6 ∉ B.ro)
    (hbn : B.born = [4, 5, 6]) {g : Nat → BitVec 64} {d : DataMem} {W X Y N R : List Nat} {a b : Nat}
    (h : MuAt m0 sizes g d W X Y N R a b)
    (hlen : W.length + X.length + Y.length + N.length + R.length = xs.length) :
    RegionOk 816 σ S m0 B 4 (g 57) 8 ∧ RegionOk 816 σ S m0 B 5 (g 59) 8 ∧ RegionOk 816 σ S m0 B 6 (g 58) 8 ∧
      Apart (g 57) 8 (g 59) 8 ∧ Apart (g 57) 8 (g 58) 8 ∧ Apart (g 59) 8 (g 58) 8 := by
  have hb := pre_base hpre
  have hend := hb.v_end
  obtain ⟨ha, hbY, hXk, -, -, -, g57, -, g59, -, g58⟩ := h
  have hborn : ∀ r, r = 4 ∨ r = 5 ∨ r = 6 → r ∈ B.born := fun r hr => by
    rw [hbn]; rcases hr with rfl | rfl | rfl <;> decide
  rw [g57, g59, g58]
  exact ⟨ScratchSort.vwin_regionOk hb hro.1 (hborn 4 (by decide)) (by decide) (by omega),
    swin_regionOk hpre hro.2.1 (hborn 5 (by decide)) (by decide) (by omega),
    ScratchSort.vwin_regionOk hb hro.2.2 (hborn 6 (by decide)) (by decide) (by omega),
    apart_symm (sv_apart hpre (by decide) (by omega) (by omega)), words_apart (by omega) (by omega),
    sv_apart hpre (by decide) (by omega) (by omega)⟩

/-- **The merge from the start's aliases**: its three words' addresses. -/
theorem MuAt.al {B : Cut2} {g : Nat → BitVec 64} {e : MachineData} {L : List (Nat × Nat)}
    (hrs : B.rs = rs0 ++ (57, 8) :: (59, 8) :: (58, 8) :: L) :
    ∀ q ∈ [(Sym.var 57, 4, (0 : Int)), (.var 59, 5, 0), (.var 58, 6, 0)],
      q.1.eval (B.envAt k g e) = (B.envAt k g e).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  have z : BitVec.ofInt 64 0 = 0#64 := rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show g 57 = _
    rw [ScratchSort.base_of (B := B) (r := 4) (j := 57) (n := 8) (by rw [hrs]; rfl), z, BitVec.add_zero]
  · show g 59 = _
    rw [ScratchSort.base_of (B := B) (r := 5) (j := 59) (n := 8) (by rw [hrs]; rfl), z, BitVec.add_zero]
  · show g 58 = _
    rw [ScratchSort.base_of (B := B) (r := 6) (j := 58) (n := 8) (by rw [hrs]; rfl), z, BitVec.add_zero]

/-- `MuAt` across a leaf that keeps the pointers and every byte of `v` and the scratch. -/
theorem MuAt.keep (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {g g' : Nat → BitVec 64} {d d' : DataMem}
    {W X Y N R : List Nat} {a b : Nat} (h : MuAt m0 sizes g d W X Y N R a b)
    (hlen : W.length + X.length + Y.length + N.length + R.length = xs.length)
    (e : ∀ j, 57 ≤ j → j ≤ 61 → g' j = g j) (hk : ∀ a, ScratchSort.VS m0 a → d'.get? a = d.get? a) :
    MuAt m0 sizes g' d' W X Y N R a b := by
  have hb := pre_base hpre
  have hend := hb.v_end
  have hnws := hb.s_region.1.1
  unfold NoWrap at hnws
  obtain ⟨ha, hbY, hXk, ⟨G, hG, hv⟩, hscr, hT, g57, g61, g59, g60, g58⟩ := h
  have hvl := hv.1
  unfold NoWrap at hvl
  refine ⟨ha, hbY, hXk, ⟨G, hG, StackOffsets.UsizesAt.of_eq hv fun i hi => hk _ (.inl ?_)⟩,
    StackOffsets.UsizesAt.of_eq hscr fun i hi => hk _ (.inr ?_), hT, (e 57 (by decide) (by decide)).trans g57,
    (e 61 (by decide) (by decide)).trans g61, (e 59 (by decide) (by decide)).trans g59,
    (e 60 (by decide) (by decide)).trans g60, (e 58 (by decide) (by decide)).trans g58⟩
  · rw [hb.2.2.1, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    simp only [List.length_append, List.length_take, List.length_drop] at hi
    have hM := merge_length sizes X Y
    omega
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega

/-- **A leaf to the merge from the start** (`mu`), its state given. -/
theorem to_mu (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own)) (hcA : FrameCut A)
    (hm : Match (A.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + mu.i))
    {σ' : List (Nat × Sym)} (hok : edgeOkF 18 σ' A mu 4 Sy (writable A) = true) (hclo : Clo m0 c g)
    (e : ∀ j < 29, gOf σ' (A.envAt k g st.data) j = g j) {W X Y N R rs ds : List Nat} {a b : Nat}
    (hctx : MCtx m0 sizes xs eager c sp (gOf σ' (A.envAt k g st.data)) s.data.dmem W X Y N R rs ds)
    (hmu : MuAt m0 sizes (gOf σ' (A.envAt k g st.data)) s.data.dmem W X Y N R a b) :
    At2 k m0 816 (Out σ S m0) (Hv m0) mu (Pq rt σ S m0 mu (PMu m0 sizes xs eager c sp))
      (gOf σ' (A.envAt k g st.data)) s (rtRel σ.own) := by
  have hlen := hctx.2.2.2.2.2.2.1.length_eq
  simp only [List.length_append] at hlen
  obtain ⟨r4, r5, r6, a45, a46, a56⟩ := hmu.regs hpre (B := mu) (by decide) rfl hlen
  refine run_next hS hpre hA hcA frameCut_mu (by decide) hm hpc hok hclo e (by decide) (by decide) (by decide)
    (ext_ok (L := [(57, 8), (59, 8), (58, 8)]) rfl fun i hi => ?_) (born3 (L := []) rfl rfl a45 a46 a56)
    (al := [(.var 57, 4, 0), (.var 59, 5, 0), (.var 58, 6, 0)] ++ cAl) rfl (fun q hq => ?_) rfl
    ⟨W, X, Y, N, R, rs, ds, a, b, hctx, hmu⟩
  · match i, hi with
    | 0, _ => exact r4
    | 1, _ => exact r5
    | 2, _ => exact r6
  · rcases List.mem_append.mp hq with hq | hq
    · exact MuAt.al (L := []) rfl q hq
    · exact cAl_ok (B := mu) rfl hctx.1 hctx.2.2.2.2.2.1 q hq

/-- **From `mu`**: the two next words, indices of `sizes` (the panics refuted), to `mu1`. -/
theorem mu_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) mu (Pq rt σ S m0 mu (PMu m0 sizes xs eager c sp)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mu1 (Pq rt σ S m0 mu1 (PMu1 m0 sizes xs eager c sp)) g' st
          (rtRel σ.own) ∧ KeepM g g' ∧
        muLeft g' = muLeft g) st := by
  have hb := pre_base hpre
  have hend := hb.v_end
  obtain ⟨-, -, -, -, W, X, Y, N, R, rs, ds, a, b, hctx, hmu⟩ := hA.p
  obtain ⟨hclo, -, -, g66, g67, h68, hperm, -, -, hst, hds, -⟩ := id hctx
  obtain ⟨ha, hbY, hXk, ⟨G, hG, hv⟩, hscr, hT, g57, g61, g59, g60, g58⟩ := id hmu
  have hlen := hperm.length_eq
  simp only [List.length_append] at hlen
  have hML := merge_length sizes X Y
  set E := mu.envAt k g st.data with hE
  have hk := ScratchSort.keeps_at hb hS hA frameCut_mu
  obtain ⟨hsz, -, -, hslen⟩ := sizes_facts hpre hk
  have hr0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [← ScratchSort.base17 hA]; exact regions_of (B := mu) (r := 0) rfl
  have hv' : UsizesAt st.data.dmem (reg m0 .rdi)
      ((W ++ (mergeXY sizes X Y).take (a + b) ++ G) ++ (Y.drop b ++ (N ++ R))) := by
    simpa only [List.append_assoc] using hv
  have L4 : E.load 4 0 8 = BitVec.ofNat 64 (Y.getD b 0) := by
    rw [load_word (regions_of (B := mu) (r := 4) (j := 57) rfl) hv' (i := (W ++ (mergeXY sizes X Y).take (a + b) ++
      G).length + 0) (by rw [g57, BitVec.add_zero]; simp only [List.length_append, List.length_take]; congr 2; omega)
      (by simp; omega), getD_append_r]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show 0 < (Y.drop b).length by simp; omega),
      List.getElem?_drop, Nat.add_zero]
  have L5 : E.load 5 0 8 = BitVec.ofNat 64 (X.getD a 0) :=
    load_word (regions_of (B := mu) (r := 5) (j := 59) rfl) hscr (i := a) (by rw [g59, BitVec.add_zero]) ha
  have hYi : Y.getD b 0 < sizes.length :=
    hpre.2.2.2.1 _ (hperm.subset (by have := getD_mem hbY; simp only [List.mem_append]; tauto))
  have hXi : X.getD a 0 < sizes.length :=
    hpre.2.2.2.1 _ (hperm.subset (by have := getD_mem ha; simp only [List.mem_append]; tauto))
  have hlt : ∀ {u : Sym} {y : Nat}, u.eval E = BitVec.ofNat 64 y → y < sizes.length →
      (u.eval E).toNat < ((Sym.var 67).eval E).toNat := fun hx hy => by
    show (Sym.eval E _).toNat < (g 67).toNat
    rw [hx, g67, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslen, Nat.mod_eq_of_lt (by omega)]
    exact hy
  have e : ∀ j < 62, gOf σMu1 E j = g j := fun j hj => gOf_none (by revert hj; revert j; decide)
  have e66 : gOf σMu1 E 66 = g 66 := gOf_none (by decide)
  have e67 : gOf σMu1 E 67 = g 67 := gOf_none (by decide)
  have e68 : gOf σMu1 E 68 = g 68 := gOf_none (by decide)
  have g64 : gOf σMu1 E 64 = sp + BitVec.ofNat 64 (Y.getD b 0) * BitVec.ofNat 64 8 := by
    show BinOp.apply .add .W64 (g 66) (BinOp.apply .mul .W64 (E.load 4 0 8) (BitVec.ofNat 64 8)) = _
    rw [g66, L4]; simp only [BinOp.apply, low_W64, ext_W64]
  have g65 : gOf σMu1 E 65 = sp + BitVec.ofNat 64 (X.getD a 0) * BitVec.ofNat 64 8 := by
    show BinOp.apply .add .W64 (g 66) (BinOp.apply .mul .W64 (E.load 5 0 8) (BitVec.ofNat 64 8)) = _
    rw [g66, L5]; simp only [BinOp.apply, low_W64, ext_W64]
  have hsp : (sp, 8 * sizes.length) ∈ rsMine sizes sp (reg m0 .r9) c := by simp [rsMine]
  obtain ⟨-, -, -, -, -, -, sMu, -⟩ := phys_stack
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMu ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hc, _⟩ => (Quicksort.panic_false hc.1 (hlt L4 hYi)).elim,
      fun s ⟨_, hc, _⟩ => (Quicksort.panic_false hc.1 (hlt L5 hXi)).elim,
      fun s ⟨hm, hc, hpc⟩ => .done _ ⟨gOf σMu1 E, ?_, ⟨gOf_none (by decide), gOf_none (by decide)⟩, ?_⟩, trivial⟩
  · have hctx' := MCtx.next hctx (fun j hj => e j (by omega)) (e66.trans g66) (e67.trans g67) (e68.trans h68)
      (stackAt_leaf hm hr0 sMu hst hds)
    have hmu' := MuAt.keep hpre hmu hlen (fun j _ hj => e j (by omega))
      fun a ha => vs_kept0 hS hpre hA frameCut_mu hm wMerge_frame.2.2.2.1 ha
    obtain ⟨r4, r5, r6, a45, a46, a56⟩ := hmu'.regs hpre (B := mu1) (by decide) rfl hlen
    refine run_next hS hpre hA frameCut_mu frameCut_mu1 (by decide) hm hpc okMuMu1 hclo (fun j hj => e j (by omega))
      (by decide) (by decide) (by decide)
      (ext_ok (L := [(57, 8), (59, 8), (58, 8), (64, 8), (65, 8)]) rfl fun i hi => ?_)
      (born3 (L := [(64, 8), (65, 8)]) rfl rfl a45 a46 a56)
      (al := [(.var 57, 4, 0), (.var 59, 5, 0), (.var 58, 6, 0), (szG (.var 62), 7, 0), (szG (.var 63), 8, 0)] ++ cAl)
      rfl (fun q hq => ?_) rfl ⟨W, X, Y, N, R, rs, ds, a, b, hctx', hmu', L4, L5, g64, g65⟩
    · match i, hi with
      | 0, _ => exact r4
      | 1, _ => exact r5
      | 2, _ => exact r6
      | 3, _ =>
        show RegionOk 816 σ S m0 mu1 7 (gOf σMu1 E 64) 8
        rw [g64]; exact ScratchSort.size_regionOk hb hsp (by decide) (by decide) hYi
      | 4, _ =>
        show RegionOk 816 σ S m0 mu1 8 (gOf σMu1 E 65) 8
        rw [g65]; exact ScratchSort.size_regionOk hb hsp (by decide) (by decide) hXi
    · simp only [List.cons_append, List.mem_cons] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | hq
      · exact MuAt.al (L := [(64, 8), (65, 8)]) rfl _ (by simp)
      · exact MuAt.al (L := [(64, 8), (65, 8)]) rfl _ (by simp)
      · exact MuAt.al (L := [(64, 8), (65, 8)]) rfl _ (by simp)
      · show BinOp.apply .add .W64 (gOf σMu1 E 66) (BinOp.apply .mul .W64 (gOf σMu1 E 62) (BitVec.ofNat 64 8)) = _
        rw [ScratchSort.base_of (B := mu1) (r := 7) (j := 64) (n := 8) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
          BitVec.add_zero, g64, e66, g66]
        show BinOp.apply .add .W64 sp (BinOp.apply .mul .W64 (E.load 4 0 8) (BitVec.ofNat 64 8)) = _
        rw [L4]; simp only [BinOp.apply, low_W64, ext_W64]
      · show BinOp.apply .add .W64 (gOf σMu1 E 66) (BinOp.apply .mul .W64 (gOf σMu1 E 63) (BitVec.ofNat 64 8)) = _
        rw [ScratchSort.base_of (B := mu1) (r := 8) (j := 65) (n := 8) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
          BitVec.add_zero, g65, e66, g66]
        show BinOp.apply .add .W64 sp (BinOp.apply .mul .W64 (E.load 5 0 8) (BitVec.ofNat 64 8)) = _
        rw [L5]; simp only [BinOp.apply, low_W64, ext_W64]
      · exact cAl_ok (B := mu1) rfl hctx'.1 hctx'.2.2.2.2.2.1 q hq
  · unfold muLeft; rw [e 57 (by decide), e 59 (by decide), e 60 (by decide), e 61 (by decide)]

/-- **From `mu1`**: `is_less(Y[b], X[a])`, the lesser word written at the output (the merge's word
`a + b`); the next step (`mu`), or, a run done, the scratch's rest copied (`mf`). -/
theorem mu1_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    (hcpy : MemcpySpec (S - 816)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) mu1 (Pq rt σ S m0 mu1 (PMu1 m0 sizes xs eager c sp)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mu (Pq rt σ S m0 mu (PMu m0 sizes xs eager c sp)) g' st
          (rtRel σ.own) ∧ KeepM g g' ∧
        muLeft g' < muLeft g) ∨
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mf (Pq rt σ S m0 mf (PMf m0 sizes xs eager c)) g' st
          (rtRel σ.own) ∧ KeepM g g') ∨
      Stp st) st := by
  have hb := pre_base hpre
  have hend := hb.v_end
  have hnws := hb.s_region.1.1
  unfold NoWrap at hnws
  obtain ⟨-, -, -, -, W, X, Y, N, R, rs, ds, a, b, hctx, hmu, g62, g63, g64, g65⟩ := hA.p
  obtain ⟨hclo, -, -, g66, g67, h68, hperm, -, -, hst, hds, -, -, -, -, -, -, hX, hY, -, -, h55⟩ := id hctx
  obtain ⟨ha, hbY, hXk, ⟨G, hG, hv⟩, hscr, hT, g57, g61, g59, g60, g58⟩ := id hmu
  have hlen := hperm.length_eq
  simp only [List.length_append] at hlen
  have hML := merge_length sizes X Y
  set E := mu1.envAt k g st.data with hE
  have hk := ScratchSort.keeps_at hb hS hA frameCut_mu1
  obtain ⟨hsz, -, -, hslen⟩ := sizes_facts hpre hk
  have hr0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [← ScratchSort.base17 hA]; exact regions_of (B := mu1) (r := 0) rfl
  have hYi : Y.getD b 0 < sizes.length :=
    hpre.2.2.2.1 _ (hperm.subset (by have := getD_mem hbY; simp only [List.mem_append]; tauto))
  have hXi : X.getD a 0 < sizes.length :=
    hpre.2.2.2.1 _ (hperm.subset (by have := getD_mem ha; simp only [List.mem_append]; tauto))
  have L7 : E.load 7 0 8 = BitVec.ofNat 64 (sizes.getD (Y.getD b 0) 0) :=
    Sort4.load_size (by rw [regions_of (B := mu1) (r := 7) (j := 64) rfl, g64]) hsz hYi
  have L8 : E.load 8 0 8 = BitVec.ofNat 64 (sizes.getD (X.getD a 0) 0) :=
    Sort4.load_size (by rw [regions_of (B := mu1) (r := 8) (j := 65) rfl, g65]) hsz hXi
  obtain ⟨q, hq⟩ : ∃ q, decide (KeyLt sizes (Y.getD b 0) (X.getD a 0)) = q := ⟨_, rfl⟩
  have hflag : muFlag.eval E = Sort4.bitv q := by
    rw [← hq]
    exact lessBit_key (sx := .load 7 0 8) (sy := .load 8 0 8) (a := .var 62) (b := .var 63) sizes (by omega)
      (by omega) (ScratchSort.size_lt hsz _) (ScratchSort.size_lt hsz _) g62 g63 L7 L8
  -- The merge's word `a + b`, the runs left.
  obtain ⟨hj', hMz, hMt⟩ := Merge.front_step sizes (M := mergeXY sizes X Y) (i := a + b) hT ha hbY
  have hisl : Sort4.isLess sizes Y[b] X[a] = q := by
    rw [Quicksort.isLess_eq_keyLt, ← getD_getElem hbY, ← getD_getElem ha, hq]
  rw [hisl] at hMt
  rw [hisl, ← getD_getElem hbY, ← getD_getElem ha] at hMz
  obtain ⟨a', ha'⟩ : ∃ a', a' = if q then a else a + 1 := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', b' = if q then b + 1 else b := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = if q then Y.getD b 0 else X.getD a 0 := ⟨_, rfl⟩
  rw [← ha', ← hb'] at hMt
  rw [← hz] at hMz
  have hab : a' + b' = a + b + 1 := by subst ha' hb'; cases q <;> simp <;> omega
  rw [← hab] at hMt
  have ha'X : a' ≤ X.length := by subst ha'; cases q <;> simp <;> omega
  have hb'Y : b' ≤ Y.length := by subst hb'; cases q <;> simp <;> omega
  have hz64 : z < 2 ^ 64 := by rw [hz]; split <;> omega
  have hMd : (mergeXY sizes X Y).drop (a + b) = z :: (mergeXY sizes X Y).drop (a + b + 1) := by
    rw [List.drop_eq_getElem_cons hj', hMz]
  obtain ⟨P, w0, G', hP, hG', hold, hnew⟩ := mu_lists (W := W) (N := N) (R := R) q ha hbY hG hMd
    fun h => by rw [hz, h]; rfl
  rw [← ha'] at hG'
  rw [← hb'] at hold
  rw [← ha', ← hb'] at hnew
  -- The step's memory: the output word written, the scratch kept.
  have hout : muOut.eval E = BitVec.ofNat 64 z := by
    show (if (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (muFlag.eval E) (muFlag.eval E)) (BitVec.ofNat 64 0))) = true
      then g 62 else g 63) = _
    rw [hflag, sel_bitv, Bool.not_not, g62, g63, hz]
    cases q <;> rfl
  have hmem : ∀ {s : MachineState} {Sy : SState}, Match E Sy s.data →
      (∀ t < 8, findWrite 6 t Sy.mem = some (muOut, t)) → writesWithin Sy lim6 = true →
      UsizesAt s.data.dmem (reg m0 .rdi) (W ++ (mergeXY sizes X Y).take (a' + b') ++ G' ++ Y.drop b' ++ N ++ R) ∧
        UsizesAt s.data.dmem (reg m0 .rdx) X := by
    intro s Sy hm hw hww
    have hword := Coarsen.usize_leaf (off := 0) hm (regions_of (B := mu1) (r := 6) (j := 58) rfl) (by decide)
      fun t ht => by rw [Nat.zero_add]; exact hw t ht
    rw [hout, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz64, g58, BitVec.add_zero] at hword
    have hLlen : (P ++ [w0] ++ (G' ++ Y.drop b' ++ N ++ R)).length = xs.length := by
      rw [← hold]; simp only [List.length_append, List.length_take, List.length_drop]; omega
    simp only [List.length_append, List.length_singleton, List.length_drop] at hLlen
    rw [hold] at hv
    have hR6 : ∀ a, ScratchSort.VS m0 a → ¬InRange (g 58) 8 a → s.data.dmem.get? a = st.data.dmem.get? a :=
      fun a ha hn => vs_kept hS hpre hA frameCut_mu1 (j6 := 58) rfl hm hww ha hn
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
  have e57 : muR57.eval E = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + (X.length + b'))) := by
    show BinOp.apply .add .W64 (g 57) (BinOp.apply .mul .W64 (UnOp.apply (.zext .W8) .W32 (muFlag.eval E))
      (BitVec.ofNat 64 8)) = _
    rw [hflag, zext_bitv, g57, step8]
    congr 3
    subst hb'; cases q <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have e59 : muR59.eval E = reg m0 .rdx + BitVec.ofNat 64 (8 * a') := by
    show BinOp.apply .add .W64 (g 59) (BinOp.apply .mul .W64 (UnOp.apply (.zext .W8) .W32
      (BinOp.apply .merge .W8 (UnOp.apply .trunc .W32 (muFlag.eval E))
        (BinOp.apply .xor .W8 (UnOp.apply .trunc .W32 (muFlag.eval E)) (BitVec.ofNat 64 1)))) (BitVec.ofNat 64 8)) = _
    rw [hflag, t32_bitv, notB_bitv, zext_bitv, g59, step8]
    congr 3
    subst ha'; cases q <;> simp
  have e58 : (add64 (.lit 8) (.var 58)).eval E = reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + (a' + b'))) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 58) = _
    rw [g58, inc8, hab]
    rfl
  have c60 : CmpOp.apply .eq .W64 (muR59.eval E) (g 60) = decide (a' = X.length) := by
    rw [e59, g60, addr_eq _ (by omega) (by omega)]
  have c61 : CmpOp.apply .eq .W64 (muR57.eval E) (g 61) = decide (b' = Y.length) := by
    rw [e57, g61, show 8 * (W.length + (X.length + Y.length)) = 8 * (W.length + (X.length + Y.length)) from rfl,
      addr_eq _ (by omega) (by omega)]
    simp only [decide_eq_decide]; omega
  obtain ⟨-, -, -, -, -, -, -, sMu10, sMu11, sMu12⟩ := phys_stack
  obtain ⟨w0o, w1o, w2o, w0w, w1w, w2w⟩ := wMu1_out
  obtain ⟨c0sp, c0di, c0si, c0dx, c2sp, c2di, c2si, c2dx⟩ := wMu1_call
  -- A run done: the scratch's rest copied.
  have hfin : ∀ {s : MachineState} {Sy : SState}, Match E Sy s.data →
      Stop.Ok E k s (.call "memcpy" 305) → callOk2 [] [] [] mu1 mf 4 Sy (writable mu1) clim3 [] = true →
      StackKept Sy = true → (∀ t < 8, findWrite 6 t Sy.mem = some (muOut, t)) → writesWithin Sy lim6 = true →
      Sy.reg .rsp = some (.ptr 0 0) → Sy.reg .rdi = some (add64 (.lit 8) (.var 58)) → Sy.reg .rsi = some muR59 →
      Sy.reg .rdx = some (.bin .sub .W64 (.var 60) muR59) → (a' = X.length ∨ b' = Y.length) →
      Eventually (step1 Host.exe) (fun st =>
        (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mf (Pq rt σ S m0 mf (PMf m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
          KeepM g g') ∨ Stp st) s := by
    intro s Sy hm hpc hok hsk hw hww hsp hdi hsi hdx h0
    obtain ⟨hv', hscr'⟩ := hmem hm hw hww
    have hdropX := usizes_drop hscr' a' ha'X
    refine to_mf hS hpre hcpy hA frameCut_mu1 (j4 := 57) (j5 := 59) (j6 := 58) (L := [(64, 8), (65, 8)]) rfl rfl hm
      hsp hpc hok (MCtx.next hctx (fun _ _ => rfl) g66 g67 h68 (stackAt_leaf hm hr0 hsk hst hds)) hv'
      (ys := X.drop a') (o := a') (by rw [hG', List.length_drop]) hdropX (by simp; omega) ?_ ?_ ?_ ?_
    · rw [List.append_assoc]
      conv_rhs => rw [← List.take_append_drop (a' + b') (mergeXY sizes X Y), hMt]
      refine congrArg ((mergeXY sizes X Y).take (a' + b') ++ ·) ?_
      rcases h0 with h0 | h0
      · rw [List.drop_eq_nil_of_le (by omega : X.length ≤ a'), List.nil_merge, List.nil_append]
      · rw [List.drop_eq_nil_of_le (by omega : Y.length ≤ b'), List.merge_right, List.append_nil]
    · show s.data.regs.get64 .rdi = _
      rw [hm.regs .rdi _ hdi, e58, List.length_take, Nat.min_eq_left (by omega)]
    · show s.data.regs.get64 .rsi = _
      rw [hm.regs .rsi _ hsi, e59]
    · show s.data.regs.get64 .rdx = _
      rw [hm.regs .rdx _ hdx, List.length_drop]
      show BinOp.apply .sub .W64 (g 60) (muR59.eval E) = _
      rw [g60, e59]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact sub_addr _ ha'X
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMu1 ⟨rfl, trivial, rfl, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨gOf σMuN E, ?_, ⟨gOf_none (by decide), gOf_none
        (by decide)⟩, ?_⟩),
      fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the scratch done
    have h1 : CmpOp.apply .eq .W64 (muR59.eval E) (g 60) = true := hc.1
    rw [c60, decide_eq_true_eq] at h1
    exact (hfin hm hpc okMu1Mf sMu10 w0o w0w c0sp c0di c0si c0dx (.inl h1)).mono
      fun _ h => h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h)
  · -- the next step
    have h1 : (!(CmpOp.apply .eq .W64 (muR57.eval E) (g 61))) = true := hc.1
    have h2 : CmpOp.apply .eq .W64 (muR59.eval E) (g 60) = false := hc.2.1
    rw [c61] at h1
    rw [c60] at h2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1 h2
    obtain ⟨hv', hscr'⟩ := hmem hm w1o w1w
    have e : ∀ j < 57, gOf σMuN E j = g j := fun j hj => gOf_none (by revert hj; revert j; decide)
    refine to_mu hS hpre hA frameCut_mu1 hm hpc okMu1Mu hclo (fun j hj => e j (by omega))
      (MCtx.next hctx (fun j hj => e j (by omega)) ((gOf_none (by decide)).trans g66)
        ((gOf_none (by decide)).trans g67) ((gOf_none (by decide)).trans h68) (stackAt_leaf hm hr0 sMu11 hst hds))
      ⟨by omega, by omega, hXk, ⟨G', hG', hv'⟩, hscr', hMt, e57, (gOf_none (by decide)).trans g61, e59,
        (gOf_none (by decide)).trans g60, e58⟩
  · unfold muLeft
    show (g 61 - muR57.eval E).toNat + (g 60 - muR59.eval E).toNat < (g 61 - g 57).toNat + (g 60 - g 59).toNat
    rw [e57, e59, g57, g59, g60, g61, sub_addr _ (by omega), sub_addr _ (by omega), sub_addr _ (by omega),
      sub_addr _ (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · -- the right run done
    have h1 : (!(CmpOp.apply .eq .W64 (muR57.eval E) (g 61))) = false := hc.1
    rw [c61, Bool.not_eq_false', decide_eq_true_eq] at h1
    exact (hfin hm hpc okMu1Mf2 sMu12 w2o w2w c2sp c2di c2si c2dx (.inr h1)).mono
      fun _ h => h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h)

/-- **The merge from the start runs to `mf`**: by induction on the words left. -/
theorem mu_run (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    (hcpy : MemcpySpec (S - 816)) :
    ∀ n {g : Nat → BitVec 64} {st : MachineState}, muLeft g = n →
      At2 k m0 816 (Out σ S m0) (Hv m0) mu (Pq rt σ S m0 mu (PMu m0 sizes xs eager c sp)) g st (rtRel σ.own) →
      Eventually (step1 Host.exe) (fun st =>
        (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mf (Pq rt σ S m0 mf (PMf m0 sizes xs eager c)) g' st
            (rtRel σ.own) ∧ KeepM g g') ∨
        Stp st) st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g st hn hA
    refine Eventually.bind (mu_step hp hS hpre hA) fun s ⟨g1, hB, e1, hl⟩ => ?_
    refine Eventually.bind (mu1_step (Stp := Stp) hp hS hpre hcpy hB) fun s' h => ?_
    rcases h with ⟨g2, hA2, e2, hl2⟩ | ⟨g2, h, e2⟩ | h
    · exact (ih _ (by omega) rfl hA2).mono fun _ h =>
        h.imp (fun ⟨g3, h3, e3⟩ => ⟨g3, h3, e1.trans (e2.trans e3)⟩) id
    · exact .done _ (.inl ⟨g2, h, e1.trans e2⟩)
    · exact .done _ (.inr h)

omit [Host] in
/-- `(-8 + p) + 8 N`: `p + 8 (N - 1)`. -/
theorem m8_addr (p : BitVec 64) {N : Nat} (hN : 0 < N) :
    BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) p)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 8)) = p + BitVec.ofNat 64 (8 * (N - 1)) := by
  have := dec8_addr p (N - 1)
  rw [show N - 1 + 1 = N by omega] at this
  rw [← this]
  simp only [BinOp.apply, low_W64, ext_W64, Sort4.ofNat_mul8]
  rw [BitVec.add_assoc]

/-- **From `mc`**: the shorter run in the scratch; the merge from the start when the left run is not
longer, else from the end. -/
theorem mc_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) mc (Pq rt σ S m0 mc (PMc m0 sizes xs eager c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mu (Pq rt σ S m0 mu (PMu m0 sizes xs eager c sp)) g' st
          (rtRel σ.own) ∧ KeepM g g') ∨
      ∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) md (Pq rt σ S m0 md (PMd m0 sizes xs eager c sp)) g' st
          (rtRel σ.own) ∧ KeepM g g') st := by
  have hb := pre_base hpre
  have hend := hb.v_end
  have hnws := hb.s_region.1.1
  unfold NoWrap at hnws
  obtain ⟨-, -, -, -, -, -, hhalf, -⟩ := id hpre
  obtain ⟨-, -, -, -, hclo, hmg, h49, h68, W, X, Y, N, R, rs, ds, hv, hperm, hW, hhd, hst, hds, hN, hNR, hN49, h23,
    h50, h52, h53, h54, hX, hY, hX0, hY0, h55, h56, h57, hscr⟩ := hA.p
  have hlen := hperm.length_eq
  simp only [List.length_append] at hlen
  have hML := merge_length sizes X Y
  set E := mc.envAt k g st.data with hE
  have hr0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [← ScratchSort.base17 hA]; exact regions_of (B := mc) (r := 0) rfl
  have hk := ScratchSort.keeps_at hb hS hA frameCut_mc
  obtain ⟨-, hcsp, hclen, hslen⟩ := sizes_facts hpre hk
  have r3 : E.regions[3]? = some (c, 16) := by rw [regions_of (B := mc) (r := 3) (j := 20) rfl, hclo.2.2]
  have L38 : E.load 3 8 8 = BitVec.ofNat 64 sizes.length := Coarsen.load_usize r3 hclen
  have L30 : E.load 3 0 8 = sp := by
    rw [Coarsen.load_usize (off := 0) r3 (by rw [BitVec.add_zero]; exact hcsp)]; simp
  have hg3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hg5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have e56 : g 56 = BitVec.ofNat 64 (min X.length Y.length) := ofNat_of_toNat h56
  have hscrE : (scrEnd.eval E) = reg m0 .rdx + BitVec.ofNat 64 (8 * min X.length Y.length) :=
    addr_eval (E := E) (a := .var 3) (i := .var 56) hg3 e56
  have hctx : ∀ {g' : Nat → BitVec 64} {d' : DataMem}, (∀ j < 56, g' j = g j) → g' 66 = sp →
      g' 67 = BitVec.ofNat 64 sizes.length → g' 68 = c → StackAt d' (rspOf m0 - BitVec.ofNat 64 816) rs ds →
      MCtx m0 sizes xs eager c sp g' d' W X Y N R rs ds := fun e e66 e67 e68 hst' => by
    obtain ⟨c18, c19, c20⟩ := hclo
    refine ⟨⟨(e 18 (by decide)).trans c18, (e 19 (by decide)).trans c19, (e 20 (by decide)).trans c20⟩, ?_,
      by rwa [e 49 (by decide)], e66, e67, e68, hperm, hW, hhd, hst', hds, by rwa [e 33 (by decide)], hNR,
      by rwa [e 49 (by decide)], by rwa [e 23 (by decide)], by rwa [e 50 (by decide)], by rwa [e 54 (by decide)],
      hX, hY, hX0, hY0, by rwa [e 55 (by decide)]⟩
    unfold MgOk; rw [e 27 (by decide)]; exact hmg
  obtain ⟨sMc0, sMc1, -⟩ := phys_stack
  obtain ⟨f0, f1, -⟩ := wMerge_frame
  have hv' : ∀ {s : MachineState} {Sy : SState}, Match E Sy s.data → writesWithin Sy [(0, 0, 816)] = true →
      UsizesAt s.data.dmem (reg m0 .rdi) (W ++ X ++ Y ++ N ++ R) ∧
        (∀ a, ScratchSort.VS m0 a → s.data.dmem.get? a = st.data.dmem.get? a) := fun hm hw =>
    ⟨v_frame hS hpre hA frameCut_mc hm hw (by simp; omega) hv, fun a ha => vs_kept0 hS hpre hA frameCut_mc hm hw ha⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMc ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨gOf σMu E, ?_, ⟨gOf_none (by decide), gOf_none (by decide)⟩⟩), fun s ⟨hm,
        hc, hpc⟩ => .done _ (.inr ⟨gOf σMd E, ?_, ⟨gOf_none (by decide), gOf_none (by decide)⟩⟩),
      trivial⟩
  · -- the left run not longer: from the start
    have h1 : (CmpOp.apply .ult .W64 (g 52) (g 53) || CmpOp.apply .eq .W64 (g 52) (g 53)) = true := hc.1
    rw [ult_toNat, eq_toNat, h52, h53] at h1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    have hle : X.length ≤ Y.length := by omega
    have hmin : min X.length Y.length = X.length := Nat.min_eq_left hle
    rw [show (if Y.length < X.length then Y else X) = X from ite_eq_right (by omega)] at hscr
    obtain ⟨hvs, hk'⟩ := hv' hm f0
    have e : ∀ j < 57, gOf σMu E j = g j := fun j hj => gOf_none (by revert hj; revert j; decide)
    refine to_mu hS hpre hA frameCut_mc hm hpc okMcMu hclo (fun j hj => e j (by omega))
      (hctx (fun j hj => e j (by omega)) L30 L38 ((gOf_none (by decide)).trans h68)
        (stackAt_leaf hm hr0 sMc0 hst hds))
      (a := 0) (b := 0) ⟨hX0, hY0, by omega, ⟨X, by simp, by simpa using hvs⟩,
        StackOffsets.UsizesAt.of_eq hscr fun i hi => hk' _ (.inr ?_), by simp, ?_, ?_, ?_, ?_, ?_⟩
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · show g 57 = _; rw [h57]; simp
    · show (add64 (.var 5) (mul8 (.var 23))).eval E = _
      rw [addr_eval (E := E) (a := .var 5) (i := .var 23) hg5 (ofNat_of_toNat h23)]
      simp only [Nat.add_assoc]
    · show g 3 = _; rw [hg3]; simp
    · show scrEnd.eval E = _; rw [hscrE, hmin]
    · show g 55 = _; rw [h55]; simp
  · -- the left run longer: from the end
    have h1 : (CmpOp.apply .ult .W64 (g 52) (g 53) || CmpOp.apply .eq .W64 (g 52) (g 53)) = false := hc.1
    rw [ult_toNat, eq_toNat, h52, h53] at h1
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1
    have hlt : Y.length < X.length := by omega
    have hmin : min X.length Y.length = Y.length := Nat.min_eq_right hlt.le
    rw [show (if Y.length < X.length then Y else X) = Y from ite_eq_left hlt] at hscr
    obtain ⟨hvs, hk'⟩ := hv' hm f1
    have e : ∀ j < 58, gOf σMd E j = g j := fun j hj => gOf_none (by revert hj; revert j; decide)
    refine to_md hS hpre hA frameCut_mc hm hpc okMcMd hclo (fun j hj => e j (by omega))
      (hctx (fun j hj => e j (by omega)) L30 L38 ((gOf_none (by decide)).trans h68)
        (stackAt_leaf hm hr0 sMc1 hst hds))
      (a := X.length) (b := Y.length) ⟨hX0, le_rfl, hY0, le_rfl, by omega,
        ⟨Y, rfl, by simpa [List.drop_eq_nil_of_le (show (mergeXY sizes X Y).length ≤ X.length + Y.length by omega)]
          using hvs⟩,
        StackOffsets.UsizesAt.of_eq hscr fun i hi => hk' _ (.inr ?_), by simp [List.take_of_length_le, hML], ?_, ?_,
        ?_, ?_, ?_⟩
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · exact h57
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (g 57) = _
      rw [h57, show W.length + X.length = W.length + (X.length - 1) + 1 by omega, dec8_addr]
    · show scrEnd.eval E = _; rw [hscrE, hmin]
    · show BinOp.apply .add .W64 (scrEnd.eval E) (BitVec.ofNat 64 18446744073709551608) = _
      rw [hscrE, hmin, show Y.length = Y.length - 1 + 1 by omega, add_m8]
      simp
    · show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (g 5))
        (BinOp.apply .mul .W64 (g 23) (BitVec.ofNat 64 8)) = _
      rw [hg5, ofNat_of_toNat h23, m8_addr _ (by omega),
        show W.length + X.length + Y.length - 1 = W.length + (X.length + Y.length - 1) by omega]

/-- The facts after a merge, in one: the merge loop's head (`mh`), the stack the one below the merged
top, or the push (`ps`); the scan kept. -/
abbrev MergeOut (Stp : MachineState → Prop)
    (rt : Runtime) (S : Nat) (σ : RtState) (eager : Bool) (sizes xs : List Nat) (c : BitVec 64)
    (m0 : MachineData) (k : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 sizes xs eager c)) g' st
      (rtRel σ.own) ∧ ToMh g g') ∨
  (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
    g' 23 = g 23) ∨ Stp st

/-- `MergeOut` from a later cut of the same merge. -/
theorem MergeOut.keep {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {sizes xs : List Nat} {c : BitVec 64}
    {m0 : MachineData} {k : Nat} {g g1 : Nat → BitVec 64} (e : KeepM g g1) {st : MachineState}
    (h : MergeOut Stp rt S σ eager sizes xs c m0 k g1 st) : MergeOut Stp rt S σ eager sizes xs c m0 k g st :=
  h.imp (fun ⟨g', h, e'⟩ => ⟨g', h, e'.keep e⟩) fun h =>
    h.imp (fun ⟨g', h, e'⟩ => ⟨g', h, e'.trans e.1⟩) id

/-- **From the physical merge's `memcpy`** (`cp`): the merge done, to `mh` or `ps`. -/
theorem cp_run (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    (hcpy : MemcpySpec (S - 816)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) cp (Pq rt σ S m0 cp (PCp m0 sizes xs eager c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (MergeOut Stp rt S σ eager sizes xs c m0 k g) st := by
  have hmf : ∀ {s : MachineState} {g1 : Nat → BitVec 64}, KeepM g g1 → ((∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mf
      (Pq rt σ S m0 mf (PMf m0 sizes xs eager c)) g' s (rtRel σ.own) ∧ KeepM g1 g') ∨ Stp s) →
      Eventually (step1 Host.exe) (MergeOut Stp rt S σ eager sizes xs c m0 k g) s := fun e1 h => by
    rcases h with ⟨g', h, e2⟩ | h
    · exact (mf_step hp hS hpre h).mono fun _ h => MergeOut.keep (e1.trans e2) (h.elim .inl fun h => .inr (.inl h))
    · exact .done _ (.inr (.inr h))
  refine Eventually.bind (cp_step (Stp := Stp) hp hS hpre hcpy hA) fun s h => ?_
  rcases h with ⟨g1, h, e1⟩ | h | h | h
  · refine Eventually.bind (mc_step (sp := sp) hp hS hpre h) fun s h => ?_
    rcases h with ⟨g2, h, e2⟩ | ⟨g2, h, e2⟩
    · exact Eventually.bind (mu_run (Stp := Stp) hp hS hpre hcpy _ rfl h) fun _ h => hmf (e1.trans e2) h
    · exact Eventually.bind (md_run (Stp := Stp) hp hS hpre hcpy _ rfl h) fun _ h => hmf (e1.trans e2) h
  · exact .done _ (.inl h)
  · exact .done _ (.inr (.inl h))
  · exact .done _ (.inr (.inr h))

/-- **A merge** (`m51`): its runs' `quicksort`s, then the physical merge; to `mh` or `ps`. -/
theorem m51_run (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {Sq : Nat} (hSq : Sq + 816 ≤ S) (hqs : eager = false → QuicksortS Stp rt Sq 126) (hcpy : MemcpySpec (S - 816))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) m51 (Pq rt σ S m0 m51 (PM51 m0 sizes xs eager c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (MergeOut Stp rt S σ eager sizes xs c m0 k g) st := by
  have hcp : ∀ {s : MachineState} {g' : Nat → BitVec 64}, KeepM g g' →
      At2 k m0 816 (Out σ S m0) (Hv m0) cp (Pq rt σ S m0 cp (PCp m0 sizes xs eager c)) g' s (rtRel σ.own) →
      Eventually (step1 Host.exe) (MergeOut Stp rt S σ eager sizes xs c m0 k g) s := fun e h =>
    (cp_run hp hS hpre hcpy h).mono fun _ => MergeOut.keep e
  have hqb : ∀ {s : MachineState} {g' : Nat → BitVec 64}, KeepM g g' →
      At2 k m0 816 (Out σ S m0) (Hv m0) qb (Pq rt σ S m0 qb (PQb m0 sizes xs eager c)) g' s (rtRel σ.own) →
      Eventually (step1 Host.exe) (MergeOut Stp rt S σ eager sizes xs c m0 k g) s := fun e1 h => by
    refine Eventually.bind (qb_step hp hS hpre hSq hqs h) fun s h => ?_
    rcases h with ⟨g2, h, e2⟩ | h
    · refine Eventually.bind (qr_step hp hS hpre h) fun s h => ?_
      rcases h with ⟨g3, h, e3⟩ | ⟨g3, h, e3⟩ | ⟨g3, h, e3⟩
      · exact hcp ((e1.trans e2).trans e3) h
      · exact .done _ (.inl ⟨g3, h, e3.keep (e1.trans e2)⟩)
      · exact .done _ (.inr (.inl ⟨g3, h, e3.trans ((e1.trans e2).1)⟩))
    · exact .done _ (.inr (.inr h))
  refine Eventually.bind (m51_step hp hS hpre hA) fun s h => ?_
  rcases h with ⟨g1, h, e1⟩ | ⟨g1, h, e1⟩ | ⟨g1, h, e1⟩ | ⟨g1, h, e1⟩ | ⟨g1, h, e1⟩
  · refine Eventually.bind (qa_step hp hS hpre hSq hqs h) fun s h => ?_
    rcases h with ⟨g2, h, e2⟩ | h
    · refine Eventually.bind (ql_step hp hS hpre h) fun s h => ?_
      rcases h with ⟨g3, h, e3⟩ | ⟨g3, h, e3⟩ | ⟨g3, h, e3⟩ | ⟨g3, h, e3⟩
      · exact hcp ((e1.trans e2).trans e3) h
      · exact hqb ((e1.trans e2).trans e3) h
      · exact .done _ (.inl ⟨g3, h, e3.keep (e1.trans e2)⟩)
      · exact .done _ (.inr (.inl ⟨g3, h, e3.trans ((e1.trans e2).1)⟩))
    · exact .done _ (.inr (.inr h))
  · exact hqb e1 h
  · exact hcp e1 h
  · exact .done _ (.inl ⟨g1, h, e1⟩)
  · exact .done _ (.inr (.inl ⟨g1, h, e1⟩))

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
