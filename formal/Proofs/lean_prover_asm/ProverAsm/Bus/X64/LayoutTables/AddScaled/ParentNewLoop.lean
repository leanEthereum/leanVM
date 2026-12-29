module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentNew
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the new node's relink loop

`us8` checks the new node's length (`10 - mid`, at least four): the unrolled loop runs once (`un0` to `un4`,
children 0 to 3, `EQ`), then the remainder one child at a time (`un5`, `un6`, `ER`). A cut's regions are the
loop's edges and the lengths in the parent's and the new node's blocks, and a child's (`fresh_parts`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq usize_wrote load_usize base_of gOf_some gOf_cut)
open ProverAsm.Bus.X64.LayoutTables.Clone (BlocksOk InW)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-! ## A cut's regions -/

/-- **A region of a cut** with the standard regions then `L`. -/
theorem reg_at {B : Cut2} {L : List (Nat × Nat)} (hrs : B.rs = rs0 ++ L) {gB : Nat → BitVec 64} {r : Nat}
    {b : BitVec 64} {n : Nat} (hr : 6 ≤ r) (h : (B.regions gB)[r]? = some (b, n)) :
    ∃ x, L[r - 6]? = some (x, n) ∧ b = gB x := by
  rw [Cut.regions_get, hrs, List.getElem?_append_right (by simp [rs0]; omega)] at h
  change ((L[r - 6]?).map fun p => (gB p.1, p.2)) = _ at h
  cases hq : L[r - 6]? with
  | none => rw [hq] at h; cases h
  | some q =>
    simp only [hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨q.1, by rw [← h.2], h.1.symm⟩

/-- Two ranges of nodes apart, at offsets. -/
theorem apart_sub {a b : BitVec 64} {N M o n o' n' : Nat} (hnwa : NoWrap a N) (hnwb : NoWrap b M)
    (h : Apart a N b M) (ho : o + n ≤ N) (ho' : o' + n' ≤ M) (hn : 0 < n) (hn' : 0 < n') :
    Apart (off a o) n (off b o') n' := by
  unfold NoWrap at hnwa hnwb
  unfold Apart at h ⊢
  rw [off, off, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- Two ranges of one node apart. -/
theorem apart_same {a : BitVec 64} {N o n o' n' : Nat} (hnw : NoWrap a N) (ho : o + n ≤ N) (ho' : o' + n' ≤ N)
    (hn : 0 < n) (hn' : 0 < n') (h : o + n ≤ o' ∨ o' + n' ≤ o) : Apart (off a o) n (off a o') n' := by
  unfold NoWrap at hnw
  unfold Apart
  rw [off, off, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- **A cut's regions from 6 on, new**: each in a block of the world, pairwise apart. -/
theorem fresh_parts (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {σ : RtState}
    {bl : List (BitVec 64 × Nat)} {d : MachineData} (hk0 : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
        (hWM : WorldM rt σ0 m0 tf σ bl d)
    {B : Cut2} (hc : Std0 B = true) {L : List (Nat × Nat)} (hrs : B.rs = rs0 ++ L)
    (hborn : ∀ k < L.length, 6 + k ∈ B.born) {gB : Nat → BitVec 64}
    (h17 : gB 17 = rspOf m0 - BitVec.ofNat 64 368) (h5 : gB 5 = reg m0 .rdi)
    (hgot : gB 18 = gotAddr "malloc" ∧ gB 19 = gotAddr "memcpy" ∧ gB 20 = gotAddr "free" ∧
      gB 21 = gotAddr "memmove")
    (hin : ∀ q ∈ L, 0 < q.2 ∧ ∃ t ∈ bl, ∃ o, o + q.2 ≤ t.2 ∧ gB q.1 = t.1 + BitVec.ofNat 64 o)
    (hap : L.Pairwise fun x y => Apart (gB x.1) x.2 (gB y.1) y.2) :
    Fresh2 m0 d (Out 368 (xs0 m0 tf) σ0 S m0) B gB 6 := by
  refine fresh_worldM_rw hpre hS hk0 hWM hc h17 h5 hgot (fun r hr b sz hb => ?_)
    fun r r2 hr hr2 hne b sz b2 sz2 hb hb2 => ?_
  · obtain ⟨x, hx, rfl⟩ := reg_at hrs hr hb
    have hlt : r - 6 < L.length := (List.getElem?_eq_some_iff.mp hx).1
    obtain ⟨h0, t, ht, o, ho, he⟩ := hin _ (List.mem_of_getElem? hx)
    exact ⟨by have := hborn (r - 6) hlt; rwa [show 6 + (r - 6) = r by omega] at this, h0, t, ht, o, ho, he⟩
  · obtain ⟨x, hx, rfl⟩ := reg_at hrs hr hb
    obtain ⟨y, hy, rfl⟩ := reg_at hrs hr2 hb2
    obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.mp hy
    have hpw := List.pairwise_iff_getElem.mp hap
    rcases Nat.lt_or_gt_of_ne (show r - 6 ≠ r2 - 6 by omega) with h | h
    · have := hpw _ _ h1 h2 h
      rw [e1, e2] at this
      exact this
    · have := hpw _ _ h2 h1 h
      rw [e1, e2] at this
      exact apart_symm this

end

/-! ## The loop's facts -/

/-- The new node's child `J` is its parent's child `mid + 1 + J`. -/
theorem hR0_edge {b a : BitVec 64} {ks : List KV} {es : List Node} {i : Nat} {l : Node} {J : Nat}
    (hJ : J < (hR0 b (.mk a ks es) i l).edges.length) :
    midOld i + 1 + J < (es.set i l).length ∧
      (hR0 b (.mk a ks es) i l).edges[J] = (es.set i l)[midOld i + 1 + J]'(by
        have : J < ((es.set i l).drop (midOld i + 1)).length := hJ
        simp only [List.length_drop] at this; omega) := by
  have : J < ((es.set i l).drop (midOld i + 1)).length := hJ
  simp only [List.length_drop] at this
  exact ⟨by omega, List.getElem_drop ..⟩

/-- The unrolled loop's facts, at its `j`-th child (loaded, `ld`): the counter (146) `0`, its end (147) four, the
remainder (148) `7 - mid`, the four edges (149), the lengths' words (167, 168). -/
abbrev EQ (j : Nat) (ld : Bool) : Node → Nat → Node → (Nat → BitVec 64) → Prop := fun p i l g' =>
  (g' 146).toNat = 0 ∧ (g' 147).toNat = 4 ∧ (g' 148).toNat = 7 - midOld i ∧ g' 149 = off (g' 130) 544 ∧
    g' 167 = off (g' 100) 538 ∧ g' 168 = off (g' 130) 538 ∧
    (ld = true → ∃ h : j < (hR0 (g' 130) p i l).edges.length, g' 166 = (hR0 (g' 130) p i l).edges[j].addr)

/-- The remainder's facts at child `J` (146) (loaded, `ld`): the steps left (148), its edge (149), the lengths'
words. -/
abbrev ER (J : Nat) (ld : Bool) : Node → Nat → Node → (Nat → BitVec 64) → Prop := fun p i l g' =>
  (g' 146).toNat = J ∧ 4 ≤ J ∧ J < 11 - midOld i ∧ (g' 148).toNat = 11 - midOld i - J ∧
    g' 149 = off (g' 130) (544 + 8 * J) ∧ g' 167 = off (g' 100) 538 ∧ g' 168 = off (g' 130) 538 ∧
    (ld = true → ∃ h : J < (hR0 (g' 130) p i l).edges.length, g' 166 = (hR0 (g' 130) p i l).edges[J].addr)

/-- **`CNew` with other ghosts** that agree on the ones it reads. -/
theorem cnew_ghosts {J : Nat} {E E' : Node → Nat → Node → (Nat → BitVec 64) → Prop} {p : Node} {i : Nat}
    {cx : Path} {l : Node} {kup : KV} {r : Node} {g' g'' : Nat → BitVec 64} {d : DataMem}
    (h : CNew J E p i cx l kup r g' d) (hg : ∀ j, NewG j → g'' j = g' j) (hE : E' p i l g'') :
    CNew J E' p i cx l kup r g'' d := by
  obtain ⟨hL, hLk, ⟨hm, e137, e134, e140⟩, ⟨hm', hv⟩, g141, hRl, -⟩ := h
  have e : ∀ j, j = 103 ∨ j = 130 ∨ j = 134 ∨ j = 137 ∨ j = 140 ∨ j = 141 ∨ j = 143 ∨ j = 144 ∨ j = 145 →
      g'' j = g' j := fun j hj => hg j (by unfold NewG SpG UpG; omega)
  refine ⟨by rw [e 103 (by omega)]; exact hL, by rw [e 103 (by omega), e 130 (by omega)]; exact hLk,
    ⟨hm, by rw [e 137 (by omega)]; exact e137, by rw [e 134 (by omega)]; exact e134,
      by rw [e 140 (by omega)]; exact e140⟩,
    ⟨hm', by rw [e 143 (by omega), e 144 (by omega), e 145 (by omega)]; exact hv⟩,
    by rw [e 141 (by omega)]; exact g141, by rw [e 130 (by omega)]; exact hRl, hE⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- **`PSp` in the same memory, other ghosts**: `CNew`'s loop facts `E` to `E'`. -/
theorem cnew_same (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {J : Nat}
    {E E' : Node → Nat → Node → (Nat → BitVec 64) → Prop} {g' g'' : Nat → BitVec 64} {d d' : MachineData}
    (hP : PSp rt S σ0 m0 f g tf tg false (CNew J E) g' d) (hg : ∀ j, NewG j → g'' j = g' j)
    (hE : ∀ p i cx l kup r, CNew J E p i cx l kup r g' d.dmem → E' p i l g'') (hd : d'.dmem = d.dmem)
    (hdf : d'.df = d.df) :
    PSp rt S σ0 m0 f g tf tg false (CNew J E') g'' d' := by
  obtain ⟨h130, p, i, cx, l, kup, r, d1, hU, g100, g101, g102, hK, hlen, g111, hSI, hk, hdf1, hs, hC⟩ := hP
  refine psp_of hpre hS hU (fun j hj => hg j (.inl hj)) (by rw [hg 131 (.inr (.inl rfl))]) h130
    ⟨g100, g101, g102, hK, hlen, g111, hSI⟩ (by rw [hd]; exact hk) (by rw [hdf]; exact hdf1) (by rw [hd]; exact hs)
    (by rw [hd]; exact cnew_ghosts hC hg (hE p i cx l kup r hC))

end

/-- The new node's length (141), `10 - mid`: the loop's tests and counters. -/
theorem un_arith : ∀ m < 7, 4 ≤ m →
    CmpOp.apply .ult .W16 (BitVec.ofNat 64 (10 - m)) (BitVec.ofNat 64 3) = false ∧
    (BinOp.apply .and .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 (10 - m)) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 28)).toNat = 4 ∧
    (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 (10 - m))
      (BitVec.ofNat 64 1))) (BitVec.ofNat 64 3)).toNat = 7 - m := by
  decide +kernel

/-- A loop's counter part of the measure fits a climb step's. -/
theorem upC_lt (x : BitVec 64) (a b : Nat) (ha : a ≤ 5) (hb : b < 5) : a * upC x + b < QB := by
  have := x.isLt
  unfold upC
  have : a * (2 ^ 64 - x.toNat) ≤ 5 * 2 ^ 64 := Nat.mul_le_mul ha (by omega)
  simp only [QB]
  omega

/-- The ghosts `us8 → un0` sets. -/
abbrev σUn0 : List (Nat × Sym) :=
  [(147, .bin .and .W32 (.bin .add .W64 (.var 141) (.lit 1)) (.lit 28)),
    (148, .bin .and .W32 (.un .trunc .W32 (.bin .add .W64 (.var 141) (.lit 1))) (.lit 3)), (146, .lit 0),
    (149, .bin .add .W64 (.bin .add .W64 (.var 130) (.bin .mul .W64 (.lit 0) (.lit 8))) (.lit 544)),
    (167, .bin .add .W64 (.var 100) (.lit 538)), (168, .bin .add .W64 (.var 130) (.lit 538)),
    (130, .ptr 7 0), (100, .ptr 6 0)]

sym_walk wUs8 := run code jt cuts us8.i us8.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **A leaf's dirty bytes** at the next cut: those of regions `rs` (each at least `n` bytes) outer memory or
the heap part; the others the next cut's, as `covered` has them. -/
theorem regs_cov {A B : Cut2} {d D : MachineData} {σ : List (Nat × Sym)} {lim l : List (Nat × Nat × Nat)}
    {rs : List Nat} {n : Nat} {O U : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hout : ∀ r ∈ rs, ∀ b sz, (A.envAt k g' d).regions[r]? = some (b, sz) →
      n ≤ sz ∧ NoWrap b sz ∧ ∀ q, InRange b sz q → O q ∨ H (gOf σ (A.envAt k g' d)) q)
    (hsplit : ∀ qq ∈ A.dirty ++ lim, (qq.1 ∈ rs ∧ qq.2.2 ≤ n) ∨ qq ∈ l)
    (hall : l.all (covered σ [] A B) = true) (hH : ∀ q, H g' q → H (gOf σ (A.envAt k g' d)) q) :
    ∀ q, InLim (A.envAt k g' d) (A.dirty ++ lim) q ∨ H g' q →
      InLim (B.envAt k (gOf σ (A.envAt k g' d)) D) B.dirty q ∨ H (gOf σ (A.envAt k g' d)) q ∨ O q ∨ U q := by
  intro q hq
  rcases hq with ⟨qq, hq, b', sz, hb', h1, h2⟩ | h'
  · rcases hsplit qq hq with ⟨hr, hn⟩ | hq'
    · obtain ⟨hsz, hnw, ho⟩ := hout _ hr b' sz hb'
      exact (ho q (inRange_of hnw (by omega) h2 (by omega))).elim (fun h => .inr (.inr (.inl h))) (.inr ∘ .inl)
    · exact .inl (covered_all (σ := σ) (ex := []) (fun _ _ => rfl) hall ⟨qq, hq', b', sz, hb', h1, h2⟩)
  · exact .inr (.inl (hH q h'))

/-- **The new node's relinks begin** (`us8`): four at once (`un0`); its length is at least four. -/
theorem us8_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) us8
      (PSp rt S σ0 m0 f g tf tg false (CNew 0 fun _ _ _ _ => True)) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) un0
      (PSp rt S σ0 m0 f g tf tg false (CNew 0 (EQ 0 false))) g'' st' (rtRel σ0.own) ∧ μ .un0 g'' < μ (.us 8) g') st :=
          by
  have hc : Std0 us8 = true := by decide +kernel
  have hP := hA.p
  obtain ⟨h130, ⟨a, ks, es⟩, i, cx, l, kup, r, d1, hU, g100, -, -, -, hlen, -, hSI, hk, hdf, hs0, hL, hLk, -, -, g141,
    -⟩ := id hP
  obtain ⟨σ, bl, hWM, hk0, hpb, hbb, hap, hnwp, hnwb, -, -⟩ := psp_world hpre hS hU hk hdf hs0
  set mid := midOld i with hmid
  have hmb := midOld_bounds i
  have e141 : g' 141 = BitVec.ofNat 64 (10 - mid) := by rw [← g141, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨c3, c28, c3'⟩ := un_arith mid (by omega) (by omega)
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  set env := us8.envAt k g' st.data with henv
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUs8 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · have hmem := mem_same hm hA.wf (by decide +kernel)
    set g'' := gOf σUn0 env with hg''
    have hg : ∀ j, j ∉ [147, 148, 146, 149, 167, 168, 130, 100] → g'' j = g' j := fun j hj => by
      rw [hg'', gOf, sv_of_not_mem _ (by simp at hj ⊢; omega)]; rfl
    have e130 : g'' 130 = g' 130 := by
      show env.base 7 + BitVec.ofInt 64 0 = _
      rw [base_of rfl]; exact BitVec.add_zero _
    have e100 : g'' 100 = g' 100 := by
      show env.base 6 + BitVec.ofInt 64 0 = _
      rw [base_of rfl]; exact BitVec.add_zero _
    have hgN : ∀ j, NewG j → g'' j = g' j := fun j hj => by
      by_cases h1 : j = 130
      · subst h1; exact e130
      by_cases h2 : j = 100
      · subst h2; exact e100
      exact hg j (by unfold NewG SpG UpG at hj; simp; omega)
    have g149 : g'' 149 = off (g' 130) 544 := by
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g' 130) (BinOp.apply .mul .W64 (BitVec.ofNat 64 0)
        (BitVec.ofNat 64 8))) (BitVec.ofNat 64 544) = _
      rw [edge_at]
    have g167 : g'' 167 = off (g' 100) 538 := by
      show BinOp.apply .add .W64 (g' 100) (BitVec.ofNat 64 538) = _
      rw [add_eq]
    have g168 : g'' 168 = off (g' 130) 538 := by
      show BinOp.apply .add .W64 (g' 130) (BitVec.ofNat 64 538) = _
      rw [add_eq]
    have hPn : PSp rt S σ0 m0 f g tf tg false (CNew 0 (EQ 0 false)) g'' st'.data :=
      cnew_same hpre hS hP hgN (fun p' i' _ _ _ _ hC => by
        have e141' : g' 141 = BitVec.ofNat 64 (10 - midOld i') := by
          rw [← hC.2.2.2.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        have hmb' := midOld_bounds i'
        obtain ⟨-, c28', c3''⟩ := un_arith (midOld i') (by omega) (by omega)
        refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, fun h => by cases h⟩
        · show (BinOp.apply .and .W32 (BinOp.apply .add .W64 (g' 141) (BitVec.ofNat 64 1))
            (BitVec.ofNat 64 28)).toNat = 4
          rw [e141']; exact c28'
        · show (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (g' 141) (BitVec.ofNat 64 1)))
            (BitVec.ofNat 64 3)).toNat = _
          rw [e141']; exact c3''
        · rw [g149, hgN 130 (by unfold NewG SpG; omega)]
        · rw [g167, hgN 100 (by unfold NewG SpG; omega)]
        · rw [g168, hgN 130 (by unfold NewG SpG; omega)]) hmem (df_leaf hm)
    refine .done _ ⟨g'', At2.nextOut hA hm hpc (B := un0) (σ := σUn0) (p := 6) (lim := []) (by decide +kernel)
      ?_ ?_ ?_ (regs_cov (rs := [6, 7]) (n := 640) (l := us8.dirty.filter fun qq => qq.1 != 6 && qq.1 != 7) ?_
          (by decide +kernel)
        (by decide +kernel) fun _ h => h) hPn, mu_cl rfl rfl rfl rfl rfl (by decide) (upC_lt _ 5 4 le_rfl (by decide))⟩
    · refine fresh_parts hpre hS (hk0.trans (hm.kept_ro hA.wf))
        (worldM_frame hpre hS hk0 hWM (hm.kept_ro hA.wf) ((df_leaf hm).trans hWM.2.1) (R := fun _ => False)
          (fun q _ => by rw [hmem]; rfl) fun _ h => h.elim) (by decide +kernel) (L := [(149, 32), (167, 2), (168, 2)])
        rfl (by decide) ((hg 17 (by decide)).trans h17) ((hg 5 (by decide)).trans h5)
        ⟨(hg 18 (by decide)).trans h18, (hg 19 (by decide)).trans h19, (hg 20 (by decide)).trans h20,
          (hg 21 (by decide)).trans h21⟩ ?_ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro q (rfl | rfl | rfl)
        · exact ⟨by decide, _, hbb, 544, by dsimp only; omega, g149⟩
        · exact ⟨by decide, _, hpb, 538, by dsimp only; omega, (g167.trans (by rw [g100]))⟩
        · exact ⟨by decide, _, hbb, 538, by dsimp only; omega, g168⟩
      · have a1 : Apart (g'' 149) 32 (g'' 167) 2 := by
          rw [g149, g167, g100]
          exact apart_sub hnwb hnwp (apart_symm hap) (by decide) (by decide) (by decide) (by decide)
        have a2 : Apart (g'' 149) 32 (g'' 168) 2 := by
          rw [g149, g168]
          exact apart_same hnwb (by decide) (by decide) (by decide) (by decide) (by decide)
        have a3 : Apart (g'' 167) 2 (g'' 168) 2 := by
          rw [g167, g168, g100]
          exact apart_sub hnwp hnwb hap (by decide) (by decide) (by decide) (by decide)
        refine .cons ?_ (.cons ?_ (.cons (fun _ h => by simp at h) .nil))
        · intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact a1
          · exact a2
        · intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          subst hq
          exact a3
    · intro q hq
      simp only [un0, mkA, mk, lensAl, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hq
      rcases hq with rfl | rfl | rfl
      · show BinOp.apply .add .W64 (g'' 130) (BinOp.apply .mul .W64 (g'' 146) (BitVec.ofNat 64 8)) =
          g'' 149 + BitVec.ofInt 64 (-544)
        rw [g149, hgN 130 (by unfold NewG SpG; omega), show g'' 146 = BitVec.ofNat 64 0 from rfl, off, BitVec.add_assoc,
          show BitVec.ofNat 64 544 + BitVec.ofInt 64 (-544) = 0#64 by decide, BitVec.add_zero]
        rw [mul_eq, show BitVec.ofNat 64 0 * BitVec.ofNat 64 8 = 0#64 by decide, add_eq, BitVec.add_zero]
      · show g'' 100 = g'' 167 + BitVec.ofInt 64 (-538)
        rw [g167, hgN 100 (by unfold NewG SpG; omega), off, BitVec.add_assoc,
          show BitVec.ofNat 64 538 + BitVec.ofInt 64 (-538) = 0#64 by decide, BitVec.add_zero]
      · show g'' 130 = g'' 168 + BitVec.ofInt 64 (-538)
        rw [g168, hgN 130 (by unfold NewG SpG; omega), off, BitVec.add_assoc,
          show BitVec.ofNat 64 538 + BitVec.ofInt 64 (-538) = 0#64 by decide, BitVec.add_zero]
    · exact fun q hq => alignB_bd hpre hS (c := un0) (by decide +kernel) ((hg 17 (by decide)).trans h17) q hq
    · intro r hr b sz hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have hb' : (g' 100, 640) = (b, sz) := Option.some.inj (hb.symm.trans rfl).symm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb'
        rw [g100]
        exact ⟨le_rfl, hnwp, fun q hq => worldM_out hWM (inRegions_of hpb hq)⟩
      · have hb' : (g' 130, 640) = (b, sz) := Option.some.inj (hb.symm.trans rfl).symm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb'
        exact ⟨le_rfl, hnwb, fun q hq => worldM_out hWM (inRegions_of hbb hq)⟩
  · -- fewer than three: never
    exfalso
    have h' : (!CmpOp.apply .ult .W16 (g' 141) (BitVec.ofNat 64 3)) = false := hcd.1
    rw [e141, c3] at h'
    cases h'

end

/-! ## The new node's children -/

/-- A node's edge words, as `LinkAt` has them. -/
theorem link_edge {d : DataMem} {h : Nat} {par : Option (BitVec 64 × Nat)} {n : Node} {J : Nat}
    (hL : LinkAt d h par n J) : ∀ k (hk : k < n.edges.length),
      UsizeAt d (off n.addr (544 + 8 * k)) n.edges[k].addr.toNat := by
  obtain ⟨a, ks, es⟩ := n
  exact fun k hk => (hL.2.2.2.2.2 k hk).1

theorem off_zero (a : BitVec 64) : off a 0 = a := by
  rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {J : Nat} {E : Node → Nat → Node → (Nat → BitVec 64) → Prop} {g' : Nat → BitVec 64}
  {d : MachineData}

/-- **The new node's relinks' world**: the parent's and the new node's blocks. -/
theorem new_world (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hP : PSp rt S σ0 m0 f g tf tg false (CNew J E) g' d) :
    ∃ σ bl, WorldM rt σ0 m0 tf σ bl d ∧ KeptRel (rtRel σ0.own) m0.dmem d.dmem ∧ (g' 100, 640) ∈ bl ∧
        (g' 130, 640) ∈ bl ∧
      Apart (g' 100) 640 (g' 130) 640 ∧ NoWrap (g' 100) 640 ∧ NoWrap (g' 130) 640 := by
  obtain ⟨-, p, i, cx, l, kup, r, d1, hU, g100, -, -, -, -, -, -, hk, hdf, hs0, -⟩ := hP
  obtain ⟨σ, bl, hWM, hk0, hpb, hbb, hap, hnwp, hnwb, -, -⟩ := psp_world hpre hS hU hk hdf hs0
  rw [g100]
  exact ⟨σ, bl, hWM, hk0, hpb, hbb, hap, hnwp, hnwb⟩

/-- **A child of the new node**: its block the world's, apart from the parent's and the new node's. -/
theorem new_child (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hP : PSp rt S σ0 m0 f g tf tg false (CNew J E) g' d) {K : Nat} {cA : BitVec 64}
    (hC : ∀ p i l, E p i l g' →
      ∃ h : K < (hR0 (g' 130) p i l).edges.length, cA = (hR0 (g' 130) p i l).edges[K].addr) :
    ∃ σ bl sz, WorldM rt σ0 m0 tf σ bl d ∧ KeptRel (rtRel σ0.own) m0.dmem d.dmem ∧ (g' 100, 640) ∈ bl ∧
        (g' 130, 640) ∈ bl ∧
      Apart (g' 100) 640 (g' 130) 640 ∧ NoWrap (g' 100) 640 ∧ NoWrap (g' 130) 640 ∧ (cA, sz) ∈ bl ∧ 544 ≤ sz ∧
      NoWrap cA sz ∧ Apart cA sz (g' 130) 640 ∧ Apart cA sz (g' 100) 640 := by
  obtain ⟨-, ⟨a, ks, es⟩, i, cx, l, kup, r, d1, hU, g100, -, -, -, hlen, -, -, hk, hdf, hs0, ⟨-, -, -, -, -, -, hE⟩⟩ :=
      hP
  obtain ⟨σ, bl, hWM, hk0, hpb, hbb, hap, hnwp, hnwb, hbl, hbo⟩ := psp_world hpre hS hU hk hdf hs0
  obtain ⟨hK, rfl⟩ := hC _ i l hE
  obtain ⟨hK', he⟩ := hR0_edge hK
  rw [he]
  obtain ⟨hie, hel, -⟩ := up_head hU
  have hso : BlocksOk (Node.mk a ks (es.set i l)).blocks := setEdge_ok hpre hU
  have hP := insP_parts hel hie l kup r
  set c := (es.set i l)[midOld i + 1 + K]
  have hcm : (c.addr, Node.size c.edges) ∈ (Node.mk a ks (es.set i l)).blocks := child_mem hK' (own_blk c)
  have hci : (c.addr, Node.size c.edges) ∈ (insP (.mk a ks es) i l kup r).blocks :=
    hP.mem_iff.mpr (List.mem_append_left _ hcm)
  have hsz : Node.size (es.set i l) = 640 := size_ne fun h0 => by rw [h0] at hK'; simp at hK'
  rw [g100]
  refine ⟨σ, bl, _, hWM, hk0, hpb, hbb, hap, hnwp, hnwb, hbl _ hci, (Clone.size_le c.edges).1,
    hbo.2 _ (List.mem_append_left _ hci),
    (List.pairwise_append.mp hbo.1).2.2 _ hci (g' 130, 640) (List.mem_singleton_self _), ?_⟩
  have := own_child_apart hso hK'
  rw [hsz] at this
  exact apart_symm this

/-- **The new node's edge `K`** in memory. -/
theorem new_edge (hP : PSp rt S σ0 m0 f g tf tg false (CNew J E) g' d) {K : Nat} {cA : BitVec 64}
    (hC : ∀ p i l, E p i l g' →
      ∃ h : K < (hR0 (g' 130) p i l).edges.length, cA = (hR0 (g' 130) p i l).edges[K].addr) :
    UsizeAt d.dmem (off (g' 130) (544 + 8 * K)) cA.toNat := by
  obtain ⟨-, p, i, cx, l, kup, r, d1, -, -, -, -, -, -, -, -, -, -, -, ⟨-, hLk, -, -, -, -, hE⟩⟩ := hP
  obtain ⟨hK, rfl⟩ := hC _ i l hE
  exact link_edge hLk K hK

/-- The new node has `11 - mid` children. -/
theorem new_len (hP : PSp rt S σ0 m0 f g tf tg false (CNew J E) g' d) :
    ∃ p i l, E p i l g' ∧ (hR0 (g' 130) p i l).edges.length = 11 - midOld i ∧ (g' 141).toNat = 10 - midOld i ∧
      True := by
  obtain ⟨-, ⟨a, ks, es⟩, i, cx, l, kup, r, d1, hU, -, -, -, -, hlen, -, -, -, -, -, ⟨-, hLk, -, -, g141, -, hE⟩⟩ := hP
  obtain ⟨-, hel, -⟩ := up_head hU
  replace hlen : ks.length = 11 := hlen
  replace hel : es.length = 12 := by have : es.length = ks.length + 1 := hel; omega
  have hmb := midOld_bounds i
  have hl : (hR0 (g' 130) (.mk a ks es) i l).edges.length = 11 - midOld i := by
    show ((es.set i l).drop (midOld i + 1)).length = _
    simp only [List.length_drop, List.length_set]; omega
  exact ⟨_, i, l, hE, hl, g141, trivial⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
