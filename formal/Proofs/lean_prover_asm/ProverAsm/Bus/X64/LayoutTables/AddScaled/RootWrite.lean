module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.RootSplit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the new root written

`rp4_step`: the new root takes the key going up, its value, the length `1` and the right half as its
second edge; the halves take it as their parent (`nodeAt_relink`); `self` takes it as its root, the
height one more and the length one more. The tree is the new root over the halves (`newRoot`), the key's
leaf below it, its value `E::ZERO` (`hit_entries`): on to the value's update (`v`, `PV`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq load_usize usize_wrote)
open ProverAsm.Bus.X64.LayoutTables.Clone (usizeAt_congr wordAt_congr nodeAt_relink)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-- The bytes `rp4`'s leaf to `v` writes. -/
abbrev limR4 : List (Nat × Nat × Nat) :=
  [(5, 16, 24), (8, 536, 538), (8, 0, 8), (6, 552, 560), (6, 288, 296), (6, 280, 288), (6, 272, 280),
    (6, 24, 32), (6, 16, 24), (6, 8, 16), (6, 538, 540), (5, 8, 16), (5, 0, 8), (7, 536, 538), (7, 0, 8)]

/-- The ghosts `rp4 → v` sets: the key's leaf (30) and index (49). -/
abbrev σV4 : List (Nat × Sym) := [(30, .var 73), (49, .var 62)]

sym_walk wRp4 := run code jt cuts rp4.i rp4.S

/-- A byte of a range of `a` from its numbers. -/
theorem inRange_of {a p : BitVec 64} {n m : Nat} (hnw : NoWrap a n) (h1 : a.toNat ≤ p.toNat)
    (h2 : p.toNat < a.toNat + m) (hm : m ≤ n) : InRange a n p :=
  (inRange_iff hnw).mpr ⟨h1, by omega⟩

/-- A byte of a node's parent word or index word, from its numbers. -/
theorem inW_link {a p : BitVec 64} (hnw : NoWrap a 544)
    (h : (a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + 8) ∨ (a.toNat + 536 ≤ p.toNat ∧ p.toNat < a.toNat + 538)) :
    Clone.InW a [(0, 8), (536, 2)] p := by
  unfold NoWrap at hnw
  rcases h with h | h
  · refine ⟨(0, 8), by simp, ?_⟩
    unfold InRange; rw [off, BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega)]; omega
  · refine ⟨(536, 2), by simp, ?_⟩
    unfold InRange; rw [off, BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega)]; omega

/-- No byte of blocks apart from a range is in it. -/
theorem not_in_apart {X : List (BitVec 64 × Nat)} {b p : BitVec 64} {n : Nat} (hnw : NoWrap b n)
    (hX : ∀ y ∈ X, NoWrap y.1 y.2 ∧ Apart y.1 y.2 b n) (hp : InRange b n p) : ¬InRegions X p :=
  fun ⟨y, hy, hr⟩ => not_apart_of hr hp (hX y hy).1 hnw (hX y hy).2

theorem inRegions_of {bl : List (BitVec 64 × Nat)} {b p : BitVec 64} {n : Nat} (hb : (b, n) ∈ bl)
    (h : InRange b n p) : InRegions bl p := ⟨(b, n), hb, h⟩

theorem plug_one (p n : Node) (i : Nat) : plug [(p, i)] n = p.setEdge i n := rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The new root written** (`rp4`): heights 170 and 177 apart panic; else the tree is the new root
over the halves, on to the value's update (`v`). -/
theorem rp4_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) rp4 (PRp4 rt S σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) v (PV rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .v g'' < μ (.rp 4) g') st := by
  have hC := ctx hpre hS
  have hc : Std0 rp4 = true := by decide +kernel
  obtain ⟨⟨h176, h177, l, kup, r, hU, hK, h175⟩, h178a, h178, hn0, hn544⟩ := hA.p
  generalize hnr_def : g' 176 = nr at h176 hU hn0 hn544
  obtain ⟨-, bl, -, -, hblm, hpw, -⟩ := up_worldM hU
  obtain ⟨t, h, kk, kb, m, c, T, σr, zs, d0, o, xs, ys, σ, side, pH, nd, hG, hW0, hk00, hT, hPS, hSh, hH, hE,
    hEl, h11, hbl, hla, hSl, hSr, hWM, hk1, hs1, hlen, hnl, hnr, hkb, hocc, hpH, hPH, hpl, hne, hnk, h73, hkey⟩ := hU
  simp only [plug] at hT
  subst hT
  set hl := (g' 170).toNat with hhl
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st.data.dmem := hk1
  have hblm' : ∀ b ∈ l.blocks ++ kup.1.block 8 ++ r.blocks ++ [(nr, 640)],
      b ∈ formBlocks (some o) ++ ys ++ xs ++ [(nr, 640)] := fun b hb => (List.mem_append.mp hb).elim
    (fun h' => List.mem_append_left _ (halves_mem rfl hPS.ok hbl b h')) (List.mem_append_right _)
  have hnwB : ∀ b ∈ l.blocks ++ kup.1.block 8 ++ r.blocks ++ [(nr, 640)], NoWrap b.1 b.2 :=
    fun b hb => worldM_nowrap hpre hWM (hblm' b hb)
  have hnw5 : NoWrap (reg m0 .rdi) 24 := (pre_apart hpre).1 _ List.mem_cons_self
  have hselfA : ∀ b ∈ l.blocks ++ kup.1.block 8 ++ r.blocks ++ [(nr, 640)], 0 < b.2 →
      Apart b.1 b.2 (reg m0 .rdi) 24 := fun b hb hpos =>
    apart_of_sep (Q := fun a => ¬InRange (reg m0 .rdi) 24 a) hpos (by decide)
      (fun j hj => worldM_not_self hpre hS hWM ⟨b, hblm' b hb, Clone.inRange_add hj⟩)
      fun j hj h => h (Clone.inRange_add hj)
  -- the halves' nodes and the new root
  obtain ⟨la, lks, les⟩ := l
  obtain ⟨ra, rks, res⟩ := r
  have hsl := Clone.size_le les
  have hsr := Clone.size_le res
  have mla : (la, Node.size les) ∈ (Node.mk la lks les).blocks := by simp [Clone.blocks_mk]
  have mra : (ra, Node.size res) ∈ (Node.mk ra rks res).blocks := by simp [Clone.blocks_mk]
  have hp1 := List.pairwise_append.mp hpw
  have hp2 := List.pairwise_append.mp hp1.1
  have hp3 := List.pairwise_append.mp hp2.1
  have hnwn : NoWrap nr 640 := hnwB (nr, 640) (by simp)
  have hnwl : NoWrap la (Node.size les) := hnwB (la, Node.size les) (by simp [mla])
  have hnwr : NoWrap ra (Node.size res) := hnwB (ra, Node.size res) (by simp [mra])
  have hap_ln : Apart la (Node.size les) nr 640 := hp1.2.2 (la, Node.size les) (by simp [mla]) (nr, 640) (by simp)
  have hap_rn : Apart ra (Node.size res) nr 640 := hp1.2.2 (ra, Node.size res) (by simp [mra]) (nr, 640) (by simp)
  have hap_lr : Apart la (Node.size les) ra (Node.size res) := hp2.2.2 (la, Node.size les) (by simp [mla]) _ mra
  have hap_l5 : Apart la (Node.size les) (reg m0 .rdi) 24 := hselfA (la, Node.size les) (by simp [mla]) (by simp; omega)
  have hap_r5 : Apart ra (Node.size res) (reg m0 .rdi) 24 := hselfA (ra, Node.size res) (by simp [mra]) (by simp; omega)
  have hap_n5 : Apart nr 640 (reg m0 .rdi) 24 := hselfA (nr, 640) (by simp) (by simp)
  have hla' : g' 175 = la := h175
  have hra' : g' 174 = ra := hK.1
  -- the code's values at `rp4`
  set env := rp4.envAt k g' st.data with henv
  have e5 : env.regions[5]? = some (reg m0 .rdi, 24) := self_region hA hc
  have e6 : env.regions[6]? = some (nr, 640) := by rw [← hnr_def]; rfl
  have e7 : env.regions[7]? = some (la, 544) := by rw [← hla']; rfl
  have e8 : env.regions[8]? = some (ra, 544) := by rw [← hra']; rfl
  -- the bytes written
  have hcls : ∀ p, InLim env limR4 p →
      ((reg m0 .rdi).toNat ≤ p.toNat ∧ p.toNat < (reg m0 .rdi).toNat + 24) ∨
      (nr.toNat + 8 ≤ p.toNat ∧ p.toNat < nr.toNat + 544) ∨ (nr.toNat + 552 ≤ p.toNat ∧ p.toNat < nr.toNat + 560) ∨
      ((la.toNat ≤ p.toNat ∧ p.toNat < la.toNat + 8) ∨ (la.toNat + 536 ≤ p.toNat ∧ p.toNat < la.toNat + 538)) ∨
      ((ra.toNat ≤ p.toNat ∧ p.toNat < ra.toNat + 8) ∨ (ra.toNat + 536 ≤ p.toNat ∧ p.toNat < ra.toNat + 538)) := by
    intro p ⟨q, hq, b', sz, hb', h1, h2⟩
    simp only [limR4, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (rw [e5, Option.some.injEq, Prod.mk.injEq] at hb'; obtain ⟨rfl, rfl⟩ := hb'; dsimp only at h1 h2; omega)
      | (rw [e6, Option.some.injEq, Prod.mk.injEq] at hb'; obtain ⟨rfl, rfl⟩ := hb'; dsimp only at h1 h2; omega)
      | (rw [e7, Option.some.injEq, Prod.mk.injEq] at hb'; obtain ⟨rfl, rfl⟩ := hb'; dsimp only at h1 h2; omega)
      | (rw [e8, Option.some.injEq, Prod.mk.injEq] at hb'; obtain ⟨rfl, rfl⟩ := hb'; dsimp only at h1 h2; omega)
  -- a range apart from `self`, the new root and the halves' nodes is not written
  have hoffW : ∀ {y : BitVec 64} {n : Nat}, NoWrap y n → Apart y n (reg m0 .rdi) 24 → Apart y n nr 640 →
      Apart y n la (Node.size les) → Apart y n ra (Node.size res) → ∀ p, InRange y n p → ¬InLim env limR4 p := by
    intro y n hnw a1 a2 a3 a4 p hp hin
    have := (inRange_iff hnw).mp hp
    unfold Apart at a1 a2 a3 a4
    unfold NoWrap at hnw hnwn hnwl hnwr hnw5
    rcases hcls p hin with h' | h' | h' | h' | h' <;> omega
  -- the new root's bytes the leaf does not write: its parent word and first edge
  have hoffN : ∀ p, (nr.toNat ≤ p.toNat ∧ p.toNat < nr.toNat + 8) ∨
      (nr.toNat + 544 ≤ p.toNat ∧ p.toNat < nr.toNat + 552) → ¬InLim env limR4 p := by
    intro p hp hin
    have a1 := hap_n5; have a2 := hap_ln; have a3 := hap_rn
    unfold Apart at a1 a2 a3
    unfold NoWrap at hnwn hnwl hnwr hnw5
    rcases hcls p hin with h' | h' | h' | h' | h' <;> omega
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wRp4 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
    fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hs : SameOutside st.data.dmem st'.data.dmem (InLim env limR4) :=
    hm.sameOutside_within hA.wf (by decide +kernel)
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hdf : st'.data.df = false := (df_leaf hm).trans hWM.2.1
  -- the world's runtime part
  have hWM' := worldM_frame hpre hS hk0 hWM hk hdf hs fun p hp => by
    rcases hcls p hp with h' | h' | h' | h' | h'
    · exact .inr (.inr (inRange_of hnw5 h'.1 h'.2 le_rfl))
    · exact .inl (inRegions_of (hblm' (nr, 640) (by simp)) (inRange_of hnwn (by omega) h'.2 (by omega)))
    · exact .inl (inRegions_of (hblm' (nr, 640) (by simp)) (inRange_of hnwn (by omega) h'.2 (by omega)))
    · exact .inl (inRegions_of (hblm' (la, Node.size les) (by simp [mla])) (by
        rcases h' with h' | h' <;> exact inRange_of hnwl (by omega) h'.2 (by omega)))
    · exact .inl (inRegions_of (hblm' (ra, Node.size res) (by simp [mra])) (by
        rcases h' with h' | h' <;> exact inRange_of hnwr (by omega) h'.2 (by omega)))
  -- the halves' blocks: pairwise apart, each apart from the new root and from the other half's node
  have hokL : Clone.BlocksOk (Node.mk la lks les).blocks :=
    ⟨hp3.1, fun b hb => hnwB b (by simp [hb])⟩
  have hokR : Clone.BlocksOk (Node.mk ra rks res).blocks :=
    ⟨hp2.2.1, fun b hb => hnwB b (by simp [hb])⟩
  have hLsep : ∀ y ∈ (Node.mk la lks les).blocks, NoWrap y.1 y.2 ∧ Apart y.1 y.2 nr 640 ∧
      Apart y.1 y.2 ra (Node.size res) ∧ (0 < y.2 → Apart y.1 y.2 (reg m0 .rdi) 24) := fun y hy =>
    ⟨hnwB y (by simp [hy]), hp1.2.2 y (by simp [hy]) (nr, 640) (by simp), hp2.2.2 y (by simp [hy]) _ mra,
      hselfA y (by simp [hy])⟩
  have hRsep : ∀ y ∈ (Node.mk ra rks res).blocks, NoWrap y.1 y.2 ∧ Apart y.1 y.2 nr 640 ∧
      Apart y.1 y.2 la (Node.size les) ∧ (0 < y.2 → Apart y.1 y.2 (reg m0 .rdi) 24) := fun y hy =>
    ⟨hnwB y (by simp [hy]), hp1.2.2 y (by simp [hy]) (nr, 640) (by simp),
      apart_symm (hp2.2.2 (la, Node.size les) (by simp [mla]) y hy), hselfA y (by simp [hy])⟩
  -- a written byte of a half's blocks is its parent or index word
  have hlinkL : SameOutside st.data.dmem st'.data.dmem
      (fun q => ¬InRegions (Node.mk la lks les).blocks q ∨ Clone.InW la [(0, 8), (536, 2)] q) :=
    hs.mono fun p hp => by
      rcases hcls p hp with h' | h' | h' | h' | h'
      · refine .inl fun ⟨y, hy, hr⟩ => ?_
        obtain ⟨n1, -, -, a4⟩ := hLsep y hy
        have hy0 : 0 < y.2 := by unfold InRange at hr; omega
        have := (inRange_iff n1).mp hr
        have a4 := a4 hy0
        unfold Apart at a4; unfold NoWrap at n1 hnw5; omega
      · refine .inl fun ⟨y, hy, hr⟩ => ?_
        obtain ⟨n1, a2, -⟩ := hLsep y hy
        have := (inRange_iff n1).mp hr
        unfold Apart at a2; unfold NoWrap at n1 hnwn; omega
      · refine .inl fun ⟨y, hy, hr⟩ => ?_
        obtain ⟨n1, a2, -⟩ := hLsep y hy
        have := (inRange_iff n1).mp hr
        unfold Apart at a2; unfold NoWrap at n1 hnwn; omega
      · exact .inr (inW_link (by unfold NoWrap at hnwl ⊢; omega) h')
      · refine .inl fun ⟨y, hy, hr⟩ => ?_
        obtain ⟨n1, -, a3, -⟩ := hLsep y hy
        have := (inRange_iff n1).mp hr
        unfold Apart at a3; unfold NoWrap at n1 hnwr; omega
  have hlinkR : SameOutside st.data.dmem st'.data.dmem
      (fun q => ¬InRegions (Node.mk ra rks res).blocks q ∨ Clone.InW ra [(0, 8), (536, 2)] q) :=
    hs.mono fun p hp => by
      rcases hcls p hp with h' | h' | h' | h' | h'
      · refine .inl fun ⟨y, hy, hr⟩ => ?_
        obtain ⟨n1, -, -, a4⟩ := hRsep y hy
        have hy0 : 0 < y.2 := by unfold InRange at hr; omega
        have := (inRange_iff n1).mp hr
        have a4 := a4 hy0
        unfold Apart at a4; unfold NoWrap at n1 hnw5; omega
      · refine .inl fun ⟨y, hy, hr⟩ => ?_
        obtain ⟨n1, a2, -⟩ := hRsep y hy
        have := (inRange_iff n1).mp hr
        unfold Apart at a2; unfold NoWrap at n1 hnwn; omega
      · refine .inl fun ⟨y, hy, hr⟩ => ?_
        obtain ⟨n1, a2, -⟩ := hRsep y hy
        have := (inRange_iff n1).mp hr
        unfold Apart at a2; unfold NoWrap at n1 hnwn; omega
      · refine .inl fun ⟨y, hy, hr⟩ => ?_
        obtain ⟨n1, -, a3, -⟩ := hRsep y hy
        have := (inRange_iff n1).mp hr
        unfold Apart at a3; unfold NoWrap at n1 hnwl; omega
      · exact .inr (inW_link (by unfold NoWrap at hnwr ⊢; omega) h')
  -- the halves below the new root
  have hpL : UsizeAt st'.data.dmem la nr.toNat := by
    have := usize_wrote hm e7 (o := 0) (by omega) (v := .ptr 6 0) (by decide +kernel)
    rwa [show ((Sym.ptr 6 0).eval env) = nr by
      show env.base 6 + BitVec.ofInt 64 0 = nr; rw [Env.base_eq e6]; exact BitVec.add_zero nr, off,
          BitVec.add_zero] at this
  have hpR : UsizeAt st'.data.dmem ra nr.toNat := by
    have := usize_wrote hm e8 (o := 0) (by omega) (v := .ptr 6 0) (by decide +kernel)
    rwa [show ((Sym.ptr 6 0).eval env) = nr by
      show env.base 6 + BitVec.ofInt 64 0 = nr; rw [Env.base_eq e6]; exact BitVec.add_zero nr, off,
          BitVec.add_zero] at this
  have hjL : WordAt st'.data.dmem (off la 536) 2 0 :=
    word16_wrote_sym hm e7 (o := 536) (by omega) (by decide) (v := .lit 0) rfl (by decide +kernel)
  have hjR : WordAt st'.data.dmem (off ra 536) 2 1 :=
    word16_wrote_sym hm e8 (o := 536) (by omega) (by decide) (v := .lit 1) rfl (by decide +kernel)
  have hL' : NodeAt st'.data.dmem hl (some (nr, 0)) (.mk la lks les) := nodeAt_relink hnl hokL hpL hjL hlinkL
  have hR' : NodeAt st'.data.dmem hl (some (nr, 1)) (.mk ra rks res) := nodeAt_relink hnr hokR hpR hjR hlinkR
  -- the key going up: its words kept, its header and value written into the new root
  obtain ⟨kb1, kb2, kb3, kb4, kb5⟩ := hkb
  have hkw : ∀ i (hi : i < kup.2.1.length), UsizeAt st'.data.dmem (off kup.1.ptr (8 * i)) kup.2.1[i] := by
    intro i hi
    have hc0 : kup.1.cap ≠ 0 := by omega
    have hmk : (kup.1.ptr, 8 * kup.1.cap) ∈ kup.1.block 8 := by simp [Buf.block, hc0]
    have hm1 : (kup.1.ptr, 8 * kup.1.cap) ∈ (Node.mk la lks les).blocks ++ kup.1.block 8 := by simp [hmk]
    have hm2 : (kup.1.ptr, 8 * kup.1.cap) ∈ (Node.mk la lks les).blocks ++ kup.1.block 8 ++
        (Node.mk ra rks res).blocks ++ [(nr, 640)] := by simp [hmk]
    refine usizeAt_congr hs (kb5 i hi) fun u hu => ?_
    rw [off, addr_add]
    exact hoffW (hnwB _ hm2) (hselfA _ hm2 (by simp; omega)) (hp1.2.2 _ (by simp [hmk]) (nr, 640) (by simp))
      (apart_symm (hp3.2.2 _ mla _ hmk))
      (hp2.2.2 _ hm1 _ mra) _ (Clone.inRange_add (by omega))
  have hwv : ∀ j : Fin 3, UsizeAt st'.data.dmem (off nr (272 + 8 * j.val)) (kup.2.2.limb j).lane.toNat := by
    have hL := hK.2.2.2.2
    intro j
    match j with
    | ⟨0, _⟩ =>
      have := usize_wrote hm e6 (o := 272) (by omega) (v := .var 107) (by decide +kernel)
      rw [hL]; exact this
    | ⟨1, _⟩ =>
      have := usize_wrote hm e6 (o := 280) (by omega) (v := .var 108) (by decide +kernel)
      rw [hL]; exact this
    | ⟨2, _⟩ =>
      have := usize_wrote hm e6 (o := 288) (by omega) (v := .var 109) (by decide +kernel)
      rw [hL]; exact this
  have hcap : kup.1.cap < 2 ^ 64 := by omega
  have hkey0 : UsizesAt st'.data.dmem (off nr 8) kup.1 kup.2.1 := by
    have w8 := usize_wrote hm e6 (o := 8) (by omega) (v := .var 173) (by decide +kernel)
    have w16 := usize_wrote hm e6 (o := 16) (by omega) (v := .var 171) (by decide +kernel)
    have w24 := usize_wrote hm e6 (o := 24) (by omega) (v := .var 172) (by decide +kernel)
    refine ⟨⟨?_, ?_, ?_, kb1, kb2, kb3, kb4⟩, hkw⟩
    · have e : ((Sym.var 173).eval env).toNat = kup.1.cap := by
        show (g' 173).toNat = _; rw [hK.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap]
      rwa [e] at w8
    · rw [off_add]
      have e : ((Sym.var 171).eval env).toNat = kup.1.ptr.toNat := by show (g' 171).toNat = _; rw [hK.2.1]
      rwa [e] at w16
    · rw [off_add]
      have e : ((Sym.var 172).eval env).toNat = kup.2.1.length := by
        show (g' 172).toNat = _; rw [hK.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rwa [e] at w24
  have hval0 : ValAt st'.data.dmem nr 0 kup := by
    unfold NoWrap at hnwn
    refine esAt_of_limbs (by unfold NoWrap; rw [off, toNat_add_ofNat _ _ (by omega)]; omega) fun j => ?_
    rw [off, addr_add, ← off]
    exact hwv j
  -- the new root
  have hpar0 : UsizeAt st'.data.dmem nr 0 :=
    usizeAt_congr hs hn0 fun u hu => hoffN _ (.inl (by
      unfold NoWrap at hnwn; rw [toNat_add_ofNat _ _ (by omega)]; omega))
  have he0 : UsizeAt st'.data.dmem (off nr 544) la.toNat := by
    rw [← hla']
    refine usizeAt_congr hs hn544 fun u hu => hoffN _ (.inr ?_)
    unfold NoWrap at hnwn; rw [off, addr_add, toNat_add_ofNat _ _ (by omega)]; omega
  have he1 : UsizeAt st'.data.dmem (off nr 552) ra.toNat := by
    have := usize_wrote hm e6 (o := 552) (by omega) (v := .ptr 8 0) (by decide +kernel)
    rwa [show ((Sym.ptr 8 0).eval env) = ra by
      show env.base 8 + BitVec.ofInt 64 0 = ra; rw [Env.base_eq e8]; exact BitVec.add_zero ra] at this
  have hlenR : WordAt st'.data.dmem (off nr 538) 2 1 :=
    word16_wrote_sym hm e6 (o := 538) (by omega) (by decide) (v := .lit 1) rfl (by decide +kernel)
  set T' : Node := .mk nr [kup] [.mk la lks les, .mk ra rks res] with hT'
  have hroot : NodeAt st'.data.dmem (hl + 1) none T' := by
    rw [hT', NodeAt.eq_def]
    dsimp only
    refine ⟨by simp, hlenR, hpar0, fun i hi => ?_, fun h0 => absurd h0 (by omega), fun _ => ⟨rfl, fun j hj => ?_⟩⟩
    · obtain rfl : i = 0 := by simpa using hi
      exact ⟨hkey0, by simpa [ValAt] using hval0⟩
    · match j, hj with
      | 0, _ => exact ⟨he0, by simpa using hL'⟩
      | 1, _ => exact ⟨he1, by simpa using hR'⟩
  -- `self`'s root, height and length
  have hroot5 : UsizeAt st'.data.dmem (reg m0 .rdi) nr.toNat := by
    have := usize_wrote hm e5 (o := 0) (by omega) (v := .ptr 6 0) (by decide +kernel)
    rwa [show ((Sym.ptr 6 0).eval env) = nr by
      show env.base 6 + BitVec.ofInt 64 0 = nr; rw [Env.base_eq e6]; exact BitVec.add_zero nr, off,
          BitVec.add_zero] at this
  have hlt : hl + 1 < 2 ^ 64 := by
    rcases Nat.lt_or_ge (hl + 1) (2 ^ 64) with h' | h'
    · exact h'
    · exfalso
      have e : g' 170 = BitVec.allOnes 64 :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_allOnes]; have := (g' 170).isLt; omega)
      exact h178 (by rw [h178a, h177, e]; decide)
  have hH1 : (g' 178).toNat = hl + 1 := by
    rw [h178a, h177, BitVec.toNat_add, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.toNat_ofNat,
      Nat.one_mod_eq_one.mpr (by decide), Nat.mod_eq_of_lt hlt]
  have hheight : UsizeAt st'.data.dmem (off (reg m0 .rdi) 8) (hl + 1) := by
    have := usize_wrote hm e5 (o := 8) (by omega) (v := .var 178) (by decide +kernel)
    rw [show ((Sym.var 178).eval env).toNat = hl + 1 from hH1] at this
    exact this
  obtain ⟨-, -, ⟨H0, -, -, hlen0, -, hTe⟩, hso, -, -, -, hht⟩ := id hW0
  have hL1 := world_len_lt hpre hW0
  have hlenN : UsizeAt st'.data.dmem (off (reg m0 .rdi) 16) ((fk f g kk).terms.length + 1) := by
    have hld : env.load 5 16 8 = BitVec.ofNat 64 (fk f g kk).terms.length :=
      load_usize (by rw [Env.base_eq e5]; exact hlen)
    have := usize_wrote hm e5 (o := 16) (by omega) (v := .bin .add .W64 (.load 5 16 8) (.lit 1)) (by decide +kernel)
    have e : (Sym.bin .add .W64 (.load 5 16 8) (.lit 1)).eval env =
        BitVec.ofNat 64 ((fk f g kk).terms.length + 1) := by
      show BinOp.apply .add .W64 (env.load 5 16 8) (BitVec.ofNat 64 1) = _
      rw [hld, add_eq, BitVec.ofNat_add]
    rwa [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL1] at this
  -- the tree: the new root over the halves
  have hTs : TermsSorted o.entries := by rw [hTe]; exact hso
  have hent : T'.entries = entryAdd o.entries m 0 := by
    rw [← hE, hT', Clone.entries_mk]
    simp [Node.weave, ctxEntries]
  have hlenT : T'.entries.length = (fk f g kk).terms.length + 1 := by rw [hent, hEl, hTe]
  -- its blocks: the new root's, the halves' and the key's
  have hperm : (formBlocks (some T') ++ []).Perm (formBlocks (some o) ++ ys ++ xs ++ [(nr, 640)]) := by
    refine List.perm_iff_count.mpr fun x => ?_
    have := hbl.count_eq x
    simp only [formBlocks, List.append_nil, hT', Clone.blocks_mk, Node.size, List.count_append,
      List.count_cons, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.count_nil] at this ⊢
    simp only [reduceCtorEq, ↓reduceIte] at this ⊢
    omega
  have hW' : World rt σ0 m0 tf σ ⟨T'.entries⟩ (some T') [] st'.data := by
    obtain ⟨hrt, hdf', ⟨rest, h1, h2⟩, hnew, hpw'⟩ := hWM'
    -- a leaf `self` grew no root above it: the root's split needs twelve terms
    have hgrow : HeightsAt d0.dmem (reg m0 .rdi) 1 0 ∨ 12 ≤ (fk f g kk).terms.length → 12 ≤ T'.entries.length :=
      fun hh => by
        rw [hlenT, ← hTe]
        rcases hh with hh | hh
        · obtain ⟨v, hv, hle⟩ := hh 0 (by omega)
          have := usizeAt_same hv hH
          have := h11 (by simp at this ⊢; omega)
          omega
        · rw [hTe]; omega
    refine ⟨hrt, hdf', ⟨hl + 1, hroot5, hheight, by rw [hlenT]; exact hlenN, hroot, rfl⟩,
      show TermsSorted _ by rw [hent]; exact entryAdd_sorted _ _ _ hTs,
      ⟨rest, h1, h2.trans (hperm.append_right rest).symm⟩, fun b hb => hnew b (hperm.mem_iff.mp hb),
      (hperm.pairwise_iff fun h => apart_symm h).mpr hpw', fun h0 => .inr (hgrow (hht.1 h0)),
      fun h0 => .inr (.inl (hgrow ((hht.2.1 h0).imp_right fun h => h.resolve_right fun h => nomatch h))),
      fun ho => by rw [hT']; exact occupied_root nr kup (hocc ho).1 (hocc ho).2⟩
  -- the key's leaf below the new root
  set i : Nat := if side then 0 else 1 with hi
  have hplug : plug (pH ++ [(T', i)]) nd = T' := by
    rw [plug_append, ← hpH, plug_one, hi, hT']
    cases side <;> rfl
  obtain ⟨na, nks, nes⟩ := nd
  obtain rfl : nes = [] := hne
  have hshT : Shape (0 + pH.length + 1) T' := by
    rw [hT', hpl]
    refine shape_mk.mpr ⟨by simp, fun h0 => by omega, fun _ => ⟨rfl, fun c hc => ?_⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · simpa using hSl
    · simpa using hSr
  have hPS' : PathShape 0 (pH ++ [(T', i)]) :=
    pathShape_append pH [(T', i)] hPH ⟨hshT, by rw [hi, hT']; cases side <;> simp [Node.edges], trivial⟩
  obtain ⟨hj, hkj⟩ := hkey
  replace hj : (g' 62).toNat < nks.length := hj
  replace hkj : nks[(g' 62).toNat] = (⟨m.length, g' 28⟩, m, 0) := hkj
  have hentT : (plug (pH ++ [(T', i)]) (.mk na nks [])).entries = entryAdd o.entries m 0 := by
    rw [hplug, hent]
  have hhit := hit_entries hPS'.ok hj hTs hentT (by rw [hkj]) (by rw [hkj]) (1 * c)
  set g'' := gOf σV4 env with hg''
  have hg : ∀ j, j ≠ 30 → j ≠ 49 → g'' j = g' j := fun j h1 h2 => by
    rw [hg'', gOf, sv_of_not_mem _ (by simp; omega)]; rfl
  have hP : PV rt σ0 m0 f g tf tg g'' st'.data := by
    refine ⟨t, h, kk, c, T', pH ++ [(T', i)], .mk na nks [], kb, m, σ, ⟨T'.entries⟩,
      got_congr hG fun j h1 h2 => hg j (by omega) (by omega), hW', rfl, hplug, h73,
      ⟨0, hPS', shape_mk.mpr ⟨hnk, fun _ => rfl, fun h0 => absurd h0 (lt_irrefl 0)⟩⟩, hj,
      by show nks[(g' 62).toNat].2.1 = m; rw [hkj], ?_⟩
    show (plug (pH ++ [(T', i)]) ((Node.mk na nks []).setKey (g' 62).toNat
      (nks[(g' 62).toNat].1, m, nks[(g' 62).toNat].2.2 + 1 * c))).entries = _
    rw [hhit, hTe, fk_succ f g hG.2.2.1]
  refine .done _ (.inr ⟨g'', At2.nextOut hA hm hpc (B := v) (σ := σV4) (p := 6) (lim := limR4)
    (by decide +kernel) (fresh2_none (Nat.le_of_eq rfl)) (fun q hq => by cases hq) (fun q hq => by cases hq) ?_ hP,
        mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩)
  -- the bytes written: `self`'s and the frame's, or the nodes', outer memory or the heap part
  have hsplit : ∀ q ∈ rp4.dirty ++ limR4, (q.1 = 6 ∧ q.2.2 ≤ 640) ∨ (q.1 = 7 ∧ q.2.2 ≤ 544) ∨
      (q.1 = 8 ∧ q.2.2 ≤ 544) ∨
      q ∈ ([(0, 0, 368), (5, 0, 24), (5, 16, 24), (5, 8, 16), (5, 0, 8)] : List (Nat × Nat × Nat)) := by
    decide +kernel
  rintro p (⟨q, hq, b', sz, hb', h1, h2⟩ | h')
  · rcases hsplit q hq with ⟨h6, hq2⟩ | ⟨h7, hq2⟩ | ⟨h8, hq2⟩ | hq'
    · rw [h6, e6, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact .inr ((worldM_out hWM (inRegions_of (hblm' (nr, 640) (by simp)) (inRange_of hnwn (by omega) h2 hq2))).elim
        (fun h => .inr (.inl h)) .inl)
    · rw [h7, e7, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact .inr ((worldM_out hWM (inRegions_of (hblm' (la, Node.size les) (by simp [mla]))
        (inRange_of hnwl (by omega) h2 (by omega)))).elim
        (fun h => .inr (.inl h)) .inl)
    · rw [h8, e8, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact .inr ((worldM_out hWM (inRegions_of (hblm' (ra, Node.size res) (by simp [mra]))
        (inRange_of hnwr (by omega) h2 (by omega)))).elim
        (fun h => .inr (.inl h)) .inl)
    · exact .inl (covered_all (σ := σV4) (ex := []) (fun _ _ => rfl) (by decide +kernel) ⟨q, hq', b', sz, hb', h1, h2⟩)
  · exact .inr (.inl h')

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
