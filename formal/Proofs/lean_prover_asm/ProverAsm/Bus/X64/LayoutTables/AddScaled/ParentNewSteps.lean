module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentNewLoop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the new node's relinks, four at once and the remainder's head

`un0` loads child 0, `un j` relinks child `j` and loads the next (`un_mid`), `un4` relinks child 3 and goes on to
the remainder (`un5`), which loads child `J` (on to `un6`).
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

/-- **A loop's cut's regions apart**: the edges at `e` (`n` bytes) and the length words of the new node `b` and
the parent `a`, and a child `c`. -/
theorem un_apart {gB : Nat → BitVec 64} {a b c : BitVec 64} {e n sz : Nat} (hnwa : NoWrap a 640) (hnwb : NoWrap b 640)
    (hab : Apart a 640 b 640) (he : 544 ≤ e) (hen : e + n ≤ 640) (hn : 0 < n) (hnwc : NoWrap c sz) (hsz : 544 ≤ sz)
    (hcb : Apart c sz b 640) (hca : Apart c sz a 640) (h149 : gB 149 = off b e) (h167 : gB 167 = off a 538)
    (h168 : gB 168 = off b 538) (h166 : gB 166 = c) :
    [(149, n), (167, 2), (168, 2), (166, 544)].Pairwise fun x y => Apart (gB x.1) x.2 (gB y.1) y.2 := by
  have hnwc' : NoWrap c 544 := by unfold NoWrap at hnwc ⊢; omega
  have hc : ∀ {x : BitVec 64} {N o m : Nat}, NoWrap x N → Apart c sz x N → o + m ≤ N → 0 < m →
      Apart c 544 (off x o) m := fun hx h ho hm => by
    rw [← off_zero c]; exact apart_sub hnwc hx h (by omega) ho (by decide) hm
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons (fun _ h => by simp at h) .nil)))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · show Apart (gB 149) n (gB 167) 2
      rw [h149, h167]; exact apart_sub hnwb hnwa (apart_symm hab) hen (by decide) hn (by decide)
    · show Apart (gB 149) n (gB 168) 2
      rw [h149, h168]; exact apart_same hnwb hen (by decide) hn (by decide) (by omega)
    · show Apart (gB 149) n (gB 166) 544
      rw [h149, h166]; exact apart_symm (hc hnwb hcb hen hn)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show Apart (gB 167) 2 (gB 168) 2
      rw [h167, h168]; exact apart_sub hnwa hnwb hab (by decide) (by decide) (by decide) (by decide)
    · show Apart (gB 167) 2 (gB 166) 544
      rw [h167, h166]; exact apart_symm (hc hnwa hca (by decide) (by decide))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    show Apart (gB 168) 2 (gB 166) 544
    rw [h168, h166]; exact apart_symm (hc hnwb hcb (by decide) (by decide))

/-- **A loop's cut's regions in the world's blocks.** -/
theorem un_in {gB : Nat → BitVec 64} {a b c : BitVec 64} {e n sz : Nat} {bl : List (BitVec 64 × Nat)}
    (hpb : (a, 640) ∈ bl) (hbb : (b, 640) ∈ bl) (hcb : (c, sz) ∈ bl) (hen : e + n ≤ 640) (hn : 0 < n)
    (hsz : 544 ≤ sz) (h149 : gB 149 = off b e) (h167 : gB 167 = off a 538) (h168 : gB 168 = off b 538)
    (h166 : gB 166 = c) :
    ∀ q ∈ [(149, n), (167, 2), (168, 2), (166, 544)], 0 < q.2 ∧
      ∃ t ∈ bl, ∃ o, o + q.2 ≤ t.2 ∧ gB q.1 = t.1 + BitVec.ofNat 64 o := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨hn, _, hbb, e, hen, h149⟩
  · exact ⟨by decide, _, hpb, 538, by dsimp only; omega, h167⟩
  · exact ⟨by decide, _, hbb, 538, by dsimp only; omega, h168⟩
  · exact ⟨by decide, _, hcb, 0, by dsimp only; omega, by rw [← off_zero c] at h166; exact h166⟩

/-- The loops' aliases: their edges from the new node, the lengths' words. -/
theorem un_al [Host] {k : Nat} {B : Cut2} {gB : Nat → BitVec 64} {D : MachineData} {e : Nat}
    (hB : B.aliases = (at8 (.var 130) (.var 146), 6, -544) :: lensAl 7)
    (b6 : (B.envAt k gB D).base 6 = gB 149) (b7 : (B.envAt k gB D).base 7 = gB 167)
    (b8 : (B.envAt k gB D).base 8 = gB 168) (h146 : gB 146 = BitVec.ofNat 64 e)
    (h149 : gB 149 = off (gB 130) (544 + 8 * e)) (h167 : gB 167 = off (gB 100) 538)
    (h168 : gB 168 = off (gB 130) 538) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k gB D) = (B.envAt k gB D).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hB] at hq
  simp only [lensAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show BinOp.apply .add .W64 (gB 130) (BinOp.apply .mul .W64 (gB 146) (BitVec.ofNat 64 8)) =
      (B.envAt k gB D).base 6 + BitVec.ofInt 64 (-544)
    rw [b6, h149, h146, ← edge_at, add_eq (BinOp.apply .add .W64 _ _), BitVec.add_assoc,
      show BitVec.ofNat 64 544 + BitVec.ofInt 64 (-544) = 0#64 by decide, BitVec.add_zero]
  · show gB 100 = (B.envAt k gB D).base 7 + BitVec.ofInt 64 (-538)
    rw [b7, h167, off, BitVec.add_assoc, show BitVec.ofNat 64 538 + BitVec.ofInt 64 (-538) = 0#64 by decide,
      BitVec.add_zero]
  · show gB 130 = (B.envAt k gB D).base 8 + BitVec.ofInt 64 (-538)
    rw [b8, h168, off, BitVec.add_assoc, show BitVec.ofNat 64 538 + BitVec.ofInt 64 (-538) = 0#64 by decide,
      BitVec.add_zero]

sym_walk wUn0 := run code jt cuts un0.i un0.S

/-- The ghost `un0 → un 0` sets: child 0. -/
abbrev σUn00 : List (Nat × Sym) := [(166, .load 6 0 8)]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The unrolled loop's edges, a child loaded**: `PSp` at the loop's child `K` from its edge's word at `o` of
the loop's edges (149), the other ghosts kept. -/
theorem new_load {J K : Nat} {E E' : Node → Nat → Node → (Nat → BitVec 64) → Prop} {d d' : MachineData}
    (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hP : PSp rt S σ0 m0 f g tf tg false (CNew J E) g' d) {g'' : Nat → BitVec 64}
    (hg : ∀ j, NewG j → g'' j = g' j) {o : Nat} (h149 : ∀ p i l, E p i l g' → g' 149 = off (g' 130) (544 + 8 * K - o))
    (ho : o ≤ 544 + 8 * K)
    (h166 : ∀ v, UsizeAt d.dmem (off (g' 149) o) v → g'' 166 = BitVec.ofNat 64 v)
    (hK : ∀ p i l, E p i l g' → K < 11 - midOld i)
    (hE : ∀ p i l, E p i l g' → (∃ h : K < (hR0 (g'' 130) p i l).edges.length,
      g'' 166 = (hR0 (g'' 130) p i l).edges[K].addr) → E' p i l g'')
    (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df) :
    PSp rt S σ0 m0 f g tf tg false (CNew J E') g'' d' := by
  refine cnew_same hpre hS hP hg (fun p i cx l kup r hC => hE p i l hC.2.2.2.2.2.2 ?_) hd hdf
  obtain ⟨-, hLk, -, -, -, hRl, hEp⟩ := hC
  have hKl : K < (hR0 (g' 130) p i l).edges.length := by rw [hRl]; exact hK p i l hEp
  have e130 : g'' 130 = g' 130 := hg 130 (by unfold NewG SpG; omega)
  rw [e130]
  refine ⟨hKl, ?_⟩
  have hu := link_edge hLk K hKl
  rw [h166 _ (by rw [h149 p i l hEp, off_add, Nat.sub_add_cancel ho]; exact hu), ← bv_nat]

/-- **Child 0 loaded** (`un0`), on to its relink (`un 0`). -/
theorem un0_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) un0
      (PSp rt S σ0 m0 f g tf tg false (CNew 0 (EQ 0 false))) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (un 0)
      (PSp rt S σ0 m0 f g tf tg false (CNew 0 (EQ 0 true))) g'' st' (rtRel σ0.own) ∧ μ (.un 0) g'' < μ .un0 g') st := by
  have hc : Std0 un0 = true := by decide +kernel
  have hP := hA.p
  obtain ⟨p0, i0, l0, ⟨e146, -, -, e149, e167, e168, -⟩, -, -, -⟩ := new_len hP
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  set env := un0.envAt k g' st.data with henv
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUn0 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf σUn00 env, ?_⟩, trivial⟩
  have hmem := mem_same hm hA.wf (by decide +kernel)
  set g'' := gOf σUn00 env with hg''
  have hg : ∀ j, j ≠ 166 → g'' j = g' j := fun j hj => by
    rw [hg'', gOf, sv_of_not_mem _ (by simp; omega)]; rfl
  have hgN : ∀ j, NewG j → g'' j = g' j := fun j hj => hg j (by unfold NewG SpG UpG at hj; omega)
  have hPn : PSp rt S σ0 m0 f g tf tg false (CNew 0 (EQ 0 true)) g'' st'.data :=
    new_load hpre hS hP hgN (K := 0) (o := 0) (fun p i l hE => by rw [hE.2.2.2.1]) (by omega)
      (fun v hv => by
        show env.load 6 0 8 = _
        exact load_usize (by rw [base_of (n := 32) rfl]; exact hv))
      (fun p i l _ => by have := midOld_bounds i; omega)
      (fun p i l ⟨a1, a2, a3, a4, a5, a6, _⟩ h => ⟨a1, a2, a3, by rw [hg 149 (by decide), a4, hg 130 (by decide)],
        by rw [hg 167 (by decide), a5, hg 100 (by decide)], by rw [hg 168 (by decide), a6, hg 130 (by decide)],
        fun _ => h⟩) hmem (df_leaf hm)
  obtain ⟨σ, bl, sz, hWM, hk0, hpb, hbb, hap, hnwp, hnwb, hcb, hsz, hnwc, hcB, hcA⟩ :=
    new_child hpre hS hPn (K := 0) (cA := g'' 166) (fun p i l hE => hE.2.2.2.2.2.2 rfl)
  have t146 : (g' 146).toNat = 0 := e146
  have z146 : g'' 146 = BitVec.ofNat 64 0 := by rw [hg 146 (by decide), bv_nat (g' 146), t146]
  have f149 : g'' 149 = off (g'' 130) 544 := by rw [hg 149 (by decide), e149, hg 130 (by decide)]
  have f167 : g'' 167 = off (g'' 100) 538 := by rw [hg 167 (by decide), e167, hg 100 (by decide)]
  have f168 : g'' 168 = off (g'' 130) 538 := by rw [hg 168 (by decide), e168, hg 130 (by decide)]
  refine ⟨next_as hA hm hpc (B := un 0) (σ := σUn00) (p := 6) (lim := []) (by decide +kernel) (by decide +kernel)
    (fresh_parts hpre hS hk0 hWM (by decide +kernel) (L := [(149, 32), (167, 2), (168, 2), (166, 544)]) rfl
      (by decide) ((hg 17 (by decide)).trans h17) ((hg 5 (by decide)).trans h5)
      ⟨(hg 18 (by decide)).trans h18, (hg 19 (by decide)).trans h19, (hg 20 (by decide)).trans h20,
        (hg 21 (by decide)).trans h21⟩
      (un_in hpb hbb hcb (by decide) (by decide) hsz f149 f167 f168 rfl)
      (un_apart hnwp hnwb hap (le_refl _) (by decide) (by decide) hnwc hsz hcB hcA f149 f167 f168 rfl))
    (un_al rfl (base_of rfl) (base_of rfl) (base_of rfl) z146 f149 f167 f168)
    (fun q hq => alignB_bd hpre hS (c := un 0) (by decide +kernel) ((hg 17 (by decide)).trans h17) q hq) hPn,
    mu_clx rfl rfl rfl rfl rfl rfl (by rw [hg 146 (by decide)]; omega)⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
