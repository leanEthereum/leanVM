module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentNewSteps
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the new node's first four children relinked

`un j` (`j < 3`) relinks child `j` and loads the next (`un_mid`); `un4` relinks child 3 and goes on to the
remainder (`un5`): the new node has at least five children, so the remainder is never empty and the unrolled
loop runs once. `un5` loads the remainder's child (`un6`).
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

/-- The two lengths' aliases (`lensAl r`). -/
theorem lens_al [Host] {k : Nat} {B : Cut2} {gB : Nat → BitVec 64} {D : MachineData} {r : Nat}
    (hB : B.aliases = lensAl r) (b1 : (B.envAt k gB D).base r = gB 167) (b2 : (B.envAt k gB D).base (r + 1) = gB 168)
    (h167 : gB 167 = off (gB 100) 538) (h168 : gB 168 = off (gB 130) 538) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k gB D) = (B.envAt k gB D).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hB] at hq
  simp only [lensAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show gB 100 = (B.envAt k gB D).base r + BitVec.ofInt 64 (-538)
    rw [b1, h167, off, BitVec.add_assoc, show BitVec.ofNat 64 538 + BitVec.ofInt 64 (-538) = 0#64 by decide,
      BitVec.add_zero]
  · show gB 130 = (B.envAt k gB D).base (r + 1) + BitVec.ofInt 64 (-538)
    rw [b2, h168, off, BitVec.add_assoc, show BitVec.ofNat 64 538 + BitVec.ofInt 64 (-538) = 0#64 by decide,
      BitVec.add_zero]

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- **A new-node relink cut's regions, new**: the loop's edges (149, `n` bytes at `e`), the lengths' words and the
loaded child, those of `L`. -/
theorem un_fresh (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {B : Cut2} (hc : Std0 B = true)
    {L : List (Nat × Nat)} (hrs : B.rs = rs0 ++ L) (hborn : ∀ k < L.length, 6 + k ∈ B.born) {n e : Nat}
    (hL : L.Sublist [(149, n), (167, 2), (168, 2), (166, 544)]) (he : 544 ≤ e) (hen : e + n ≤ 640) (hn : 0 < n)
    {J K : Nat} {E : Node → Nat → Node → (Nat → BitVec 64) → Prop} {gB : Nat → BitVec 64} {D : MachineData}
    (hP : PSp rt S σ0 m0 f g tf tg false (CNew J E) gB D)
    (hE : ∀ p i l, E p i l gB → gB 149 = off (gB 130) e ∧ gB 167 = off (gB 100) 538 ∧ gB 168 = off (gB 130) 538 ∧
      ∃ h : K < (hR0 (gB 130) p i l).edges.length, gB 166 = (hR0 (gB 130) p i l).edges[K].addr)
    (h17 : gB 17 = rspOf m0 - BitVec.ofNat 64 368) (h5 : gB 5 = reg m0 .rdi)
    (hgot : gB 18 = gotAddr "malloc" ∧ gB 19 = gotAddr "memcpy" ∧ gB 20 = gotAddr "free" ∧
      gB 21 = gotAddr "memmove") :
    Fresh2 m0 D (Out 368 (xs0 m0 tf) σ0 S m0) B gB 6 := by
  obtain ⟨p, i, l, hEp, -⟩ := new_len hP
  obtain ⟨f149, f167, f168, -⟩ := hE p i l hEp
  obtain ⟨σ, bl, sz, hWM, hk0, hpb, hbb, hap, hnwp, hnwb, hcb, hsz, hnwc, hcB, hcA⟩ :=
    new_child hpre hS hP (K := K) (cA := gB 166) fun p i l h => (hE p i l h).2.2.2
  exact fresh_parts hpre hS hk0 hWM hc hrs hborn h17 h5 hgot
    (fun q hq => un_in hpb hbb hcb hen hn hsz f149 f167 f168 rfl q (hL.subset hq))
    ((un_apart hnwp hnwb hap he hen hn hnwc hsz hcB hcA f149 f167 f168 rfl).sublist hL)

end

/-- `trunc16` of small numbers as the relinks write them. -/
theorem un_idx : ∀ j < 4,
    UnOp.apply .trunc .W16 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (UnOp.apply .trunc .W32 0#64)
      (BitVec.ofNat 64 j))) = BitVec.ofNat 64 j ∧
    UnOp.apply .trunc .W16 (BinOp.apply .add .W32 (BitVec.ofNat 64 j) (UnOp.apply .trunc .W32 0#64)) =
      BitVec.ofNat 64 j := by
  decide +kernel

/-- The ghost `un j → un (j + 1)` (and `un 2 → un4`) sets: the next child. -/
abbrev σUnm (j : Nat) : List (Nat × Sym) := [(166, .load 6 (8 * (j + 1)) 8)]

sym_walk wUn1 := run code jt cuts (un 0).i (un 0).S
sym_walk wUn2 := run code jt cuts (un 1).i (un 1).S
sym_walk wUn3 := run code jt cuts (un 2).i (un 2).S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- `PSp`'s memory's direction flag. -/
theorem psp_df {half : Bool} {C : SpC} {d : MachineData} (h : PSp rt S σ0 m0 f g tf tg half C g' d) :
    d.df = false := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := h
  exact h

/-- **Child `J` relinked and the next loaded** (`un J`, `J < 3`): on to `B` (`un (J + 1)` or `un4`). -/
theorem un_mid (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {J : Nat}
    (hJ : J < 3) {B : Cut2} {Sy : SState} {x : Sym}
    (hw : run code jt cuts (un J).i (un J).S = some [⟨[], Sy, .at B.i⟩])
    (hok : edgeOk2 (σUnm J) (un J) B 6 Sy [(9, 536, 538), (9, 0, 8)] = true)
    (hall : ([(0, 0, 368), (5, 0, 24)] : List (Nat × Nat × Nat)).all (covered (σUnm J) [] (un J) B) = true)
    (hsplit : ∀ qq ∈ (un J).dirty ++ [(9, 536, 538), (9, 0, 8)], (qq.1 = 9 ∧ qq.2.2 ≤ 544) ∨
      qq ∈ ([(0, 0, 368), (5, 0, 24)] : List (Nat × Nat × Nat)))
    (hww : writesWithin Sy [(9, 536, 538), (9, 0, 8)] = true)
    (w0 : ∀ t < 8, findWrite 9 (0 + t) Sy.mem = some (.var 130, t))
    (w536 : ∀ t < 2, findWrite 9 (536 + t) Sy.mem = some (x, t))
    (hx : ∀ e : Env, e.vars 146 = 0#64 → x.eval e = BitVec.ofNat 64 J) (hcB : Std0 B = true)
    (hbd : B.bounds = alignB)
    (hal : ∀ (gB : Nat → BitVec 64) (D : MachineData), gB 146 = 0#64 → gB 149 = off (gB 130) 544 →
      gB 167 = off (gB 100) 538 → gB 168 = off (gB 130) 538 → ∀ q ∈ B.aliases,
        q.1.eval (B.envAt k gB D) = (B.envAt k gB D).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hfr : ∀ (gB : Nat → BitVec 64) (D : MachineData),
      PSp rt S σ0 m0 f g tf tg false (CNew (J + 1) (EQ (J + 1) true)) gB D →
      gB 17 = rspOf m0 - BitVec.ofNat 64 368 → gB 5 = reg m0 .rdi →
      (gB 18 = gotAddr "malloc" ∧ gB 19 = gotAddr "memcpy" ∧ gB 20 = gotAddr "free" ∧ gB 21 = gotAddr "memmove") →
      Fresh2 m0 D (Out 368 (xs0 m0 tf) σ0 S m0) B gB 6)
    {pB : Pos} (hμ : ∀ g'' : Nat → BitVec 64, g'' 22 = g' 22 → g'' 103 = g' 103 → g'' 146 = g' 146 →
      μ pB g'' < μ (.un J) g')
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (un J)
      (PSp rt S σ0 m0 f g tf tg false (CNew J (EQ J true))) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) B
      (PSp rt S σ0 m0 f g tf tg false (CNew (J + 1) (EQ (J + 1) true))) g'' st' (rtRel σ0.own) ∧ μ pB g'' < μ
          (.un J) g') st := by
  have hc : Std0 (un J) = true := by
    rcases (show J = 0 ∨ J = 1 ∨ J = 2 by omega) with rfl | rfl | rfl <;> decide +kernel
  have hP := hA.p
  have hdf := psp_df hP
  obtain ⟨p0, i0, l0, ⟨e146, -, -, e149, e167, e168, -⟩, -, -, -⟩ := new_len hP
  obtain ⟨σ, bl, sz, hWM, -, -, -, -, -, -, hcb, hsz, hnwc, -, -⟩ :=
    new_child hpre hS hP (K := J) (cA := g' 166) fun p i l h => h.2.2.2.2.2.2 rfl
  have hnw : NoWrap (g' 166) 544 := by unfold NoWrap at hnwc ⊢; omega
  have hout : ∀ q, InRange (g' 166) 544 q → ∀ g'' : Nat → BitVec 64,
      Out 368 (xs0 m0 tf) σ0 S m0 q ∨ Hp σ0 m0 g'' q := fun q hq g'' =>
    worldM_out hWM ⟨_, hcb, by unfold InRange at hq ⊢; dsimp only; omega⟩
  set env := (un J).envAt k g' st.data with henv
  have r9 : env.regions[9]? = some (g' 166, 544) := by
    rcases (show J = 0 ∨ J = 1 ∨ J = 2 by omega) with rfl | rfl | rfl <;> rfl
  have b6 : env.base 6 = g' 149 := by
    rcases (show J = 0 ∨ J = 1 ∨ J = 2 by omega) with rfl | rfl | rfl <;> exact base_of rfl
  have z146 : g' 146 = 0#64 := by rw [bv_nat (g' 146), e146]
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf (σUnm J) env, ?_⟩, trivial⟩
  have hs := hm.sameOutside_within hA.wf hww
  obtain ⟨hpw, hjw⟩ := relink_leaf hm r9 (J := J) (by omega) (hx env z146) w0 w536
  set g'' := gOf (σUnm J) env with hg''
  have hg : ∀ j, j ≠ 166 → g'' j = g' j := fun j hj => by
    rw [hg'', gOf, sv_of_not_mem _ (by simp; omega)]; rfl
  have hgN : ∀ j, NewG j → g'' j = g' j := fun j hj => hg j (by unfold NewG SpG UpG at hj; omega)
  have h166 : g'' 166 = env.load 6 (8 * (J + 1)) 8 := rfl
  have hPn : PSp rt S σ0 m0 f g tf tg false (CNew (J + 1) (EQ (J + 1) true)) g'' st'.data := by
    refine new_relink hpre hS hP (cA := g' 166) (fun p i l h => h.2.2.2.2.2.2 rfl) (hm.kept_ro hA.wf)
      ((df_leaf hm).trans hdf) hs (fun q hq => .inr (relink_lim r9 hnw hq)) hpw hjw hgN ?_
    intro p i cx l kup r hC
    obtain ⟨-, hLk, -, -, -, hRl, ⟨a1, a2, a3, a4, a5, a6, -⟩⟩ := hC
    have e130 : g'' 130 = g' 130 := hg 130 (by decide)
    have hmb := midOld_bounds i
    have hK : J + 1 < (hR0 (g' 130) p i l).edges.length := by rw [hRl]; omega
    refine ⟨by rw [hg 146 (by decide)]; exact a1, by rw [hg 147 (by decide)]; exact a2,
      by rw [hg 148 (by decide)]; exact a3, by rw [hg 149 (by decide), a4, e130],
      by rw [hg 167 (by decide), a5, hg 100 (by decide)], by rw [hg 168 (by decide), a6, e130], fun _ => ?_⟩
    rw [e130]
    refine ⟨hK, ?_⟩
    rw [h166, load_usize (v := (hR0 (g' 130) p i l).edges[J + 1].addr.toNat) ?_, ← bv_nat]
    rw [b6]
    show UsizeAt _ (off (g' 149) (8 * (J + 1))) _
    rw [a4, off_add]
    exact link_edge hLk _ hK
  have e130 : g'' 130 = g' 130 := hg 130 (by decide)
  refine ⟨At2.nextOut hA hm hpc (σ := σUnm J) (p := 6) (lim := [(9, 536, 538), (9, 0, 8)]) hok
    (hfr g'' st'.data hPn ((hg 17 (by decide)).trans h17) ((hg 5 (by decide)).trans h5)
      ⟨(hg 18 (by decide)).trans h18, (hg 19 (by decide)).trans h19, (hg 20 (by decide)).trans h20,
        (hg 21 (by decide)).trans h21⟩)
    (hal g'' _ ((hg 146 (by decide)).trans z146) (by rw [hg 149 (by decide), e149, e130])
      (by rw [hg 167 (by decide), e167, hg 100 (by decide)]) (by rw [hg 168 (by decide), e168, e130]))
    (fun q hq => alignB_bd hpre hS (c := B) hcB ((hg 17 (by decide)).trans h17) q (hbd ▸ hq))
    (child_cov r9 hnw (fun q hq => hout q hq _) hsplit hall fun _ h => h) hPn,
    hμ g'' rfl (hg 103 (by decide)) (hg 146 (by decide))⟩

theorem unj0_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (un 0)
      (PSp rt S σ0 m0 f g tf tg false (CNew 0 (EQ 0 true))) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (un 1)
      (PSp rt S σ0 m0 f g tf tg false (CNew 1 (EQ 1 true))) g'' st' (rtRel σ0.own) ∧ μ (.un 1) g'' < μ (.un 0) g') st :=
  un_mid hp hpre hS (J := 0) (by decide) (x := .un .trunc .W16 (.var 146)) wUn1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun e h => by show UnOp.apply .trunc .W16 (e.vars 146) = _; rw [h]; decide +kernel) (by decide +kernel) rfl
    (fun gB D h146 h149 h167 h168 => un_al rfl (base_of rfl) (base_of rfl) (base_of rfl) h146 h149 h167 h168)
    (fun gB D hP h17 h5 hgot => un_fresh hpre hS (by decide +kernel) rfl (by decide) (List.Sublist.refl _)
      (le_refl _) (by decide) (by decide) hP (K := 1) (fun p i l h => ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2 rfl⟩) h17 h5 hgot)
    (fun g'' h22 h103 h146 => mu_clx h22 h103 rfl rfl rfl rfl (by rw [h146]; omega)) hA

theorem unj1_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (un 1)
      (PSp rt S σ0 m0 f g tf tg false (CNew 1 (EQ 1 true))) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (un 2)
      (PSp rt S σ0 m0 f g tf tg false (CNew 2 (EQ 2 true))) g'' st' (rtRel σ0.own) ∧ μ (.un 2) g'' < μ (.un 1) g') st :=
  un_mid hp hpre hS (J := 1) (by decide)
    (x := .un .trunc .W16 (.un .trunc .W32 (.bin .add .W64 (.un .trunc .W32 (.var 146)) (.lit 1)))) wUn2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (fun e h => by
      show UnOp.apply .trunc .W16 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (UnOp.apply .trunc .W32 (e.vars 146))
        (BitVec.ofNat 64 1))) = _
      rw [h]; exact (un_idx 1 (by decide)).1) (by decide +kernel) rfl
    (fun gB D h146 h149 h167 h168 => un_al rfl (base_of rfl) (base_of rfl) (base_of rfl) h146 h149 h167 h168)
    (fun gB D hP h17 h5 hgot => un_fresh hpre hS (by decide +kernel) rfl (by decide) (List.Sublist.refl _)
      (le_refl _) (by decide) (by decide) hP (K := 2) (fun p i l h => ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2 rfl⟩) h17 h5 hgot)
    (fun g'' h22 h103 h146 => mu_clx h22 h103 rfl rfl rfl rfl (by rw [h146]; omega)) hA

theorem unj2_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (un 2)
      (PSp rt S σ0 m0 f g tf tg false (CNew 2 (EQ 2 true))) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) un4
      (PSp rt S σ0 m0 f g tf tg false (CNew 3 (EQ 3 true))) g'' st' (rtRel σ0.own) ∧ μ .un4 g'' < μ (.un 2) g') st :=
  un_mid hp hpre hS (J := 2) (by decide)
    (x := .un .trunc .W16 (.un .trunc .W32 (.bin .add .W64 (.un .trunc .W32 (.var 146)) (.lit 2)))) wUn3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (fun e h => by
      show UnOp.apply .trunc .W16 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (UnOp.apply .trunc .W32 (e.vars 146))
        (BitVec.ofNat 64 2))) = _
      rw [h]; exact (un_idx 2 (by decide)).1) (by decide +kernel) rfl
    (fun gB D _ _ h167 h168 => lens_al rfl (base_of rfl) (base_of rfl) h167 h168)
    (fun gB D hP h17 h5 hgot => un_fresh hpre hS (by decide +kernel) (L := [(167, 2), (168, 2), (166, 544)]) rfl
      (by decide) (List.Sublist.cons _ (List.Sublist.refl _)) (le_refl _) (n := 32) (by decide) (by decide) hP
      (K := 3) (fun p i l h => ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2 rfl⟩) h17 h5 hgot)
    (fun g'' h22 h103 h146 => mu_clx h22 h103 rfl rfl rfl rfl (by rw [h146]; omega)) hA


/-- The ghosts `un4 → un5` sets: the remainder's first child (146) four, its edge (149). -/
abbrev σUn5 : List (Nat × Sym) :=
  [(146, .bin .add .W64 (.lit 4) (.var 146)),
    (149, .bin .add .W64 (.bin .add .W64 (.var 130) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 146)) (.lit 8)))
      (.lit 544))]

sym_walk wUn4 := run code jt cuts un4.i un4.S

/-- **Child 3 relinked** (`un4`): the remainder (`un5`) from child 4; the loop's other exits are impossible
(the unrolled loop runs once, the remainder is not empty). -/
theorem un4_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) un4
      (PSp rt S σ0 m0 f g tf tg false (CNew 3 (EQ 3 true))) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) un5
      (PSp rt S σ0 m0 f g tf tg false (CNew 4 (ER 4 false))) g'' st' (rtRel σ0.own) ∧ μ .un5 g'' < μ .un4 g') st := by
  have hc : Std0 un4 = true := by decide +kernel
  have hP := hA.p
  have hdf := psp_df hP
  obtain ⟨p0, i0, l0, ⟨e146, e147, e148, e149, e167, e168, -⟩, -, -, -⟩ := new_len hP
  have hmb := midOld_bounds i0
  obtain ⟨σ, bl, sz, hWM, -, -, -, -, -, -, hcb, hsz, hnwc, -, -⟩ :=
    new_child hpre hS hP (K := 3) (cA := g' 166) fun p i l h => h.2.2.2.2.2.2 rfl
  have hnw : NoWrap (g' 166) 544 := by unfold NoWrap at hnwc ⊢; omega
  have hout : ∀ q, InRange (g' 166) 544 q → ∀ g'' : Nat → BitVec 64,
      Out 368 (xs0 m0 tf) σ0 S m0 q ∨ Hp σ0 m0 g'' q := fun q hq g'' =>
    worldM_out hWM ⟨_, hcb, by unfold InRange at hq ⊢; dsimp only; omega⟩
  set env := un4.envAt k g' st.data with henv
  have r8 : env.regions[8]? = some (g' 166, 544) := rfl
  have z146 : g' 146 = 0#64 := by rw [bv_nat (g' 146), e146]
  have z147 : g' 147 = BitVec.ofNat 64 4 := by rw [bv_nat (g' 147), e147]
  have z148 : g' 148 = BitVec.ofNat 64 (7 - midOld i0) := by rw [bv_nat (g' 148), e148]
  have c4 : BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g' 146) = g' 147 := by rw [z146, z147]; rfl
  have c148 : BinOp.apply .and .W64 (g' 148) (g' 148) ≠ 0#64 := by
    rw [z148]
    have : ∀ j < 4, 0 < j → BinOp.apply .and .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 j) ≠ 0#64 := by decide
    exact this _ (by omega) (by omega)
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUn4 ⟨trivial, trivial, rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · exfalso
    have h : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g' 146)) (g' 147)) = true := hcd.1
    rw [c4] at h
    simp [CmpOp.apply] at h
  · exfalso
    have h := (zero_test (.var 148) hcd.2.1).mp rfl
    exact c148 (by rw [show (Sym.var 148).eval env = g' 148 from rfl] at h; rw [h]; decide)
  · exfalso
    have h := (zero_test (.var 148) hcd.2.1).mp rfl
    exact c148 (by rw [show (Sym.var 148).eval env = g' 148 from rfl] at h; rw [h]; decide)
  · have hs := hm.sameOutside_within hA.wf (lim := [(8, 536, 538), (8, 0, 8)]) (by decide +kernel)
    obtain ⟨hpw, hjw⟩ := relink_leaf hm r8 (J := 3) (v := 130) (by omega) (x := .un .trunc .W16 (.bin .add .W32 (.lit 3)
      (.un .trunc .W32 (.var 146))))
      (by show UnOp.apply .trunc .W16 (BinOp.apply .add .W32 (BitVec.ofNat 64 3) (UnOp.apply .trunc .W32 (g' 146))) = _
          rw [z146]; exact (un_idx 3 (by decide)).2) (by decide +kernel) (by decide +kernel)
    set g'' := gOf σUn5 env with hg''
    have hg : ∀ j, j ≠ 146 → j ≠ 149 → g'' j = g' j := fun j h1 h2 => by
      rw [hg'', gOf, sv_of_not_mem _ (by simp; omega)]; rfl
    have hgN : ∀ j, NewG j → g'' j = g' j := fun j hj => hg j (by unfold NewG SpG UpG at hj; omega)
      (by unfold NewG SpG UpG at hj; omega)
    have h146 : g'' 146 = BitVec.ofNat 64 4 := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g' 146) = _
      rw [z146]; rfl
    have e130 : g'' 130 = g' 130 := hg 130 (by decide) (by decide)
    have h149 : g'' 149 = off (g'' 130) (544 + 8 * 4) := by
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g' 130) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g' 146)) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 544) = _
      rw [z146, show BinOp.apply .add .W64 (BitVec.ofNat 64 4) 0#64 = BitVec.ofNat 64 4 from rfl, edge_at, e130]
    have hPn : PSp rt S σ0 m0 f g tf tg false (CNew 4 (ER 4 false)) g'' st'.data := by
      refine new_relink hpre hS hP (cA := g' 166) (fun p i l h => h.2.2.2.2.2.2 rfl) (hm.kept_ro hA.wf)
        ((df_leaf hm).trans hdf) hs (fun q hq => .inr (relink_lim r8 hnw hq)) hpw hjw hgN ?_
      intro p i cx l kup r hC
      obtain ⟨-, -, -, -, -, -, ⟨a1, a2, a3, a4, a5, a6, -⟩⟩ := hC
      have hmb := midOld_bounds i
      refine ⟨by rw [h146]; rfl, le_rfl, by omega, by rw [hg 148 (by decide) (by decide), a3]; omega, h149,
        by rw [hg 167 (by decide) (by decide), a5, hg 100 (by decide) (by decide)],
        by rw [hg 168 (by decide) (by decide), a6, e130], fun h => by cases h⟩
    refine .done _ ⟨g'', At2.nextOut hA hm hpc (B := un5) (σ := σUn5) (p := 6) (lim := [(8, 536, 538), (8, 0, 8)])
      (by decide +kernel) ?_ ?_ (fun q hq => alignB_bd hpre hS (c := un5) (by decide +kernel)
        ((hg 17 (by decide) (by decide)).trans h17) q hq)
      (child_cov r8 hnw (fun q hq => hout q hq _) (by decide +kernel) (l := [(0, 0, 368), (5, 0, 24)])
        (by decide +kernel) fun _ h => h) hPn, ?_⟩
    · obtain ⟨p, i, l, hEp, -⟩ := new_len hPn
      obtain ⟨σ', bl', hWM', hk0', hpb', hbb', hap', hnwp', hnwb'⟩ := new_world hpre hS hPn
      refine fresh_parts hpre hS hk0' hWM' (by decide +kernel) (L := [(149, 8), (167, 2), (168, 2)]) rfl (by decide)
        ((hg 17 (by decide) (by decide)).trans h17) ((hg 5 (by decide) (by decide)).trans h5)
        ⟨(hg 18 (by decide) (by decide)).trans h18, (hg 19 (by decide) (by decide)).trans h19,
          (hg 20 (by decide) (by decide)).trans h20, (hg 21 (by decide) (by decide)).trans h21⟩ ?_ ?_
      · intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨by decide, _, hbb', 576, by dsimp only; omega, h149⟩
        · exact ⟨by decide, _, hpb', 538, by dsimp only; omega, hEp.2.2.2.2.2.1⟩
        · exact ⟨by decide, _, hbb', 538, by dsimp only; omega, hEp.2.2.2.2.2.2.1⟩
      · refine .cons ?_ (.cons ?_ (.cons (fun _ h => by simp at h) .nil))
        · intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · show Apart (g'' 149) 8 (g'' 167) 2
            rw [h149, hEp.2.2.2.2.2.1]
            exact apart_sub hnwb' hnwp' (apart_symm hap') (by decide) (by decide) (by decide) (by decide)
          · show Apart (g'' 149) 8 (g'' 168) 2
            rw [h149, hEp.2.2.2.2.2.2.1]
            exact apart_same hnwb' (by decide) (by decide) (by decide) (by decide) (by decide)
        · intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          subst hq
          show Apart (g'' 167) 2 (g'' 168) 2
          rw [hEp.2.2.2.2.2.1, hEp.2.2.2.2.2.2.1]
          exact apart_sub hnwp' hnwb' hap' (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨p, i, l, hEp, -⟩ := new_len hPn
      exact un_al rfl (base_of rfl) (base_of rfl) (base_of rfl) h146 h149 hEp.2.2.2.2.2.1 hEp.2.2.2.2.2.2.1
    · refine mu_cl rfl (hg 103 (by decide) (by decide)) rfl rfl rfl (by decide) (upC_lt _ 2 1 (by decide) (by decide))

/-- The ghost `un5 → un6` sets: the child (166). -/
abbrev σUn6 : List (Nat × Sym) := [(166, .load 6 0 8)]

sym_walk wUn5 := run code jt cuts un5.i un5.S

/-- **The remainder's child `J` loaded** (`un5`), on to its relink (`un6`). -/
theorem un5_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {J : Nat}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) un5
      (PSp rt S σ0 m0 f g tf tg false (CNew J (ER J false))) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) un6
      (PSp rt S σ0 m0 f g tf tg false (CNew J (ER J true))) g'' st' (rtRel σ0.own) ∧ μ .un6 g'' < μ .un5 g') st := by
  have hc : Std0 un5 = true := by decide +kernel
  have hP := hA.p
  obtain ⟨p0, i0, l0, ⟨e146, -, -, -, e149, e167, e168, -⟩, -, -, -⟩ := new_len hP
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  set env := un5.envAt k g' st.data with henv
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUn5 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf σUn6 env, ?_⟩, trivial⟩
  have hmem := mem_same hm hA.wf (by decide +kernel)
  set g'' := gOf σUn6 env with hg''
  have hg : ∀ j, j ≠ 166 → g'' j = g' j := fun j hj => by
    rw [hg'', gOf, sv_of_not_mem _ (by simp; omega)]; rfl
  have hgN : ∀ j, NewG j → g'' j = g' j := fun j hj => hg j (by unfold NewG SpG UpG at hj; omega)
  have hPn : PSp rt S σ0 m0 f g tf tg false (CNew J (ER J true)) g'' st'.data :=
    new_load hpre hS hP hgN (K := J) (o := 0) (fun p i l hE => by rw [hE.2.2.2.2.1, Nat.sub_zero]) (by omega)
      (fun v hv => by
        show env.load 6 0 8 = _
        exact load_usize (by rw [base_of (n := 8) rfl]; exact hv))
      (fun p i l hE => hE.2.2.1)
      (fun p i l ⟨a1, a2, a3, a4, a5, a6, a7, _⟩ h => ⟨by rw [hg 146 (by decide)]; exact a1, a2, a3,
        by rw [hg 148 (by decide)]; exact a4, by rw [hg 149 (by decide), a5, hg 130 (by decide)],
        by rw [hg 167 (by decide), a6, hg 100 (by decide)], by rw [hg 168 (by decide), a7, hg 130 (by decide)],
        fun _ => h⟩) hmem (df_leaf hm)
  obtain ⟨p, i, l, hEp, -⟩ := new_len hPn
  have hJ := hEp.2.2.1
  obtain ⟨a1, a2, a3, a4, f149, f167, f168, -⟩ := hEp
  have hmb := midOld_bounds i
  obtain ⟨σ, bl, sz, hWM, hk0, hpb, hbb, hap, hnwp, hnwb, hcb, hsz, hnwc, hcB, hcA⟩ :=
    new_child hpre hS hPn (K := J) (cA := g'' 166) (fun p i l hE => hE.2.2.2.2.2.2.2 rfl)
  refine ⟨next_as hA hm hpc (B := un6) (σ := σUn6) (p := 6) (lim := []) (by decide +kernel) (by decide +kernel)
    (fresh_parts hpre hS hk0 hWM (by decide +kernel) (L := [(167, 2), (168, 2), (166, 544)]) rfl
      (by decide) ((hg 17 (by decide)).trans h17) ((hg 5 (by decide)).trans h5)
      ⟨(hg 18 (by decide)).trans h18, (hg 19 (by decide)).trans h19, (hg 20 (by decide)).trans h20,
        (hg 21 (by decide)).trans h21⟩
      (fun q hq => un_in (n := 8) hpb hbb hcb (show 544 + 8 * J + 8 ≤ 640 by omega) (by decide) hsz f149 f167 f168 rfl q
        (List.mem_cons_of_mem _ hq))
      ((un_apart hnwp hnwb hap (by omega) (show 544 + 8 * J + 8 ≤ 640 by omega) (by decide) hnwc hsz hcB hcA f149
        f167 f168 rfl).sublist (List.Sublist.cons _ (List.Sublist.refl _))))
    (lens_al rfl (base_of rfl) (base_of rfl) f167 f168)
    (fun q hq => alignB_bd hpre hS (c := un6) (by decide +kernel) ((hg 17 (by decide)).trans h17) q hq) hPn,
    mu_clx rfl (hg 103 (by decide)) rfl rfl rfl rfl (by rw [hg 146 (by decide)]; omega)⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
