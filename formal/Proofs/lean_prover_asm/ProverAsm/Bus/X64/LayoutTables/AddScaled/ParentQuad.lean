module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentRem
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the parent with room, the unrolled relinks

The children from 113 on are relinked four at a time: `uq0` loads child 113's edge, `uq j` relinks child
`113 + j` and loads the next (`uq_mid`), `uq4` relinks child `113 + 3` and goes on to the next four (`uq0`) or,
the last relinked, to the value's update (`v`, `plink_done`).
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

/-- The unrolled loop's test on its next four and a child's index words, for small numbers. -/
theorem quad_arith : ∀ a < 16, ∀ e < 16,
    CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 a)) (BitVec.ofNat 64 e) =
      decide (4 + a = e) ∧
    UnOp.apply .trunc .W16 (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := by
  decide +kernel

/-- `QuadG`'s four edges (124) as the code computes them. -/
theorem quad_edges {gB : Nat → BitVec 64} (hQ : QuadG gB) : gB 124 = BinOp.apply .add .W64
    (BinOp.apply .add .W64 (gB 100) (BinOp.apply .mul .W64 (gB 113) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 544) := by
  rw [hQ.2.2.2]
  conv_rhs => rw [bv_nat (gB 113)]
  rw [edge_at]

/-- `uq j`'s alias: its four edges. -/
theorem uq_al [Host] {k : Nat} (j : Nat) {gB : Nat → BitVec 64} {D : MachineData} (hQ : QuadG gB) :
    ∀ q ∈ (uq j).aliases, q.1.eval ((uq j).envAt k gB D) =
      ((uq j).envAt k gB D).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [uq, mkA, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  show BinOp.apply .add .W64 (gB 100) (BinOp.apply .mul .W64 (gB 113) (BitVec.ofNat 64 8)) =
    gB 124 + BitVec.ofInt 64 (-544)
  exact al_quad (quad_edges hQ)

/-- The four edges, as the code re-sets them (124). -/
abbrev s124 : Sym :=
  .bin .add .W64 (.bin .add .W64 (.var 100) (.bin .mul .W64 (.var 113) (.lit 8))) (.lit 544)

/-- The ghosts `uq0 → uq 0` sets: the child (126), the four edges (124). -/
abbrev σUq00 : List (Nat × Sym) := [(126, .load 6 0 8), (124, s124)]

/-- The ghosts `uq 0 → uq 1` and `uq 1 → uq 2` set. -/
abbrev σUqm (j : Nat) : List (Nat × Sym) := [(126, .load 6 (8 * (j + 1)) 8), (124, s124)]

/-- The ghost `uq 2 → uq4` sets. -/
abbrev σUq4 : List (Nat × Sym) := [(126, .load 6 24 8)]

/-- The ghosts `uq4 → uq0` sets: the next four (113), their edges (124). -/
abbrev σUq40 : List (Nat × Sym) :=
  [(113, .bin .add .W64 (.lit 4) (.var 113)),
    (124, .bin .add .W64 (.bin .add .W64 (.var 100) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 113))
      (.lit 8))) (.lit 544))]

sym_walk wUq0 := run code jt cuts uq0.i uq0.S
sym_walk wUq0' := run code jt cuts (uq 0).i (uq 0).S
sym_walk wUq1 := run code jt cuts (uq 1).i (uq 1).S
sym_walk wUq2 := run code jt cuts (uq 2).i (uq 2).S
sym_walk wUq4 := run code jt cuts uq4.i uq4.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **`uq j`'s regions, new**: the four edges in `insP`'s own block, child `113 + j` its own. -/
theorem uq_fresh (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {j : Nat} (hj : j < 3)
    {gB : Nat → BitVec 64} {d : MachineData}
    (hP : PLink rt S σ0 m0 f g tf tg ((gB 113).toNat + j)
      (fun P => ∃ h : (gB 113).toNat + j < P.edges.length, gB 126 = (P.edges[(gB 113).toNat + j]).addr) gB d)
    (hQ : QuadG gB) (h17 : gB 17 = rspOf m0 - BitVec.ofNat 64 368) (h5 : gB 5 = reg m0 .rdi)
    (hgot : gB 18 = gotAddr "malloc" ∧ gB 19 = gotAddr "memcpy" ∧ gB 20 = gotAddr "free" ∧
      gB 21 = gotAddr "memmove") :
    Fresh2 m0 d (Out 368 (xs0 m0 tf) σ0 S m0) (uq j) gB 6 := by
  have hc : Std0 (uq j) = true := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> decide +kernel
  have hrs : (uq j).rs = rs0 ++ [(124, 32), (126, 544)] := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> rfl
  have hborn : 6 ∈ (uq j).born ∧ 7 ∈ (uq j).born := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> decide
  obtain ⟨-, hL, -, -⟩ := id hQ
  obtain ⟨P0, ⟨-, -, -, hL11, -⟩, -⟩ := plink_node hpre (plink_edges hP)
  refine plink_fresh hpre hS hP hc h17 h5 hgot fun P ⟨hJP, hcA⟩ hPa hbo hsz => ⟨fun r hr b sz hb => ?_,
    fun r r2 hr hr2 hne b sz b2 sz2 hb hb2 => ?_⟩
  · rcases reg_two hrs hr hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨hborn.1, by decide, _, own_blk P, 544 + 8 * (gB 113).toNat, by rw [hsz]; omega, ?_⟩
      rw [hQ.2.2.2, ← hPa]
    · exact ⟨hborn.2, by decide, _, child_blk hJP, 0,
        by have := (Clone.size_le (P.edges[(gB 113).toNat + j]'hJP).edges).1; omega,
        hcA.trans (BitVec.add_zero _).symm⟩
  · have hA : Apart (off P.addr (544 + 8 * (gB 113).toNat)) 32 (P.edges[(gB 113).toNat + j]'hJP).addr 544 :=
      edges_child_apart hbo hsz hJP (by omega) (by decide)
    rcases reg_two hrs hr hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases reg_two hrs hr2 hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact absurd rfl hne
    · rw [hQ.2.2.2, hcA, ← hPa]; exact hA
    · rw [hQ.2.2.2, hcA, ← hPa]; exact apart_symm hA
    · exact absurd rfl hne


/-- **`uq4`'s region, new**: child `113 + 3`'s own. -/
theorem uq4_fresh (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {gB : Nat → BitVec 64} {d : MachineData}
    (hP : PLink rt S σ0 m0 f g tf tg ((gB 113).toNat + 3)
      (fun P => ∃ h : (gB 113).toNat + 3 < P.edges.length, gB 126 = (P.edges[(gB 113).toNat + 3]).addr) gB d)
    (h17 : gB 17 = rspOf m0 - BitVec.ofNat 64 368) (h5 : gB 5 = reg m0 .rdi)
    (hgot : gB 18 = gotAddr "malloc" ∧ gB 19 = gotAddr "memcpy" ∧ gB 20 = gotAddr "free" ∧
      gB 21 = gotAddr "memmove") :
    Fresh2 m0 d (Out 368 (xs0 m0 tf) σ0 S m0) uq4 gB 6 :=
  plink_fresh hpre hS hP (by decide +kernel) h17 h5 hgot fun P ⟨hJP, hcA⟩ _ _ _ =>
    ⟨fun r hr b sz hb => by
      obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := uq4) (x := 126) (n0 := 544) rfl hr hb
      exact ⟨by decide, by decide, _, child_blk hJP, 0,
        by have := (Clone.size_le (P.edges[(gB 113).toNat + 3]'hJP).edges).1; omega,
        hcA.trans (BitVec.add_zero _).symm⟩,
    fun r r2 hr hr2 hne b sz b2 sz2 hb hb2 => by
      obtain ⟨rfl, -, -⟩ := reg_one (B := uq4) (x := 126) (n0 := 544) rfl hr hb
      obtain ⟨rfl, -, -⟩ := reg_one (B := uq4) (x := 126) (n0 := 544) rfl hr2 hb2
      exact absurd rfl hne⟩

/-- **The four edges loaded** (`uq0`): child 113 (126), on to its relink (`uq 0`). -/
theorem uq0_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uq0 (PUq0 rt S σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (uq 0) (PUq rt S σ0 m0 f g tf tg 0) g'' st' (rtRel σ0.own) ∧
        μ (.uq 0) g'' < μ .uq0 g') st := by
  have hc : Std0 uq0 = true := by decide +kernel
  obtain ⟨hP, hQ⟩ := hA.p
  set a := (g' 113).toNat
  obtain ⟨-, hQ4, -, -⟩ := id hQ
  have hPe := plink_edges hP
  set env := uq0.envAt k g' st.data
  have hld : ∀ P, EdgesAt g' st.data P → ∀ h : a < P.edges.length, env.load 6 0 8 = P.edges[a].addr :=
    fun P hE h => by
      have hb6 : env.base 6 = g' 124 := base_of (n := 32) rfl
      have hu : UsizeAt env.mem0 (env.base 6 + BitVec.ofNat 64 0) P.edges[a].addr.toNat := by
        rw [hb6, BitVec.add_zero, hQ.2.2.2, ← hE.1]
        exact hE.2.2.2 a h
      rw [load_usize hu, ← bv_nat]
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUq0 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _
      ⟨gOf σUq00 env, ?_, mu_clx (x := 5 * upC (g' 113) + 4) (y := 5 * upC (g' 113) + (3 - 0)) rfl rfl rfl rfl rfl rfl
          (by omega)⟩, trivial⟩
  have hmem := mem_same hm hA.wf (by decide +kernel)
  set g'' := gOf σUq00 env with hg''
  have hg : ∀ j, j ≠ 124 → j ≠ 126 → g'' j = g' j := fun j j1 j2 => by
    rw [hg'', gOf, sv_of_not_mem _ (by simp; omega)]; rfl
  have hg124 : g'' 124 = g' 124 := by rw [hg'', gOf_some rfl, quad_edges hQ]; rfl
  have h126 : g'' 126 = env.load 6 0 8 := rfl
  have hQ'' : QuadG g'' := quadG_congr (fun j hj => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hg _ (by decide) (by decide) | exact hg124) hQ
  have hPL : PLink rt S σ0 m0 f g tf tg ((g'' 113).toNat + 0)
      (fun P => ∃ h : (g'' 113).toNat + 0 < P.edges.length, g'' 126 = P.edges[(g'' 113).toNat + 0].addr)
      g'' st'.data := by
    have e : (g'' 113).toNat + 0 = a := by rw [hg 113 (by decide) (by decide)]; rfl
    rw [e]
    refine plink_congr hpre hS hPe (fun P ⟨_, hE⟩ => ?_) (fun j hj => hg j (by unfold UpG at hj; omega)
      (by unfold UpG at hj; omega)) hmem (df_leaf hm)
    have h' : a < P.edges.length := by rw [hE.2.1]; omega
    have : ∀ n (hn : n < P.edges.length), n = a → g'' 126 = P.edges[n].addr := by
      rintro n hn rfl; rw [h126, hld P hE hn]
    exact ⟨h', this _ _ rfl⟩
  exact next_as hA hm hpc (B := uq 0) (σ := σUq00) (p := 6) (lim := []) (by decide +kernel) (by decide +kernel)
    (uq_fresh hpre hS (j := 0) (by decide) hPL hQ'' ((hg 17 (by decide) (by decide)).trans h17)
      ((hg 5 (by decide) (by decide)).trans h5)
      ⟨(hg 18 (by decide) (by decide)).trans h18, (hg 19 (by decide) (by decide)).trans h19,
        (hg 20 (by decide) (by decide)).trans h20, (hg 21 (by decide) (by decide)).trans h21⟩)
    (uq_al 0 hQ'') (fun q hq => alignB_bd hpre hS (c := uq 0) (by decide +kernel)
      ((hg 17 (by decide) (by decide)).trans h17) q hq) ⟨hPL, hQ''⟩

/-- **Child `113 + j` relinked and the next loaded** (`uq j`, `j < 3`): on to `uq (j + 1)` or `uq4`. -/
theorem uq_mid (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {j : Nat}
    (hj : j < 3) {B : Cut2} {σ : List (Nat × Sym)} {Sy : SState} {x : Sym}
    (hw : run code jt cuts (uq j).i (uq j).S = some [⟨[], Sy, .at B.i⟩])
    (hok : edgeOk2 σ (uq j) B 6 Sy [(7, 536, 538), (7, 0, 8)] = true)
    (hall : ([(0, 0, 368), (5, 0, 24)] : List (Nat × Nat × Nat)).all (covered σ [] (uq j) B) = true)
    (hsplit : ∀ qq ∈ (uq j).dirty ++ [(7, 536, 538), (7, 0, 8)], (qq.1 = 7 ∧ qq.2.2 ≤ 544) ∨
      qq ∈ ([(0, 0, 368), (5, 0, 24)] : List (Nat × Nat × Nat)))
    (hww : writesWithin Sy [(7, 536, 538), (7, 0, 8)] = true)
    (w0 : ∀ t < 8, findWrite 7 (0 + t) Sy.mem = some (.var 100, t))
    (w536 : ∀ t < 2, findWrite 7 (536 + t) Sy.mem = some (x, t))
    (hx : ∀ (e : Env) (a : Nat), a < 16 → e.vars 113 = BitVec.ofNat 64 a → x.eval e = BitVec.ofNat 64 (a + j))
    (h126 : σ.lookup 126 = some (.load 6 (8 * (j + 1)) 8)) (hσ : ∀ i, i ≠ 124 → i ≠ 126 → σ.lookup i = none)
    (h124 : σ.lookup 124 = none ∨ σ.lookup 124 = some s124) (hcB : Std0 B = true) (hbd : B.bounds = alignB)
    (hal : ∀ (gB : Nat → BitVec 64) (D : MachineData), QuadG gB → ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k gB D) = (B.envAt k gB D).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hfr : ∀ (gB : Nat → BitVec 64) (D : MachineData), PLink rt S σ0 m0 f g tf tg ((gB 113).toNat + (j + 1))
      (fun P => ∃ h : (gB 113).toNat + (j + 1) < P.edges.length, gB 126 = (P.edges[(gB 113).toNat + (j + 1)]).addr)
      gB D → QuadG gB → gB 17 = rspOf m0 - BitVec.ofNat 64 368 → gB 5 = reg m0 .rdi →
      (gB 18 = gotAddr "malloc" ∧ gB 19 = gotAddr "memcpy" ∧ gB 20 = gotAddr "free" ∧ gB 21 = gotAddr "memmove") →
      Fresh2 m0 D (Out 368 (xs0 m0 tf) σ0 S m0) B gB 6)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (uq j) (PUq rt S σ0 m0 f g tf tg j) g' st
        (rtRel σ0.own))
    {q : Pos} (hq : ∀ g'', loc q g'' = climbM q g'' (5 * upC (g'' 113) + (2 - j))) (hcq : climbAt q = 22)
    (hrq : rank q = rank (.uq j)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) B (PUq rt S σ0 m0 f g tf tg (j + 1)) g'' st'
          (rtRel σ0.own) ∧
        μ q g'' < μ (.uq j) g') st := by
  have hc : Std0 (uq j) = true := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> decide +kernel
  obtain ⟨hP, hQ⟩ := hA.p
  set a := (g' 113).toNat
  obtain ⟨-, hQ4, -, -⟩ := id hQ
  obtain ⟨P0, ⟨-, -, -, hL11, -⟩, -⟩ := plink_node hpre (plink_edges hP)
  have hdf : st.data.df = false := by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hP; exact h
  set env := (uq j).envAt k g' st.data
  have r6 : env.regions[6]? = some (g' 124, 32) := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> rfl
  have r7 : env.regions[7]? = some (g' 126, 544) := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> rfl
  obtain ⟨hnw, hout⟩ := plink_child hpre hP (fun P ⟨h, e⟩ => ⟨_, h, e⟩)
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  have hld : ∀ P, EdgesAt g' st.data P → ∀ h : a + j + 1 < P.edges.length,
      env.load 6 (8 * (j + 1)) 8 = P.edges[a + j + 1].addr := fun P hE h => by
    have hb6 : env.base 6 = g' 124 := base_of r6
    have hu : UsizeAt env.mem0 (env.base 6 + BitVec.ofNat 64 (8 * (j + 1))) P.edges[a + j + 1].addr.toNat := by
      rw [hb6]
      show UsizeAt _ (off (g' 124) (8 * (j + 1))) _
      rw [hQ.2.2.2, ← hE.1, off_add, show 544 + 8 * a + 8 * (j + 1) = 544 + 8 * (a + j + 1) by omega]
      exact hE.2.2.2 _ h
    rw [load_usize hu, ← bv_nat]
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf σ env, ?_,
    mu_clx (x := 5 * upC (g' 113) + (3 - j)) (y := 5 * upC (gOf σ env 113) + (2 - j))
        (gOf_cut (hσ 22 (by decide) (by decide)))
      (gOf_cut (hσ 103 (by decide) (by decide))) hrq (hq _) rfl (by rw [hcq]; rfl)
      (by rw [gOf_cut (hσ 113 (by decide) (by decide))]; omega)⟩, trivial⟩
  have hs := hm.sameOutside_within hA.wf hww
  obtain ⟨hpw, hjw⟩ := relink_leaf hm r7 (J := a + j) (by omega) (hx env a (by omega) (bv_nat _)) w0 w536
  set g'' := gOf σ env with hg''
  have hg : ∀ i, i ≠ 124 → i ≠ 126 → g'' i = g' i := fun i h1 h2 => gOf_cut (hσ i h1 h2)
  have hg124 : g'' 124 = g' 124 := by
    rcases h124 with h | h
    · exact gOf_cut h
    · rw [hg'', gOf_some h, quad_edges hQ]; rfl
  have h126v : g'' 126 = env.load 6 (8 * (j + 1)) 8 := by rw [hg'', gOf_some h126]; rfl
  have e113 : (g'' 113).toNat = a := by rw [hg 113 (by decide) (by decide)]
  have hQ'' : QuadG g'' := quadG_congr (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hg _ (by decide) (by decide) | exact hg124) hQ
  have hPL : PLink rt S σ0 m0 f g tf tg ((g'' 113).toNat + (j + 1))
      (fun P => ∃ h : (g'' 113).toNat + (j + 1) < P.edges.length, g'' 126 = P.edges[(g'' 113).toNat + (j + 1)].addr)
      g'' st'.data := by
    have := plink_relink hpre hS (plink_edges hP) (fun P hCP => hCP.1) (hm.kept_ro hA.wf) ((df_leaf hm).trans hdf)
      hs (fun q hq => .inr (relink_lim r7 hnw hq)) hpw hjw
      (C' := fun P => ∃ h : (g'' 113).toNat + (j + 1) < P.edges.length,
        g'' 126 = P.edges[(g'' 113).toNat + (j + 1)].addr) (fun P ⟨_, hE⟩ => ?_) (g'' := g'')
      (fun i hi => hg i (by unfold UpG at hi; omega) (by unfold UpG at hi; omega))
    · rwa [show a + j + 1 = (g'' 113).toNat + (j + 1) by omega] at this
    · have h' : a + j + 1 < P.edges.length := by rw [hE.2.1]; omega
      have : ∀ n (hn : n < P.edges.length), n = a + j + 1 → g'' 126 = P.edges[n].addr := by
        rintro n hn rfl; rw [h126v, hld P hE hn]
      exact ⟨by omega, this _ _ (by omega)⟩
  exact At2.nextOut hA hm hpc (σ := σ) (p := 6) (lim := [(7, 536, 538), (7, 0, 8)]) hok
    (hfr g'' st'.data hPL hQ'' ((hg 17 (by decide) (by decide)).trans h17) ((hg 5 (by decide) (by decide)).trans h5)
      ⟨(hg 18 (by decide) (by decide)).trans h18, (hg 19 (by decide) (by decide)).trans h19,
        (hg 20 (by decide) (by decide)).trans h20, (hg 21 (by decide) (by decide)).trans h21⟩)
    (hal g'' _ hQ'')
    (fun q hq => alignB_bd hpre hS (c := B) hcB ((hg 17 (by decide) (by decide)).trans h17) q (hbd ▸ hq))
    (child_cov r7 hnw (fun q hq => hout q hq _) hsplit hall fun _ h => h) ⟨hPL, hQ''⟩

theorem uq0'_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (uq 0) (PUq rt S σ0 m0 f g tf tg 0) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (uq 1) (PUq rt S σ0 m0 f g tf tg 1) g'' st' (rtRel σ0.own) ∧
        μ (.uq 1) g'' < μ (.uq 0) g') st :=
  uq_mid hp hpre hS (j := 0) (by decide) (σ := σUqm 0) (x := .un .trunc .W16 (.var 113)) wUq0'
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (fun e a ha he => by
      show UnOp.apply .trunc .W16 (e.vars 113) = _
      rw [he, Nat.add_zero]; exact (quad_arith a ha 0 (by decide)).2)
    rfl (fun i h1 h2 => by simp [σUqm]; omega) (.inr rfl) (by decide +kernel) rfl (fun _ _ hQ => uq_al 1 hQ)
    (fun _ _ hP hQ h17 h5 hgot => uq_fresh hpre hS (by decide) hP hQ h17 h5 hgot) hA (fun _ => rfl) rfl rfl

theorem uq1_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (uq 1) (PUq rt S σ0 m0 f g tf tg 1) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (uq 2) (PUq rt S σ0 m0 f g tf tg 2) g'' st' (rtRel σ0.own) ∧
        μ (.uq 2) g'' < μ (.uq 1) g') st :=
  uq_mid hp hpre hS (j := 1) (by decide) (σ := σUqm 1)
    (x := .un .trunc .W16 (.un .trunc .W32 (.bin .add .W64 (.var 113) (.lit 1)))) wUq1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (fun e a ha he => by
      show UnOp.apply .trunc .W16 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (e.vars 113)
        (BitVec.ofNat 64 1))) = _
      rw [he]; exact (rem_arith a ha 1 (by decide) 0 (by decide)).2)
    rfl (fun i h1 h2 => by simp [σUqm]; omega) (.inr rfl) (by decide +kernel) rfl (fun _ _ hQ => uq_al 2 hQ)
    (fun _ _ hP hQ h17 h5 hgot => uq_fresh hpre hS (by decide) hP hQ h17 h5 hgot) hA (fun _ => rfl) rfl rfl

theorem uq2_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (uq 2) (PUq rt S σ0 m0 f g tf tg 2) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uq4 (PUq rt S σ0 m0 f g tf tg 3) g'' st' (rtRel σ0.own) ∧
        μ .uq4 g'' < μ (.uq 2) g') st :=
  uq_mid hp hpre hS (j := 2) (by decide) (σ := σUq4)
    (x := .un .trunc .W16 (.un .trunc .W32 (.bin .add .W64 (.var 113) (.lit 2)))) wUq2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (fun e a ha he => by
      show UnOp.apply .trunc .W16 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (e.vars 113)
        (BitVec.ofNat 64 2))) = _
      rw [he]; exact (rem_arith a ha 2 (by decide) 0 (by decide)).2)
    rfl (fun i h1 h2 => by simp [σUq4]; omega) (.inl (by decide)) (by decide +kernel) rfl
    (fun _ _ _ q hq => by simp [uq4, mkA, mk] at hq)
    (fun _ _ hP _ h17 h5 hgot => uq4_fresh hpre hS hP h17 h5 hgot) hA (fun _ => rfl) rfl rfl


/-- **Child `113 + 3` relinked** (`uq4`): on to the next four (`uq0`) or, the last relinked, to the value's
update (`v`). -/
theorem uq4_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uq4 (PUq rt S σ0 m0 f g tf tg 3) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uq0 (PUq0 rt S σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ .uq0 g'' < μ .uq4 g') ∨
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) v (PV rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .v g'' < μ .uq4 g')) st := by
  have hc : Std0 uq4 = true := by decide +kernel
  obtain ⟨hP, hQ⟩ := hA.p
  set a := (g' 113).toNat
  set L := (g' 111).toNat
  obtain ⟨q125, hQ4, hQm, -⟩ := id hQ
  obtain ⟨P0, ⟨-, -, -, hL11, -⟩, -⟩ := plink_node hpre (plink_edges hP)
  have hdf : st.data.df = false := by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hP; exact h
  set env := uq4.envAt k g' st.data
  have r6 : env.regions[6]? = some (g' 126, 544) := rfl
  have hb5 : env.regions[5]? = some (reg m0 .rdi, 24) := self_region hA hc
  have hnw5 : NoWrap (reg m0 .rdi) 24 := (pre_apart hpre).1 _ List.mem_cons_self
  obtain ⟨hnw, hout⟩ := plink_child hpre hP (fun P ⟨h, e⟩ => ⟨_, h, e⟩)
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  have e113 : g' 113 = BitVec.ofNat 64 a := bv_nat _
  obtain ⟨hceq, -⟩ := quad_arith a (by omega) (L + 2) (by omega)
  have hwr : ∀ {Sy : SState} {st' : MachineState}, Match env Sy st'.data →
      (∀ t < 8, findWrite 6 (0 + t) Sy.mem = some (.var 100, t)) →
      (∀ t < 2, findWrite 6 (536 + t) Sy.mem = some (.un .trunc .W16 (.un .trunc .W32
        (.bin .add .W64 (.var 113) (.lit 3))), t)) →
      UsizeAt st'.data.dmem (g' 126) (g' 100).toNat ∧ WordAt st'.data.dmem (off (g' 126) 536) 2 (a + 3) :=
    fun hm w0 w536 => relink_leaf hm r6 (by omega) (by
      show UnOp.apply .trunc .W16 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (g' 113) (BitVec.ofNat 64 3))) = _
      rw [e113]; exact (rem_arith a (by omega) 3 (by decide) 0 (by decide)).2) w0 w536
  have hsplit : ∀ lim : List (Nat × Nat × Nat), lim ⊆ [(5, 16, 24), (6, 536, 538), (6, 0, 8)] →
      ∀ qq ∈ uq4.dirty ++ lim, (qq.1 = 6 ∧ qq.2.2 ≤ 544) ∨
        qq ∈ ([(0, 0, 368), (5, 0, 24), (5, 16, 24)] : List (Nat × Nat × Nat)) := by
    intro lim hl qq hq
    rcases List.mem_append.mp hq with hq | hq
    · have : ∀ qq ∈ uq4.dirty, (qq.1 = 6 ∧ qq.2.2 ≤ 544) ∨
          qq ∈ ([(0, 0, 368), (5, 0, 24), (5, 16, 24)] : List (Nat × Nat × Nat)) := by decide +kernel
      exact this qq hq
    · have := hl hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl <;> decide
  have hcond : ∀ {Sy : SState} (b : Bool), CondsOk env [(.not (.cmp .eq .W64 (.bin .add .W64 (.lit 4) (.var 113))
      (.var 125)), b)] → (4 + a = L + 2 ↔ b = false) := by
    intro Sy b h
    have h' : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g' 113)) (g' 125)) = b := h.1
    rw [e113, q125, hceq] at h'
    cases b <;> simp at h' ⊢ <;> omega
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUq4 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- the next four
    have hne : 4 + a ≠ L + 2 := fun h => by simpa using (hcond (Sy := wUq4.S0) true hcd).mp h
    have hs := hm.sameOutside_within hA.wf (lim := [(6, 536, 538), (6, 0, 8)]) (by decide +kernel)
    obtain ⟨hpw, hjw⟩ := hwr hm (by decide +kernel) (by decide +kernel)
    set g'' := gOf σUq40 env with hg''
    have hg : ∀ j, j ≠ 113 → j ≠ 124 → g'' j = g' j := fun j j1 j2 => by
      rw [hg'', gOf, sv_of_not_mem _ (by simp; omega)]; rfl
    have h113 : g'' 113 = BitVec.ofNat 64 (a + 4) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g' 113) = _
      rw [e113, add_eq, ← BitVec.ofNat_add, Nat.add_comm]
    have t113 : (g'' 113).toNat = a + 4 := by rw [h113, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h124' : g'' 124 = BinOp.apply .add .W64 (BinOp.apply .add .W64 (g'' 100) (BinOp.apply .mul .W64 (g'' 113)
        (BitVec.ofNat 64 8))) (BitVec.ofNat 64 544) := by
      rw [hg 100 (by decide) (by decide)]; rfl
    have h124 : g'' 124 = off (g'' 100) (544 + 8 * (a + 4)) := by rw [h124', h113, edge_at]
    have hPL : PLink rt S σ0 m0 f g tf tg (g'' 113).toNat (fun _ => True) g'' st'.data := by
      rw [t113]
      exact plink_relink hpre hS hP (fun P h => h) (hm.kept_ro hA.wf) ((df_leaf hm).trans hdf) hs
        (fun q hq => .inr (relink_lim r6 hnw hq)) hpw hjw (fun _ _ => trivial)
        fun j hj => hg j (by unfold UpG at hj; omega) (by unfold UpG at hj; omega)
    refine .done _ (.inl ⟨g'', At2.nextOut hA hm hpc (B := uq0) (σ := σUq40) (p := 6)
      (lim := [(6, 536, 538), (6, 0, 8)]) (by decide +kernel) ?_ ?_
      (fun q hq => alignB_bd hpre hS (c := uq0) (by decide +kernel) ((hg 17 (by decide) (by decide)).trans h17) q hq)
      (child_cov r6 hnw (fun q hq => hout q hq _) (hsplit _ (by simp)) (by decide +kernel) fun _ h => h)
      ⟨hPL, ?_⟩, mu_clx (x := 5 * upC (g' 113)) (y := 5 * upC (g'' 113) + 4) rfl rfl rfl rfl rfl rfl
          (by simp only [upC]; rw [t113]; have := (g' 113).isLt; omega)⟩)
    · refine plink_fresh hpre hS hPL (by decide +kernel) ((hg 17 (by decide) (by decide)).trans h17)
        ((hg 5 (by decide) (by decide)).trans h5)
        ⟨(hg 18 (by decide) (by decide)).trans h18, (hg 19 (by decide) (by decide)).trans h19,
          (hg 20 (by decide) (by decide)).trans h20, (hg 21 (by decide) (by decide)).trans h21⟩
        fun P _ hPa _ hsz => ⟨fun r hr b' sz hb => ?_, fun r r2 hr hr2 hne b' sz b2 sz2 hb hb2 => ?_⟩
      · obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := uq0) (x := 124) (n0 := 32) rfl hr hb
        refine ⟨by decide, by decide, _, own_blk P, 544 + 8 * (a + 4), by rw [hsz]; omega, ?_⟩
        exact h124.trans (by rw [← hPa])
      · obtain ⟨rfl, -, -⟩ := reg_one (B := uq0) (x := 124) (n0 := 32) rfl hr hb
        obtain ⟨rfl, -, -⟩ := reg_one (B := uq0) (x := 124) (n0 := 32) rfl hr2 hb2
        exact absurd rfl hne
    · intro q hq
      simp only [uq0, mkA, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      show BinOp.apply .add .W64 (g'' 100) (BinOp.apply .mul .W64 (g'' 113) (BitVec.ofNat 64 8)) =
        g'' 124 + BitVec.ofInt 64 (-544)
      exact al_quad h124'
    · show QuadG g''
      refine ⟨?_, ?_, ?_, h124.trans (by rw [t113])⟩ <;> rw [hg 111 (by decide) (by decide)]
      · rw [hg 125 (by decide) (by decide)]; exact q125
      · rw [t113]; omega
      · rw [t113]; omega
  · -- the last relinked
    have heq : 4 + a = L + 2 := (hcond (Sy := wUq4.S0) false hcd).mpr rfl
    have hs := hm.sameOutside_within hA.wf (lim := [(5, 16, 24), (6, 536, 538), (6, 0, 8)]) (by decide +kernel)
    obtain ⟨hpw, hjw⟩ := hwr hm (by decide +kernel) (by decide +kernel)
    set g'' := gOf σV env with hg''
    have hg : ∀ j, j ≠ 30 → j ≠ 49 → g'' j = g' j := fun j j1 j2 => by
      rw [hg'', gOf, sv_of_not_mem _ (by simp; omega)]; rfl
    refine .done _ (.inr ⟨g'', At2.nextOut hA hm hpc (B := v) (σ := σV) (p := 6)
      (lim := [(5, 16, 24), (6, 536, 538), (6, 0, 8)]) (by decide +kernel) (fresh2_none (Nat.le_of_eq rfl))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (child_cov r6 hnw (fun q hq => hout q hq _) (hsplit _ (by simp)) (by decide +kernel) fun _ h => h) ?_, mu_rank rfl
          (by simp [Pos.Ok]) (by decide)⟩)
    refine plink_done hpre hS hP (by omega) (fun P h => h) (hm.kept_ro hA.wf) ((df_leaf hm).trans hdf) hs
      (fun q hq => ?_) hpw hjw (fun w hw hw1 => ?_) (fun j h1 h2 => hg j (by omega) (by omega)) rfl rfl
    · obtain ⟨qq, hq, b', sz, hb', h1, h2⟩ := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | hq
      · rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact .inl (lenByte_of hnw5 h1 h2)
      · exact .inr (relink_lim r6 hnw ⟨qq, by simpa using hq, b', sz, hb', h1, h2⟩)
    · exact len_wrote hm hb5 hw hw1 (by decide +kernel)

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
