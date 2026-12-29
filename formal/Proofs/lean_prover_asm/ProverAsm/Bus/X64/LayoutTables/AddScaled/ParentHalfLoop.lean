module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentHalfLink
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the half's relink loops

The half's children from the new edge on are relinked first one at a time (`uj0` loads child `150 + 121`'s edge,
`uj1` relinks it and goes on to the next, to the unrolled loop or out), then four at a time (`uk0` loads child
150's edge, `uk j` relinks child `150 + j` and loads the next, `uk4` relinks child `150 + 3` and goes on to the next
four or out). Out, the climb goes one level up (`u`, `exit_u`) or to the new root (`rp0`, `exit_rp`); out to `v`
the middle key's capacity would be `2^64 - 1`.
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

/-- The frame words an exit writes: the key going up's capacity and value. -/
abbrev frU : List (Nat × Nat × Nat) :=
  [(0, 96, 104), (0, 128, 136), (0, 120, 128), (0, 136, 144), (0, 272, 280), (0, 264, 272), (0, 280, 288)]

/-- What an exit writes: the frame words, the last child's link. -/
abbrev limX : List (Nat × Nat × Nat) := frU ++ [(6, 536, 538), (6, 0, 8)]

/-- The ghosts an exit to `u` sets: the parent's parent (100), the halves (101, 102), the height (103), the middle
key (104 to 109), the left half's index word (165). -/
abbrev σUx : List (Nat × Sym) :=
  [(100, .load 7 0 8), (101, .var 100), (102, .var 130), (103, .bin .add .W64 (.var 103) (.lit 1)),
    (104, .var 137), (105, .var 134), (106, .var 140), (107, .var 159), (108, .var 160), (109, .var 161),
    (165, .bin .add .W64 (.var 100) (.lit 536))]

/-- The ghosts an exit to `rp0` sets: the middle key (171 to 173, 107 to 109), the height (170), the right half
(174). -/
abbrev σRx : List (Nat × Sym) :=
  [(171, .var 134), (172, .var 140), (173, .var 137), (170, .bin .add .W64 (.var 103) (.lit 1)), (174, .var 130),
    (107, .var 159), (108, .var 160), (109, .var 161)]

/-- The ghosts `uj0 → uj1` sets: the child (166), the parent (164). -/
abbrev σUj1 : List (Nat × Sym) := [(166, .load 6 0 8), (164, .var 100)]

/-- The ghosts `uj1 → uj0` sets: the next step (121), its edge (119). -/
abbrev σUj0' : List (Nat × Sym) :=
  [(121, .bin .add .W64 (.var 121) (.lit 1)),
    (119, .bin .add .W64 (.var 169) (.bin .mul .W64 (.bin .add .W64 (.var 121) (.lit 1)) (.lit 8)))]

/-- The next child after the remainder. -/
abbrev s150 : Sym := .bin .add .W64 (.bin .add .W64 (.var 121) (.lit 1)) (.var 150)

/-- The ghosts `uj1 → uk0` sets: the next four (150), their edges (124). -/
abbrev σUk0' : List (Nat × Sym) :=
  [(158, .var 122), (150, s150),
    (124, .bin .add .W64 (.bin .add .W64 (.var 152) (.bin .mul .W64 s150 (.lit 8))) (.lit 544))]

/-- The four edges. -/
abbrev s124h : Sym := .bin .add .W64 (.bin .add .W64 (.var 152) (.bin .mul .W64 (.var 150) (.lit 8))) (.lit 544)

/-- The ghosts `uk0 → uk 0` sets. -/
abbrev σUk00 : List (Nat × Sym) := [(166, .load 6 0 8), (124, s124h)]

/-- The ghosts `uk j → uk (j + 1)` set (`j < 2`). -/
abbrev σUkm (j : Nat) : List (Nat × Sym) := [(166, .load 6 (8 * (j + 1)) 8), (124, s124h)]

/-- The ghosts `uk 2 → uk4` sets. -/
abbrev σUk4 : List (Nat × Sym) := [(166, .load 6 24 8), (164, .var 100)]

/-- The ghosts `uk4 → uk0` sets: the next four (150), their edges (124). -/
abbrev σUk40 : List (Nat × Sym) :=
  [(150, .bin .add .W64 (.lit 4) (.var 150)),
    (124, .bin .add .W64 (.bin .add .W64 (.var 152) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 150)) (.lit 8)))
      (.lit 544))]

/-- Small sums as the code computes them. -/
theorem sum_arith : ∀ a < 16, ∀ b < 16,
    BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 b) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 a) =
      BitVec.ofNat 64 (b + 1 + a) ∧
    BinOp.apply .add .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 a) = BitVec.ofNat 64 (a + 4) ∧
    BinOp.apply .add .W64 (BitVec.ofNat 64 b) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (b + 1) := by
  decide +kernel

/-- **The u cut's alias**: the left half from its index word. -/
theorem al_u [Host] {k : Nat} {gB : Nat → BitVec 64} {D : MachineData} (h : gB 165 = off (gB 101) 536) :
    ∀ q ∈ u.aliases, q.1.eval (u.envAt k gB D) = (u.envAt k gB D).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [u, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  show gB 101 = gB 165 + BitVec.ofInt 64 (-536)
  rw [h, off, BitVec.add_assoc, show BitVec.ofNat 64 536 + BitVec.ofInt 64 (-536) = 0#64 by decide, BitVec.add_zero]

/-- **A cut's parent alias**: the parent (100) the parent word's region 7. -/
theorem al_par [Host] {k : Nat} {B : Cut2} (hB : B.aliases = [(.var 100, 7, 0)]) {gB : Nat → BitVec 64}
    {D : MachineData} (hb : (B.envAt k gB D).base 7 = gB 164) (h : gB 164 = gB 100) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k gB D) = (B.envAt k gB D).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hB] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  show gB 100 = _
  rw [hb, h, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The half's relinks' cut with a child and the parent word** (regions 6, 7): new. -/
theorem cp_fresh (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {B : Cut2} (hc : Std0 B = true)
    (hrs : B.rs = rs0 ++ [(166, 544), (164, 8)]) (hborn : 6 ∈ B.born ∧ 7 ∈ B.born) {J : Nat} {E : HFacts}
    {gB : Nat → BitVec 64} {d : MachineData} (hP : PSp rt S σ0 m0 f g tf tg true (CHLink J E) gB d)
    (hC : ∀ P j, E P j gB → gB 164 = gB 100 ∧ ∃ h : J < P.edges.length, gB 166 = P.edges[J].addr)
    (h17 : gB 17 = rspOf m0 - BitVec.ofNat 64 368) (h5 : gB 5 = reg m0 .rdi)
    (hgot : gB 18 = gotAddr "malloc" ∧ gB 19 = gotAddr "memcpy" ∧ gB 20 = gotAddr "free" ∧
      gB 21 = gotAddr "memmove") :
    Fresh2 m0 d (Out 368 (xs0 m0 tf) σ0 S m0) B gB 6 := by
  refine hlink_fresh hpre hS hP hc h17 h5 hgot fun P j hE hbo hsz hap => ⟨fun r hr b sz hb => ?_,
    fun r r2 hr hr2 hne b sz b2 sz2 hb hb2 => ?_⟩
  · obtain ⟨e164, hJ, e166⟩ := hC P j hE
    rcases reg_two hrs hr hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨hborn.1, by decide, _, List.mem_append_left _ (child_blk hJ), 0,
        by have := (Clone.size_le (P.edges[J]'hJ).edges).1; omega, e166.trans (BitVec.add_zero _).symm⟩
    · exact ⟨hborn.2, by decide, _, List.mem_append_right _ (List.mem_singleton_self _), 0, by omega,
        e164.trans (BitVec.add_zero _).symm⟩
  · obtain ⟨e164, hJ, e166⟩ := hC P j hE
    have hA := hap J hJ
    rcases reg_two hrs hr hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases reg_two hrs hr2 hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact absurd rfl hne
    · rw [e166, e164]; exact apart_symm hA
    · rw [e166, e164]; exact hA
    · exact absurd rfl hne

/-- **The unrolled loop's cut with its edges and a child** (regions 6, 7): new. -/
theorem ec_fresh (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {B : Cut2} (hc : Std0 B = true)
    (hrs : B.rs = rs0 ++ [(124, 32), (166, 544)]) (hborn : 6 ∈ B.born ∧ 7 ∈ B.born) {J m : Nat} {E : HFacts}
    {gB : Nat → BitVec 64} {d : MachineData} (hP : PSp rt S σ0 m0 f g tf tg true (CHLink J E) gB d)
    (hC : ∀ P j, E P j gB → P.edges.length ≤ 8 ∧ (gB 150).toNat + 4 ≤ P.edges.length ∧
      gB 124 = off P.addr (544 + 8 * (gB 150).toNat) ∧ m < 4 ∧
      ∃ h : (gB 150).toNat + m < P.edges.length, gB 166 = P.edges[(gB 150).toNat + m].addr)
    (h17 : gB 17 = rspOf m0 - BitVec.ofNat 64 368) (h5 : gB 5 = reg m0 .rdi)
    (hgot : gB 18 = gotAddr "malloc" ∧ gB 19 = gotAddr "memcpy" ∧ gB 20 = gotAddr "free" ∧
      gB 21 = gotAddr "memmove") :
    Fresh2 m0 d (Out 368 (xs0 m0 tf) σ0 S m0) B gB 6 := by
  refine hlink_fresh hpre hS hP hc h17 h5 hgot fun P j hE hbo hsz hap => ?_
  obtain ⟨h8, h4, e124, hm, hJ, e166⟩ := hC P j hE
  have hA : Apart (off P.addr (544 + 8 * (gB 150).toNat)) 32 (P.edges[(gB 150).toNat + m]'hJ).addr 544 :=
    edges_child_apart hbo hsz hJ (by omega) (by decide)
  refine ⟨fun r hr b sz hb => ?_, fun r r2 hr hr2 hne b sz b2 sz2 hb hb2 => ?_⟩
  · rcases reg_two hrs hr hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨hborn.1, by decide, _, List.mem_append_left _ (own_blk P), 544 + 8 * (gB 150).toNat, ?_, e124⟩
      rw [hsz]; omega
    · exact ⟨hborn.2, by decide, _, List.mem_append_left _ (child_blk hJ), 0,
        by have := (Clone.size_le (P.edges[(gB 150).toNat + m]'hJ).edges).1; omega,
        e166.trans (BitVec.add_zero _).symm⟩
  · rcases reg_two hrs hr hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases reg_two hrs hr2 hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact absurd rfl hne
    · rw [e124, e166]; exact hA
    · rw [e124, e166]; exact apart_symm hA
    · exact absurd rfl hne

/-- **Out of the half's relinks, one level up** (`u`), from a cut with the last child at region 6 and the parent's
parent word at region 7: the child relinked, the parent word nonzero. -/
theorem exit_u (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {A : Cut2} {J : Nat} {E : HFacts}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A
      (PSp rt S σ0 m0 f g tf tg true (CHLink J E)) g' st (rtRel σ0.own)) (hc : Std0 A = true)
    (r6 : (A.envAt k g' st.data).regions[6]? = some (g' 166, 544))
    (r7 : (A.envAt k g' st.data).regions[7]? = some (g' 164, 8))
    (hC : ∀ P j, E P j g' → g' 164 = g' 100 ∧ g' 152 = P.addr ∧ J + 1 = P.edges.length ∧
      ∃ h : J < P.edges.length, g' 166 = P.edges[J].addr)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g' st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + u.i)) {x : Sym} (hx : x.eval (A.envAt k g' st.data) = BitVec.ofNat 64 J)
    (hJ : J < 2 ^ 16) (hw : writesWithin Sy limX = true)
    (w0 : ∀ t < 8, findWrite 6 (0 + t) Sy.mem = some (.var 152, t))
    (w536 : ∀ t < 2, findWrite 6 (536 + t) Sy.mem = some (x, t))
    (hno7 : ∀ t < 8, findWrite 7 (0 + t) Sy.mem = none) (hnz : (Sym.load 7 0 8).eval (A.envAt k g' st.data) ≠ 0)
    (hok : edgeOk2 σUx A u 6 Sy limX = true)
    (hsplit : ∀ qq ∈ A.dirty ++ limX, (qq.1 = 6 ∧ qq.2.2 ≤ 544) ∨ qq ∈ dirty0 ++ frU)
    (hall : (dirty0 ++ frU).all (covered σUx [] A u) = true) {p : Pos} {x0 : Nat}
    (hloc : loc p g' = climbM p g' x0) (hr : rank p = 71) :
    ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) u (PU rt S σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
      μ .u g'' < μ p g' := by
  have hP := hA.p
  obtain ⟨P0, j0, hE0, -⟩ := hlink_node hpre hS hP
  have e164 := (hC P0 j0 hE0).1
  have hrel := hlink_leaf hpre hS hA hc hm (fr := frU) (by decide) r6 (fun P j hE => (hC P j hE).2.2.2) hw
    (fun P j hE => (hC P j hE).2.1) hx hJ w0 w536 (gN := g') (fun _ _ => rfl) (E' := E) fun P j hE _ => hE
  obtain ⟨hnw, hout⟩ := hlink_child hpre hS hP fun P j hE => ⟨J, (hC P j hE).2.2.2⟩
  set env := A.envAt k g' st.data with henv
  have hld : ∀ v, UsizeAt st'.data.dmem (g' 100) v → (Sym.load 7 0 8).eval env = BitVec.ofNat 64 v :=
    fun v hv => load_ro hm r7 (le_refl _) hno7 (by rw [e164]; exact hv)
  set gN := gOf σUx env with hgN
  have hg : ∀ x, x ∉ [100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 165] → gN x = g' x := fun x hx => by
    rw [hgN, gOf, sv_of_not_mem _ (by simp at hx ⊢; omega)]; rfl
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  obtain ⟨hPU, t103, hfr⟩ := hlink_up hpre hS hrel (fun P j hE => (hC P j hE).2.2.1)
    (fun x hx => hg x (by unfold UpG at hx; simp; omega)) hld hnz rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by show BinOp.apply .add .W64 (g' 100) (BitVec.ofNat 64 536) = _; rw [add_eq])
    ((hg 17 (by decide)).trans h17) ((hg 5 (by decide)).trans h5)
    ⟨(hg 18 (by decide)).trans h18, (hg 19 (by decide)).trans h19, (hg 20 (by decide)).trans h20,
      (hg 21 (by decide)).trans h21⟩
  refine ⟨gN, At2.nextOut hA hm hpc (B := u) (σ := σUx) (p := 6) (lim := limX) hok hfr
    (al_u (by show BinOp.apply .add .W64 (g' 100) (BitVec.ofNat 64 536) = off (g' 100) 536; rw [add_eq]))
    (fun q hq => by cases hq) (child_cov r6 hnw (fun q hq => hout q hq _) hsplit hall fun _ h => h) hPU,
    mu_lvl (x := x0) (y := 0) rfl t103 (by rw [hr]; rfl) rfl hloc (by simp only [QB]; omega)⟩

/-- **Out of the half's relinks at the root** (`rp0`), from a cut with the last child at region 6 and the parent's
parent word at region 7: the child relinked, the parent word zero. -/
theorem exit_rp (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {A : Cut2} {J : Nat} {E : HFacts}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A
      (PSp rt S σ0 m0 f g tf tg true (CHLink J E)) g' st (rtRel σ0.own)) (hc : Std0 A = true)
    (r6 : (A.envAt k g' st.data).regions[6]? = some (g' 166, 544))
    (r7 : (A.envAt k g' st.data).regions[7]? = some (g' 164, 8))
    (hC : ∀ P j, E P j g' → g' 164 = g' 100 ∧ g' 152 = P.addr ∧ J + 1 = P.edges.length ∧
      ∃ h : J < P.edges.length, g' 166 = P.edges[J].addr)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g' st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + rp0.i)) {x : Sym} (hx : x.eval (A.envAt k g' st.data) = BitVec.ofNat 64 J)
    (hJ : J < 2 ^ 16) (hw : writesWithin Sy limX = true)
    (w0 : ∀ t < 8, findWrite 6 (0 + t) Sy.mem = some (.var 152, t))
    (w536 : ∀ t < 2, findWrite 6 (536 + t) Sy.mem = some (x, t))
    (hno7 : ∀ t < 8, findWrite 7 (0 + t) Sy.mem = none) (hz : (Sym.load 7 0 8).eval (A.envAt k g' st.data) = 0)
    (hok : edgeOk2 σRx A rp0 6 Sy limX = true)
    (hsplit : ∀ qq ∈ A.dirty ++ limX, (qq.1 = 6 ∧ qq.2.2 ≤ 544) ∨ qq ∈ dirty0 ++ frU)
    (hall : (dirty0 ++ frU).all (covered σRx [] A rp0) = true) {p : Pos} (hr : rank p = 71) :
    ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) rp0 (PR rt S σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
      μ (.rp 0) g'' < μ p g' := by
  have hP := hA.p
  obtain ⟨P0, j0, hE0, -⟩ := hlink_node hpre hS hP
  have e164 := (hC P0 j0 hE0).1
  have hrel := hlink_leaf hpre hS hA hc hm (fr := frU) (by decide) r6 (fun P j hE => (hC P j hE).2.2.2) hw
    (fun P j hE => (hC P j hE).2.1) hx hJ w0 w536 (gN := g') (fun _ _ => rfl) (E' := E) fun P j hE _ => hE
  obtain ⟨hnw, hout⟩ := hlink_child hpre hS hP fun P j hE => ⟨J, (hC P j hE).2.2.2⟩
  set env := A.envAt k g' st.data with henv
  have hld : ∀ v, UsizeAt st'.data.dmem (g' 100) v → (Sym.load 7 0 8).eval env = BitVec.ofNat 64 v :=
    fun v hv => load_ro hm r7 (le_refl _) hno7 (by rw [e164]; exact hv)
  set gN := gOf σRx env with hgN
  have hg : ∀ x, x ∉ [171, 172, 173, 170, 174, 107, 108, 109] → gN x = g' x := fun x hx => by
    rw [hgN, gOf, sv_of_not_mem _ (by simp at hx ⊢; omega)]; rfl
  have hPR := hlink_root hpre hS hrel (fun P j hE => (hC P j hE).2.2.1)
    (fun x hx => hg x (by unfold UpG at hx; simp; omega)) hld hz rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨gN, At2.nextOut hA hm hpc (B := rp0) (σ := σRx) (p := 6) (lim := limX) hok (fresh2_none (Nat.le_of_eq rfl))
    (fun q hq => by cases hq) (fun q hq => by cases hq)
    (child_cov r6 hnw (fun q hq => hout q hq _) hsplit hall fun _ h => h) hPR,
    mu_rank rfl (by simp [Pos.Ok]) (by rw [hr]; decide)⟩

/-- The middle key's capacity is not `2^64 - 1`: the exit to `v` is impossible. -/
theorem no_v (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {J : Nat} {E : HFacts} {d : MachineData}
    (hP : PSp rt S σ0 m0 f g tf tg true (CHLink J E) g' d)
    (h : CmpOp.apply .eq .W64 (g' 137) (BitVec.ofNat 64 18446744073709551615) = true) : False := by
  have hc := chlink_cap hpre hS hP
  rw [eq64, beq_iff_eq] at h
  rw [h] at hc
  exact absurd hc (by decide)

end

/-! ## The remainder's relinks -/

/-- A negated test's value. -/
theorem not_cond [Kraken.Labels] {env : Env} {c : SBool} {v : Bool} (h : (SBool.not c).eval env = v) :
    c.eval env = !v := by
  rw [← h]; show c.eval env = !!(c.eval env); simp

/-- Small numbers' tests and words. -/
theorem loop_arith : ∀ a < 16,
    CmpOp.apply .ult .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 3) = decide (a < 3) ∧
    UnOp.apply .trunc .W16 (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := by
  decide +kernel

/-- The unrolled loop's test on its next four, for small numbers. -/
theorem four_arith : ∀ a < 16, ∀ e < 16,
    CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 a)) (BitVec.ofNat 64 e) =
      decide (4 + a = e) := by
  decide +kernel

/-- The remainder's facts with other ghosts that agree on them. -/
theorem ejd_congr {P : Node} {j : Nat} {g' g'' : Nat → BitVec 64} (h : EJd P j g')
    (hg : ∀ x ∈ [152, 125, 150, 169, 121, 122, 157], g'' x = g' x) : EJd P j g'' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hg
  obtain ⟨e152, e125, e150, e169, e121, e122, e157⟩ := hg
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8, h9⟩ := h
  exact ⟨⟨e152.trans h1, e125.trans h2, h3, h4⟩, by rw [e150]; exact h5, e169.trans h6, by rw [e121, e122]; exact h7,
    by rw [e122]; exact h8, by rw [e157]; exact h9⟩

/-- The unrolled loop's facts with other ghosts that agree on them. -/
theorem eqd_congr {P : Node} {j : Nat} {g' g'' : Nat → BitVec 64} (h : EQd P j g')
    (hg : ∀ x ∈ [152, 125, 150, 124], g'' x = g' x) : EQd P j g'' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hg
  obtain ⟨e152, e125, e150, e124⟩ := hg
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := h
  exact ⟨⟨e152.trans h1, e125.trans h2, h3, h4⟩, by rw [e150]; exact h5, by rw [e150]; exact h6,
    by rw [e124, e150]; exact h7⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **`uj0`'s region, new**: the remainder's edge in the half's block. -/
theorem uj0_fresh (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {J : Nat} {gB : Nat → BitVec 64}
    {d : MachineData} (hP : PSp rt S σ0 m0 f g tf tg true (CHLink J EJ0) gB d)
    (h17 : gB 17 = rspOf m0 - BitVec.ofNat 64 368) (h5 : gB 5 = reg m0 .rdi)
    (hgot : gB 18 = gotAddr "malloc" ∧ gB 19 = gotAddr "memcpy" ∧ gB 20 = gotAddr "free" ∧
      gB 21 = gotAddr "memmove") :
    Fresh2 m0 d (Out 368 (xs0 m0 tf) σ0 S m0) uj0 gB 6 :=
  hlink_fresh hpre hS hP (by decide +kernel) h17 h5 hgot fun P j hE hbo hsz _ =>
    ⟨fun r hr b sz hb => by
      obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := uj0) (x := 119) (n0 := 8) rfl hr hb
      obtain ⟨⟨⟨-, -, hj2, hP8⟩, e150, e169, e121, e122, -⟩, e119⟩ := hE
      have := Nat.mod_lt (P.edges.length - 1 - j) (show 4 > 0 by decide)
      refine ⟨by decide, by decide, _, List.mem_append_left _ (own_blk P), 552 + 8 * j + 8 * (gB 121).toNat,
        by rw [hsz]; omega, ?_⟩
      rw [e119, e169, off_add],
    fun r r2 hr hr2 hne b sz b2 sz2 hb hb2 => by
      obtain ⟨rfl, -, -⟩ := reg_one (B := uj0) (x := 119) (n0 := 8) rfl hr hb
      obtain ⟨rfl, -, -⟩ := reg_one (B := uj0) (x := 119) (n0 := 8) rfl hr2 hb2
      exact absurd rfl hne⟩

/-- **`uk0`'s region, new**: the four edges in the half's block. -/
theorem uk0_fresh (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {J : Nat} {gB : Nat → BitVec 64}
    {d : MachineData} (hP : PSp rt S σ0 m0 f g tf tg true (CHLink J EQd) gB d)
    (h17 : gB 17 = rspOf m0 - BitVec.ofNat 64 368) (h5 : gB 5 = reg m0 .rdi)
    (hgot : gB 18 = gotAddr "malloc" ∧ gB 19 = gotAddr "memcpy" ∧ gB 20 = gotAddr "free" ∧
      gB 21 = gotAddr "memmove") :
    Fresh2 m0 d (Out 368 (xs0 m0 tf) σ0 S m0) uk0 gB 6 :=
  hlink_fresh hpre hS hP (by decide +kernel) h17 h5 hgot fun P j hE hbo hsz _ =>
    ⟨fun r hr b sz hb => by
      obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := uk0) (x := 124) (n0 := 32) rfl hr hb
      obtain ⟨⟨-, -, -, hP8⟩, h4, -, e124⟩ := hE
      exact ⟨by decide, by decide, _, List.mem_append_left _ (own_blk P), 544 + 8 * (gB 150).toNat,
        by rw [hsz]; omega, e124⟩,
    fun r r2 hr hr2 hne b sz b2 sz2 hb hb2 => by
      obtain ⟨rfl, -, -⟩ := reg_one (B := uk0) (x := 124) (n0 := 32) rfl hr hb
      obtain ⟨rfl, -, -⟩ := reg_one (B := uk0) (x := 124) (n0 := 32) rfl hr2 hb2
      exact absurd rfl hne⟩

end

sym_walk wUj0 := run code jt cuts uj0.i uj0.S
sym_walk wUj1 := run code jt cuts uj1.i uj1.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The remainder's edge loaded** (`uj0`): its child (166), on to its relink (`uj1`). -/
theorem uj0_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uj0
      (PSp rt S σ0 m0 f g tf tg true (CHLink ((g' 150).toNat + (g' 121).toNat) EJ0)) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uj1
        (PSp rt S σ0 m0 f g tf tg true (CHLink ((g'' 150).toNat + (g'' 121).toNat) EJ1)) g'' st' (rtRel σ0.own) ∧
        μ .uj1 g'' < μ .uj0 g') st := by
  have hc : Std0 uj0 = true := by decide +kernel
  have hP := hA.p
  set J := (g' 150).toNat + (g' 121).toNat with hJ
  set env := uj0.envAt k g' st.data with henv
  have r6 : env.regions[6]? = some (g' 119, 8) := rfl
  have hld : ∀ P j, EJ0 P j g' →
      (∀ k (hk : k < P.edges.length), UsizeAt st.data.dmem (off P.addr (544 + 8 * k)) P.edges[k].addr.toNat) →
      ∃ h : J < P.edges.length, env.load 6 0 8 = P.edges[J].addr := by
    intro P j hE he
    obtain ⟨⟨⟨-, -, hj2, hP8⟩, e150, e169, e121, e122, -⟩, e119⟩ := hE
    have := Nat.mod_lt (P.edges.length - 1 - j) (show 4 > 0 by decide)
    have hJl : J < P.edges.length := by omega
    refine ⟨hJl, ?_⟩
    have hu : UsizeAt env.mem0 (env.base 6 + BitVec.ofNat 64 0) P.edges[J].addr.toNat := by
      rw [base_of r6, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, e119, e169, off_add,
        show 552 + 8 * j + 8 * (g' 121).toNat = 544 + 8 * J by omega]
      exact he J hJl
    rw [load_usize hu, ← bv_nat]
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUj0 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf σUj1 env, ?_,
    mu_clx (x := 2 * upC (g' 121) + 1) (y := 2 * upC (g' 121)) rfl rfl rfl rfl rfl rfl (by omega)⟩, trivial⟩
  have hmem := mem_same hm hA.wf (by decide +kernel)
  set gN := gOf σUj1 env with hgN
  have hg : ∀ x, x ≠ 166 → x ≠ 164 → gN x = g' x := fun x h1 h2 => by
    rw [hgN, gOf, sv_of_not_mem _ (by simp; omega)]; rfl
  have hPn : PSp rt S σ0 m0 f g tf tg true (CHLink ((gN 150).toNat + (gN 121).toNat) EJ1) gN st'.data := by
    rw [hg 150 (by decide) (by decide), hg 121 (by decide) (by decide)]
    refine hlink_same hpre hS hP (fun x hx => hg x (by unfold BaseG SpG UpG at hx; omega)
      (by unfold BaseG SpG UpG at hx; omega)) (fun P j hE he => ?_) hmem (df_leaf hm)
    obtain ⟨hJl, hl⟩ := hld P j hE he
    refine ⟨ejd_congr hE.1 fun x hx => by simp at hx; exact hg x (by omega) (by omega),
      (hg 100 (by decide) (by decide)).symm, ?_⟩
    rw [hg 150 (by decide) (by decide), hg 121 (by decide) (by decide)]
    exact ⟨hJl, hl⟩
  refine next_as hA hm hpc (B := uj1) (σ := σUj1) (p := 6) (lim := []) (by decide +kernel) (by decide +kernel)
    ?_ (al_par rfl (base_of rfl) rfl)
    (fun q hq => alignB_bd hpre hS (c := uj1) (by decide +kernel) ((hg 17 (by decide) (by decide)).trans h17) q hq)
    hPn
  refine cp_fresh hpre hS (by decide +kernel) rfl (by decide) hPn (fun P j hE => ⟨hE.2.1, hE.2.2⟩)
    ((hg 17 (by decide) (by decide)).trans h17) ((hg 5 (by decide) (by decide)).trans h5)
    ⟨(hg 18 (by decide) (by decide)).trans h18, (hg 19 (by decide) (by decide)).trans h19,
      (hg 20 (by decide) (by decide)).trans h20, (hg 21 (by decide) (by decide)).trans h21⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The remainder's child relinked** (`uj1`): on to the next (`uj0`), to the unrolled loop (`uk0`), or, the last
relinked, one level up (`u`) or to the new root (`rp0`). -/
theorem uj1_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uj1
      (PSp rt S σ0 m0 f g tf tg true (CHLink ((g' 150).toNat + (g' 121).toNat) EJ1)) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uj0
        (PSp rt S σ0 m0 f g tf tg true (CHLink ((g'' 150).toNat + (g'' 121).toNat) EJ0)) g'' st' (rtRel σ0.own) ∧
        μ .uj0 g'' < μ .uj1 g') ∨
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) u (PU rt S σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .u g'' < μ .uj1 g') ∨
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) rp0 (PR rt S σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ (.rp 0) g'' < μ .uj1 g') ∨
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uk0
        (PSp rt S σ0 m0 f g tf tg true (CHLink (g'' 150).toNat EQd)) g'' st' (rtRel σ0.own) ∧
            μ .uk0 g'' < μ .uj1 g')) st := by
  have hc : Std0 uj1 = true := by decide +kernel
  have hP := hA.p
  set J := (g' 150).toNat + (g' 121).toNat with hJ
  obtain ⟨P0, j0, ⟨⟨⟨-, -, hj2, hP8⟩, e150, -, e121, e122, e157⟩, -⟩, -⟩ := hlink_node hpre hS hP
  have hm4 := Nat.mod_lt (P0.edges.length - 1 - j0) (show 4 > 0 by decide)
  set a := (g' 150).toNat with ha
  set b := (g' 121).toNat with hb
  set c := (g' 122).toNat with hcc
  set n := (g' 157).toNat with hn
  have z150 : g' 150 = BitVec.ofNat 64 a := bv_nat _
  have z121 : g' 121 = BitVec.ofNat 64 b := bv_nat _
  have z122 : g' 122 = BitVec.ofNat 64 c := bv_nat _
  have z157 : g' 157 = BitVec.ofNat 64 n := bv_nat _
  obtain ⟨hceq, hidx⟩ := rem_arith a (by omega) b (by omega) c (by omega)
  obtain ⟨s1, -, s3⟩ := sum_arith a (by omega) b (by omega)
  obtain ⟨u3, -⟩ := loop_arith n (by omega)
  set env := uj1.envAt k g' st.data with henv
  have r6 : env.regions[6]? = some (g' 166, 544) := rfl
  have r7 : env.regions[7]? = some (g' 164, 8) := rfl
  have hx : (Sym.un .trunc .W16 (.un .trunc .W32 (.bin .add .W64 (.var 150) (.var 121)))).eval env =
      BitVec.ofNat 64 J := by
    show UnOp.apply .trunc .W16 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (g' 150) (g' 121))) = _
    rw [z150, z121, hidx]
  have hC6 : ∀ P j, EJ1 P j g' → ∃ h : J < P.edges.length, g' 166 = P.edges[J].addr := fun P j hE => hE.2.2
  have h152 : ∀ P j, EJ1 P j g' → g' 152 = P.addr := fun P j hE => hE.1.1.1
  have hcond122 : ∀ (v : Bool), (SBool.not (.cmp .eq .W64 (.var 122)
      (.bin .add .W64 (.var 121) (.lit 1)))).eval env = v → (c = b + 1 ↔ v = false) := by
    intro v h
    have h' : (!CmpOp.apply .eq .W64 (g' 122) (BinOp.apply .add .W64 (g' 121) (BitVec.ofNat 64 1))) = v := h
    rw [z122, z121, hceq] at h'
    cases v <;> simp at h' ⊢ <;> omega
  -- the exits' last child: `J + 1` the half's children
  have hlast : c = b + 1 → n < 3 → ∀ P j, EJ1 P j g' → g' 164 = g' 100 ∧ g' 152 = P.addr ∧
      J + 1 = P.edges.length ∧ ∃ h : J < P.edges.length, g' 166 = P.edges[J].addr := by
    intro h1 h2 P j hE
    obtain ⟨⟨⟨e152', -, hj2', hP8'⟩, e150', -, e121', e122', e157'⟩, e164, hch⟩ := hE
    have := Nat.mod_lt (P.edges.length - 1 - j) (show 4 > 0 by decide)
    refine ⟨e164, e152', ?_, hch⟩
    rw [Nat.mod_eq_of_lt (by omega)] at e122'
    omega
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  have hsplit : ∀ qq ∈ uj1.dirty ++ limX, (qq.1 = 6 ∧ qq.2.2 ≤ 544) ∨ qq ∈ dirty0 ++ frU := by decide +kernel
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUj1 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨_, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- the next step
    have hne : c ≠ b + 1 := fun h => by simpa using (hcond122 true hcd.1).mp h
    set gN := gOf σUj0' env with hgN
    have hg : ∀ x, x ≠ 121 → x ≠ 119 → gN x = g' x := fun x h1 h2 => by
      rw [hgN, gOf, sv_of_not_mem _ (by simp; omega)]; rfl
    have q121 : gN 121 = BitVec.ofNat 64 (b + 1) := by
      show BinOp.apply .add .W64 (g' 121) (BitVec.ofNat 64 1) = _; rw [z121, s3]
    have t121 : (gN 121).toNat = b + 1 := by rw [q121, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have q119 : gN 119 = off (gN 169) (8 * (gN 121).toNat) := by
      show BinOp.apply .add .W64 (g' 169) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g' 121) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 8)) = _
      rw [z121, s3, add_eq, mul_eq, t121, hg 169 (by decide) (by decide), off, ← BitVec.ofNat_mul, Nat.mul_comm]
    have hPn := hlink_leaf hpre hS hA hc hm (fr := []) (by decide) r6 hC6 (by decide +kernel) h152 hx (by omega)
      (by decide +kernel) (by decide +kernel) (gN := gN) (E' := EJ0)
      (fun x hx => hg x (by unfold BaseG SpG UpG at hx; omega) (by unfold BaseG SpG UpG at hx; omega))
      fun P j hE _ => ⟨by
        obtain ⟨⟨⟨e152', e125', hj2', hP8'⟩, e150', e169', e121', e122', e157'⟩, -, -⟩ := hE
        refine ⟨⟨(hg 152 (by decide) (by decide)).trans e152', (hg 125 (by decide) (by decide)).trans e125', hj2',
          hP8'⟩, by rw [hg 150 (by decide) (by decide)]; exact e150', (hg 169 (by decide) (by decide)).trans e169',
          by rw [t121, hg 122 (by decide) (by decide)]; omega, by rw [hg 122 (by decide) (by decide)]; exact e122',
          by rw [hg 157 (by decide) (by decide)]; exact e157'⟩, q119⟩
    rw [show J + 1 = (gN 150).toNat + (gN 121).toNat by rw [t121, hg 150 (by decide) (by decide)]; omega] at hPn
    obtain ⟨hnw, hout⟩ := hlink_child hpre hS hP fun P j hE => ⟨J, hC6 P j hE⟩
    refine .done _ (.inl ⟨gN, At2.nextOut hA hm hpc (B := uj0) (σ := σUj0') (p := 6)
      (lim := [(6, 536, 538), (6, 0, 8)]) (by decide +kernel)
      (uj0_fresh hpre hS hPn ((hg 17 (by decide) (by decide)).trans h17) ((hg 5 (by decide) (by decide)).trans h5)
        ⟨(hg 18 (by decide) (by decide)).trans h18, (hg 19 (by decide) (by decide)).trans h19,
          (hg 20 (by decide) (by decide)).trans h20, (hg 21 (by decide) (by decide)).trans h21⟩) ?_
      (fun q hq => alignB_bd hpre hS (c := uj0) (by decide +kernel) ((hg 17 (by decide) (by decide)).trans h17) q hq)
      (child_cov r6 hnw (fun q hq => hout q hq _) (l := dirty0) (by decide +kernel) (by decide +kernel)
        fun _ h => h) hPn,
      mu_clx (x := 2 * upC (g' 121)) (y := 2 * upC (gN 121) + 1) rfl rfl rfl rfl rfl rfl (by
        simp only [upC]; rw [t121]; have := (g' 121).isLt; omega)⟩)
    intro q hq
    simp only [uj0, mkA, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    show BinOp.apply .add .W64 (gN 169) (BinOp.apply .mul .W64 (gN 121) (BitVec.ofNat 64 8)) =
      gN 119 + BitVec.ofInt 64 0
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  · -- the middle key's capacity `2^64 - 1`: impossible
    exact (no_v hpre hS hP hcd.1).elim
  · -- the last relinked, one level up
    have h1 : c = b + 1 := (hcond122 false hcd.2.2.2.1).mpr rfl
    have h2 : n < 3 := by
      have h : CmpOp.apply .ult .W32 (g' 157) (BitVec.ofNat 64 3) = true := hcd.2.2.1
      rw [z157, u3] at h; simpa using h
    have hnz : (Sym.load 7 0 8).eval env ≠ 0 := fun h0 => by
      have := (zero_test (.load 7 0 8) (not_cond hcd.1)).mpr h0; cases this
    obtain ⟨gN, hU, hμ⟩ := exit_u hpre hS hA hc r6 r7 (hlast h1 h2) hm hpc hx (by omega) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hnz (by decide +kernel) hsplit
      (by decide +kernel) (p := .uj1) (x0 := 2 * upC (g' 121)) rfl rfl
    exact .done _ (.inr (.inl ⟨gN, hU, hμ⟩))
  · -- the last relinked, the root
    have h1 : c = b + 1 := (hcond122 false hcd.2.2.2.1).mpr rfl
    have h2 : n < 3 := by
      have h : CmpOp.apply .ult .W32 (g' 157) (BitVec.ofNat 64 3) = true := hcd.2.2.1
      rw [z157, u3] at h; simpa using h
    have hz : (Sym.load 7 0 8).eval env = 0 := (zero_test (.load 7 0 8) (not_cond hcd.1)).mp rfl
    obtain ⟨gN, hR, hμ⟩ := exit_rp hpre hS hA hc r6 r7 (hlast h1 h2) hm hpc hx (by omega) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hz (by decide +kernel) hsplit
      (by decide +kernel) (p := .uj1) rfl
    exact .done _ (.inr (.inr (.inl ⟨gN, hR, hμ⟩)))
  · -- on to the unrolled loop
    have h1 : c = b + 1 := (hcond122 false hcd.2.1).mpr rfl
    have h2 : 3 ≤ n := by
      have h : CmpOp.apply .ult .W32 (g' 157) (BitVec.ofNat 64 3) = false := hcd.1
      rw [z157, u3] at h; simpa using h
    set gN := gOf σUk0' env with hgN
    have hg : ∀ x, x ≠ 158 → x ≠ 150 → x ≠ 124 → gN x = g' x := fun x h1 h2 h3 => by
      rw [hgN, gOf, sv_of_not_mem _ (by simp; omega)]; rfl
    have q150 : gN 150 = BitVec.ofNat 64 (b + 1 + a) := by
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g' 121) (BitVec.ofNat 64 1)) (g' 150) = _
      rw [z121, z150, s1]
    have t150 : (gN 150).toNat = b + 1 + a := by rw [q150, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have q124' : gN 124 = BinOp.apply .add .W64 (BinOp.apply .add .W64 (gN 152) (BinOp.apply .mul .W64 (gN 150)
        (BitVec.ofNat 64 8))) (BitVec.ofNat 64 544) := by
      rw [hg 152 (by decide) (by decide) (by decide)]; rfl
    have hPn := hlink_leaf hpre hS hA hc hm (fr := []) (by decide) r6 hC6 (by decide +kernel) h152 hx (by omega)
      (by decide +kernel) (by decide +kernel) (gN := gN) (E' := EQd)
      (fun x hx => hg x (by unfold BaseG SpG UpG at hx; omega) (by unfold BaseG SpG UpG at hx; omega)
        (by unfold BaseG SpG UpG at hx; omega))
      fun P j hE _ => by
        obtain ⟨⟨⟨e152', e125', hj2', hP8'⟩, e150', -, e121', e122', e157'⟩, -, -⟩ := hE
        have := Nat.mod_lt (P.edges.length - 1 - j) (show 4 > 0 by decide)
        have hdm := Nat.div_add_mod (P.edges.length - 1 - j) 4
        refine ⟨⟨(hg 152 (by decide) (by decide) (by decide)).trans e152',
          (hg 125 (by decide) (by decide) (by decide)).trans e125', hj2', hP8'⟩, by rw [t150]; omega,
          by rw [t150]; omega, ?_⟩
        rw [q124', t150, q150, hg 152 (by decide) (by decide) (by decide), e152', edge_off]
    rw [show J + 1 = (gN 150).toNat by rw [t150]; omega] at hPn
    obtain ⟨hnw, hout⟩ := hlink_child hpre hS hP fun P j hE => ⟨J, hC6 P j hE⟩
    refine .done _ (.inr (.inr (.inr ⟨gN, At2.nextOut hA hm hpc (B := uk0) (σ := σUk0') (p := 6)
      (lim := [(6, 536, 538), (6, 0, 8)]) (by decide +kernel)
      (uk0_fresh hpre hS hPn ((hg 17 (by decide) (by decide) (by decide)).trans h17)
        ((hg 5 (by decide) (by decide) (by decide)).trans h5)
        ⟨(hg 18 (by decide) (by decide) (by decide)).trans h18, (hg 19 (by decide) (by decide) (by decide)).trans h19,
          (hg 20 (by decide) (by decide) (by decide)).trans h20, (hg 21 (by decide) (by decide) (by decide)).trans h21⟩)
      ?_ (fun q hq => alignB_bd hpre hS (c := uk0) (by decide +kernel)
        ((hg 17 (by decide) (by decide) (by decide)).trans h17) q hq)
      (child_cov r6 hnw (fun q hq => hout q hq _) (l := dirty0) (by decide +kernel) (by decide +kernel)
        fun _ h => h) hPn,
      mu_cl (x := 2 * upC (g' 121)) (y := 5 * upC (gN 150) + 4) rfl rfl rfl rfl rfl (by decide)
        (upC_lt _ _ _ (by decide) (by decide))⟩)))
    intro q hq
    simp only [uk0, mkA, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact al_e544 q124'

end

/-! ## The unrolled relinks -/

/-- The unrolled loop's edges as the code computes them. -/
theorem eqd_edges {P : Node} {j : Nat} {gB : Nat → BitVec 64} (h : EQd P j gB) :
    gB 124 = BinOp.apply .add .W64 (BinOp.apply .add .W64 (gB 152) (BinOp.apply .mul .W64 (gB 150)
      (BitVec.ofNat 64 8))) (BitVec.ofNat 64 544) := by
  conv_rhs => rw [bv_nat (gB 150)]
  rw [h.2.2.2, h.1.1, edge_off]

/-- **The unrolled loop's child `150 + m` loaded**: from the four edges (region 6 at 124). -/
theorem eq_load [Kraken.Labels] {env : Env} {P : Node} {j m : Nat} (hm : m < 4) {d : DataMem}
    (hb : env.regions[6]? = some (env.vars 124, 32)) (hmem : env.mem0 = d) (hE : EQd P j env.vars)
    (he : ∀ k (hk : k < P.edges.length), UsizeAt d (off P.addr (544 + 8 * k)) P.edges[k].addr.toNat) :
    ∃ h : (env.vars 150).toNat + m < P.edges.length,
      env.load 6 (8 * m) 8 = P.edges[(env.vars 150).toNat + m].addr := by
  obtain ⟨-, h4, -, e124⟩ := hE
  have hl : (env.vars 150).toNat + m < P.edges.length := by omega
  refine ⟨hl, ?_⟩
  have hu : UsizeAt env.mem0 (env.base 6 + BitVec.ofNat 64 (8 * m)) P.edges[(env.vars 150).toNat + m].addr.toNat := by
    rw [base_of hb, hmem]
    show UsizeAt d (off (env.vars 124) (8 * m)) _
    rw [e124, off_add, show 544 + 8 * (env.vars 150).toNat + 8 * m = 544 + 8 * ((env.vars 150).toNat + m) by ring]
    exact he _ hl
  rw [load_usize hu, ← bv_nat]

sym_walk wUk0 := run code jt cuts uk0.i uk0.S
sym_walk wUk00 := run code jt cuts (uk 0).i (uk 0).S
sym_walk wUk1 := run code jt cuts (uk 1).i (uk 1).S
sym_walk wUk2 := run code jt cuts (uk 2).i (uk 2).S
sym_walk wUk4 := run code jt cuts uk4.i uk4.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The four edges loaded** (`uk0`): child 150 (166), on to its relink (`uk 0`). -/
theorem uk0_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uk0
      (PSp rt S σ0 m0 f g tf tg true (CHLink (g' 150).toNat EQd)) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (uk 0)
        (PSp rt S σ0 m0 f g tf tg true (CHLink ((g'' 150).toNat + 0) (EQm 0))) g'' st' (rtRel σ0.own) ∧
        μ (.uk 0) g'' < μ .uk0 g') st := by
  have hc : Std0 uk0 = true := by decide +kernel
  have hP := hA.p
  set env := uk0.envAt k g' st.data with henv
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUk0 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf σUk00 env, ?_,
    mu_clx (x := 5 * upC (g' 150) + 4) (y := 5 * upC (g' 150) + (3 - 0)) rfl rfl rfl rfl rfl rfl (by omega)⟩, trivial⟩
  have hmem := mem_same hm hA.wf (by decide +kernel)
  set gN := gOf σUk00 env with hgN
  have hg : ∀ x, x ≠ 166 → x ≠ 124 → gN x = g' x := fun x h1 h2 => by
    rw [hgN, gOf, sv_of_not_mem _ (by simp; omega)]; rfl
  have q124 : gN 124 = BinOp.apply .add .W64 (BinOp.apply .add .W64 (gN 152) (BinOp.apply .mul .W64 (gN 150)
      (BitVec.ofNat 64 8))) (BitVec.ofNat 64 544) := by
    rw [hg 152 (by decide) (by decide), hg 150 (by decide) (by decide)]; rfl
  have hPn : PSp rt S σ0 m0 f g tf tg true (CHLink ((gN 150).toNat + 0) (EQm 0)) gN st'.data := by
    rw [hg 150 (by decide) (by decide), Nat.add_zero]
    refine hlink_same hpre hS hP (fun x hx => hg x (by unfold BaseG SpG UpG at hx; omega)
      (by unfold BaseG SpG UpG at hx; omega)) (fun P j hE he => ?_) hmem (df_leaf hm)
    have e124 : gN 124 = g' 124 := by rw [q124, hg 152 (by decide) (by decide), hg 150 (by decide) (by decide),
      eqd_edges hE]
    obtain ⟨hl, hld⟩ := eq_load (env := env) (m := 0) (by decide) rfl rfl hE he
    refine ⟨eqd_congr hE fun x hx => ?_, fun h => absurd h (by decide), ?_⟩
    · simp at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hg _ (by decide) (by decide)
      · exact hg _ (by decide) (by decide)
      · exact hg _ (by decide) (by decide)
      · exact e124
    · rw [hg 150 (by decide) (by decide)]
      exact ⟨hl, hld⟩
  refine next_as hA hm hpc (B := uk 0) (σ := σUk00) (p := 6) (lim := []) (by decide +kernel) (by decide +kernel)
    ?_ (fun q hq => ?_)
    (fun q hq => alignB_bd hpre hS (c := uk 0) (by decide +kernel) ((hg 17 (by decide) (by decide)).trans h17) q hq)
    hPn
  · refine ec_fresh hpre hS (by decide +kernel) rfl (by decide) hPn (m := 0) (fun P j hE => ⟨hE.1.1.2.2.2,
      hE.1.2.1, hE.1.2.2.2, by decide, hE.2.2⟩) ((hg 17 (by decide) (by decide)).trans h17)
      ((hg 5 (by decide) (by decide)).trans h5)
      ⟨(hg 18 (by decide) (by decide)).trans h18, (hg 19 (by decide) (by decide)).trans h19,
        (hg 20 (by decide) (by decide)).trans h20, (hg 21 (by decide) (by decide)).trans h21⟩
  · simp only [uk, mkA, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact al_e544 q124

/-- **Child `150 + m` relinked and the next loaded** (`uk m`, `m < 3`): on to `uk (m + 1)` or `uk4`. -/
theorem uk_mid (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {m : Nat}
    (hm3 : m < 3) {B : Cut2} {σ : List (Nat × Sym)} {Sy : SState} {x : Sym}
    (hw : run code jt cuts (uk m).i (uk m).S = some [⟨[], Sy, .at B.i⟩])
    (hok : edgeOk2 σ (uk m) B 6 Sy [(7, 536, 538), (7, 0, 8)] = true)
    (hall : (dirty0 : List (Nat × Nat × Nat)).all (covered σ [] (uk m) B) = true)
    (hsplit : ∀ qq ∈ (uk m).dirty ++ [(7, 536, 538), (7, 0, 8)], (qq.1 = 7 ∧ qq.2.2 ≤ 544) ∨ qq ∈ dirty0)
    (hww : writesWithin Sy ([] ++ [(7, 536, 538), (7, 0, 8)]) = true)
    (w0 : ∀ t < 8, findWrite 7 (0 + t) Sy.mem = some (.var 152, t))
    (w536 : ∀ t < 2, findWrite 7 (536 + t) Sy.mem = some (x, t))
    (hx : ∀ (e : Env) (a : Nat), a < 16 → e.vars 150 = BitVec.ofNat 64 a → x.eval e = BitVec.ofNat 64 (a + m))
    (h166 : σ.lookup 166 = some (.load 6 (8 * (m + 1)) 8))
    (hσ : ∀ i, i ≠ 124 → i ≠ 166 → i ≠ 164 → σ.lookup i = none)
    (h124 : σ.lookup 124 = none ∨ σ.lookup 124 = some s124h)
    (h164 : (m + 1 = 3 → σ.lookup 164 = some (.var 100)) ∧ (m + 1 ≠ 3 → σ.lookup 164 = none))
    (hcB : Std0 B = true) (hbd : B.bounds = alignB)
    (hal : ∀ (gB : Nat → BitVec 64) (D : MachineData), gB 124 = BinOp.apply .add .W64 (BinOp.apply .add .W64
      (gB 152) (BinOp.apply .mul .W64 (gB 150) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 544) →
      (m + 1 = 3 → gB 164 = gB 100) → ∀ q ∈ B.aliases,
        q.1.eval (B.envAt k gB D) = (B.envAt k gB D).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hfr : ∀ (gB : Nat → BitVec 64) (D : MachineData), PSp rt S σ0 m0 f g tf tg true
      (CHLink ((gB 150).toNat + (m + 1)) (EQm (m + 1))) gB D → gB 17 = rspOf m0 - BitVec.ofNat 64 368 →
      gB 5 = reg m0 .rdi → (gB 18 = gotAddr "malloc" ∧ gB 19 = gotAddr "memcpy" ∧ gB 20 = gotAddr "free" ∧
        gB 21 = gotAddr "memmove") → Fresh2 m0 D (Out 368 (xs0 m0 tf) σ0 S m0) B gB 6)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (uk m)
      (PSp rt S σ0 m0 f g tf tg true (CHLink ((g' 150).toNat + m) (EQm m))) g' st (rtRel σ0.own))
    {q : Pos} (hq : ∀ g'', loc q g'' = climbM q g'' (5 * upC (g'' 150) + (2 - m))) (hcq : climbAt q = 4)
    (hrq : rank q = 71) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) B
        (PSp rt S σ0 m0 f g tf tg true (CHLink ((g'' 150).toNat + (m + 1)) (EQm (m + 1)))) g'' st' (rtRel σ0.own) ∧
        μ q g'' < μ (.uk m) g') st := by
  have hc : Std0 (uk m) = true := by
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl <;> decide +kernel
  have hP := hA.p
  set a := (g' 150).toNat with ha
  obtain ⟨P0, j0, hE0, -⟩ := hlink_node hpre hS hP
  obtain ⟨⟨⟨-, -, -, hP8⟩, h4, -, -⟩, -, -⟩ := id hE0
  set env := (uk m).envAt k g' st.data with henv
  have r6 : env.regions[6]? = some (g' 124, 32) := by
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl <;> rfl
  have r7 : env.regions[7]? = some (g' 166, 544) := by
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl <;> rfl
  obtain ⟨hnw, hout⟩ := hlink_child hpre hS hP fun P j hE => ⟨_, hE.2.2⟩
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf σ env, ?_,
    mu_clx (x := 5 * upC (g' 150) + (3 - m)) (y := 5 * upC (gOf σ env 150) + (2 - m))
      (gOf_cut (hσ 22 (by decide) (by decide) (by decide))) (gOf_cut (hσ 103 (by decide) (by decide) (by decide)))
      (by rw [hrq]; rfl) (hq _) rfl (by rw [hcq]; rfl)
      (by rw [gOf_cut (hσ 150 (by decide) (by decide) (by decide))]; omega)⟩, trivial⟩
  set gN := gOf σ env with hgN
  have hg : ∀ i, i ≠ 124 → i ≠ 166 → i ≠ 164 → gN i = g' i := fun i h1 h2 h3 => gOf_cut (hσ i h1 h2 h3)
  have e150 : gN 150 = g' 150 := hg 150 (by decide) (by decide) (by decide)
  have q124 : gN 124 = BinOp.apply .add .W64 (BinOp.apply .add .W64 (gN 152) (BinOp.apply .mul .W64 (gN 150)
      (BitVec.ofNat 64 8))) (BitVec.ofNat 64 544) := by
    rw [hg 152 (by decide) (by decide) (by decide), e150]
    rcases h124 with h | h
    · rw [hgN, gOf_cut h]; exact eqd_edges hE0.1
    · rw [hgN, gOf_some h]; rfl
  have q164 : m + 1 = 3 → gN 164 = gN 100 := fun h => by
    rw [hgN, gOf_some (h164.1 h), ← hgN, hg 100 (by decide) (by decide) (by decide)]; rfl
  have hx' : x.eval env = BitVec.ofNat 64 (a + m) := hx env a (by omega) (bv_nat _)
  have hPn := hlink_leaf hpre hS hA hc hm (fr := []) (by decide) r7 (fun P j hE => hE.2.2) hww
    (fun P j hE => hE.1.1.1) hx' (by omega) w0 w536 (gN := gN) (E' := EQm (m + 1))
    (fun x hx => hg x (by unfold BaseG SpG UpG at hx; omega) (by unfold BaseG SpG UpG at hx; omega)
      (by unfold BaseG SpG UpG at hx; omega)) fun P j hE he => by
      have e124 : gN 124 = g' 124 := by
        rw [q124, hg 152 (by decide) (by decide) (by decide), e150, eqd_edges hE.1]
      obtain ⟨hl, hld⟩ := eq_load (env := env) (m := m + 1) (by omega) r6 rfl hE.1 he
      refine ⟨eqd_congr hE.1 fun x hx => ?_, q164, ?_⟩
      · simp at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hg _ (by decide) (by decide) (by decide)
        · exact hg _ (by decide) (by decide) (by decide)
        · exact e150
        · exact e124
      · rw [e150]
        refine ⟨hl, ?_⟩
        rw [hgN, gOf_some h166]
        exact hld
  rw [show a + m + 1 = (gN 150).toNat + (m + 1) by rw [e150]; omega] at hPn
  exact At2.nextOut hA hm hpc (σ := σ) (p := 6) (lim := [(7, 536, 538), (7, 0, 8)]) hok
    (hfr gN st'.data hPn ((hg 17 (by decide) (by decide) (by decide)).trans h17)
      ((hg 5 (by decide) (by decide) (by decide)).trans h5)
      ⟨(hg 18 (by decide) (by decide) (by decide)).trans h18, (hg 19 (by decide) (by decide) (by decide)).trans h19,
        (hg 20 (by decide) (by decide) (by decide)).trans h20, (hg 21 (by decide) (by decide) (by decide)).trans h21⟩)
    (hal gN _ q124 q164)
    (fun q hq => alignB_bd hpre hS (c := B) hcB ((hg 17 (by decide) (by decide) (by decide)).trans h17) q (hbd ▸ hq))
    (child_cov r7 hnw (fun q hq => hout q hq _) hsplit hall fun _ h => h) hPn

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

theorem uk0'_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (uk 0)
      (PSp rt S σ0 m0 f g tf tg true (CHLink ((g' 150).toNat + 0) (EQm 0))) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (uk 1)
        (PSp rt S σ0 m0 f g tf tg true (CHLink ((g'' 150).toNat + (0 + 1)) (EQm (0 + 1)))) g'' st' (rtRel σ0.own) ∧
        μ (.uk 1) g'' < μ (.uk 0) g') st :=
  uk_mid hp hpre hS (m := 0) (by decide) (σ := σUkm 0) (x := .un .trunc .W16 (.var 150)) wUk00
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (fun e a ha he => by show UnOp.apply .trunc .W16 (e.vars 150) = _; rw [he]; exact (loop_arith a ha).2)
    rfl (fun i h1 h2 h3 => by simp [σUkm]; omega) (.inr rfl)
    ⟨fun h => absurd h (by decide), fun _ => by simp [σUkm]⟩ (by decide +kernel) rfl
    (fun gB D h _ q hq => by
      simp only [uk, mkA, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact al_e544 h)
    (fun gB D hP h17 h5 hgot => ec_fresh hpre hS (by decide +kernel) rfl (by decide) hP (m := 1)
      (fun P j hE => ⟨hE.1.1.2.2.2, hE.1.2.1, hE.1.2.2.2, by decide, hE.2.2⟩) h17 h5 hgot)
    hA (fun _ => rfl) rfl rfl

theorem uk1_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (uk 1)
      (PSp rt S σ0 m0 f g tf tg true (CHLink ((g' 150).toNat + 1) (EQm 1))) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (uk 2)
        (PSp rt S σ0 m0 f g tf tg true (CHLink ((g'' 150).toNat + (1 + 1)) (EQm (1 + 1)))) g'' st' (rtRel σ0.own) ∧
        μ (.uk 2) g'' < μ (.uk 1) g') st :=
  uk_mid hp hpre hS (m := 1) (by decide) (σ := σUkm 1)
    (x := .un .trunc .W16 (.un .trunc .W32 (.bin .add .W64 (.var 150) (.lit 1)))) wUk1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (fun e a ha he => by
      show UnOp.apply .trunc .W16 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (e.vars 150)
        (BitVec.ofNat 64 1))) = _
      rw [he]; exact (rem_arith a ha 1 (by decide) 0 (by decide)).2)
    rfl (fun i h1 h2 h3 => by simp [σUkm]; omega) (.inr rfl)
    ⟨fun h => absurd h (by decide), fun _ => by simp [σUkm]⟩ (by decide +kernel) rfl
    (fun gB D h _ q hq => by
      simp only [uk, mkA, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact al_e544 h)
    (fun gB D hP h17 h5 hgot => ec_fresh hpre hS (by decide +kernel) rfl (by decide) hP (m := 2)
      (fun P j hE => ⟨hE.1.1.2.2.2, hE.1.2.1, hE.1.2.2.2, by decide, hE.2.2⟩) h17 h5 hgot)
    hA (fun _ => rfl) rfl rfl

theorem uk2_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (uk 2)
      (PSp rt S σ0 m0 f g tf tg true (CHLink ((g' 150).toNat + 2) (EQm 2))) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uk4
        (PSp rt S σ0 m0 f g tf tg true (CHLink ((g'' 150).toNat + (2 + 1)) (EQm (2 + 1)))) g'' st' (rtRel σ0.own) ∧
        μ .uk4 g'' < μ (.uk 2) g') st :=
  uk_mid hp hpre hS (m := 2) (by decide) (σ := σUk4)
    (x := .un .trunc .W16 (.un .trunc .W32 (.bin .add .W64 (.var 150) (.lit 2)))) wUk2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (fun e a ha he => by
      show UnOp.apply .trunc .W16 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (e.vars 150)
        (BitVec.ofNat 64 2))) = _
      rw [he]; exact (rem_arith a ha 2 (by decide) 0 (by decide)).2)
    rfl (fun i h1 h2 h3 => by simp [σUk4]; omega) (.inl (by decide))
    ⟨fun _ => rfl, fun h => absurd rfl h⟩ (by decide +kernel) rfl
    (fun gB D _ h q hq => al_par rfl (base_of rfl) (h rfl) q hq)
    (fun gB D hP h17 h5 hgot => cp_fresh hpre hS (by decide +kernel) rfl (by decide) hP
      (fun P j hE => ⟨hE.2.1 rfl, hE.2.2⟩) h17 h5 hgot)
    hA (fun _ => rfl) rfl rfl

/-- **Child `150 + 3` relinked** (`uk4`): on to the next four (`uk0`) or, the last relinked, one level up (`u`) or
to the new root (`rp0`). -/
theorem uk4_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uk4
      (PSp rt S σ0 m0 f g tf tg true (CHLink ((g' 150).toNat + 3) (EQm 3))) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uk0
        (PSp rt S σ0 m0 f g tf tg true (CHLink (g'' 150).toNat EQd)) g'' st' (rtRel σ0.own) ∧ μ .uk0 g'' < μ .uk4 g') ∨
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) u (PU rt S σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .u g'' < μ .uk4 g') ∨
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) rp0 (PR rt S σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ (.rp 0) g'' < μ .uk4 g')) st := by
  have hc : Std0 uk4 = true := by decide +kernel
  have hP := hA.p
  set a := (g' 150).toNat with ha
  obtain ⟨P0, j0, ⟨⟨⟨-, e125, -, hP8⟩, h4, -, -⟩, -, -⟩, -⟩ := hlink_node hpre hS hP
  set N := P0.edges.length with hN
  have z150 : g' 150 = BitVec.ofNat 64 a := bv_nat _
  obtain ⟨-, s4, -⟩ := sum_arith a (by omega) 0 (by decide)
  set env := uk4.envAt k g' st.data with henv
  have r6 : env.regions[6]? = some (g' 166, 544) := rfl
  have r7 : env.regions[7]? = some (g' 164, 8) := rfl
  have hx : (Sym.un .trunc .W16 (.un .trunc .W32 (.bin .add .W64 (.var 150) (.lit 3)))).eval env =
      BitVec.ofNat 64 (a + 3) := by
    show UnOp.apply .trunc .W16 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (g' 150) (BitVec.ofNat 64 3))) = _
    rw [z150]; exact (rem_arith a (by omega) 3 (by decide) 0 (by decide)).2
  have hcond : ∀ (v : Bool), (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 4) (.var 150)) (.var 125))).eval env = v →
      (a + 4 = N ↔ v = false) := by
    intro v h
    have h' : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g' 150)) (g' 125)) = v := h
    rw [z150, e125, four_arith a (by omega) N (by omega)] at h'
    cases v <;> simp at h' ⊢ <;> omega
  have hlast : a + 4 = N → ∀ P j, EQm 3 P j g' → g' 164 = g' 100 ∧ g' 152 = P.addr ∧
      a + 3 + 1 = P.edges.length ∧ ∃ h : a + 3 < P.edges.length, g' 166 = P.edges[a + 3].addr := by
    intro h P j hE
    obtain ⟨⟨⟨e152', e125', -, hP8'⟩, -, -, -⟩, e164, hch⟩ := hE
    have : P.edges.length = N := by
      have e := congrArg BitVec.toNat (e125'.symm.trans e125)
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
    exact ⟨e164 rfl, e152', by omega, hch⟩
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  have hsplit : ∀ qq ∈ uk4.dirty ++ limX, (qq.1 = 6 ∧ qq.2.2 ≤ 544) ∨ qq ∈ dirty0 ++ frU := by decide +kernel
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUk4 ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨_, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- the next four
    have hne : a + 4 ≠ N := fun h => by simpa using (hcond true hcd.1).mp h
    set gN := gOf σUk40 env with hgN
    have hg : ∀ x, x ≠ 150 → x ≠ 124 → gN x = g' x := fun x h1 h2 => by
      rw [hgN, gOf, sv_of_not_mem _ (by simp; omega)]; rfl
    have q150 : gN 150 = BitVec.ofNat 64 (a + 4) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g' 150) = _; rw [z150, s4]
    have t150 : (gN 150).toNat = a + 4 := by rw [q150, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have q124' : gN 124 = BinOp.apply .add .W64 (BinOp.apply .add .W64 (gN 152) (BinOp.apply .mul .W64 (gN 150)
        (BitVec.ofNat 64 8))) (BitVec.ofNat 64 544) := by
      rw [hg 152 (by decide) (by decide)]; rfl
    have hPn := hlink_leaf hpre hS hA hc hm (fr := []) (by decide) r6 (fun P j hE => hE.2.2) (by decide +kernel)
      (fun P j hE => hE.1.1.1) hx (by omega) (by decide +kernel) (by decide +kernel) (gN := gN) (E' := EQd)
      (fun x hx => hg x (by unfold BaseG SpG UpG at hx; omega) (by unfold BaseG SpG UpG at hx; omega))
      fun P j hE _ => by
        obtain ⟨⟨⟨e152', e125', hj2', hP8'⟩, h4', hm4', -⟩, -, -⟩ := hE
        have hPN : P.edges.length = N := by
          have e := congrArg BitVec.toNat (e125'.symm.trans e125)
          rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
        refine ⟨⟨(hg 152 (by decide) (by decide)).trans e152', (hg 125 (by decide) (by decide)).trans e125', hj2',
          hP8'⟩, by rw [t150]; omega, by rw [t150]; omega, ?_⟩
        rw [q124', t150, q150, hg 152 (by decide) (by decide), e152', edge_off]
    rw [show a + 3 + 1 = (gN 150).toNat by rw [t150]] at hPn
    obtain ⟨hnw, hout⟩ := hlink_child hpre hS hP fun P j hE => ⟨_, hE.2.2⟩
    refine .done _ (.inl ⟨gN, At2.nextOut hA hm hpc (B := uk0) (σ := σUk40) (p := 6)
      (lim := [(6, 536, 538), (6, 0, 8)]) (by decide +kernel)
      (uk0_fresh hpre hS hPn ((hg 17 (by decide) (by decide)).trans h17) ((hg 5 (by decide) (by decide)).trans h5)
        ⟨(hg 18 (by decide) (by decide)).trans h18, (hg 19 (by decide) (by decide)).trans h19,
          (hg 20 (by decide) (by decide)).trans h20, (hg 21 (by decide) (by decide)).trans h21⟩) ?_
      (fun q hq => alignB_bd hpre hS (c := uk0) (by decide +kernel) ((hg 17 (by decide) (by decide)).trans h17) q hq)
      (child_cov r6 hnw (fun q hq => hout q hq _) (l := dirty0) (by decide +kernel) (by decide +kernel)
        fun _ h => h) hPn,
      mu_clx (x := 5 * upC (g' 150)) (y := 5 * upC (gN 150) + 4) rfl rfl rfl rfl rfl rfl (by
        simp only [upC]; rw [t150]; omega)⟩)
    intro q hq
    simp only [uk0, mkA, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact al_e544 q124'
  · exact (no_v hpre hS hP hcd.1).elim
  · have h1 : a + 4 = N := (hcond false hcd.2.2.1).mpr rfl
    have hnz : (Sym.load 7 0 8).eval env ≠ 0 := fun h0 => by
      have := (zero_test (.load 7 0 8) (not_cond hcd.1)).mpr h0; cases this
    obtain ⟨gN, hU, hμ⟩ := exit_u hpre hS hA hc r6 r7 (hlast h1) hm hpc hx (by omega) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hnz (by decide +kernel) hsplit
      (by decide +kernel) (p := .uk4) (x0 := 5 * upC (g' 150)) rfl rfl
    exact .done _ (.inr (.inl ⟨gN, hU, hμ⟩))
  · have h1 : a + 4 = N := (hcond false hcd.2.2.1).mpr rfl
    have hz : (Sym.load 7 0 8).eval env = 0 := (zero_test (.load 7 0 8) (not_cond hcd.1)).mp rfl
    obtain ⟨gN, hR, hμ⟩ := exit_rp hpre hS hA hc r6 r7 (hlast h1) hm hpc hx (by omega) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hz (by decide +kernel) hsplit
      (by decide +kernel) (p := .uk4) rfl
    exact .done _ (.inr (.inr ⟨gN, hR, hμ⟩))

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
