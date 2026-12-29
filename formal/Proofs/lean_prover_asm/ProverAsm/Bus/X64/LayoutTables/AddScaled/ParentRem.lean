module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentRelink
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.RootWrite
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the parent with room, the remainder's relinks

The children from the new edge on are relinked first `(L + 1 - i) % 4` one at a time: `uh0` loads child
`113 + 121`'s edge, `uh1` writes its parent link and goes on to the next (`uh0`), to the unrolled loop (`uq0`)
or, all relinked, to the value's update (`v`, `plink_done`). `relink_leaf` and `relink_lim` are a relink's
words, which the unrolled loop's steps share.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq usize_wrote load_usize base_of)
open ProverAsm.Bus.X64.LayoutTables.Clone (BlocksOk InW)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-- A word is the number it holds. -/
theorem bv_nat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The remainder's test on its step and a child's index word, for small numbers. -/
theorem rem_arith : ∀ a < 16, ∀ b < 4, ∀ c < 4,
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 c) (BinOp.apply .add .W64 (BitVec.ofNat 64 b) (BitVec.ofNat 64 1)) =
      decide (c = b + 1) ∧
    UnOp.apply .trunc .W16 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 a)
      (BitVec.ofNat 64 b))) = BitVec.ofNat 64 (a + b) := by
  decide +kernel

/-- **A child's link words a leaf wrote**: the parent (the ghost `v`) at 0, the index `J` at 536. -/
theorem relink_leaf [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m) {r : Nat}
    {cA : BitVec 64} (hb : env.regions[r]? = some (cA, 544)) {x : Sym} {J : Nat} (hJ : J < 2 ^ 16)
    (hx : x.eval env = BitVec.ofNat 64 J) {v : Nat} (w0 : ∀ t < 8, findWrite r (0 + t) Sy.mem = some (.var v, t))
    (w536 : ∀ t < 2, findWrite r (536 + t) Sy.mem = some (x, t)) :
    UsizeAt m.dmem cA (env.vars v).toNat ∧ WordAt m.dmem (off cA 536) 2 J := by
  refine ⟨?_, word16_wrote_sym hm hb (by omega) hJ hx w536⟩
  have := usize_wrote hm hb (o := 0) (by omega) w0
  rw [off, BitVec.add_zero] at this
  exact this

/-- **A child's link words**, the bytes a relink writes. -/
theorem relink_lim [Kraken.Labels] {env : Env} {r : Nat} {cA : BitVec 64} (hb : env.regions[r]? = some (cA, 544))
    (hnw : NoWrap cA 544) {q : BitVec 64} (h : InLim env [(r, 536, 538), (r, 0, 8)] q) :
    InW cA [(0, 8), (536, 2)] q := by
  obtain ⟨qq, hq, b', sz, hb', h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;>
  · rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    dsimp only at h1 h2
    exact inW_link hnw (by omega)

/-- A byte of a child's region of a cut, in its first 544 bytes. -/
theorem child_range [Kraken.Labels] {env : Env} {r : Nat} {cA : BitVec 64} (hb : env.regions[r]? = some (cA, 544))
    (hnw : NoWrap cA 544) {qq : Nat × Nat × Nat} (hqq : qq.1 = r ∧ qq.2.2 ≤ 544) {b' : BitVec 64} {sz : Nat}
    (hb' : env.regions[qq.1]? = some (b', sz)) {q : BitVec 64} (h1 : b'.toNat + qq.2.1 ≤ q.toNat)
    (h2 : q.toNat < b'.toNat + qq.2.2) : InRange cA 544 q := by
  rw [hqq.1, hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  exact inRange_of hnw (by omega) h2 hqq.2

/-- A byte of `self`'s length word, from its numbers. -/
theorem lenByte_of {m0 : MachineData} (hnw : NoWrap (reg m0 .rdi) 24) {q : BitVec 64}
    (h1 : (reg m0 .rdi).toNat + 16 ≤ q.toNat) (h2 : q.toNat < (reg m0 .rdi).toNat + 24) : LenByte m0 q := by
  unfold NoWrap at hnw
  refine ⟨q.toNat - (reg m0 .rdi).toNat, by omega, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- **`self`'s length one more**, as an exit to `v` writes it. -/
theorem len_wrote [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {a : BitVec 64} (hb5 : env.regions[5]? = some (a, 24)) {w : Nat} (hw : UsizeAt env.mem0 (off a 16) w)
    (hw1 : w + 1 < 2 ^ 64)
    (hwr : ∀ t < 8, findWrite 5 (16 + t) Sy.mem = some (.bin .add .W64 (.load 5 16 8) (.lit 1), t)) :
    UsizeAt m.dmem (off a 16) (w + 1) := by
  have hld : env.load 5 16 8 = BitVec.ofNat 64 w := load_usize (by rw [Env.base_eq hb5]; exact hw)
  have := usize_wrote hm hb5 (o := 16) (by omega) hwr
  have e : (Sym.bin .add .W64 (.load 5 16 8) (.lit 1)).eval env = BitVec.ofNat 64 (w + 1) := by
    show BinOp.apply .add .W64 (env.load 5 16 8) (BitVec.ofNat 64 1) = _
    rw [hld, add_eq, BitVec.ofNat_add]
  rwa [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw1] at this

/-- `RemG` with other ghosts that agree on the ones it reads. -/
theorem remG_congr {g' g'' : Nat → BitVec 64} (h : ∀ j ∈ [100, 110, 111, 113, 120, 121, 122, 125], g'' j = g' j)
    (hR : RemG g') : RemG g'' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨e100, e110, e111, e113, e120, e121, e122, e125⟩ := h
  unfold RemG at hR ⊢
  rw [e100, e110, e111, e113, e120, e121, e122, e125]
  exact hR

/-- `QuadG` with other ghosts that agree on the ones it reads. -/
theorem quadG_congr {g' g'' : Nat → BitVec 64} (h : ∀ j ∈ [100, 111, 113, 124, 125], g'' j = g' j)
    (hQ : QuadG g') : QuadG g'' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨e100, e111, e113, e124, e125⟩ := h
  unfold QuadG at hQ ⊢
  rw [e100, e111, e113, e124, e125]
  exact hQ

/-- The unrolled loop's alias: the four edges (124) at `100 + 8 · 113 + 544`. -/
theorem al_quad {gB : Nat → BitVec 64} (h : gB 124 = BinOp.apply .add .W64 (BinOp.apply .add .W64 (gB 100)
    (BinOp.apply .mul .W64 (gB 113) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 544)) :
    BinOp.apply .add .W64 (gB 100) (BinOp.apply .mul .W64 (gB 113) (BitVec.ofNat 64 8)) =
      gB 124 + BitVec.ofInt 64 (-544) := by
  rw [h, add_eq (BinOp.apply .add .W64 _ _), BitVec.add_assoc,
    show BitVec.ofNat 64 544 + BitVec.ofInt 64 (-544) = 0#64 by decide, BitVec.add_zero]

/-- The ghost `uh0 → uh1` sets: the child (123). -/
abbrev σUh1 : List (Nat × Sym) := [(123, .load 6 0 8)]

/-- The ghosts `uh1 → uh0` sets: the next step (121), its edge (119). -/
abbrev σUh0' : List (Nat × Sym) :=
  [(121, .bin .add .W64 (.var 121) (.lit 1)),
    (119, .bin .add .W64 (.var 120) (.bin .mul .W64 (.bin .add .W64 (.var 121) (.lit 1)) (.lit 8)))]

/-- The ghosts `uh1 → uq0` sets: the next child (113), its four edges (124). -/
abbrev σUq0' : List (Nat × Sym) :=
  [(113, .bin .add .W64 (.bin .add .W64 (.var 121) (.lit 1)) (.var 113)),
    (124, .bin .add .W64 (.bin .add .W64 (.var 100) (.bin .mul .W64
      (.bin .add .W64 (.bin .add .W64 (.var 121) (.lit 1)) (.var 113)) (.lit 8))) (.lit 544))]

/-- The ghosts an exit to `v` sets: the key's leaf (30) and index (49). -/
abbrev σV : List (Nat × Sym) := [(30, .var 73), (49, .var 62)]

sym_walk wUh0 := run code jt cuts uh0.i uh0.S
sym_walk wUh1 := run code jt cuts uh1.i uh1.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **A leaf's dirty bytes** at the next cut: a child's first 544 bytes (region `r`), outer memory or the heap
part; the others the next cut's, as `covered` has them. -/
theorem child_cov {A B : Cut2} {d D : MachineData} {σ : List (Nat × Sym)} {lim l : List (Nat × Nat × Nat)}
    {r : Nat} {cA : BitVec 64} {O U : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hb : (A.envAt k g' d).regions[r]? = some (cA, 544)) (hnw : NoWrap cA 544)
    (hout : ∀ q, InRange cA 544 q → O q ∨ H (gOf σ (A.envAt k g' d)) q)
    (hsplit : ∀ qq ∈ A.dirty ++ lim, (qq.1 = r ∧ qq.2.2 ≤ 544) ∨ qq ∈ l)
    (hall : l.all (covered σ [] A B) = true) (hH : ∀ q, H g' q → H (gOf σ (A.envAt k g' d)) q) :
    ∀ q, InLim (A.envAt k g' d) (A.dirty ++ lim) q ∨ H g' q →
      InLim (B.envAt k (gOf σ (A.envAt k g' d)) D) B.dirty q ∨ H (gOf σ (A.envAt k g' d)) q ∨ O q ∨ U q := by
  intro q hq
  rcases hq with ⟨qq, hq, b', sz, hb', h1, h2⟩ | h'
  · rcases hsplit qq hq with hq' | hq'
    · exact (hout q (child_range hb hnw hq' hb' h1 h2)).elim (fun h => .inr (.inr (.inl h))) (.inr ∘ .inl)
    · exact .inl (covered_all (σ := σ) (ex := []) (fun _ _ => rfl) hall ⟨qq, hq', b', sz, hb', h1, h2⟩)
  · exact .inr (.inl (hH q h'))

/-- **The remainder's edge loaded** (`uh0`): its child (123), on to its relink (`uh1`). -/
theorem uh0_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uh0 (PUh0 rt S σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uh1 (PUh1 rt S σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .uh1 g'' < μ .uh0 g') st := by
  have hc : Std0 uh0 = true := by decide +kernel
  obtain ⟨hP, hR, g119⟩ := hA.p
  obtain ⟨r113, r120, r121, r122, r125⟩ := id hR
  set J := (g' 113).toNat + (g' 121).toNat with hJ
  have hPe := plink_edges hP
  obtain ⟨P0, ⟨-, -, hl0, hL0, -⟩, -, -, hJP, hiJ, -⟩ := plink_node hpre hPe
  -- the child's index: below the length
  have hJl : ∀ P, EdgesAt g' st.data P → J < P.edges.length := fun P hE => by
    have := Nat.mod_le ((g' 111).toNat + 1 - (g' 110).toNat) 4
    rw [hE.2.1]; omega
  have e119 : ∀ P, EdgesAt g' st.data P → g' 119 + BitVec.ofNat 64 0 = off P.addr (544 + 8 * J) := fun P hE => by
    rw [BitVec.add_zero, g119, r120, ← hE.1, off_add, hJ, r113]
    congr 1
    omega
  have hld : ∀ P, EdgesAt g' st.data P → ∀ h : J < P.edges.length,
      (uh0.envAt k g' st.data).load 6 0 8 = P.edges[J].addr := fun P hE h => by
    have hb6 : (uh0.envAt k g' st.data).base 6 = g' 119 := base_of (n := 8) rfl
    have hu : UsizeAt (uh0.envAt k g' st.data).mem0 ((uh0.envAt k g' st.data).base 6 + BitVec.ofNat 64 0)
        P.edges[J].addr.toNat := by
      rw [hb6, e119 P hE]
      exact hE.2.2.2 J h
    rw [load_usize hu, ← bv_nat]
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUh0 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _
      ⟨gOf σUh1 (uh0.envAt k g' st.data), ?_, mu_clx (x := 2 * upC (g' 121) + 1)
          (y := 2 * upC (g' 121)) rfl rfl rfl rfl rfl rfl (by omega)⟩, trivial⟩
  have hmem := mem_same hm hA.wf (by decide +kernel)
  set g'' := gOf σUh1 (uh0.envAt k g' st.data) with hg''
  have hg : ∀ j, j ≠ 123 → g'' j = g' j := fun j hj => by
    rw [hg'', gOf, sv_of_not_mem _ (by simp; omega)]; rfl
  have h123 : g'' 123 = (uh0.envAt k g' st.data).load 6 0 8 := rfl
  have hJ'' : (g'' 113).toNat + (g'' 121).toNat = J := by rw [hg 113 (by decide), hg 121 (by decide)]
  have hPL : PLink rt S σ0 m0 f g tf tg ((g'' 113).toNat + (g'' 121).toNat)
      (fun P => ∃ h : (g'' 113).toNat + (g'' 121).toNat < P.edges.length,
        g'' 123 = P.edges[(g'' 113).toNat + (g'' 121).toNat].addr) g'' st'.data := by
    rw [hJ'']
    exact plink_congr hpre hS hPe (fun P ⟨_, hE⟩ => ⟨hJl P hE, by rw [h123, hld P hE (hJl P hE)]⟩)
      (fun j hj => hg j (by unfold UpG at hj; omega)) hmem (df_leaf hm)
  refine next_as hA hm hpc (B := uh1) (σ := σUh1) (p := 6) (lim := []) (by decide +kernel) (by decide +kernel)
    ?_ (fun q hq => by simp [uh1, mkA, mk] at hq)
    (fun q hq => alignB_bd hpre hS (c := uh1) (by decide +kernel) ((hg 17 (by decide)).trans h17) q hq)
    ⟨hPL, remG_congr (fun j hj => hg j (by simp at hj; omega)) hR⟩
  refine plink_fresh hpre hS hPL (by decide +kernel) ((hg 17 (by decide)).trans h17) ((hg 5 (by decide)).trans h5)
    ⟨(hg 18 (by decide)).trans h18, (hg 19 (by decide)).trans h19, (hg 20 (by decide)).trans h20,
      (hg 21 (by decide)).trans h21⟩ fun P ⟨hJP', hcA⟩ _ _ _ => ⟨fun r hr b sz hb => ?_,
      fun r r2 hr hr2 hne b sz b2 sz2 hb hb2 => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := uh1) (x := 123) (n0 := 544) rfl hr hb
    exact ⟨by decide, by decide, _, child_blk hJP', 0,
      by have := (Clone.size_le (P.edges[(g'' 113).toNat + (g'' 121).toNat]'hJP').edges).1; omega,
      hcA.trans (BitVec.add_zero _).symm⟩
  · obtain ⟨rfl, -, -⟩ := reg_one (B := uh1) (x := 123) (n0 := 544) rfl hr hb
    obtain ⟨rfl, -, -⟩ := reg_one (B := uh1) (x := 123) (n0 := 544) rfl hr2 hb2
    exact absurd rfl hne

/-- **The remainder's child relinked** (`uh1`): on to the next (`uh0`), to the unrolled loop (`uq0`), or, the
last relinked, to the value's update (`v`). -/
theorem uh1_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uh1 (PUh1 rt S σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uh0 (PUh0 rt S σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ .uh0 g'' < μ .uh1 g') ∨
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) v (PV rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .v g'' < μ .uh1 g') ∨
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uq0 (PUq0 rt S σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ .uq0 g'' < μ .uh1 g'))
      st := by
  have hc : Std0 uh1 = true := by decide +kernel
  obtain ⟨hP, hR⟩ := id hA.p
  obtain ⟨r113, r120, r121, r122, r125⟩ := id hR
  set J := (g' 113).toNat + (g' 121).toNat with hJ
  have hCc : ∀ P : Node, (∃ h : J < P.edges.length, g' 123 = P.edges[J].addr) → ∃ j, ∃ h : j < P.edges.length,
      g' 123 = P.edges[j].addr := fun P ⟨h, e⟩ => ⟨J, h, e⟩
  obtain ⟨hnw, hout⟩ := plink_child hpre hP (hCc)
  obtain ⟨P0, ⟨⟨hJP0, -⟩, -, hl0, hL0, -⟩, -, -, -, -, -⟩ := plink_node hpre (plink_edges hP)
  have hdf : st.data.df = false := by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hP; exact h
  -- the numbers: `i` (110), `L` (111), the step `b` (121) below the steps `c` (122)
  set i := (g' 110).toNat
  set L := (g' 111).toNat
  set b := (g' 121).toNat
  set c := (g' 122).toNat
  have hcm := Nat.mod_le (L + 1 - i) 4
  have hb4 : b < 4 := by have := Nat.mod_lt (L + 1 - i) (show 4 > 0 by decide); omega
  have hiL : i ≤ L := by omega
  have e110 : g' 110 = BitVec.ofNat 64 i := bv_nat _
  have e111 : g' 111 = BitVec.ofNat 64 L := bv_nat _
  have e113 : g' 113 = BitVec.ofNat 64 (i + 1) := by rw [bv_nat (g' 113), r113]
  have e121 : g' 121 = BitVec.ofNat 64 b := bv_nat _
  have e122 : g' 122 = BitVec.ofNat 64 c := bv_nat _
  obtain ⟨hceq, hidx⟩ := rem_arith (i + 1) (by omega) b hb4 c (by omega)
  obtain ⟨-, c1, -, -, -⟩ := uf5_cmp i (by omega) L (by omega) hiL
  set env := uh1.envAt k g' st.data with henv
  have r6 : env.regions[6]? = some (g' 123, 544) := rfl
  have hb5 : env.regions[5]? = some (reg m0 .rdi, 24) := self_region hA hc
  have hnw5 : NoWrap (reg m0 .rdi) 24 := (pre_apart hpre).1 _ List.mem_cons_self
  -- the relink's words
  have hwr : ∀ {Sy : SState} {st' : MachineState}, Match env Sy st'.data →
      (∀ t < 8, findWrite 6 (0 + t) Sy.mem = some (.var 100, t)) →
      (∀ t < 2, findWrite 6 (536 + t) Sy.mem = some (.un .trunc .W16 (.un .trunc .W32
        (.bin .add .W64 (.var 113) (.var 121))), t)) →
      UsizeAt st'.data.dmem (g' 123) (g' 100).toNat ∧ WordAt st'.data.dmem (off (g' 123) 536) 2 J :=
    fun hm w0 w536 => relink_leaf hm r6 (by omega) (by
      show UnOp.apply .trunc .W16 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (g' 113) (g' 121))) = _
      rw [e113, e121, hidx, hJ, r113]) w0 w536
  -- the dirty bytes: the child's, outer memory or the heap part, or the frame's and `self`'s
  have hsplit : ∀ lim : List (Nat × Nat × Nat), lim ⊆ [(5, 16, 24), (6, 536, 538), (6, 0, 8)] →
      ∀ qq ∈ uh1.dirty ++ lim, (qq.1 = 6 ∧ qq.2.2 ≤ 544) ∨
        qq ∈ ([(0, 0, 368), (5, 0, 24), (5, 16, 24)] : List (Nat × Nat × Nat)) := by
    intro lim hl qq hq
    rcases List.mem_append.mp hq with hq | hq
    · have : ∀ qq ∈ uh1.dirty, (qq.1 = 6 ∧ qq.2.2 ≤ 544) ∨
          qq ∈ ([(0, 0, 368), (5, 0, 24), (5, 16, 24)] : List (Nat × Nat × Nat)) := by decide +kernel
      exact this qq hq
    · have := hl hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl <;> decide
  have hcov : ∀ {B : Cut2} {σ : List (Nat × Sym)} {D : MachineData} (lim : List (Nat × Nat × Nat)),
      lim ⊆ [(5, 16, 24), (6, 536, 538), (6, 0, 8)] →
      ([(0, 0, 368), (5, 0, 24), (5, 16, 24)] : List (Nat × Nat × Nat)).all (covered σ [] uh1 B) = true →
      ∀ q, InLim env (uh1.dirty ++ lim) q ∨ Hp σ0 m0 g' q →
        InLim (B.envAt k (gOf σ env) D) B.dirty q ∨ Hp σ0 m0 (gOf σ env) q ∨ Out 368 (xs0 m0 tf) σ0 S m0 q ∨
          Unm m0 q :=
    fun lim hl hall => child_cov r6 hnw (fun q hq => hout q hq _) (hsplit lim hl) hall fun _ h => h
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUh1 ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- the next step
    have hne : c ≠ b + 1 := by
      have h : (!CmpOp.apply .eq .W64 (g' 122) (BinOp.apply .add .W64 (g' 121) (BitVec.ofNat 64 1))) = true :=
        hcd.1
      rw [e122, e121, hceq] at h
      simpa using h
    have hs := hm.sameOutside_within hA.wf (lim := [(6, 536, 538), (6, 0, 8)]) (by decide +kernel)
    obtain ⟨hpw, hjw⟩ := hwr hm (by decide +kernel) (by decide +kernel)
    set g'' := gOf σUh0' env with hg''
    have hg : ∀ j, j ≠ 119 → j ≠ 121 → g'' j = g' j := fun j j1 j2 => by
      rw [hg'', gOf, sv_of_not_mem _ (by simp; omega)]; rfl
    have h121 : g'' 121 = BitVec.ofNat 64 (b + 1) := by
      show BinOp.apply .add .W64 (g' 121) (BitVec.ofNat 64 1) = _
      rw [e121, add_eq, BitVec.ofNat_add]
    have t121 : (g'' 121).toNat = b + 1 := by rw [h121, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h119 : g'' 119 = off (g'' 120) (8 * (g'' 121).toNat) := by
      show BinOp.apply .add .W64 (g' 120) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g' 121)
        (BitVec.ofNat 64 1)) (BitVec.ofNat 64 8)) = _
      rw [hg 120 (by decide) (by decide), t121, e121, add_eq, add_eq, mul_eq, ← BitVec.ofNat_add,
        ← BitVec.ofNat_mul, off, Nat.mul_comm]
    have hJ1 : (g'' 113).toNat + (g'' 121).toNat = J + 1 := by rw [hg 113 (by decide) (by decide), t121]; omega
    have hPL : PLink rt S σ0 m0 f g tf tg ((g'' 113).toNat + (g'' 121).toNat) (fun _ => True) g'' st'.data := by
      rw [hJ1]
      exact plink_relink hpre hS hP (fun P h => h) (hm.kept_ro hA.wf) ((df_leaf hm).trans hdf) hs
        (fun q hq => .inr (relink_lim r6 hnw hq)) hpw hjw (fun _ _ => trivial)
        fun j hj => hg j (by unfold UpG at hj; omega) (by unfold UpG at hj; omega)
    have e119 : g'' 119 = off (g'' 100) (544 + 8 * (J + 1)) := by
      rw [h119, hg 120 (by decide) (by decide), hg 100 (by decide) (by decide), r120, off_add, t121, hJ, r113]
      congr 1
      omega
    refine .done _ (.inl ⟨g'', At2.nextOut hA hm hpc (B := uh0) (σ := σUh0') (p := 6)
      (lim := [(6, 536, 538), (6, 0, 8)]) (by decide +kernel) ?_ ?_
      (fun q hq => alignB_bd hpre hS (c := uh0) (by decide +kernel) ((hg 17 (by decide) (by decide)).trans h17) q hq)
      (hcov _ (by simp) (by decide +kernel)) ⟨hPL, ?_, h119⟩, mu_clx (x := 2 * upC (g' 121))
          (y := 2 * upC (g'' 121) + 1) rfl rfl rfl rfl rfl rfl
              (by simp only [upC]; rw [t121]; have := (g' 121).isLt; omega)⟩)
    · refine plink_fresh hpre hS hPL (by decide +kernel) ((hg 17 (by decide) (by decide)).trans h17)
        ((hg 5 (by decide) (by decide)).trans h5)
        ⟨(hg 18 (by decide) (by decide)).trans h18, (hg 19 (by decide) (by decide)).trans h19,
          (hg 20 (by decide) (by decide)).trans h20, (hg 21 (by decide) (by decide)).trans h21⟩
        fun P _ hPa _ hsz => ⟨fun r hr b' sz hb => ?_, fun r r2 hr hr2 hne b' sz b2 sz2 hb hb2 => ?_⟩
      · obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := uh0) (x := 119) (n0 := 8) rfl hr hb
        refine ⟨by decide, by decide, _, own_blk P, 544 + 8 * (J + 1), by rw [hsz]; omega, ?_⟩
        exact e119.trans (by rw [← hPa])
      · obtain ⟨rfl, -, -⟩ := reg_one (B := uh0) (x := 119) (n0 := 8) rfl hr hb
        obtain ⟨rfl, -, -⟩ := reg_one (B := uh0) (x := 119) (n0 := 8) rfl hr2 hb2
        exact absurd rfl hne
    · intro q hq
      simp only [uh0, mkA, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      show BinOp.apply .add .W64 (g'' 120) (BinOp.apply .mul .W64 (g'' 121) (BitVec.ofNat 64 8)) =
        g'' 119 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    · have e : ∀ j ∈ [100, 110, 111, 113, 120, 122, 125], g'' j = g' j := by
        intro j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        exact hg j (by omega) (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e
      obtain ⟨e100, e110, e111, e113, e120, e122, e125⟩ := e
      show RemG g''
      unfold RemG
      rw [e100, e110, e111, e113, e120, e122, e125, t121]
      exact ⟨r113, r120, by omega, r122, r125⟩
  · -- the last relinked
    have h3 : L - i < 3 := by
      have h : CmpOp.apply .ult .W32 (BinOp.apply .sub .W64 (g' 111) (g' 110)) (BitVec.ofNat 64 3) = true := hcd.1
      rw [e111, e110, c1] at h
      simpa using h
    have heq : c = b + 1 := by
      have h : (!CmpOp.apply .eq .W64 (g' 122) (BinOp.apply .add .W64 (g' 121) (BitVec.ofNat 64 1))) = false :=
        hcd.2.1
      rw [e122, e121, hceq] at h
      simpa using h
    have hs := hm.sameOutside_within hA.wf (lim := [(5, 16, 24), (6, 536, 538), (6, 0, 8)]) (by decide +kernel)
    obtain ⟨hpw, hjw⟩ := hwr hm (by decide +kernel) (by decide +kernel)
    set g'' := gOf σV env with hg''
    have hg : ∀ j, j ≠ 30 → j ≠ 49 → g'' j = g' j := fun j j1 j2 => by
      rw [hg'', gOf, sv_of_not_mem _ (by simp; omega)]; rfl
    refine .done _ (.inr (.inl ⟨g'', At2.nextOut hA hm hpc (B := v) (σ := σV) (p := 6)
      (lim := [(5, 16, 24), (6, 536, 538), (6, 0, 8)]) (by decide +kernel) (fresh2_none (Nat.le_of_eq rfl))
      (fun q hq => by cases hq) (fun q hq => by cases hq) (hcov _ (by simp) (by decide +kernel)) ?_, mu_rank rfl
          (by simp [Pos.Ok]) (by decide)⟩))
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
  · -- four at a time
    have h3 : ¬L - i < 3 := by
      have h : CmpOp.apply .ult .W32 (BinOp.apply .sub .W64 (g' 111) (g' 110)) (BitVec.ofNat 64 3) = false := hcd.1
      rw [e111, e110, c1] at h
      simpa using h
    have heq : c = b + 1 := by
      have h : (!CmpOp.apply .eq .W64 (g' 122) (BinOp.apply .add .W64 (g' 121) (BitVec.ofNat 64 1))) = false :=
        hcd.2.1
      rw [e122, e121, hceq] at h
      simpa using h
    have hs := hm.sameOutside_within hA.wf (lim := [(6, 536, 538), (6, 0, 8)]) (by decide +kernel)
    obtain ⟨hpw, hjw⟩ := hwr hm (by decide +kernel) (by decide +kernel)
    set g'' := gOf σUq0' env with hg''
    have hg : ∀ j, j ≠ 113 → j ≠ 124 → g'' j = g' j := fun j j1 j2 => by
      rw [hg'', gOf, sv_of_not_mem _ (by simp; omega)]; rfl
    have h113 : g'' 113 = BitVec.ofNat 64 (J + 1) := by
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g' 121) (BitVec.ofNat 64 1)) (g' 113) = _
      rw [e121, e113, add_eq, add_eq, ← BitVec.ofNat_add, ← BitVec.ofNat_add, hJ, r113]
      congr 1
      omega
    have t113 : (g'' 113).toNat = J + 1 := by rw [h113, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h124' : g'' 124 = BinOp.apply .add .W64 (BinOp.apply .add .W64 (g'' 100) (BinOp.apply .mul .W64 (g'' 113)
        (BitVec.ofNat 64 8))) (BitVec.ofNat 64 544) := by
      rw [hg 100 (by decide) (by decide)]; rfl
    have h124 : g'' 124 = off (g'' 100) (544 + 8 * (J + 1)) := by rw [h124', h113, edge_at]
    have hPL : PLink rt S σ0 m0 f g tf tg (g'' 113).toNat (fun _ => True) g'' st'.data := by
      rw [t113]
      exact plink_relink hpre hS hP (fun P h => h) (hm.kept_ro hA.wf) ((df_leaf hm).trans hdf) hs
        (fun q hq => .inr (relink_lim r6 hnw hq)) hpw hjw (fun _ _ => trivial)
        fun j hj => hg j (by unfold UpG at hj; omega) (by unfold UpG at hj; omega)
    refine .done _ (.inr (.inr ⟨g'', At2.nextOut hA hm hpc (B := uq0) (σ := σUq0') (p := 6)
      (lim := [(6, 536, 538), (6, 0, 8)]) (by decide +kernel) ?_ ?_
      (fun q hq => alignB_bd hpre hS (c := uq0) (by decide +kernel) ((hg 17 (by decide) (by decide)).trans h17) q hq)
      (hcov _ (by simp) (by decide +kernel)) ⟨hPL, ?_⟩, mu_cl (x := 2 * upC (g' 121))
          (y := 5 * upC (g'' 113) + 4) rfl rfl rfl rfl rfl (by decide) (by simp only [QB, upC]; omega)⟩))
    · refine plink_fresh hpre hS hPL (by decide +kernel) ((hg 17 (by decide) (by decide)).trans h17)
        ((hg 5 (by decide) (by decide)).trans h5)
        ⟨(hg 18 (by decide) (by decide)).trans h18, (hg 19 (by decide) (by decide)).trans h19,
          (hg 20 (by decide) (by decide)).trans h20, (hg 21 (by decide) (by decide)).trans h21⟩
        fun P _ hPa _ hsz => ⟨fun r hr b' sz hb => ?_, fun r r2 hr hr2 hne b' sz b2 sz2 hb hb2 => ?_⟩
      · obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := uq0) (x := 124) (n0 := 32) rfl hr hb
        refine ⟨by decide, by decide, _, own_blk P, 544 + 8 * (J + 1), by rw [hsz]; omega, ?_⟩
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
      refine ⟨?_, ?_, ?_, h124.trans (by rw [t113])⟩ <;>
        rw [hg 111 (by decide) (by decide)]
      · rw [hg 125 (by decide) (by decide)]; exact r125
      · rw [t113]; omega
      · rw [t113]; omega

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
