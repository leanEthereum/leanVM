module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Kit
public import ProverAsm.Bus.X64.LayoutOf.DropForms.Tree
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: `other`'s front, the lazy root's descent

`other` is read only: its front is DyingNext's with nothing freed (`F = []`). The first entry (`o0`)
descends from the root (`other`'s, ghost 23) down the first edges: a step at a time while the steps
done (35) are below the height's low three bits (36, `ld_step`), then by 8 (`lx`, a cut at each
load), to the first leaf (`lt`). A node of `other` is a cut's region of its own, read-only and not
born (`next_oth`); a load from it is the entry's word (`other_load`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (count NodeD Live nodeBlocks frontEdge nodeD_succ nodeD_zero descend
  gOf_some gOf_cut envAt_vars c_zero c_lt8 c_and7 and7_toNat add_one sub_toNat add_neg8 add_eq
  not_dec_true not_dec_false cmp_eq sb_not)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-! ## Conditions -/

section
variable [Kraken.Labels] {env : Env} {x y : Sym}

/-- `incq; cmpq` with `jne`. -/
theorem c_succ (h : (x.eval env).toNat + 1 < 2 ^ 64) :
    (SBool.cmp .eq .W64 y (.bin .add .W64 x (.lit 1))).eval env =
      decide ((y.eval env).toNat = (x.eval env).toNat + 1) := by
  simp only [SBool.eval, Sym.eval, cmp_eq]
  have e := add_one (x := x.eval env) h
  by_cases hq : (y.eval env).toNat = (x.eval env).toNat + 1
  · rw [decide_eq_true hq, beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by rw [e, hq])
  · rw [decide_eq_false hq, beq_eq_false_iff_ne]
    exact fun he => hq (by rw [he, e])

/-- `addq $-8` with `jne`. -/
theorem c_sub8 (h : 8 ≤ (x.eval env).toNat) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551608) x) (.lit 0)).eval env =
      decide ((x.eval env).toNat - 8 = 0) := by
  simp only [SBool.eval, Sym.eval, cmp_eq]
  have e := add_neg8 (x := x.eval env) h
  by_cases hq : (x.eval env).toNat - 8 = 0
  · rw [decide_eq_true hq, beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by rw [e, hq]; rfl)
  · rw [decide_eq_false hq, beq_eq_false_iff_ne]
    exact fun he => hq (by rw [← e, he]; rfl)

end

/-! ## `other`'s tree -/

/-- The live shape of a whole tree after any of its entries. -/
theorem front_of_shape {d : DataMem} {t : Node} {h : Nat} {par : Option (BitVec 64 × Nat)}
    (hS : ProverAsm.Bus.X64.LayoutOf.DyingNext.ShapeAt d h par t) :
    ∀ k, k ≤ count t → ProverAsm.Bus.X64.LayoutOf.DyingNext.FrontAt d h par t k
  | 0, _ => (ProverAsm.Bus.X64.LayoutOf.DyingNext.frontAt_zero t h par).mpr hS
  | k + 1, hk => ProverAsm.Bus.X64.LayoutOf.DyingNext.frontAt_succ t h k par
      (front_of_shape hS k (by omega)) (by omega)

/-- A block live after `k` entries is a node of the tree. -/
theorem rest_node {t : Node} {k : Nat} {b : BitVec 64 × Nat}
    (hb : b ∈ ProverAsm.Bus.X64.LayoutOf.DyingNext.restBlocks t k) : b ∈ nodeBlocks t :=
  (ProverAsm.Bus.X64.LayoutOf.DropForms.rest_subperm t k).subset hb

section
variable {m0 : MachineData} {g : FormRs} {tg : Option Node}

/-- **`other`'s root**, a descent's node at its height. -/
theorem root_nodeD {t : Node} {h : Nat} (ho : OtherAt m0 g tg t h) :
    NodeD m0.dmem (nodeBlocks t) [] (frontEdge t 0) h t.addr :=
  ⟨t, none, rfl, ProverAsm.Bus.X64.LayoutOf.DropForms.shapeAt_of_nodeAt t h none ho.2.2.2.2.1, rfl,
    fun _ hb => ⟨hb, List.not_mem_nil⟩⟩

end

/-! ## Regions -/

/-- A cut's region from 6 when it has one of its own. -/
theorem reg_one {B : Cut2} {x n0 : Nat} (hrs : B.rs = rs0 ++ [(x, n0)]) {gB : Nat → BitVec 64}
    {r : Nat} {b : BitVec 64} {n : Nat} (hr : 6 ≤ r) (h : (B.regions gB)[r]? = some (b, n)) :
    r = 6 ∧ b = gB x ∧ n = n0 := by
  rw [Cut.regions_get, hrs] at h
  rcases (show r = 6 ∨ 7 ≤ r by omega) with rfl | h7
  · simp only [rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨rfl, h.1.symm, h.2.symm⟩
  · rw [List.getElem?_eq_none (by simp [rs0]; omega)] at h
    cases h

/-- A cut's regions from 6 when it has two of its own. -/
theorem reg_two {B : Cut2} {x n0 y n1 : Nat} (hrs : B.rs = rs0 ++ [(x, n0), (y, n1)])
    {gB : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat} (hr : 6 ≤ r)
    (h : (B.regions gB)[r]? = some (b, n)) :
    (r = 6 ∧ b = gB x ∧ n = n0) ∨ (r = 7 ∧ b = gB y ∧ n = n1) := by
  rw [Cut.regions_get, hrs] at h
  rcases (show r = 6 ∨ r = 7 ∨ 8 ≤ r by omega) with rfl | rfl | h8
  · simp only [rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  · simp only [rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact .inr ⟨rfl, h.1.symm, h.2.symm⟩
  · rw [List.getElem?_eq_none (by simp [rs0]; omega)] at h
    cases h

/-! ## An edge to a cut with `other`'s nodes -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g' : Nat → BitVec 64}
  {st st' : MachineState}

/-- **A leaf to a cut** whose regions from 6 are ranges of `other`'s tree's blocks (read-only, not
born) and whose regions not read-only are the frame and `self`. -/
theorem next_oth (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own)) (hcA : Std0 A = true)
    {Sy : SState} (hm : Match (A.envAt k g' st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} (h17 : σ.lookup 17 = none) (h5 : σ.lookup 5 = none)
    (hok : edgeOk2 σ A B 6 Sy [] = true) (hcov : (A.dirty ++ []).all (covered σ [] A B) = true)
    (hcB : Std0 B = true) (hnro : ∀ r, r < B.rs.length → r ∉ B.ro → r = 0 ∨ r = 5)
    (hreg : ∀ r, 6 ≤ r → ∀ b n, (B.regions (gOf σ (A.envAt k g' st.data)))[r]? = some (b, n) →
      r ∈ B.ro ∧ r ∉ B.born ∧ 0 < n ∧ ∃ t ∈ formBlocks tg, ∃ o, o + n ≤ t.2 ∧ b = t.1 + BitVec.ofNat 64 o)
    (hal : B.aliases = [])
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g' st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt k g' st.data)) st'.data) :
    At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) B P' (gOf σ (A.envAt k g' st.data)) st' (rtRel σ0.own) := by
  obtain ⟨b17, b5, -⟩ := base0 hA hcA
  refine next_as hA hm hpc hok hcov ?_ (fun q hq => by rw [hal] at hq; cases hq) hbd hP
  exact fresh_other hpre hS (hA.kept.trans (hm.kept_ro hA.wf)) hcB (by rw [gOf_cut h17]; exact b17)
    (by rw [gOf_cut h5]; exact b5) hnro hreg

/-- **`Base` across a leaf that writes nothing**, ghost 22 kept. -/
theorem base_leaf (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own)) (hcA : Std0 A = true)
    {Sy : SState} (hm : Match (A.envAt k g' st.data) Sy st'.data) (hw : writesWithin Sy [] = true)
    {t : Node} {h kk : Nat} (hB : Base rt σ0 m0 f g tf tg t h kk g' st.data) {g'' : Nat → BitVec 64}
    (h22 : g'' 22 = g' 22) : Base rt σ0 m0 f g tf tg t h kk g'' st'.data := by
  obtain ⟨ho, hk, h22', σ, n, hW⟩ := hB
  exact ⟨ho, hk, h22 ▸ h22', σ, n, world_leaf hpre hS hA hcA hm hw rfl hW⟩

/-- A word of a node of `other` at a cut whose region `r` is the node's first `n` bytes. -/
theorem node_load (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own)) (hcA : Std0 A = true)
    {t : Node} {h : Nat} (ho : OtherAt m0 g tg t h) {b : BitVec 64 × Nat} (hb : b ∈ nodeBlocks t)
    {r n : Nat} (hr : (A.regions g')[r]? = some (b.1, n)) {o v : Nat} (hov : o + 8 ≤ b.2)
    (hv : UsizeAt m0.dmem (off b.1 o) v) : (A.envAt k g' st.data).load r o 8 = BitVec.ofNat 64 v :=
  other_load hpre hS hA hcA hr (node_blk ho.1 hb) rfl hov hv

end

/-! ## The walks -/

sym_walk wO0 := run code jt cuts o0.i o0.S
sym_walk wLd := run code jt cuts ld.i ld.S
sym_walk wLx0 := run code jt cuts (lx 0).i (lx 0).S
sym_walk wLx1 := run code jt cuts (lx 1).i (lx 1).S
sym_walk wLx2 := run code jt cuts (lx 2).i (lx 2).S
sym_walk wLx3 := run code jt cuts (lx 3).i (lx 3).S
sym_walk wLx4 := run code jt cuts (lx 4).i (lx 4).S
sym_walk wLx5 := run code jt cuts (lx 5).i (lx 5).S
sym_walk wLx6 := run code jt cuts (lx 6).i (lx 6).S
sym_walk wLx7 := run code jt cuts (lx 7).i (lx 7).S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

local notation "Out0" => Out 368 (xs0 m0 tf) σ0 S m0

omit [Host] in
/-- A descent's node in `other`'s tree at height `r + 1`: its block, its first child at 544, a descent's node at
height `r`, the child's block. -/
theorem lazy_child {t : Node} {tgt : BitVec 64 × Nat} {r : Nat} {a : BitVec 64}
    (hND : NodeD m0.dmem (nodeBlocks t) [] tgt (r + 1) a) :
    (a, 640) ∈ nodeBlocks t ∧ ∃ a', UsizeAt m0.dmem (off a 544) a'.toNat ∧
      NodeD m0.dmem (nodeBlocks t) [] tgt r a' ∧ (a', if r = 0 then 544 else 640) ∈ nodeBlocks t := by
  obtain ⟨hL, a', h544, hND', hL'⟩ := nodeD_succ hND
  exact ⟨hL.1, a', h544, hND', hL'.1⟩

/-- **The first entry**: the lazy root's descent, a step at a time, by 8, or the root a leaf. -/
theorem o0_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) o0 (PO0 rt σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      (At2 k m0 368 Out0 (Hp σ0 m0) ld (PLd rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .ld g'' < μ .o0 g') ∨
      (At2 k m0 368 Out0 (Hp σ0 m0) (lx 0) (PLx rt σ0 m0 f g tf tg 0) g'' st' (rtRel σ0.own) ∧
        μ (.lx 0) g'' < μ .o0 g') ∨
      (At2 k m0 368 Out0 (Hp σ0 m0) lt (PLt rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .lt g'' < μ .o0 g')) st := by
  have hS' : 368 ≤ S := by unfold addScaledStack at hS; omega
  obtain ⟨t, h, hB, h23, h24⟩ := hA.p
  have hc : Std0 o0 = true := by decide
  have hND := root_nodeD hB.1
  rw [← h23] at hND
  have cz := c_zero (env := o0.envAt k g' st.data) (x := .var 24)
  have c8 := c_lt8 (env := o0.envAt k g' st.data) (x := .var 24)
  have c7 := c_and7 (env := o0.envAt k g' st.data) (x := .var 24)
  simp only [Sym.eval, envAt_vars, h24] at cz c8 c7
  have g32 : ∀ σ : List (Nat × Sym), σ.lookup 32 = some (.var 23) →
      gOf σ (o0.envAt k g' st.data) 32 = g' 23 := fun σ hσ => by rw [gOf_some hσ]; rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wO0 ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- a leaf root
    have h0 : h = 0 := by have a := hcd.1; dsimp only at a; rw [cz] at a; simpa using a
    rw [h0] at hND
    obtain ⟨hfe, hL⟩ := nodeD_zero hND
    refine .done _ ⟨_, .inr (.inr ⟨next_oth (B := lt) (P' := PLt rt σ0 m0 f g tf tg)
        (σ := [(32, .var 23)]) hpre hS' hA hc hm hpc rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (fun r hr b n hb => ?_) rfl
      (fun q hq => by simp [lt, mk] at hq)
      ⟨t, h, base_leaf hpre hS' hA hc hm (by decide +kernel) hB (gOf_cut rfl), by rw [hfe, g32 _ rfl]⟩, mu_rank rfl
          (by simp [Pos.Ok]) (by decide)⟩)⟩
    obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := lt) (x := 32) (n0 := 544) rfl hr hb
    exact ⟨by decide, by decide, by decide, _, node_blk hB.1.1 hL.1, 0, le_rfl,
      by rw [g32 _ rfl, BitVec.add_zero]⟩
  · -- below 8 and a multiple of 8, not zero: unreachable
    have a := hcd.1; have b := hcd.2.1; have c := hcd.2.2.1
    dsimp only at a b c
    rw [c8] at a; rw [c7] at b; rw [cz] at c
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at a b c
    omega
  · -- the descent by 8
    have h8 : 8 ≤ h := by have a := hcd.1; dsimp only at a; rw [c8] at a; simpa using a
    have hd : h % 8 = 0 := by have b := hcd.2.1; dsimp only at b; rw [c7] at b; simpa using b
    have hND1 := hND
    rw [show h = (h - 1) + 1 by omega] at hND1
    have hL := (lazy_child hND1).1
    refine .done _ ⟨_, .inr (.inl ⟨next_oth (B := lx 0) (P' := PLx rt σ0 m0 f g tf tg 0)
        (σ := [(32, .var 23), (35, .var 24)]) hpre hS' hA hc hm hpc
      rfl rfl (by decide +kernel) (by decide +kernel) (by decide) (by decide) (fun r hr b n hb => ?_) rfl
      (fun q hq => by simp [lx, mk] at hq)
      ⟨t, h, base_leaf hpre hS' hA hc hm (by decide +kernel) hB (gOf_cut rfl), ?_, ?_, ?_⟩, mu_rank rfl
          (by simp [Pos.Ok]) (by decide)⟩)⟩
    · obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := lx 0) (x := 32) (n0 := 552) rfl hr hb
      exact ⟨by decide, by decide, by decide, _, node_blk hB.1.1 hL, 0, by simp,
        by rw [g32 _ rfl, BitVec.add_zero]⟩
    · rw [gOf_some rfl]; show 8 ∣ (g' 24).toNat; omega
    · rw [gOf_some rfl]; show 8 ≤ (g' 24).toNat; omega
    · rw [g32 _ rfl, gOf_some rfl]; show NodeD _ _ _ _ ((g' 24).toNat - 0) _; rw [h24, Nat.sub_zero]
      exact hND
  · -- the descent a step at a time
    have hn8 : h % 8 ≠ 0 := by have a := hcd.1; dsimp only at a; rw [c7] at a; simpa using a
    have hND1 := hND
    rw [show h = (h - 1) + 1 by omega] at hND1
    have hL := (lazy_child hND1).1
    refine .done _ ⟨_, .inl ⟨next_oth (B := ld) (P' := PLd rt σ0 m0 f g tf tg) (σ := [(32, .var 23), (35, .lit 0),
      (36, .bin .and .W64 (.var 24) (.lit 7))]) hpre hS' hA hc hm hpc
      rfl rfl (by decide +kernel) (by decide +kernel) (by decide) (by decide) (fun r hr b n hb => ?_) rfl
      (fun q hq => by simp [ld, mk] at hq)
      ⟨t, h, base_leaf hpre hS' hA hc hm (by decide +kernel) hB (gOf_cut rfl), by rw [gOf_cut rfl]; exact h24,
        ?_, ?_, ?_⟩, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩⟩
    · obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := ld) (x := 32) (n0 := 552) rfl hr hb
      exact ⟨by decide, by decide, by decide, _, node_blk hB.1.1 hL, 0, by simp,
        by rw [g32 _ rfl, BitVec.add_zero]⟩
    · rw [gOf_some rfl, gOf_some rfl]; simp only [Sym.eval, envAt_vars]; rw [and7_toNat, h24]
      show 0 % 2 ^ 64 < h % 8; omega
    · rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]; rw [and7_toNat, h24]
    · rw [g32 _ rfl, gOf_some rfl]; show NodeD _ _ _ _ (h - (0 : BitVec 64).toNat) _
      simpa using hND

/-- **The lazy root's descent a step at a time**: another step, the loop by 8, or the first leaf. -/
theorem ld_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) ld (PLd rt σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      (At2 k m0 368 Out0 (Hp σ0 m0) ld (PLd rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .ld g'' < μ .ld g') ∨
      (At2 k m0 368 Out0 (Hp σ0 m0) (lx 0) (PLx rt σ0 m0 f g tf tg 0) g'' st' (rtRel σ0.own) ∧
        μ (.lx 0) g'' < μ .ld g') ∨
      (At2 k m0 368 Out0 (Hp σ0 m0) lt (PLt rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .lt g'' < μ .ld g')) st := by
  have hS' : 368 ≤ S := by unfold addScaledStack at hS; omega
  obtain ⟨t, h, hB, h24, h3536, h36, hND⟩ := hA.p
  have hc : Std0 ld = true := by decide
  have hh : (g' 35).toNat < h := by have := Nat.mod_le h 8; omega
  rw [show h - (g' 35).toNat = (h - (g' 35).toNat - 1) + 1 by omega] at hND
  obtain ⟨hL, a', h544, hND', hL'⟩ := lazy_child hND
  have hload : (ld.envAt k g' st.data).load 6 544 8 = a' :=
    (node_load hpre hS' hA hc hB.1 hL (r := 6) (n := 552) rfl (by simp) h544).trans (by simp)
  have g32 : ∀ σ : List (Nat × Sym), σ.lookup 32 = some (.load 6 544 8) →
      gOf σ (ld.envAt k g' st.data) 32 = a' := fun σ hσ => by rw [gOf_some hσ]; exact hload
  have h35 : (g' 35).toNat + 1 < 2 ^ 64 := by have := Nat.mod_lt h (show 8 > 0 by decide); omega
  have cs := c_succ (env := ld.envAt k g' st.data) (x := .var 35) (y := .var 36) h35
  have c8 := c_lt8 (env := ld.envAt k g' st.data) (x := .var 24)
  simp only [Sym.eval, envAt_vars, h24] at cs c8
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wLd ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    trivial⟩
  · -- another step
    have hne : ¬(g' 36).toNat = (g' 35).toNat + 1 := by
      have a := hcd.1; dsimp only at a; rw [sb_not, cs] at a; exact not_dec_true a
    have e35 : (gOf [(32, .load 6 544 8), (35, .bin .add .W64 (.var 35) (.lit 1))]
        (ld.envAt k g' st.data) 35).toNat = (g' 35).toNat + 1 := by
      rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]; exact add_one h35
    have hr0 : h - (g' 35).toNat - 1 ≠ 0 := by omega
    simp only [hr0, ↓reduceIte] at hL'
    refine .done _ ⟨_, .inl ⟨next_oth (B := ld) (P' := PLd rt σ0 m0 f g tf tg)
        (σ := [(32, .load 6 544 8), (35, .bin .add .W64 (.var 35) (.lit 1))])
      hpre hS' hA hc hm hpc rfl rfl (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      (fun r hr b n hb => ?_) rfl (fun q hq => by simp [ld, mk] at hq)
      ⟨t, h, base_leaf hpre hS' hA hc hm (by decide +kernel) hB (gOf_cut rfl), by rw [gOf_cut rfl]; exact h24,
        by rw [e35, gOf_cut rfl]; omega, by rw [gOf_cut rfl]; exact h36,
        by rw [e35, g32 _ rfl, show h - ((g' 35).toNat + 1) = h - (g' 35).toNat - 1 by omega]; exact hND'⟩,
            mu_loc rfl rfl (by simp only [loc, upC]; rw [e35]; omega)⟩⟩
    obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := ld) (x := 32) (n0 := 552) rfl hr hb
    exact ⟨by decide, by decide, by decide, _, node_blk hB.1.1 hL', 0, by simp,
      by rw [g32 _ rfl, BitVec.add_zero]⟩
  · -- the loop by 8
    have h8 : 8 ≤ h := by
      have a := hcd.1; dsimp only at a; rw [sb_not, c8] at a; exact Nat.le_of_not_lt (not_dec_true a)
    have heq : (g' 36).toNat = (g' 35).toNat + 1 := by
      have a := hcd.2.1; dsimp only at a; rw [sb_not, cs] at a; exact not_dec_false a
    have e35 : (gOf [(32, .load 6 544 8), (35, .bin .sub .W64 (.var 24) (.bin .add .W64 (.var 35) (.lit 1)))]
        (ld.envAt k g' st.data) 35).toNat = h - ((g' 35).toNat + 1) := by
      rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]
      rw [sub_toNat (by rw [add_one h35, h24]; omega), add_one h35, h24]
    have hr0 : h - (g' 35).toNat - 1 ≠ 0 := by omega
    simp only [hr0, ↓reduceIte] at hL'
    refine .done _ ⟨_, .inr (.inl ⟨next_oth (B := lx 0) (P' := PLx rt σ0 m0 f g tf tg 0)
      (σ := [(32, .load 6 544 8), (35, .bin .sub .W64 (.var 24) (.bin .add .W64 (.var 35) (.lit 1)))])
      hpre hS' hA hc hm hpc rfl rfl (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      (fun r hr b n hb => ?_) rfl (fun q hq => by simp [lx, mk] at hq)
      ⟨t, h, base_leaf hpre hS' hA hc hm (by decide +kernel) hB (gOf_cut rfl), by rw [e35]; omega,
        by rw [e35]; omega,
        by rw [e35, g32 _ rfl, Nat.sub_zero, show h - ((g' 35).toNat + 1) = h - (g' 35).toNat - 1 by omega]
           exact hND'⟩, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩)⟩
    obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := lx 0) (x := 32) (n0 := 552) rfl hr hb
    exact ⟨by decide, by decide, by decide, _, node_blk hB.1.1 hL', 0, by simp,
      by rw [g32 _ rfl, BitVec.add_zero]⟩
  · -- the first leaf
    have h8 : h < 8 := by
      have a := hcd.1; dsimp only at a; rw [sb_not, c8] at a; exact not_dec_false a
    have heq : (g' 36).toNat = (g' 35).toNat + 1 := by
      have a := hcd.2.1; dsimp only at a; rw [sb_not, cs] at a; exact not_dec_false a
    have hr0 : h - (g' 35).toNat - 1 = 0 := by rw [Nat.mod_eq_of_lt h8] at h36; omega
    rw [hr0] at hND'
    obtain ⟨hfe, hL0⟩ := nodeD_zero hND'
    refine .done _ ⟨_, .inr (.inr ⟨next_oth (B := lt) (P' := PLt rt σ0 m0 f g tf tg) (σ := [(32, .load 6 544 8)])
      hpre hS' hA hc hm hpc rfl rfl (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      (fun r hr b n hb => ?_) rfl (fun q hq => by simp [lt, mk] at hq)
      ⟨t, h, base_leaf hpre hS' hA hc hm (by decide +kernel) hB (gOf_cut rfl), by rw [hfe, g32 _ rfl]⟩, mu_rank rfl
          (by simp [Pos.Ok]) (by decide)⟩)⟩
    obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := lt) (x := 32) (n0 := 544) rfl hr hb
    exact ⟨by decide, by decide, by decide, _, node_blk hB.1.1 hL0.1, 0, le_rfl,
      by rw [g32 _ rfl, BitVec.add_zero]⟩

/-- **A load of the loop by 8 before the last**: the next node. -/
theorem lx_mid (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    {j : Nat} (hj : j < 7) {Sy : SState}
    (hw : run code jt cuts (lx j).i (lx j).S = some [⟨[], Sy, .at (lx (j + 1)).i⟩])
    (hok : edgeOk2 [(32, .load 6 544 8)] (lx j) (lx (j + 1)) 6 Sy [] = true)
    (hcov : ((lx j).dirty ++ []).all (covered [(32, .load 6 544 8)] [] (lx j) (lx (j + 1))) = true)
    (hww : writesWithin Sy [] = true) (hc : Std0 (lx j) = true) (hcB : Std0 (lx (j + 1)) = true)
    (hnro : ∀ r, r < (lx (j + 1)).rs.length → r ∉ (lx (j + 1)).ro → r = 0 ∨ r = 5)
    (hrob : 6 ∈ (lx (j + 1)).ro ∧ 6 ∉ (lx (j + 1)).born) (hbd : (lx (j + 1)).bounds = [])
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) (lx j) (PLx rt σ0 m0 f g tf tg j) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 Out0 (Hp σ0 m0) (lx (j + 1)) (PLx rt σ0 m0 f g tf tg (j + 1)) g'' st' (rtRel σ0.own) ∧
        μ (.lx (j + 1)) g'' < μ (.lx j) g') st := by
  have hS' : 368 ≤ S := by unfold addScaledStack at hS; omega
  obtain ⟨t, h, hB, h8d, h8le, hND⟩ := hA.p
  rw [show (g' 35).toNat - j = ((g' 35).toNat - j - 1) + 1 by omega] at hND
  obtain ⟨hL, a', h544, hND', hL'⟩ := lazy_child hND
  have hr0 : (g' 35).toNat - j - 1 ≠ 0 := by omega
  simp only [hr0, ↓reduceIte] at hL'
  have hload : ((lx j).envAt k g' st.data).load 6 544 8 = a' :=
    (node_load hpre hS' hA hc hB.1 hL (r := 6) (n := 552) rfl (by simp) h544).trans (by simp)
  have g32 : gOf [(32, .load 6 544 8)] ((lx j).envAt k g' st.data) 32 = a' := by
    rw [gOf_some rfl]; exact hload
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _
      ⟨_, ⟨next_oth (B := lx (j + 1))
          (P' := PLx rt σ0 m0 f g tf tg (j + 1)) hpre hS' hA hc hm hpc rfl rfl hok hcov hcB hnro
    (fun r hr b n hb => ?_) rfl (fun q hq => by rw [hbd] at hq; cases hq)
    ⟨t, h, base_leaf hpre hS' hA hc hm hww hB (gOf_cut rfl), by rw [gOf_cut rfl]; exact h8d,
      by rw [gOf_cut rfl]; exact h8le,
      by rw [gOf_cut rfl, g32, show (g' 35).toNat - (j + 1) = (g' 35).toNat - j - 1 by omega]; exact hND'⟩,
          mu_loc rfl rfl (by simp only [loc]; rw [gOf_cut rfl]; omega)⟩⟩,
    trivial⟩
  obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := lx (j + 1)) (x := 32) (n0 := 552) rfl hr hb
  exact ⟨hrob.1, hrob.2, by decide, _, node_blk hB.1.1 hL', 0, by simp, by rw [g32, BitVec.add_zero]⟩

theorem lx0_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) (lx 0) (PLx rt σ0 m0 f g tf tg 0) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 Out0 (Hp σ0 m0) (lx 1) (PLx rt σ0 m0 f g tf tg 1) g'' st' (rtRel σ0.own) ∧
        μ (.lx 1) g'' < μ (.lx 0) g') st :=
  lx_mid hp hpre hS (by decide) wLx0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) rfl hA

theorem lx1_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) (lx 1) (PLx rt σ0 m0 f g tf tg 1) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 Out0 (Hp σ0 m0) (lx 2) (PLx rt σ0 m0 f g tf tg 2) g'' st' (rtRel σ0.own) ∧
        μ (.lx 2) g'' < μ (.lx 1) g') st :=
  lx_mid hp hpre hS (by decide) wLx1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) rfl hA

theorem lx2_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) (lx 2) (PLx rt σ0 m0 f g tf tg 2) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 Out0 (Hp σ0 m0) (lx 3) (PLx rt σ0 m0 f g tf tg 3) g'' st' (rtRel σ0.own) ∧
        μ (.lx 3) g'' < μ (.lx 2) g') st :=
  lx_mid hp hpre hS (by decide) wLx2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) rfl hA

theorem lx3_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) (lx 3) (PLx rt σ0 m0 f g tf tg 3) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 Out0 (Hp σ0 m0) (lx 4) (PLx rt σ0 m0 f g tf tg 4) g'' st' (rtRel σ0.own) ∧
        μ (.lx 4) g'' < μ (.lx 3) g') st :=
  lx_mid hp hpre hS (by decide) wLx3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) rfl hA

theorem lx4_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) (lx 4) (PLx rt σ0 m0 f g tf tg 4) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 Out0 (Hp σ0 m0) (lx 5) (PLx rt σ0 m0 f g tf tg 5) g'' st' (rtRel σ0.own) ∧
        μ (.lx 5) g'' < μ (.lx 4) g') st :=
  lx_mid hp hpre hS (by decide) wLx4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) rfl hA

theorem lx5_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) (lx 5) (PLx rt σ0 m0 f g tf tg 5) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 Out0 (Hp σ0 m0) (lx 6) (PLx rt σ0 m0 f g tf tg 6) g'' st' (rtRel σ0.own) ∧
        μ (.lx 6) g'' < μ (.lx 5) g') st :=
  lx_mid hp hpre hS (by decide) wLx5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) rfl hA

theorem lx6_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) (lx 6) (PLx rt σ0 m0 f g tf tg 6) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 Out0 (Hp σ0 m0) (lx 7) (PLx rt σ0 m0 f g tf tg 7) g'' st' (rtRel σ0.own) ∧
        μ (.lx 7) g'' < μ (.lx 6) g') st :=
  lx_mid hp hpre hS (by decide) wLx6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) rfl hA

/-- **The loop by 8's last load**: 8 more steps, or the first leaf. -/
theorem lx7_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) (lx 7) (PLx rt σ0 m0 f g tf tg 7) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      (At2 k m0 368 Out0 (Hp σ0 m0) (lx 0) (PLx rt σ0 m0 f g tf tg 0) g'' st' (rtRel σ0.own) ∧
        μ (.lx 0) g'' < μ (.lx 7) g') ∨
      (At2 k m0 368 Out0 (Hp σ0 m0) lt (PLt rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .lt g'' < μ (.lx 7) g')) st := by
  have hS' : 368 ≤ S := by unfold addScaledStack at hS; omega
  obtain ⟨t, h, hB, h8d, h8le, hND⟩ := hA.p
  have hc : Std0 (lx 7) = true := by decide
  rw [show (g' 35).toNat - 7 = ((g' 35).toNat - 8) + 1 by omega] at hND
  obtain ⟨hL, a', h544, hND', hL'⟩ := lazy_child hND
  have hload : ((lx 7).envAt k g' st.data).load 6 544 8 = a' :=
    (node_load hpre hS' hA hc hB.1 hL (r := 6) (n := 552) rfl (by simp) h544).trans (by simp)
  have g32 : ∀ σ : List (Nat × Sym), σ.lookup 32 = some (.load 6 544 8) →
      gOf σ ((lx 7).envAt k g' st.data) 32 = a' := fun σ hσ => by rw [gOf_some hσ]; exact hload
  have cs := c_sub8 (env := (lx 7).envAt k g' st.data) (x := .var 35) h8le
  simp only [Sym.eval, envAt_vars] at cs
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wLx7 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- 8 more steps
    have hne : (g' 35).toNat - 8 ≠ 0 := by
      have a := hcd.1; dsimp only at a; rw [sb_not, cs] at a; exact not_dec_true a
    have e35 : (gOf [(32, .load 6 544 8), (35, .bin .add .W64 (.lit 18446744073709551608) (.var 35))]
        ((lx 7).envAt k g' st.data) 35).toNat = (g' 35).toNat - 8 := by
      rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]; exact add_neg8 h8le
    simp only [hne, ↓reduceIte] at hL'
    refine .done _ ⟨_, .inl ⟨next_oth (B := lx 0) (P' := PLx rt σ0 m0 f g tf tg 0)
      (σ := [(32, .load 6 544 8), (35, .bin .add .W64 (.lit 18446744073709551608) (.var 35))])
      hpre hS' hA hc hm hpc rfl rfl (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      (fun r hr b n hb => ?_) rfl (fun q hq => by simp [lx, mk] at hq)
      ⟨t, h, base_leaf hpre hS' hA hc hm (by decide +kernel) hB (gOf_cut rfl), by rw [e35]; omega,
        by rw [e35]; omega, by rw [e35, g32 _ rfl, Nat.sub_zero]; exact hND'⟩, mu_loc rfl rfl
            (by simp only [loc]; rw [e35]; omega)⟩⟩
    obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := lx 0) (x := 32) (n0 := 552) rfl hr hb
    exact ⟨by decide, by decide, by decide, _, node_blk hB.1.1 hL', 0, by simp,
      by rw [g32 _ rfl, BitVec.add_zero]⟩
  · -- the first leaf
    have he : (g' 35).toNat - 8 = 0 := by
      have a := hcd.1; dsimp only at a; rw [sb_not, cs] at a; exact not_dec_false a
    rw [he] at hND'
    obtain ⟨hfe, hL0⟩ := nodeD_zero hND'
    refine .done _ ⟨_, .inr ⟨next_oth (B := lt) (P' := PLt rt σ0 m0 f g tf tg) (σ := [(32, .load 6 544 8)])
      hpre hS' hA hc hm hpc rfl rfl (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      (fun r hr b n hb => ?_) rfl (fun q hq => by simp [lt, mk] at hq)
      ⟨t, h, base_leaf hpre hS' hA hc hm (by decide +kernel) hB (gOf_cut rfl), by rw [hfe, g32 _ rfl]⟩, mu_rank rfl
          (by simp [Pos.Ok]) (by decide)⟩⟩
    obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := lt) (x := 32) (n0 := 544) rfl hr hb
    exact ⟨by decide, by decide, by decide, _, node_blk hB.1.1 hL0.1, 0, le_rfl,
      by rw [g32 _ rfl, BitVec.add_zero]⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
