module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Climb
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.DyingNext.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FieldEDyingNext

/-!
# `dying_next`: the descent to the next leaf edge

From the edge after the entry, down the first edges to a leaf: a step at a time while the steps
done (ghost 27) are below the height's low three bits (`nr_step`), then by 8 (`nx0_step` the edge
word's node, `nx_mid` a step of `desc_step`, `nx7_step` the last load of 8). At the leaf the function
returns the entry's handle and the leaf's first edge (`step_ret`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables (UsizeAt.of_eq Node)
open ProverX64V3Clmul.Verifier.FieldEDyingNext

set_option Elab.async false

@[expose] public section

sym_walk wNr := run code (jumpTable code) cuts nr.i nr.S
sym_walk wNx0 := run code (jumpTable code) cuts (nx 0).i (nx 0).S
sym_walk wNx1 := run code (jumpTable code) cuts (nx 1).i (nx 1).S
sym_walk wNx2 := run code (jumpTable code) cuts (nx 2).i (nx 2).S
sym_walk wNx3 := run code (jumpTable code) cuts (nx 3).i (nx 3).S
sym_walk wNx4 := run code (jumpTable code) cuts (nx 4).i (nx 4).S
sym_walk wNx5 := run code (jumpTable code) cuts (nx 5).i (nx 5).S
sym_walk wNx6 := run code (jumpTable code) cuts (nx 6).i (nx 6).S
sym_walk wNx7 := run code (jumpTable code) cuts (nx 7).i (nx 7).S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fr : Front} {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState}

/-- The climbed nodes' blocks are the tree's. -/
theorem pre_blocks (hpre : DyingNextPre rt S σ0 fr m0) {n : Node} {h kk : Nat} (hs : Sit fr n h kk)
    {pre : List Step} {s : Step} {post : List Step} (hsp : Split m0.dmem n h kk pre s post) :
    ∀ f ∈ pre.map Step.blk, f ∈ fr.blocks := fun f hf => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
  exact (path_facts hpre hs).1 x (by rw [hsp.1]; exact List.mem_append_left _ hx)

/-- **The return after a step with an entry left**: the entry's handle, the next leaf edge `e`. -/
theorem step_ret (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn A P g st) (hc : Std A = true)
    {n : Node} {h kk : Nat} (hs : Sit fr n h kk) (hk : kk < count n) {pre : List Step} {s : Step}
    {post : List Step} (hsp : Split m0.dmem n h kk pre s post)
    (hM : Mem rt σ0 m0 fr.blocks (pre.map Step.blk) st.data)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {a : Sym}
    (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk 64 A.toCut Sy a lim = true) (hl : StdLim (A.dirty ++ lim) = true)
    {e : BitVec 64 × Nat} (hfe : frontEdge n (kk + 1) = e)
    (r0 : UsizeAt st'.data.dmem (reg m0 .rdi) s.addr.toNat)
    (r8 : UsizeAt st'.data.dmem (off (reg m0 .rdi) 8) pre.length)
    (r16 : UsizeAt st'.data.dmem (off (reg m0 .rdi) 16) s.idx)
    (i0 : UsizeAt st'.data.dmem (reg m0 .rsi) 1)
    (i8 : UsizeAt st'.data.dmem (off (reg m0 .rsi) 8) e.1.toNat)
    (i16 : UsizeAt st'.data.dmem (off (reg m0 .rsi) 16) 0)
    (i24 : UsizeAt st'.data.dmem (off (reg m0 .rsi) 24) e.2)
    (i64 : UsizeAt st'.data.dmem (off (reg m0 .rsi) 64) (count n - (kk + 1))) :
    Done rt S σ0 fr m0 st' := by
  have hcl : climbed n kk = pre.map Step.blk := hsp.2.2.2.2.1
  have hkv := hsp.2.2.2.1
  have hstep := step_some hs hk
  have hw : writesWithin Sy lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2
  have hl2 : StdLim lim = true := by
    simp only [StdLim, List.all_append, Bool.and_eq_true] at hl ⊢; exact hl.2
  have hF := pre_blocks hpre hs hsp
  have hM' := mem_leaf hpre hS hA hc hm hw hl2 hF hM
  refine ret_done hpre hS hA hc hm hpc hok hl (by rw [hstep, hcl]; exact hM)
    (by rw [hstep, hcl]; exact hF) ?_ ?_
  · exact iter_next hpre hs hk (by rw [hcl]; exact hM') i0 (by rw [hfe]; exact i8) i16
      (by rw [hfe]; exact i24) i64
  · rw [hstep, hkv]
    exact ⟨r0, r8, r16⟩

/-- **A load from an edge word region** (8 bytes at `a`, in a live block not freed). -/
theorem slot_load {F : List (BitVec 64 × Nat)} (hM : Mem rt σ0 m0 fr.blocks F st.data) {r : Nat}
    {a : BitVec 64} (hr : (A.regions g)[r]? = some (a, 8)) {b : BitVec 64 × Nat}
    (hb : Live fr.blocks F b) {o : Nat} (ho : o + 8 ≤ b.2) (ha : a = b.1 + BitVec.ofNat 64 o)
    {v : Nat} (hv : UsizeAt m0.dmem a v) : (A.envAt k g st.data).load r 0 8 = BitVec.ofNat 64 v := by
  refine load_usize ?_
  rw [Env.base_eq (env := A.envAt k g st.data) hr, BitVec.add_zero]
  subst ha
  exact keep_usize hM hb.1 hb.2 ho hv

omit [Host] in
/-- The equality test of the step loop: `incq %r8; cmpq %r8, %rdx`. -/
theorem cond_succ [Kraken.Labels] (env : Env) (h : (env.vars 27).toNat + 1 < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.var 28) (.bin .add .W64 (.var 27) (.lit 1))).eval env =
      decide ((env.vars 28).toNat = (env.vars 27).toNat + 1) := by
  simp only [SBool.eval, Sym.eval, cmp_eq]
  have e := add_one (x := env.vars 27) h
  by_cases hq : (env.vars 28).toNat = (env.vars 27).toNat + 1
  · rw [decide_eq_true hq, beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by rw [e, hq])
  · rw [decide_eq_false hq, beq_eq_false_iff_ne]
    exact fun he => hq (by rw [he, e])

omit [Host] in
/-- The loop by 8's test: `addq $-8; jne`. -/
theorem cond_sub8 [Kraken.Labels] (env : Env) (h : 8 ≤ (env.vars 29).toNat) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551608) (.var 29)) (.lit 0)).eval env =
      decide ((env.vars 29).toNat - 8 = 0) := by
  simp only [SBool.eval, Sym.eval, cmp_eq]
  have e := add_neg8 (x := env.vars 29) h
  by_cases hq : (env.vars 29).toNat - 8 = 0
  · rw [decide_eq_true hq, beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by rw [e, hq]; rfl)
  · rw [decide_eq_false hq, beq_eq_false_iff_ne]
    exact fun he => hq (by rw [← e, he]; rfl)

/-- `BaseN` across a leaf that writes nothing, its ghosts but those in `ex` kept. -/
theorem baseN_same (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn A P g st) (hc : Std A = true) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hww : writesWithin Sy [] = true)
    {n : Node} {h kk : Nat} {pre : List Step} {s : Step} {post : List Step}
    (hB : BaseN rt σ0 m0 fr n h kk pre s post g st.data) {g' : Nat → BitVec 64}
    (hg : ∀ j, j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 25 → g' j = g j) :
    BaseN rt σ0 m0 fr n h kk pre s post g' st'.data := by
  obtain ⟨⟨hs, hk, hM, h1, h23⟩, hsp, hne, h25, h21, h22⟩ := hB
  exact ⟨⟨hs, hk, mem_leaf hpre hS hA hc hm hww (by decide) (pre_blocks hpre hs hsp) hM,
    usize_same hA hm hww h1, by rw [hg 23 (by omega)]; exact h23⟩, hsp, hne,
    by rw [hg 25 (by omega)]; exact h25, by rw [hg 21 (by omega)]; exact h21,
    by rw [hg 22 (by omega)]; exact h22⟩

/-- **The descent a step at a time**: another step, the loop by 8, or the leaf. -/
theorem nr_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn nr (PNr rt σ0 m0 fr) g st) :
    Next k rt S σ0 fr m0 14 g st := by
  obtain ⟨n, h, kk, pre, s, post, hBN, h2728, h28, hSD⟩ := hA.p
  have hBN' := hBN
  obtain ⟨⟨hs, hk, hM, h1, h23⟩, hsp, hne, h25, h21, h22⟩ := hBN'
  have hc : Std nr = true := rfl
  obtain ⟨-, r1, r2, -⟩ := std_regions hA hc
  have hl := split_len hsp
  have hlen := (path_facts hpre hs).2.2.2.1
  have h21n : (g 21).toNat = pre.length := by rw [h21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpl : pre.length < (path n kk).length := by omega
  have hsi : s.idx ≤ 11 := by
    have := step_head hpre hs hpl; rw [stepAt_pre hsp.1] at this; have := this.1.1; omega
  have h22n : (g 22).toNat = s.idx := by rw [h22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h28le : (g 28).toNat ≤ (g 21).toNat := by rw [h28]; exact Nat.mod_le _ _
  rw [show (g 21).toNat - (g 27).toNat = ((g 21).toNat - (g 27).toNat - 1) + 1 by omega] at hSD
  obtain ⟨c, hcu, hND, b, hbL, o, ho, hba⟩ := slot_node hSD
  have h4 : (nr.regions g)[4]? = some (g 26, 8) := rfl
  have hload := slot_load (A := nr) (k := k) hM h4 hbL ho hba hcu
  have hcs := cond_succ (nr.envAt k g st.data) (by simp only [envAt_vars]; have := (g 28).isLt; omega)
  have c8 := cond_lt8 (nr.envAt k g st.data) 21
  simp only [envAt_vars] at hcs c8
  have hc0 : (nr.envAt k g st.data).load 4 0 8 = c.addr := hload.trans (by simp)
  have hc64 : count n - kk - 1 < 2 ^ 64 := by have := (sit_pre hpre hs).2.2.2.1.1; omega
  -- the next edge word, below a node above a leaf
  have hnext : ∀ (σ : List (Nat × Sym)), σ.lookup 26 = some (.bin .add .W64 (.load 4 0 8) (.lit 544)) →
      (gOf σ (nr.envAt k g st.data) 26) = c.addr + BitVec.ofNat 64 544 := fun σ hσ => by
    rw [gOf_some hσ]; simp only [Sym.eval]; rw [hc0, add_eq]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wNr ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    trivial⟩
  · -- another step
    have hne1 : (g 28).toNat ≠ (g 27).toNat + 1 := by
      have : (!(SBool.cmp .eq .W64 (.var 28) (.bin .add .W64 (.var 27) (.lit 1))).eval
        (nr.envAt k g st.data)) = true := hcd.1
      rw [hcs] at this; exact not_dec_true this
    rw [show (g 21).toNat - (g 27).toNat - 1 = ((g 21).toNat - (g 27).toNat - 2) + 1 by omega] at hND
    have hSD' := slot_next hND
    have hL := (nodeD_succ hND).1
    have hww : writesWithin wNr.S0 [] = true := by heavy_decide
    have e27 : (gOf [(26, .bin .add .W64 (.load 4 0 8) (.lit 544)), (27, .bin .add .W64 (.var 27) (.lit 1))]
        (nr.envAt k g st.data) 27).toNat = (g 27).toNat + 1 := by
      rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]; exact add_one (by have := (g 28).isLt; omega)
    have hB := next_std (B := nr) (P' := PNr rt σ0 m0 fr)
      (σ := [(26, .bin .add .W64 (.load 4 0 8) (.lit 544)), (27, .bin .add .W64 (.var 27) (.lit 1))])
      (p := 4) (lim := []) hA hm hpc (by heavy_decide) rfl rfl (by heavy_decide)
      (fresh_mk hpre hS hA hc hm (by decide) rfl rfl rfl hL.1 (o := 544) (n := 8) (by decide)
        (by simp) (by show some (gOf _ _ 26, 8) = _; rw [hnext _ rfl]))
      ⟨n, h, kk, pre, s, post, baseN_same hpre hS hA hc hm hww hBN fun j hj => by
          rcases hj with rfl | rfl | rfl | rfl <;> exact gOf_cut rfl,
        by rw [e27, gOf_cut rfl]; omega, by rw [gOf_cut rfl, gOf_cut rfl]; exact h28,
        by rw [hnext _ rfl, e27, gOf_cut rfl,
          show (g 21).toNat - ((g 27).toNat + 1) = (g 21).toNat - (g 27).toNat - 2 + 1 by omega]
           exact hSD'⟩
    refine .done _ (.inr ⟨14, _, hB, ?_⟩)
    rw [μ_nr, μ_nr, e27, gOf_cut rfl]
    unfold desc
    omega
  · -- the loop by 8
    have h8 : 8 ≤ (g 21).toNat := by
      have : (!(SBool.cmp .ult .W64 (.var 21) (.lit 8)).eval (nr.envAt k g st.data)) = true := hcd.1
      rw [c8] at this; exact Nat.le_of_not_lt (not_dec_true this)
    have heq : (g 28).toNat = (g 27).toNat + 1 := by
      have : (!(SBool.cmp .eq .W64 (.var 28) (.bin .add .W64 (.var 27) (.lit 1))).eval
        (nr.envAt k g st.data)) = false := hcd.2.1
      rw [hcs] at this; exact not_dec_false this
    have hr8 : 8 ≤ (g 21).toNat - (g 27).toNat - 1 := by omega
    rw [show (g 21).toNat - (g 27).toNat - 1 = ((g 21).toNat - (g 27).toNat - 2) + 1 by omega] at hND
    have hSD' := slot_next hND
    have hL := (nodeD_succ hND).1
    have hww : writesWithin wNr.S1 [] = true := by heavy_decide
    have e29 : (gOf [(26, .bin .add .W64 (.load 4 0 8) (.lit 544)),
        (29, .bin .sub .W64 (.var 21) (.bin .add .W64 (.var 27) (.lit 1)))]
        (nr.envAt k g st.data) 29).toNat = (g 21).toNat - (g 27).toNat - 1 := by
      rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]
      rw [sub_toNat (by rw [add_one (by have := (g 28).isLt; omega)]; omega),
        add_one (by have := (g 28).isLt; omega)]
      omega
    have hB := next_std (B := nx 0) (P' := PNx rt σ0 m0 fr 0)
      (σ := [(26, .bin .add .W64 (.load 4 0 8) (.lit 544)),
        (29, .bin .sub .W64 (.var 21) (.bin .add .W64 (.var 27) (.lit 1)))])
      (p := 4) (lim := []) hA hm hpc (by heavy_decide) rfl rfl (by heavy_decide)
      (fresh_mk hpre hS hA hc hm (by decide) rfl rfl rfl hL.1 (o := 544) (n := 8) (by decide)
        (by simp) (by show some (gOf _ _ 26, 8) = _; rw [hnext _ rfl]))
      ⟨n, h, kk, pre, s, post, baseN_same hpre hS hA hc hm hww hBN fun j hj => by
          rcases hj with rfl | rfl | rfl | rfl <;> exact gOf_cut rfl,
        by rw [e29]; omega, by rw [e29]; omega,
        by simp only [↓reduceIte]; rw [hnext _ rfl, e29,
          show (g 21).toNat - (g 27).toNat - 1 = (g 21).toNat - (g 27).toNat - 2 + 1 by omega]
           exact hSD'⟩
    refine .done _ (.inr ⟨15 + 0, _, by rw [node_nx (by decide), fact_nx rt σ0 m0 fr (by decide)]; exact hB,
      ?_⟩)
    rw [μ_nx (by decide), μ_nr, e29]
    unfold desc
    omega
  · -- the leaf
    have h8 : (g 21).toNat < 8 := by
      have : (!(SBool.cmp .ult .W64 (.var 21) (.lit 8)).eval (nr.envAt k g st.data)) = false := hcd.1
      rw [c8] at this; exact not_dec_false this
    have heq : (g 28).toNat = (g 27).toNat + 1 := by
      have : (!(SBool.cmp .eq .W64 (.var 28) (.bin .add .W64 (.var 27) (.lit 1))).eval
        (nr.envAt k g st.data)) = false := hcd.2.1
      rw [hcs] at this; exact not_dec_false this
    rw [show (g 21).toNat - (g 27).toNat - 1 = 0 by rw [Nat.mod_eq_of_lt h8] at h28; omega] at hND
    obtain ⟨hfe, -⟩ := nodeD_zero hND
    have r0 := usize_wrote (o := 0) (v := .var 25) hm r1 (by decide) (by heavy_decide)
    have r8 := usize_wrote (o := 8) (v := .var 21) hm r1 (by decide) (by heavy_decide)
    have r16 := usize_wrote (o := 16) (v := .var 22) hm r1 (by decide) (by heavy_decide)
    have i8 := usize_wrote (o := 8) (v := .load 4 0 8) hm r2 (by decide) (by heavy_decide)
    have i16 := usize_wrote (o := 16) (v := .lit 0) hm r2 (by decide) (by heavy_decide)
    have i24 := usize_wrote (o := 24) (v := .lit 0) hm r2 (by decide) (by heavy_decide)
    have i0 := usize_kept (o := 0) hm r2 (by decide) (by heavy_decide) (by rw [off0]; exact h1)
    have i64 := len_word hA hc hm (by decide) (by heavy_decide) hc64 h23
    simp only [Sym.eval, envAt_vars, h25, h21n, h22n, hc0] at r0 r8 r16 i8 i16 i24
    rw [off0] at r0 i0
    refine .done _ (.inl (step_ret hpre hS hA hc hs hk hsp hM hm hpc
      (lim := [(1, 16, 24), (1, 8, 16), (1, 0, 8), (2, 24, 32), (2, 16, 24), (2, 8, 16)])
      (by heavy_decide) (by decide) hfe r0 (by simpa [h21, Nat.mod_eq_of_lt (show pre.length < 2 ^ 64 by omega)] using r8)
      (by simpa [h22, Nat.mod_eq_of_lt (show s.idx < 2 ^ 64 by omega)] using r16) i0 i8
      (by simpa using i16) (by simpa using i24)
      (by rw [show count n - (kk + 1) = count n - kk - 1 by omega]; exact i64)))

/-- `BaseN` after a step of a descent, its ghosts but 19 kept. -/
theorem baseN_step {n : Node} {h kk : Nat} {pre : List Step} {s : Step} {post : List Step}
    {d : MachineData} (hB : BaseN rt σ0 m0 fr n h kk pre s post g d) {d' : MachineData}
    (hs' : ∀ a, d'.dmem.get? a = d.dmem.get? a) (hM' : Mem rt σ0 m0 fr.blocks (pre.map Step.blk) d')
    {g' : Nat → BitVec 64} (hg : ∀ j, j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 25 → g' j = g j) :
    BaseN rt σ0 m0 fr n h kk pre s post g' d' := by
  obtain ⟨⟨hs, hk, -, h1, h23⟩, hsp, hne, h25, h21, h22⟩ := hB
  exact ⟨⟨hs, hk, hM', UsizeAt.of_eq h1 fun _ _ => hs' _, by rw [hg 23 (by omega)]; exact h23⟩, hsp,
    hne, by rw [hg 25 (by omega)]; exact h25, by rw [hg 21 (by omega)]; exact h21,
    by rw [hg 22 (by omega)]; exact h22⟩

/-- **The loop by 8's first load**: the edge word's node. -/
theorem nx0_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (nx 0) (PNx rt σ0 m0 fr 0) g st) :
    Next k rt S σ0 fr m0 (15 + 0) g st := by
  obtain ⟨n, h, kk, pre, s, post, hBN, h8d, h8le, hSD⟩ := hA.p
  simp only [↓reduceIte] at hSD
  have hc : Std (nx 0) = true := rfl
  have hM := hBN.1.2.2.1
  rw [show (g 29).toNat = ((g 29).toNat - 1) + 1 by omega] at hSD
  obtain ⟨c, hcu, hND, b, hbL, o, ho, hba⟩ := slot_node hSD
  have h4 : ((nx 0).regions g)[4]? = some (g 26, 8) := rfl
  have hc0 : ((nx 0).envAt k g st.data).load 4 0 8 = c.addr :=
    (slot_load (A := nx 0) (k := k) hM h4 hbL ho hba hcu).trans (by simp)
  rw [show (g 29).toNat - 1 = ((g 29).toNat - 2) + 1 by omega] at hND
  have hL := (nodeD_succ hND).1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wNx0 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hww : writesWithin wNx0.S0 [] = true := by heavy_decide
  have hF := pre_blocks hpre hBN.1.1 hBN.2.1
  have hM' := mem_leaf hpre hS hA hc hm hww (by decide) hF hM
  have g19 : gOf [(19, .load 4 0 8)] ((nx 0).envAt k g st.data) 19 = c.addr := by
    rw [gOf_some rfl]; exact hc0
  have hB := next_std (B := nx 1) (P' := PNx rt σ0 m0 fr 1) (σ := [(19, .load 4 0 8)]) (p := 4)
    (lim := []) hA hm hpc (by heavy_decide) rfl rfl (by heavy_decide)
    (fresh_mk hpre hS hA hc hm (by decide) rfl rfl rfl hL.1 (o := 0) (n := 552) (by decide) (by simp)
      (by show some (gOf _ _ 19, 552) = _; rw [g19, BitVec.add_zero]))
    ⟨n, h, kk, pre, s, post, baseN_step hBN (same_all hA hm hww) hM' fun j hj => by
        rcases hj with rfl | rfl | rfl | rfl <;> exact gOf_cut rfl,
      by rw [gOf_cut rfl]; exact h8d, by rw [gOf_cut rfl]; exact h8le,
      by simp only [Nat.one_ne_zero, ↓reduceIte]; rw [g19, gOf_cut rfl,
        show (g 29).toNat - 1 = (g 29).toNat - 2 + 1 by omega]; exact hND⟩
  refine .done _ (.inr ⟨15 + 1, _, by rw [node_nx (by decide), fact_nx rt σ0 m0 fr (by decide)]; exact hB,
    ?_⟩)
  rw [μ_nx (by decide), μ_nx (by decide), gOf_cut rfl]
  unfold desc
  omega

/-- **A load of the loop by 8 before the last.** -/
theorem nx_mid (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S) {j : Nat}
    (hj : 1 ≤ j ∧ j < 7) {Sy : SState}
    (hw : run code (jumpTable code) cuts (nx j).i (nx j).S = some [⟨[], Sy, .at (nx (j + 1)).i⟩])
    (hok : edgeOk2 [(19, .load 4 544 8)] (nx j) (nx (j + 1)) 4 Sy [] = true)
    (hcov : ((nx j).dirty ++ []).all (covered [(19, .load 4 544 8)] [] (nx j) (nx (j + 1))) = true)
    (hww : writesWithin Sy [] = true) (hA4 : ((nx j).regions g)[4]? = some (g 19, 552))
    (hc : Std (nx j) = true) (hcB : Std (nx (j + 1)) = true) (hB4 : (nx (j + 1)).rs[4]? = some (19, 552))
    (hlen : (nx (j + 1)).rs.length = 5) (hborn : (nx (j + 1)).born = [4])
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (nx j) (PNx rt σ0 m0 fr j) g st) :
    Next k rt S σ0 fr m0 (15 + j) g st := by
  obtain ⟨n, h, kk, pre, s, post, hBN, h8d, h8le, hND⟩ := hA.p
  simp only [show j ≠ 0 by omega, ↓reduceIte] at hND
  rw [show (g 29).toNat - j = ((g 29).toNat - j - 1) + 1 by omega] at hND
  refine Eventually.mono (desc_step (P' := PNx rt σ0 m0 fr (j + 1)) hp hpre hS hA hw hok hcov hww
    hA4 hc hcB (nB := 552) hB4 hlen hborn rfl rfl ⟨by decide, le_rfl⟩ hND (by omega) hBN.1.2.2.1
    (pre_blocks hpre hBN.1.1 hBN.2.1) fun g' d' hs' hM' hg hN => ?_) fun st' hst => ?_
  · have e29 := hg 29 (by decide)
    refine ⟨n, h, kk, pre, s, post, baseN_step hBN hs' hM' fun j hj => hg j (by omega), e29 ▸ h8d,
      e29 ▸ h8le, ?_⟩
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [e29, show (g 29).toNat - (j + 1) = (g 29).toNat - j - 1 by omega]
    exact hN
  · obtain ⟨g', hA', hg⟩ := hst
    refine .inr ⟨15 + (j + 1), g', by rw [node_nx (by omega), fact_nx rt σ0 m0 fr (by omega)]; exact hA', ?_⟩
    rw [μ_nx (by omega), μ_nx (by omega), hg 29 (by decide)]
    unfold desc
    omega

theorem nx1_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (nx 1) (PNx rt σ0 m0 fr 1) g st) :
    Next k rt S σ0 fr m0 (15 + 1) g st :=
  nx_mid hp hpre hS (by decide) wNx1 (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl rfl rfl
    rfl rfl rfl hA

theorem nx2_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (nx 2) (PNx rt σ0 m0 fr 2) g st) :
    Next k rt S σ0 fr m0 (15 + 2) g st :=
  nx_mid hp hpre hS (by decide) wNx2 (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl rfl rfl
    rfl rfl rfl hA

theorem nx3_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (nx 3) (PNx rt σ0 m0 fr 3) g st) :
    Next k rt S σ0 fr m0 (15 + 3) g st :=
  nx_mid hp hpre hS (by decide) wNx3 (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl rfl rfl
    rfl rfl rfl hA

theorem nx4_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (nx 4) (PNx rt σ0 m0 fr 4) g st) :
    Next k rt S σ0 fr m0 (15 + 4) g st :=
  nx_mid hp hpre hS (by decide) wNx4 (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl rfl rfl
    rfl rfl rfl hA

theorem nx5_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (nx 5) (PNx rt σ0 m0 fr 5) g st) :
    Next k rt S σ0 fr m0 (15 + 5) g st :=
  nx_mid hp hpre hS (by decide) wNx5 (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl rfl rfl
    rfl rfl rfl hA

theorem nx6_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (nx 6) (PNx rt σ0 m0 fr 6) g st) :
    Next k rt S σ0 fr m0 (15 + 6) g st :=
  nx_mid hp hpre hS (by decide) wNx6 (by heavy_decide) (by heavy_decide) (by heavy_decide) rfl rfl rfl
    rfl rfl rfl hA

/-- **The loop by 8's last load**: 8 more steps from the next edge word, or the leaf. -/
theorem nx7_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (nx 7) (PNx rt σ0 m0 fr 7) g st) :
    Next k rt S σ0 fr m0 (15 + 7) g st := by
  obtain ⟨n, h, kk, pre, s, post, hBN, h8d, h8le, hND⟩ := hA.p
  simp only [show (7 : Nat) ≠ 0 by decide, ↓reduceIte] at hND
  have hBN' := hBN
  obtain ⟨⟨hs, hk, hM, h1, h23⟩, hsp, hne, h25, h21, h22⟩ := hBN'
  have hc : Std (nx 7) = true := rfl
  obtain ⟨-, r1, r2, -⟩ := std_regions hA hc
  have hl := split_len hsp
  have hlen := (path_facts hpre hs).2.2.2.1
  have hpl : pre.length < (path n kk).length := by omega
  have hsi : s.idx ≤ 11 := by
    have := step_head hpre hs hpl; rw [stepAt_pre hsp.1] at this; have := this.1.1; omega
  have h21n : (g 21).toNat = pre.length := by rw [h21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h22n : (g 22).toNat = s.idx := by rw [h22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc64 : count n - kk - 1 < 2 ^ 64 := by have := (sit_pre hpre hs).2.2.2.1.1; omega
  rw [show (g 29).toNat - 7 = ((g 29).toNat - 8) + 1 by omega] at hND
  obtain ⟨hL, a', h544, hND', hL'⟩ := nodeD_succ hND
  have h4 : ((nx 7).regions g)[4]? = some ((g 19, 640).1, 552) := rfl
  have hc0 : ((nx 7).envAt k g st.data).load 4 544 8 = a' :=
    (load_live (A := nx 7) (k := k) hM hL h4 (by simp) h544).trans (by simp)
  have hcs := cond_sub8 ((nx 7).envAt k g st.data) (by simp only [envAt_vars]; omega)
  simp only [envAt_vars] at hcs
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wNx7 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- 8 more steps
    have hne8 : (g 29).toNat - 8 ≠ 0 := by
      have : (!(SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551608) (.var 29)) (.lit 0)).eval
        ((nx 7).envAt k g st.data)) = true := hcd.1
      rw [hcs] at this; exact not_dec_true this
    rw [show (g 29).toNat - 8 = ((g 29).toNat - 9) + 1 by omega] at hND'
    have hSD' := slot_next hND'
    have hLa := (nodeD_succ hND').1
    have hww : writesWithin wNx7.S0 [] = true := by heavy_decide
    have hM' := mem_leaf hpre hS hA hc hm hww (by decide) (pre_blocks hpre hs hsp) hM
    have g26 : gOf [(26, .bin .add .W64 (.load 4 544 8) (.lit 544)),
        (29, .bin .add .W64 (.lit 18446744073709551608) (.var 29))] ((nx 7).envAt k g st.data) 26 =
        a' + BitVec.ofNat 64 544 := by
      rw [gOf_some rfl]; simp only [Sym.eval]; rw [hc0, add_eq]
    have g29 : (gOf [(26, .bin .add .W64 (.load 4 544 8) (.lit 544)),
        (29, .bin .add .W64 (.lit 18446744073709551608) (.var 29))] ((nx 7).envAt k g st.data) 29).toNat =
        (g 29).toNat - 8 := by
      rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]; exact add_neg8 h8le
    have hB := next_std (B := nx 0) (P' := PNx rt σ0 m0 fr 0)
      (σ := [(26, .bin .add .W64 (.load 4 544 8) (.lit 544)),
        (29, .bin .add .W64 (.lit 18446744073709551608) (.var 29))]) (p := 4) (lim := [])
      hA hm hpc (by heavy_decide) rfl rfl (by heavy_decide)
      (fresh_mk hpre hS hA hc hm (by decide) rfl rfl rfl hLa.1 (o := 544) (n := 8) (by decide)
        (by simp) (by show some (gOf _ _ 26, 8) = _; rw [g26]))
      ⟨n, h, kk, pre, s, post, baseN_step hBN (same_all hA hm hww) hM' fun j hj => by
          rcases hj with rfl | rfl | rfl | rfl <;> exact gOf_cut rfl,
        by rw [g29]; omega, by rw [g29]; omega,
        by simp only [↓reduceIte]; rw [g26, g29, show (g 29).toNat - 8 = (g 29).toNat - 9 + 1 by omega]
           exact hSD'⟩
    refine .done _ (.inr ⟨15 + 0, _, by rw [node_nx (by decide), fact_nx rt σ0 m0 fr (by decide)]; exact hB,
      ?_⟩)
    rw [μ_nx (by decide), μ_nx (by decide), g29]
    unfold desc
    omega
  · -- the leaf
    have he8 : (g 29).toNat - 8 = 0 := by
      have : (!(SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551608) (.var 29)) (.lit 0)).eval
        ((nx 7).envAt k g st.data)) = false := hcd.1
      rw [hcs] at this; exact not_dec_false this
    rw [he8] at hND'
    obtain ⟨hfe, -⟩ := nodeD_zero hND'
    have hrdx := hA.m.regs .rdx (.lit 0) rfl
    have r0 := usize_wrote (o := 0) (v := .var 25) hm r1 (by decide) (by heavy_decide)
    have r8 := usize_wrote (o := 8) (v := .var 21) hm r1 (by decide) (by heavy_decide)
    have r16 := usize_wrote (o := 16) (v := .var 22) hm r1 (by decide) (by heavy_decide)
    have i8 := usize_wrote (o := 8) (v := .load 4 544 8) hm r2 (by decide) (by heavy_decide)
    have i16 := usize_wrote (o := 16) (v := .lit 0) hm r2 (by decide) (by heavy_decide)
    have i24 := usize_wrote (o := 24) (v := .lit 0) hm r2 (by decide) (by heavy_decide)
    have i0 := usize_kept (o := 0) hm r2 (by decide) (by heavy_decide) (by rw [off0]; exact h1)
    have i64 := len_word hA hc hm (by decide) (by heavy_decide) hc64 h23
    simp only [Sym.eval, envAt_vars, h25, h21n, h22n, hc0] at r0 r8 r16 i8 i16 i24
    rw [off0] at r0 i0
    refine .done _ (.inl (step_ret hpre hS hA hc hs hk hsp hM hm hpc
      (lim := [(1, 16, 24), (1, 8, 16), (1, 0, 8), (2, 24, 32), (2, 16, 24), (2, 8, 16)])
      (by heavy_decide) (by decide) hfe r0
      (by simpa [h21, Nat.mod_eq_of_lt (show pre.length < 2 ^ 64 by omega)] using r8)
      (by simpa [h22, Nat.mod_eq_of_lt (show s.idx < 2 ^ 64 by omega)] using r16) i0 i8
      (by simpa using i16) (by simpa using i24)
      (by rw [show count n - (kk + 1) = count n - kk - 1 by omega]; exact i64)))

end

end

end ProverAsm.Bus.X64.LayoutOf.DyingNext
