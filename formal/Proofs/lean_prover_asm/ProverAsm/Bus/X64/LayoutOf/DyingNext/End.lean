module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Link
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Bus.X64.LayoutOf.DyingNext.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FieldEDyingNext

/-!
# `dying_next`: the climb that frees the front's path, with none left

At the path's `j`th node (`z`, after `free` of the one below `za`), its `parent` word decides: below
the root, `free` it (`zl_step`) and go up; at the root, `free` it (`zc_step`), and the whole path is
freed (`pathBlocks`), the result none.
-/

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables (UsizeAt.of_eq Node)
open ProverX64V3Clmul.Verifier.FieldEDyingNext

set_option Elab.async false

@[expose] public section

sym_walk wZ := run code (jumpTable code) cuts z.i z.S
sym_walk wZa := run code (jumpTable code) cuts za.i za.S
sym_walk wZl := run code (jumpTable code) cuts zl.i zl.S
sym_walk wZc := run code (jumpTable code) cuts zc.i zc.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {fr : Front} {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState}

omit [Host] in
/-- `testq` with `je`: the value is zero. -/
theorem zero_cond [Kraken.Labels] {env : Env} {x : Sym} {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval env = b) :
    b = true ↔ x.eval env = 0 := by
  rw [← h]
  simp only [SBool.eval, Sym.eval, cmp_eq, and_self, beq_iff_eq]
  rfl

/-- `BaseB` across a leaf that writes nothing. -/
theorem baseB_same {F : List (BitVec 64 × Nat)} {d d' : MachineData}
    (hs : ∀ a, d'.dmem.get? a = d.dmem.get? a) (hM' : Mem rt σ0 m0 fr.blocks F d')
    (h : BaseB rt σ0 m0 fr F d) : BaseB rt σ0 m0 fr F d' :=
  ⟨hM', UsizeAt.of_eq h.2.1 fun _ _ => hs _, UsizeAt.of_eq h.2.2 fun _ _ => hs _⟩

/-- `BaseB` after a call, the iterator as before. -/
theorem baseB_iter {F F' : List (BitVec 64 × Nat)} {d d' : MachineData}
    (hs : ∀ j < 72, d'.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 j) =
      d.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 j)) (hM' : Mem rt σ0 m0 fr.blocks F' d')
    (h : BaseB rt σ0 m0 fr F d) : BaseB rt σ0 m0 fr F' d' :=
  ⟨hM', UsizeAt.of_eq h.2.1 fun i hi => hs i (by omega),
    UsizeAt.of_eq h.2.2 fun i hi => by rw [off, addr_add]; exact hs _ (by omega)⟩

/-- **At a path's node** (`z` or `za`), its region 4, the first `j` freed: below the root, to
`zl` with the parent; at the root, to `zc`. -/
theorem node_end (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn A P g st (Rl σ0 fr)) (hc : Std A = true)
    {n : Node} {h kk j : Nat} (hs : Sit fr n h kk) (hj : j < (path n kk).length)
    (hB : BaseB rt σ0 m0 fr (freedTo n kk j) st.data)
    (h4 : (A.regions g)[4]? = some ((stepAt n kk j).addr, 544)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hww : writesWithin Sy [] = true)
    {cnd : Bool} (hcd : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 4 0 8) (.load 4 0 8)) (.lit 0)).eval
      (A.envAt k g st.data) = cnd) :
    (∀ a, st'.data.dmem.get? a = st.data.dmem.get? a) ∧
      BaseB rt σ0 m0 fr (freedTo n kk j) st'.data ∧
      (cnd = false → j + 1 < (path n kk).length ∧
        (A.envAt k g st.data).load 4 0 8 = (stepAt n kk (j + 1)).addr) ∧
      (cnd = true → j + 1 = (path n kk).length) := by
  obtain ⟨hFb, -, hjF, -⟩ := freed_facts hpre hs hj
  have hpl := parent_load (A := A) (k := k) (st := st) hpre hs hj hB.1 hjF h4
  have hsame := same_all hA hm hww
  refine ⟨hsame, baseB_same hsame (mem_leaf hpre hS hA hc hm hww (by decide) hFb hB.1) hB,
    fun hf => ?_, fun ht => ?_⟩
  · have hz : ¬(A.envAt k g st.data).load 4 0 8 = 0 := fun h0 => by
      have := (zero_cond hcd).mpr h0; rw [hf] at this; cases this
    by_cases hj1 : j + 1 < (path n kk).length
    · exact ⟨hj1, (hpl.1 hj1).1⟩
    · exact absurd (hpl.2 hj1) hz
  · have hz := (zero_cond hcd).mp ht
    by_cases hj1 : j + 1 < (path n kk).length
    · exact absurd ((hpl.1 hj1).1.symm.trans hz) (hpl.1 hj1).2
    · omega

/-- **The parent's region at `zl`**, new at the edge. -/
theorem parent_fresh (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn A P g st (Rl σ0 fr)) (hc : Std A = true)
    {n : Node} {h kk j : Nat} (hs : Sit fr n h kk)
    (hj1 : j + 1 < (path n kk).length) (hM : Mem rt σ0 m0 fr.blocks (freedTo n kk j) st'.data)
    {σ : List (Nat × Sym)}
    (hσ : σ.all (fun q => q.1 != 17 && q.1 != 5 && q.1 != 4 && q.1 != 18) = true)
    (hl : (sv σ 25).eval (A.envAt k g st.data) = (stepAt n kk (j + 1)).addr) :
    Fresh2 m0 st'.data (Out σ0 S m0 fr.blocks) zl (gOf σ (A.envAt k g st.data)) 4 := by
  obtain ⟨-, hx1, -⟩ := freed_facts hpre hs hj1
  have hsz := path_size n kk (stepAt n kk (j + 1)) (by rw [stepAt_eq hj1]; exact List.getElem_mem hj1)
  refine fresh_mk hpre hS hA hc hσ rfl rfl rfl hx1 (next_notFreed hpre hs hj1) hM (o := 0) (n := 544)
    (by decide)
    (by simpa [Step.blk] using hsz) ?_
  show some (gOf σ (A.envAt k g st.data) 25, 544) = _
  rw [BitVec.add_zero]
  exact congrArg (fun a => some (a, 544)) hl

/-- **At the path's `j`th node.** -/
theorem z_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn z (PZ rt σ0 m0 fr) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 23 g st := by
  obtain ⟨n, h, kk, j, hs, hck, hB, hj, h19⟩ := hA.p
  have hc : Std z = true := rfl
  have h4 : (z.regions g)[4]? = some ((stepAt n kk j).addr, 544) := by
    show some (g 19, 544) = _; rw [h19]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wZ ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- the root
    obtain ⟨hsame, hB', -, hroot⟩ := node_end hpre hS hA hc hs hj hB h4 hm (by heavy_decide) hcd.1
    have hB2 := next_std (B := zc) (P' := PZc rt σ0 m0 fr) (σ := [(19, .ptr 4 0)]) (p := 4) (lim := []) hA hm hpc
      (by heavy_decide) rfl rfl (by heavy_decide) (fresh2_none (by decide))
      ⟨n, h, kk, j, hs, hck, hB', hroot rfl, by rw [gOf_ptr rfl rfl]; exact h19⟩
    refine .done _ (.inr ⟨26, _, hB2, ?_⟩)
    rw [μ_zc, μ_z, gOf_ptr rfl rfl]
    dsimp only
    omega
  · -- below the root
    obtain ⟨hsame, hB', hpar, -⟩ := node_end hpre hS hA hc hs hj hB h4 hm (by heavy_decide) hcd.1
    obtain ⟨hj1, hl⟩ := hpar rfl
    have hB2 := next_std (B := zl) (P' := PZl rt σ0 m0 fr) (σ := [(19, .ptr 4 0), (25, .load 4 0 8)]) (p := 4) (lim := []) hA hm
      hpc       (by heavy_decide) rfl rfl (by heavy_decide) (parent_fresh hpre hS hA hc hs hj1 hB'.1 (by decide) hl)
      ⟨n, h, kk, j, hs, hck, hB', hj1, by rw [gOf_ptr rfl rfl]; exact h19, by rw [gOf_some rfl]; exact hl⟩
    refine .done _ (.inr ⟨24, _, hB2, ?_⟩)
    rw [μ_zl, μ_z, gOf_ptr rfl rfl]
    dsimp only
    omega

/-- **After `free` of the node below**: at the path's `j + 1`th node, its region 4. -/
theorem za_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn za (PZa rt σ0 m0 fr) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 25 g st := by
  obtain ⟨n, h, kk, j, hs, hck, hB, hj, h25⟩ := hA.p
  have hc : Std za = true := rfl
  have h4 : (za.regions g)[4]? = some ((stepAt n kk (j + 1)).addr, 544) := by
    show some (g 25, 544) = _; rw [h25]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wZa ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- below the root
    have hcd' : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 4 0 8) (.load 4 0 8)) (.lit 0)).eval
        (za.envAt k g st.data) = false := by
      have := hcd.1; simp only [SBool.eval, Bool.not_eq_true'] at this; exact this
    obtain ⟨hsame, hB', hpar, -⟩ := node_end hpre hS hA hc hs hj hB h4 hm (by heavy_decide) hcd'
    obtain ⟨hj1, hl⟩ := hpar rfl
    have hB2 := next_std (B := zl) (P' := PZl rt σ0 m0 fr) (σ := [(19, .ptr 4 0), (25, .load 4 0 8)])
      (p := 4) (lim := []) hA hm hpc (by heavy_decide) rfl rfl (by heavy_decide)
      (parent_fresh hpre hS hA hc hs hj1 hB'.1 (by decide) hl)
      ⟨n, h, kk, j + 1, hs, hck, hB', hj1, by rw [gOf_ptr rfl rfl]; exact h25,
        by rw [gOf_some rfl]; exact hl⟩
    refine .done _ (.inr ⟨24, _, hB2, ?_⟩)
    rw [μ_zl, μ_za, gOf_ptr rfl rfl]
    dsimp only
    omega
  · -- the root
    have hcd' : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 4 0 8) (.load 4 0 8)) (.lit 0)).eval
        (za.envAt k g st.data) = true := by
      have := hcd.1; simp only [SBool.eval, Bool.not_eq_false'] at this; exact this
    obtain ⟨hsame, hB', -, hroot⟩ := node_end hpre hS hA hc hs hj hB h4 hm (by heavy_decide) hcd'
    have hB2 := next_std (B := zc) (P' := PZc rt σ0 m0 fr) (σ := [(19, .ptr 4 0)]) (p := 4) (lim := []) hA hm hpc
      (by heavy_decide) rfl rfl (by heavy_decide) (fresh2_none (by decide))
      ⟨n, h, kk, j + 1, hs, hck, hB', hroot rfl, by rw [gOf_ptr rfl rfl]; exact h25⟩
    refine .done _ (.inr ⟨26, _, hB2, ?_⟩)
    rw [μ_zc, μ_za, gOf_ptr rfl rfl]
    dsimp only
    omega

/-- **`free` of a path's node below the root.** -/
theorem zl_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 64 ≤ S)
    (hpre : DyingNextPre rt S σ0 fr m0)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn zl (PZl rt σ0 m0 fr) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 24 g st := by
  have hS : 64 ≤ S := by omega
  obtain ⟨n, h, kk, j, hs, hck, hB, hj1, h19, h25⟩ := hA.p
  have hj : j < (path n kk).length := by omega
  obtain ⟨hFb, hx, hxF, hfx⟩ := freed_facts hpre hs hj
  obtain ⟨-, hx1, -⟩ := freed_facts hpre hs hj1
  have hlen := (path_facts hpre hs).2.2.2.1
  have hsz := path_size n kk (stepAt n kk (j + 1)) (by rw [stepAt_eq hj1]; exact List.getElem_mem hj1)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wZl ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hyF : (stepAt n kk (j + 1)).blk ∉ freedTo n kk j := fun h' => by
    obtain ⟨-, -, hn1, -⟩ := freed_facts hpre hs hj1
    exact hn1 (by rw [hfx]; exact List.mem_append_left _ h')
  have hyx : (stepAt n kk (j + 1)).blk ≠ (stepAt n kk j).blk := fun he => by
    have := path_inj hpre hs hj1 hj (by simpa [Step.blk] using congrArg Prod.fst he)
    omega
  refine Eventually.mono (free_step (B := za) (P' := PZa rt σ0 m0 fr) (p := 5) (res := [])
    hfree hSr hpre hA rfl (by decide) hm hpc (by heavy_decide) (by heavy_decide) (by heavy_decide) hx hxF
    hFb (end_free_T hs hck hj).1 (end_free_T hs hck hj).2 h19 hB.1
    (fun b n' hb => ⟨_, ⟨hx1, hyF⟩, hyx, ?_⟩) rfl (by simp) (by heavy_decide)
    (by heavy_decide) rfl rfl (fun _ => fresh2_none (by decide))
    fun d2 hM2 hit => ⟨n, h, kk, j, hs, hck, baseB_iter hit (hfx ▸ hM2) hB, hj1, h25⟩)
    fun st2 hA2 => .inr ⟨25, g, hA2, ?_⟩
  · replace hb : some (g 25, 544) = some (b, n') := hb
    rw [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨by rw [h25]; rfl, by simpa [Step.blk] using hsz⟩
  · rw [μ_za, μ_zl, h25, h19, pathIdx_step hpre hs hj1, pathIdx_step hpre hs hj]
    omega

/-- **`free` of the root**: the path freed, the result none. -/
theorem zc_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 64 ≤ S)
    (hpre : DyingNextPre rt S σ0 fr m0)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn zc (PZc rt σ0 m0 fr) g st (Rl σ0 fr)) :
    Next k rt S σ0 fr m0 26 g st := by
  obtain ⟨n, h, kk, j, hs, hck, hB, hjl, h19⟩ := hA.p
  have hj : j < (path n kk).length := by omega
  obtain ⟨hFb, hx, hxF, hfx⟩ := freed_facts hpre hs hj
  have hall : freedTo n kk (j + 1) = pathBlocks n kk := by
    rw [freedTo, hjl, List.take_length, pathBlocks_eq]
  have hstep := step_none hs hck
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wZc ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine Eventually.mono (free_step (B := zf) (P' := PZf rt σ0 m0 fr) (p := 4) (res := [])
    hfree hSr hpre hA rfl (by decide) hm hpc (by heavy_decide) (by heavy_decide) (by heavy_decide) hx hxF
    hFb (end_free_T hs hck hj).1 (end_free_T hs hck hj).2 h19 hB.1
    (fun b n' hb => by cases hb) rfl (by simp) (by heavy_decide) (by heavy_decide) rfl rfl
    (fun _ => fresh2_none (by decide))
    fun d2 hM2 hit => ⟨by rw [hstep]; exact baseB_iter hit (hall ▸ hfx ▸ hM2) hB, ?_, by rw [hstep],
      by rw [hstep]⟩)
    fun st2 hA2 => .inr ⟨27, g, hA2, ?_⟩
  · rw [hstep, pathBlocks_eq]
    intro f hf
    obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hf
    exact (path_facts hpre hs).1 x hx'
  · rw [μ_zf, μ_zc]
    exact Nat.lt_of_lt_of_le blk_pos (by omega)

end

end

end ProverAsm.Bus.X64.LayoutOf.DyingNext
