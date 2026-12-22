module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Leaf
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.End
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Bus.X64.LayoutOf.DyingNext.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FieldEDyingNext

/-!
# `dying_next`: the climb to the next entry

At the path's `j`th node below the entry's node (`cl`), its parent is a node (`parent_load`), never
null: the panic at 218 (`free` then `unwrap_failed`) is unreachable. Its `free` (`cc`), then at the
parent (`ca`): no entry after its edge, climb on (`cl`); else it is the entry's node `s`, and the
descent to the next leaf edge starts at the edge after the entry (`nr`, `nx 0`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables (UsizeAt.of_eq Node)
open ProverX64V3Clmul.Verifier.FieldEDyingNext

set_option Elab.async false

@[expose] public section

sym_walk wCl := run code (jumpTable code) cuts cl.i cl.S
sym_walk wCc := run code (jumpTable code) cuts cc.i cc.S
sym_walk wCa := run code (jumpTable code) cuts ca.i ca.S

theorem split_len {n : Node} {h kk : Nat} {D : DataMem} {pre post : List Step} {s : Step}
    (hsp : Split D n h kk pre s post) : (path n kk).length = pre.length + 1 + post.length := by
  rw [hsp.1]; simp; omega

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {fr : Front} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The climb**: the path's `j`th node, below the entry's; its parent's `free`. -/
theorem cl_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn cl (PCl rt σ0 m0 fr) g st) :
    Next k rt S σ0 fr m0 11 g st := by
  obtain ⟨n, h, kk, pre, s, post, j, ⟨hs, hk, hM, h1, h23⟩, hsp, hj, h19, h21⟩ := hA.p
  have hc : Std cl = true := rfl
  have hl := split_len hsp
  have hj0 : j < (path n kk).length := by omega
  have hj1 : j + 1 < (path n kk).length := by omega
  have hlen := (path_facts hpre hs).2.2.2.1
  obtain ⟨hFb, hx, hxF, -⟩ := freed_facts hpre hs hj0
  obtain ⟨-, hy, hyF, -⟩ := freed_facts hpre hs hj1
  obtain ⟨hhead, -, h640⟩ := step_head hpre hs hj0
  obtain ⟨hhead1, hidx1, -⟩ := step_head hpre hs hj1
  simp only [hj1, ↓reduceIte] at hhead
  have hsz := path_size n kk (stepAt n kk j) (by rw [stepAt_eq hj0]; exact List.getElem_mem hj0)
  have h4 : (cl.regions g)[4]? = some ((stepAt n kk j).addr, 544) := by
    show some (g 19, 544) = _; rw [h19]
  have hpl := (parent_load (A := cl) (k := k) (st := st) hpre hs hj0 hM hxF h4).1 hj1
  have hpidx : (cl.envAt k g st.data).load 4 536 2 = BitVec.ofNat 64 (stepAt n kk (j + 1)).idx := by
    refine load_word (by decide) ?_ (by have := hhead1.1; omega)
    rw [Env.base_eq (env := cl.envAt k g st.data) h4]
    exact keep_word hM hx hxF (by simp [Step.blk]; omega) hhead.2.2.2
  have h21n : (g 21).toNat = j := by rw [h21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wCl ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- past the root: unreachable
    exact absurd ((zero_cond hcd.1).mp rfl) (by simp only [Sym.eval]; rw [hpl.1]; exact hpl.2)
  · have hww : writesWithin wCl.S1 [] = true := by heavy_decide
    have hM' := mem_leaf hpre hS hA hc hm hww (by decide) hFb hM
    have e21 : (BinOp.apply .add .W64 (g 21) (BitVec.ofNat 64 1)).toNat = j + 1 := by
      rw [add_one (by omega), h21n]
    have hB := next_std (B := cc) (P' := PCc rt σ0 m0 fr)
      (σ := [(19, .ptr 4 0), (25, .load 4 0 8), (21, .bin .add .W64 (.var 21) (.lit 1)),
        (22, .un (.zext .W16) .W32 (.load 4 536 2))]) (p := 4) (lim := []) hA hm hpc
      (by heavy_decide) rfl rfl (by heavy_decide)
      (fresh_mk hpre hS hA hc hm (by decide) rfl rfl rfl hy (o := 0) (n := 640) (by decide)
        (by simp [Step.blk, h640 hj1])
        (by show some (gOf _ _ 25, 640) = _; rw [gOf_some rfl, BitVec.add_zero]; simp only [Sym.eval]
            rw [hpl.1]; rfl))
      ⟨n, h, kk, pre, s, post, j, ⟨hs, hk, hM', usize_same hA hm hww h1,
        by rw [gOf_cut rfl]; exact h23⟩, hsp, hj, by rw [gOf_ptr rfl h4], by rw [gOf_some rfl]; exact hpl.1,
        by rw [gOf_some rfl]; simp only [Sym.eval]; rw [hpidx, zext16 (by have := hhead1.1; omega)],
        by rw [gOf_some rfl]; exact BitVec.eq_of_toNat_eq (by
          simp only [Sym.eval, envAt_vars]; rw [e21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])⟩
    refine .done _ (.inr ⟨12, _, hB, ?_⟩)
    rw [μ_cc, μ_cl, gOf_some rfl]
    simp only [Sym.eval, envAt_vars]
    rw [e21, h21n]
    omega

/-- **The climb's `free`.** -/
theorem cc_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 64 ≤ S)
    (hpre : DyingNextPre rt S σ0 fr m0)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn cc (PCc rt σ0 m0 fr) g st) :
    Next k rt S σ0 fr m0 12 g st := by
  have hS : 64 ≤ S := by omega
  obtain ⟨n, h, kk, pre, s, post, j, ⟨hs, hk, hM, h1, h23⟩, hsp, hj, h19, h25, h22, h21⟩ := hA.p
  have hl := split_len hsp
  have hj0 : j < (path n kk).length := by omega
  have hj1 : j + 1 < (path n kk).length := by omega
  obtain ⟨hFb, hx, hxF, hfx⟩ := freed_facts hpre hs hj0
  obtain ⟨-, hy, hyF1, -⟩ := freed_facts hpre hs hj1
  obtain ⟨-, -, h640⟩ := step_head hpre hs hj0
  have hyF : (stepAt n kk (j + 1)).blk ∉ freedTo n kk j := fun h' =>
    hyF1 (by rw [hfx]; exact List.mem_append_left _ h')
  have hyx : (stepAt n kk (j + 1)).blk ≠ (stepAt n kk j).blk := fun he => by
    have := path_inj hpre hs hj1 hj0 (by simpa [Step.blk] using congrArg Prod.fst he)
    omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wCc ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine Eventually.mono (free_step (B := ca) (P' := PCa rt σ0 m0 fr) (p := 5) (res := [])
    hfree hSr hpre hA rfl (by decide) hm hpc (by heavy_decide) (by heavy_decide) (by heavy_decide) hx hxF
    hFb h19 hM (fun b n' hb => ⟨_, ⟨hy, hyF⟩, hyx, ?_⟩) rfl (by simp) (by heavy_decide)
    (by heavy_decide) rfl rfl (fun _ _ => fresh2_none (by decide))
    fun d2 hM2 hit => ⟨n, h, kk, pre, s, post, j, ⟨hs, hk, hfx ▸ hM2,
      UsizeAt.of_eq h1 fun i hi => hit i (by omega), h23⟩, hsp, hj, h25, h22, h21⟩)
    fun st2 hA2 => .inr ⟨13, g, hA2, ?_⟩
  · replace hb : some (g 25, 640) = some (b, n') := hb
    rw [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨by rw [h25]; rfl, by simp [Step.blk, h640 hj1]⟩
  · rw [μ_ca, μ_cc]
    omega

/-- **The edge after the entry**: the descent to the next leaf edge starts at its word, in the
entry's node, which holds the subtree right of the entry. -/
theorem slot_start (hpre : DyingNextPre rt S σ0 fr m0) {n : Node} {h kk : Nat} (hs : Sit fr n h kk)
    (hk : kk < count n) {pre : List Step} {s : Step} {post : List Step}
    (hsp : Split m0.dmem n h kk pre s post) (hne : pre ≠ []) :
    s.blk ∈ fr.blocks ∧ s.blk ∉ pre.map Step.blk ∧ s.size = 640 ∧ s.idx < s.len ∧ s.len ≤ 11 ∧
      SlotD m0.dmem fr.blocks (pre.map Step.blk) (frontEdge n (kk + 1)) pre.length
        (s.addr + BitVec.ofNat 64 (544 + 8 * (s.idx + 1))) := by
  have hl := split_len hsp
  have hpl : pre.length < (path n kk).length := by omega
  have hpos : 0 < pre.length := List.length_pos_of_ne_nil hne
  have hsa := stepAt_pre hsp.1
  obtain ⟨-, hsb, hsF, -⟩ := freed_facts hpre hs hpl
  rw [hsa] at hsb
  rw [hsa, freedTo_pre hsp.1] at hsF
  obtain ⟨-, -, h640⟩ := step_head hpre hs (show pre.length - 1 < (path n kk).length by omega)
  have hsz : s.size = 640 := by
    have := h640 (by omega); rwa [show pre.length - 1 + 1 = pre.length by omega, hsa] at this
  obtain ⟨hhs, hidx, -⟩ := step_head hpre hs hpl
  rw [hsa] at hhs hidx
  obtain ⟨-, -, hlt, -, hcl, -, hc⟩ := hsp
  obtain ⟨c, hcu, hcs, hcf, hcb⟩ := hc hne
  have hlen11 := hhs.1
  refine ⟨hsb, hsF, hsz, hlt, hlen11, hpos, ⟨s.blk, ⟨hsb, hsF⟩, 544 + 8 * (s.idx + 1),
    by simp [Step.blk, hsz]; omega, rfl⟩, c, _, hcu, hcs, hcf.symm, fun b hb => ?_⟩
  obtain ⟨h1, h2⟩ := next_live hpre hs hk b (hcb b hb)
  exact ⟨h1, by rwa [hcl] at h2⟩

/-- **After the climb's `free`**: at the parent, climb on, or the descent to the next leaf edge. -/
theorem ca_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn ca (PCa rt σ0 m0 fr) g st) :
    Next k rt S σ0 fr m0 13 g st := by
  obtain ⟨n, h, kk, pre, s, post, j, ⟨hs, hk, hM, h1, h23⟩, hsp, hj, h25, h22, h21⟩ := hA.p
  have hc : Std ca = true := rfl
  have hl := split_len hsp
  have hj0 : j < (path n kk).length := by omega
  have hj1 : j + 1 < (path n kk).length := by omega
  have hlen := (path_facts hpre hs).2.2.2.1
  obtain ⟨hFb, hy, hyF, hfx⟩ := freed_facts hpre hs hj1
  obtain ⟨-, -, h640⟩ := step_head hpre hs hj0
  obtain ⟨hhead1, hidx1, -⟩ := step_head hpre hs hj1
  have hlen11 := hhead1.1
  have h4 : (ca.regions g)[4]? = some ((stepAt n kk (j + 1)).blk.1, 640) := by
    show some (g 25, 640) = _; rw [h25]; rfl
  have hload := load_len (A := ca) (k := k) hM hy hyF (by simp [Step.blk, h640 hj1]) hlen11
    hhead1.2.1 h4
  have h21n : (g 21).toNat = j + 1 := by rw [h21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h22n : (g 22).toNat = (stepAt n kk (j + 1)).idx := by
    rw [h22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hult : (SBool.cmp .ult .W16 (.var 22) (.load 4 538 2)).eval (ca.envAt k g st.data) =
      decide ((stepAt n kk (j + 1)).idx < (stepAt n kk (j + 1)).len) := by
    simp only [SBool.eval, Sym.eval, envAt_vars, hload, h22]
    exact cmp_ult16 (by omega) (by omega)
  have c8 := cond_lt8 (ca.envAt k g st.data) 21
  have c7 := cond_and7 (ca.envAt k g st.data) 21
  have cz := cond_zero (ca.envAt k g st.data) 21
  simp only [envAt_vars, h21n] at c8 c7 cz
  -- at `s`, with an entry after its edge
  have hs_at : (stepAt n kk (j + 1)).idx < (stepAt n kk (j + 1)).len →
      pre.length = j + 1 ∧ stepAt n kk (j + 1) = s := fun hlt => by
    have hpj : pre.length = j + 1 := by
      by_contra hne
      have hlt' : j + 1 < pre.length := by omega
      have hmem : stepAt n kk (j + 1) ∈ pre := by
        have h' := (split_get hsp.1).2 (j + 1) hlt'
        rw [List.getElem?_eq_getElem hj1, ← stepAt_eq hj1] at h'
        exact List.mem_of_getElem? h'.symm
      have := hsp.2.1 _ hmem
      omega
    exact ⟨hpj, by rw [← hpj]; exact stepAt_pre hsp.1⟩
  have hp4 := ptr4 (A := ca) (k := k) (d := st.data) h4
  -- the edge after the entry, when `s` is the parent
  have hslot : ∀ (hlt : (stepAt n kk (j + 1)).idx < (stepAt n kk (j + 1)).len),
      BinOp.apply .add .W64 (BitVec.ofNat 64 552) (BinOp.apply .add .W64 ((Sym.ptr 4 0).eval
        (ca.envAt k g st.data)) (BinOp.apply .mul .W64 (g 22) (BitVec.ofNat 64 8))) =
        s.addr + BitVec.ofNat 64 (544 + 8 * (s.idx + 1)) := fun hlt => by
    obtain ⟨-, hys⟩ := hs_at hlt
    rw [hp4, h22, slot_addr]
    simp only [Step.blk]
    rw [hys]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wCa
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, _⟩ => ?_, trivial⟩
  · -- no entry after the edge: climb on
    have hge : (stepAt n kk (j + 1)).len ≤ (stepAt n kk (j + 1)).idx := by
      have : (!(SBool.cmp .ult .W16 (.var 22) (.load 4 538 2)).eval (ca.envAt k g st.data)) = true :=
        hcd.1
      rw [hult] at this
      simpa using this
    have hlt : j + 1 < pre.length := by
      rcases Nat.lt_or_ge (j + 1) pre.length with h' | h'
      · exact h'
      · have hpj : pre.length = j + 1 := by omega
        have := hsp.2.2.1
        rw [← stepAt_pre hsp.1, hpj] at this
        omega
    have hww : writesWithin wCa.S0 [] = true := by heavy_decide
    have hM' := mem_leaf hpre hS hA hc hm hww (by decide) hFb hM
    have hB := next_std (B := cl) (P' := PCl rt σ0 m0 fr) (σ := [(19, .ptr 4 0)]) (p := 4) (lim := [])
      hA hm hpc (by heavy_decide) rfl rfl (by heavy_decide)
      (fresh_mk hpre hS hA hc hm (by decide) rfl rfl rfl hy (o := 0) (n := 544) (by decide)
        (by simp [Step.blk, h640 hj1])
        (by show some (gOf _ _ 19, 544) = _; rw [gOf_ptr rfl h4, BitVec.add_zero]))
      ⟨n, h, kk, pre, s, post, j + 1, ⟨hs, hk, hM', usize_same hA hm hww h1,
        by rw [gOf_cut rfl]; exact h23⟩, hsp, hlt, by rw [gOf_ptr rfl h4]; rfl,
        by rw [gOf_cut rfl]; exact h21⟩
    refine .done _ (.inr ⟨11, _, hB, ?_⟩)
    rw [μ_cl, μ_ca, gOf_cut rfl]
    omega
  · -- below 8 and a multiple of 8, not zero: unreachable
    have a := hcd.1; have b := hcd.2.1
    dsimp only at a b
    rw [c8] at a; rw [c7] at b
    simp only [decide_eq_true_eq] at a b
    omega
  · -- the descent by 8
    have h8 : 8 ≤ j + 1 := by have a := hcd.1; dsimp only at a; rw [c8] at a; simpa using a
    have hd8 : (j + 1) % 8 = 0 := by have b := hcd.2.1; dsimp only at b; rw [c7] at b; simpa using b
    have hlt : (stepAt n kk (j + 1)).idx < (stepAt n kk (j + 1)).len := by
      have : (!(SBool.cmp .ult .W16 (.var 22) (.load 4 538 2)).eval (ca.envAt k g st.data)) = false :=
        hcd.2.2.2.1
      rw [hult] at this
      simpa using this
    obtain ⟨hpj, hys⟩ := hs_at hlt
    have hne : pre ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨hsb, hsF, hsz, hslt, hsl11, hsd⟩ := slot_start hpre hs hk hsp hne
    have hww : writesWithin wCa.S2 [] = true := by heavy_decide
    have hM' := mem_leaf hpre hS hA hc hm hww (by decide) hFb hM
    have hFe : freedTo n kk (j + 1) = pre.map Step.blk := by rw [← hpj]; exact freedTo_pre hsp.1
    have g26 : gOf [(25, .ptr 4 0), (26, .bin .add .W64 (.lit 552) (.bin .add .W64 (.ptr 4 0)
        (.bin .mul .W64 (.var 22) (.lit 8)))), (29, .var 21)] (ca.envAt k g st.data) 26 =
        s.addr + BitVec.ofNat 64 (544 + 8 * (s.idx + 1)) := by
      rw [gOf_some rfl]; exact hslot hlt
    have g29 : (gOf [(25, .ptr 4 0), (26, .bin .add .W64 (.lit 552) (.bin .add .W64 (.ptr 4 0)
        (.bin .mul .W64 (.var 22) (.lit 8)))), (29, .var 21)] (ca.envAt k g st.data) 29).toNat =
        j + 1 := by rw [gOf_some rfl]; exact h21n
    have hB := next_std (B := nx 0) (P' := PNx rt σ0 m0 fr 0) (σ := [(25, .ptr 4 0), (26, .bin .add .W64
      (.lit 552) (.bin .add .W64 (.ptr 4 0) (.bin .mul .W64 (.var 22) (.lit 8)))), (29, .var 21)]) (p := 4) (lim := [])
      hA hm hpc (by heavy_decide) rfl rfl (by heavy_decide)
      (fresh_mk hpre hS hA hc hm (by decide) rfl rfl rfl hsb (o := 544 + 8 * (s.idx + 1)) (n := 8)
        (by decide) (by simp [Step.blk, hsz]; omega) (by show some (gOf _ _ 26, 8) = _; rw [g26]; rfl))
      ⟨n, h, kk, pre, s, post, ⟨⟨hs, hk, hFe ▸ hM', usize_same hA hm hww h1,
        by rw [gOf_cut rfl]; exact h23⟩, hsp, hne, by rw [gOf_ptr rfl h4]; simp only [Step.blk]; rw [hys],
        by rw [gOf_cut rfl, h21, hpj], by rw [gOf_cut rfl, h22, hys]⟩,
        by rw [g29]; omega, by rw [g29]; omega, by simp only [↓reduceIte]; rw [g26, g29, ← hpj]; exact hsd⟩
    refine .done _ (.inr ⟨15 + 0, _, by rw [node_nx (by decide), fact_nx rt σ0 m0 fr (by decide)]; exact hB,
      ?_⟩)
    rw [μ_nx (by decide), μ_ca]
    exact block_lt (by decide) (desc_lt (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (BitVec.isLt _)))
      (by decide))
  · -- the descent a step at a time
    have hn8 : (j + 1) % 8 ≠ 0 := by have b := hcd.1; dsimp only at b; rw [c7] at b; simpa using b
    have hlt : (stepAt n kk (j + 1)).idx < (stepAt n kk (j + 1)).len := by
      have : (!(SBool.cmp .ult .W16 (.var 22) (.load 4 538 2)).eval (ca.envAt k g st.data)) = false :=
        hcd.2.2.1
      rw [hult] at this
      simpa using this
    obtain ⟨hpj, hys⟩ := hs_at hlt
    have hne : pre ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨hsb, hsF, hsz, hslt, hsl11, hsd⟩ := slot_start hpre hs hk hsp hne
    have hww : writesWithin wCa.S3 [] = true := by heavy_decide
    have hM' := mem_leaf hpre hS hA hc hm hww (by decide) hFb hM
    have hFe : freedTo n kk (j + 1) = pre.map Step.blk := by rw [← hpj]; exact freedTo_pre hsp.1
    have g26 : gOf [(25, .ptr 4 0), (26, .bin .add .W64 (.lit 552) (.bin .add .W64 (.ptr 4 0)
        (.bin .mul .W64 (.var 22) (.lit 8)))), (27, .lit 0), (28, .bin .and .W64 (.var 21) (.lit 7))]
        (ca.envAt k g st.data) 26 = s.addr + BitVec.ofNat 64 (544 + 8 * (s.idx + 1)) := by
      rw [gOf_some rfl]; exact hslot hlt
    have g27 : (gOf [(25, .ptr 4 0), (26, .bin .add .W64 (.lit 552) (.bin .add .W64 (.ptr 4 0)
        (.bin .mul .W64 (.var 22) (.lit 8)))), (27, .lit 0), (28, .bin .and .W64 (.var 21) (.lit 7))]
        (ca.envAt k g st.data) 27).toNat = 0 := by rw [gOf_some rfl]; rfl
    have g28 : (gOf [(25, .ptr 4 0), (26, .bin .add .W64 (.lit 552) (.bin .add .W64 (.ptr 4 0)
        (.bin .mul .W64 (.var 22) (.lit 8)))), (27, .lit 0), (28, .bin .and .W64 (.var 21) (.lit 7))]
        (ca.envAt k g st.data) 28).toNat = (j + 1) % 8 := by
      rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]; rw [and7_toNat, h21n]
    have hB := next_std (B := nr) (P' := PNr rt σ0 m0 fr) (σ := [(25, .ptr 4 0), (26, .bin .add .W64
      (.lit 552) (.bin .add .W64 (.ptr 4 0) (.bin .mul .W64 (.var 22) (.lit 8)))), (27, .lit 0),
      (28, .bin .and .W64 (.var 21) (.lit 7))]) (p := 4) (lim := [])
      hA hm hpc (by heavy_decide) rfl rfl (by heavy_decide)
      (fresh_mk hpre hS hA hc hm (by decide) rfl rfl rfl hsb (o := 544 + 8 * (s.idx + 1)) (n := 8)
        (by decide) (by simp [Step.blk, hsz]; omega) (by show some (gOf _ _ 26, 8) = _; rw [g26]; rfl))
      ⟨n, h, kk, pre, s, post, ⟨⟨hs, hk, hFe ▸ hM', usize_same hA hm hww h1,
        by rw [gOf_cut rfl]; exact h23⟩, hsp, hne, by rw [gOf_ptr rfl h4]; simp only [Step.blk]; rw [hys],
        by rw [gOf_cut rfl, h21, hpj], by rw [gOf_cut rfl, h22, hys]⟩,
        by rw [g27, g28]; omega, by rw [g28, gOf_cut rfl, h21n],
        by rw [g26, g27, gOf_cut rfl, h21n, Nat.sub_zero, ← hpj]; exact hsd⟩
    refine .done _ (.inr ⟨14, _, hB, ?_⟩)
    rw [μ_nr, μ_ca]
    exact block_lt (by decide) (desc_lt (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (BitVec.isLt _)))
      (by decide))
  · -- zero: unreachable
    have : (!(SBool.cmp .eq .W64 (.bin .and .W64 (.var 21) (.var 21)) (.lit 0)).eval
      (ca.envAt k g st.data)) = false := hcd.1
    rw [cz] at this
    simp at this

end

end

end ProverAsm.Bus.X64.LayoutOf.DyingNext
