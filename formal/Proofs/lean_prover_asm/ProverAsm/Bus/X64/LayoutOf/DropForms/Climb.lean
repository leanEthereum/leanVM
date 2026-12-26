module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.End
public import ProverAsm.Bus.X64.LayoutOf.DropForms.Advance
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Bus.X64.LayoutOf.DropForms.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormForm2

/-!
# `drop_glue::<[Form]>`: the climb to the next entry

At the path's `j`th node below the entry's node (`cl`), its parent is a node (`parent_word`), never
`0`: the panic at 231 (`free` then `unwrap_failed`) is unreachable. Its `free` (`cc`), then at the
parent (`ca`): no entry after its edge, climb on (`cl`); else it is the entry's node `s`, and the
descent to the next leaf edge starts at the edge after the entry (`nr`, `nx 0`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.DropForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (Step stepAt count frontEdge restBlocks freedTo path Live
  chain_get stepAt_eq path_size split_len split_get stepAt_pre freedTo_pre gOf_some gOf_cut gOf_ptr
  envAt_vars add_one c_zero cond_lt8 cond_and7 cond_zero cmp_ult16 zext16 slot_addr and7_toNat
  base_of load_word SlotD)
open ProverAsm.Model.Layout.Verifier (FormRs)
open ProverX64V3Clmul.Verifier.LayoutFormForm2

set_option Elab.async false

@[expose] public section

sym_walk wCl := run code (jumpTable code) cuts cl.i cl.S
sym_walk wCc := run code (jumpTable code) cuts cc.i cc.S
sym_walk wCa := run code (jumpTable code) cuts ca.i ca.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {fs : List FormRs}
  {ns : List (Option Node)} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **The path's `a`th node's links**, below the root: its parent's address and the edge's index (a
word at 536), the parent a node of 640 bytes, its key count at most eleven, a word at 538, the edge
at most it. -/
theorem link_facts (hpre : DropFormsPre rt S σ0 fs ns m0) {i : Nat} {n : Node} {h kk j : Nat}
    {C : List (BitVec 64 × Nat)} {g' : Nat → BitVec 64} {d : MachineData}
    (hT : TreeAt rt σ0 m0 fs ns i n h kk j C g' d) {a : Nat} (ha : a + 1 < (path n kk).length) :
    WordAt m0.dmem (off (stepAt n kk a).addr 536) 2 (stepAt n kk (a + 1)).idx ∧
      (stepAt n kk (a + 1)).size = 640 ∧ (stepAt n kk (a + 1)).len ≤ 11 ∧
      WordAt m0.dmem (off (stepAt n kk (a + 1)).addr 538) 2 (stepAt n kk (a + 1)).len ∧
      (stepAt n kk (a + 1)).idx ≤ (stepAt n kk (a + 1)).len := by
  obtain ⟨-, -, -, -, hch, -⟩ := path_facts hpre hT
  obtain ⟨hhead, -, h640⟩ := chain_get hch a (by omega)
  obtain ⟨hhead1, hidx1, -⟩ := chain_get hch (a + 1) ha
  simp only [ha, ↓reduceDIte] at hhead
  rw [← stepAt_eq ha, ← stepAt_eq (show a < (path n kk).length by omega)] at hhead
  rw [← stepAt_eq ha] at hhead1 hidx1
  have h640' := h640 ha
  rw [← stepAt_eq ha] at h640'
  exact ⟨hhead.2.2.2, h640', hhead1.1, hhead1.2.1, hidx1⟩

/-- **The climb**: the path's `j`th node, below the entry's; its parent's `free`. -/
theorem cl_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) cl (PCl rt σ0 m0 fs ns) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 18 g st := by
  obtain ⟨i, n, h, kk, pre, s, post, j, hT, ⟨hk, h23⟩, hsp, hj, h19, h22⟩ := hA.p
  have hc : Std0 cl = true := by decide
  have hl := split_len hsp
  have hj0 : j < (path n kk).length := by omega
  have hj1 : j + 1 < (path n kk).length := by omega
  have hlen := (path_facts hpre hT).2.2.2.1
  obtain ⟨hx, hxF, hfj⟩ := freed_split hpre hT hj0
  obtain ⟨hy, hyF, -⟩ := freed_split hpre hT hj1
  obtain ⟨L, hM, hL⟩ := hT.live
  have hLx := hL _ ⟨hx, hxF⟩
  have hLy := hL _ ⟨hy, fun h' => hyF (by rw [hfj]; exact List.mem_append_left _ h')⟩
  have hr : (cl.regions g)[2]? = some ((stepAt n kk j).addr, 544) := by
    rw [Cut.regions_get]; simp [cl, mk, rs0, h19]
  obtain ⟨hpa, -⟩ := parent_word (A := cl) (k := k) (st := st) hpre hT hj0 hM hLx hr
  obtain ⟨hpl, hp0⟩ := hpa hj1
  obtain ⟨h536, h640, hlen11, -, hidx⟩ := link_facts hpre hT hj1
  have hsz := path_size n kk (stepAt n kk j) (by rw [stepAt_eq hj0]; exact List.getElem_mem hj0)
  have hpidx : (cl.envAt k g st.data).load 2 536 2 = BitVec.ofNat 64 (stepAt n kk (j + 1)).idx := by
    refine load_word (by decide) ?_ (by omega)
    rw [base_of (env := cl.envAt k g st.data) hr]
    exact WordAt.of_agree h536 (keep_tree hM hLx (o := 536) (w := 2) (by simp only [Step.blk]; omega))
  have h22n : (g 22).toNat = j := by rw [h22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wCl ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- past the root: unreachable
    have : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 2 0 8) (.load 2 0 8)) (.lit 0)).eval
      (cl.envAt k g st.data) = true := hcd.1
    rw [c_zero] at this
    exact absurd (of_decide_eq_true this) (by simp only [Sym.eval]; rw [hpl]; exact hp0)
  · let σ : List (Nat × Sym) := [(19, .ptr 2 0), (25, .load 2 0 8), (22, .bin .add .W64 (.var 22) (.lit 1)),
      (24, .un (.zext .W16) .W32 (.load 2 536 2))]
    have g22 : gOf σ (cl.envAt k g st.data) 22 = BitVec.ofNat 64 (j + 1) := by
      rw [gOf_some rfl]
      exact BitVec.eq_of_toNat_eq (by
        show (BinOp.apply .add .W64 (g 22) (BitVec.ofNat 64 1)).toNat = _
        rw [add_one (by omega), h22n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    have g25 : gOf σ (cl.envAt k g st.data) 25 = (stepAt n kk (j + 1)).addr := by
      rw [gOf_some rfl]; exact hpl
    have hB := next_df (B := cc) (P' := PCc rt σ0 m0 fs ns) (σ := σ) (p := 2) (lim := []) hA hm hpc
      (by heavy_decide) rfl (by heavy_decide)
      (fresh_node hpre hS (memL_leaf hpre hS hA hc hm (lim := []) (by heavy_decide) (by decide) hM) (by rw [gOf_cut rfl]; exact (base0 hA hc).1)
        rfl rfl rfl hLy g25 ⟨by decide, by simp [Step.blk, h640]⟩)
      (fun q hq => by cases hq)
      ⟨i, n, h, kk, pre, s, post, j, hT.step (gOf_cut rfl) fun _ hL' => memL_leaf hpre hS hA hc hm
          (lim := []) (by heavy_decide) (by decide) hL', ⟨hk, by rw [gOf_cut rfl]; exact h23⟩, hsp, hj,
        gOf_ptr rfl hr, g25,
        by rw [gOf_some rfl]; show UnOp.apply (.zext .W16) .W32 ((cl.envAt k g st.data).load 2 536 2) = _
           rw [hpidx, zext16 (by omega)], g22⟩
    refine .done _ (.inr ⟨19, _, at_node rt σ0 m0 fs ns node_cc (fact_cc rt σ0 m0 fs ns) hB, ?_⟩)
    rw [μ_cc, μ_cl, gOf_cut (j := 23) rfl, g22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h22n]
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by omega)

/-- **The climb's `free`.** -/
theorem cc_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 80 ≤ S)
    (hpre : DropFormsPre rt S σ0 fs ns m0)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) cc (PCc rt σ0 m0 fs ns) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 19 g st := by
  obtain ⟨i, n, h, kk, pre, s, post, j, hT, hl, hsp, hj, h19, h25, h24, h22⟩ := hA.p
  have hlen := split_len hsp
  have hj0 : j < (path n kk).length := by omega
  have hj1 : j + 1 < (path n kk).length := by omega
  obtain ⟨hx, hxF, hfx⟩ := freed_split hpre hT hj0
  obtain ⟨hy, hyF1, -⟩ := freed_split hpre hT hj1
  have hyF : (stepAt n kk (j + 1)).blk ∉ freedTo n kk j := fun h' =>
    hyF1 (by rw [hfx]; exact List.mem_append_left _ h')
  have hyx : (stepAt n kk (j + 1)).blk ≠ (stepAt n kk j).blk := fun he => by
    have := path_inj hpre hT hj1 hj0 (by simpa [Step.blk] using congrArg Prod.fst he)
    omega
  have h640 := (link_facts hpre hT hj1).2.1
  obtain ⟨L, L', hM, hLx, hL', hcont⟩ := hT.free ⟨hx, hxF⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wCc ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine Eventually.mono (free_step (B := ca) (P' := PCa rt σ0 m0 fs ns) (p := 3) (res := [])
    hfree hSr hpre hA (by decide) hm hpc (by heavy_decide) (by heavy_decide) (v := .var 19) (by heavy_decide)
    (x := (stepAt n kk j).blk) h19 hLx hM
    (fun r b n' hr2 hb => ?_) rfl (by simp) (by heavy_decide) (by heavy_decide) rfl rfl
    (fun _ _ _ => fresh2_none (by decide))
    fun d2 hM2 => ⟨i, n, h, kk, pre, s, post, j, by rw [hfx]; exact hcont g d2 rfl hM2, hl, hsp, hj, h25,
      h24, h22⟩)
    fun st2 hA2 => .inr ⟨20, g, at_node rt σ0 m0 fs ns node_ca (fact_ca rt σ0 m0 fs ns) hA2, ?_⟩
  · have hr2' : r = 2 := by
      have := regions_lt (B := cc.toCut) (g' := g) hb
      simp [cc, mk, rs0] at this
      omega
    subst hr2'
    rw [Cut.regions_get] at hb
    simp only [cc, mk, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨_, hL' _ ⟨hy, hyF⟩ hyx, 0, by simp [Step.blk, h640], by rw [h25, BitVec.add_zero]; rfl⟩
  · rw [μ_ca, μ_cc]
    exact inTree_lt rfl rfl (by omega)

/-- **After the climb's `free`**: at the parent, climb on, or the descent to the next leaf edge. -/
theorem ca_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) ca (PCa rt σ0 m0 fs ns) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 20 g st := by
  obtain ⟨i, n, h, kk, pre, s, post, j, hT, ⟨hk, h23⟩, hsp, hj, h25, h24, h22⟩ := hA.p
  have hc : Std0 ca = true := by decide
  have hl := split_len hsp
  have hj0 : j < (path n kk).length := by omega
  have hj1 : j + 1 < (path n kk).length := by omega
  have hlen := (path_facts hpre hT).2.2.2.1
  obtain ⟨hy, hyF, hfy⟩ := freed_split hpre hT hj1
  obtain ⟨-, h640, hlen11, h538, hidx⟩ := link_facts hpre hT hj1
  obtain ⟨L, hM, hL⟩ := hT.live
  have hLy := hL _ ⟨hy, hyF⟩
  have hr : (ca.regions g)[2]? = some ((stepAt n kk (j + 1)).blk.1, 640) := by
    rw [Cut.regions_get]; simp [ca, mk, rs0, h25, Step.blk]
  have hload := load_len (c := ca) (k := k) (st := st) hM hLy hr (by simp [Step.blk, h640]) hlen11 h538
  have h22n : (g 22).toNat = j + 1 := by rw [h22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hult : (SBool.cmp .ult .W16 (.var 24) (.load 2 538 2)).eval (ca.envAt k g st.data) =
      decide ((stepAt n kk (j + 1)).idx < (stepAt n kk (j + 1)).len) := by
    simp only [SBool.eval, Sym.eval, envAt_vars, hload, h24]
    exact cmp_ult16 (by omega) (by omega)
  have c8 := cond_lt8 (ca.envAt k g st.data) 22
  have c7 := cond_and7 (ca.envAt k g st.data) 22
  have cz := cond_zero (ca.envAt k g st.data) 22
  simp only [envAt_vars, h22n] at c8 c7 cz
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
  -- the descent's start, when the parent is `s`
  have hdesc : (stepAt n kk (j + 1)).idx < (stepAt n kk (j + 1)).len →
      ∃ hne : pre ≠ [], pre.length = j + 1 ∧ stepAt n kk (j + 1) = s ∧
        TreeAt rt σ0 m0 fs ns i n h kk kk (pre.map Step.blk) g st.data ∧
        s.blk ∈ L ∧ s.size = 640 ∧
        SlotD m0.dmem (restBlocks n kk) (pre.map Step.blk) (frontEdge n (kk + 1)) pre.length
          (s.addr + BitVec.ofNat 64 (544 + 8 * (s.idx + 1))) ∧
        BinOp.apply .add .W64 (BitVec.ofNat 64 552) (BinOp.apply .add .W64
          ((Sym.ptr 2 0).eval (ca.envAt k g st.data)) (BinOp.apply .mul .W64 (g 24) (BitVec.ofNat 64 8))) =
          s.addr + BitVec.ofNat 64 (544 + 8 * (s.idx + 1)) := fun hlt => by
    obtain ⟨hpj, hys⟩ := hs_at hlt
    have hne : pre ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨hsb, hsF, hsz, -, -, hsd⟩ := slot_start hpre hT hk hsp hne
    refine ⟨hne, hpj, hys, by rw [← freedTo_pre hsp.1, hpj]; exact hT,
      hL _ ⟨hsb, by rw [← hpj, freedTo_pre hsp.1]; exact hsF⟩, hsz, hsd, ?_⟩
    rw [ptr_eval hr, h24, slot_addr]
    simp only [Step.blk]
    rw [hys]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wCa
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    fun st' ⟨hm, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- no entry after the edge: climb on
    have hge : (stepAt n kk (j + 1)).len ≤ (stepAt n kk (j + 1)).idx := by
      have : (!(SBool.cmp .ult .W16 (.var 24) (.load 2 538 2)).eval (ca.envAt k g st.data)) = true := hcd.1
      rw [hult] at this
      simpa using this
    have hlt : j + 1 < pre.length := by
      rcases Nat.lt_or_ge (j + 1) pre.length with h' | h'
      · exact h'
      · have hpj : pre.length = j + 1 := by omega
        have := hsp.2.2.1
        rw [← stepAt_pre hsp.1, hpj] at this
        omega
    have hB := next_df (B := cl) (P' := PCl rt σ0 m0 fs ns) (σ := [(19, .ptr 2 0)]) (p := 2) (lim := [])
      hA hm hpc (by heavy_decide) rfl (by heavy_decide)
      (fresh_node hpre hS (memL_leaf hpre hS hA hc hm (lim := []) (by heavy_decide) (by decide) hM) (by rw [gOf_cut rfl]; exact (base0 hA hc).1)
        rfl rfl rfl hLy (gOf_ptr rfl hr) ⟨by decide, by simp [Step.blk, h640]⟩)
      (fun q hq => by cases hq)
      ⟨i, n, h, kk, pre, s, post, j + 1, hT.step (gOf_cut rfl) fun _ hL' => memL_leaf hpre hS hA hc hm
          (lim := []) (by heavy_decide) (by decide) hL', ⟨hk, by rw [gOf_cut rfl]; exact h23⟩, hsp, hlt,
        gOf_ptr rfl hr, by rw [gOf_cut rfl]; exact h22⟩
    refine .done _ (.inr ⟨18, _, at_node rt σ0 m0 fs ns node_cl (fact_cl rt σ0 m0 fs ns) hB, ?_⟩)
    rw [μ_cl, μ_ca, gOf_cut (j := 23) rfl, gOf_cut (j := 22) rfl]
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by omega)
  · -- at height `0`: unreachable
    have : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 22) (.var 22)) (.lit 0)).eval (ca.envAt k g st.data) =
      true := hcd.1
    rw [cz] at this
    simp at this
  · -- the descent by 8
    have h8 : 8 ≤ j + 1 := by
      have : (!(SBool.cmp .ult .W64 (.var 22) (.lit 8)).eval (ca.envAt k g st.data)) = true := hcd.1
      rw [c8] at this; simpa using this
    have hd8 : (j + 1) % 8 = 0 := by
      have : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 22) (.lit 7)) (.lit 0)).eval (ca.envAt k g st.data) =
        true := hcd.2.1
      rw [c7] at this; simpa using this
    have hlt : (stepAt n kk (j + 1)).idx < (stepAt n kk (j + 1)).len := by
      have : (!(SBool.cmp .ult .W16 (.var 24) (.load 2 538 2)).eval (ca.envAt k g st.data)) = false :=
        hcd.2.2.2.1
      rw [hult] at this
      simpa using this
    obtain ⟨hne, hpj, hys, hT', hsb, hsz, hsd, hslot⟩ := hdesc hlt
    let σ : List (Nat × Sym) := [(25, .ptr 2 0), (26, .bin .add .W64 (.lit 552) (.bin .add .W64 (.ptr 2 0)
      (.bin .mul .W64 (.var 24) (.lit 8)))), (29, .var 22)]
    have g26 : gOf σ (ca.envAt k g st.data) 26 = s.addr + BitVec.ofNat 64 (544 + 8 * (s.idx + 1)) := by
      rw [gOf_some rfl]; exact hslot
    have g29 : (gOf σ (ca.envAt k g st.data) 29).toNat = j + 1 := by rw [gOf_some rfl]; exact h22n
    have hB := next_df (B := nx 0) (P' := PNx rt σ0 m0 fs ns 0) (σ := σ) (p := 2) (lim := [])
      hA hm hpc (by heavy_decide) rfl (by heavy_decide)
      (fresh_in hpre hS (memL_leaf hpre hS hA hc hm (lim := []) (by heavy_decide) (by decide) hM) (by rw [gOf_cut rfl]; exact (base0 hA hc).1)
        rfl rfl rfl hsb (o := 544 + 8 * (s.idx + 1)) g26
        ⟨by decide, by simp only [Step.blk, hsz]; have := hsp.2.2.1; have := hlen11; rw [hys] at this; omega⟩)
      (fun q hq => by cases hq)
      ⟨i, n, h, kk, pre, s, post, ⟨hT'.step (gOf_cut rfl) fun _ hL' => memL_leaf hpre hS hA hc hm
          (lim := []) (by heavy_decide) (by decide) hL', ⟨hk, by rw [gOf_cut rfl]; exact h23⟩, hsp, hne,
        by rw [gOf_ptr rfl hr]; simp only [Step.blk]; rw [hys],
        by rw [gOf_cut rfl, h22, hpj], by rw [gOf_cut rfl, h24, hys]⟩,
        by rw [g29]; omega, by rw [g29]; omega, by simp only [↓reduceIte]; rw [g26, g29, ← hpj]; exact hsd⟩
    refine .done _ (.inr ⟨22 + 0, _, at_node rt σ0 m0 fs ns (node_nx (by decide))
      (fact_nx rt σ0 m0 fs ns (by decide)) hB, ?_⟩)
    rw [μ_nx (by decide), μ_ca, gOf_cut (j := 23) rfl]
    have := desc_lt (x := (gOf σ (ca.envAt k g st.data) 29).toNat - 0) (ph := 8 - 0)
      (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (BitVec.isLt _))) (by decide)
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by omega)
  · -- below 8, a multiple of 8, not `0`: unreachable
    have a : (!(SBool.cmp .ult .W64 (.var 22) (.lit 8)).eval (ca.envAt k g st.data)) = false := hcd.1
    have b : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 22) (.lit 7)) (.lit 0)).eval (ca.envAt k g st.data) =
      true := hcd.2.1
    rw [c8] at a; rw [c7] at b
    simp only [Bool.not_eq_false', decide_eq_true_eq] at a b
    omega
  · -- the descent a step at a time
    have hn8 : (j + 1) % 8 ≠ 0 := by
      have : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 22) (.lit 7)) (.lit 0)).eval (ca.envAt k g st.data) =
        false := hcd.1
      rw [c7] at this; simpa using this
    have hlt : (stepAt n kk (j + 1)).idx < (stepAt n kk (j + 1)).len := by
      have : (!(SBool.cmp .ult .W16 (.var 24) (.load 2 538 2)).eval (ca.envAt k g st.data)) = false :=
        hcd.2.2.1
      rw [hult] at this
      simpa using this
    obtain ⟨hne, hpj, hys, hT', hsb, hsz, hsd, hslot⟩ := hdesc hlt
    let σ : List (Nat × Sym) := [(25, .ptr 2 0), (26, .bin .add .W64 (.lit 552) (.bin .add .W64 (.ptr 2 0)
      (.bin .mul .W64 (.var 24) (.lit 8)))), (27, .lit 0), (28, .bin .and .W64 (.var 22) (.lit 7))]
    have g26 : gOf σ (ca.envAt k g st.data) 26 = s.addr + BitVec.ofNat 64 (544 + 8 * (s.idx + 1)) := by
      rw [gOf_some rfl]; exact hslot
    have g27 : (gOf σ (ca.envAt k g st.data) 27).toNat = 0 := by rw [gOf_some rfl]; rfl
    have g28 : (gOf σ (ca.envAt k g st.data) 28).toNat = (j + 1) % 8 := by
      rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]; rw [and7_toNat, h22n]
    have hB := next_df (B := nr) (P' := PNr rt σ0 m0 fs ns) (σ := σ) (p := 2) (lim := [])
      hA hm hpc (by heavy_decide) rfl (by heavy_decide)
      (fresh_in hpre hS (memL_leaf hpre hS hA hc hm (lim := []) (by heavy_decide) (by decide) hM) (by rw [gOf_cut rfl]; exact (base0 hA hc).1)
        rfl rfl rfl hsb (o := 544 + 8 * (s.idx + 1)) g26
        ⟨by decide, by simp only [Step.blk, hsz]; have := hsp.2.2.1; have := hlen11; rw [hys] at this; omega⟩)
      (fun q hq => by cases hq)
      ⟨i, n, h, kk, pre, s, post, ⟨hT'.step (gOf_cut rfl) fun _ hL' => memL_leaf hpre hS hA hc hm
          (lim := []) (by heavy_decide) (by decide) hL', ⟨hk, by rw [gOf_cut rfl]; exact h23⟩, hsp, hne,
        by rw [gOf_ptr rfl hr]; simp only [Step.blk]; rw [hys],
        by rw [gOf_cut rfl, h22, hpj], by rw [gOf_cut rfl, h24, hys]⟩,
        by rw [g27, g28]; omega, by rw [g28, gOf_cut rfl, h22n],
        by rw [g26, g27, gOf_cut rfl, h22n, Nat.sub_zero, ← hpj]; exact hsd⟩
    refine .done _ (.inr ⟨21, _, at_node rt σ0 m0 fs ns node_nr (fact_nr rt σ0 m0 fs ns) hB, ?_⟩)
    rw [μ_nr, μ_ca, gOf_cut (j := 23) rfl]
    have := desc_lt (x := (gOf σ (ca.envAt k g st.data) 22).toNat - (gOf σ (ca.envAt k g st.data) 27).toNat)
      (ph := 9) (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (BitVec.isLt _))) (by decide)
    exact inTree_lt (gOf_cut rfl) (gOf_cut rfl) (by omega)

end

end

end ProverAsm.Bus.X64.LayoutOf.DropForms
