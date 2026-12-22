module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Next
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.ZRoot
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Root
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.DyingNext.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FieldEDyingNext

/-!
# `dying_next`: from the entry

The iterator's front handle and length decide (`entry_step`): no entry left and a taken front, the
result none (`zf`); no entry left, the lazy root's descent then the climb that frees the path (`z`,
`zd`, `zx 0`) or the front edge's leaf (`z`); an entry left, the lazy root's descent (`rt`, `rd`,
`rx 0`) or the front edge's leaf (`ed`). A taken front with entries left, `unwrap_failed`, is not
reached: the length of a taken front is `0`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables (UsizeAt.of_eq Node usizeAt_of_bytes bytes_of_usizeAt)
open ProverX64V3Clmul.Verifier.FieldEDyingNext

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

/-! ## The entry's conditions -/

section
variable [Kraken.Labels] {env : Env} {x : Sym}

theorem sb_not (b : SBool) : (SBool.not b).eval env = !(b.eval env) := rfl

theorem c_zero : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval env =
    decide ((x.eval env).toNat = 0) := by
  simp only [SBool.eval, Sym.eval, cmp_eq, and_self]
  by_cases h : (x.eval env).toNat = 0
  · rw [decide_eq_true h, beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by simpa using h)
  · rw [decide_eq_false h, beq_eq_false_iff_ne]; exact fun he => h (by rw [he]; rfl)

theorem c_one : (SBool.cmp .eq .W64 x (.lit 1)).eval env = decide ((x.eval env).toNat = 1) := by
  simp only [SBool.eval, Sym.eval, cmp_eq]
  by_cases h : (x.eval env).toNat = 1
  · rw [decide_eq_true h, beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by simpa using h)
  · rw [decide_eq_false h, beq_eq_false_iff_ne]; exact fun he => h (by rw [he]; rfl)

theorem c_lt8 : (SBool.cmp .ult .W64 x (.lit 8)).eval env = decide ((x.eval env).toNat < 8) := by
  simp [SBool.eval, Sym.eval, cmp_ult]

theorem c_and7 : (SBool.cmp .eq .W64 (.bin .and .W64 x (.lit 7)) (.lit 0)).eval env =
    decide ((x.eval env).toNat % 8 = 0) := by
  simp only [SBool.eval, Sym.eval, cmp_eq]
  rw [← and7_toNat]
  by_cases h : (BinOp.apply .and .W64 (x.eval env) (BitVec.ofNat 64 7)).toNat = 0
  · rw [decide_eq_true h, beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by simpa using h)
  · rw [decide_eq_false h, beq_eq_false_iff_ne]; exact fun he => h (by rw [he]; rfl)

theorem c_one32 : (SBool.cmp .eq .W32 x (.lit 1)).eval env =
    decide ((x.eval env).toNat % 2 ^ 32 = 1) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits]
  by_cases h : (x.eval env).toNat % 2 ^ 32 = 1
  · rw [decide_eq_true h, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro he; apply h
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega

end

/-! ## The iterator at the entry -/

/-- The front edge's leaf is a live node, of 544 bytes, not at `0`. -/
theorem front_leaf [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {fr : Front} {m0 : MachineData}
    (hpre : DyingNextPre rt S σ0 fr m0) {n : Node} {h k : Nat} (hs : Sit fr n h k) :
    ((frontEdge n k).1, 544) ∈ fr.blocks ∧ (frontEdge n k).1 ≠ 0 ∧ (stepAt n k 0).addr = (frontEdge n k).1 := by
  obtain ⟨hin, -, -, -, -, hl, hh⟩ := path_facts hpre hs
  have h0 : 0 < (path n k).length := by omega
  have hp0 : (path n k).head? = some (stepAt n k 0) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0, stepAt_eq h0]
  rw [hp0] at hh
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hh
  have hb := hin (stepAt n k 0) (by rw [stepAt_eq h0]; exact List.getElem_mem h0)
  simp only [Step.blk, hh.1, hh.2.2] at hb
  exact ⟨hb, (blk_facts hpre hb).2.2.2.2.2.1, hh.1⟩


section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fr : Front} {m0 : MachineData}

/-- The entry's environment. -/
abbrev E0 (k : Nat) (m0 : MachineData) : Env := entry.envAt k (g0 m0) m0

/-- **The iterator's words at the entry**, by its front. -/
theorem front_words (hpre : DyingNextPre rt S σ0 fr m0) :
    (fr = .taken ∧ ((E0 k m0).load 2 0 8).toNat = 0 ∧ ((E0 k m0).load 2 64 8).toNat = 0) ∨
    (∃ n h, fr = .root n h ∧ ((E0 k m0).load 2 0 8).toNat = 1 ∧ ((E0 k m0).load 2 0 4).toNat = 1 ∧
      ((E0 k m0).load 2 8 8).toNat = 0 ∧ (E0 k m0).load 2 16 8 = n.addr ∧
      ((E0 k m0).load 2 24 8).toNat = h ∧ ((E0 k m0).load 2 64 8).toNat = count n) ∨
    (∃ n h kk, fr = .edge n h kk ∧ ((E0 k m0).load 2 0 8).toNat = 1 ∧
      ((E0 k m0).load 2 0 4).toNat = 1 ∧ (E0 k m0).load 2 8 8 = (frontEdge n kk).1 ∧
      ((E0 k m0).load 2 8 8).toNat ≠ 0 ∧ ((E0 k m0).load 2 16 8).toNat = 0 ∧
      (E0 k m0).load 2 24 8 = BitVec.ofNat 64 (frontEdge n kk).2 ∧
      ((E0 k m0).load 2 64 8).toNat = count n - kk) := by
  obtain ⟨-, -, -, hit, -⟩ := pre_parts hpre
  have hr2 : (E0 k m0).regions[2]? = some (reg m0 .rsi, 72) := by
    show (entry.envAt k (g0 m0) m0).regions[2]? = _
    rw [entry_regions]; rfl
  have hL : ∀ o v, UsizeAt m0.dmem (off (reg m0 .rsi) o) v → (E0 k m0).load 2 o 8 = BitVec.ofNat 64 v :=
    fun o v h => load_usize (by rw [Env.base_eq hr2]; exact h)
  have hv : ∀ o v, UsizeAt m0.dmem (off (reg m0 .rsi) o) v → ((E0 k m0).load 2 o 8).toNat = v :=
    fun o v h => by rw [hL o v h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1]
  have h0 : ∀ v, UsizeAt m0.dmem (reg m0 .rsi) v → UsizeAt m0.dmem (off (reg m0 .rsi) 0) v :=
    fun v h => by rwa [off, BitVec.add_zero]
  have h32 : UsizeAt m0.dmem (reg m0 .rsi) 1 → ((E0 k m0).load 2 0 4).toNat = 1 := fun h => by
    have := load_bytes (env := E0 k m0) (r := 2) (off := 0) (n := 4) (x := BitVec.ofNat 64 1) fun i hi => by
      rw [Env.base_eq hr2]
      have := bytes_of_usizeAt h i (by omega)
      rw [BitVec.add_zero]; exact this
    rw [this]; rfl
  cases fr with
  | taken =>
    obtain ⟨t0, t64⟩ := hit
    exact .inl ⟨rfl, hv 0 0 (h0 0 t0), hv 64 0 t64⟩
  | root n h =>
    obtain ⟨t0, t8, t16, t24, t64, -⟩ := hit
    refine .inr (.inl ⟨n, h, rfl, hv 0 1 (h0 1 t0), h32 t0, hv 8 0 t8, ?_, hv 24 h t24, hv 64 _ t64⟩)
    rw [hL 16 _ t16]; simp
  | edge n h kk =>
    obtain ⟨-, t0, t8, t16, t24, t64, -⟩ := hit
    have hne := (front_leaf hpre (.inl rfl) (n := n) (h := h) (k := kk)).2.1
    refine .inr (.inr ⟨n, h, kk, rfl, hv 0 1 (h0 1 t0), h32 t0, by rw [hL 8 _ t8]; simp,
      by rw [hv 8 _ t8]; exact fun h0' => hne (BitVec.eq_of_toNat_eq (by simpa using h0')),
      hv 16 0 t16, hL 24 _ t24, hv 64 _ t64⟩)

/-- The lazy root's subtree at the entry: a descent's node at height `h`, its live shape whole. -/
theorem root_nd (hpre : DyingNextPre rt S σ0 fr m0) {n : Node} {h : Nat} (hf : fr = .root n h) :
    NodeD m0.dmem fr.blocks [] (frontEdge n 0) h n.addr := by
  obtain ⟨hF, hbs, -⟩ := sit_pre hpre (.inr ⟨hf, rfl⟩)
  refine ⟨n, none, rfl, (frontAt_zero n h none).mp hF, rfl, fun b hb => ⟨?_, by simp⟩⟩
  rw [hbs, restBlocks_zero]; exact hb

/-- The ranges of the entry's leaves with none left: the tag and the frame's pushes. -/
def lim0 : List (Nat × Nat × Nat) :=
  [(2, 0, 8), (0, 8, 16), (0, 16, 24), (0, 24, 32), (0, 32, 40), (0, 40, 48), (0, 48, 56), (0, 56, 64)]

/-- With an entry left: the length and the frame's pushes. -/
def lim1 : List (Nat × Nat × Nat) :=
  [(2, 64, 72), (0, 8, 16), (0, 16, 24), (0, 24, 32), (0, 32, 40), (0, 40, 48), (0, 48, 56), (0, 56, 64)]

/-- The tag word at the entry, `1` with a front that is not taken. -/
theorem tag_one (hpre : DyingNextPre rt S σ0 fr m0) (hnt : fr ≠ .taken) : UsizeAt m0.dmem (reg m0 .rsi) 1 := by
  obtain ⟨-, -, -, hit, -⟩ := pre_parts hpre
  cases fr with
  | taken => exact absurd rfl hnt
  | root n h => exact hit.1
  | edge n h kk => exact hit.2.1

/-- The length word at the entry. -/
theorem len_word0 (hpre : DyingNextPre rt S σ0 fr m0) {n : Node} {h kk : Nat} (hs : Sit fr n h kk) :
    UsizeAt m0.dmem (off (reg m0 .rsi) 64) (count n - kk) := (sit_pre hpre hs).2.2.2.1

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fr : Front} {m0 : MachineData}
  {st' : MachineState}

/-- **`BaseA` after an entry's leaf** with an entry left. -/
theorem baseA_leaf (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S) {Sy : SState}
    (hm : Match (E0 k m0) Sy st'.data) (hww : writesWithin Sy lim1 = true)
    (hn0 : ∀ t < 8, findWrite 2 (0 + t) Sy.mem = none) {n : Node} {h kk : Nat} (hs : Sit fr n h kk)
    (hk : kk < count n) {g' : Nat → BitVec 64}
    (h23 : g' 23 = (Sym.bin .sub .W64 (.load 2 64 8) (.lit 1)).eval (E0 k m0)) :
    BaseA rt σ0 m0 fr n h kk [] g' st'.data := by
  have hA := entry_at (k := k) hpre hS
  obtain ⟨-, -, r2, -⟩ := std_regions hA (by decide)
  have hnt : fr ≠ .taken := by rcases hs with rfl | ⟨rfl, -⟩ <;> simp
  have t0 := usize_kept (o := 0) hm r2 (by decide) hn0 (by rw [off0]; exact tag_one hpre hnt)
  rw [off0] at t0
  have hl := len_word0 hpre hs
  have hr2 : (E0 k m0).regions[2]? = some (reg m0 .rsi, 72) := r2
  have e64 : (E0 k m0).load 2 64 8 = BitVec.ofNat 64 (count n - kk) :=
    load_usize (by rw [Env.base_eq hr2]; exact hl)
  refine ⟨hs, hk, mem_leaf hpre hS hA (by decide) hm hww (by decide) (by simp) (mem_entry hpre), t0, ?_⟩
  rw [h23]
  simp only [Sym.eval, e64]
  have hL1 : (BitVec.ofNat 64 (count n - kk)).toNat = count n - kk := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl.1]
  apply BitVec.eq_of_toNat_eq
  rw [sub_toNat (by rw [hL1]; simp; omega), hL1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show count n - kk - 1 < 2 ^ 64 by have := hl.1; omega)]

/-- **`BaseB` after an entry's leaf** with none left. -/
theorem baseB_leaf (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S) {Sy : SState}
    (hm : Match (E0 k m0) Sy st'.data) (hww : writesWithin Sy lim0 = true)
    (hw0 : ∀ t < 8, findWrite 2 (0 + t) Sy.mem = some (.lit 0, t))
    (hn64 : ∀ t < 8, findWrite 2 (64 + t) Sy.mem = none)
    (h64 : UsizeAt m0.dmem (off (reg m0 .rsi) 64) 0) : BaseB rt σ0 m0 fr [] st'.data := by
  have hA := entry_at (k := k) hpre hS
  obtain ⟨-, -, r2, -⟩ := std_regions hA (by decide)
  have t0 := usize_wrote (o := 0) hm r2 (by decide) hw0
  rw [off0] at t0
  exact ⟨mem_leaf hpre hS hA (by decide) hm hww (by decide) (by simp) (mem_entry hpre),
    by simpa [Sym.eval] using t0, usize_kept (o := 64) hm r2 (by decide) hn64 h64⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fr : Front} {m0 : MachineData}

/-- **From the entry** to a cut of the table, or the return. -/
theorem entry_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 fr m0 st' ∨ ∃ j g',
      At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (node j) (fact rt σ0 m0 fr j) g' st')
      ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hpre hS
  have hc : Std entry = true := by decide
  have hfw := front_words (k := k) hpre
  simp only [E0] at hfw
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, rfl, trivial, trivial, trivial, trivial,
      trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    trivial⟩
  all_goals
    simp only [CondsOk, AllOf, sb_not, c_zero, c_one, c_lt8, c_and7, c_one32,
      Bool.not_eq_true', Bool.not_eq_false', and_true] at hcd
  all_goals simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hcd
  all_goals simp only [Sym.eval] at hcd
  -- the three fronts
  all_goals rcases hfw with ⟨hf, t0, t64⟩ | ⟨n, h, hf, t0, t32, t8, t16, t24, t64⟩ |
    ⟨n, h, kk, hf, t0, t32, t8e, t8, t16, t24, t64⟩
  all_goals try (exfalso; omega)
  case refine_1.inl => -- [0] a taken front: the result none
    subst hf
    exact .done _ (.inr ⟨27, _, next_std (B := zf) (P' := PZf rt σ0 m0 .taken) (σ := []) (p := 4)
      (lim := lim0) hA hm hpc (by heavy_decide) rfl rfl (by heavy_decide) (fresh2_none (by decide))
      ⟨baseB_leaf hpre hS hm (by heavy_decide) (by heavy_decide) (by heavy_decide)
        (pre_parts hpre).2.2.2.1.2, fun f hf => by simp [Front.step] at hf, rfl, rfl⟩⟩)
  case refine_2.inr.inl => -- [1] an empty leaf root: the climb that frees it
    have hh : h = 0 := by omega
    have hc0 : count n = 0 := by omega
    subst hh
    obtain ⟨hfe, hL⟩ := nodeD_zero (root_nd hpre hf)
    have g19 : gOf [(19, .load 2 16 8)] (entry.envAt k (g0 m0) m0) 19 = n.addr := by rw [gOf_some rfl]; exact t16
    exact .done _ (.inr ⟨23, _, next_std (B := z) (P' := PZ rt σ0 m0 fr) (σ := [(19, .load 2 16 8)])
      (p := 4) (lim := lim0) hA hm hpc (by heavy_decide) rfl rfl (by heavy_decide)
      (fresh_mk hpre hS hA hc hm (by decide) rfl rfl rfl hL.1 (o := 0) (n := 544) (by decide) (by simp)
        (by show some (gOf _ _ 19, 544) = _; rw [g19, BitVec.add_zero]))
      (pz_leaf hpre hf hc0 (baseB_leaf hpre hS hm (by heavy_decide) (by heavy_decide) (by heavy_decide)
        (by have := len_word0 hpre (.inr ⟨hf, rfl⟩); rwa [hc0] at this)) (by rw [hfe, g19]))⟩)
  case refine_4.inr.inl => -- [3] the empty root's descent by 8
    have hc0 : count n = 0 := by omega
    have hND := root_nd hpre hf
    have hND' : NodeD m0.dmem fr.blocks [] (frontEdge n 0) ((h - 1) + 1) n.addr := by
      rw [show h - 1 + 1 = h by omega]; exact hND
    have hL := (nodeD_succ hND').1
    have g19 : gOf [(19, .load 2 16 8), (22, .load 2 24 8)] (entry.envAt k (g0 m0) m0) 19 = n.addr := by
      rw [gOf_some rfl]; exact t16
    have g22 : (gOf [(19, .load 2 16 8), (22, .load 2 24 8)] (entry.envAt k (g0 m0) m0) 22).toNat = h := by
      rw [gOf_some rfl]; exact t24
    exact .done _ (.inr ⟨29 + 0, _, next_std (B := zx 0) (P' := PZx rt σ0 m0 fr 0)
      (σ := [(19, .load 2 16 8), (22, .load 2 24 8)]) (p := 4) (lim := lim0) hA hm hpc (by heavy_decide)
      rfl rfl (by heavy_decide)
      (fresh_mk hpre hS hA hc hm (by decide) rfl rfl rfl hL.1 (o := 0) (n := 552) (by decide) (by simp)
        (by show some (gOf _ _ 19, 552) = _; rw [g19, BitVec.add_zero]))
      ⟨n, h, hf, hc0, baseB_leaf hpre hS hm (by heavy_decide) (by heavy_decide) (by heavy_decide)
        (by have := len_word0 hpre (.inr ⟨hf, rfl⟩); rwa [hc0] at this),
        by rw [g22]; omega, by rw [g22]; omega, by rw [g22, g19, Nat.sub_zero]; exact hND⟩⟩)
  case refine_5.inr.inl => -- [4] the empty root's descent a step at a time
    have hc0 : count n = 0 := by omega
    have hND := root_nd hpre hf
    have hND' : NodeD m0.dmem fr.blocks [] (frontEdge n 0) ((h - 1) + 1) n.addr := by
      rw [show h - 1 + 1 = h by omega]; exact hND
    have hL := (nodeD_succ hND').1
    have g19 : gOf [(19, .load 2 16 8), (21, .lit 0), (22, .bin .and .W64 (.load 2 24 8) (.lit 7)),
        (24, .load 2 24 8)] (entry.envAt k (g0 m0) m0) 19 = n.addr := by rw [gOf_some rfl]; exact t16
    have g21 : (gOf [(19, .load 2 16 8), (21, .lit 0), (22, .bin .and .W64 (.load 2 24 8) (.lit 7)),
        (24, .load 2 24 8)] (entry.envAt k (g0 m0) m0) 21).toNat = 0 := by rw [gOf_some rfl]; rfl
    have g22 : (gOf [(19, .load 2 16 8), (21, .lit 0), (22, .bin .and .W64 (.load 2 24 8) (.lit 7)),
        (24, .load 2 24 8)] (entry.envAt k (g0 m0) m0) 22).toNat = h % 8 := by
      rw [gOf_some rfl]; simp only [Sym.eval]; rw [and7_toNat, t24]
    have g24 : (gOf [(19, .load 2 16 8), (21, .lit 0), (22, .bin .and .W64 (.load 2 24 8) (.lit 7)),
        (24, .load 2 24 8)] (entry.envAt k (g0 m0) m0) 24).toNat = h := by rw [gOf_some rfl]; exact t24
    exact .done _ (.inr ⟨28, _, next_std (B := zd) (P' := PZd rt σ0 m0 fr)
      (σ := [(19, .load 2 16 8), (21, .lit 0), (22, .bin .and .W64 (.load 2 24 8) (.lit 7)),
        (24, .load 2 24 8)]) (p := 4) (lim := lim0) hA hm hpc (by heavy_decide) rfl rfl (by heavy_decide)
      (fresh_mk hpre hS hA hc hm (by decide) rfl rfl rfl hL.1 (o := 0) (n := 552) (by decide) (by simp)
        (by show some (gOf _ _ 19, 552) = _; rw [g19, BitVec.add_zero]))
      ⟨n, h, hf, hc0, baseB_leaf hpre hS hm (by heavy_decide) (by heavy_decide) (by heavy_decide)
        (by have := len_word0 hpre (.inr ⟨hf, rfl⟩); rwa [hc0] at this),
        g24, by rw [g21, g22]; omega, by rw [g22, g24], by rw [g21, g19, Nat.sub_zero]; exact hND⟩⟩)
  case refine_6.inr.inr => -- [5] the front edge with none left: the climb that frees the path
    have hs : Sit fr n h kk := .inl hf
    obtain ⟨hb, -, ha⟩ := front_leaf hpre hs
    have hl := (path_facts hpre hs).2.2.2.2.2.1
    have g19 : gOf [(19, .load 2 8 8)] (entry.envAt k (g0 m0) m0) 19 = (frontEdge n kk).1 := by rw [gOf_some rfl]; exact t8e
    exact .done _ (.inr ⟨23, _, next_std (B := z) (P' := PZ rt σ0 m0 fr) (σ := [(19, .load 2 8 8)])
      (p := 4) (lim := lim0) hA hm hpc (by heavy_decide) rfl rfl (by heavy_decide)
      (fresh_mk hpre hS hA hc hm (by decide) rfl rfl rfl hb (o := 0) (n := 544) (by decide) (by simp)
        (by show some (gOf _ _ 19, 544) = _; rw [g19, BitVec.add_zero]))
      ⟨n, h, kk, 0, hs, by omega, baseB_leaf hpre hS hm (by heavy_decide) (by heavy_decide)
        (by heavy_decide) (by have := len_word0 hpre hs; rwa [show count n - kk = 0 by omega] at this),
        by omega, by rw [g19, ha]⟩⟩)
  case refine_8.inr.inl => -- [7] the leaf root with an entry
    have hh : h = 0 := by omega
    subst hh
    obtain ⟨hfe, hL⟩ := nodeD_zero (root_nd hpre hf)
    have g19 : gOf [(19, .load 2 16 8), (23, .bin .sub .W64 (.load 2 64 8) (.lit 1))] (entry.envAt k (g0 m0) m0) 19 = n.addr := by
      rw [gOf_some rfl]; exact t16
    exact .done _ (.inr ⟨1, _, next_std (B := DyingNext.rt) (P' := PRt rt σ0 m0 fr)
      (σ := [(19, .load 2 16 8), (23, .bin .sub .W64 (.load 2 64 8) (.lit 1))]) (p := 4) (lim := lim1)
      hA hm hpc (by heavy_decide) rfl rfl (by heavy_decide)
      (fresh_mk hpre hS hA hc hm (by decide) rfl rfl rfl hL.1 (o := 0) (n := 544) (by decide) (by simp)
        (by show some (gOf _ _ 19, 544) = _; rw [g19, BitVec.add_zero]))
      ⟨n, 0, baseA_leaf hpre hS hm (by heavy_decide) (by heavy_decide) (.inr ⟨hf, rfl⟩) (by omega)
        (gOf_some rfl), hf, by rw [g19, hfe], by rw [hfe]⟩⟩)
  case refine_9.inr.inl => -- [8] the root's descent by 8, with an entry
    have hND := root_nd hpre hf
    have hND' : NodeD m0.dmem fr.blocks [] (frontEdge n 0) ((h - 1) + 1) n.addr := by
      rw [show h - 1 + 1 = h by omega]; exact hND
    have hL := (nodeD_succ hND').1
    have g19 : gOf [(19, .load 2 16 8), (22, .load 2 24 8), (23, .bin .sub .W64 (.load 2 64 8) (.lit 1))]
        (entry.envAt k (g0 m0) m0) 19 = n.addr := by rw [gOf_some rfl]; exact t16
    have g22 : (gOf [(19, .load 2 16 8), (22, .load 2 24 8), (23, .bin .sub .W64 (.load 2 64 8) (.lit 1))]
        (entry.envAt k (g0 m0) m0) 22).toNat = h := by rw [gOf_some rfl]; exact t24
    exact .done _ (.inr ⟨3 + 0, _, next_std (B := rx 0) (P' := PRx rt σ0 m0 fr 0)
      (σ := [(19, .load 2 16 8), (22, .load 2 24 8), (23, .bin .sub .W64 (.load 2 64 8) (.lit 1))])
      (p := 4) (lim := lim1) hA hm hpc (by heavy_decide) rfl rfl (by heavy_decide)
      (fresh_mk hpre hS hA hc hm (by decide) rfl rfl rfl hL.1 (o := 0) (n := 552) (by decide) (by simp)
        (by show some (gOf _ _ 19, 552) = _; rw [g19, BitVec.add_zero]))
      ⟨n, h, baseA_leaf hpre hS hm (by heavy_decide) (by heavy_decide) (.inr ⟨hf, rfl⟩) (by omega)
        (gOf_some rfl), hf, by rw [g22]; omega, by rw [g22]; omega,
        by rw [g22, g19, Nat.sub_zero]; exact hND⟩⟩)
  case refine_11.inr.inl => -- [10] the root's descent a step at a time, with an entry
    have hND := root_nd hpre hf
    have hND' : NodeD m0.dmem fr.blocks [] (frontEdge n 0) ((h - 1) + 1) n.addr := by
      rw [show h - 1 + 1 = h by omega]; exact hND
    have hL := (nodeD_succ hND').1
    have g19 : gOf [(19, .load 2 16 8), (21, .lit 0), (22, .bin .and .W64 (.load 2 24 8) (.lit 7)),
        (24, .load 2 24 8), (23, .bin .sub .W64 (.load 2 64 8) (.lit 1))] (entry.envAt k (g0 m0) m0) 19 = n.addr := by
      rw [gOf_some rfl]; exact t16
    have g21 : (gOf [(19, .load 2 16 8), (21, .lit 0), (22, .bin .and .W64 (.load 2 24 8) (.lit 7)),
        (24, .load 2 24 8), (23, .bin .sub .W64 (.load 2 64 8) (.lit 1))] (entry.envAt k (g0 m0) m0) 21).toNat = 0 := by
      rw [gOf_some rfl]; rfl
    have g22 : (gOf [(19, .load 2 16 8), (21, .lit 0), (22, .bin .and .W64 (.load 2 24 8) (.lit 7)),
        (24, .load 2 24 8), (23, .bin .sub .W64 (.load 2 64 8) (.lit 1))] (entry.envAt k (g0 m0) m0) 22).toNat = h % 8 := by
      rw [gOf_some rfl]; simp only [Sym.eval]; rw [and7_toNat, t24]
    have g24 : (gOf [(19, .load 2 16 8), (21, .lit 0), (22, .bin .and .W64 (.load 2 24 8) (.lit 7)),
        (24, .load 2 24 8), (23, .bin .sub .W64 (.load 2 64 8) (.lit 1))] (entry.envAt k (g0 m0) m0) 24).toNat = h := by
      rw [gOf_some rfl]; exact t24
    exact .done _ (.inr ⟨2, _, next_std (B := rd) (P' := PRd rt σ0 m0 fr)
      (σ := [(19, .load 2 16 8), (21, .lit 0), (22, .bin .and .W64 (.load 2 24 8) (.lit 7)),
        (24, .load 2 24 8), (23, .bin .sub .W64 (.load 2 64 8) (.lit 1))]) (p := 4) (lim := lim1)
      hA hm hpc (by heavy_decide) rfl rfl (by heavy_decide)
      (fresh_mk hpre hS hA hc hm (by decide) rfl rfl rfl hL.1 (o := 0) (n := 552) (by decide) (by simp)
        (by show some (gOf _ _ 19, 552) = _; rw [g19, BitVec.add_zero]))
      ⟨n, h, baseA_leaf hpre hS hm (by heavy_decide) (by heavy_decide) (.inr ⟨hf, rfl⟩) (by omega)
        (gOf_some rfl), hf, g24, by rw [g21, g22]; omega, by rw [g22, g24],
        by rw [g21, g19, Nat.sub_zero]; exact hND⟩⟩)
  case refine_12.inr.inr => -- [11] the front edge's leaf, with an entry
    have hs : Sit fr n h kk := .inl hf
    obtain ⟨hb, -, -⟩ := front_leaf hpre hs
    have g19 : gOf [(19, .load 2 8 8), (21, .load 2 16 8), (22, .load 2 24 8),
        (23, .bin .sub .W64 (.load 2 64 8) (.lit 1))] (entry.envAt k (g0 m0) m0) 19 = (frontEdge n kk).1 := by
      rw [gOf_some rfl]; exact t8e
    have g21 : gOf [(19, .load 2 8 8), (21, .load 2 16 8), (22, .load 2 24 8),
        (23, .bin .sub .W64 (.load 2 64 8) (.lit 1))] (entry.envAt k (g0 m0) m0) 21 = 0 := by
      rw [gOf_some rfl]; exact BitVec.eq_of_toNat_eq (by simp only [Sym.eval]; simpa using t16)
    have g22 : gOf [(19, .load 2 8 8), (21, .load 2 16 8), (22, .load 2 24 8),
        (23, .bin .sub .W64 (.load 2 64 8) (.lit 1))] (entry.envAt k (g0 m0) m0) 22 = BitVec.ofNat 64 (frontEdge n kk).2 := by
      rw [gOf_some rfl]; exact t24
    exact .done _ (.inr ⟨0, _, next_std (B := ed) (P' := PEd rt σ0 m0 fr)
      (σ := [(19, .load 2 8 8), (21, .load 2 16 8), (22, .load 2 24 8),
        (23, .bin .sub .W64 (.load 2 64 8) (.lit 1))]) (p := 4) (lim := lim1)
      hA hm hpc (by heavy_decide) rfl rfl (by heavy_decide)
      (fresh_mk hpre hS hA hc hm (by decide) rfl rfl rfl hb (o := 0) (n := 544) (by decide) (by simp)
        (by show some (gOf _ _ 19, 544) = _; rw [g19, BitVec.add_zero]))
      ⟨n, h, kk, baseA_leaf hpre hS hm (by heavy_decide) (by heavy_decide) hs (by omega) (gOf_some rfl),
        hf, g19, g21, g22⟩⟩)
end

end

end ProverAsm.Bus.X64.LayoutOf.DyingNext
