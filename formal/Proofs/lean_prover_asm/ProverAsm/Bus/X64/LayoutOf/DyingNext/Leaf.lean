module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Link
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.DyingNext.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FieldEDyingNext

/-!
# `dying_next`: the front's leaf with an entry left

At the front edge's leaf (`ed`, `rt` after the lazy root's descent), its key count decides
(`leaf_facts`): an entry after the edge is the next entry, in the leaf (`pre = []`), and the
function returns its handle and the edge after it (`leaf_ret`); otherwise the front climbs out
(`cl`, the path's node `0`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables (UsizeAt.of_eq Node)
open ProverX64V3Clmul.Verifier.FieldEDyingNext

set_option Elab.async false

@[expose] public section

sym_walk wEd := run code (jumpTable code) cuts ed.i ed.S
sym_walk wRt := run code (jumpTable code) cuts rt.i rt.S

/-- A list split after `pre`: its elements before, then `s`. -/
theorem split_get {α : Type} {l pre post : List α} {s : α} (h : l = pre ++ s :: post) :
    l[pre.length]? = some s ∧ ∀ j < pre.length, l[j]? = pre[j]? := by
  subst h
  refine ⟨by simp, fun j hj => ?_⟩
  rw [List.getElem?_append_left hj]

theorem freedTo_pre {n : Node} {k : Nat} {pre post : List Step} {s : Step}
    (h : path n k = pre ++ s :: post) : freedTo n k pre.length = pre.map Step.blk := by
  rw [freedTo, h, List.take_append_of_le_length le_rfl, List.take_length]

theorem stepAt_pre {n : Node} {k : Nat} {pre post : List Step} {s : Step}
    (h : path n k = pre ++ s :: post) : stepAt n k pre.length = s := by
  unfold stepAt; rw [List.getD_eq_getElem?_getD, (split_get h).1]; rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fr : Front} {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState}

/-- **The path's split** at the entry, with an entry left. -/
theorem split_of (hpre : DyingNextPre rt S σ0 fr m0) {n : Node} {h kk : Nat} (hs : Sit fr n h kk)
    (hk : kk < count n) : ∃ pre s post, Split m0.dmem n h kk pre s post := by
  obtain ⟨hF, -⟩ := sit_pre hpre hs
  exact path_split n h kk none hF hk

/-- **The front edge's leaf**: the path's node `0`, a leaf of 544 bytes, its key count a word at 538
and at most eleven; the split: an entry after the edge is the leaf's, else the front climbs. -/
theorem leaf_facts (hpre : DyingNextPre rt S σ0 fr m0) {n : Node} {h kk : Nat} (hs : Sit fr n h kk)
    {pre : List Step} {s : Step} {post : List Step} (hsp : Split m0.dmem n h kk pre s post) :
    (stepAt n kk 0).addr = (frontEdge n kk).1 ∧ (stepAt n kk 0).idx = (frontEdge n kk).2 ∧
      (stepAt n kk 0).size = 544 ∧ (stepAt n kk 0).len ≤ 11 ∧
      WordAt m0.dmem (off (stepAt n kk 0).addr 538) 2 (stepAt n kk 0).len ∧
      ((stepAt n kk 0).idx < (stepAt n kk 0).len → pre = [] ∧ s = stepAt n kk 0) ∧
      ((stepAt n kk 0).len ≤ (stepAt n kk 0).idx → pre ≠ []) := by
  obtain ⟨-, -, -, -, -, hl, hh⟩ := path_facts hpre hs
  have h0 : 0 < (path n kk).length := by omega
  obtain ⟨hhead, -, -⟩ := step_head hpre hs h0
  have hp0 : (path n kk)[0]? = some (stepAt n kk 0) := by
    rw [stepAt_eq h0, List.getElem?_eq_getElem h0]
  have hhd : (path n kk).head? = some (stepAt n kk 0) := by
    rw [List.head?_eq_getElem?]; exact hp0
  rw [hhd] at hh
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨h1, h2, h3⟩ := hh
  obtain ⟨hpath, hpre', hsl, -⟩ := hsp
  refine ⟨h1, h2, h3, hhead.1, hhead.2.1, fun hlt => ?_, fun hle hnil => ?_⟩
  · cases pre with
    | nil =>
      have := (split_get hpath).1
      simp only [List.length_nil] at this
      rw [hp0] at this
      exact ⟨rfl, (Option.some.inj this).symm⟩
    | cons x t =>
      have hx : x = stepAt n kk 0 := by
        have := (split_get hpath).2 0 (by simp)
        rw [hp0] at this; simpa using this.symm
      have := hpre' x List.mem_cons_self
      rw [hx] at this; omega
  · subst hnil
    have := (split_get hpath).1
    simp only [List.length_nil] at this
    rw [hp0, Option.some.injEq] at this
    rw [this] at hle; omega

/-- **A word the cut knows**, which the leaf did not write. -/
theorem known_usize (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn A P g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {r o : Nat} {v : Sym} (hw : ⟨r, o, 8, v⟩ ∈ A.words)
    {b : BitVec 64} {n : Nat} (hb : (A.envAt k g st.data).regions[r]? = some (b, n)) (hon : o + 8 ≤ n)
    (hnone : ∀ t < 8, findWrite r (o + t) Sy.mem = none) :
    UsizeAt st'.data.dmem (off b o) (v.eval (A.envAt k g st.data)).toNat := by
  refine ProverAsm.Bus.X64.LayoutTables.usizeAt_of_bytes fun t ht => ?_
  rw [kept_bytes hm hb hon hnone t ht]
  have := hA.m.known _ hw t ht
  rw [Env.base_eq hb] at this
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact this

/-- The length's new value at a cut of `BaseA`. -/
theorem len_word (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn A P g st) (hc : Std A = true)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hw : lenW ∈ A.words)
    (hnone : ∀ t < 8, findWrite 2 (64 + t) Sy.mem = none) {c : Nat} (hc64 : c < 2 ^ 64)
    (h23 : g 23 = BitVec.ofNat 64 c) : UsizeAt st'.data.dmem (off (reg m0 .rsi) 64) c := by
  obtain ⟨-, -, r2, -⟩ := std_regions hA hc
  have := known_usize hA hm hw r2 (by decide) hnone
  rw [show (Sym.var 23).eval (A.envAt k g st.data) = g 23 from rfl, h23, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc64] at this
  exact this

omit [Host] in
theorem gOf_nil [Kraken.Labels] (env : Env) : gOf [] env = env.vars := by funext j; rfl

/-- **The front edge's leaf's key count**, loaded from region 4. -/
theorem load_len {F : List (BitVec 64 × Nat)} (hM : Mem rt σ0 m0 fr.blocks F st.data)
    {x : BitVec 64 × Nat} (hx : x ∈ fr.blocks) (hxF : x ∉ F)
    (h544 : 544 ≤ x.2) {len : Nat} (hlen : len ≤ 11) (hw : WordAt m0.dmem (off x.1 538) 2 len)
    {nr : Nat} (h4 : (A.regions g)[4]? = some (x.1, nr)) :
    (A.envAt k g st.data).load 4 538 2 = BitVec.ofNat 64 len := by
  refine load_word (by decide) ?_ (by omega)
  rw [Env.base_eq (env := A.envAt k g st.data) h4]
  exact keep_word hM hx hxF (by omega) hw

omit [Host] in
/-- `cmpq %rax, %r` with `jae`/`jb` on a zero-extended key count. -/
theorem ult_len [Kraken.Labels] {env : Env} {x : Sym} {len : Nat} (hlen : len ≤ 11)
    (h : env.load 4 538 2 = BitVec.ofNat 64 len) :
    (SBool.cmp .ult .W64 x (.un (.zext .W16) .W32 (.load 4 538 2))).eval env =
      decide ((x.eval env).toNat < len) := by
  simp only [SBool.eval, Sym.eval, h, zext16 (show len < 2 ^ 16 by omega), cmp_ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show len < 2 ^ 64 by omega)]

/-- **The leaf's entry**: the function returns its handle, the front the edge after it. -/
theorem leaf_ret (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn A P g st) (hc : Std A = true)
    {n : Node} {h kk : Nat} (hs : Sit fr n h kk) (hk : kk < count n) {s : Step} {post : List Step}
    (hsp : Split m0.dmem n h kk [] s post) (hM : Mem rt σ0 m0 fr.blocks [] st.data)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {a : Sym}
    (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk 64 A.toCut Sy a lim = true) (hl : StdLim (A.dirty ++ lim) = true)
    (r0 : UsizeAt st'.data.dmem (reg m0 .rdi) s.addr.toNat)
    (r8 : UsizeAt st'.data.dmem (off (reg m0 .rdi) 8) 0)
    (r16 : UsizeAt st'.data.dmem (off (reg m0 .rdi) 16) s.idx)
    (i0 : UsizeAt st'.data.dmem (reg m0 .rsi) 1)
    (i8 : UsizeAt st'.data.dmem (off (reg m0 .rsi) 8) s.addr.toNat)
    (i16 : UsizeAt st'.data.dmem (off (reg m0 .rsi) 16) 0)
    (i24 : UsizeAt st'.data.dmem (off (reg m0 .rsi) 24) (s.idx + 1))
    (i64 : UsizeAt st'.data.dmem (off (reg m0 .rsi) 64) (count n - (kk + 1))) :
    Done rt S σ0 fr m0 st' := by
  obtain ⟨-, -, -, hkv, hcl, hfe, -⟩ := hsp
  have hcl' : climbed n kk = [] := by rw [hcl]; rfl
  have hstep := step_some hs hk
  have hw : writesWithin Sy lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2
  have hl2 : StdLim lim = true := by
    simp only [StdLim, List.all_append, Bool.and_eq_true] at hl ⊢; exact hl.2
  have hM' := mem_leaf hpre hS hA hc hm hw hl2 (by simp) hM
  have hfe' := hfe rfl
  refine ret_done hpre hS hA hc hm hpc hok hl (by rw [hstep, hcl']; exact hM)
    (by rw [hstep, hcl']; simp) ?_ ?_
  · refine iter_next hpre hs hk (by rw [hcl']; exact hM') i0 (by rw [hfe']; exact i8) i16
      (by rw [hfe']; exact i24) i64
  · rw [hstep, hkv]
    exact ⟨r0, r8, r16⟩


/-- Region 4's base, through a pointer. -/
theorem ptr4 {d : MachineData} {b : BitVec 64} {n : Nat} (h4 : (A.regions g)[4]? = some (b, n)) :
    (Sym.ptr 4 0).eval (A.envAt k g d) = b := by
  show (A.envAt k g d).base 4 + BitVec.ofInt 64 0 = b
  rw [Env.base_eq (env := A.envAt k g d) h4]
  exact BitVec.add_zero _

omit [Host] in
theorem off0 (a : BitVec 64) : off a 0 = a := BitVec.add_zero a

/-- **At the front edge's leaf.** -/
theorem ed_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn ed (PEd rt σ0 m0 fr) g st) :
    Next k rt S σ0 fr m0 0 g st := by
  obtain ⟨n, h, kk, ⟨hs, hk, hM, h1, h23⟩, hfr, h19, h21, h22⟩ := hA.p
  have hc : Std ed = true := rfl
  obtain ⟨-, r1, r2, -⟩ := std_regions hA hc
  obtain ⟨pre, s, post, hsp⟩ := split_of hpre hs hk
  obtain ⟨ha, hi, hsz, hlen11, hword, hin, hout⟩ := leaf_facts hpre hs hsp
  have h0 : 0 < (path n kk).length := by have := (path_facts hpre hs).2.2.2.2.2.1; omega
  obtain ⟨-, hx, -, -⟩ := freed_facts hpre hs h0
  obtain ⟨-, hidx, -⟩ := step_head hpre hs h0
  have h4 : (ed.regions g)[4]? = some ((stepAt n kk 0).blk.1, 544) := by
    show some (g 19, 544) = _; rw [h19, ← ha]; rfl
  have hload := load_len (A := ed) (k := k) hM hx (by simp) (by simp [Step.blk, hsz]) hlen11 hword h4
  have h22n : (g 22).toNat = (stepAt n kk 0).idx := by
    rw [h22, BitVec.toNat_ofNat, ← hi, Nat.mod_eq_of_lt (by omega)]
  have hc64 : count n - kk - 1 < 2 ^ 64 := by
    have := (sit_pre hpre hs).2.2.2.1.1; omega
  have hult := ult_len (env := ed.envAt k g st.data) (x := .var 22) hlen11 hload
  simp only [Sym.eval, envAt_vars, h22n] at hult
  have h21z : ∀ b, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 21) (.var 21)) (.lit 0)).eval
      (ed.envAt k g st.data) = b → b = true := fun b hb => by
    rw [← hb]; simp [SBool.eval, Sym.eval, h21, cmp_eq, and_self]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEd
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, _⟩ => ?_,
    fun st' ⟨hm, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, _⟩ => ?_, trivial⟩
  · -- no entry after the edge: the climb
    have hle : (stepAt n kk 0).len ≤ (stepAt n kk 0).idx := by
      have : (!(SBool.cmp .ult .W64 (.var 22) (.un (.zext .W16) .W32 (.load 4 538 2))).eval
          (ed.envAt k g st.data)) = true := hcd.1
      rw [hult] at this
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      omega
    have hpos : 0 < pre.length := List.length_pos_of_ne_nil (hout hle)
    have hww : writesWithin wEd.S0 [] = true := by heavy_decide
    have hM' := mem_leaf hpre hS hA hc hm hww (by decide) (by simp) hM
    have hB := next_std (B := cl) (P' := PCl rt σ0 m0 fr) (σ := []) (p := 5) (lim := []) hA hm hpc
      (by heavy_decide) rfl rfl (by heavy_decide) (fresh2_none (by decide))
      ⟨n, h, kk, pre, s, post, 0, ⟨hs, hk, hM', usize_same hA hm hww h1,
        by rw [gOf_cut rfl]; exact h23⟩, hsp, hpos, by rw [gOf_cut rfl, h19, ha],
        by rw [gOf_cut rfl, h21]; rfl⟩
    refine .done _ (.inr ⟨11, _, hB, ?_⟩)
    rw [μ_cl, μ_ed]
    exact block_lt (by decide) (climb_lt _ (by decide))
  · -- the leaf's entry
    have hlt : (stepAt n kk 0).idx < (stepAt n kk 0).len := by
      have : (!(SBool.cmp .ult .W64 (.var 22) (.un (.zext .W16) .W32 (.load 4 538 2))).eval
          (ed.envAt k g st.data)) = false := hcd.2.1
      rw [hult] at this
      simp only [Bool.not_eq_false', decide_eq_true_eq] at this
      omega
    obtain ⟨rfl, rfl⟩ := hin hlt
    have hp4 := ptr4 (A := ed) (k := k) (d := st.data) h4
    have r0 := usize_wrote (o := 0) (v := .ptr 4 0) hm r1 (by decide) (by heavy_decide)
    have r8 := usize_wrote (o := 8) (v := .var 21) hm r1 (by decide) (by heavy_decide)
    have r16 := usize_wrote (o := 16) (v := .var 22) hm r1 (by decide) (by heavy_decide)
    have i8 := usize_wrote (o := 8) (v := .ptr 4 0) hm r2 (by decide) (by heavy_decide)
    have i16 := usize_wrote (o := 16) (v := .lit 0) hm r2 (by decide) (by heavy_decide)
    have i24 := usize_wrote (o := 24) (v := .bin .add .W64 (.var 22) (.lit 1)) hm r2 (by decide)
      (by heavy_decide)
    have i0 := usize_kept (o := 0) hm r2 (by decide) (by heavy_decide) (by rw [off0]; exact h1)
    have i64 := len_word hA hc hm (by decide) (by heavy_decide) hc64 h23
    rw [hp4] at r0 i8
    rw [off0] at r0 i0
    simp only [Sym.eval, envAt_vars, h21, h22n] at r8 r16 i24 i16
    rw [add_one (by rw [h22n]; omega), h22n] at i24
    refine .done _ (.inl (leaf_ret hpre hS hA hc hs hk hsp hM hm hpc
      (lim := [(1, 16, 24), (1, 8, 16), (1, 0, 8), (2, 24, 32), (2, 16, 24), (2, 8, 16)]) (by heavy_decide)
      (by decide) r0 (by simpa using r8) r16 i0 i8 (by simpa using i16) i24
      (by rw [show count n - (kk + 1) = count n - kk - 1 by omega]; exact i64)))
  all_goals
    exfalso
    first
      | exact absurd (h21z _ hcd.2.2.1) (by simp)
      | exact absurd (h21z _ hcd.2.1) (by simp)

/-- **At the first leaf after the lazy root's descent.** -/
theorem rt_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn DyingNext.rt (PRt rt σ0 m0 fr) g st) :
    Next k rt S σ0 fr m0 1 g st := by
  obtain ⟨n, h, ⟨hs, hk, hM, h1, h23⟩, hfr, h19, hfe0⟩ := hA.p
  have hc : Std DyingNext.rt = true := rfl
  obtain ⟨-, r1, r2, -⟩ := std_regions hA hc
  obtain ⟨pre, s, post, hsp⟩ := split_of hpre hs hk
  obtain ⟨ha, hi, hsz, hlen11, hword, hin, hout⟩ := leaf_facts hpre hs hsp
  have h0 : 0 < (path n 0).length := by have := (path_facts hpre hs).2.2.2.2.2.1; omega
  obtain ⟨-, hx, -, -⟩ := freed_facts hpre hs h0
  have h4 : (DyingNext.rt.regions g)[4]? = some ((stepAt n 0 0).blk.1, 544) := by
    show some (g 19, 544) = _; rw [h19, ← ha]; rfl
  have hload := load_len (A := DyingNext.rt) (k := k) hM hx (by simp) (by simp [Step.blk, hsz]) hlen11 hword h4
  have hc64 : count n - 0 - 1 < 2 ^ 64 := by
    have := (sit_pre hpre hs).2.2.2.1.1; omega
  have hult := ult_len (env := DyingNext.rt.envAt k g st.data) (x := .lit 0) hlen11 hload
  have hi0 : (stepAt n 0 0).idx = 0 := by rw [hi, hfe0]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRt ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- the leaf's entry
    have hlt : (stepAt n 0 0).idx < (stepAt n 0 0).len := by
      have : (SBool.cmp .ult .W64 (.lit 0) (.un (.zext .W16) .W32 (.load 4 538 2))).eval
          (DyingNext.rt.envAt k g st.data) = true := hcd.1
      rw [hult] at this
      simp only [Sym.eval, BitVec.toNat_ofNat, decide_eq_true_eq] at this
      omega
    obtain ⟨rfl, rfl⟩ := hin hlt
    have hp4 := ptr4 (A := DyingNext.rt) (k := k) (d := st.data) h4
    have r0 := usize_wrote (o := 0) (v := .ptr 4 0) hm r1 (by decide) (by heavy_decide)
    have r8 := usize_wrote (o := 8) (v := .lit 0) hm r1 (by decide) (by heavy_decide)
    have r16 := usize_wrote (o := 16) (v := .lit 0) hm r1 (by decide) (by heavy_decide)
    have i0 := usize_wrote (o := 0) (v := .lit 1) hm r2 (by decide) (by heavy_decide)
    have i8 := usize_wrote (o := 8) (v := .ptr 4 0) hm r2 (by decide) (by heavy_decide)
    have i16 := usize_wrote (o := 16) (v := .lit 0) hm r2 (by decide) (by heavy_decide)
    have i24 := usize_wrote (o := 24) (v := .lit 1) hm r2 (by decide) (by heavy_decide)
    have i64 := len_word hA hc hm (by decide) (by heavy_decide) hc64 h23
    rw [hp4] at r0 i8
    rw [off0] at r0 i0
    refine .done _ (.inl (leaf_ret hpre hS hA hc hs hk hsp hM hm hpc
      (lim := [(1, 16, 24), (1, 8, 16), (1, 0, 8), (2, 24, 32), (2, 16, 24), (2, 8, 16), (2, 0, 8)])
      (by heavy_decide) (by decide) r0 (by simpa [Sym.eval] using r8) (by rw [hi0]; simpa [Sym.eval] using r16)
      (by simpa [Sym.eval] using i0) i8 (by simpa [Sym.eval] using i16) (by rw [hi0]; simpa [Sym.eval] using i24)
      (by rw [show count n - (0 + 1) = count n - 0 - 1 by omega]; exact i64)))
  · -- no entry: the climb
    have hle : (stepAt n 0 0).len ≤ (stepAt n 0 0).idx := by
      have : (SBool.cmp .ult .W64 (.lit 0) (.un (.zext .W16) .W32 (.load 4 538 2))).eval
          (DyingNext.rt.envAt k g st.data) = false := hcd.1
      rw [hult] at this
      simp only [Sym.eval, BitVec.toNat_ofNat, decide_eq_false_iff_not] at this
      omega
    have hpos : 0 < pre.length := List.length_pos_of_ne_nil (hout hle)
    have hww : writesWithin wRt.S1 [(2, 0, 8)] = true := by heavy_decide
    have hM' := mem_leaf hpre hS hA hc hm hww (by decide) (by simp) hM
    have i0 := usize_wrote (o := 0) (v := .lit 1) hm r2 (by decide) (by heavy_decide)
    rw [off0] at i0
    have hB := next_std (B := cl) (P' := PCl rt σ0 m0 fr) (σ := [(21, .lit 0)]) (p := 5)
      (lim := [(2, 0, 8)]) hA hm hpc (by heavy_decide) rfl rfl (by heavy_decide)
      (fresh2_none (by decide))
      ⟨n, h, 0, pre, s, post, 0, ⟨hs, hk, hM', by simpa [Sym.eval] using i0, by rw [gOf_cut rfl]; exact h23⟩,
        hsp, hpos, by rw [gOf_cut rfl, h19, ha], by rw [gOf_some rfl]; rfl⟩
    refine .done _ (.inr ⟨11, _, hB, ?_⟩)
    rw [μ_cl, μ_rt]
    exact block_lt (by decide) (climb_lt _ (by decide))

end

end

end ProverAsm.Bus.X64.LayoutOf.DyingNext
