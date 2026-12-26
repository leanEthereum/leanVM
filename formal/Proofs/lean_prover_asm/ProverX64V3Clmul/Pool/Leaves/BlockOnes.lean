module

public import ProverX64V3Clmul.Pool.Leaves.BlockPad

/-!
# `build_leaves`' trampoline: a block's paddings, step by step

- `prod2_step`: after the products of sixteen, the fours' padding (`fillOnes` of the products of
  four from `live / 4` to `len / 4`), then `ones4`;
- `ones4_step`: the sixteens' padding, then `ones16`.

`Ok.bwordsOff`: a block cut's words miss a frame range they avoid by offset.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Sym.Lin ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Callees
open ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0
open ProverAsm.Model.Bus.Leaves (Levels Stages LeafBlock fillOnes)
open LeanVM.Parameters (E)

public section

section
variable [Host] {k : Nat} {x : Ctx}

/-- **A block cut's words miss a frame range** `[lo, hi)` that their frame offsets avoid. -/
theorem Ok.bwordsOff (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out H c P g st (rtRel x.σ0.own)) (hrs : c.rs = rsB) (hl : c.labels = labsAt) {ci j : Nat}
    (hC : BlockCtx x g ci j) {ws : List Write} {lo hi : Nat} (hlo : lo ≤ hi) (hhi : hi < fsz + 8)
    (hwd : ∀ w ∈ ws, w.off + w.n ≤ sizeAt c.toCut w.r ∧ (w.r = 0 → w.off + w.n ≤ lo ∨ hi ≤ w.off)) :
    ∀ w ∈ ws, ∀ i < w.n, ¬ InRange (off x.fb lo) (hi - lo)
      ((c.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) := by
  intro w hw i hiw hin
  obtain ⟨hsz, h0⟩ := hwd w hw
  obtain ⟨b, n, hb, hn⟩ := regions_of_sizeAt (g := g) (A := c.toCut) (j := w.r) (n := w.off + w.n) hsz (by omega)
  have hbase : (c.envAt k g st.data).base w.r = b := by
    show (((c.regions g)[w.r]?).map (·.1)).getD 0 = b
    rw [hb]; rfl
  rw [hbase] at hin
  have hfr := hx.frameIn (o := lo) (n := hi - lo) (by omega) hin
  rcases hx.blockIn hA hrs hl hC hb (i := w.off + i) (by omega) with ⟨hr0, rfl, hi'⟩ | ⟨rfl, hi'⟩ | hinp
  · have e := (hx.frameByte hi').1
    have := h0 hr0
    rw [e] at hfr
    omega
  · exact (hx.gotOff hi').1 hfr.1
  · exact (hx.inputOff hinp).2.1 hfr.1

/-- A byte of a frame range from `8`, below `fsz`: in a frame cut's dirty range. -/
theorem Ok.frameLim (hx : Ok x) {c : Cut2} {g : Nat → BitVec 64} {d : MachineData}
    (hc0 : c.rs[0]? = some (17, fsz + 8)) (hcd : c.dirty = [(0, 0, fsz)]) (h17 : g 17 = x.fb) {o n : Nat}
    (h : o + n ≤ fsz) {a : BitVec 64} (ha : InRange (off x.fb o) n a) : InLim (c.envAt k g d) c.dirty a := by
  obtain ⟨-, h1, h2⟩ := hx.frameIn (by omega) ha
  rw [hcd]
  exact ⟨(0, 0, fsz), List.mem_singleton_self _, x.fb, fsz + 8, by rw [regions_of hc0, h17], by
    simp only; omega, by simp only; omega⟩

/-- A frame range's byte: a step's write `[o, o + n)`, on the claim's stack. -/
theorem Ok.frameW (hx : Ok x) {o n : Nat} (h : o + n < fsz + 8) {a : BitVec 64}
    (ha : InRange (off x.fb o) n a) : StepW x o (o + n) a ∧ scratchRet x.m0 x.S a := by
  obtain ⟨hs, h1, h2⟩ := hx.frameIn h ha
  exact ⟨.inl ⟨h1, by omega⟩, hs⟩

omit [Host] in
theorem ones4_words : ∀ w ∈ ones4.words, w.off + w.n ≤ sizeAt ones4.toCut w.r ∧
    (w.r = 0 → w.off + w.n ≤ 3264 ∨ 15552 ≤ w.off) := by decide
omit [Host] in
theorem ones4_pure : ∀ w ∈ ones4.words, w ∈ pad4.words ∧ pureS w.v = true := by decide
omit [Host] in
theorem ones4_regs : ∀ p ∈ ones4.regs, pad4.S.reg p.1 = some p.2 ∧ p.1 ≠ .rax ∧ pureS p.2 = true := by
  decide
omit [Host] in
theorem ones4_labels : ∀ p ∈ ones4.labels, pad4.labels.lookup p.1 = some p.2 := by decide

theorem task_rows_lt (hx : Ok x) {t : Nat} (htl : t < x.y.tasks.length) :
    (task x.y t).2.2 - (task x.y t).2.1 < 2 ^ 64 := by
  have := (R.task hx.reads0 htl).2.2.1
  rw [← task_eq htl] at this
  omega

theorem z0_lt' (hx : Ok x) {t ci : Nat} (htl : t < x.y.tasks.length) (hci : ci < nchOf x.y t) :
    z0Of x.y t ci < 2 ^ 64 :=
  z0_lt (by have := (R.task hx.reads0 htl).2.2.1; rwa [← task_eq htl] at this) hci

/-- **After the products of sixteen**: the fours' padding, then `ones4`. -/
theorem prod2_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH prod2 (Pp2 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 fsz x.Out NoH ones4 (Po4 x) g' st' (rtRel x.σ0.own) ∧ KeepCtx g g') st := by
  obtain ⟨ci, j, ⟨hC, hrt, hdf, hlv, h1, h4, h16⟩, ⟨f40, f41, f44, f46⟩⟩ := hA.p
  have hr := hx.readsAt hA rfl rfl fun _ h ↦ h
  have h17 := g17_of hA
  have hC' := hC
  obtain ⟨-, ⟨ht1, ht2, -, -⟩, ⟨-, -, -, -, -, -, -, -, f29, hci⟩, -, ⟨hgrp, -, f33, f34⟩, ⟨hj, -, -, -⟩⟩ := hC
  set t := (g 22).toNat with ht
  have ht2' : t < x.stop := ht2
  have htl : t < x.y.tasks.length := by have := hx.stopLe; omega
  have hlen := lenOf_le x.y t
  have hlive : liveB x.y t ci j ≤ lenOf x.y t := liveB_le
  have hf : fsz = 64752 := rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wProd2 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no padding: `len / 4 = live / 4`
    have heq : lenOf x.y t / 4 = liveB x.y t ci j / 4 := by
      have h1' : SBool.eval (prod2.envAt k g st.data) _ = true := hc.1
      rw [eq4_eval f33 f44 hlen hlive] at h1'; simpa using h1'
    have hbp := hx.bpLow hA rfl hm low_wProd2_S0 ⟨hC', hrt, hdf, hlv, h1, h4, h16⟩
      (by rw [size_lvsB]; exact hlen) (by rw [size_p4B]; exact Nat.div_le_div_right hlen)
      (by rw [size_p16B]; exact Nat.div_le_div_right hlen)
    have hr1 := (hx.leaf hA (.inl rfl) rfl hm (writes_edge e_prod2_ones4)).2.2.2
    have e0 : gOf [] (prod2.envAt k g st.data) = g := funext fun _ ↦ gOf_var rfl
    have hf4 : f4B x.y t ci j = p4B x.y t ci j := fillOnes_nil (by omega)
    have hB := frameEdge (B := ones4) (σ := []) (p := 12) (P' := Po4 x) hA rfl
      (fun q hq ↦ by simp only [prod2, bcut, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩) hm hpc
      e_prod2_ones4 rfl rfl (fresh2_none (by decide)) (by rw [e0]; exact blockAl_ok rfl hC' hr1)
      (fun q hq ↦ absurd hq List.not_mem_nil) (by rw [e0]; exact ⟨ci, j, by rw [hf4]; exact hbp, f40, f41, f44, f46⟩)
    rw [e0] at hB
    exact .done _ ⟨g, hB, fun _ _ ↦ rfl⟩
  · -- the padding
    have hne : lenOf x.y t / 4 ≠ liveB x.y t ci j / 4 := by
      have h1' : SBool.eval (prod2.envAt k g st.data) _ = false := hc.1
      rw [eq4_eval f33 f44 hlen hlive] at h1'; simpa using h1'
    have hlt : liveB x.y t ci j / 4 < lenOf x.y t / 4 := by
      have := Nat.div_le_div_right (c := 4) hlive; omega
    let env := prod2.envAt k g st.data
    let σ : List (Nat × Sym) := σOf wProd2.S1 [(.rax, 48)]
    have hz := z0_lt' hx htl hci
    have e48 : gOf σ env 48 = BitVec.ofNat 64 (24 * (liveB x.y t ci j / 4)) := by
      rw [gOf_some (e := pad4S) (by simp [σ, σOf, pad_starts.1])]
      refine pad4S_eval (V := liveB x.y t ci j) ?_ (by omega)
      rw [live2_eval f46 f29 f34 (blkOf_rows hx hgrp hj) hz (task_rows_lt hx htl)]
      rfl
    have hkeep : KeepCtx g (gOf σ env) := keep_gOf (env := env) (by simp [σ, σOf])
    have hbp := hx.bpLow hA rfl hm low_wProd2_S1 ⟨hC', hrt, hdf, hlv, h1, h4, h16⟩
      (by rw [size_lvsB]; exact hlen) (by rw [size_p4B]; exact Nat.div_le_div_right hlen)
      (by rw [size_p16B]; exact Nat.div_le_div_right hlen)
    have hr1 := (hx.leaf hA (.inl rfl) rfl hm (writes_edge e_prod2_pad4)).2.2.2
    have hC2 : BlockCtx x (gOf σ env) ci j := hC'.congr hkeep
    have h22 : tk (gOf σ env) = t := by simp only [tk, hkeep 22 (by decide)]; rfl
    have hA' := frameEdge (B := pad4) (σ := σ) (p := 12) (P' := Pp2 x) hA rfl
      (fun q hq ↦ by simp only [prod2, bcut, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩) hm hpc
      e_prod2_pad4 rfl rfl (fresh2_none (by decide)) (blockAl_ok rfl hC2 hr1)
      (fun q hq ↦ absurd hq List.not_mem_nil) (by
        show Pp2 x _ _
        unfold Pp2
        rw [h22]
        obtain ⟨-, hbp2⟩ := hbp
        exact ⟨ci, j, ⟨hC2, hbp2⟩, (gOf_var rfl).trans f40, (gOf_var rfl).trans f41, (gOf_var rfl).trans f44,
          (gOf_var rfl).trans f46⟩)
    set g' := gOf σ env with hg'
    obtain ⟨-, hrt1, hdf1, hlv1, h1', h4', h16'⟩ := hbp
    have h17' : g' 17 = x.fb := (hkeep 17 (by decide)).trans h17
    have h33' : g' 33 = BitVec.ofNat 64 (lenOf x.y t) := (hkeep 33 (by decide)).trans f33
    have hin1 := hx.inputsAt hA' rfl rfl fun _ h ↦ h
    have hr1' : x.y.ReadsAt st1.data.dmem := hx.reads hin1
    refine (hx.padRun hp pad4_ok pad4_walk hA' rfl rfl (so := 3264) (o := 24 * (liveB x.y t ci j / 4))
      (E := 24 * (lenOf x.y t / 4)) rfl ?_ ?_ ?_ (by omega) (by omega) (by omega) hr1' hA'.kept
      fun st2 hpc2 hbytes hso hk hkr hdf2 ↦ ?_).mono fun st2 h ↦ ⟨g', h, hkeep⟩
    · rw [hA'.m.regs .rsp (.ptr 0 8) rfl]
      show (pad4.envAt k g' st1.data).base 0 + BitVec.ofInt 64 8 = _
      rw [base_of (c := pad4) (j := 17) (n := fsz + 8) rfl, h17']; rfl
    · rw [hA'.m.regs .rax (.var 48) rfl]; exact e48
    · show st1.data.regs.get64 .rdx = _
      rw [hA'.m.regs .rdx (m24 len4S) rfl]; exact m24len4_eval h33' hlen
    · have hE : 3264 + 24 * (liveB x.y t ci j / 4) + (24 * (lenOf x.y t / 4) - 24 * (liveB x.y t ci j / 4)) <
          fsz + 8 := by omega
      have hW : SameOutside st1.data.dmem st2.data.dmem
          (StepW x (3264 + 24 * (liveB x.y t ci j / 4)) (3264 + 24 * (liveB x.y t ci j / 4) +
            (24 * (lenOf x.y t / 4) - 24 * (liveB x.y t ci j / 4)))) :=
        hso.mono fun a h ↦ (hx.frameW hE h).1
      have hS : SameOutside st1.data.dmem st2.data.dmem (scratchRet x.m0 x.S) :=
        hso.mono fun a h ↦ (hx.frameW hE h).2
      have hin2 : ∀ p, x.y.inputs p → st2.data.dmem.get? p = x.m0.dmem.get? p := fun p hp ↦
        (hS p fun h ↦ (hx.inputOff hp).2.1 h).trans (hin1 p hp)
      have hwR := hx.bwordsOff hA' rfl rfl hC2 (ws := ones4.words) (lo := 3264 + 24 * (liveB x.y t ci j / 4))
        (hi := 3264 + 24 * (lenOf x.y t / 4)) (by omega) (by omega) fun w hw ↦ by
          obtain ⟨a1, a2⟩ := ones4_words w hw
          exact ⟨a1, fun h ↦ (a2 h).imp (fun h ↦ by omega) (fun h ↦ by omega)⟩
      refine At2.stayK hA' rfl rfl rfl rfl ones4_labels rfl ones4_pure ones4_regs hpc2 hk hso
        (fun a h ↦ .inl (hx.frameLim rfl rfl h17' (by omega) h))
        (fun w hw i hi ↦ by
          have := hwR w hw i hi
          rwa [show 3264 + 24 * (lenOf x.y t / 4) - (3264 + 24 * (liveB x.y t ci j / 4)) =
            24 * (lenOf x.y t / 4) - 24 * (liveB x.y t ci j / 4) by omega] at this)
        hkr (blockAl_ok rfl hC2 (hx.reads hin2)) (fun q hq ↦ absurd hq List.not_mem_nil) ?_
      show Po4 x g' st2.data
      unfold Po4
      rw [h22]
      refine ⟨ci, j, ⟨hC2, (hx.stackKeep hS hk hrt1).1, hdf2.trans hdf1, hx.lvAt_stepW (by omega) hlv1 hW,
        hx.slots_stepW (o := 15552) h1' hW (by right; omega) (by rw [size_lvsB]; omega), ?_,
        hx.slots_stepW (o := 192) h16' hW (by left; rw [size_p16B]; omega) (by rw [size_p16B]; omega)⟩,
        (gOf_var rfl).trans f40, (gOf_var rfl).trans f41, (gOf_var rfl).trans f44, (gOf_var rfl).trans f46⟩
      have e1 : 24 * (lenOf x.y t / 4 - liveB x.y t ci j / 4) =
          24 * (lenOf x.y t / 4) - 24 * (liveB x.y t ci j / 4) := by omega
      refine slotsAt_ones h4' (by rw [size_p4B]) (by omega) hk (fun i hi ↦ ?_) ?_
      · rw [stage4, off_off]; exact hbytes i (by omega)
      · rw [stage4, off_off, e1]; exact hso

omit [Host] in
theorem ones16_words : ∀ w ∈ ones16.words, w.off + w.n ≤ sizeAt ones16.toCut w.r ∧
    (w.r = 0 → w.off + w.n ≤ 192 ∨ 3264 ≤ w.off) := by decide
omit [Host] in
theorem ones16_pure : ∀ w ∈ ones16.words, w ∈ pad16.words ∧ pureS w.v = true := by decide
omit [Host] in
theorem ones16_regs : ∀ p ∈ ones16.regs, pad16.S.reg p.1 = some p.2 ∧ p.1 ≠ .rax ∧ pureS p.2 = true := by
  decide
omit [Host] in
theorem ones16_labels : ∀ p ∈ ones16.labels, pad16.labels.lookup p.1 = some p.2 := by decide

/-- **After the fours' padding**: the sixteens' padding, then `ones16`. -/
theorem ones16_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH ones4 (Po4 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 fsz x.Out NoH ones16 (Po16 x) g' st' (rtRel x.σ0.own) ∧ KeepCtx g g') st := by
  obtain ⟨ci, j, ⟨hC, hrt, hdf, hlv, h1, h4, h16⟩, ⟨f40, f41, f44, f46⟩⟩ := hA.p
  have hr := hx.readsAt hA rfl rfl fun _ h ↦ h
  have h17 := g17_of hA
  have hC' := hC
  obtain ⟨-, ⟨ht1, ht2, -, -⟩, ⟨-, -, -, -, -, -, -, -, f29, hci⟩, -, ⟨hgrp, -, f33, f34⟩, ⟨hj, -, -, -⟩⟩ := hC
  set t := (g 22).toNat with ht
  have ht2' : t < x.stop := ht2
  have htl : t < x.y.tasks.length := by have := hx.stopLe; omega
  have hlen := lenOf_le x.y t
  have hlive : liveB x.y t ci j ≤ lenOf x.y t := liveB_le
  have hf : fsz = 64752 := rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wOnes4 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no padding: `len / 4 = live / 4`
    have heq : lenOf x.y t / 16 = liveB x.y t ci j / 16 := by
      have h1' : SBool.eval (ones4.envAt k g st.data) _ = true := hc.1
      rw [eq16_eval f33 f44 hlen hlive] at h1'; simpa using h1'
    have hbp := hx.bpLow hA rfl hm low_wOnes4_S0 ⟨hC', hrt, hdf, hlv, h1, h4, h16⟩
      (by rw [size_lvsB]; exact hlen) (by rw [size_f4B]; exact Nat.div_le_div_right hlen)
      (by rw [size_p16B]; exact Nat.div_le_div_right hlen)
    have hr1 := (hx.leaf hA (.inl rfl) rfl hm (writes_edge e_ones4_ones16)).2.2.2
    have e0 : gOf [] (ones4.envAt k g st.data) = g := funext fun _ ↦ gOf_var rfl
    have hf16 : f16B x.y t ci j = p16B x.y t ci j := fillOnes_nil (by omega)
    have hB := frameEdge (B := ones16) (σ := []) (p := 12) (P' := Po16 x) hA rfl
      (fun q hq ↦ by simp only [ones4, bcut, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩) hm hpc
      e_ones4_ones16 rfl rfl (fresh2_none (by decide)) (by rw [e0]; exact blockAl_ok rfl hC' hr1)
      (fun q hq ↦ absurd hq List.not_mem_nil) (by rw [e0]; exact ⟨ci, j, by rw [hf16]; exact hbp, f40, f41, f44, f46⟩)
    rw [e0] at hB
    exact .done _ ⟨g, hB, fun _ _ ↦ rfl⟩
  · -- the padding
    have hne : lenOf x.y t / 16 ≠ liveB x.y t ci j / 16 := by
      have h1' : SBool.eval (ones4.envAt k g st.data) _ = false := hc.1
      rw [eq16_eval f33 f44 hlen hlive] at h1'; simpa using h1'
    have hlt : liveB x.y t ci j / 16 < lenOf x.y t / 16 := by
      have := Nat.div_le_div_right (c := 16) hlive; omega
    let env := ones4.envAt k g st.data
    let σ : List (Nat × Sym) := σOf wOnes4.S1 [(.rax, 49)]
    have hz := z0_lt' hx htl hci
    have e49 : gOf σ env 49 = BitVec.ofNat 64 (24 * (liveB x.y t ci j / 16)) := by
      rw [gOf_some (e := pad16S) (by simp [σ, σOf, pad_starts.2])]
      refine pad16S_eval (V := liveB x.y t ci j) ?_ (by omega)
      rw [live2_eval f46 f29 f34 (blkOf_rows hx hgrp hj) hz (task_rows_lt hx htl)]
      rfl
    have hkeep : KeepCtx g (gOf σ env) := keep_gOf (env := env) (by simp [σ, σOf])
    have hbp := hx.bpLow hA rfl hm low_wOnes4_S1 ⟨hC', hrt, hdf, hlv, h1, h4, h16⟩
      (by rw [size_lvsB]; exact hlen) (by rw [size_f4B]; exact Nat.div_le_div_right hlen)
      (by rw [size_p16B]; exact Nat.div_le_div_right hlen)
    have hr1 := (hx.leaf hA (.inl rfl) rfl hm (writes_edge e_ones4_pad16)).2.2.2
    have hC2 : BlockCtx x (gOf σ env) ci j := hC'.congr hkeep
    have h22 : tk (gOf σ env) = t := by simp only [tk, hkeep 22 (by decide)]; rfl
    have hA' := frameEdge (B := pad16) (σ := σ) (p := 12) (P' := Po4 x) hA rfl
      (fun q hq ↦ by simp only [ones4, bcut, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩) hm hpc
      e_ones4_pad16 rfl rfl (fresh2_none (by decide)) (blockAl_ok rfl hC2 hr1)
      (fun q hq ↦ absurd hq List.not_mem_nil) (by
        show Po4 x _ _
        unfold Po4
        rw [h22]
        obtain ⟨-, hbp2⟩ := hbp
        exact ⟨ci, j, ⟨hC2, hbp2⟩, (gOf_var rfl).trans f40, (gOf_var rfl).trans f41, (gOf_var rfl).trans f44,
          (gOf_var rfl).trans f46⟩)
    set g' := gOf σ env with hg'
    obtain ⟨-, hrt1, hdf1, hlv1, h1', h4', h16'⟩ := hbp
    have h17' : g' 17 = x.fb := (hkeep 17 (by decide)).trans h17
    have h33' : g' 33 = BitVec.ofNat 64 (lenOf x.y t) := (hkeep 33 (by decide)).trans f33
    have hin1 := hx.inputsAt hA' rfl rfl fun _ h ↦ h
    have hr1' : x.y.ReadsAt st1.data.dmem := hx.reads hin1
    refine (hx.padRun hp pad16_ok pad16_walk hA' rfl rfl (so := 192) (o := 24 * (liveB x.y t ci j / 16))
      (E := 24 * (lenOf x.y t / 16)) rfl ?_ ?_ ?_ (by omega) (by omega) (by omega) hr1' hA'.kept
      fun st2 hpc2 hbytes hso hk hkr hdf2 ↦ ?_).mono fun st2 h ↦ ⟨g', h, hkeep⟩
    · rw [hA'.m.regs .rsp (.ptr 0 8) rfl]
      show (pad16.envAt k g' st1.data).base 0 + BitVec.ofInt 64 8 = _
      rw [base_of (c := pad16) (j := 17) (n := fsz + 8) rfl, h17']; rfl
    · rw [hA'.m.regs .rax (.var 49) rfl]; exact e49
    · show st1.data.regs.get64 .rsi = _
      rw [hA'.m.regs .rsi (m24w len16S) rfl]; exact m24wlen16_eval h33' hlen
    · have hE : 192 + 24 * (liveB x.y t ci j / 16) + (24 * (lenOf x.y t / 16) - 24 * (liveB x.y t ci j / 16)) <
          fsz + 8 := by omega
      have hW : SameOutside st1.data.dmem st2.data.dmem
          (StepW x (192 + 24 * (liveB x.y t ci j / 16)) (192 + 24 * (liveB x.y t ci j / 16) +
            (24 * (lenOf x.y t / 16) - 24 * (liveB x.y t ci j / 16)))) :=
        hso.mono fun a h ↦ (hx.frameW hE h).1
      have hS : SameOutside st1.data.dmem st2.data.dmem (scratchRet x.m0 x.S) :=
        hso.mono fun a h ↦ (hx.frameW hE h).2
      have hin2 : ∀ p, x.y.inputs p → st2.data.dmem.get? p = x.m0.dmem.get? p := fun p hp ↦
        (hS p fun h ↦ (hx.inputOff hp).2.1 h).trans (hin1 p hp)
      have hwR := hx.bwordsOff hA' rfl rfl hC2 (ws := ones16.words) (lo := 192 + 24 * (liveB x.y t ci j / 16))
        (hi := 192 + 24 * (lenOf x.y t / 16)) (by omega) (by omega) fun w hw ↦ by
          obtain ⟨a1, a2⟩ := ones16_words w hw
          exact ⟨a1, fun h ↦ (a2 h).imp (fun h ↦ by omega) (fun h ↦ by omega)⟩
      refine At2.stayK hA' rfl rfl rfl rfl ones16_labels rfl ones16_pure ones16_regs hpc2 hk hso
        (fun a h ↦ .inl (hx.frameLim rfl rfl h17' (by omega) h))
        (fun w hw i hi ↦ by
          have := hwR w hw i hi
          rwa [show 192 + 24 * (lenOf x.y t / 16) - (192 + 24 * (liveB x.y t ci j / 16)) =
            24 * (lenOf x.y t / 16) - 24 * (liveB x.y t ci j / 16) by omega] at this)
        hkr (blockAl_ok rfl hC2 (hx.reads hin2)) (fun q hq ↦ absurd hq List.not_mem_nil) ?_
      show Po16 x g' st2.data
      unfold Po16
      rw [h22]
      refine ⟨ci, j, ⟨hC2, (hx.stackKeep hS hk hrt1).1, hdf2.trans hdf1, hx.lvAt_stepW (by omega) hlv1 hW,
        hx.slots_stepW (o := 15552) h1' hW (by right; omega) (by rw [size_lvsB]; omega),
        hx.slots_stepW (o := 3264) h4' hW (by right; omega) (by rw [size_f4B]; omega), ?_⟩,
        (gOf_var rfl).trans f40, (gOf_var rfl).trans f41, (gOf_var rfl).trans f44, (gOf_var rfl).trans f46⟩
      have e1 : 24 * (lenOf x.y t / 16 - liveB x.y t ci j / 16) =
          24 * (lenOf x.y t / 16) - 24 * (liveB x.y t ci j / 16) := by omega
      refine slotsAt_ones h16' (by rw [size_p16B]) (by omega) hk (fun i hi ↦ ?_) ?_
      · rw [stage16, off_off]; exact hbytes i (by omega)
      · rw [stage16, off_off, e1]; exact hso

end

end

end ProverX64V3Clmul.Pool.Leaves
