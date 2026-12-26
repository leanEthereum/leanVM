module

public import ProverX64V3Clmul.Pool.Leaves.Tasks

/-!
# `build_leaves`' trampoline: a task's chunks

- `chunk_step`: from a chunk's head, its group's entry (`Pg`: `len`, the task's rows), or a panic
  (the group past the groups' `Vec`);
- `grp_step`: from the group's entry, its first block (`Pb`), or, the group empty, the next chunk
  or the task's end;
- `chunkEnd_tend`, `chunkEnd_chunk`: at the end of a chunk, the task's end (the output the task's)
  or the next chunk.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Sym.Lin ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0
open ProverAsm.Model.Bus.Leaves (Levels Stages LeafBlock)

public section

theorem grpOf_eq {y : LeavesJob} {t : Nat} (h : (task y t).1 < y.groups.length) :
    grpOf y t = y.groups[(task y t).1] := by
  simp [grpOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- After a task's last chunk, the output is the task's. -/
theorem lvAt_last {y : LeavesJob} {t : Nat} {d0 d : DataMem} (h : LvAt y d0 (stC y t (nchOf y t)).1 d) :
    ∀ p, y.Out p → d.get? p = (leavesTask y t d0).get? p := by
  intro p hp
  rw [h p hp, leavesTask_eq, taskLv_eq]

section
variable [Host] {k : Nat} {x : Ctx}

omit [Host] in
theorem ro_grp : ∀ r < grp.rs.length, r ∉ grp.ro → r = 0 := by decide
omit [Host] in
theorem ro_block : ∀ r < block.rs.length, r ∉ block.ro → r = 0 := by decide

/-- **A chunk's head**: the group's entry, or a panic. -/
theorem chunk_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH chunk (Pc x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 fsz x.Out NoH grp (Pg x) g' st' (rtRel x.σ0.own) ∧
      g' 22 = g 22 ∧ g' 28 = g 28) ∨ AtStop st') st := by
  obtain ⟨⟨f20, f21, f81⟩, ci, ⟨ht1, ht2, f22, f23⟩, ⟨f24, f25, f82, f26, f83, f27, f86, f28, f29, hci⟩,
    hne, hrt, hst, hdf⟩ := hA.p
  set t := (g 22).toNat with ht
  have hr := hx.readsAt hA rfl rfl fun _ h ↦ h
  have htl : t < x.y.tasks.length := by have := hx.stopLe; omega
  have hT := R.task hr htl
  rw [← task_eq htl] at hT
  let env := chunk.envAt k g st.data
  have b6 : env.base 6 = off x.y.tp (24 * t) := (base_of rfl).trans f23
  have b7 : env.base 7 = off x.y.gv 8 := (base_of rfl).trans f82
  have hlo : (Sym.load 6 8 8).eval env = BitVec.ofNat 64 (task x.y t).2.1 :=
    load_usize (by rw [b6]; show UsizeAt _ (off (off _ _) 8) _; rw [off_off]; exact hT.2.1)
  have hhi : (Sym.load 6 16 8).eval env = BitVec.ofNat 64 (task x.y t).2.2 :=
    load_usize (by rw [b6]; show UsizeAt _ (off (off _ _) 16) _; rw [off_off]; exact hT.2.2)
  have hgp : (Sym.load 7 0 8).eval env = x.y.gp := by
    rw [load_usize (by rw [b7, BitVec.add_zero]; exact R.gp hr), ofNat_toNat']
  have hglen : (Sym.load 7 8 8).eval env = BitVec.ofNat 64 x.y.groups.length :=
    load_usize (by rw [b7]; show UsizeAt _ (off (off _ _) 8) _; rw [off_off]; exact R.glen hr)
  have hlt1 := hT.2.1.1
  have hlt2 := hT.2.2.1
  have hgl := (R.glen hr).1
  have hg1 := hT.1.1
  have hrows : (Sym.eval env rowsE) = BitVec.ofNat 64 ((task x.y t).2.2 - (task x.y t).2.1) := by
    show (if CmpOp.apply .ult .W64 _ _ then BitVec.ofNat 64 0 else BinOp.apply .sub .W64 _ _) = _
    rw [hhi, hlo]; exact rows_eval hlt1 hlt2
  have hlen : (Sym.eval env lenE) = BitVec.ofNat 64 (lenOf x.y t) := by
    show (if CmpOp.apply .ult .W64 (Sym.eval env rowsE) (BitVec.ofNat 64 2048) then Sym.eval env rowsE
      else BitVec.ofNat 64 2048) = _
    rw [hrows]; exact len_eval (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wChunk ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the group past the groups' `Vec`: a panic
    exact (hx.stopLeaf hp hA rfl hm (by
      have := stops_rsp; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1.1.1.1.1.1.2)
      (by decide) hpc).mono fun _ h ↦ .inr h
  · have hgrp : (task x.y t).1 < x.y.groups.length := by
      have h1 : SBool.eval env _ = false := hc.1
      change (!CmpOp.apply .ult .W64 (g 24) ((Sym.load 7 8 8).eval env)) = false at h1
      rw [hglen, f24, ult_ofNat' hg1 hgl] at h1
      simpa using h1
    obtain ⟨hk, -⟩ := (hx.lowWrites hA rfl hm low_wChunk_S0).symm
    obtain ⟨hrt', hst'⟩ := hx.lowKeep hA rfl hm low_wChunk_S0 hrt hst
    have hk0 : KeptRel (rtRel x.σ0.own) x.m0.dmem st'.data.dmem := hA.kept.trans hk
    have hr' := (hx.leaf hA (.inl rfl) rfl hm (writes_edge e_chunk_grp)).2.2.2
    have nwGp := R.nwGp hr
    unfold NoWrap at nwGp
    have hge : (geS (.var 24)).eval env = off x.y.gp (24 * (task x.y t).1) := by
      show BinOp.apply .add .W64 ((Sym.load 7 0 8).eval env) _ = _
      rw [hgp]
      show BinOp.apply .add .W64 x.y.gp (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 24)
        (BinOp.apply .mul .W64 (g 24) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      rw [f24, m24_eval]; rfl
    have e30 : gOf σG env 30 = off x.y.gp (24 * (task x.y t).1 + 8) := by
      rw [gOf_some rfl]
      show BinOp.apply .add .W64 ((geS (.var 24)).eval env) (BitVec.ofNat 64 8) = _
      rw [hge, add_apply]; exact off_off _ _ _
    have e33 : gOf σG env 33 = BitVec.ofNat 64 (lenOf x.y t) := (gOf_some rfl).trans hlen
    have e34 : gOf σG env 34 = BitVec.ofNat 64 ((task x.y t).2.2 - (task x.y t).2.1) :=
      (gOf_some rfl).trans hrows
    have ov : ∀ j, j ∉ [30, 33, 34] → gOf σG env j = g j := fun j hj ↦
      gOf_var (lookup_none_of (by rw [show σG.map Prod.fst = [30, 33, 34] from rfl]; exact hj))
    have o22 : gOf σG env 22 = g 22 := ov 22 (by decide)
    refine .done _ (.inl ⟨gOf σG env, frameEdge (B := grp) (σ := σG) (p := 10) (P' := Pg x) hA rfl
      (fun q hq ↦ by simp only [chunk, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩) hm hpc
      e_chunk_grp rfl rfl ?_ ?_ (fun q hq ↦ by cases hq) ?_, o22, ov 28 (by decide)⟩)
    · refine fresh_in hx hk0 ro_grp rfl rfl ((ov 17 (by decide)).trans (g17_of hA)) (by decide) fun r hr10 b n hb ↦ ?_
      have hr10' : r = 10 := by have := regions_lt (B := grp.toCut) hb; have : grp.rs.length = 11 := rfl; omega
      subst hr10'
      rw [Cut.regions_get] at hb
      simp only [show grp.rs[10]? = some (30, 16) from rfl, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [e30]
      exact ⟨by decide, by unfold NoWrap; rw [toNat_off (by omega)]; omega, hx.rgGrp hgrp⟩
    · intro q hq
      simp only [grp, grpAl, chunkAl, taskAl, claimAl, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact al_self rfl
      · exact al_m8 (j := 21) (a := x.y.tv) rfl ((ov 21 (by decide)).trans f21) ((ov 81 (by decide)).trans f81)
      · rw [base_of rfl, ofInt_zero, BitVec.add_zero, (ov 23 (by decide)).trans f23]
        exact eval_entry (by rw [base_of rfl, (ov 81 (by decide)).trans f81, BitVec.add_zero]; exact R.tp hr')
          ((ov 22 (by decide)).trans f22)
      · rw [base_of rfl, ofInt_zero, BitVec.add_zero, (ov 23 (by decide)).trans f23]; exact (ov 86 (by decide)).trans f86
      · exact al_m8 (j := 25) (a := x.y.gv) rfl ((ov 25 (by decide)).trans f25) ((ov 82 (by decide)).trans f82)
      · exact al_m8 (j := 26) (a := x.y.cv) rfl ((ov 26 (by decide)).trans f26) ((ov 83 (by decide)).trans f83)
      · exact al_self rfl
      · rw [base_of rfl, e30]
        show BinOp.apply .add .W64 ((Sym.load 7 0 8).eval _) _ = _
        rw [load_usize (by rw [base_of rfl, (ov 82 (by decide)).trans f82, BitVec.add_zero]; exact R.gp hr'), ofNat_toNat']
        show BinOp.apply .add .W64 x.y.gp (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (gOf σG env 24)
          (BinOp.apply .mul .W64 (gOf σG env 24) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
        rw [(ov 24 (by decide)).trans f24, m24_eval, off_m8]; rfl
    · show Pg x (gOf σG env) st'.data
      unfold Pg
      rw [o22]
      exact ⟨⟨(ov 20 (by decide)).trans f20, (ov 21 (by decide)).trans f21, (ov 81 (by decide)).trans f81⟩, ci, ⟨ht1, ht2, (ov 22 (by decide)).trans f22,
        (ov 23 (by decide)).trans f23⟩, ⟨(ov 24 (by decide)).trans f24, (ov 25 (by decide)).trans f25, (ov 82 (by decide)).trans f82, (ov 26 (by decide)).trans f26,
        (ov 83 (by decide)).trans f83, (ov 27 (by decide)).trans f27, (ov 86 (by decide)).trans f86, (ov 28 (by decide)).trans f28, (ov 29 (by decide)).trans f29, hci⟩,
        hne, ⟨hgrp, e30, e33, e34⟩, hrt', hst', hm.df.trans hdf⟩

/-- The ghosts and memory at the end of chunk `ci` of task `t`, before the chunk's loop test. -/
structure ChunkEnd (x : Ctx) (g : Nat → BitVec 64) (ci : Nat) (d : MachineData) : Prop where
  base : BaseG x g
  tk : TaskG x (g 22).toNat g
  ck : ChunkG x (g 22).toNat ci g
  rows : (task x.y (g 22).toNat).2.1 < (task x.y (g 22).toNat).2.2
  rt : Rt x d
  st : StAt x (g 22).toNat (stC x.y (g 22).toNat (ci + 1)) d
  df : d.df = false

omit [Host] in
theorem chunkTest_eval [Kraken.Labels] {x : Ctx} {g : Nat → BitVec 64} {ci : Nat} {env : Env}
    (hv : env.vars = g) (hc : ChunkG x (g 22).toNat ci g) (hlt : nchOf x.y (g 22).toNat < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 28) (.lit 1)) (.lit 0)).eval env =
      decide (ci + 1 = nchOf x.y (g 22).toNat) := by
  obtain ⟨-, -, -, -, -, -, -, f28, -, hci⟩ := hc
  show CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (env.vars 28) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
  rw [hv, f28, sub_ofNat (by omega) (by omega), eq_ofNat' (by omega) (by decide)]
  by_cases h : ci + 1 = nchOf x.y (g 22).toNat
  · simp [h]; omega
  · simp [h]; omega

omit [Host] in
/-- A task's chunk count is below `2 ^ 64`. -/
theorem nch_lt [Kraken.Labels] {x : Ctx} (hx : Ok x) {t : Nat} (ht : t < x.y.tasks.length) :
    nchOf x.y t < 2 ^ 64 := by
  have hT := (R.task hx.reads0 ht).2.2.1
  rw [← task_eq ht] at hT
  show ((task x.y t).2.2 - (task x.y t).2.1 + 2048 - 1) / 2048 < 2 ^ 64
  omega

omit [Host] in
/-- A chunk's first row, the chunk inside the task, is below `2 ^ 64`. -/
theorem z0_lt {y : LeavesJob} {t ci : Nat} (h : (task y t).2.2 < 2 ^ 64) (hc : ci < nchOf y t) :
    z0Of y t ci < 2 ^ 64 := by
  unfold z0Of
  unfold nchOf at hc
  generalize (task y t).2.1 = a at *
  generalize (task y t).2.2 = b at *
  have : ProverAsm.Model.Bus.Leaves.chunk = 2048 := rfl
  rw [this] at hc ⊢
  omega

omit [Host] in
theorem ro_chunk' : ∀ r < chunk.rs.length, r ∉ chunk.ro → r = 0 := by decide

omit [Host] in
/-- **The chunks left drop** at the edge to the next chunk. -/
theorem chunk28_lt [Kraken.Labels] {env : Env} {n : Nat} (h28 : env.vars 28 = BitVec.ofNat 64 n)
    (hn : 1 < n) (hl : n < 2 ^ 64) : (gOf σN env 28).toNat < (env.vars 28).toNat := by
  rw [gOf_some rfl]
  show (BinOp.apply .sub .W64 (env.vars 28) (BitVec.ofNat 64 1)).toNat < _
  rw [h28, sub_ofNat (by omega) hl, toNat_ofNat_lt (by omega), toNat_ofNat_lt hl]
  omega

/-- **A chunk's end, the task's last**: the task's end. -/
theorem chunkEnd_tend {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {ci : Nat} (hA : At2 k x.m0 fsz x.Out NoH A P g st (rtRel x.σ0.own))
      (hA0 : A.rs[0]? = some (17, fsz + 8))
    (hAd : A.dirty = [(0, 0, fsz)]) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + tend.i)) (hok : edgeOk2 [] A tend 6 S limF = true)
    (hE : ChunkEnd x g ci st'.data)
    (hlast : ci + 1 = nchOf x.y (g 22).toNat) :
    At2 k x.m0 fsz x.Out NoH tend (Pt x) g st' (rtRel x.σ0.own) := by
  obtain ⟨⟨f20, f21, f81⟩, ⟨ht1, ht2, -, -⟩, -, -, hrt, hst, hdf⟩ := hE
  have e0 : gOf [] (A.envAt k g st.data) = g := funext fun _ ↦ gOf_var rfl
  have hB := frameEdge (B := tend) (σ := []) (p := 6) (P' := Pt x) hA hA0 (fun q hq ↦ by
      rw [hAd, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩) hm hpc
    hok rfl rfl (fresh2_none (B := tend) (p := 6) (by decide)) (by
      rw [e0]
      intro q hq
      simp only [tend, claimAl, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact al_self rfl
      · exact al_m8 (j := 21) (a := x.y.tv) rfl f21 f81) (fun q hq ↦ by cases hq) (by
      rw [e0]
      refine ⟨⟨f20, f21, f81⟩, ht1, ht2, hrt, fun p hp ↦ ?_, hdf⟩
      rw [bef_succ ht1, lvAt_last (hlast ▸ hst.1) p hp])
  rwa [e0] at hB

/-- **A chunk's end, not the task's last**: the next chunk. -/
theorem chunkEnd_chunk (hx : Ok x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {ci : Nat} (hA : At2 k x.m0 fsz x.Out NoH A P g st (rtRel x.σ0.own))
    (hA0 : A.rs[0]? = some (17, fsz + 8)) (hAd : A.dirty = [(0, 0, fsz)]) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + chunk.i))
    (hok : edgeOk2 σN A chunk 10 S limF = true) (hE : ChunkEnd x g ci st'.data)
    (hr' : x.y.ReadsAt st'.data.dmem) (hnext : ci + 1 < nchOf x.y (g 22).toNat) :
    At2 k x.m0 fsz x.Out NoH chunk (Pc x) (gOf σN (A.envAt k g st.data)) st' (rtRel x.σ0.own) := by
  obtain ⟨⟨f20, f21, f81⟩, ⟨ht1, ht2, f22, f23⟩, ⟨f24, f25, f82, f26, f83, f27, f86, f28, f29, hci⟩,
    hne, hrt, hst, hdf⟩ := hE
  let env := A.envAt k g st.data
  have ov : ∀ j, j ∉ [28, 29] → gOf σN env j = g j := fun j hj ↦
    gOf_var (lookup_none_of (by rw [show σN.map Prod.fst = [28, 29] from rfl]; exact hj))
  have ht := (g 22).toNat
  have htl : (g 22).toNat < x.y.tasks.length := by have := hx.stopLe; omega
  have hnl := nch_lt hx htl
  have hz : z0Of x.y (g 22).toNat (ci + 1) < 2 ^ 64 :=
    z0_lt (by have := (R.task hx.reads0 htl).2.2.1; rwa [← task_eq htl] at this) hnext
  have e28 : gOf σN env 28 = BitVec.ofNat 64 (nchOf x.y (g 22).toNat - (ci + 1)) := by
    rw [gOf_some rfl]
    show BinOp.apply .sub .W64 (g 28) (BitVec.ofNat 64 1) = _
    rw [f28, sub_ofNat (by omega) (by omega)]
    congr 1
  have e29 : gOf σN env 29 = BitVec.ofNat 64 (z0Of x.y (g 22).toNat (ci + 1)) := by
    rw [gOf_some rfl]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 2048) (g 29) = _
    rw [f29, add_ofNat]
    congr 1
    simp only [z0Of]
    show 2048 + ((task x.y (g 22).toNat).2.1 + 2048 * ci) = (task x.y (g 22).toNat).2.1 + 2048 * (ci + 1)
    omega
  have o22 : gOf σN env 22 = g 22 := ov 22 (by decide)
  have hB := frameEdge (B := chunk) (σ := σN) (p := 10) (P' := Pc x) hA hA0 (fun q hq ↦ by
      rw [hAd, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩) hm hpc
    hok rfl rfl (fresh2_none (B := chunk) (p := 10) (by decide)) ?_ (fun q hq ↦ by cases hq) ?_
  · exact hB
  · intro q hq
    simp only [chunk, chunkAl, taskAl, claimAl, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact al_self rfl
    · exact al_m8 (j := 21) (a := x.y.tv) rfl ((ov 21 (by decide)).trans f21) ((ov 81 (by decide)).trans f81)
    · rw [base_of rfl, ofInt_zero, BitVec.add_zero, (ov 23 (by decide)).trans f23]
      exact eval_entry (by rw [base_of rfl, (ov 81 (by decide)).trans f81, BitVec.add_zero]; exact R.tp hr')
        ((ov 22 (by decide)).trans f22)
    · rw [base_of rfl, ofInt_zero, BitVec.add_zero, (ov 23 (by decide)).trans f23]
      exact (ov 86 (by decide)).trans f86
    · exact al_m8 (j := 25) (a := x.y.gv) rfl ((ov 25 (by decide)).trans f25) ((ov 82 (by decide)).trans f82)
    · exact al_m8 (j := 26) (a := x.y.cv) rfl ((ov 26 (by decide)).trans f26) ((ov 83 (by decide)).trans f83)
    · exact al_self rfl
  · show Pc x (gOf σN env) st'.data
    unfold Pc
    rw [o22]
    refine ⟨⟨(ov 20 (by decide)).trans f20, (ov 21 (by decide)).trans f21, (ov 81 (by decide)).trans f81⟩,
      ci + 1, ⟨ht1, ht2, o22.trans f22, (ov 23 (by decide)).trans f23⟩,
      ⟨(ov 24 (by decide)).trans f24, (ov 25 (by decide)).trans f25, (ov 82 (by decide)).trans f82,
        (ov 26 (by decide)).trans f26, (ov 83 (by decide)).trans f83, (ov 27 (by decide)).trans f27,
        (ov 86 (by decide)).trans f86, e28, e29, hnext⟩, hne, hrt, hst, hdf⟩

omit [Host] in
theorem m8_eq (a : BitVec 64) : off a 8 + BitVec.ofInt 64 (-8) = a := by
  rw [off, BitVec.add_assoc, show BitVec.ofNat 64 8 + BitVec.ofInt 64 (-8) = 0#64 by decide, BitVec.add_zero]

/-- **The aliases of a chunk's cuts** (`chunkAl`), at any cut whose first ten regions are a
chunk's, from the ghosts' meanings and what the job reads. -/
theorem chunkAl_ok {c : Cut2} (hrs : ∀ r < 10, c.rs[r]? = rsC[r]?) {g : Nat → BitVec 64} {d : MachineData}
    {t ci : Nat} (hB : BaseG x g) (hT : TaskG x t g) (hC : ChunkG x t ci g) (hr : x.y.ReadsAt d.dmem) :
    ∀ q ∈ chunkAl, q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨f20, f21, f81⟩ := hB
  obtain ⟨-, -, f22, f23⟩ := hT
  obtain ⟨-, f25, f82, f26, f83, f27, f86, -⟩ := hC
  have b : ∀ r < 10, ∀ j n, rsC[r]? = some (j, n) → (c.envAt k g d).base r = g j :=
    fun r hr j n h ↦ base_of ((hrs r hr).trans h)
  intro q hq
  simp only [chunkAl, taskAl, claimAl, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show g 20 = _; rw [b 4 (by decide) 20 32 rfl, ofInt_zero, BitVec.add_zero]
  · show g 21 = _; rw [b 5 (by decide) 81 16 rfl, f81, f21]; exact (m8_eq x.y.tv).symm
  · show _ = (c.envAt k g d).base 6 + _
    rw [b 6 (by decide) 23 24 rfl, ofInt_zero, BitVec.add_zero, f23]
    exact eval_entry (by rw [b 5 (by decide) 81 16 rfl, f81, BitVec.add_zero]; exact R.tp hr) f22
  · show g 86 = _; rw [b 6 (by decide) 23 24 rfl, ofInt_zero, BitVec.add_zero, f23, f86]
  · show g 25 = _; rw [b 7 (by decide) 82 16 rfl, f82, f25]; exact (m8_eq x.y.gv).symm
  · show g 26 = _; rw [b 8 (by decide) 83 16 rfl, f83, f26]; exact (m8_eq x.y.cv).symm
  · show g 27 = _; rw [b 9 (by decide) 27 72 rfl, ofInt_zero, BitVec.add_zero]

omit [Host] in
/-- The empty group's chunk changes nothing. -/
theorem stC_empty {y : LeavesJob} {t ci : Nat} (h : (grpOf y t).length = 0) (hci : ci < nchOf y t) :
    stC y t (ci + 1) = stC y t ci := by
  rw [stC_succ hci, h]; rfl

/-- What a group's entry reaches: a chunk's end (`ChunkEnd`, at a cut of the chunk's end), or the
group's first block. -/
theorem grp_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH grp (Pg x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 fsz x.Out NoH tend (Pt x) g' st' (rtRel x.σ0.own) ∧ g' 22 = g 22) ∨
      (∃ g', At2 k x.m0 fsz x.Out NoH chunk (Pc x) g' st' (rtRel x.σ0.own) ∧ g' 22 = g 22 ∧ (g' 28).toNat <
        (g 28).toNat) ∨
      (∃ g', At2 k x.m0 fsz x.Out NoH block (Pb x) g' st' (rtRel x.σ0.own) ∧ g' 22 = g 22 ∧ g' 28 = g 28)) st := by
  obtain ⟨hB, ci, hT, hC, hne, ⟨hgrp, f30, f33, f34⟩, hrt, hst, hdf⟩ := hA.p
  obtain ⟨f20, f21, f81⟩ := hB
  obtain ⟨ht1, ht2, f22, f23⟩ := hT
  obtain ⟨f24, f25, f82, f26, f83, f27, f86, f28, f29, hci⟩ := hC
  set t := (g 22).toNat with ht
  have hr := hx.readsAt hA rfl rfl fun _ h ↦ h
  have htl : t < x.y.tasks.length := by have := hx.stopLe; omega
  have hG := R.group hr hgrp
  have hgl : grpOf x.y t = x.y.groups[(task x.y t).1] := grpOf_eq hgrp
  let env := grp.envAt k g st.data
  have b10 : env.base 10 = off x.y.gp (24 * (task x.y t).1 + 8) := (base_of rfl).trans f30
  have hbps : (Sym.load 10 0 8).eval env = x.y.bps (task x.y t).1 := by
    rw [load_usize (by rw [b10, BitVec.add_zero]; exact hG.1), ofNat_toNat']
  have hblen : (Sym.load 10 8 8).eval env = BitVec.ofNat 64 (grpOf x.y t).length := by
    rw [hgl]
    exact load_usize (by rw [b10]; show UsizeAt _ (off (off _ _) 8) _; rw [off_off]; exact hG.2.1)
  have hbl := hG.2.1.1
  rw [← hgl] at hbl
  have hempty : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 10 8 8) (.load 10 8 8)) (.lit 0)).eval env =
      decide ((grpOf x.y t).length = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 10 8 8).eval env) ((Sym.load 10 8 8).eval env))
      (BitVec.ofNat 64 0) = _
    rw [hblen, and_apply, BitVec.and_self, eq_ofNat' hbl (by decide)]
  have hnl := nch_lt hx htl
  have hcond : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 28) (.lit 1)) (.lit 0)).eval env =
      decide (ci + 1 = nchOf x.y t) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (g 28) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
    rw [f28, sub_ofNat (by omega) (by omega), eq_ofNat' (by omega) (by decide)]
    by_cases h : ci + 1 = nchOf x.y t
    · simp [h]; omega
    · simp [h]; omega
  have hEnd : ∀ st' : MachineState, (grpOf x.y t).length = 0 → Rt x st'.data →
      StAt x t (stC x.y t ci) st'.data → st'.data.df = false → ChunkEnd x g ci st'.data :=
    fun st' h0 hrt' hst' hdf' ↦ ⟨⟨f20, f21, f81⟩, ⟨ht1, ht2, f22, f23⟩,
      ⟨f24, f25, f82, f26, f83, f27, f86, f28, f29, hci⟩, hne, hrt', by rw [stC_empty h0 hci]; exact hst', hdf'⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wGrp ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the empty group, the task's last chunk
    have h0 : (grpOf x.y t).length = 0 := by
      have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 10 8 8) (.load 10 8 8)) (.lit 0)).eval env = true := hc.2.1
      rw [hempty] at h1; simpa using h1
    have hlast : ci + 1 = nchOf x.y t := by
      have h1 : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 28) (.lit 1)) (.lit 0)).eval env = true := hc.1
      rw [hcond] at h1; simpa using h1
    obtain ⟨hrt', hst'⟩ := hx.lowKeep hA rfl hm low_wGrp_S0 hrt hst
    exact .done _ (.inl ⟨g, chunkEnd_tend hA rfl rfl hm hpc e_grp_tend
      (hEnd st' h0 hrt' hst' (hm.df.trans hdf)) hlast, rfl⟩)
  · -- the empty group, not the task's last chunk
    have h0 : (grpOf x.y t).length = 0 := by
      have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 10 8 8) (.load 10 8 8)) (.lit 0)).eval env = true := hc.2.1
      rw [hempty] at h1; simpa using h1
    have hnext : ci + 1 < nchOf x.y t := by
      have h1 : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 28) (.lit 1)) (.lit 0)).eval env = false := hc.1
      rw [hcond] at h1
      simp at h1; omega
    obtain ⟨hrt', hst'⟩ := hx.lowKeep hA rfl hm low_wGrp_S0 hrt hst
    have hr' := (hx.leaf hA (.inl rfl) rfl hm (writes_edge e_grp_chunk)).2.2.2
    exact .done _ (.inr (.inl ⟨_, chunkEnd_chunk hx hA rfl rfl hm hpc e_grp_chunk
      (hEnd st' h0 hrt' hst' (hm.df.trans hdf)) hr' hnext, gOf_var rfl, chunk28_lt (env := env) f28 (by omega) (by omega)⟩))
  · -- the group's first block
    have hpos : 0 < (grpOf x.y t).length := by
      have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 10 8 8) (.load 10 8 8)) (.lit 0)).eval env = false := hc.1
      rw [hempty] at h1
      simp only [decide_eq_false_iff_not] at h1
      omega
    obtain ⟨hk, -⟩ := (hx.lowWrites hA rfl hm low_wGrp_S1).symm
    obtain ⟨hrt', hst'⟩ := hx.lowKeep hA rfl hm low_wGrp_S1 hrt hst
    have hk0 : KeptRel (rtRel x.σ0.own) x.m0.dmem st'.data.dmem := hA.kept.trans hk
    have hr' := (hx.leaf hA (.inl rfl) rfl hm (writes_edge e_grp_block)).2.2.2
    have nwB := hG.2.2.1
    rw [← hgl] at nwB
    unfold NoWrap at nwB
    have ov : ∀ j, j ∉ [31, 85, 32] → gOf σB env j = g j := fun j hj ↦
      gOf_var (lookup_none_of (by rw [show σB.map Prod.fst = [31, 85, 32] from rfl]; exact hj))
    have e31 : gOf σB env 31 = off (x.y.bps (task x.y t).1) (88 * 0) := by
      rw [gOf_some rfl, hbps]; exact (off_zero _).symm
    have e85 : gOf σB env 85 = off (x.y.bps (task x.y t).1) (88 * 0 + 24) := by
      rw [gOf_some rfl]; show BinOp.apply .add .W64 _ _ = _; rw [hbps]; rfl
    have e32 : gOf σB env 32 = off (x.y.bps (task x.y t).1) (88 * (grpOf x.y t).length) := by
      rw [gOf_some rfl]
      show BinOp.apply .add .W64 ((Sym.load 10 0 8).eval env)
        (BinOp.apply .mul .W64 ((Sym.load 10 8 8).eval env) (BitVec.ofNat 64 88)) = _
      rw [hbps, hblen, mul_ofNat, add_apply, Nat.mul_comm]
    have o22 : gOf σB env 22 = g 22 := ov 22 (by decide)
    refine .done _ (.inr (.inr ⟨gOf σB env, frameEdge (B := block) (σ := σB) (p := 11) (P' := Pb x) hA rfl
      (fun q hq ↦ by simp only [grp, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩) hm hpc
      e_grp_block rfl rfl ?_ ?_ (fun q hq ↦ by cases hq) ?_, o22, ov 28 (by decide)⟩))
    · refine fresh_in hx hk0 ro_block rfl rfl ((ov 17 (by decide)).trans (g17_of hA)) (by decide)
        fun r hr11 b n hb ↦ ?_
      have hr11' : r = 11 := by have := regions_lt (B := block.toCut) hb; have : block.rs.length = 12 := rfl; omega
      subst hr11'
      rw [Cut.regions_get] at hb
      simp only [show block.rs[11]? = some (85, 32) from rfl, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [e85]
      have := hx.rgBlk hgrp (j := 0) (by rw [← hgl]; exact hpos)
      exact ⟨by decide, by unfold NoWrap; rw [toNat_off (by omega)]; omega, this⟩
    · intro q hq
      simp only [block, bcut, blockAl, grpAl, List.mem_append, List.mem_singleton] at hq
      rcases hq with (hq | rfl) | rfl
      · exact chunkAl_ok (c := block) (fun r hr ↦ by interval_cases r <;> rfl)
          ⟨(ov 20 (by decide)).trans f20, (ov 21 (by decide)).trans f21, (ov 81 (by decide)).trans f81⟩
          ⟨ht1, ht2, o22.trans f22, (ov 23 (by decide)).trans f23⟩
          ⟨(ov 24 (by decide)).trans f24, (ov 25 (by decide)).trans f25, (ov 82 (by decide)).trans f82,
            (ov 26 (by decide)).trans f26, (ov 83 (by decide)).trans f83, (ov 27 (by decide)).trans f27,
            (ov 86 (by decide)).trans f86, (ov 28 (by decide)).trans f28, (ov 29 (by decide)).trans f29, hci⟩
          hr' q hq
      · rw [base_of rfl, (ov 30 (by decide)).trans f30]
        show BinOp.apply .add .W64 ((Sym.load 7 0 8).eval _) _ = _
        rw [load_usize (by rw [base_of rfl, (ov 82 (by decide)).trans f82, BitVec.add_zero]; exact R.gp hr'),
          ofNat_toNat']
        show BinOp.apply .add .W64 x.y.gp (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (gOf σB env 24)
          (BinOp.apply .mul .W64 (gOf σB env 24) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
        rw [(ov 24 (by decide)).trans f24, m24_eval, off_m8]; rfl
      · show gOf σB env 31 = _
        rw [base_of rfl, e31, e85]
        rw [off, off, BitVec.add_assoc, show BitVec.ofNat 64 (88 * 0 + 24) + BitVec.ofInt 64 (-24) =
          BitVec.ofNat 64 (88 * 0) by decide]
    · show Pb x (gOf σB env) st'.data
      unfold Pb
      rw [o22]
      refine ⟨ci, 0, ⟨⟨(ov 20 (by decide)).trans f20, (ov 21 (by decide)).trans f21,
        (ov 81 (by decide)).trans f81⟩, ⟨ht1, ht2, o22.trans f22, (ov 23 (by decide)).trans f23⟩,
        ⟨(ov 24 (by decide)).trans f24, (ov 25 (by decide)).trans f25, (ov 82 (by decide)).trans f82,
          (ov 26 (by decide)).trans f26, (ov 83 (by decide)).trans f83, (ov 27 (by decide)).trans f27,
          (ov 86 (by decide)).trans f86, (ov 28 (by decide)).trans f28, (ov 29 (by decide)).trans f29, hci⟩,
        hne, ⟨hgrp, (ov 30 (by decide)).trans f30, (ov 33 (by decide)).trans f33, (ov 34 (by decide)).trans f34⟩,
        ⟨hpos, e31, e85, e32⟩⟩, hrt', by rw [stB_zero]; exact hst', hm.df.trans hdf⟩

end

end

end ProverX64V3Clmul.Pool.Leaves
