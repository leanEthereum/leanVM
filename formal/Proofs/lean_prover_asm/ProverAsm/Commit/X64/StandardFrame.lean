module

public import ProverAsm.Commit.X64.StandardEntry

/-!
# `standard`'s frame and heap blocks between calls

`Core`: at RSP the frame's base, the run so far (`Traj`), `dim` at RSP, the pushed registers, the direction flag
clear. A block that reads only the frame runs in `frameEnv`, the machine state with region 0 the frame from 8
below RSP (`frameLo`, 6648 bytes up to and with the entry's return address): `frame_wf`, `frame_match`,
`frame_load`; `core_step` keeps `Core` across a block whose writes are frame words between the dimension's and the
pushed registers.

`Blk`: a heap block from `malloc`, `n` bytes at `p` that were the runtime's or unmapped at the entry, live. A window
of a live block is data memory apart from the frame and the read-only data (`window_wf`), and the function's
writes to it keep the run (`traj_window`).
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64

@[expose] public section

/-- The frame's region: from 6640 below the entry's RSP, 8 below the frame's base. -/
def frameLo (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 6640

section
variable [Kraken.Labels]

/-- **The frame and the run so far** at a state whose RSP is the frame's base. -/
structure Core (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData) (σ : RtState)
    (d : MachineData) : Prop where
  rsp : rspOf d = fbase m0
  traj : Traj rt S σ0 m0 σ d.dmem
  hdim : W d.dmem (fbase m0) (BitVec.ofNat 64 dim)
  pushed : Pushed m0 d.dmem
  df : d.df = false

/-- **A heap block**: `n > 0` bytes at `p ≠ 0`, not wrapping around, each the runtime's or unmapped at the entry,
live, 8-byte aligned. -/
structure Blk (σ0 : RtState) (m0 : MachineData) (σ : RtState) (p : BitVec 64) (n : Nat) : Prop where
  ne : p ≠ 0
  pos : 0 < n
  nowrap : NoWrap p n
  fresh : ∀ i < n, σ0.own (p + BitVec.ofNat 64 i) ∨ (m0.dmem.get? (p + BitVec.ofNat 64 i)).isNone
  live : (p, n) ∈ σ.live
  align : p.toNat % 8 = 0

end

/-- At a block that reads only the frame: region 0 from 8 below RSP. -/
def frameS : SState := init [6648] [(.rsp, .ptr 0 8)]

/-- The environment of a block that reads only the frame, `ret` the return address a call pushes. -/
def frameEnv (m0 d : MachineData) (ret : BitVec 64 := 0) : Env := Env.ofMachine d [(frameLo m0, 6648)] (fun _ => 0) ret

end

public section

theorem fbase_eq (m0 : MachineData) : fbase m0 = frameLo m0 + BitVec.ofNat 64 8 := by
  rw [fbase, frameLo]; bv_omega

theorem frame_addr (m0 : MachineData) (o : Nat) :
    frameLo m0 + BitVec.ofNat 64 (8 + o) = fbase m0 + BitVec.ofNat 64 o := by
  rw [fbase_eq, ← addr_add]

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {dim : Nat} {m0 : MachineData}

theorem Env0.entry (c : Env0 rt S σ0 dim m0) : Entry rt S σ0 m0 :=
  ⟨c.pre.1, c.pre.2.2.2.1.1 _ List.mem_cons_self, c.pre.2.1⟩

theorem Env0.dim_le (c : Env0 rt S σ0 dim m0) : 1 ≤ dim ∧ dim ≤ 63 := ⟨c.pre.2.2.2.2.2.1, c.pre.2.2.2.2.2.2⟩

theorem Env0.rsp (c : Env0 rt S σ0 dim m0) : S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨c.pre.1.1.1, c.pre.1.1.2.1⟩

theorem Env0.frameLo_toNat (c : Env0 rt S σ0 dim m0) : (frameLo m0).toNat = (rspOf m0).toNat - 6640 := by
  have := c.rsp; have := c.hS
  exact toNat_sub_of_le (by omega)

theorem Env0.fbase_toNat (c : Env0 rt S σ0 dim m0) : (fbase m0).toNat = (rspOf m0).toNat - 6632 := by
  have := c.rsp; have := c.hS
  exact toNat_sub_of_le (by omega)

/-- **The frame's region** is data memory that does not wrap around, all along the run. -/
theorem Env0.frame_ok (c : Env0 rt S σ0 dim m0) {d : DataMem} (ht : Traj rt S σ0 m0 σ d) :
    Mapped d (frameLo m0) 6648 ∧ NoWrap (frameLo m0) 6648 := by
  have := c.rsp; have := c.hS
  refine ⟨fun i hi => ht.kept _ (mapped_sub c.pre.1.1.2.2 (j := 6640) (by omega) (by omega) i hi), ?_⟩
  show _ + _ ≤ _
  rw [c.frameLo_toNat]; omega

/-- A byte of the frame's region is one of the entry's stack or its return address: mapped at the entry and not the
runtime's. -/
theorem Env0.frame_byte (c : Env0 rt S σ0 dim m0) {i : Nat} (hi : i < 6648) :
    (m0.dmem.get? (frameLo m0 + BitVec.ofNat 64 i)).isSome ∧ ¬ σ0.own (frameLo m0 + BitVec.ofNat 64 i) := by
  have := c.rsp; have := c.hS
  refine ⟨mapped_sub c.pre.1.1.2.2 (j := 6640) (by omega) (by omega) i hi, fun h => c.pre.1.2.2.2.1 _ ?_ h⟩
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_of_le (by omega)]; omega), toNat_sub_of_le (by omega),
    Sym.toNat_add_ofNat _ _ (by rw [c.frameLo_toNat]; omega), c.frameLo_toNat]
  omega

theorem frame_wf (c : Env0 rt S σ0 dim m0) {d : MachineData} (ht : Traj rt S σ0 m0 σ d.dmem)
    (ret : BitVec 64 := 0) : (frameEnv m0 d ret).WF :=
  Env.wf_of ⟨c.frame_ok ht, trivial⟩ (List.pairwise_singleton _ _)

theorem frame_match {d : MachineData} (h : rspOf d = fbase m0) (ret : BitVec 64 := 0) :
    Match (frameEnv m0 d ret) frameS d :=
  match_ofMachine (m := d) (regions := [(frameLo m0, 6648)]) (sregions := [6648]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := []) (aliases := [])
    ⟨rfl, trivial⟩ ⟨h.trans (by rw [fbase_eq]; rfl), trivial⟩ trivial trivial trivial

omit [Kraken.Labels] in
/-- A frame word in a frame environment. -/
theorem frame_load {d : MachineData} {o : Nat} {x : BitVec 64} (h : W d.dmem (fbase m0 + BitVec.ofNat 64 o) x)
    (ret : BitVec 64 := 0) : (frameEnv m0 d ret).load 0 (8 + o) 8 = x :=
  NativeRustcProverX64.Transcript.Sample.load_slot fun i hi => by
    show d.dmem.get? (frameLo m0 + BitVec.ofNat 64 (8 + o + i)) = _
    rw [← addr_add, frame_addr]
    exact h i hi

/-- **`Core` across a frame block** whose writes are frame words between the dimension's and the pushed registers. -/
theorem core_step (c : Env0 rt S σ0 dim m0) {d d' : MachineData} {S' : SState} (hc : Core rt S σ0 dim m0 σ d)
    {ret : BitVec 64} (hm : Match (frameEnv m0 d ret) S' d') (hrsp : rspOf d' = fbase m0)
    (hw : S'.mem.all (fun w => w.r == 0 && 16 ≤ w.off && w.off + w.n ≤ 6592) = true) :
    Core rt S σ0 dim m0 σ d' := by
  have hwf := frame_wf c hc.traj ret
  have hlo := c.frameLo_toNat
  have hr := c.rsp
  have hS := c.hS
  have hsame : SameOutside d.dmem d'.dmem (InRange (frameLo m0 + BitVec.ofNat 64 16) 6576) := by
    intro p hp
    refine hm.get?_mem0 hwf fun ⟨w, hw', b, sz, hb, h1, h2⟩ => hp ?_
    have := List.all_eq_true.mp hw w hw'
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    obtain ⟨⟨hr0, h16⟩, hle⟩ := this
    rw [hr0] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rw [inRange_iff (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega), Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  have hkept := hm.kept_ro hwf.toWFRo
  have hnot : ∀ o, (o + 8 ≤ 8 ∨ 6584 ≤ o) → o + 8 ≤ 6640 → ∀ i < 8,
      ¬ InRange (frameLo m0 + BitVec.ofNat 64 16) 6576 (fbase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
    intro o ho ho' i hi h
    rw [inRange_iff (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega), Sym.toNat_add_ofNat _ _ (by omega),
      addr_add, Sym.toNat_add_ofNat _ _ (by rw [c.fbase_toNat]; omega), c.fbase_toNat] at h
    omega
  refine ⟨hrsp, traj_write hc.traj c.entry hsame hkept fun p hp => .inl ?_, W_keep hc.hdim (by
      simpa using hsame) (by simpa using hnot 0 (by omega) (by omega)), ⟨W_keep hc.pushed.rbx hsame
      (hnot 6584 (by omega) (by omega)), W_keep hc.pushed.r12 hsame (hnot 6592 (by omega) (by omega)),
      W_keep hc.pushed.r13 hsame (hnot 6600 (by omega) (by omega)),
      W_keep hc.pushed.r14 hsame (hnot 6608 (by omega) (by omega)),
      W_keep hc.pushed.r15 hsame (hnot 6616 (by omega) (by omega)),
      W_keep hc.pushed.rbp hsame (hnot 6624 (by omega) (by omega))⟩, hm.df.trans hc.df⟩
  rw [inRange_iff (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega), Sym.toNat_add_ofNat _ _ (by omega)] at hp
  exact scratch_of_sub hr.1 (by omega) (by omega)

/-- **A table of the read-only data along the run**: its bytes, mapped and not wrapping around, apart from the frame,
aligned, its bytes mapped at the entry and not the runtime's. -/
theorem Env0.table (c : Env0 rt S σ0 dim m0) {d : DataMem} (ht : Traj rt S σ0 m0 σ d) {t : Label × List UInt8}
    (h : t ∈ standardTables) :
    BytesAt d (Kraken.label! t.1).toBitVec t.2 ∧ Mapped d (Kraken.label! t.1).toBitVec t.2.length ∧
      NoWrap (Kraken.label! t.1).toBitVec t.2.length ∧
      Apart (frameLo m0) 6648 (Kraken.label! t.1).toBitVec t.2.length ∧
      (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0 ∧
      ∀ i < t.2.length, (m0.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i)).isSome ∧
        ¬ σ0.own ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := by
  obtain ⟨hB, ⟨hM, hW, hA⟩, hal⟩ := c.pre.2.2.1 t h
  have hreg := c.pre.2.2.2.1
  have hmem : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ (reg m0 .rdi, nttBytes) :: tableRegions standardTables :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, h, rfl⟩)
  have hown : ∀ i < t.2.length, ¬ σ0.own ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) :=
    (hreg.1 _ hmem).2.1
  have hout : Apart (reg m0 .rdi) nttBytes (Kraken.label! t.1).toBitVec t.2.length :=
    List.rel_of_pairwise_cons hreg.2 (List.mem_map.mpr ⟨t, h, rfl⟩)
  have hr := c.rsp
  have hS := c.hS
  have hlo := c.frameLo_toNat
  unfold NoWrap at hW
  have hA' : Apart (frameLo m0) 6648 (Kraken.label! t.1).toBitVec t.2.length := by
    unfold Apart at hA ⊢
    rw [stackOf, toNat_sub_of_le hr.1] at hA
    omega
  have hOut : (reg m0 .rdi).toNat + nttBytes ≤ 2 ^ 64 := (hreg.1 _ List.mem_cons_self).1.1
  refine ⟨fun i hi => ?_, fun i hi => ht.kept _ (hM i hi), hW, hA', hal, fun i hi => ⟨hM i hi, hown i hi⟩⟩
  rw [ht.same _ fun hal' => ?_]
  · exact hB i hi
  rcases hal' with h1 | h1 | h1 | h1
  · exact hown i hi h1
  · unfold scratch at h1
    refine (Apart.not_inRange (by unfold Apart at hA ⊢; rw [stackOf] at hA; omega) hW
      (by unfold NoWrap; rw [toNat_sub_of_le hr.1]; omega) hi) (inRange_sub_mono (n := S) (n' := S)
      (by omega) (by omega) (by omega) h1)
  · exact Apart.not_inRange hout.symm hW hOut hi h1
  · have := hM i hi
    simp_all

end

end

end ProverAsm.Commit.X64.Standard
