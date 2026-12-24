module

public import ProverAsm.Commit.X64.StandardScaleLoop
public meta import ProverAsm.Commit.X64.StandardScaleLoop

/-!
# `standard`'s tables' block

From the rows scaled (`AtB47`): `b47` calls `malloc(6144 dim)` through its GOT slot, keeping the vector's capacity at
`128(%rsp)`; `b48` keeps the block at `88(%rsp)` and checks it is not null (else `b142` calls `handle_error`).
`AtB49`: the block `T` fresh and live (`TabSt`), the evaluations in the vector.
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64

set_option Elab.async false

sym_part t47 := exec b47 (gotS "malloc")
sym_part t48 := exec b48 frameS
sym_part stop3 := exec b142 frameS

public section

theorem t47_exit : t47.exit = .call "malloc" := by decide +kernel
theorem t47_out : t47.out.reg .rbx = some (.load 0 464 8) ∧
    t47.out.reg .rdi = some (.bin .add .W64 (.bin .shl .W64 (.reg .rdx) (.lit 11))
      (.bin .mul .W64 (.bin .shl .W64 (.reg .rdx) (.lit 11)) (.lit 2))) ∧
    t47.out.reg .rsp = some (.ptr 0 0) ∧ t47.out.reg .r12 = some (.reg .rdx) ∧
    t47.out.reg .r14 = some (.bin .add .W64 (.bin .shl .W64 (.reg .rdx) (.lit 11))
      (.bin .mul .W64 (.bin .shl .W64 (.reg .rdx) (.lit 11)) (.lit 2))) ∧
    t47.out.reg .r15 = some (.load 0 456 8) ∧
    t47.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 136, 8, .load 0 448 8⟩] := by decide +kernel

theorem t48_exit : t48.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)) label_111 := by
  decide +kernel
theorem t48_out : t48.out.reg .rsp = some (.ptr 0 8) ∧
    (∀ r ∈ [Reg64.rax, .rbx, .r12, .r14, .r15], t48.out.reg r = some (.reg r)) ∧
    t48.out.mem = [⟨0, 96, 8, .reg .rax⟩] := by decide +kernel

theorem stop3_exit : stop3.exit = .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" := by decide +kernel

/-- The tables' byte count as `b47` computes it from `dim`. -/
theorem tS_eval : ∀ d < 64, BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 d) (BitVec.ofNat 64 11))
    (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 d) (BitVec.ofNat 64 11)) (BitVec.ofNat 64 2)) =
    BitVec.ofNat 64 (6144 * d) := by decide +kernel

end

@[expose] public section

section
variable [Kraken.Labels]

/-- **Along the tables**: `Core`, the basis's block, the vector's and the tables' `T`, live. -/
structure TabSt (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData) (σ : RtState)
    (B P T : BitVec 64) (d : MachineData) : Prop extends Core rt S σ0 dim m0 σ d where
  blkB : Blk σ0 m0 σ B (8 * dim)
  blkP : Blk σ0 m0 σ P (8 * nOf dim)
  blkT : Blk σ0 m0 σ T (6144 * dim)
  live : σ.live = (T, 6144 * dim) :: (P, 8 * nOf dim) :: (B, 8 * dim) :: σ0.live

variable [Host]

/-- **The tables' block allocated** (`b49`): `T` at `88(%rsp)`, the vector's capacity at `128(%rsp)`. -/
structure AtB49 (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData) (σ : RtState)
    (B P T : BitVec 64) (st : MachineState) : Prop extends TabSt rt S σ0 dim m0 σ B P T st.data where
  pc : st.pc = Host.addrOf (k + b49Offset)
  sl : Slots st.data.dmem m0 sclOffs (sclVals dim B P (reg m0 .rdi))
  s88 : W st.data.dmem (fbase m0 + BitVec.ofNat 64 88) T
  s128 : W st.data.dmem (fbase m0 + BitVec.ofNat 64 128) (BitVec.ofNat 64 (nOf dim))
  sc : Scaled st.data.dmem P dim dim 0
  rax : reg st.data .rax = T
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nOf dim)
  r12 : reg st.data .r12 = BitVec.ofNat 64 dim
  r14 : reg st.data .r14 = BitVec.ofNat 64 (6144 * dim)
  r15 : reg st.data .r15 = P

end

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {dim : Nat} {m0 : MachineData} {σ : RtState}
  {B P : BitVec 64}

/-- **The tables' `malloc`**, from the rows scaled to `b49`, or `handle_error` when the block is null. -/
theorem alloc3_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {Sc : Nat} (hmal : MallocSpec rt Sc)
    (hSc : 6648 + Sc ≤ S) {st : MachineState} (h : AtB47 k rt S σ0 dim m0 σ B P st) :
    Eventually (step1 Host.exe) (fun s => (∃ σ' T, AtB49 k rt S σ0 dim m0 σ' B P T s) ∨ AtStop s) st := by
  have hl := c.dim_le
  have hr := c.rsp
  have hS := c.hS
  have hlo := c.frameLo_toNat
  have hnw : (frameLo m0).toNat + 6648 ≤ 2 ^ 64 := (c.frame_ok h.traj).2
  have hn := nOf_ge dim (by omega) hl.1
  set ret := (Host.addrOf (k + b47Offset + b47.length)).toBitVec
  obtain ⟨hwf, hm⟩ := gotEnv_ok c h.traj h.rsp (l := "malloc") (by simp [runtimeSyms]) ret
  have hsl : ∀ o x, (o, x) ∈ sclOffs.zip (sclVals dim B P (reg m0 .rdi)) →
      (gotEnv m0 st.data "malloc" ret).load 0 (8 + o) 8 = x := fun o x hox => load_frame rfl (h.sl.get hox)
  refine exec_at_ro (b47_in_code.trans hp.1 (by simp [b47])) t47.run hwf (fun _ _ => rfl) h.pc hm
    fun s2 hm2 hpc2 => ?_
  rw [t47_exit] at hpc2
  obtain ⟨hbx, hdi, hsp, h12, h14, h15, hmem⟩ := t47_out
  have hrsp2 : rspOf s2.data = frameLo m0 := (hm2.regs .rsp _ hsp).trans (by
    show frameLo m0 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  have hsame2 := same_of_writes hm2 hwf (L := 6640) rfl (by omega) (by rw [hmem]; decide)
  have ht2 : Traj rt S σ0 m0 σ s2.data.dmem :=
    traj_write h.traj c.entry hsame2 (hm2.kept_ro hwf) fun p hp => .inl (by
      unfold frameLo at hp
      exact inRange_sub_mono (by omega) (by omega) (by omega) hp)
  have wk : ∀ o, o + 8 ≤ 6640 → (o + 8 ≤ 128 ∨ 136 ≤ o) → ∀ x,
      W st.data.dmem (fbase m0 + BitVec.ofNat 64 o) x → W s2.data.dmem (fbase m0 + BitVec.ofNat 64 o) x :=
    fun o ho ho' x hx => W_frame_block hm2 hwf rfl hnw ho (fun w hw => by
      rw [hmem] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> simp only [true_and] <;> omega) hx
  have h128 : W s2.data.dmem (fbase m0 + BitVec.ofNat 64 128) (BitVec.ofNat 64 (nOf dim)) := by
    have := W_of_findWrite hm2 (r := 0) (n := 6648) rfl (off := 136) (by omega) (v := .load 0 448 8)
      (by rw [hmem]; decide)
    rw [show (Sym.load 0 448 8).eval (gotEnv m0 st.data "malloc" ret) = _ from
      hsl 440 (BitVec.ofNat 64 (nOf dim)) (by simp [sclOffs, sclVals])] at this
    exact (frame_addr m0 128 : frameLo m0 + BitVec.ofNat 64 (8 + 128) = _) ▸ this
  have hdx : reg st.data .rdx = BitVec.ofNat 64 dim := h.rdx
  have hdi8 : (reg s2.data .rdi).toNat = 6144 * dim := by
    rw [show reg s2.data .rdi = _ from hm2.regs .rdi _ hdi]
    show (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (reg st.data .rdx) (BitVec.ofNat 64 11))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (reg st.data .rdx) (BitVec.ofNat 64 11)) (BitVec.ofNat 64 2))).toNat = _
    rw [hdx, tS_eval dim (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine call_then hpc2 (hmal σ) ⟨rtPre_call ht2 c.entry (S' := Sc) (c := 6640) (by omega) (by omega) hrsp2,
    by rw [hdi8]; omega, hm2.df.trans h.df⟩ fun s3 hpc3 hrsp3 ⟨⟨σ', hal⟩, hdf3⟩ => ?_
  have hpost := hal.1
  have hsv : ∀ r, calleeSaved r = true → reg s3.data r = reg s2.data r := hpost.1.1
  have hkl : KeepsLive σ σ' := fun b hb => by
    rcases hal.2.1 with ⟨-, h'⟩ | ⟨-, -, -, h'⟩ <;> rw [h'] <;> simp [hb]
  rw [hdi8] at hal
  have ht3 : Traj rt S σ0 m0 σ' s3.data.dmem := traj_rt ht2 c.entry (by omega) (by omega) hrsp2 hpost hkl hal.2.2
  have kf : ∀ o, o + 8 ≤ 6640 → (o + 8 ≤ 128 ∨ 136 ≤ o) → ∀ x,
      W st.data.dmem (fbase m0 + BitVec.ofNat 64 o) x → W s3.data.dmem (fbase m0 + BitVec.ofNat 64 o) x :=
    fun o ho ho' x hx => W_rt_keep c ht2 hrsp2 hSc hpost ho (wk o ho ho' x hx)
  have hPw := h.blkP.nowrap
  unfold NoWrap at hPw
  have kh : ∀ n < nOf dim, ∀ x, W st.data.dmem (P + BitVec.ofNat 64 (8 * n)) x →
      W s3.data.dmem (P + BitVec.ofNat 64 (8 * n)) x := fun n hn' x hx =>
    W_rt_keep_live ht2 hpost h.blkP.live
      (fun _ _ q hq => by
        obtain ⟨t, ht', rfl⟩ := addr_of_inRange hq
        exact fresh_not_scratch c hrsp2 hSc (h.blkP.fresh t ht'))
      (fun i hi => by rw [addr_add]; exact inRange_add (by omega) (by omega))
      (W_keep hx hsame2 fun j hj hin => h.blkP.word_not_frame c (o := 8 * n) (by omega) j hj (by
        unfold InRange at hin ⊢; omega))
  -- `b48`: null?
  have hrsp3' : rspOf s3.data = fbase m0 := by rw [hrsp3, hrsp2, fbase_eq]
  have hwf3 := frame_wf c ht3
  have hc3 : Core rt S σ0 dim m0 σ' s3.data :=
    { rsp := hrsp3'
      traj := ht3
      hdim := by simpa using kf 0 (by omega) (.inl (by omega)) _ (by simpa using h.hdim)
      pushed := Pushed.keep h.pushed fun o _ h2 x hx => kf o h2 (.inr (by omega)) x hx
      df := hdf3 }
  refine exec_at (b48_in_code.trans hp.1 (by simp [b48])) t48.run hwf3 (fun _ h => by rw [t48_exit] at h; cases h)
    (by rw [hpc3, Nat.add_assoc, b47_next]) (frame_match hrsp3') fun s4 hm4 hpc4 => ?_
  rw [t48_exit] at hpc4
  simp only [PcOk] at hpc4
  rw [show (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval (frameEnv m0 s3.data) =
      decide (reg s3.data .rax = 0) by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg s3.data .rax) (reg s3.data .rax)) (BitVec.ofNat 64 0) = _
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    exact beq_eq_decide _ _] at hpc4
  obtain ⟨hsp4, hk4, hmem4⟩ := t48_out
  have hrsp4 : rspOf s4.data = fbase m0 := (hm4.regs .rsp _ hsp4).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  by_cases hT0 : reg s3.data .rax = 0
  · simp only [decide_eq_true hT0, ↓reduceIte] at hpc4
    have ht4 : Traj rt S σ0 m0 σ' s4.data.dmem := (core_step c hc3 hm4 hrsp4 (by rw [hmem4]; decide)).traj
    refine exec_at (b142_in_code.trans hp.1 (by simp [b142])) stop3.run
      (frame_wf c ht4 (Host.addrOf (k + b142Offset + b142.length)).toBitVec) (fun _ _ => rfl)
      (hpc4.trans (hp.label label_111_at)) (frame_match hrsp4 _) fun s' _ hpc' => ?_
    rw [stop3_exit] at hpc'
    exact .done _ (.inr ⟨_, by simp [stopEntries], hpc'.1⟩)
  simp only [hT0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc4
  set T := reg s3.data .rax with hTdef
  obtain ⟨hTnw, hTfr, hTal, hlive⟩ : NoWrap T (6144 * dim) ∧
      (∀ i < 6144 * dim, σ0.own (T + BitVec.ofNat 64 i) ∨ (m0.dmem.get? (T + BitVec.ofNat 64 i)).isNone) ∧
      MallocAligned (6144 * dim) T ∧ σ'.live = (T, 6144 * dim) :: σ.live := by
    rcases hal.2 with ⟨h0, -⟩ | ⟨-, hh, hfr, hl'⟩
    · exact absurd h0 hT0
    · refine ⟨hh.2.1, fun i hi => ?_, hfr, hl'⟩
      rcases (hh.2.2 i hi).1 with h' | h' | h'
      · exact ht2.own _ h'
      · exact .inr (unmapped_of_kept ht2.kept h')
      · exact h'.elim
  have hcore := core_step c hc3 hm4 hrsp4 (by rw [hmem4]; decide)
  have hs4 := same_of_writes hm4 hwf3.toWFRo (L := 6648) rfl hnw (by rw [hmem4]; decide)
  have kf4 : ∀ o, o + 8 ≤ 6640 → (o + 8 ≤ 88 ∨ 96 ≤ o) → ∀ x,
      W s3.data.dmem (fbase m0 + BitVec.ofNat 64 o) x → W s4.data.dmem (fbase m0 + BitVec.ofNat 64 o) x :=
    fun o ho ho' x hx => W_frame_block hm4 hwf3.toWFRo rfl hnw ho (fun w hw => by
      rw [hmem4] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      simp only [true_and]
      omega) hx
  have hreg4 : ∀ r ∈ [Reg64.rax, .rbx, .r12, .r14, .r15], reg s4.data r = reg s3.data r := fun r hr => hm4.regs r _ (hk4 r hr)
  have hlive' : σ'.live = (T, 6144 * dim) :: (P, 8 * nOf dim) :: (B, 8 * dim) :: σ0.live := by rw [hlive, h.live]
  refine .done _ (.inl ⟨σ', T, {
    toCore := hcore
    blkB := { h.blkB with live := hkl _ h.blkB.live }
    blkP := { h.blkP with live := hkl _ h.blkP.live }
    blkT := ⟨hT0, by omega, hTnw, hTfr, by rw [hlive]; exact List.mem_cons_self, hTal 3 (by omega) (by omega)⟩
    live := hlive'
    pc := by rw [hpc4, Nat.add_assoc, b48_next]
    sl := fun p hp' => by
      have ho := (List.of_mem_zip hp').1
      simp only [sclOffs, List.mem_cons, List.not_mem_nil, or_false] at ho
      exact kf4 p.1 (by omega) (by omega) _ (kf p.1 (by omega) (by omega) _ (h.sl p hp'))
    s88 := W_frame_write hm4 (o := 88) (by omega) (v := .reg .rax) (by rw [hmem4]; decide) rfl
    s128 := kf4 128 (by omega) (by omega) _ (W_rt_keep c ht2 hrsp2 hSc hpost (by omega) h128)
    sc := (h.sc.keep (by omega) kh).keep (by omega) fun n hn' x hx => h.blkP.keep_frame c hs4 (by omega) hx
    rax := hreg4 .rax (by simp)
    rbx := (hreg4 .rbx (by simp)).trans ((hsv .rbx rfl).trans ((hm2.regs .rbx _ hbx).trans
      (hsl 456 (BitVec.ofNat 64 (nOf dim)) (by simp [sclOffs, sclVals]))))
    r12 := (hreg4 .r12 (by simp)).trans ((hsv .r12 rfl).trans ((hm2.regs .r12 _ h12).trans hdx))
    r14 := (hreg4 .r14 (by simp)).trans ((hsv .r14 rfl).trans ((hm2.regs .r14 _ h14).trans (by
      show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (reg st.data .rdx) (BitVec.ofNat 64 11))
        (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (reg st.data .rdx) (BitVec.ofNat 64 11)) (BitVec.ofNat 64 2)) = _
      rw [hdx, tS_eval dim (by omega)])))
    r15 := (hreg4 .r15 (by simp)).trans ((hsv .r15 rfl).trans ((hm2.regs .r15 _ h15).trans
      (hsl 448 P (by simp [sclOffs, sclVals])))) }⟩)

end

end

end ProverAsm.Commit.X64.Standard
