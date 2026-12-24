module

public import ProverAsm.Commit.X64.StandardRowsExec

/-!
# `standard`'s rows' block

From `b18` with the basis written (`AtB18`) to `memcpy`'s return (`AtB26`): the rows' block `P` of `8 N` bytes from
`malloc`, `N = dim (dim + 1) / 2` (`nOf`), its first `dim` words the basis; or `handle_error` when `malloc` fails.

- `gotEnv_ok`: a block that calls through a GOT slot runs in `gotEnv` (the frame, the slot read-only);
- `W_frame_block`: a frame word no write of a block covers is kept;
- `fresh_not_scratch`, `fresh_not_frame`: a fresh byte is none of a callee's stack and none of the frame;
- `W_copy`: `memcpy`'s words.
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64

@[expose] public section

/-- The rows' word count, `dim (dim + 1) / 2`. -/
def nOf (dim : Nat) : Nat := dim * (dim + 1) / 2

section
variable [Kraken.Labels]

/-- The environment of a block that calls `l` through its GOT slot, `ret` the return address. -/
def gotEnv (m0 d : MachineData) (l : Label) (ret : BitVec 64) : Env :=
  { Env.ofMachine d [(frameLo m0, 6648), (gotAddr l, 8)] (fun _ => 0) ret with roRegions := [1] }

end

end

public section

theorem nS_eval : ∀ d < 64, BinOp.apply .shr .W64 (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 d)
    (BitVec.ofNat 64 1)) (BitVec.ofNat 64 d)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (nOf d) := by decide +kernel

theorem nOf_ge : ∀ d < 64, 1 ≤ d → d ≤ nOf d ∧ nOf d < 2 ^ 11 := by decide

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {dim : Nat} {m0 : MachineData}

/-- **A block that calls through a GOT slot**: its environment is well formed, and the state it starts from. -/
theorem gotEnv_ok (c : Env0 rt S σ0 dim m0) {d : MachineData} (ht : Traj rt S σ0 m0 σ d.dmem)
    (hrsp : rspOf d = fbase m0) {l : Label} (hl : l ∈ runtimeSyms) (ret : BitVec 64) :
    (gotEnv m0 d l ret).WFRo ∧ Match (gotEnv m0 d l ret) (gotS l) d := by
  have hr := c.rsp
  have hS := c.hS
  have hlo := c.frameLo_toNat
  have got := ht.got.1 l hl
  have hgo := c.pre.1.2.2.2.2.2 l hl
  have hfr := c.frame_ok ht
  refine ⟨Env.wf_of_ro ⟨⟨hfr.1, hfr.2⟩, ⟨got.1.1, got.2.1⟩, trivial⟩ ?_, ?_⟩
  · intro r r' b b' n n' hro hne h1 h2
    match r, r', h1, h2 with
    | 0, 1, h1, h2 =>
      simp only [gotEnv, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      refine apart_of_not_inRange hfr.2 got.2.1 (by decide) (by decide) fun i hi hin => hgo i hi ?_
      unfold scratchRet
      rw [frameLo] at hin
      exact inRange_sub_mono (by omega) (by omega) (by omega) hin
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, _, _, _ => exact (hro (by show (1 : Nat) ∈ [1]; decide)).elim
    | 0, _ + 2, _, h2 => simp [gotEnv] at h2
    | _ + 2, _, h1, _ => simp [gotEnv] at h1
  refine (match_ofMachine_ro (m := d) (regions := [(frameLo m0, 6648), (gotAddr l, 8)]) (vars := fun _ => 0)
    (ret := ret) (ro := [1]) (sregions := [6648, 8]) (known := [(.rsp, .ptr 0 8)]) (labels := [(gotLabel l, 1)])
    (bounds := []) (aliases := []) ⟨rfl, rfl, trivial⟩ ⟨hrsp.trans (by rw [fbase_eq]; rfl), trivial⟩
    ⟨rfl, trivial⟩ trivial trivial).withKnownBytes ?_
  intro i hi
  show d.dmem.get? (gotAddr l + BitVec.ofNat 64 (0 + i)) = some (byteOf (Kraken.label! l).toBitVec i)
  rw [Nat.zero_add]
  exact bytes_of_wordOf got.1.1 got.1.2 i hi

/-- **A frame word that no write of a block covers is kept.** -/
theorem W_frame_block {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d') (hwf : env.WFRo)
    (hb : env.regions[0]? = some (frameLo m0, 6648)) (hnw : (frameLo m0).toNat + 6648 ≤ 2 ^ 64) {o : Nat}
    (ho : o + 8 ≤ 6640) (hw : ∀ w ∈ S'.mem, w.r = 0 ∧ (w.off + w.n ≤ 8 + o ∨ 16 + o ≤ w.off)) {x : BitVec 64}
    (h : W env.mem0 (fbase m0 + BitVec.ofNat 64 o) x) : W d'.dmem (fbase m0 + BitVec.ofNat 64 o) x :=
  W_of_get? h fun i hi => hm.get?_mem0_ro hwf fun ⟨w, hw', b, sz, hb', h1, h2⟩ => by
    obtain ⟨hr0, hle⟩ := hw w hw'
    rw [hr0, hb] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    rw [addr_add, ← frame_addr, Sym.toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega

omit [Kraken.Labels] in
/-- The pushed registers kept where each frame word from `6584` is. -/
theorem Pushed.keep {d d' : DataMem} (h : Pushed m0 d)
    (hk : ∀ o, 6584 ≤ o → o + 8 ≤ 6640 → ∀ x, W d (fbase m0 + BitVec.ofNat 64 o) x → W d' (fbase m0 + BitVec.ofNat 64 o) x) :
    Pushed m0 d' :=
  ⟨hk _ (by omega) (by omega) _ h.rbx, hk _ (by omega) (by omega) _ h.r12, hk _ (by omega) (by omega) _ h.r13,
    hk _ (by omega) (by omega) _ h.r14, hk _ (by omega) (by omega) _ h.r15, hk _ (by omega) (by omega) _ h.rbp⟩

/-- **A fresh byte is none of a callee's stack** at a call from the frame. -/
theorem fresh_not_scratch (c : Env0 rt S σ0 dim m0) {d : MachineData} (hrsp : rspOf d = frameLo m0) {Sc : Nat}
    (hSc : 6648 + Sc ≤ S) {q : BitVec 64} (hq : σ0.own q ∨ (m0.dmem.get? q).isNone) : ¬ scratch d Sc q := fun h => by
  have hr := c.rsp
  have hsc := scratch_sub (S' := Sc) (c := 6640) (by omega) (by omega) hrsp hr.1 h
  have hst := c.pre.1.1
  rcases hq with hq | hq
  · exact c.pre.1.2.2.2.1 q (scratch_scratchRet hsc) hq
  · unfold scratch at hsc
    obtain ⟨i, hi, rfl⟩ := addr_of_inRange hsc
    have := hst.2.2 i (by omega)
    simp_all

/-- **A fresh byte is none of the frame's.** -/
theorem fresh_not_frame (c : Env0 rt S σ0 dim m0) {q : BitVec 64} (hq : σ0.own q ∨ (m0.dmem.get? q).isNone)
    {j : Nat} (hj : j < 6648) : q ≠ frameLo m0 + BitVec.ofNat 64 j := fun he => by
  obtain ⟨hm, ho⟩ := c.frame_byte hj
  rw [he] at hq
  rcases hq with hq | hq
  · exact ho hq
  · simp_all

end

/-- **`memcpy`'s words**: a word of the source is the destination's at the same offset. -/
theorem W_copy {d d' : DataMem} {P B : BitVec 64} {n o : Nat} (hc : BytesAt d' P (NativeRustcX64.bytesOf d B n)) (ho : o + 8 ≤ n)
    {x : BitVec 64} (h : W d (B + BitVec.ofNat 64 o) x) : W d' (P + BitVec.ofNat 64 o) x := fun i hi => by
  rw [addr_add, hc (o + i) (by simp [NativeRustcX64.bytesOf]; omega)]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [← addr_add, h i hi]
  rfl

end

/-! ## The rows' `malloc` -/

@[expose] public section

section
variable [Kraken.Labels] [Host]

/-- **At the rows' `malloc`'s return** (`b20`), with the runtime at `σ`, at `σ1` before the call. -/
structure AM2 (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData) (σ1 : RtState)
    (B : BitVec 64) (σ : RtState) (st : MachineState) : Prop extends Core rt S σ0 dim m0 σ st.data where
  pc : st.pc = Host.addrOf (k + b20Offset)
  slotB : W st.data.dmem (fbase m0 + BitVec.ofNat 64 8) B
  s104 : W st.data.dmem (fbase m0 + BitVec.ofNat 64 104) (BitVec.ofNat 64 (dim + 1))
  blk : Blk σ0 m0 σ B (8 * dim)
  filled : Filled st.data.dmem B dim
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nOf dim)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (8 * nOf dim)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (8 * dim)
  r15 : reg st.data .r15 = reg m0 .rdi
  live1 : σ1.live = (B, 8 * dim) :: σ0.live
  res : MallocRes σ0 σ1 σ m0 (reg st.data .rax) (8 * nOf dim)

end

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {dim : Nat} {m0 : MachineData} {σ : RtState}
  {B : BitVec 64}

/-- **From `b18` to the rows' `malloc`'s return.** -/
theorem alloc2_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {Sc : Nat} (hmal : MallocSpec rt Sc)
    (hSc : 6648 + Sc ≤ S) {st : MachineState} (h : AtB18 k rt S σ0 dim m0 σ B st) :
    Eventually (step1 Host.exe) (fun s => ∃ σ', AM2 k rt S σ0 dim m0 σ B σ' s) st := by
  have hl := c.dim_le
  have hr := c.rsp
  have hS := c.hS
  have hlo := c.frameLo_toNat
  have hnw : (frameLo m0).toNat + 6648 ≤ 2 ^ 64 := (c.frame_ok h.traj).2
  have hn := nOf_ge dim (by omega) hl.1
  obtain ⟨hwf, hm⟩ := gotEnv_ok c h.traj h.rsp (l := "malloc") (by simp [runtimeSyms])
    (Host.addrOf (k + b19Offset + b19.length)).toBitVec
  have hdim : (gotEnv m0 st.data "malloc" (Host.addrOf (k + b19Offset + b19.length)).toBitVec).load 0 8 8 =
      BitVec.ofNat 64 dim := frame_load (o := 0) (by simpa using h.hdim)
  have hN : nS.eval (gotEnv m0 st.data "malloc" (Host.addrOf (k + b19Offset + b19.length)).toBitVec) =
      BitVec.ofNat 64 (nOf dim) := by
    show BinOp.apply .shr .W64 (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (Env.load _ 0 8 8) (BitVec.ofNat 64 1))
      (Env.load _ 0 8 8)) (BitVec.ofNat 64 1) = _
    rw [hdim]
    exact nS_eval dim (by omega)
  -- `b18`: `N ≠ 0`.
  refine exec_at_ro (b18_in_code.trans hp.1 (by simp [b18])) r18.run hwf (fun _ h => by rw [r18_exit] at h; cases h)
    h.pc hm fun s1 hm1 hpc1 => ?_
  rw [r18_exit] at hpc1
  simp only [PcOk] at hpc1
  rw [show (SBool.cmp .eq .W64 nS (.lit 0)).eval (gotEnv m0 st.data "malloc"
      (Host.addrOf (k + b19Offset + b19.length)).toBitVec) = false by
    show CmpOp.apply .eq .W64 (nS.eval _) (BitVec.ofNat 64 0) = false
    rw [hN]
    simp only [CmpOp.apply, low_W64, beq_eq_false_iff_ne, ne_eq]
    rw [ofNat_eq_iff (by omega) (by omega)]
    omega] at hpc1
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc1
  -- `b19`: `malloc(8 N)`.
  refine exec_at_ro (b19_in_code.trans hp.1 (by simp [b19])) r19.run hwf (fun _ _ => rfl)
    (by rw [hpc1, Nat.add_assoc, b18_next]) (by rw [r18_after]; exact hm1) fun s2 hm2 hpc2 => ?_
  rw [r19_exit] at hpc2
  obtain ⟨hbx, hdi, h14, hsp, hk, hmem⟩ := r19_out
  have hrsp2 : rspOf s2.data = frameLo m0 := (hm2.regs .rsp _ hsp).trans (by
    show frameLo m0 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  have hsame2 := same_of_writes hm2 hwf (L := 6640) rfl (by omega) (by rw [hmem]; decide)
  have ht2 : Traj rt S σ0 m0 σ s2.data.dmem :=
    traj_write h.traj c.entry hsame2 (hm2.kept_ro hwf) fun p hp => .inl (by
      unfold frameLo at hp
      exact inRange_sub_mono (by omega) (by omega) (by omega) hp)
  have wk : ∀ o, o + 8 ≤ 6640 → (o = 0 ∨ o = 8 ∨ 6584 ≤ o) → ∀ x,
      W st.data.dmem (fbase m0 + BitVec.ofNat 64 o) x → W s2.data.dmem (fbase m0 + BitVec.ofNat 64 o) x :=
    fun o ho ho' x hx => W_frame_block hm2 hwf rfl hnw ho (fun w hw => by
      rw [hmem] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> simp only [true_and] <;> omega) hx
  have hfr : ∀ j < 8 * dim, ¬ InRange (frameLo m0) 6640 (B + BitVec.ofNat 64 j) := fun j hj hin => by
    obtain ⟨t, ht, he⟩ := addr_of_inRange hin
    exact fresh_not_frame c (h.blk.fresh j hj) (j := t) (by omega) he
  have hfill2 : Filled s2.data.dmem B dim := fun j hj => W_keep (h.filled j hj) hsame2 fun i hi => by
    rw [addr_add]; exact hfr _ (by omega)
  have h104 : W s2.data.dmem (fbase m0 + BitVec.ofNat 64 104) (BitVec.ofNat 64 (dim + 1)) := by
    have := W_of_findWrite hm2 (r := 0) (n := 6648) rfl (off := 112) (by omega)
      (v := .bin .add .W64 (.load 0 8 8) (.lit 1)) (by rw [hmem]; decide)
    rw [show (Sym.bin .add .W64 (.load 0 8 8) (.lit 1)).eval (gotEnv m0 st.data "malloc"
      (Host.addrOf (k + b19Offset + b19.length)).toBitVec) = BitVec.ofNat 64 (dim + 1) by
        show BinOp.apply .add .W64 (Env.load _ 0 8 8) (BitVec.ofNat 64 1) = _
        rw [hdim]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [← BitVec.ofNat_add]] at this
    rwa [show frameLo m0 + BitVec.ofNat 64 112 = fbase m0 + BitVec.ofNat 64 104 from frame_addr m0 104] at this
  have hdi8 : (reg s2.data .rdi).toNat = 8 * nOf dim := by
    rw [show reg s2.data .rdi = _ from hm2.regs .rdi _ hdi]
    show (BinOp.apply .mul .W64 (nS.eval _) (BitVec.ofNat 64 8)).toNat = _
    rw [hN]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  refine call_then hpc2 (hmal σ) ⟨rtPre_call ht2 c.entry (S' := Sc) (c := 6640) (by omega) (by omega) hrsp2,
    by rw [hdi8]; omega, hm2.df.trans h.df⟩ fun s3 hpc3 hrsp3 ⟨⟨σ', hal⟩, hdf3⟩ => ?_
  have hpost := hal.1
  have hsv : ∀ r, calleeSaved r = true → reg s3.data r = reg s2.data r := hpost.1.1
  have hkl : KeepsLive σ σ' := fun b hb => by
    rcases hal.2.1 with ⟨-, h'⟩ | ⟨-, -, -, h'⟩ <;> rw [h'] <;> simp [hb]
  rw [hdi8] at hal
  refine .done _ ⟨σ', {
    rsp := by rw [hrsp3, hrsp2, fbase_eq]
    traj := traj_rt ht2 c.entry (by omega) (by omega) hrsp2 hpost hkl hal.2.2
    hdim := by
      have := W_rt_keep c ht2 hrsp2 hSc hpost (o := 0) (by omega)
        (by simpa using wk 0 (by omega) (.inl rfl) _ (by simpa using h.hdim))
      simpa using this
    pushed := Pushed.keep h.pushed fun o h1 h2 x hx =>
      W_rt_keep c ht2 hrsp2 hSc hpost h2 (wk o h2 (.inr (.inr h1)) x hx)
    df := hdf3
    pc := by rw [hpc3, Nat.add_assoc, b19_next]
    slotB := W_rt_keep c ht2 hrsp2 hSc hpost (by omega) (wk 8 (by omega) (.inr (.inl rfl)) _ h.slotB)
    s104 := W_rt_keep c ht2 hrsp2 hSc hpost (by omega) h104
    blk := { h.blk with live := hkl _ h.blk.live }
    filled := fun j hj => W_rt_keep_live ht2 hpost h.blk.live
      (fun _ _ q hq => by
        obtain ⟨t, ht', rfl⟩ := addr_of_inRange hq
        exact fresh_not_scratch c hrsp2 hSc (h.blk.fresh t ht'))
      (fun i hi => by
        have hb := h.blk.nowrap
        unfold NoWrap at hb
        rw [addr_add]; exact inRange_add (by omega) (by omega)) (hfill2 j hj)
    rbx := (hsv .rbx rfl).trans ((hm2.regs .rbx _ hbx).trans hN)
    r14 := (hsv .r14 rfl).trans ((hm2.regs .r14 _ h14).trans (by
      show BinOp.apply .mul .W64 (nS.eval _) (BitVec.ofNat 64 8) = _
      rw [hN]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, Nat.mul_comm]))
    r12 := (hsv .r12 rfl).trans ((hm2.regs .r12 _ (hk .r12 (by simp))).trans h.r12)
    r15 := (hsv .r15 rfl).trans ((hm2.regs .r15 _ (hk .r15 (by simp))).trans h.r15)
    live1 := h.live
    res := by
      rcases hal.2 with ⟨h0, hl'⟩ | ⟨h0, hh, hal', hl'⟩
      · exact .inl ⟨h0, hl'⟩
      · refine .inr ⟨h0, hh.2.1, fun i hi => ?_, hal', hl'⟩
        rcases (hh.2.2 i hi).1 with h' | h' | h'
        · exact ht2.own _ h'
        · exact .inr (unmapped_of_kept ht2.kept h')
        · exact h'.elim }⟩

end

end

/-! ## The basis copied -/

public section

theorem conds2 : ∀ d < 64, 1 ≤ d →
    ((!CmpOp.apply .ult .W64 (BitVec.ofNat 64 d) (BitVec.ofNat 64 (nOf d))) &&
      !CmpOp.apply .eq .W64 (BitVec.ofNat 64 d) (BitVec.ofNat 64 (nOf d))) = false ∧
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 d) (BitVec.ofNat 64 d)) (BitVec.ofNat 64 0) = false := by
  decide +kernel

end

@[expose] public section

section
variable [Kraken.Labels] [Host]

/-- **After the basis's copy** (`b26`): the rows' block `P` holds the basis in its first `dim` words. -/
structure AtB26 (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData) (σ : RtState)
    (B P : BitVec 64) (st : MachineState) : Prop extends Core rt S σ0 dim m0 σ st.data where
  pc : st.pc = Host.addrOf (k + b26Offset)
  slotB : W st.data.dmem (fbase m0 + BitVec.ofNat 64 8) B
  s104 : W st.data.dmem (fbase m0 + BitVec.ofNat 64 104) (BitVec.ofNat 64 (dim + 1))
  s440 : W st.data.dmem (fbase m0 + BitVec.ofNat 64 440) (BitVec.ofNat 64 (nOf dim))
  s448 : W st.data.dmem (fbase m0 + BitVec.ofNat 64 448) P
  blkB : Blk σ0 m0 σ B (8 * dim)
  blkP : Blk σ0 m0 σ P (8 * nOf dim)
  live : σ.live = (P, 8 * nOf dim) :: (B, 8 * dim) :: σ0.live
  filled : Filled st.data.dmem B dim
  copied : Filled st.data.dmem P dim
  rbx : reg st.data .rbx = P
  r12 : reg st.data .r12 = BitVec.ofNat 64 (8 * dim)
  r13 : reg st.data .r13 = 0#64
  r15 : reg st.data .r15 = reg m0 .rdi

end

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {dim : Nat} {m0 : MachineData} {σ1 σ : RtState}
  {B : BitVec 64}

/-- **From the rows' `malloc`'s return to `memcpy`'s**, or `handle_error` when the block is null. -/
theorem copy_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {Sc : Nat} (hmc : MemcpySpec Sc)
    (hSc : 6648 + Sc ≤ S) {st : MachineState} (h : AM2 k rt S σ0 dim m0 σ1 B σ st) :
    Eventually (step1 Host.exe) (fun s => (∃ P, AtB26 k rt S σ0 dim m0 σ B P s) ∨ AtStop s) st := by
  have hl := c.dim_le
  have hr := c.rsp
  have hS := c.hS
  have hlo := c.frameLo_toNat
  have hnw : (frameLo m0).toNat + 6648 ≤ 2 ^ 64 := (c.frame_ok h.traj).2
  have hn := nOf_ge dim (by omega) hl.1
  obtain ⟨hc22, hc23⟩ := conds2 dim (by omega) hl.1
  have hwf := frame_wf c h.traj
  -- `b20`: null?
  refine exec_at (b20_in_code.trans hp.1 (by simp [b20])) r20.run hwf (fun _ h => by rw [r20_exit] at h; cases h)
    h.pc (frame_match h.rsp) fun s1 hm1 hpc1 => ?_
  rw [r20_exit] at hpc1
  simp only [PcOk] at hpc1
  rw [show (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval (frameEnv m0 st.data) =
      decide (reg st.data .rax = 0) by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .rax) (reg st.data .rax)) (BitVec.ofNat 64 0) = _
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    exact beq_eq_decide _ _] at hpc1
  obtain ⟨hk1, hsp1, hmem1⟩ := r20_out
  have hd1 : s1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmem1
  have hrsp1 : rspOf s1.data = fbase m0 := (hm1.regs .rsp _ hsp1).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  by_cases hP0 : reg st.data .rax = 0
  · simp only [decide_eq_true hP0, ↓reduceIte] at hpc1
    have ht1 : Traj rt S σ0 m0 σ s1.data.dmem := hd1 ▸ h.traj
    refine exec_at (b140_in_code.trans hp.1 (by simp [b140])) stop2.run
      (frame_wf c ht1 (Host.addrOf (k + b140Offset + b140.length)).toBitVec) (fun _ _ => rfl)
      (hpc1.trans (hp.label label_110_at)) (frame_match hrsp1 _) fun s' _ hpc' => ?_
    rw [stop2_exit] at hpc'
    exact .done _ (.inr ⟨_, by simp [stopEntries], hpc'.1⟩)
  simp only [hP0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  set P := reg st.data .rax with hPdef
  obtain ⟨hPne, hPnw, hPfr, hPal, hlive⟩ : P ≠ 0 ∧ NoWrap P (8 * nOf dim) ∧
      (∀ i < 8 * nOf dim, σ0.own (P + BitVec.ofNat 64 i) ∨ (m0.dmem.get? (P + BitVec.ofNat 64 i)).isNone) ∧
      MallocAligned (8 * nOf dim) P ∧ σ.live = (P, 8 * nOf dim) :: σ1.live := by
    rcases h.res with ⟨h0, -⟩ | h'
    · exact absurd h0 hP0
    · exact h'
  rw [h.live1] at hlive
  have hblkP : Blk σ0 m0 σ P (8 * nOf dim) :=
    ⟨hPne, by omega, hPnw, hPfr, by rw [hlive]; exact List.mem_cons_self, hPal 3 (by omega) (by omega)⟩
  -- `b21`: R8.
  refine exec_at (b21_in_code.trans hp.1 (by simp [b21])) r21.run hwf (fun _ h => by rw [r21_exit] at h; cases h)
    (by rw [hpc1, Nat.add_assoc, b20_next]) (by rw [r20_after]; exact hm1) fun s2 hm2 hpc2 => ?_
  obtain ⟨h8, hk2, hsp2, hmem2⟩ := r21_out
  have hd2 : s2.data.dmem = st.data.dmem := hm2.dmem_eq hwf hmem2
  have hrsp2 : rspOf s2.data = fbase m0 := (hm2.regs .rsp _ hsp2).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  have ht2 : Traj rt S σ0 m0 σ s2.data.dmem := hd2 ▸ h.traj
  simp only [PcOk, r21_exit] at hpc2
  -- `b22` to `b24`: the vector; `dim ≤ N`, `dim ≠ 0`.
  have hwf2 := frame_wf c ht2
  have hdim2 : (frameEnv m0 s2.data).load 0 8 8 = BitVec.ofNat 64 dim := frame_load (o := 0) (by
    rw [hd2]; simpa using h.hdim)
  have hbx2 : reg s2.data .rbx = BitVec.ofNat 64 (nOf dim) := (hm2.regs .rbx _ (hk2 .rbx (by simp))).trans h.rbx
  refine exec_at (b22_in_code.trans hp.1 (by simp [b22])) r22.run hwf2 (fun _ h => by rw [r22_exit] at h; cases h)
    (by rw [hpc2, Nat.add_assoc, b21_next]) (frame_match hrsp2) fun s3 hm3 hpc3 => ?_
  rw [r22_exit] at hpc3
  simp only [PcOk] at hpc3
  rw [show (SBool.and (.not (.cmp .ult .W64 (.load 0 8 8) (.reg .rbx))) (.not (.cmp .eq .W64 (.load 0 8 8)
      (.reg .rbx)))).eval (frameEnv m0 s2.data) = false by
    show ((!CmpOp.apply .ult .W64 ((frameEnv m0 s2.data).load 0 8 8) (reg s2.data .rbx)) &&
      !CmpOp.apply .eq .W64 ((frameEnv m0 s2.data).load 0 8 8) (reg s2.data .rbx)) = false
    rw [hdim2, hbx2]; exact hc22] at hpc3
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc3
  refine exec_at (b23_in_code.trans hp.1 (by simp [b23])) r23.run hwf2 (fun _ h => by rw [r23_exit] at h; cases h)
    (by rw [hpc3, Nat.add_assoc, b22_next]) (by rw [r22_after]; exact hm3) fun s4 hm4 hpc4 => ?_
  rw [r23_exit] at hpc4
  simp only [PcOk] at hpc4
  rw [show (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 8 8) (.load 0 8 8)) (.lit 0)).eval (frameEnv m0 s2.data) =
      false by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((frameEnv m0 s2.data).load 0 8 8)
      ((frameEnv m0 s2.data).load 0 8 8)) (BitVec.ofNat 64 0) = false
    rw [hdim2]; exact hc23] at hpc4
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc4
  refine exec_at (b24_in_code.trans hp.1 (by simp [b24])) r24.run hwf2 (fun _ h => by rw [r24_exit] at h; cases h)
    (by rw [hpc4, Nat.add_assoc, b23_next]) (by rw [r23_after]; exact hm4) fun s5 hm5 hpc5 => ?_
  obtain ⟨h13, hk5, hsp5, hmem5⟩ := r24_out
  simp only [PcOk, r24_exit] at hpc5
  have hrsp5 : rspOf s5.data = fbase m0 := (hm5.regs .rsp _ hsp5).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  have hsame5 := same_of_writes hm5 hwf2.toWFRo (L := 6640) rfl (by omega) (by rw [hmem5]; decide)
  have ht5 : Traj rt S σ0 m0 σ s5.data.dmem :=
    traj_write ht2 c.entry hsame5 (hm5.kept_ro hwf2.toWFRo) fun p hp => .inl (by
      unfold frameLo at hp
      exact inRange_sub_mono (by omega) (by omega) (by omega) hp)
  have wk5 : ∀ o, o + 8 ≤ 6640 → (o + 8 ≤ 440 ∨ 464 ≤ o) → ∀ x,
      W s2.data.dmem (fbase m0 + BitVec.ofNat 64 o) x → W s5.data.dmem (fbase m0 + BitVec.ofNat 64 o) x :=
    fun o ho ho' x hx => W_frame_block hm5 hwf2.toWFRo rfl hnw ho (fun w hw => by
      rw [hmem5] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> simp only [true_and] <;> omega) hx
  have hfrB : ∀ j < 8 * dim, ¬ InRange (frameLo m0) 6640 (B + BitVec.ofNat 64 j) := fun j hj hin => by
    obtain ⟨t, ht, he⟩ := addr_of_inRange hin
    exact fresh_not_frame c (h.blk.fresh j hj) (j := t) (by omega) he
  have h440 : W s5.data.dmem (fbase m0 + BitVec.ofNat 64 440) (BitVec.ofNat 64 (nOf dim)) := by
    have := W_of_findWrite hm5 (r := 0) (n := 6648) rfl (off := 448) (by omega) (v := .reg .rbx)
      (by rw [hmem5]; decide)
    rw [show (Sym.reg .rbx).eval (frameEnv m0 s2.data) = _ from hbx2] at this
    exact (frame_addr m0 440 : frameLo m0 + BitVec.ofNat 64 448 = _) ▸ this
  have h448 : W s5.data.dmem (fbase m0 + BitVec.ofNat 64 448) P := by
    have := W_of_findWrite hm5 (r := 0) (n := 6648) rfl (off := 456) (by omega) (v := .reg .r8)
      (by rw [hmem5]; decide)
    rw [show (Sym.reg .r8).eval (frameEnv m0 s2.data) = P from hm2.regs .r8 _ h8] at this
    exact (frame_addr m0 448 : frameLo m0 + BitVec.ofNat 64 456 = _) ▸ this
  have hfill5 : Filled s5.data.dmem B dim := fun j hj => W_keep (show W s2.data.dmem _ _ by
      rw [hd2]; exact h.filled j hj) hsame5 fun i hi => by
    rw [addr_add]; exact hfrB _ (by omega)
  have hreg5 : ∀ r ∈ [Reg64.r8, .rbx, .rbp, .r12, .r14, .r15], reg s5.data r = reg s2.data r :=
    fun r hr => hm5.regs r _ (hk5 r hr)
  -- `b25`: `memcpy(P, B, 8 dim)`.
  obtain ⟨hwf6, hm6⟩ := gotEnv_ok c ht5 hrsp5 (l := "memcpy") (by simp [runtimeSyms])
    (Host.addrOf (k + b25Offset + b25.length)).toBitVec
  refine exec_at_ro (b25_in_code.trans hp.1 (by simp [b25])) r25.run hwf6 (fun _ _ => rfl)
    (by rw [hpc5, Nat.add_assoc, b24_next]) hm6 fun s6 hm6' hpc6 => ?_
  rw [r25_exit] at hpc6
  obtain ⟨hbx6, hdx6, hsi6, hdi6, hsp6, hk6, hmem6⟩ := r25_out
  have hrsp6 : rspOf s6.data = frameLo m0 := (hm6'.regs .rsp _ hsp6).trans (by
    show frameLo m0 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  have hsame6 := same_of_writes hm6' hwf6 (L := 6640) rfl (by omega) (by rw [hmem6]; decide)
  have ht6 : Traj rt S σ0 m0 σ s6.data.dmem :=
    traj_write ht5 c.entry hsame6 (hm6'.kept_ro hwf6) fun p hp => .inl (by
      unfold frameLo at hp
      exact inRange_sub_mono (by omega) (by omega) (by omega) hp)
  have wk6 : ∀ o, o + 8 ≤ 6640 → ∀ x,
      W s5.data.dmem (fbase m0 + BitVec.ofNat 64 o) x → W s6.data.dmem (fbase m0 + BitVec.ofNat 64 o) x :=
    fun o ho x hx => W_frame_block hm6' hwf6 rfl hnw ho (fun w hw => by
      rw [hmem6] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl
      simp only [true_and]
      omega) hx
  have hfill6 : Filled s6.data.dmem B dim := fun j hj => W_keep (hfill5 j hj) hsame6 fun i hi => by
    rw [addr_add]; exact hfrB _ (by omega)
  have hdi : reg s6.data .rdi = P := by
    rw [show reg s6.data .rdi = _ from hm6'.regs .rdi _ hdi6]
    show BinOp.apply .add .W64 (reg s5.data .r8) (BinOp.apply .mul .W64 (reg s5.data .r13) (BitVec.ofNat 64 8)) = P
    rw [hreg5 .r8 (by simp), show reg s2.data .r8 = P from hm2.regs .r8 _ h8,
      show reg s5.data .r13 = 0#64 from hm5.regs .r13 _ h13]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.zero_mul, BitVec.add_zero]
  have hsi : reg s6.data .rsi = B := (hm6'.regs .rsi _ hsi6).trans (frame_load (o := 8)
    (wk5 8 (by omega) (.inl (by omega)) _ (hd2 ▸ h.slotB)))
  have hdx : reg s6.data .rdx = BitVec.ofNat 64 (8 * dim) :=
    (hm6'.regs .rdx _ hdx6).trans ((hreg5 .r12 (by simp)).trans ((hm2.regs .r12 _ (hk2 .r12 (by simp))).trans h.r12))
  have hdxn : (reg s6.data .rdx).toNat = 8 * dim := by
    rw [hdx, BitVec.toNat_ofNat]; omega
  have hPnw' := hPnw
  unfold NoWrap at hPnw'
  have hBnw := h.blk.nowrap
  unfold NoWrap at hBnw
  have hfreshP : ∀ q, InRange P (8 * dim) q → σ0.own q ∨ (m0.dmem.get? q).isNone := fun q hq => by
    obtain ⟨t, ht', rfl⟩ := addr_of_inRange hq
    exact hPfr t (by omega)
  have hlive6 : (P, 8 * nOf dim) :: (B, 8 * dim) :: σ0.live = σ.live := hlive.symm
  have hPB : Apart P (8 * nOf dim) B (8 * dim) := by
    have := ht6.live.2.1
    unfold LiveDisjoint at this
    rw [← hlive6] at this
    exact List.rel_of_pairwise_cons this List.mem_cons_self
  have hst := rtPre_call ht6 c.entry (S' := Sc) (c := 6640) (by omega) (by omega) hrsp6
  have hst0 := rtPre_call ht6 c.entry (S' := 0) (c := 6640) (by omega) (by omega) hrsp6
  have hpre : MemcpyPre s6.data := by
    show StackOk s6.data 0 ∧ _
    rw [hdi, hsi, hdxn]
    refine ⟨hst0.1, fun i hi => ?_, fun i hi => ?_, by unfold NoWrap; omega, by unfold NoWrap; omega,
      by unfold Apart at hPB ⊢; omega, ?_⟩
    · exact hblkP.mapped ht6 i (by omega)
    · exact h.blk.mapped ht6 i (by omega)
    · rw [hrsp6]
      exact Or.symm (apart_fresh (n := 8 * dim) (by unfold NoWrap; omega) (by unfold NoWrap; omega) (by omega)
        (by decide) (fun i hi => hPfr i (by omega)) fun i hi => c.frame_byte (by omega))
  have hdf6 : s6.data.df = false := by
    rw [hm6'.df]; show s5.data.df = false
    rw [hm5.df]; show s2.data.df = false
    rw [hm2.df]; exact h.df
  refine call_then hpc6 hmc ⟨hpre, hst.1, hdf6⟩
    fun s7 hpc7 hrsp7 ⟨hu, hdf7⟩ => ?_
  have hQ : ∀ d'', MemcpyPost s6.data d'' → SameOutside s6.data.dmem d''.dmem (InRange P (8 * dim)) :=
    fun d'' hq => by have := hq.2.2.1; rwa [hdi, hdxn] at this
  have hG : ∀ p, InRange P (8 * dim) p → (σ0.own p ∨ (m0.dmem.get? p).isNone) ∧ ∃ b ∈ σ.live, InRange b.1 b.2 p :=
    fun p hp => ⟨hfreshP p hp, _, hblkP.live, by
      obtain ⟨t, ht', rfl⟩ := addr_of_inRange hp
      exact inRange_add (by omega) (by omega)⟩
  have hGf : ∀ j < 6648, ¬ InRange P (8 * dim) (frameLo m0 + BitVec.ofNat 64 j) := fun j hj hin =>
    fresh_not_frame c (hfreshP _ hin) hj rfl
  obtain ⟨⟨dx, hq, hsx⟩, hk7⟩ := hu
  have hkeep : ∀ p, ¬ scratch s6.data Sc p → ¬ InRange P (8 * dim) p → s7.data.dmem.get? p = s6.data.dmem.get? p :=
    fun p h1 h2 => (hsx p h1).trans (hQ _ hq p h2)
  have hcopy : BytesAt s7.data.dmem P (NativeRustcX64.bytesOf s6.data.dmem B (8 * dim)) := by
    have := hq.2.1
    rw [hdi, hsi, hdxn] at this
    intro t ht'
    rw [hsx _ (fresh_not_scratch c hrsp6 hSc (hfreshP _ (inRange_add (by simpa [NativeRustcX64.bytesOf] using ht')
      (by omega))))]
    exact this t ht'
  have hsv : ∀ r, calleeSaved r = true → reg s7.data r = reg s6.data r := hq.2.2.2.1
  have wk7 : ∀ o, o + 8 ≤ 6640 → ∀ x,
      W s6.data.dmem (fbase m0 + BitVec.ofNat 64 o) x → W s7.data.dmem (fbase m0 + BitVec.ofNat 64 o) x :=
    fun o ho x hx => W_libc_keep c hrsp6 hSc ⟨⟨dx, hq, hsx⟩, hk7⟩ hQ hGf ho hx
  refine .done _ (.inl ⟨P, {
    rsp := by rw [hrsp7, hrsp6, fbase_eq]
    traj := traj_libc c ht6 hrsp6 hSc ⟨⟨dx, hq, hsx⟩, hk7⟩ hQ hG
    hdim := by
      have := wk7 0 (by omega) _ (wk6 0 (by omega) _ (wk5 0 (by omega) (.inl (by omega)) _
        (by rw [hd2]; simpa using h.hdim)))
      simpa using this
    pushed := Pushed.keep (hd2 ▸ h.pushed) fun o h1 h2 x hx =>
      wk7 o h2 x (wk6 o h2 x (wk5 o h2 (.inr (by omega)) x hx))
    df := hdf7
    pc := by rw [hpc7, Nat.add_assoc, b25_next]
    slotB := wk7 8 (by omega) _ (wk6 8 (by omega) _ (wk5 8 (by omega) (.inl (by omega)) _ (hd2 ▸ h.slotB)))
    s104 := wk7 104 (by omega) _ (wk6 104 (by omega) _ (wk5 104 (by omega) (.inl (by omega)) _ (hd2 ▸ h.s104)))
    s440 := wk7 440 (by omega) _ (wk6 440 (by omega) _ h440)
    s448 := wk7 448 (by omega) _ (wk6 448 (by omega) _ h448)
    blkB := h.blk
    blkP := hblkP
    live := hlive
    filled := fun j hj => W_of_get? (hfill6 j hj) fun i hi => hkeep _
      (fresh_not_scratch c hrsp6 hSc (by rw [addr_add]; exact h.blk.fresh _ (by omega)))
      (fun hin => by
        rw [addr_add] at hin
        exact Apart.not_inRange (i := 8 * j + i) hPB.symm hBnw hPnw' (by omega) (by
          unfold InRange at hin ⊢
          omega))
    copied := fun j hj => W_copy hcopy (by omega) (hfill6 j hj)
    rbx := (hsv .rbx rfl).trans ((hm6'.regs .rbx _ hbx6).trans ((hreg5 .r8 (by simp)).trans (hm2.regs .r8 _ h8)))
    r12 := (hsv .r12 rfl).trans ((hm6'.regs .r12 _ (hk6 .r12 (by simp))).trans ((hreg5 .r12 (by simp)).trans
      ((hm2.regs .r12 _ (hk2 .r12 (by simp))).trans h.r12)))
    r13 := (hsv .r13 rfl).trans ((hm6'.regs .r13 _ (hk6 .r13 (by simp))).trans (hm5.regs .r13 _ h13))
    r15 := (hsv .r15 rfl).trans ((hm6'.regs .r15 _ (hk6 .r15 (by simp))).trans ((hreg5 .r15 (by simp)).trans
      ((hm2.regs .r15 _ (hk2 .r15 (by simp))).trans h.r15))) }⟩)

end

end

end ProverAsm.Commit.X64.Standard
