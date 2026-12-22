module

public import ProverAsm.Commit.X64.StandardRo

/-!
# `standard`'s basis: the 4-wide loop

From `b13` (`.LBB615_12`) with the first `i` words written, `i` a multiple of four below `dim & 60`: `b13` sets up
the lanes `i .. i + 3`, `1` and `4` from `.LCPI615_12` to `.LCPI615_14`; the loop `b14` writes four words
`1 << j` an iteration (`l14_step`, `loop14`) up to `dim & 60`; `b15` goes to `b18` when that is `dim`, else to the
scalar loop (`b15_ok`). `b13_ok` puts them together.
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64

/-! ## Numbers below 64 -/

public section

theorem and60 : ∀ d < 64, d &&& 60 ≤ d ∧ (d &&& 60) % 4 = 0 ∧ d < (d &&& 60) + 4 := by decide

theorem and_W32 : ∀ d < 64, ∀ x ∈ [48, 60], BinOp.apply .and .W32 (BitVec.ofNat 64 d) (BitVec.ofNat 64 x) =
    BitVec.ofNat 64 (d &&& x) := by decide +kernel

theorem or_lane : ∀ i < 64, i % 4 = 0 → ∀ t < 4,
    BinOp.apply .or .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 t) = BitVec.ofNat 64 (i + t) := by decide +kernel

theorem ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl; rfl

theorem vlaneAt_map_range {f : Nat → Sym} {n t : Nat} (ht : t < n) : vlaneAt ((List.range n).map f) t = f t := by
  simp [vlaneAt, ht]

end

/-! ## The 4-wide loop -/

@[expose] public section

section
variable [Kraken.Labels] [Host]

variable (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData) (σ : RtState)
  (B : BitVec 64)

/-- **The 4-wide loop's head** (`b14`) from word `j`: lanes `j .. j + 3` in YMM0, `1` in YMM1, `4` in YMM2. -/
structure L14 (j : Nat) (st : MachineState) : Prop extends FillSt rt S σ0 dim m0 σ B st.data where
  pc : st.pc = Host.addrOf (k + b14Offset)
  rcx : reg st.data .rcx = BitVec.ofNat 64 j
  rax : reg st.data .rax = BitVec.ofNat 64 (dim &&& 60)
  rdx : reg st.data .rdx = B
  mm0 : ∀ t < 4, lane64 (st.data.zmms.get512 .mm0) t = BitVec.ofNat 64 (j + t)
  mm1 : ∀ t < 4, lane64 (st.data.zmms.get512 .mm1) t = BitVec.ofNat 64 1
  mm2 : ∀ t < 4, lane64 (st.data.zmms.get512 .mm2) t = BitVec.ofNat 64 4
  filled : Filled st.data.dmem B j
  j4 : j % 4 = 0
  lt : j + 4 ≤ dim &&& 60

/-- **After the 4-wide loop** (`b15`): the first `dim & 60` words written. -/
structure AtB15 (st : MachineState) : Prop extends FillSt rt S σ0 dim m0 σ B st.data where
  pc : st.pc = Host.addrOf (k + b15Offset)
  rax : reg st.data .rax = BitVec.ofNat 64 (dim &&& 60)
  filled : Filled st.data.dmem B (dim &&& 60)

/-- **At `b13`** (`.LBB615_12`): the first `i` words written, `i` in RAX. -/
structure AtB13 (i : Nat) (st : MachineState) : Prop extends FillSt rt S σ0 dim m0 σ B st.data where
  pc : st.pc = Host.addrOf (k + b13Offset)
  rax : reg st.data .rax = BitVec.ofNat 64 i
  filled : Filled st.data.dmem B i
  i4 : i % 4 = 0
  lt : i + 4 ≤ dim &&& 60

end

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {dim : Nat} {m0 : MachineData} {σ : RtState}
  {B : BitVec 64}

/-- **An iteration of the 4-wide loop**: words `j .. j + 3` written, then the head again or `b15`. -/
theorem l14_step (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {j : Nat} {st : MachineState}
    (h : L14 k rt S σ0 dim m0 σ B j st) :
    Eventually (step1 Host.exe)
      (fun s => AtB15 k rt S σ0 dim m0 σ B s ∨ L14 k rt S σ0 dim m0 σ B (j + 4) s) st := by
  have hl := c.dim_le
  have hlt := h.lt
  have hj4 := h.j4
  have h60 := and60 dim (by omega)
  have hnw := h.blk.nowrap
  unfold NoWrap at hnw
  have hwf := window_wf h.blk h.traj (o := 8 * j) (n := 32) (by omega)
  have hm0 : Match (Env.ofMachine st.data [(B + BitVec.ofNat 64 (8 * j), 32)]) (init [32] [] [] [] [(x14, 0, 0)])
      st.data :=
    match_ofMachine (sregions := [32]) (known := []) (labels := []) (bounds := []) (aliases := [(x14, 0, 0)])
      ⟨rfl, trivial⟩ trivial trivial trivial ⟨by
        show reg st.data .rdx + reg st.data .rcx * BitVec.ofNat 64 8 = B + BitVec.ofNat 64 (8 * j) + BitVec.ofInt 64 0
        rw [h.rdx, h.rcx, ← BitVec.ofNat_mul, Nat.mul_comm, show BitVec.ofInt 64 0 = 0#64 from rfl,
          BitVec.add_zero], trivial⟩
  have hm : Match (Env.ofMachine st.data [(B + BitVec.ofNat 64 (8 * j), 32)]) loop4S st.data :=
    ((hm0.withVReg .mm0 (vecOk_vin' rfl)).withVReg .mm1 (vecOk_vin' rfl)).withVReg .mm2 (vecOk_vin' rfl)
  refine exec_at (b14_in_code.trans hp.1 (by simp [b14])) l14.run hwf (fun _ h => by rw [l14_exit] at h; cases h)
    h.pc hm fun st' hm' hpc' => ?_
  obtain ⟨hcx, hk, hv0, hv1, hv2, hmem⟩ := l14_out
  have hreg : ∀ r ∈ [Reg64.rax, .rdx, .rsp, .rbx, .rbp, .r12, .r13, .r14, .r15], reg st'.data r = reg st.data r :=
    fun r hr => hm'.regs r _ (hk r hr)
  have hs := same_window hm' hwf.toWFRo rfl (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega)
    (by rw [hmem]; decide)
  have hF := h.window c (o := 8 * j) (n := 32) (by omega) hs (hm'.kept_ro hwf.toWFRo)
    ((hreg .rsp (by simp)).trans h.rsp) hm'.df fun r hr => hreg r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hw : ∀ t < 4, W st'.data.dmem (B + BitVec.ofNat 64 (8 * (j + t))) (1#64 <<< (j + t)) := by
    intro t ht
    have := W_of_findWrite hm' (b := B + BitVec.ofNat 64 (8 * j)) (off := 8 * t) rfl (by omega) (l14_words t ht)
    have hv : (shl4 t).eval (Env.ofMachine st.data [(B + BitVec.ofNat 64 (8 * j), 32)]) = 1#64 <<< (j + t) := by
      show (if CmpOp.apply .ult .W64 (lane64 (st.data.zmms.get512 .mm0) t) (BitVec.ofNat 64 64) = true then
        BinOp.apply .shl .W64 (lane64 (st.data.zmms.get512 .mm1) t) (lane64 (st.data.zmms.get512 .mm0) t)
        else BitVec.ofNat 64 0) = _
      have hc : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (j + t)) (BitVec.ofNat 64 64) = true := by
        show BitVec.ult (BitVec.ofNat 64 (j + t)) (BitVec.ofNat 64 64) = true
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
        omega
      rw [h.mm0 t ht, h.mm1 t ht, hc]
      simp only [↓reduceIte]
      rw [show BitVec.ofNat 64 1 = 1#64 from rfl, shl_one _ (by omega)]
    rwa [hv, addr_add, ← Nat.mul_add] at this
  have hfill : Filled st'.data.dmem B (j + 4) := by
    intro j' hj'
    rcases Nat.lt_or_ge j' j with hj | hj
    · exact W_keep (h.filled j' hj) hs (word_apart (N := 8 * dim) hnw hj (by omega) (by omega))
    · have := hw (j' - j) (by omega)
      rwa [show j + (j' - j) = j' by omega] at this
  have hrax : reg st'.data .rax = BitVec.ofNat 64 (dim &&& 60) := (hreg .rax (by simp)).trans h.rax
  rw [l14_exit] at hpc'
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64] at hpc'
  change st'.pc = if (!(reg st.data .rax == BitVec.ofNat 64 4 + reg st.data .rcx)) = true then _ else _ at hpc'
  rw [h.rax, h.rcx, ← BitVec.ofNat_add] at hpc'
  by_cases hd : dim &&& 60 = 4 + j
  · have he : (BitVec.ofNat 64 (dim &&& 60) == BitVec.ofNat 64 (4 + j)) = true := by rw [hd]; simp
    rw [he] at hpc'
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
    exact .done _ (.inl { hF with
      pc := by rw [hpc', Nat.add_assoc, b14_next]
      rax := hrax
      filled := by rw [hd, Nat.add_comm]; exact hfill })
  · refine .done _ (.inr ?_)
    have he : (BitVec.ofNat 64 (dim &&& 60) == BitVec.ofNat 64 (4 + j)) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      rw [ofNat_eq_iff (by omega) (by omega)]
      exact hd
    rw [he] at hpc'
    simp only [Bool.not_false, ↓reduceIte] at hpc'
    exact { hF with
      pc := hpc'.trans (hp.label label_13_at)
      rcx := by
        rw [show reg st'.data .rcx = _ from hm'.regs .rcx _ hcx]
        show BitVec.ofNat 64 4 + reg st.data .rcx = _
        rw [h.rcx, ← BitVec.ofNat_add, Nat.add_comm]
      rax := hrax
      rdx := (hreg .rdx (by simp)).trans h.rdx
      mm0 := fun t ht => by
        rw [lane_lit hm' hv0 (by omega), vlaneAt_map_range ht]
        show lane64 (st.data.zmms.get512 .mm0) t + lane64 (st.data.zmms.get512 .mm2) t = _
        rw [h.mm0 t ht, h.mm2 t ht, ← BitVec.ofNat_add]
        congr 1
        omega
      mm1 := fun t ht => (lane_kept hm' hv1 (by omega)).trans (h.mm1 t ht)
      mm2 := fun t ht => (lane_kept hm' hv2 (by omega)).trans (h.mm2 t ht)
      filled := hfill
      j4 := by omega
      lt := by omega }

/-- **From `b15`**: to `b18` when `dim & 60` is `dim`, else the scalar loop. -/
theorem b15_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {st : MachineState}
    (h : AtB15 k rt S σ0 dim m0 σ B st) : Eventually (step1 Host.exe) (AtB18 k rt S σ0 dim m0 σ B) st := by
  have hl := c.dim_le
  have h60 := and60 dim (by omega)
  have hwf := frame_wf c h.traj
  refine exec_at (b15_in_code.trans hp.1 (by simp [b15])) f15.run hwf (fun _ h => by rw [f15_exit] at h; cases h)
    h.pc (frame_match h.rsp) fun st' hm' hpc' => ?_
  obtain ⟨hk, hmem⟩ := f15_out
  have hreg : ∀ r ∈ [Reg64.rax, .rbx, .rbp, .r12, .r13, .r14, .r15], reg st'.data r = reg st.data r :=
    fun r hr => hm'.regs r _ (hk r hr)
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
  have hrsp : rspOf st'.data = fbase m0 := (hm'.regs .rsp _ frame_rsp.2.2.2.2.2.2.2.2.2.2.2.1).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  have hF : FillSt rt S σ0 dim m0 σ B st'.data := {
    rsp := hrsp
    traj := hd ▸ h.traj
    hdim := hd ▸ h.hdim
    pushed := hd ▸ h.pushed
    df := hm'.df.trans h.df
    slotB := hd ▸ h.slotB
    blk := h.blk
    live := h.live
    r12 := (hreg .r12 (by simp)).trans h.r12
    r15 := (hreg .r15 (by simp)).trans h.r15
    rbx := (hreg .rbx (by simp)).trans h.rbx
    rbp := (hreg .rbp (by simp)).trans h.rbp
    r13 := (hreg .r13 (by simp)).trans h.r13
    r14 := (hreg .r14 (by simp)).trans h.r14 }
  rw [f15_exit] at hpc'
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hpc'
  change st'.pc = if (frameEnv m0 st.data).load 0 8 8 == reg st.data .rax then _ else _ at hpc'
  rw [frame_load (o := 0) (by simpa using h.hdim), h.rax] at hpc'
  by_cases he : dim = dim &&& 60
  · rw [← he] at hpc'
    simp only [beq_self_eq_true, ↓reduceIte] at hpc'
    exact .done _ { hF with
      pc := hpc'.trans (hp.label label_17_at)
      filled := by rw [he]; exact hd ▸ h.filled }
  · have hne : (BitVec.ofNat 64 dim == BitVec.ofNat 64 (dim &&& 60)) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      rw [ofNat_eq_iff (by omega) (by omega)]
      exact he
    rw [hne] at hpc'
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc'
    exact b16_ok hp c (i := dim &&& 60) { hF with
      pc := by rw [hpc', Nat.add_assoc, b15_next]
      rax := (hreg .rax (by simp)).trans h.rax
      filled := hd ▸ h.filled
      lt := by omega }

/-- **The 4-wide loop** from its head, then `b15`. -/
theorem loop14 (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {j : Nat} {st : MachineState}
    (h : L14 k rt S σ0 dim m0 σ B j st) : Eventually (step1 Host.exe) (AtB18 k rt S σ0 dim m0 σ B) st := by
  refine Eventually.bind (Sym.loop (Q := AtB15 k rt S σ0 dim m0 σ B)
    (fun n s => ∃ j, n = (dim &&& 60) - j ∧ L14 k rt S σ0 dim m0 σ B j s) (fun n s ⟨j, hn, hI⟩ => ?_)
    ⟨j, rfl, h⟩) fun s hs => b15_ok hp c hs
  refine Eventually.mono (l14_step hp c hI) fun s hs => ?_
  rcases hs with hs | hs
  · exact .inl hs
  · exact .inr ⟨(dim &&& 60) - (j + 4), by have := hI.lt; omega, j + 4, rfl, hs⟩

/-- `FillSt` across a block that writes no memory. -/
theorem FillSt.same {d d' : MachineData} (hf : FillSt rt S σ0 dim m0 σ B d) (hd : d'.dmem = d.dmem)
    (hrsp : rspOf d' = fbase m0) (hdf : d'.df = d.df)
    (hregs : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg d' r = reg d r) : FillSt rt S σ0 dim m0 σ B d' where
  rsp := hrsp
  traj := hd ▸ hf.traj
  hdim := hd ▸ hf.hdim
  pushed := hd ▸ hf.pushed
  df := hdf.trans hf.df
  slotB := hd ▸ hf.slotB
  blk := hf.blk
  live := hf.live
  r12 := (hregs .r12 (by simp)).trans hf.r12
  r15 := (hregs .r15 (by simp)).trans hf.r15
  rbx := (hregs .rbx (by simp)).trans hf.rbx
  rbp := (hregs .rbp (by simp)).trans hf.rbp
  r13 := (hregs .r13 (by simp)).trans hf.r13
  r14 := (hregs .r14 (by simp)).trans hf.r14

/-- **From `b13`**: the set-up of the 4-wide loop, the loop, then `b15`. -/
theorem b13_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {i : Nat} {st : MachineState}
    (h : AtB13 k rt S σ0 dim m0 σ B i st) : Eventually (step1 Host.exe) (AtB18 k rt S σ0 dim m0 σ B) st := by
  have hl := c.dim_le
  have h60 := and60 dim (by omega)
  have hlt := h.lt
  have hi4 := h.i4
  have hwf : (roEnv st.data [(frameLo m0, 6648)] setup4Tables).WFRo :=
    roEnv_wf c h.traj (fun _ ht => List.mem_of_mem_drop (List.mem_of_mem_take ht))
      (fun e he => by rw [List.mem_singleton.mp he]; exact c.frame_wrOk h.traj) (List.pairwise_singleton _ _)
  have hm0 : Match (roEnv st.data [(frameLo m0, 6648)] setup4Tables)
      (initRo [1, 2, 3] [6648, 32, 8, 8] [(.rsp, .ptr 0 8)]
        [(".LCPI615_12", 1), (".LCPI615_13", 2), (".LCPI615_14", 3)] [alignFact 1 32]) st.data :=
    match_ofMachine_ro (m := st.data) (regions := [(frameLo m0, 6648)] ++ tableRegions setup4Tables)
      (vars := fun _ => 0) (ret := 0) (ro := [1, 2, 3]) (sregions := [6648, 32, 8, 8]) (known := [(.rsp, .ptr 0 8)])
      (labels := [(".LCPI615_12", 1), (".LCPI615_13", 2), (".LCPI615_14", 3)]) (bounds := [alignFact 1 32])
      (aliases := []) (regionsOk_tables (ws := [6648]) rfl (by decide +kernel))
      ⟨h.rsp.trans (by rw [fbase_eq]; rfl), trivial⟩ ⟨rfl, rfl, rfl, trivial⟩
      ⟨align_bound (c.align32 h.traj (List.getElem_mem (l := standardTables) (n := 12) (by decide)) (by decide)),
        trivial⟩ trivial
  have hm : Match (roEnv st.data [(frameLo m0, 6648)] setup4Tables) setup4S st.data :=
    match_kw (r := 3) (ws := [4]) (match_kw (r := 2) (ws := [1]) (match_kw (r := 1) (ws := [0, 1, 2, 3]) hm0
      rfl (c.table h.traj (List.getElem_mem (l := standardTables) (n := 12) (by decide))).1 (by decide +kernel))
      rfl (c.table h.traj (List.getElem_mem (l := standardTables) (n := 13) (by decide))).1 (by decide +kernel))
      rfl (c.table h.traj (List.getElem_mem (l := standardTables) (n := 14) (by decide))).1 (by decide +kernel)
  refine exec_at_ro (b13_in_code.trans hp.1 (by simp [b13])) f13.run hwf (fun _ h => by rw [f13_exit] at h; cases h)
    h.pc hm fun st' hm' hpc' => ?_
  obtain ⟨hax, hcx, hdx, hk, hv0, hv1, hv2, hmem⟩ := f13_out
  have hreg : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st'.data r = reg st.data r :=
    fun r hr => hm'.regs r _ (hk r hr)
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq_ro hwf hmem
  have hrsp : rspOf st'.data = fbase m0 := (hm'.regs .rsp _ frame_rsp.2.2.2.2.2.2.2.2.2.2.1).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  have hF := h.same hd hrsp hm'.df hreg
  have hdim : (roEnv st.data [(frameLo m0, 6648)] setup4Tables).load 0 8 8 = BitVec.ofNat 64 dim :=
    frame_load (o := 0) (by simpa using h.hdim)
  simp only [PcOk, f13_exit] at hpc'
  refine loop14 hp c (j := i) { hF with
    pc := by rw [hpc', Nat.add_assoc, b13_next]
    rcx := (hm'.regs .rcx _ hcx).trans h.rax
    rax := by
      refine (hm'.regs .rax _ hax).trans ?_
      show BinOp.apply .and .W32 ((roEnv st.data [(frameLo m0, 6648)] setup4Tables).load 0 8 8) (BitVec.ofNat 64 60) = _
      rw [hdim]
      exact and_W32 dim (by omega) 60 (by simp)
    rdx := (hm'.regs .rdx _ hdx).trans (frame_load (o := 8) h.slotB)
    mm0 := fun t ht => by
      rw [lane_lit hm' hv0 (by omega)]
      have hr : (Sym.reg .rax).eval (roEnv st.data [(frameLo m0, 6648)] setup4Tables) = BitVec.ofNat 64 i := h.rax
      match t, ht with
      | 0, _ => exact hr
      | 1, _ => exact (congrArg (BinOp.apply .or .W64 · _) hr).trans (or_lane i (by omega) hi4 1 (by decide))
      | 2, _ => exact (congrArg (BinOp.apply .or .W64 · _) hr).trans (or_lane i (by omega) hi4 2 (by decide))
      | 3, _ => exact (congrArg (BinOp.apply .or .W64 · _) hr).trans (or_lane i (by omega) hi4 3 (by decide))
    mm1 := fun t ht => by
      rw [lane_lit hm' hv1 (by omega)]
      match t, ht with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    mm2 := fun t ht => by
      rw [lane_lit hm' hv2 (by omega)]
      match t, ht with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    filled := hd ▸ h.filled
    j4 := hi4
    lt := hlt }

end

end

end ProverAsm.Commit.X64.Standard
