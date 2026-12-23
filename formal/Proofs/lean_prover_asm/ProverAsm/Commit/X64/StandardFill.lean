module

public import ProverAsm.Commit.X64.StandardFillExec

/-!
# `standard`'s basis

From the basis's `malloc` (`AM1`) to `.LBB615_17` (`b18`) with the block holding `1 << j` for `j < dim`
(`AtB18`), or to `handle_error` when the allocation failed. `FillSt` is what holds along the way: `Core`, the block
at `8(%rsp)`, live, and the callee-saved registers `standard` has not touched.

- `b16_ok`: the scalar loop (`b17`) from `i`;
- `b13_ok`: the 4-wide loop (`b14`) from `i`, then `b15` and the scalar loop;
- `b8_ok`: the unrolled stores (`b8` to `b10`), then `b11`, `b12`;
- `fill_ok`: from `malloc`'s return.
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64

@[expose] public section

/-- The block's first `i` words are the basis's, `1 << j`. -/
def Filled (d : DataMem) (B : BitVec 64) (i : Nat) : Prop := ∀ j < i, W d (B + BitVec.ofNat 64 (8 * j)) (1#64 <<< j)

section
variable [Kraken.Labels]

/-- **Along the basis**: `Core`, the block `B` at `8(%rsp)`, live, and the callee-saved registers. -/
structure FillSt (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData) (σ : RtState)
    (B : BitVec 64) (d : MachineData) : Prop extends Core rt S σ0 dim m0 σ d where
  slotB : W d.dmem (fbase m0 + BitVec.ofNat 64 8) B
  blk : Blk σ0 m0 σ B (8 * dim)
  live : σ.live = (B, 8 * dim) :: σ0.live
  r12 : reg d .r12 = BitVec.ofNat 64 (8 * dim)
  r15 : reg d .r15 = reg m0 .rdi
  rbx : reg d .rbx = reg m0 .rbx
  rbp : reg d .rbp = reg m0 .rbp
  r13 : reg d .r13 = reg m0 .r13
  r14 : reg d .r14 = reg m0 .r14

variable [Host]

/-- **The basis written**, at `b18`. -/
structure AtB18 (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData) (σ : RtState)
    (B : BitVec 64) (st : MachineState) : Prop extends FillSt rt S σ0 dim m0 σ B st.data where
  pc : st.pc = Host.addrOf (k + b18Offset)
  filled : Filled st.data.dmem B dim

end

end

/-! ## Vector registers -/

public section

section
variable [Kraken.Labels]

/-- The atoms of a vector register are its lanes, in any environment of its value. -/
theorem vecOk_vin' {env : Env} {r : RegMm} {x : BitVec 512} (h : env.zmms r = x) :
    VecOk env (mkLanes 8 (Sym.vreg r)) x := by
  intro j hj
  have hj : j < 8 := by have : 64 * j < 512 := hj; omega
  rw [vlaneAt_mkLanes]
  simp only [hj, ↓reduceIte]
  show _ = lane64 (env.zmms r) j
  rw [h]

/-- A vector register a block leaves as its atoms keeps its lanes. -/
theorem lane_kept {d d' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState} {r : RegMm}
    (hm : Match (Env.ofMachine d rs) S d') (h : S.vreg r = some (mkLanes 8 (Sym.vreg r))) {j : Nat} (hj : j < 8) :
    lane64 (d'.zmms.get512 r) j = lane64 (d.zmms.get512 r) j := by
  rw [hm.vregs r _ h j (show 64 * j < 512 by omega), vlaneAt_mkLanes]
  simp only [hj, ↓reduceIte]
  rfl

/-- Lane `j` of a literal list of lanes. -/
theorem lane_lit {env : Env} {d' : MachineData} {S : SState} {r : RegMm} {ls : List Sym}
    (hm : Match env S d') (h : S.vreg r = some ls) {j : Nat} (h8 : j < 8) :
    lane64 (d'.zmms.get512 r) j = (vlaneAt ls j).eval env := hm.vregs r _ h j (show 64 * j < 512 by omega)

end

/-! ## Words of the block -/

theorem shl_one : ∀ n < 64, BinOp.apply .shl .W64 1#64 (BitVec.ofNat 64 n) = 1#64 <<< n := by decide +kernel

/-- A window of the block: bytes of a live block, apart from what the entry had mapped and not the runtime's. -/
theorem apart_fresh {σ0 : RtState} {m0 : MachineData} {a b : BitVec 64} {n k : Nat}
    (ha : NoWrap a n) (hb : NoWrap b k) (hn : 0 < n) (hk : 0 < k)
    (hfa : ∀ i < n, σ0.own (a + BitVec.ofNat 64 i) ∨ (m0.dmem.get? (a + BitVec.ofNat 64 i)).isNone)
    (hfb : ∀ i < k, (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬ σ0.own (b + BitVec.ofNat 64 i)) :
    Apart b k a n := by
  refine apart_of_not_inRange hb ha hk hn fun i hi hin => ?_
  obtain ⟨j, hj, he⟩ := addr_of_inRange hin
  obtain ⟨hm, ho⟩ := hfb j hj
  rcases hfa i hi with h | h
  · exact ho (he ▸ h)
  · rw [he] at h; simp_all

/-- The word at `B + 8 j`, `j < i`, is none of the 8·`w` bytes from `B + 8 i`. -/
theorem word_apart {B : BitVec 64} {N i j n : Nat} (hB : B.toNat + N ≤ 2 ^ 64) (hj : j < i) (hn : 0 < n)
    (hw : 8 * i + n ≤ N) :
    ∀ t < 8, ¬ InRange (B + BitVec.ofNat 64 (8 * i)) n (B + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 t) := by
  intro t ht h
  rw [inRange_iff (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega), Sym.toNat_add_ofNat _ _ (by omega),
    addr_add, Sym.toNat_add_ofNat _ _ (by omega)] at h
  omega

/-! ## Windows of the block -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {dim : Nat} {m0 : MachineData}

/-- The block is data memory along the run. -/
theorem Blk.mapped {B : BitVec 64} {N : Nat} {d : DataMem} (hb : Blk σ0 m0 σ B N) (ht : Traj rt S σ0 m0 σ d) :
    Mapped d B N := (ht.live.2.2 _ hb.live).1

/-- A window `[B + o, B + o + n)` of the block in its own environment: well formed. -/
theorem window_wf {B : BitVec 64} {N o n : Nat} {d : MachineData} (hb : Blk σ0 m0 σ B N)
    (ht : Traj rt S σ0 m0 σ d.dmem) (hn : o + n ≤ N) :
    (Env.ofMachine d [(B + BitVec.ofNat 64 o, n)]).WF := by
  have hw := hb.nowrap
  unfold NoWrap at hw
  refine Env.wf_of ⟨⟨fun i hi => ?_, ?_⟩, trivial⟩ (List.pairwise_singleton _ _)
  · rw [addr_add]; exact hb.mapped ht _ (by omega)
  · show _ + _ ≤ _
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact Nat.le_of_lt (by simpa using (B + BitVec.ofNat 64 o).isLt)
    · rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega

omit [Kraken.Labels] in
/-- The bytes of a window of the block are fresh and in a live block. -/
theorem window_bytes {B : BitVec 64} {N o n : Nat} (hb : Blk σ0 m0 σ B N) (hn : o + n ≤ N) {p : BitVec 64}
    (hp : InRange (B + BitVec.ofNat 64 o) n p) :
    (σ0.own p ∨ (m0.dmem.get? p).isNone) ∧ ∃ b ∈ σ.live, InRange b.1 b.2 p := by
  have hw := hb.nowrap
  unfold NoWrap at hw
  obtain ⟨i, hi, rfl⟩ := addr_of_inRange hp
  rw [addr_add]
  refine ⟨hb.fresh _ (by omega), _, hb.live, ?_⟩
  unfold InRange
  rw [show B + BitVec.ofNat 64 (o + i) - B = BitVec.ofNat 64 (o + i) by bv_omega, BitVec.toNat_ofNat]
  omega

omit [Kraken.Labels] in
/-- A word the entry had mapped and not the runtime's is kept by writes to a window of the block. -/
theorem W_keep_window {B : BitVec 64} {N o n : Nat} {d d' : DataMem} {a x : BitVec 64} (hb : Blk σ0 m0 σ B N)
    (hn : o + n ≤ N) (h : W d a x) (hs : SameOutside d d' (InRange (B + BitVec.ofNat 64 o) n))
    (ha : ∀ i < 8, (m0.dmem.get? (a + BitVec.ofNat 64 i)).isSome ∧ ¬ σ0.own (a + BitVec.ofNat 64 i)) :
    W d' a x := by
  refine W_keep h hs fun i hi hin => ?_
  obtain ⟨hm, ho⟩ := ha i hi
  rcases (window_bytes hb hn hin).1 with h | h
  · exact ho h
  · simp_all

/-- A frame word's bytes: mapped at the entry, not the runtime's. -/
theorem Env0.frame_word (c : Env0 rt S σ0 dim m0) {o : Nat} (ho : o + 8 ≤ 6640) :
    ∀ i < 8, (m0.dmem.get? (fbase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome ∧
      ¬ σ0.own (fbase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  intro i hi
  rw [addr_add, ← frame_addr]
  exact c.frame_byte (by omega)

/-- **`FillSt` across writes to a window of the block.** -/
theorem FillSt.window (c : Env0 rt S σ0 dim m0) {B : BitVec 64} {d d' : MachineData} {o n : Nat}
    (hf : FillSt rt S σ0 dim m0 σ B d) (hn : o + n ≤ 8 * dim)
    (hs : SameOutside d.dmem d'.dmem (InRange (B + BitVec.ofNat 64 o) n)) (hk : Kept d.dmem d'.dmem)
    (hrsp : rspOf d' = fbase m0) (hdf : d'.df = d.df)
    (hregs : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg d' r = reg d r) :
    FillSt rt S σ0 dim m0 σ B d' where
  rsp := hrsp
  traj := traj_write hf.traj c.entry hs hk fun p hp => .inr (.inr (window_bytes hf.blk hn hp))
  hdim := W_keep_window hf.blk hn (by simpa using hf.hdim) hs (by simpa using c.frame_word (o := 0) (by omega))
  pushed := ⟨W_keep_window hf.blk hn hf.pushed.rbx hs (c.frame_word (by omega)),
    W_keep_window hf.blk hn hf.pushed.r12 hs (c.frame_word (by omega)),
    W_keep_window hf.blk hn hf.pushed.r13 hs (c.frame_word (by omega)),
    W_keep_window hf.blk hn hf.pushed.r14 hs (c.frame_word (by omega)),
    W_keep_window hf.blk hn hf.pushed.r15 hs (c.frame_word (by omega)),
    W_keep_window hf.blk hn hf.pushed.rbp hs (c.frame_word (by omega))⟩
  df := hdf.trans hf.df
  slotB := W_keep_window hf.blk hn hf.slotB hs (c.frame_word (by omega))
  blk := hf.blk
  live := hf.live
  r12 := (hregs .r12 (by simp)).trans hf.r12
  r15 := (hregs .r15 (by simp)).trans hf.r15
  rbx := (hregs .rbx (by simp)).trans hf.rbx
  rbp := (hregs .rbp (by simp)).trans hf.rbp
  r13 := (hregs .r13 (by simp)).trans hf.r13
  r14 := (hregs .r14 (by simp)).trans hf.r14

/-- Memory after a block whose writes are all in region 0, below `n`, of an environment whose region 0 is `n`
bytes at `a`. -/
theorem same_window {env : Env} {S' : SState} {d' : MachineData} {a : BitVec 64} {n : Nat}
    (hm : Match env S' d') (hwf : env.WFRo) (hb : env.regions[0]? = some (a, n)) (hnw : a.toNat + n ≤ 2 ^ 64)
    (h : S'.mem.all (fun w => w.r == 0 && w.off + w.n ≤ n) = true) : SameOutside env.mem0 d'.dmem (InRange a n) := by
  intro p hp
  refine hm.get?_mem0_ro hwf fun ⟨w, hw, b', sz, hb', h1, h2⟩ => hp ?_
  have := List.all_eq_true.mp h w hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  obtain ⟨hr0, hle⟩ := this
  rw [hr0, hb] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  rw [inRange_iff hnw]
  omega

end

/-! ## The scalar loop -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {dim : Nat} {m0 : MachineData} {σ : RtState}
  {B : BitVec 64}

variable (k rt S σ0 dim m0 σ B) in
/-- **At `b16`** (`.LBB615_15`): the first `i < dim` words written, `i` in RAX. -/
structure AtB16 (i : Nat) (st : MachineState) : Prop extends FillSt rt S σ0 dim m0 σ B st.data where
  pc : st.pc = Host.addrOf (k + b16Offset)
  rax : reg st.data .rax = BitVec.ofNat 64 i
  filled : Filled st.data.dmem B i
  lt : i < dim

variable (k rt S σ0 dim m0 σ B) in
/-- **The scalar loop's head** (`b17`) after `j` words. -/
structure L17 (j : Nat) (st : MachineState) : Prop extends FillSt rt S σ0 dim m0 σ B st.data where
  pc : st.pc = Host.addrOf (k + b17Offset)
  rax : reg st.data .rax = BitVec.ofNat 64 j
  rcx : reg st.data .rcx = 1#64
  rsi : reg st.data .rsi = BitVec.ofNat 64 dim
  rdi : reg st.data .rdi = B
  filled : Filled st.data.dmem B j
  lt : j < dim

/-- **An iteration of the scalar loop**: word `j` written, then the head again or `b18`. -/
theorem l17_step (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {j : Nat} {st : MachineState}
    (h : L17 k rt S σ0 dim m0 σ B j st) :
    Eventually (step1 Host.exe) (fun s => AtB18 k rt S σ0 dim m0 σ B s ∨ L17 k rt S σ0 dim m0 σ B (j + 1) s) st := by
  have hl := c.dim_le
  have hlt := h.lt
  have hnw := h.blk.nowrap
  unfold NoWrap at hnw
  have hwf := window_wf h.blk h.traj (o := 8 * j) (n := 8) (by omega)
  have hm : Match (Env.ofMachine st.data [(B + BitVec.ofNat 64 (8 * j), 8)]) loop1S st.data :=
    match_ofMachine (sregions := [8]) (known := []) (labels := []) (bounds := []) (aliases := [(x17, 0, 0)])
      ⟨rfl, trivial⟩ trivial trivial trivial ⟨by
        show reg st.data .rdi + reg st.data .rax * BitVec.ofNat 64 8 = B + BitVec.ofNat 64 (8 * j) + BitVec.ofInt 64 0
        rw [h.rdi, h.rax, ← BitVec.ofNat_mul, Nat.mul_comm, show BitVec.ofInt 64 0 = 0#64 from rfl,
          BitVec.add_zero], trivial⟩
  refine exec_at (b17_in_code.trans hp.1 (by simp [b17])) l17.run hwf (fun _ h => by rw [l17_exit] at h; cases h)
    h.pc hm fun st' hm' hpc' => ?_
  obtain ⟨hax, hk, hmem⟩ := l17_out
  have hreg : ∀ r ∈ [Reg64.rcx, .rsi, .rdi, .rsp, .rbx, .rbp, .r12, .r13, .r14, .r15], reg st'.data r = reg st.data r :=
    fun r hr => hm'.regs r _ (hk r hr)
  have hs := same_window hm' hwf.toWFRo rfl (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega)
    (by rw [hmem]; decide)
  have hF := h.window c (o := 8 * j) (n := 8) (by omega) hs (hm'.kept_ro hwf.toWFRo)
    ((hreg .rsp (by simp)).trans h.rsp) hm'.df fun r hr => hreg r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hw : W st'.data.dmem (B + BitVec.ofNat 64 (8 * j)) (1#64 <<< j) := by
    have := W_of_findWrite hm' (b := B + BitVec.ofNat 64 (8 * j)) rfl (by omega) l17_word
    have hv : (Sym.bin .shl .W64 (.reg .rcx) (.reg .rax)).eval
        (Env.ofMachine st.data [(B + BitVec.ofNat 64 (8 * j), 8)]) = 1#64 <<< j := by
      show BinOp.apply .shl .W64 (reg st.data .rcx) (reg st.data .rax) = _
      rw [h.rcx, h.rax, shl_one j (by omega)]
    rwa [hv, BitVec.add_zero] at this
  have hfill : Filled st'.data.dmem B (j + 1) := by
    intro j' hj'
    rcases Nat.lt_or_ge j' j with hj | hj
    · exact W_keep (h.filled j' hj) hs (word_apart (N := 8 * dim) hnw hj (by omega) (by omega))
    · rw [show j' = j by omega]; exact hw
  rw [l17_exit] at hpc'
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64] at hpc'
  change st'.pc = if (!(reg st.data .rsi == reg st.data .rax + BitVec.ofNat 64 1)) = true then _ else _ at hpc'
  rw [h.rsi, h.rax, ← BitVec.ofNat_add] at hpc'
  by_cases hd : j + 1 = dim
  · have he : (BitVec.ofNat 64 dim == BitVec.ofNat 64 (j + 1)) = true := by rw [hd]; simp
    rw [he] at hpc'
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
    exact .done _ (.inl { hF with pc := by rw [hpc', Nat.add_assoc, b17_next], filled := hd ▸ hfill })
  · refine .done _ (.inr ?_)
    have he : (BitVec.ofNat 64 dim == BitVec.ofNat 64 (j + 1)) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro he
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    rw [he] at hpc'
    simp only [Bool.not_false, ↓reduceIte] at hpc'
    exact { hF with
      pc := hpc'.trans (hp.label label_16_at)
      rax := by
        rw [show reg st'.data .rax = _ from hm'.regs .rax _ hax]
        show reg st.data .rax + BitVec.ofNat 64 1 = _
        rw [h.rax, ← BitVec.ofNat_add]
      rcx := (hreg .rcx (by simp)).trans h.rcx
      rsi := (hreg .rsi (by simp)).trans h.rsi
      rdi := (hreg .rdi (by simp)).trans h.rdi
      filled := hfill
      lt := by omega }

/-- **The scalar loop** from its head to `b18`. -/
theorem loop17 (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {j : Nat} {st : MachineState}
    (h : L17 k rt S σ0 dim m0 σ B j st) : Eventually (step1 Host.exe) (AtB18 k rt S σ0 dim m0 σ B) st := by
  refine Sym.loop (fun n s => ∃ j, n = dim - j ∧ L17 k rt S σ0 dim m0 σ B j s) (fun n s ⟨j, hn, hI⟩ => ?_)
    ⟨j, rfl, h⟩
  refine Eventually.mono (l17_step hp c hI) fun s hs => ?_
  rcases hs with hs | hs
  · exact .inl hs
  · exact .inr ⟨dim - (j + 1), by have := hI.lt; omega, j + 1, rfl, hs⟩

/-- **From `b16`**: the scalar loop's set-up, then the loop. -/
theorem b16_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {i : Nat} {st : MachineState}
    (h : AtB16 k rt S σ0 dim m0 σ B i st) : Eventually (step1 Host.exe) (AtB18 k rt S σ0 dim m0 σ B) st := by
  have hwf := frame_wf c h.traj
  refine exec_at (b16_in_code.trans hp.1 (by simp [b16])) f16.run hwf (fun _ h => by rw [f16_exit] at h; cases h)
    h.pc (frame_match h.rsp) fun st' hm' hpc' => ?_
  obtain ⟨hcx, hsi, hdi, hk, hmem⟩ := f16_out
  have hreg : ∀ r ∈ [Reg64.rax, .rbx, .rbp, .r12, .r13, .r14, .r15], reg st'.data r = reg st.data r :=
    fun r hr => hm'.regs r _ (hk r hr)
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
  have hrsp : rspOf st'.data = fbase m0 := (hm'.regs .rsp _ frame_rsp.2.2.2.2.2.2.2.2.2.2.2.2).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  rw [f16_exit] at hpc'
  refine loop17 hp c (j := i) {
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
    r14 := (hreg .r14 (by simp)).trans h.r14
    pc := by simp only [PcOk] at hpc'; rw [hpc', Nat.add_assoc, b16_next]
    rax := (hreg .rax (by simp)).trans h.rax
    rcx := hm'.regs .rcx _ hcx
    rsi := (hm'.regs .rsi _ hsi).trans (frame_load (o := 0) (by simpa using h.hdim))
    rdi := (hm'.regs .rdi _ hdi).trans (frame_load (o := 8) h.slotB)
    filled := hd ▸ h.filled
    lt := h.lt }

end

end

end ProverAsm.Commit.X64.Standard
