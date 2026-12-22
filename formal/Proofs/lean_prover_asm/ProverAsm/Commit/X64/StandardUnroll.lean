module

public import ProverAsm.Commit.X64.StandardBasis

/-!
# `standard`'s basis from `malloc`'s return

- `b8_ok`: the unrolled stores (`b8` to `b10`, sixteen words each from the pools `.LCPI615_0` to `.LCPI615_11`, as
  many blocks as `dim & 48` has sixteens), then `b11_ok`: `b18` when that is `dim`, else the scalar loop or the 4-wide
  one;
- `fill_ok`: from the basis's `malloc` (`AM1`): `b3` stores the block at `8(%rsp)` and goes to `handle_error` when it
  is null; `b4` to `b7` pick the path by `dim` (below 4, below 16, else).

Each `b8 + q` runs in `unrollEnv q`: the frame, the 128 bytes of the block it writes (from word `16 q`), and its
four pools, read-only.
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64

/-! ## Numbers below 64 -/

public section

/-- The conditions of `b4` to `b12` on `dim < 64`. -/
theorem conds : ∀ d < 64,
    (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 d) (BitVec.ofNat 64 4)) = decide (4 ≤ d) ∧
    (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 d) (BitVec.ofNat 64 16)) = decide (16 ≤ d) ∧
    CmpOp.apply .eq .W64 (BinOp.apply .and .W32 (BitVec.ofNat 64 d) (BitVec.ofNat 64 48)) (BitVec.ofNat 64 16) =
      decide (d &&& 48 = 16) ∧
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 (d &&& 48)) (BitVec.ofNat 64 32) = decide (d &&& 48 = 32) ∧
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 d) (BitVec.ofNat 64 (d &&& 48)) = decide (d = d &&& 48) ∧
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 d) (BitVec.ofNat 64 12)) (BitVec.ofNat 64 0) =
      decide (d &&& 12 = 0) := by decide +kernel

/-- What the paths of the basis need of `dim < 64`. -/
theorem and48 : ∀ d < 64, (16 ≤ d → (d &&& 48 = 16 ∨ d &&& 48 = 32 ∨ d &&& 48 = 48) ∧ d &&& 48 ≤ d ∧
    (d &&& 48 = 32 → 32 ≤ d) ∧ (d &&& 48 = 48 → 48 ≤ d) ∧ (d &&& 12 ≠ 0 → (d &&& 48) + 4 ≤ d &&& 60)) ∧
    (4 ≤ d → d < 16 → 4 ≤ d &&& 60) := by decide

theorem pow_shl : ∀ n < 64, BitVec.ofNat 64 (2 ^ n) = 1#64 <<< n := by decide +kernel

theorem findWrite_slot (v : Sym) : ∀ i < 8, findWrite 0 (16 + i) [⟨0, 16, 8, v⟩] = some (v, i) := by
  intro i hi
  simp [findWrite]
  omega

end

/-! ## The unrolled stores' environment -/

@[expose] public section

section
variable [Kraken.Labels]

/-- The pools `b8 + q` reads. -/
def unrollTables (q : Nat) : List (Label × List UInt8) :=
  (List.range 4).map fun u => standardTables.getD (4 * q + u) default

/-- The environment of `b8 + q`: the frame, the 128 bytes of the block from word `16 q`, its four pools. -/
def unrollEnv (m0 d : MachineData) (B : BitVec 64) (q : Nat) : Env :=
  roEnv d [(frameLo m0, 6648), (B + BitVec.ofNat 64 (8 * (16 * q)), 128)] (unrollTables q)

end

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {dim : Nat} {m0 : MachineData} {B : BitVec 64}

/-- Memory after a block whose writes are all in region `r`, below `n`, of an environment whose region `r` is `n`
bytes at `a`. -/
theorem same_region {env : Env} {S' : SState} {d' : MachineData} {r : Nat} {a : BitVec 64} {n : Nat}
    (hm : Match env S' d') (hwf : env.WFRo) (hb : env.regions[r]? = some (a, n)) (hnw : a.toNat + n ≤ 2 ^ 64)
    (h : ∀ w ∈ S'.mem, w.r = r ∧ w.off + w.n ≤ n) : SameOutside env.mem0 d'.dmem (InRange a n) := by
  intro p hp
  refine hm.get?_mem0_ro hwf fun ⟨w, hw, b', sz, hb', h1, h2⟩ => hp ?_
  obtain ⟨hr0, hle⟩ := h w hw
  rw [hr0, hb] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  rw [inRange_iff hnw]
  omega

omit [Kraken.Labels] in
theorem alias_unroll {q : Nat} (hq : q = 0 ∨ q = 1 ∨ q = 2) (B : BitVec 64) :
    B = B + BitVec.ofNat 64 (8 * (16 * q)) + BitVec.ofInt 64 (-(128 * q : Int)) := by
  have e : BitVec.ofInt 64 (-(128 * q : Int)) = -BitVec.ofNat 64 (8 * (16 * q)) := by
    rcases hq with rfl | rfl | rfl <;> decide
  rw [e]
  bv_omega

omit [Kraken.Labels] in
theorem getD_mem {n : Nat} (h : n < 12) : standardTables.getD n default ∈ standardTables := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [standardTables, ProverAsm.Statement.Commit.X64.standardPools]; omega)]
  exact List.getElem_mem _

omit [Kraken.Labels] in
theorem pools_align : ∀ n < 12, tableAlign (standardTables.getD n default).1 = 32 := by decide +kernel

omit [Kraken.Labels] in
theorem pools_words : ∀ q < 3, ∀ u < 4, ∀ p ∈ (pow4 (4 * q + u)).zipIdx, ∀ i < 8,
    (standardTables.getD (4 * q + u) default).2[8 * p.2 + i]? = some (byteOf (BitVec.ofNat 64 p.1) i) := by
  decide +kernel

/-- **`b8 + q`'s environment**: well formed, and the state it starts from, with the block at `8(%rsp)` and, from
`b9` on, in RCX. -/
theorem unroll_match [Host] (c : Env0 rt S σ0 dim m0) {q : Nat} (hq : q < 3) {d : MachineData}
    (hF : FillSt rt S σ0 dim m0 σ B d) (hdq : 16 * (q + 1) ≤ dim) (hrcx : q ≠ 0 → reg d .rcx = B) :
    (unrollEnv m0 d B q).WFRo ∧ Match (unrollEnv m0 d B q) (unrollS q) d := by
  have hnw := hF.blk.nowrap
  unfold NoWrap at hnw
  have hw0 : (B + BitVec.ofNat 64 (8 * (16 * q))).toNat = B.toNat + 8 * (16 * q) :=
    Sym.toNat_add_ofNat _ _ (by omega)
  have hfresh : ∀ i < 128, σ0.own (B + BitVec.ofNat 64 (8 * (16 * q)) + BitVec.ofNat 64 i) ∨
      (m0.dmem.get? (B + BitVec.ofNat 64 (8 * (16 * q)) + BitVec.ofNat 64 i)).isNone := fun i hi => by
    rw [addr_add]; exact hF.blk.fresh _ (by omega)
  have hwin : WrOk σ0 m0 d.dmem (B + BitVec.ofNat 64 (8 * (16 * q)), 128) :=
    ⟨fun i hi => by rw [addr_add]; exact hF.blk.mapped hF.traj _ (by omega),
      show (B + BitVec.ofNat 64 (8 * (16 * q))).toNat + 128 ≤ 2 ^ 64 by omega, show 0 < 128 by omega,
      fun i hi => .inl (hfresh i hi)⟩
  have hap : Apart (frameLo m0) 6648 (B + BitVec.ofNat 64 (8 * (16 * q))) 128 :=
    apart_fresh (show (B + BitVec.ofNat 64 (8 * (16 * q))).toNat + 128 ≤ 2 ^ 64 by omega) (c.frame_ok hF.traj).2
      (by decide) (by decide) hfresh fun i hi => c.frame_byte hi
  refine ⟨roEnv_wf c hF.traj (fun _ ht => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact getD_mem (by simp at hu; omega)) (fun e he => ?_)
    (List.pairwise_cons.mpr ⟨fun e he => by rw [List.mem_singleton.mp he]; exact hap, List.pairwise_singleton _ _⟩),
    ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact c.frame_wrOk hF.traj
    · exact hwin
  have hq3 : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  have hslot : (unrollEnv m0 d B q).load 0 16 8 = B := frame_load (o := 8) hF.slotB
  have hal : ∀ u < 4, ((alignFact (2 + u) 32).1.eval (unrollEnv m0 d B q)).toNat < (alignFact (2 + u) 32).2 := by
    intro u hu
    refine align_bound ?_
    match u, hu with
    | 0, _ => exact c.align32 hF.traj (getD_mem (n := 4 * q + 0) (by omega)) (pools_align (4 * q + 0) (by omega))
    | 1, _ => exact c.align32 hF.traj (getD_mem (n := 4 * q + 1) (by omega)) (pools_align (4 * q + 1) (by omega))
    | 2, _ => exact c.align32 hF.traj (getD_mem (n := 4 * q + 2) (by omega)) (pools_align (4 * q + 2) (by omega))
    | 3, _ => exact c.align32 hF.traj (getD_mem (n := 4 * q + 3) (by omega)) (pools_align (4 * q + 3) (by omega))
  have hm0 : Match (unrollEnv m0 d B q)
      (initRo [2, 3, 4, 5] [6648, 128, 32, 32, 32, 32] [(.rsp, .ptr 0 8)] ((unrollLabels q).zip [2, 3, 4, 5])
        ((List.range 4).map fun t => alignFact (2 + t) 32) (unrollAliases q)) d :=
    match_ofMachine_ro (m := d)
      (regions := [(frameLo m0, 6648), (B + BitVec.ofNat 64 (8 * (16 * q)), 128)] ++ tableRegions (unrollTables q))
      (vars := fun _ => 0) (ret := 0) (ro := [2, 3, 4, 5]) (sregions := [6648, 128, 32, 32, 32, 32])
      (known := [(.rsp, .ptr 0 8)]) (labels := (unrollLabels q).zip [2, 3, 4, 5])
      (bounds := (List.range 4).map fun t => alignFact (2 + t) 32) (aliases := unrollAliases q)
      (by rcases hq3 with rfl | rfl | rfl <;> exact regionsOk_tables (ws := [6648, 128]) rfl (by decide +kernel))
      ⟨hF.rsp.trans (by rw [fbase_eq]; rfl), trivial⟩
      (by rcases hq3 with rfl | rfl | rfl <;> exact And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl trivial))))
      (And.intro (hal 0 (by decide)) (And.intro (hal 1 (by decide)) (And.intro (hal 2 (by decide))
        (And.intro (hal 3 (by decide)) trivial))))
      (by
        rcases hq3 with rfl | rfl | rfl
        · exact ⟨hslot.trans (alias_unroll (.inl rfl) B), trivial⟩
        · exact ⟨(hrcx (by decide)).trans (alias_unroll (.inr (.inl rfl)) B),
            hslot.trans (alias_unroll (.inr (.inl rfl)) B), trivial⟩
        · exact ⟨(hrcx (by decide)).trans (alias_unroll (.inr (.inr rfl)) B),
            hslot.trans (alias_unroll (.inr (.inr rfl)) B), trivial⟩)
  have hT : ∀ u < 4, BytesAt (unrollEnv m0 d B q).mem0 (Kraken.label! (standardTables.getD (4 * q + u) default).1).toBitVec
      (standardTables.getD (4 * q + u) default).2 :=
    fun u hu => (c.table hF.traj (getD_mem (by omega))).1
  have hkw := pools_words q (by omega)
  exact match_kw (r := 5) (ws := pow4 (4 * q + 3)) (match_kw (r := 4) (ws := pow4 (4 * q + 2))
    (match_kw (r := 3) (ws := pow4 (4 * q + 1)) (match_kw (r := 2) (ws := pow4 (4 * q + 0)) hm0
      rfl (hT 0 (by decide)) (hkw 0 (by decide))) rfl (hT 1 (by decide)) (hkw 1 (by decide)))
    rfl (hT 2 (by decide)) (hkw 2 (by decide))) rfl (hT 3 (by decide)) (hkw 3 (by decide))

/-- **`b8 + q`'s stores**: `FillSt` kept, the words `16 q` to `16 q + 15` written. -/
theorem unroll_mem [Host] (c : Env0 rt S σ0 dim m0) {q : Nat} (hdq : 16 * (q + 1) ≤ dim) {d d' : MachineData}
    {S' : SState} (hF : FillSt rt S σ0 dim m0 σ B d) (hfill : Filled d.dmem B (16 * q))
    (hwf : (unrollEnv m0 d B q).WFRo) (hm : Match (unrollEnv m0 d B q) S' d')
    (hmem : S'.mem.all (fun w => w.r == 1 && w.n == 8 && w.off % 8 == 0 && w.off < 128) = true)
    (hw : ∀ j < 16, ∀ i < 8, findWrite 1 (8 * j + i) S'.mem = some (.lit (2 ^ (16 * q + j)), i))
    (hrsp : rspOf d' = fbase m0) (hdf : d'.df = d.df)
    (hregs : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg d' r = reg d r) :
    FillSt rt S σ0 dim m0 σ B d' ∧ Filled d'.dmem B (16 * (q + 1)) := by
  have hl := c.dim_le
  have hnw := hF.blk.nowrap
  unfold NoWrap at hnw
  have hs := same_region hm hwf (r := 1) rfl (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega) fun w hw => by
    have := List.all_eq_true.mp hmem w hw
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    omega
  refine ⟨hF.window c (o := 8 * (16 * q)) (n := 128) (by omega) hs (hm.kept_ro hwf) hrsp hdf hregs, fun j hj => ?_⟩
  rcases Nat.lt_or_ge j (16 * q) with hj' | hj'
  · exact W_keep (hfill j hj') hs (word_apart (N := 8 * dim) hnw hj' (by omega) (by omega))
  · have := W_of_findWrite hm (r := 1) (b := B + BitVec.ofNat 64 (8 * (16 * q))) rfl (off := 8 * (j - 16 * q))
      (by omega) (hw (j - 16 * q) (by omega))
    rw [addr_add, show 8 * (16 * q) + 8 * (j - 16 * q) = 8 * j by omega,
      show 16 * q + (j - 16 * q) = j by omega] at this
    rw [← pow_shl j (by omega)]
    exact this

end

end

/-! ## The paths -/

@[expose] public section

section
variable [Kraken.Labels] [Host]

variable (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData) (σ : RtState)
  (B : BitVec 64)

/-- **At `b8`** (`.LBB615_7`): `dim ≥ 16` in RAX, nothing written yet. -/
structure AtB8 (st : MachineState) : Prop extends FillSt rt S σ0 dim m0 σ B st.data where
  pc : st.pc = Host.addrOf (k + b8Offset)
  rax : reg st.data .rax = BitVec.ofNat 64 dim
  ge : 16 ≤ dim

/-- **At `b11`** (`.LBB615_10`): the first `dim & 48` words written, that in RAX. -/
structure AtB11 (st : MachineState) : Prop extends FillSt rt S σ0 dim m0 σ B st.data where
  pc : st.pc = Host.addrOf (k + b11Offset)
  rax : reg st.data .rax = BitVec.ofNat 64 (dim &&& 48)
  filled : Filled st.data.dmem B (dim &&& 48)
  ge : 16 ≤ dim

end

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {dim : Nat} {m0 : MachineData} {σ : RtState}
  {B : BitVec 64}

/-- **From `b11`**: to `b18` when `dim & 48` is `dim`, else to the scalar loop or the 4-wide one. -/
theorem b11_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {st : MachineState}
    (h : AtB11 k rt S σ0 dim m0 σ B st) : Eventually (step1 Host.exe) (AtB18 k rt S σ0 dim m0 σ B) st := by
  have hl := c.dim_le
  obtain ⟨-, -, -, -, hc11, hc12⟩ := conds dim (by omega)
  obtain ⟨h48c, h48, -, -, h12⟩ := (and48 dim (by omega)).1 h.ge
  have hwf := frame_wf c h.traj
  have hdim : (frameEnv m0 st.data).load 0 8 8 = BitVec.ofNat 64 dim := frame_load (o := 0) (by simpa using h.hdim)
  refine exec_at (b11_in_code.trans hp.1 (by simp [b11])) f11.run hwf (fun _ h => by rw [f11_exit] at h; cases h)
    h.pc (frame_match h.rsp) fun st' hm' hpc' => ?_
  rw [f11_exit] at hpc'
  simp only [PcOk] at hpc'
  rw [show (SBool.cmp .eq .W64 (.load 0 8 8) (.reg .rax)).eval (frameEnv m0 st.data) = decide (dim = dim &&& 48) by
    show CmpOp.apply .eq .W64 ((frameEnv m0 st.data).load 0 8 8) (reg st.data .rax) = _
    rw [hdim, h.rax]; exact hc11] at hpc'
  by_cases he : dim = dim &&& 48
  · simp only [decide_eq_true he, ↓reduceIte] at hpc'
    obtain ⟨hk, hmem⟩ := f11_out
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
    have hrsp : rspOf st'.data = fbase m0 := (hm'.regs .rsp _ frame_rsp.2.2.2.2.2.2.2.2.1).trans (by
      show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
    exact .done _ { h.same hd hrsp hm'.df fun r hr => hm'.regs r _ (hk r (List.mem_cons_of_mem _ hr)) with
      pc := hpc'.trans (hp.label label_17_at)
      filled := by rw [he]; exact hd ▸ h.filled }
  simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc'
  refine exec_at (b12_in_code.trans hp.1 (by simp [b12])) f12.run hwf (fun _ h => by rw [f12_exit] at h; cases h)
    (by rw [hpc', Nat.add_assoc, b11_next]) (by rw [f11_after]; exact hm') fun st'' hm'' hpc'' => ?_
  obtain ⟨hk, hmem⟩ := f12_out
  have hreg : ∀ r ∈ [Reg64.rax, .rbx, .rbp, .r12, .r13, .r14, .r15], reg st''.data r = reg st.data r :=
    fun r hr => hm''.regs r _ (hk r hr)
  have hd : st''.data.dmem = st.data.dmem := hm''.dmem_eq hwf hmem
  have hrsp : rspOf st''.data = fbase m0 := (hm''.regs .rsp _ frame_rsp.2.2.2.2.2.2.2.2.2.1).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  have hF := h.same hd hrsp hm''.df fun r hr => hreg r (List.mem_cons_of_mem _ hr)
  rw [f12_exit] at hpc''
  simp only [PcOk] at hpc''
  rw [show (SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 8 8) (.lit 12)) (.lit 0)).eval (frameEnv m0 st.data) =
      decide (dim &&& 12 = 0) by
    show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 ((frameEnv m0 st.data).load 0 8 8) (BitVec.ofNat 64 12))
      (BitVec.ofNat 64 0) = _
    rw [hdim]; exact hc12] at hpc''
  have hrax : reg st''.data .rax = BitVec.ofNat 64 (dim &&& 48) := (hreg .rax (by simp)).trans h.rax
  by_cases hz : dim &&& 12 = 0
  · simp only [hz, decide_true, ↓reduceIte] at hpc''
    exact b16_ok hp c (i := dim &&& 48) { hF with
      pc := hpc''.trans (hp.label label_15_at)
      rax := hrax
      filled := hd ▸ h.filled
      lt := by omega }
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc''
    exact b13_ok hp c (i := dim &&& 48) { hF with
      pc := by rw [hpc'', Nat.add_assoc, b12_next]
      rax := hrax
      filled := hd ▸ h.filled
      i4 := by rcases h48c with h | h | h <;> rw [h]
      lt := h12 hz }

/-- **From `b8`**: the unrolled stores, then `b11`. -/
theorem b8_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {st : MachineState}
    (h : AtB8 k rt S σ0 dim m0 σ B st) : Eventually (step1 Host.exe) (AtB18 k rt S σ0 dim m0 σ B) st := by
  have hl := c.dim_le
  obtain ⟨-, -, hc8, hc9, -, -⟩ := conds dim (by omega)
  obtain ⟨h48, -, h32, h48', -⟩ := (and48 dim (by omega)).1 h.ge
  have hge := h.ge
  -- `b8`: words 0 to 15.
  obtain ⟨hwf, hm⟩ := unroll_match c (q := 0) (by decide) h.toFillSt (by omega) fun h => absurd rfl h
  refine exec_at_ro (b8_in_code.trans hp.1 (by simp [b8])) f8.run hwf (fun _ h => by rw [f8_exit] at h; cases h)
    h.pc hm fun s1 hm1 hpc1 => ?_
  obtain ⟨hax1, hcx1, hk1, hmem1⟩ := f8_out
  obtain ⟨hF1, hf1⟩ := unroll_mem c (q := 0) (by omega) h.toFillSt (fun _ h => absurd h (Nat.not_lt_zero _)) hwf hm1
    hmem1 (fun j hj i hi => by simpa using (unroll_words j hj).1 i hi)
    ((hm1.regs .rsp _ frame_rsp.2.2.2.2.2.1).trans (by show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl))
    hm1.df fun r hr => hm1.regs r _ (hk1 r hr)
  have hrax1 : reg s1.data .rax = BitVec.ofNat 64 (dim &&& 48) := by
    refine (hm1.regs .rax _ hax1).trans ?_
    show BinOp.apply .and .W32 (reg st.data .rax) (BitVec.ofNat 64 48) = _
    rw [h.rax]
    exact and_W32 dim (by omega) 48 (by simp)
  have hrcx1 : reg s1.data .rcx = B := (hm1.regs .rcx _ hcx1).trans (frame_load (o := 8) h.slotB)
  rw [f8_exit] at hpc1
  simp only [PcOk] at hpc1
  rw [show (SBool.cmp .eq .W64 (.bin .and .W32 (.reg .rax) (.lit 48)) (.lit 16)).eval (unrollEnv m0 st.data B 0) =
      decide (dim &&& 48 = 16) by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W32 (reg st.data .rax) (BitVec.ofNat 64 48)) (BitVec.ofNat 64 16) = _
    rw [h.rax]; exact hc8] at hpc1
  by_cases e16 : dim &&& 48 = 16
  · simp only [e16, decide_true, ↓reduceIte] at hpc1
    exact b11_ok hp c { hF1 with
      pc := hpc1.trans (hp.label label_10_at)
      rax := hrax1
      filled := by rw [e16]; exact hf1
      ge := h.ge }
  simp only [e16, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  -- `b9`: words 16 to 31.
  obtain ⟨hwf2, hm2⟩ := unroll_match c (q := 1) (by decide) hF1 (by omega) fun _ => hrcx1
  refine exec_at_ro (b9_in_code.trans hp.1 (by simp [b9])) f9.run hwf2 (fun _ h => by rw [f9_exit] at h; cases h)
    (by rw [hpc1, Nat.add_assoc, b8_next]) hm2 fun s2 hm2' hpc2 => ?_
  obtain ⟨hk2, hmem2⟩ := f9_out
  obtain ⟨hF2, hf2⟩ := unroll_mem c (q := 1) (by omega) hF1 hf1 hwf2 hm2' hmem2
    (fun j hj i hi => by simpa [Nat.add_comm] using (unroll_words j hj).2.1 i hi)
    ((hm2'.regs .rsp _ frame_rsp.2.2.2.2.2.2.1).trans (by show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl))
    hm2'.df fun r hr => hm2'.regs r _ (hk2 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  have hrax2 : reg s2.data .rax = BitVec.ofNat 64 (dim &&& 48) := (hm2'.regs .rax _ (hk2 .rax (by simp))).trans hrax1
  have hrcx2 : reg s2.data .rcx = B := (hm2'.regs .rcx _ (hk2 .rcx (by simp))).trans hrcx1
  rw [f9_exit] at hpc2
  simp only [PcOk] at hpc2
  rw [show (SBool.cmp .eq .W32 (.reg .rax) (.lit 32)).eval (unrollEnv m0 s1.data B 1) = decide (dim &&& 48 = 32) by
    show CmpOp.apply .eq .W32 (reg s1.data .rax) (BitVec.ofNat 64 32) = _
    rw [hrax1]; exact hc9] at hpc2
  by_cases e32 : dim &&& 48 = 32
  · simp only [e32, decide_true, ↓reduceIte] at hpc2
    exact b11_ok hp c { hF2 with
      pc := hpc2.trans (hp.label label_10_at)
      rax := hrax2
      filled := by rw [e32]; exact hf2
      ge := h.ge }
  simp only [e32, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2
  have e48 : dim &&& 48 = 48 := by omega
  -- `b10`: words 32 to 47.
  obtain ⟨hwf3, hm3⟩ := unroll_match c (q := 2) (by decide) hF2 (by have := h48' e48; omega) fun _ => hrcx2
  refine exec_at_ro (b10_in_code.trans hp.1 (by simp [b10])) f10.run hwf3 (fun _ h => by rw [f10_exit] at h; cases h)
    (by rw [hpc2, Nat.add_assoc, b9_next]) hm3 fun s3 hm3' hpc3 => ?_
  obtain ⟨hk3, hmem3⟩ := f10_out
  obtain ⟨hF3, hf3⟩ := unroll_mem c (q := 2) (by have := h48' e48; omega) hF2 hf2 hwf3 hm3' hmem3
    (fun j hj i hi => by simpa [Nat.add_comm] using (unroll_words j hj).2.2 i hi)
    ((hm3'.regs .rsp _ frame_rsp.2.2.2.2.2.2.2.1).trans (by show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl))
    hm3'.df fun r hr => hm3'.regs r _ (hk3 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  simp only [PcOk, f10_exit] at hpc3
  exact b11_ok hp c { hF3 with
    pc := by rw [hpc3, Nat.add_assoc, b10_next]
    rax := (hm3'.regs .rax _ (hk3 .rax (by simp))).trans hrax2
    filled := by rw [e48]; exact hf3
    ge := h.ge }

/-- **`FillSt` after `b3`** and the blocks chained to it, which store the block at `8(%rsp)` and keep the callee-saved
registers. -/
theorem fill_of_chain (c : Env0 rt S σ0 dim m0) {st : MachineState} (h : AM1 k rt S σ0 dim m0 st σ)
    (hblk : Blk σ0 m0 σ (reg st.data .rax) (8 * dim)) (hlive : σ.live = (reg st.data .rax, 8 * dim) :: σ0.live)
    {S' : SState} {d' : MachineData} (hm : Match (frameEnv m0 st.data) S' d')
    (hmem : S'.mem = [⟨0, 16, 8, .reg .rax⟩]) (hrsp : S'.reg .rsp = some (.ptr 0 8))
    (hregs : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], S'.reg r = some (.reg r)) :
    FillSt rt S σ0 dim m0 σ (reg st.data .rax) d' := by
  have hrsp' : rspOf d' = fbase m0 := (hm.regs .rsp _ hrsp).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  have hcore := core_step c ⟨h.rsp, h.traj, h.hdim, h.pushed, h.df⟩ hm hrsp' (by rw [hmem]; decide)
  have hs : W d'.dmem (frameLo m0 + BitVec.ofNat 64 16) ((Sym.reg .rax).eval (frameEnv m0 st.data)) :=
    W_of_findWrite hm (r := 0) (n := 6648) rfl (by omega) (by rw [hmem]; exact findWrite_slot _)
  exact { hcore with
    slotB := by rw [← frame_addr m0 8]; exact hs
    blk := hblk
    live := hlive
    r12 := (hm.regs .r12 _ (hregs .r12 (by simp))).trans h.r12
    r15 := (hm.regs .r15 _ (hregs .r15 (by simp))).trans h.r15
    rbx := (hm.regs .rbx _ (hregs .rbx (by simp))).trans h.rbx
    rbp := (hm.regs .rbp _ (hregs .rbp (by simp))).trans h.rbp
    r13 := (hm.regs .r13 _ (hregs .r13 (by simp))).trans h.r13
    r14 := (hm.regs .r14 _ (hregs .r14 (by simp))).trans h.r14 }

/-- **The basis, from `malloc`'s return**: the block written with `1 << j`, or `handle_error` when it is null. -/
theorem fill_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {st : MachineState} (h : AM1 k rt S σ0 dim m0 st σ) :
    Eventually (step1 Host.exe) (fun s => AtB18 k rt S σ0 dim m0 σ (reg st.data .rax) s ∨ AtStop s) st := by
  have hl := c.dim_le
  obtain ⟨hc4, hc16, -, -, -, -⟩ := conds dim (by omega)
  have hcore : Core rt S σ0 dim m0 σ st.data := ⟨h.rsp, h.traj, h.hdim, h.pushed, h.df⟩
  have hwf := frame_wf c h.traj
  have hdim : (frameEnv m0 st.data).load 0 8 8 = BitVec.ofNat 64 dim := frame_load (o := 0) (by simpa using h.hdim)
  -- `b3`: the block at `8(%rsp)`; null?
  refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) f3.run hwf (fun _ h => by rw [f3_exit] at h; cases h)
    h.pc (frame_match h.rsp) fun s3 hm3 hpc3 => ?_
  rw [f3_exit] at hpc3
  simp only [PcOk] at hpc3
  rw [show (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval (frameEnv m0 st.data) =
      decide (reg st.data .rax = 0) by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .rax) (reg st.data .rax)) (BitVec.ofNat 64 0) = _
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    exact beq_eq_decide _ _] at hpc3
  have hrsp3 : rspOf s3.data = fbase m0 := (hm3.regs .rsp _ frame_rsp.1).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  by_cases hB : reg st.data .rax = 0
  · -- `handle_error`.
    simp only [decide_eq_true hB, ↓reduceIte] at hpc3
    have hc3 := core_step c hcore hm3 hrsp3 (by rw [f3_mem]; decide)
    refine exec_at (b139_in_code.trans hp.1 (by simp [b139])) stop1.run
      (frame_wf c hc3.traj (Host.addrOf (k + b139Offset + b139.length)).toBitVec) (fun _ _ => rfl)
      (hpc3.trans (hp.label label_109_at)) (frame_match hc3.rsp _) fun s' _ hpc' => ?_
    rw [stop1_exit] at hpc'
    exact .done _ (.inr ⟨_, by simp [stopEntries], hpc'.1⟩)
  simp only [hB, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc3
  obtain ⟨hne, hnw, hfr, hal8, hlive⟩ : reg st.data .rax ≠ 0 ∧ NoWrap (reg st.data .rax) (8 * dim) ∧
      (∀ i < 8 * dim, σ0.own (reg st.data .rax + BitVec.ofNat 64 i) ∨
        (m0.dmem.get? (reg st.data .rax + BitVec.ofNat 64 i)).isNone) ∧
      MallocAligned (8 * dim) (reg st.data .rax) ∧ σ.live = (reg st.data .rax, 8 * dim) :: σ0.live := by
    rcases h.res with ⟨h0, -⟩ | h'
    · exact absurd h0 hB
    · exact h'
  have hblk : Blk σ0 m0 σ (reg st.data .rax) (8 * dim) :=
    ⟨hne, by omega, hnw, hfr, by rw [hlive]; exact List.mem_cons_self, hal8 3 (by omega) (by omega)⟩
  -- `b4`: `dim < 4`?
  refine exec_at (b4_in_code.trans hp.1 (by simp [b4])) f4.run hwf (fun _ h => by rw [f4_exit] at h; cases h)
    (by rw [hpc3, Nat.add_assoc, b3_next]) (by rw [f3_after]; exact hm3) fun s4 hm4 hpc4 => ?_
  rw [f4_exit] at hpc4
  simp only [PcOk] at hpc4
  rw [show (SBool.not (.cmp .ult .W64 (.load 0 8 8) (.lit 4))).eval (frameEnv m0 st.data) = decide (4 ≤ dim) by
    show (!CmpOp.apply .ult .W64 ((frameEnv m0 st.data).load 0 8 8) (BitVec.ofNat 64 4)) = _
    rw [hdim]; exact hc4] at hpc4
  by_cases h4 : 4 ≤ dim
  · simp only [h4, decide_true, ↓reduceIte] at hpc4
    -- `b6`: `dim < 16`?
    refine exec_at (b6_in_code.trans hp.1 (by simp [b6])) f6.run hwf (fun _ h => by rw [f6_exit] at h; cases h)
      (hpc4.trans (hp.label label_5_at)) (by rw [f4_after]; exact hm4) fun s6 hm6 hpc6 => ?_
    rw [f6_exit] at hpc6
    simp only [PcOk] at hpc6
    rw [show (SBool.not (.cmp .ult .W64 (.load 0 8 8) (.lit 16))).eval (frameEnv m0 st.data) = decide (16 ≤ dim) by
      show (!CmpOp.apply .ult .W64 ((frameEnv m0 st.data).load 0 8 8) (BitVec.ofNat 64 16)) = _
      rw [hdim]; exact hc16] at hpc6
    obtain ⟨hax6, hmem6, hk6⟩ := f6_out
    have hF6 := fill_of_chain c h hblk hlive hm6 hmem6 frame_rsp.2.2.2.1 hk6
    by_cases h16 : 16 ≤ dim
    · simp only [h16, decide_true, ↓reduceIte] at hpc6
      exact Eventually.mono (b8_ok hp c { hF6 with
        pc := hpc6.trans (hp.label label_7_at)
        rax := (hm6.regs .rax _ hax6).trans hdim
        ge := h16 }) fun _ h => .inl h
    simp only [h16, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc6
    -- `b7`: to the 4-wide loop from word 0.
    refine exec_at (b7_in_code.trans hp.1 (by simp [b7])) f7.run hwf (fun _ h => by rw [f7_exit] at h; cases h)
      (by rw [hpc6, Nat.add_assoc, b6_next]) (by rw [f6_after]; exact hm6) fun s7 hm7 hpc7 => ?_
    obtain ⟨hax7, hmem7, hk7⟩ := f7_out
    have hF7 := fill_of_chain c h hblk hlive hm7 hmem7 frame_rsp.2.2.2.2.1 hk7
    simp only [PcOk, f7_exit] at hpc7
    exact Eventually.mono (b13_ok hp c (i := 0) { hF7 with
      pc := hpc7.trans (hp.label label_12_at)
      rax := hm7.regs .rax _ hax7
      filled := fun _ h => absurd h (Nat.not_lt_zero _)
      i4 := rfl
      lt := (and48 dim (by omega)).2 h4 (by omega) }) fun _ h => .inl h
  simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc4
  -- `b5`: to the scalar loop from word 0.
  refine exec_at (b5_in_code.trans hp.1 (by simp [b5])) f5.run hwf (fun _ h => by rw [f5_exit] at h; cases h)
    (by rw [hpc4, Nat.add_assoc, b4_next]) (by rw [f4_after]; exact hm4) fun s5 hm5 hpc5 => ?_
  obtain ⟨hax5, hmem5, hk5⟩ := f5_out
  have hF5 := fill_of_chain c h hblk hlive hm5 hmem5 frame_rsp.2.2.1 hk5
  simp only [PcOk, f5_exit] at hpc5
  exact Eventually.mono (b16_ok hp c (i := 0) { hF5 with
    pc := hpc5.trans (hp.label label_15_at)
    rax := hm5.regs .rax _ hax5
    filled := fun _ h => absurd h (Nat.not_lt_zero _)
    lt := by omega }) fun _ h => .inl h

end

end

end ProverAsm.Commit.X64.Standard
