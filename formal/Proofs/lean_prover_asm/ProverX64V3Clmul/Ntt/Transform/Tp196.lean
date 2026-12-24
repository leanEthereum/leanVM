module

public import ProverX64V3Clmul.Ntt.Transform.Spec
public import ProverX64V3Clmul.Ntt.Transpose.TlsCall
public import ProverAsm.Bus.X64.BalanceCallees.TasksNext.DivW

/-!
# From `c196` to the transpose's dispatch's head (`c291`)

`Call.s196`: `transpose_lane_major`'s setup in `transform` (its asserts, its tile, its task count), then the
call of `__tls_get_addr` on `IN_TASK`'s `tls_index` (`PMTls`), into `c291` with the closure's words and the
base part's `tp291`. No panic on the way runs (decision 14(c)):

| site | assert | why it does not fire |
| --- | --- | --- |
| 1579 | the window's rows are `2^log_d` | the plan does not read the lanes, so the window is the domain (`Pre.rows_full`) |
| 1554 | the window holds `num_ntts << (log_d - start)` words | `2^(log_d - start) ≤ 2^log_d` rows |
| 1584 | `n_lanes ≠ 0` | `TransformPre` |
| 1589 | `n_lanes ≤ num_ntts` | `TransformPre` |
| 1596 | the message's length is `n_lanes << (log_d - start)` | `TransformPre` |
| 1601 | `num_ntts ≤ 4096` (the tile) | `Pre.num_le` |
| 1608 | a tile's rows divide the rows | both powers of two |
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform
open ProverAsm.Commit.X64.Keep (ult_nat eq_nat sub_nat add_nat)

set_option Elab.async false

@[expose] public section

/-! ## 64-bit operations on small values -/

theorem and63_table : ∀ x < 64, BinOp.apply .and .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 63) = BitVec.ofNat 64 x := by
  decide +kernel

theorem shiftCount_table : ∀ x < 64, shiftCount .W64 (BitVec.ofNat 64 x) = x := by
  decide +kernel

/-- `a << m` of a value that does not overflow. -/
theorem shl_nat {a m : Nat} (hm : m < 64) (h : a * 2 ^ m < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 m) = BitVec.ofNat 64 (a * 2 ^ m) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_table m hm]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show a < 2 ^ 64 from lt_of_le_of_lt (Nat.le_mul_of_pos_right a (Nat.two_pow_pos m)) h)]

/-- `a * b` of values whose product does not overflow. -/
theorem mul_nat {a b : Nat} :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_mul]

/-- `a + (2^64 - 1)`, from `a ≥ 1`, is `a - 1`. -/
theorem add_m1 {a : Nat} (h1 : 1 ≤ a) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 64 (a - 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofNat 64 18446744073709551615 = -BitVec.ofNat 64 1 by decide, ← BitVec.sub_eq_add_neg,
    BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) h1]

/-- `q - (2^64 - 1) - 1`, R14's task count from a quotient `q` and a zero remainder, is `q`. -/
theorem r14_nat (q : BitVec 64) :
    BinOp.apply .sub .W64 (BinOp.apply .sub .W64 q (BitVec.ofNat 64 18446744073709551615)) (BitVec.ofNat 64 1) = q := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofNat 64 18446744073709551615 = -BitVec.ofNat 64 1 by decide, BitVec.sub_neg,
    BitVec.add_sub_cancel]

/-- A power of two below `2^m` has no bit in common with `2^m`. -/
theorem pred_and_pow {a m : Nat} (h : a ≤ m) : (2 ^ a - 1) &&& 2 ^ m = 0 := by
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 h)

/-- `2^63 >> clz(q)`, `q` a 16-bit value zero-extended, is `2^log2 q`. -/
theorem pp_eval {v : BitVec 64} {q : Nat} (hq : (low .W16 v).toNat = q) (h0 : 0 < q) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 9223372036854775808)
      (UnOp.apply .clz .W64 (UnOp.apply (.zext .W16) .W32 v)) = BitVec.ofNat 64 (2 ^ Nat.log2 q) := by
  have hq16 : q < 2 ^ 16 := hq ▸ (low .W16 v).isLt
  have hz : (UnOp.apply (.zext .W16) .W32 v).toNat = q := by
    simp only [UnOp.apply, ext, BitVec.toNat_setWidth, hq, show Width.W32.bits = 32 from rfl]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hz0 : UnOp.apply (.zext .W16) .W32 v ≠ 0#64 := fun h => by rw [h] at hz; simp at hz; omega
  have hl : Nat.log2 q < 16 := (Nat.log2_lt (by omega)).mpr hq16
  have hc : (UnOp.apply .clz .W64 (UnOp.apply (.zext .W16) .W32 v)).toNat = 63 - Nat.log2 q := by
    rw [show UnOp.apply .clz .W64 (UnOp.apply (.zext .W16) .W32 v) = (UnOp.apply (.zext .W16) .W32 v).clz by
      simp only [UnOp.apply, low_W64, ext_W64]]
    rw [ProverAsm.Commit.X64.Keep.clz_toNat hz0, hz]
  have hs : shiftCount .W64 (UnOp.apply .clz .W64 (UnOp.apply (.zext .W16) .W32 v)) = 63 - Nat.log2 q := by
    rw [← shiftCount_table _ (show 63 - Nat.log2 q < 64 by omega), ← hc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  rw [show ∀ (x : BitVec 64) (n : Nat), (x.ushiftRight n).toNat = x.toNat >>> n from fun _ _ => rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    show (9223372036854775808 : Nat) % 2 ^ 64 = 2 ^ (Nat.log2 q + (63 - Nat.log2 q)) by
      rw [show Nat.log2 q + (63 - Nat.log2 q) = 63 by omega]; rfl,
    Nat.pow_add, Nat.mul_div_cancel _ (Nat.two_pow_pos _),
    Nat.mod_eq_of_lt (show 2 ^ Nat.log2 q < 2 ^ 64 from Nat.pow_lt_pow_right (by decide) (by omega))]

section
variable [Host]

/-- The window's rows are the domain's when the plan does not read the lanes. -/
theorem Pre.rows_full {c : Call} (h : Pre c) (hrl : c.plan.readsLanes = false) : c.a.windowRows = 2 ^ c.a.N := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, hrows, -⟩ := h.pre
  rcases hrows with he | ⟨-, hr⟩
  · exact he
  have hr' := (ProverAsm.Contract.Commit.BlockLog.rebuildsFromLanes_iff _ _ _ _).2 hr
  simp only [ProverAsm.Model.Ntt.Plan.rebuildsFromLanes, Bool.and_eq_true] at hr'
  have h1 : c.plan.readsLanes = true := hr'.1
  rw [hrl] at h1
  cases h1

/-- **A byte of the cuts' regions** is none of the runtime's at the entry and no worker's scratch, and is data
memory at the entry. -/
theorem Pre.regs_safe {c : Call} (h : Pre c) {q : BitVec 64} (hq : InRegions c.regs q) :
    ¬ c.σ.own q ∧ ¬ InRegions (c.sc.regions c.T) q ∧ (c.m0.dmem.get? q).isSome := by
  obtain ⟨-, -, hRt, -, -, -, -, -, -, -, ev, tb, -, hrdx, -, -, -, -, -, -, -, -, hr8, -, -, -, -, -, -, -, -, -,
    -, hmap8, -, -, hmapres, hR, hSP, -, -, -, -, -, -, hSA, -⟩ := h.pre
  obtain ⟨hall, -⟩ := h.entry_facts
  let rs := (off (rspOf c.m0) 8, 8) :: (c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++
    tableRegions transformTables ++ trInl c.sc)
  have mem : ∀ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb, r ∈ rs := fun r hr ↦
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hr))
  -- a byte of one of `rs`, data memory at the entry
  have ofRs : ∀ r ∈ rs, InRange r.1 r.2 q → (c.m0.dmem.get? q).isSome →
      ¬ c.σ.own q ∧ ¬ InRegions (c.sc.regions c.T) q ∧ (c.m0.dmem.get? q).isSome := fun r hr hin hm ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hin
    exact ⟨(hR.1 r hr).2.1 i hi, fun hs ↦ hSP _ hs ⟨r, hr, hin⟩, hm⟩
  -- the entry's regions' bytes are data memory
  have hmap : ∀ x ∈ [(rspOf c.m0 - BitVec.ofNat 64 fsz, fsz + 8), (reg c.m0 .rdx, 33),
      (reg c.m0 .rsi, 48), (reg c.m0 .r8, 32), (reg c.m0 .rdi, 48), (addrOf topologyLabel, 20)],
      InRange x.1 x.2 q → (c.m0.dmem.get? q).isSome := fun x hx hin ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hin
    exact (hall x hx).2 i hi
  obtain ⟨r, hr, hin⟩ := hq
  simp only [Call.regs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · -- the frame: the stack at the entry, or the stack argument above the return address
    have hS0 := hRt.1.1
    have hS := h.stack
    have hr8 := hRt.1.2.1
    have hnw := (hR.1 _ List.mem_cons_self).1.1
    unfold NoWrap at hnw
    simp only [off] at hnw hmap8
    unfold InRange at hin
    simp only [fsz] at hin hS
    by_cases hlo : (q - (rspOf c.m0 - BitVec.ofNat 64 624)).toNat < 632
    · have hsr : scratchRet c.m0 c.S q := by
        unfold scratchRet InRange
        have : c.S < 2 ^ 64 := by omega
        bv_omega
      have hs := h.safe_stack hsr
      exact ⟨hs.own, hs.scr, hs.mapped⟩
    · have hin' : InRange (off (rspOf c.m0) 8) 8 q := by
        unfold InRange off
        bv_omega
      obtain ⟨i, hi, rfl⟩ := inRange_off hin'
      exact ofRs _ List.mem_cons_self hin' (hmap8 i hi)
  · -- the window's header, inside its `windowBytes`
    refine ofRs (c.a.win, windowBytes) (mem _ (by simp [TransformArgs.regions])) ?_ (hmap (reg c.m0 .rdx, 33) (by simp) hin)
    rw [← hrdx]
    unfold InRange at hin ⊢
    simp only [windowBytes] at hin ⊢
    omega
  · exact ofRs (reg c.m0 .rsi, nttBytes) (mem _ (by simp [TransformArgs.regions, nttRegions])) hin
      (hmap (reg c.m0 .rsi, 48) (by simp) hin)
  · exact ofRs (c.a.src, 32) (mem _ (by simp [TransformArgs.regions])) (by rw [← hr8]; exact hin)
      (hmap (reg c.m0 .r8, 32) (by simp) hin)
  · exact ofRs (reg c.m0 .rdi, 48) (mem _ (by simp [TransformArgs.regions])) hin
      (hmap (reg c.m0 .rdi, 48) (by simp) hin)
  · have hd : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := .inr (.inl hin)
    obtain ⟨-, hown, -, hn⟩ := hSA.2.2.2 q hd
    exact ⟨hown, fun ⟨r, hr, hin⟩ ↦ hn ⟨r, List.mem_append_left _ hr, hin⟩,
      hmap (addrOf topologyLabel, 20) (by simp) hin⟩

end

/-! ## The tile -/

/-- **`transpose_lane_major`'s tile** on rows of `n ≤ 4096` words and `2^m` rows: a power of two `2^a`, `a ≤ m`,
at most `4096` words. -/
theorem tile_pow {n m : Nat} (hn0 : 0 < n) (hn : n ≤ 4096) :
    ∃ a, ProverAsm.Model.Ntt.tileRows n (2 ^ m) = 2 ^ a ∧ a ≤ m ∧ 2 ^ a * n ≤ 4096 := by
  have hq : 0 < 4096 / n := Nat.div_pos hn hn0
  have hl : 2 ^ Nat.log2 (4096 / n) ≤ 4096 / n := Nat.log2_self_le (by omega)
  have hqn : 4096 / n * n ≤ 4096 := Nat.div_mul_le_self 4096 n
  unfold ProverAsm.Model.Ntt.tileRows
  rcases Nat.le_total (Nat.log2 (4096 / n)) m with h | h
  · refine ⟨Nat.log2 (4096 / n), Nat.min_eq_left (Nat.pow_le_pow_right (by decide) h), h, ?_⟩
    exact le_trans (Nat.mul_le_mul_right n hl) hqn
  · refine ⟨m, Nat.min_eq_right (Nat.pow_le_pow_right (by decide) h), le_refl m, ?_⟩
    exact le_trans (Nat.mul_le_mul_right n (le_trans (Nat.pow_le_pow_right (by decide) h) hl)) hqn

/-- A byte merged into the low half of a word: its low half. -/
theorem low16_replaceLow (x : BitVec 64) (v : BitVec 16) : low .W16 (x.replaceLow v) = v := by
  show (x.replaceLow v).setWidth 16 = v
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.replaceLow, BitVec.drop, hi, show i < 64 by omega]
  rw [BitVec.getElem_append]
  simp [hi]

/-- A worker's scratch line's block is among the scratches' bytes. -/
theorem blocks_regions {sc : Scratches} {T : Nat} {p : BitVec 64} (h : InRegions (sc.blocks T) p) :
    InRegions (sc.regions T) p := by
  obtain ⟨r, hr, hin⟩ := h
  simp only [Scratches.blocks, List.mem_map, List.mem_range] at hr
  obtain ⟨i, hi, rfl⟩ := hr
  exact ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, by simp⟩, hin⟩

/-! ## The step -/

section
variable [Host] {k : Nat} {c : Call} {PM : PMem}

/-- A byte of the stack at the entry below the frame is in the outer memory. -/
theorem Pre.stack_out (hp : Pre c) {a : BitVec 64} (hs : scratchRet c.m0 c.S a)
    (hlo : a.toNat < (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat) : c.Out a := by
  obtain ⟨-, -, hRt, -, -, -, -, -, -, -, ev, tb, -, hrdx, -, -, -, -, -, -, -, -, hr8, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hR, -, -, -, -, -, -, -, hSA, -⟩ := hp.pre
  have hS0 := hRt.1.1
  have hnwS : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) := by
    have := hRt.1.2.1
    have := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf c.m0) (n := c.S) hS0
    unfold NoWrap
    omega
  let rs := (off (rspOf c.m0) 8, 8) :: (c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++
    tableRegions transformTables ++ trInl c.sc)
  have mem : ∀ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb, r ∈ rs := fun r hr ↦
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hr))
  have ofRs : ∀ r ∈ rs, InRange r.1 r.2 a → False := fun r hr hin ↦
    not_both_of_apart (hR.1 r hr).1.2 (hR.1 r hr).1.1 hnwS hin hs
  rintro ⟨r, hr, hin⟩
  simp only [Call.regs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · -- the frame and the stack argument: the stack argument is a region apart from the stack
    by_cases ha : InRange (off (rspOf c.m0) 8) 8 a
    · exact ofRs _ List.mem_cons_self ha
    have hS := hp.stack
    have hS1 := hRt.1.2.1
    unfold InRange at hin ha
    simp only [off, fsz] at hin hlo hS ha
    have := a.isLt
    have := (rspOf c.m0).isLt
    have e624 : (rspOf c.m0 - BitVec.ofNat 64 624).toNat = (rspOf c.m0).toNat - 624 :=
      ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
    rw [e624] at hlo
    rw [BitVec.toNat_sub, e624] at hin
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at ha
    omega
  · refine ofRs (c.a.win, windowBytes) (mem _ (by simp [TransformArgs.regions])) ?_
    rw [← hrdx]
    unfold InRange at hin ⊢
    simp only [windowBytes] at hin ⊢
    omega
  · exact ofRs (reg c.m0 .rsi, nttBytes) (mem _ (by simp [TransformArgs.regions, nttRegions])) hin
  · exact ofRs (c.a.src, 32) (mem _ (by simp [TransformArgs.regions])) (by rw [← hr8]; exact hin)
  · exact ofRs (reg c.m0 .rdi, 48) (mem _ (by simp [TransformArgs.regions])) hin
  · exact (hSA.2.2.2 a (.inr (.inl hin))).1 hs

omit [Host] in
/-- A smaller stack's bytes below RSP are a larger one's. -/
theorem scratch_mono {m : MachineData} {S S' : Nat} (hS : S ≤ (rspOf m).toNat) (hle : S' ≤ S)
    {p : BitVec 64} (hp : scratch m S' p) : scratch m S p := by
  unfold scratch InRange at *
  have := p.isLt
  have := (rspOf m).isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hp ⊢
  rw [Nat.mod_eq_of_lt (show S' < 2 ^ 64 by omega)] at hp
  rw [Nat.mod_eq_of_lt (show S < 2 ^ 64 by omega)]
  omega

/-- **From `c196`**: `transpose_lane_major`'s setup, its asserts refuted, then `__tls_get_addr`'s call into
`c291`. -/
theorem Call.s196 (hk : Placed code k) (hp : Pre c) (hPM : PMOk c PM) (hT : PMTls c PM) {Sr : Nat}
    (htls : TlsGetAddrSpec c.rt Sr (c.sc.tbs 0)) (hplt : PltJmp "__tls_get_addr") (hSr : Sr ≤ c.S - fsz) :
    c.From k PM c196 (c.Lands k PM c291) := by
  intro g st hA
  change At2 k c.m0 fsz c.Out (c.heap 196) c196 (fact c PM 196) g st at hA
  have hb := hA.p.1.2
  have hB := hb.b0
  have hrl : c.plan.readsLanes = false := hb.rl (by decide) (by decide)
  obtain ⟨h28, h39⟩ := hb.g28 rfl
  obtain ⟨_, _, -, -, hwin, -, hs1, hsN, hN63, -, -, h8, h16, h24, hlen, hnl0, hnlN, -⟩ := hp.args
  have hn0 := hp.num_pos
  have hn4 := hp.num_le
  have hfull := hp.rows_full hrl
  -- the numbers
  generalize hn : c.a.numNtts = n at *
  generalize hmdef : c.a.N - c.a.start = m at *
  have hm63 : m < 64 := by omega
  have hmN : 2 ^ m ≤ 2 ^ c.a.N := Nat.pow_le_pow_right (by decide) (by omega)
  have hwn : c.a.windowRows * n < 2 ^ 64 := hwin.2.1.1
  have hnm : n * 2 ^ m < 2 ^ 64 := by
    have := Nat.mul_le_mul_left n hmN
    rw [hfull] at hwn
    rw [Nat.mul_comm] at hwn
    omega
  have hlenlt : c.a.msg.length < 2 ^ 64 := h16.1
  obtain ⟨a, htr, ham, htrn⟩ := tile_pow (m := m) hn0 hn4
  generalize htrd : ProverAsm.Model.Ntt.tileRows n (2 ^ m) = tr at *
  subst htr
  have hq0 : 0 < 4096 / n := Nat.div_pos hn4 hn0
  -- the divisions' results, as ghosts `56` to `61`
  let A6 : BitVec 64 := BinOp.apply .merge .W16 (BitVec.ofNat 64 c.a.msg.length) (BitVec.ofNat 64 4096)
  let dq : Nat := (low .W16 A6).toNat / (low .W16 (BitVec.ofNat 64 n)).toNat
  let dr : Nat := (low .W16 A6).toNat % (low .W16 (BitVec.ofNat 64 n)).toNat
  let R : BitVec 64 := BitVec.ofNat 64 (n * 2 ^ m)
  let D : BitVec 64 := BitVec.ofNat 64 (2 ^ a * n)
  let g1 := setG (setG (setG (setG (setG (setG g 56 (A6.replaceLow (BitVec.ofNat 16 dq))) 57
    ((BitVec.ofNat 64 0).replaceLow (BitVec.ofNat 16 dr))) 58 (udivW .W32 (UnOp.apply .trunc .W32 R) D)) 59
    (umodW .W32 (UnOp.apply .trunc .W32 R) D)) 60 (udivW .W64 R D)) 61 (umodW .W64 R D)
  have hr : ∀ j, 41 ≤ j → ∀ p ∈ c196.rs, p.1 ≠ j := fun j hj p hp => by
    have : ∀ p ∈ c196.rs, p.1 < 20 := by decide
    have := this p hp
    omega
  obtain ⟨f56, f57, f58, f59, f60, f61⟩ := c196_free
  have hA1 : At2 k c.m0 fsz c.Out (c.heap 196) c196 (fact c PM 196) g1 st :=
    Call.upd hPM (Call.upd hPM (Call.upd hPM (Call.upd hPM (Call.upd hPM (Call.upd hPM hA (by decide)
      (hr 56 (by decide)) f56) (by decide) (hr 57 (by decide)) f57) (by decide) (hr 58 (by decide)) f58)
      (by decide) (hr 59 (by decide)) f59) (by decide) (hr 60 (by decide)) f60) (by decide) (hr 61 (by decide)) f61
  have eg : ∀ j, j < 56 → g1 j = g j := fun j hj => by
    simp only [g1]
    rw [setG_ne (by omega), setG_ne (by omega), setG_ne (by omega), setG_ne (by omega), setG_ne (by omega),
      setG_ne (by omega)]
  have hAp : Plain c196 := ⟨rfl, rfl, fun q hq => List.mem_singleton.mp hq⟩
  -- the values the walks read
  have v21 : (c196.envAt k g1 st.data).vars 21 = BitVec.ofNat 64 c.a.N := by
    show g1 21 = _
    rw [eg 21 (by decide)]
    exact ofNat_of_toNat hB.logd
  have v2 : (c196.envAt k g1 st.data).vars 2 = BitVec.ofNat 64 c.a.start := ofNat_of_toNat (g_start hp hA1)
  have v28 : (c196.envAt k g1 st.data).vars 28 = BitVec.ofNat 64 (2 ^ c.a.N) := by
    show g1 28 = _
    rw [eg 28 (by decide), ← hfull]
    exact ofNat_of_toNat h28
  have v56 : (c196.envAt k g1 st.data).vars 56 = A6.replaceLow (BitVec.ofNat 16 dq) := by
    show g1 56 = _
    simp only [g1]
    rw [setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_ne (by decide),
      setG_eq]
  have l16 : (c196.envAt k g1 st.data).load 1 16 8 = BitVec.ofNat 64 n := Call.win_load hp hA1 hAp rfl (o := 16) (by decide) hwin.2.2.1
  have l8 : (c196.envAt k g1 st.data).vars 39 = BitVec.ofNat 64 (c.a.windowRows * n) := by
    show g1 39 = _
    rw [eg 39 (by decide)]
    exact ofNat_of_toNat h39
  have s24 : (c196.envAt k g1 st.data).load 3 24 8 = BitVec.ofNat 64 c.a.nLanes :=
    Call.src_load hp hA1 hAp (by decide) (o := 24) (by decide) (by decide) h24
  have s16 : (c196.envAt k g1 st.data).load 3 16 8 = BitVec.ofNat 64 c.a.msg.length :=
    Call.src_load hp hA1 hAp (by decide) (o := 16) (by decide) (by decide) h16
  -- arithmetic on them
  have a_sub : BinOp.apply .sub .W64 (BitVec.ofNat 64 c.a.N) (BitVec.ofNat 64 c.a.start) = BitVec.ofNat 64 m := by
    rw [sub_nat hsN (by omega), hmdef]
  have a_and : BinOp.apply .and .W32 (BitVec.ofNat 64 m) (BitVec.ofNat 64 63) = BitVec.ofNat 64 m :=
    and63_table m hm63
  have a_rows : BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 m) = BitVec.ofNat 64 (2 ^ m) := by
    rw [shl_nat hm63 (by rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hm63), Nat.one_mul]
  have a_dom : BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 c.a.N) = BitVec.ofNat 64 (2 ^ c.a.N) := by
    rw [shl_nat (by omega) (by rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)), Nat.one_mul]
  have a_nm : BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 m) = BitVec.ofNat 64 (n * 2 ^ m) :=
    shl_nat hm63 hnm
  have a_lm : BinOp.apply .shl .W64 (BitVec.ofNat 64 c.a.nLanes) (BitVec.ofNat 64 m) =
      BitVec.ofNat 64 (c.a.nLanes * 2 ^ m) := shl_nat hm63 (by rw [← hlen]; exact hlenlt)
  have t_n : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have t_l : (BitVec.ofNat 64 c.a.nLanes).toNat = c.a.nLanes := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have t_len : (BitVec.ofNat 64 c.a.msg.length).toNat = c.a.msg.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlenlt
  have t_lm : (BitVec.ofNat 64 (c.a.nLanes * 2 ^ m)).toNat = c.a.nLanes * 2 ^ m := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by rw [← hlen]; exact hlenlt)
  have t_nm : (BitVec.ofNat 64 (n * 2 ^ m)).toNat = n * 2 ^ m := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hnm
  have t_wn : (BitVec.ofNat 64 (c.a.windowRows * n)).toNat = c.a.windowRows * n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hwn
  have t_dom : (BitVec.ofNat 64 (2 ^ c.a.N)).toNat = 2 ^ c.a.N := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have t_4097 : (BitVec.ofNat 64 4097).toNat = 4097 := rfl
  have t_0 : (BitVec.ofNat 64 0).toNat = 0 := rfl
  have hnmN : n * 2 ^ m ≤ c.a.windowRows * n := by rw [Nat.mul_comm, hfull]; exact Nat.mul_le_mul_right n hmN
  have hlenm : c.a.msg.length = c.a.nLanes * 2 ^ m := hlen
  have cmp_eqT : ∀ x y : BitVec 64, CmpOp.apply .eq .W64 x y = decide (x.toNat = y.toNat) := fun x y => by
    rw [cmp_eq]
    simp [BitVec.toNat_eq]
  have hnwS := hwin.2.1.1
  refine At2.walk (cuts := cuts) (jt := jt) hk hA1 w196 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_,
      fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- 1579, `assert_eq!(rows, 1 << log_d)`: the window is the domain
    exfalso
    obtain ⟨h0, -⟩ := hc
    simp only [SBool.eval, Sym.eval, v28, v21, a_dom, cmp_eqT, t_dom, Bool.not_eq_true', decide_eq_false_iff_not] at h0
    exact h0 trivial
  · -- 1554, the window's slice of `num_ntts << (log_d - start)` words: at most the window's
    exfalso
    obtain ⟨h0, -⟩ := hc
    simp only [SBool.eval, Sym.eval, l16, l8, v21, v2, a_sub, a_and, a_nm, cmp_ult, cmp_eqT, t_nm, t_wn,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h0
    omega
  · -- 1584, `n_lanes ≠ 0`
    exfalso
    obtain ⟨h0, -⟩ := hc
    simp only [SBool.eval, Sym.eval, s24, ProverAsm.Commit.X64.Absorb.and_self_apply, cmp_eqT, t_l, t_0,
      decide_eq_true_eq] at h0
    omega
  · -- 1589, `n_lanes ≤ num_ntts`
    exfalso
    obtain ⟨h0, -⟩ := hc
    simp only [SBool.eval, Sym.eval, s24, l16, cmp_ult, t_l, t_n, decide_eq_true_eq] at h0
    omega
  · -- 1596, the message's length `n_lanes << (log_d - start)`
    exfalso
    obtain ⟨h0, -⟩ := hc
    simp only [SBool.eval, Sym.eval, s24, s16, v21, v2, a_sub, a_and, a_lm, cmp_eqT, t_len, t_lm,
      Bool.not_eq_true', decide_eq_false_iff_not] at h0
    exact h0 hlenm
  · -- 1601, `num_ntts ≤ 4096`, the tile (`TransformPre`'s bound)
    exfalso
    obtain ⟨h0, -⟩ := hc
    simp only [SBool.eval, Sym.eval, l16, cmp_ult, t_n, t_4097, Bool.not_eq_true', decide_eq_false_iff_not] at h0
    omega
  -- 233, `divw %di`: `4096 / num_ntts`, then `w234`
  obtain ⟨-, -, -, -, -, -, -, s6rdx, s6rdi, -, -, s1rdx, -, s2rdx, r10eq⟩ := w196_regs
  obtain ⟨d6rax, d1rax, d2rax, d1r10, hσ279, hσ273⟩ := w196_div
  obtain ⟨d, pc⟩ := s
  change pc = Host.addrOf (k + 233) at hpc
  subst hpc
  have hrax : d.regs.get64 .rax = A6 := (hm.regs .rax _ d6rax).trans (by
    simp only [Sym.eval, mS, s24, v21, v2, a_sub, a_and, a_lm, ← hlenm]; rfl)
  have hrdx : d.regs.get64 .rdx = BitVec.ofNat 64 0 := hm.regs .rdx _ s6rdx
  have hrdi : d.regs.get64 .rdi = BitVec.ofNat 64 n := (hm.regs .rdi _ s6rdi).trans l16
  have hlow : (low .W16 (BitVec.ofNat 64 n)).toNat = n := by
    rw [toNat_low, t_n, show Width.W16.bits = 16 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have hdiv : (low .W16 A6).toNat = 4096 := by
    show (low .W16 ((BitVec.ofNat 64 c.a.msg.length).replaceLow (low .W16 (BitVec.ofNat 64 4096)))).toNat = 4096
    rw [low16_replaceLow]
    rfl
  have hdq : dq = 4096 / n := by
    show (low .W16 A6).toNat / (low .W16 (BitVec.ofNat 64 n)).toNat = _
    rw [hdiv, hlow]
  have v57 : (c196.envAt k g1 st.data).vars 57 = (BitVec.ofNat 64 0).replaceLow (BitVec.ofNat 16 dr) := by
    show g1 57 = _
    simp only [g1]
    rw [setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_eq]
  refine Eventually.bind (ProverAsm.Bus.X64.BalanceCallees.TasksNext.step_divw (placed_infix hk code_div196.1) hm
    (by rw [hrdx]; rfl)
    (by
      rw [hrdi]
      intro h
      have := congrArg BitVec.toNat h
      rw [hlow] at this
      simp at this
      omega)
    (by rw [hrax, hrdi, hdiv, hlow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by decide))
    (i := 56) (j := 57) (by rw [hrax, hrdi]; exact v56) (by rw [hrax, hrdx, hrdi]; exact v57))
    fun s' ⟨hps, hms⟩ => ?_
  -- the tile
  have h56 : (low .W16 ((c196.envAt k g1 st.data).vars 56)).toNat = 4096 / n := by
    rw [v56, low16_replaceLow, BitVec.toNat_ofNat, hdq]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by decide))
  have a_pp := pp_eval h56 hq0
  have hP : 2 ^ Nat.log2 (4096 / n) ≤ 4096 :=
    le_trans (Nat.log2_self_le (by omega)) (Nat.div_le_self _ _)
  have hP0 : 0 < 2 ^ Nat.log2 (4096 / n) := Nat.two_pow_pos _
  have hm0 : 0 < 2 ^ m := Nat.two_pow_pos _
  have hm64 : 2 ^ m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hm63
  have htr : min (2 ^ Nat.log2 (4096 / n)) (2 ^ m) = 2 ^ a := htrd
  have t_P : (BitVec.ofNat 64 (2 ^ Nat.log2 (4096 / n))).toNat = 2 ^ Nat.log2 (4096 / n) := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have t_rows : (BitVec.ofNat 64 (2 ^ m)).toNat = 2 ^ m := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hm64
  have a_m1r := add_m1 (a := 2 ^ m) hm0
  have a_m1p := add_m1 (a := 2 ^ Nat.log2 (4096 / n)) hP0
  have hmS : mS.eval (c196.envAt k g1 st.data) = BitVec.ofNat 64 m := by
    simp only [mS, Sym.eval, v21, v2, a_sub, a_and]
  have hTile : tileS.eval (c196.envAt k g1 st.data) = BitVec.ofNat 64 (2 ^ a) := by
    simp only [tileS, rowsS, ppS, Sym.eval, SBool.eval, hmS, a_rows, a_pp, cmp_ult, t_P, t_rows]
    split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> (congr 1; omega)
  have v58 : (c196.envAt k g1 st.data).vars 58 = udivW .W32 (UnOp.apply .trunc .W32 R) D := by
    show g1 58 = _
    simp only [g1]
    rw [setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_eq]
  have v59 : (c196.envAt k g1 st.data).vars 59 = umodW .W32 (UnOp.apply .trunc .W32 R) D := by
    show g1 59 = _
    simp only [g1]
    rw [setG_ne (by decide), setG_ne (by decide), setG_eq]
  have v60 : (c196.envAt k g1 st.data).vars 60 = udivW .W64 R D := by
    show g1 60 = _
    simp only [g1]
    rw [setG_ne (by decide), setG_eq]
  have v61 : (c196.envAt k g1 st.data).vars 61 = umodW .W64 R D := by
    show g1 61 = _
    simp only [g1]
    rw [setG_eq]
  have hquot : n * 2 ^ m / (2 ^ a * n) = 2 ^ m / 2 ^ a := by
    rw [Nat.mul_comm (2 ^ a) n, Nat.mul_div_mul_left _ _ hn0]
  have hrem : n * 2 ^ m % (2 ^ a * n) = 0 := by
    rw [Nat.mul_comm (2 ^ a) n, Nat.mul_mod_mul_left, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 ham), Nat.mul_zero]
  have hD0 : 0 < 2 ^ a * n := Nat.mul_pos (Nat.two_pow_pos a) hn0
  have t_D : D.toNat = 2 ^ a * n := by
    show (BitVec.ofNat 64 (2 ^ a * n)).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  -- R14, the task count, from a quotient `x` and a zero remainder
  have r14v : ∀ x : BitVec 64, UnOp.apply .trunc .W32 x = x →
      (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 18446744073709551615))
        (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = true then BitVec.ofNat 64 1
          else BitVec.ofNat 64 0)) = x := fun x hx => by
    rw [hx, show CmpOp.apply .ult .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = true from rfl]
    exact r14_nat x
  -- `__tls_get_addr`'s call into `c291`
  have callLeaf : ∀ {S : SState} {s1 : MachineState} {q r : Sym},
      Match (c196.envAt k g1 st.data) S s1.data → Stop.Ok (c196.envAt k g1 st.data) k s1 (.call "__tls_get_addr@PLT" 291) →
      callOk2 (σ291 S) [(.rax, 30)] [] c196 c291 7 S limF [] [] = true →
      (c196.dirty ++ limF ++ []).all (covered (σ291 S) (exOf [(.rax, 30)] []) c196 c291) = true →
      σ291 S = σ291v (r14S q r) → S.reg .rdi = some (.label inTaskTlsIndexLabel) →
      S.reg .rsp = some (.ptr 0 0) → ((r14S q r).eval (c196.envAt k g1 st.data)).toNat = 2 ^ m / 2 ^ a →
      Eventually (step1 Host.exe) (fun s => AtStop s ∨ c.Lands k PM c291 s) s1 := by
    intro S s1 q r hm hpc hok hcov hσ hrdi hrsp h31
    have hk1 : Kept st.data.dmem s1.data.dmem := hm.kept_ro hA1.wf
    have hk0 : Kept c.m0.dmem s1.data.dmem := fun p hp => hk1 p (hA1.kept p hp)
    have hw : writesWithin S limF = true := by
      have := hok
      simp only [callOk2, Bool.and_eq_true] at this
      exact this.1.1.1.1.2
    have hW := hm.sameOutside_within hA1.wf hw
    have h17 : g1 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
      rw [← hA1.fixed.base, BitVec.add_sub_cancel]
    have hPM1 : PM 196 g1 s1.data := hPM.frame 196 196 g1 g1 st.data s1.data (.inl rfl) (fun _ _ => rfl)
      (hW.mono fun a h => walkW_of_lim hA1 hAp (fun q hq => .inl (List.mem_singleton.mp hq)) h) hk1 hA1.p.2
    have hb0 : (c196.envAt k g1 st.data).base 0 = g1 17 :=
      Env.base_eq (n := fsz + 8) (by show (c196.regions g1)[0]? = _; rw [Cut.regions_get]; rfl)
    have hrsp1 : rspOf s1.data = g1 17 := by
      rw [show rspOf s1.data = _ from hm.regs .rsp _ hrsp]
      show (c196.envAt k g1 st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    obtain ⟨σ, hpre, hown, hword, hcont⟩ := hT.tls 196 291 g1 s1.data (by decide) hPM1 hrsp1
    have hrdi1 : reg s1.data .rdi = addrOf inTaskTlsIndexLabel := hm.regs .rdi _ hrdi
    obtain ⟨-, -, hRt, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hR, -, -, -, hIDP, -⟩ := hp.pre
    have hnwIT : NoWrap (addrOf inTaskTlsIndexLabel) 16 :=
      (hR.1 (addrOf inTaskTlsIndexLabel, 16) (by simp [inlineDispatchRegions, tlsIndexRegions])).1.1
    have hS0 := hRt.1.1
    have hS := hp.stack
    have e1 : (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat = (rspOf c.m0).toNat - fsz :=
      ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
    have hSS : c.S - fsz ≤ (rspOf s1.data).toNat := by rw [hrsp1, h17, e1]; omega
    -- a byte below RSP for `__tls_get_addr` is in the outer memory
    have hscrOut : ∀ p, scratch s1.data Sr p → c.Out p := fun p hp' => by
      have e2 : (rspOf c.m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sr).toNat = (rspOf c.m0).toNat - fsz - Sr :=
        by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), e1]
      have e3 : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S :=
        ProverAsm.Commit.X64.toNat_sub_ofNat hS0
      unfold scratch InRange at hp'
      rw [hrsp1, h17, BitVec.toNat_sub, e2] at hp'
      have := p.isLt
      have := hRt.1.2.1
      refine hp.stack_out ?_ ?_
      · unfold scratchRet InRange
        rw [BitVec.toNat_sub, e3]
        omega
      · rw [e1]
        omega
    refine Eventually.mono (At2.call hA1 hm hpc (ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt σ)
        ⟨ProverX64V3Clmul.Ntt.Transpose.RtPre.mono hpre hSr, by rw [hrdi1]; exact fun i hi => hk0 _ (hIDP.2.2.1 i hi),
          by rw [hrdi1]; exact hnwIT, hm.df.trans hB.df⟩ rfl
        (Rc := fun a ↦ σ.own a ∨ scratch s1.data Sr a ∨ (fun _ ↦ False) a ∨ (s1.data.dmem.get? a).isNone)
        hok ?_) fun s2 h => .inr ⟨_, h⟩
    intro st2 ⟨⟨σ', hpost, hlive, hrax, _⟩, hdf2⟩
    -- the ghosts at `c291`
    have glow : ∀ j, j < 30 → gC (σ291 S) [(.rax, 30)] [] (c196.envAt k g1 st.data) st2.data j = (c196.envAt k g1 st.data).vars j := fun j hj => by
      have hl : (σ291 S).lookup j = none := by
        rw [hσ]
        have hall : (σ291v (r14S q r)).all (fun q => decide (30 ≤ q.1)) = true := rfl
        cases hl : (σ291v (r14S q r)).lookup j with
        | none => rfl
        | some v =>
          have := List.all_eq_true.mp hall _ (mem_of_lookup hl)
          simp only [decide_eq_true_eq] at this
          omega
      unfold gC
      simp only [List.find?, show ((30 : Nat) == j) = false from by simpa using (show (30 : Nat) ≠ j by omega)]
      simp only [sv, hl, Option.getD_none]
      rfl
    have gσ : ∀ j, j ≠ 30 → gC (σ291 S) [(.rax, 30)] [] (c196.envAt k g1 st.data) st2.data j = (sv (σ291v (r14S q r)) j).eval (c196.envAt k g1 st.data) :=
      fun j hj => by
        unfold gC
        simp only [List.find?, show ((30 : Nat) == j) = false from by simpa using (show (30 : Nat) ≠ j by omega)]
        rw [hσ]
    have glow2 : ∀ j, j < 30 → gC (σ291 S) [(.rax, 30)] [] (c196.envAt k g1 st.data) st2.data j = g j := fun j hj =>
      (glow j hj).trans (eg j (by omega))
    refine ⟨CallEff.of_rtpost hpost hk0 (fun a ha => ?_) (fun a ha => .inl (hscrOut a ha)) (fun _ h => h.elim)
        (fun r b n hr i hi => hk1 _ (hA1.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
      fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq => ?_,
      fun q hq => absurd hq List.not_mem_nil, fun a h => ?_, ?_⟩
    · -- the runtime's new bytes are the outer memory's, or not data memory at the entry
      rcases hown a ha with h | h | h
      · exact .inl fun hr => (hp.regs_safe hr).1 h
      · exact .inr h
      · exact .inl fun hr => (hp.regs_safe hr).2.1 (blocks_regions h)
    · -- the cut's regions are none of the runtime's and off `__tls_get_addr`'s stack
      have hno := hA1.outer r b n hr (by simp [c196, base, baseT]) i hi
      have hreg : InRegions c.regs (b + BitVec.ofNat 64 i) := Classical.not_not.mp hno
      obtain ⟨hown0, hscr0, hmap0⟩ := hp.regs_safe hreg
      rcases h with h | h | h
      · rcases hown _ h with h | h | h
        · exact hown0 h
        · unfold Unm at h
          rw [Option.isNone_iff_eq_none.mp h] at hmap0
          cases hmap0
        · exact hscr0 (blocks_regions h)
      · exact hno (hscrOut _ h)
      · exact h
    · -- the stack argument's alias
      have hBl : BaseLike c291 := baseT_like
      rw [hBl.aliases] at hq
      simp only [stkA, List.mem_singleton] at hq
      subst hq
      have hal := hA1.m.aliases (.ptr 0 632) 6 0 (by unfold Cut2.S; rfl)
      have e0 : ∀ (B : Cut2) (g' : Nat → BitVec 64) (d : MachineData), B.rs = entry.rs ++ [stkR] →
          (B.envAt k g' d).base 0 = g' 17 ∧ (B.envAt k g' d).base 6 = g' 19 := fun B g' d h => by
        refine ⟨Env.base_eq (n := fsz + 8) ?_, Env.base_eq (n := 8) ?_⟩ <;>
          · show (B.regions g')[_]? = _
            rw [Cut.regions_get, h]
            rfl
      obtain ⟨a0, a6⟩ := e0 c196 g1 st.data rfl
      obtain ⟨b0, b6⟩ := e0 c291 (gC (σ291 S) [(.rax, 30)] [] (c196.envAt k g1 st.data) st2.data) st2.data hBl.rs
      show (c291.envAt k _ st2.data).base 0 + BitVec.ofInt 64 632 = _
      rw [b0, b6, glow 17 (by decide), glow 19 (by decide)]
      have : (c196.envAt k g1 st.data).base 0 + BitVec.ofInt 64 632 = (c196.envAt k g1 st.data).base 6 + BitVec.ofInt 64 0 := hal
      rwa [a0, a6] at this
    · -- the frame stays dirty, the source's tag the heap part
      rcases covered_cov (H' := c.heap 291 (gC (σ291 S) [(.rax, 30)] [] (c196.envAt k g1 st.data) st2.data)) (gC_gok _ _ _ _ _) hcov
        (fun _ h => h) a h with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · -- the fact at `c291`
      have hpost' : RtPost c.rt (c.S - fsz) σ σ' (fun _ ↦ False) s1.data st2.data :=
        ⟨hpost.1, hpost.2.1, hpost.2.2.1,
          hpost.2.2.2.1.mono fun p h => h.imp_right (Or.imp_left (scratch_mono hSS hSr)), hpost.2.2.2.2⟩
      refine ⟨⟨by decide, ⟨hdf2, by rw [glow2 21 (by decide)]; exact hB.logd,
        by rw [glow2 29 (by decide)]; exact hB.num⟩,
        fun _ => by rw [glow2 22 (by decide)]; exact hb.g22 (by decide),
        fun _ => by rw [glow2 23 (by decide)]; exact hb.g23 (by decide),
        fun h => absurd h (by decide),
        fun _ => by rw [glow2 25 (by decide)]; exact hb.g25 (by decide),
        fun _ => by rw [glow2 26 (by decide)]; exact hb.g26 (by decide),
        fun _ => by rw [glow2 27 (by decide)]; exact hb.g27 (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun _ _ => hrl, fun _ => ?_, fun h => absurd h (by decide)⟩,
        hcont _ σ' st2.data (fun j hj => glow j (by omega)) hpost' hlive⟩
      have hA4 : 2 ^ a ≤ 4096 := le_trans (Nat.le_mul_of_pos_right _ hn0) htrn
      have t_a : (BitVec.ofNat 64 (2 ^ a)).toNat = 2 ^ a := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hite01 : ∀ b : SBool, (Sym.ite b (.lit 1) (.lit 0)).eval (c196.envAt k g1 st.data) = 0#64 ∨
          (Sym.ite b (.lit 1) (.lit 0)).eval (c196.envAt k g1 st.data) = 1#64 := fun b => by
        simp only [Sym.eval]
        split
        · exact .inr rfl
        · exact .inl rfl
      have l0 : (c196.envAt k g1 st.data).load 1 0 8 = BitVec.ofNat 64 c.a.w.toNat :=
        Call.win_load hp hA1 hAp rfl (o := 0) (by decide)
          (by rw [show ProverAsm.Statement.Commit.off c.a.win 0 = c.a.win from BitVec.add_zero _]; exact hwin.1)
      have s8 : (c196.envAt k g1 st.data).load 3 8 8 = BitVec.ofNat 64 c.a.msgPtr.toNat :=
        Call.src_load hp hA1 hAp (by decide) (o := 8) (by decide) (by decide) h8
      simp only [hn, hmdef, htrd]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [gσ 62 (by decide)]
        show (BinOp.apply .sub .W64 ((c196.envAt k g1 st.data).load 1 16 8) ((c196.envAt k g1 st.data).load 3 24 8)).toNat = _
        rw [l16, s24, sub_nat hnlN (by omega), BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      · rw [gσ 63 (by decide)]
        show (tileS.eval (c196.envAt k g1 st.data)).toNat = _
        rw [hTile, t_a]
      · rw [gσ 64 (by decide)]
        exact hite01 _
      · rw [gσ 65 (by decide)]
        show (rowsS.eval (c196.envAt k g1 st.data)).toNat = _
        simp only [rowsS, Sym.eval, hmS, a_rows]
        exact t_rows
      · rw [gσ 66 (by decide)]
        show (c196.envAt k g1 st.data).load 1 0 8 = _
        rw [l0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · rw [gσ 67 (by decide)]
        show (BinOp.apply .mul .W64 (tileS.eval (c196.envAt k g1 st.data)) ((c196.envAt k g1 st.data).load 1 16 8)).toNat = _
        rw [hTile, l16, mul_nat, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      · rw [gσ 68 (by decide)]
        show (BinOp.apply .shl .W64 ((c196.envAt k g1 st.data).load 1 16 8) (mS.eval (c196.envAt k g1 st.data))).toNat = _
        rw [l16, hmS, a_nm]
        exact t_nm
      · rw [gσ 69 (by decide)]
        show (c196.envAt k g1 st.data).load 3 8 8 = _
        rw [s8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · rw [gσ 78 (by decide)]
        show ((c196.envAt k g1 st.data).load 3 16 8).toNat = _
        rw [s16, t_len]
      · rw [gσ 79 (by decide)]
        show ((c196.envAt k g1 st.data).load 1 16 8).toNat = _
        rw [l16, t_n]
      · show gC (σ291 S) [(.rax, 30)] [] (c196.envAt k g1 st.data) st2.data 30 = _
        simp only [gC, List.find?, beq_self_eq_true]
        rw [show st2.data.regs.get64 .rax = reg st2.data .rax from rfl, hrax, hrdi1, hword.2]
        exact BitVec.add_zero _
      · rw [gσ 31 (by decide)]
        exact h31
  refine walk_then hk w234 hA1.wf ⟨trivial, trivial, trivial, trivial⟩ (by rw [hps]) hms
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- 1608, `assert!(rows % tile_rows == 0)`: both powers of two
    exfalso
    obtain ⟨h0, -⟩ := hc
    simp only [SBool.eval, Sym.eval, v21, v2, a_sub, a_and, a_rows, a_pp, cmp_ult, cmp_eqT, t_P, t_rows,
      a_m1r, a_m1p, Bool.not_eq_true', decide_eq_false_iff_not] at h0
    have hite : (if decide (2 ^ m < 2 ^ Nat.log2 (4096 / n)) = true then BitVec.ofNat 64 (2 ^ m - 1)
        else BitVec.ofNat 64 (2 ^ Nat.log2 (4096 / n) - 1)) = BitVec.ofNat 64 (2 ^ a - 1) := by
      split <;> rename_i h <;>
        simp only [decide_eq_true_eq] at h <;> (congr 1; omega)
    rw [hite] at h0
    apply h0
    have ha64 : 2 ^ a - 1 < 2 ^ 64 := by have := Nat.pow_le_pow_right (show 0 < 2 by decide) ham; omega
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hm64, pred_and_pow ham]
  · -- 278, `divl %r10d`: the dividend and the divisor below `2^32`
    obtain ⟨h0, -⟩ := hc
    change SBool.eval (c196.envAt k g1 st.data) (.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.bin .shl .W64 (.load 1 16 8) mS)
      (.bin .mul .W64 tileS (.load 1 16 8))) (.lit 32)) (.lit 0)) = true at h0
    simp only [SBool.eval, Sym.eval, hmS, hTile, l16] at h0
    rw [a_nm, mul_nat] at h0
    simp only [cmp_eq, decide_eq_true_eq, BinOp.apply, low_W64, ext_W64, shiftCount_table 32 (by decide)] at h0
    have hR32 : n * 2 ^ m < 2 ^ 32 := by
      have := lt32_of_or (L := BitVec.ofNat 64 (2 ^ a * n)) (n := BitVec.ofNat 64 (n * 2 ^ m))
        (by rw [BitVec.or_comm]; exact h0)
      rwa [t_nm] at this
    have hD32 : 2 ^ a * n < 2 ^ 32 := lt_of_le_of_lt htrn (by decide)
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 278) at hpc
    subst hpc
    have hrax : d.regs.get64 .rax = UnOp.apply .trunc .W32 R := (hm.regs .rax _ d1rax).trans (by
      show UnOp.apply .trunc .W32 (BinOp.apply .shl .W64 ((c196.envAt k g1 st.data).load 1 16 8) (mS.eval (c196.envAt k g1 st.data))) = _
      rw [l16, hmS, a_nm])
    have hr10 : d.regs.get64 .r10 = D := (hm.regs .r10 _ d1r10).trans (by
      show BinOp.apply .mul .W64 (tileS.eval (c196.envAt k g1 st.data)) ((c196.envAt k g1 st.data).load 1 16 8) = _
      rw [hTile, l16, mul_nat])
    have hRt : UnOp.apply .trunc .W32 R = R := ext_low_W32 (by rw [t_nm]; exact hR32)
    refine Eventually.bind (step_div (Or.inl rfl) (i := 58) (j := 59) (placed_infix hk code_div196.2.1) hm
      (by rw [hm.regs .rdx _ s1rdx]; rfl)
      (by
        rw [hr10]
        refine low32_of_lt (fun h => ?_) (by rw [t_D]; exact hD32)
        have := congrArg BitVec.toNat h
        rw [t_D] at this
        simp at this
        omega)
      (by rw [hrax, hr10]; exact v58) (by rw [hrax, hr10]; exact v59)) fun s' ⟨hps, hms⟩ => ?_
    have hq58 : udivW .W32 (UnOp.apply .trunc .W32 R) D = BitVec.ofNat 64 (2 ^ m / 2 ^ a) := by
      rw [hRt]
      unfold udivW
      rw [toNat_low, toNat_low, t_nm, t_D, show Width.W32.bits = 32 from rfl, Nat.mod_eq_of_lt hR32,
        Nat.mod_eq_of_lt hD32, hquot]
    have hr59 : umodW .W32 (UnOp.apply .trunc .W32 R) D = BitVec.ofNat 64 0 := by
      rw [hRt]
      unfold umodW
      rw [toNat_low, toNat_low, t_nm, t_D, show Width.W32.bits = 32 from rfl, Nat.mod_eq_of_lt hR32,
        Nat.mod_eq_of_lt hD32, hrem]
    have hq32 : 2 ^ m / 2 ^ a < 2 ^ 32 :=
      lt_of_le_of_lt (le_trans (Nat.div_le_self _ _) (Nat.le_mul_of_pos_left (2 ^ m) hn0)) hR32
    refine walk_then hk w279 hA1.wf ⟨rfl, trivial⟩ (by rw [hps]) hms
      ⟨fun s ⟨hm', _, hpc'⟩ => callLeaf hm' hpc' w279_0 w279_cov hσ279 tls_regs.1 tls_regs.2.1 ?_, trivial⟩
    show ((r14S (.un .trunc .W32 (.var 58)) (.var 59)).eval (c196.envAt k g1 st.data)).toNat = _
    simp only [r14S, Sym.eval, SBool.eval, v58, v59, hq58, hr59]
    have hq64 : 2 ^ m / 2 ^ a < 2 ^ 64 := lt_trans hq32 (by decide)
    rw [r14v _ (ext_low_W32 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq64]; exact hq32)), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hq64
  · -- 272, `divq %r10`
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 272) at hpc
    subst hpc
    have hrax : d.regs.get64 .rax = R := (hm.regs .rax _ d2rax).trans (by
      show BinOp.apply .shl .W64 ((c196.envAt k g1 st.data).load 1 16 8) (mS.eval (c196.envAt k g1 st.data)) = _
      rw [l16, hmS, a_nm])
    have hr10 : d.regs.get64 .r10 = D := (hm.regs .r10 _ (r10eq.symm.trans d1r10)).trans (by
      show BinOp.apply .mul .W64 (tileS.eval (c196.envAt k g1 st.data)) ((c196.envAt k g1 st.data).load 1 16 8) = _
      rw [hTile, l16, mul_nat])
    refine Eventually.bind (step_div (Or.inr rfl) (i := 60) (j := 61) (placed_infix hk code_div196.2.2) hm
      (by rw [hm.regs .rdx _ s2rdx]; rfl)
      (by
        rw [hr10, low_W64]
        intro h
        have := congrArg BitVec.toNat h
        rw [t_D] at this
        simp at this
        omega)
      (by rw [hrax, hr10]; exact v60) (by rw [hrax, hr10]; exact v61)) fun s' ⟨hps, hms⟩ => ?_
    have hq60 : udivW .W64 R D = BitVec.ofNat 64 (2 ^ m / 2 ^ a) := by
      unfold udivW
      rw [low_W64, low_W64, t_nm, t_D, hquot]
    have hr61 : umodW .W64 R D = BitVec.ofNat 64 0 := by
      unfold umodW
      rw [low_W64, low_W64, t_nm, t_D, hrem]
    refine walk_then hk w273 hA1.wf ⟨rfl, trivial⟩ (by rw [hps]) hms
      ⟨fun s ⟨hm', _, hpc'⟩ => callLeaf hm' hpc' w273_0 w273_cov hσ273 tls_regs.2.2.1 tls_regs.2.2.2.1 ?_,
        trivial⟩
    show ((r14S (.var 60) (.var 61)).eval (c196.envAt k g1 st.data)).toNat = _
    simp only [r14S, Sym.eval, SBool.eval, v60, v61, hq60, hr61]
    rw [show CmpOp.apply .ult .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = true from rfl]
    simp only [↓reduceIte]
    rw [r14_nat, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hm64)

end

end

end ProverX64V3Clmul.Ntt.Transform
