module

public import NativeRustcVmX64.Sumcheck.QueryOpenings.Exit
public import NativeRustcVmX64.Transcript.Arith

/-!
# `TState::query_openings`: the entry (x86-64)

`b0` pushes RBP to RBX, reserves the frame and tests `i` against the root count (below `7`:
`TStateAt`), else `b8` (`None`); `b1` reads root `i`'s width and row, `None` when the row is the
wider; `b2` tests the width against `65` (never more: the precondition); `b3` keeps the output's
and the `TState`'s addresses, the root's height, row and digest in the frame (`Loc`), and tests
the query count. `entry_spec`: on to `b4` with queries, `b10` without (`E`).
-/

namespace NativeRustcVmX64.Sumcheck.QueryOpenings

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeVm.Model NativeRustcVm.Transcript

@[expose] public section

/-- The frame's words `b3` stores: the output's and the `TState`'s addresses, root `i`'s height,
row and digest (its words `3` to `0`). -/
structure Loc [Kraken.Labels] (m0 : MachineData) (root : RootW) (d : MachineData) : Prop where
  out : FW m0 d 16 (UInt64.ofBitVec (outQ m0))
  t : FW m0 d 24 (UInt64.ofBitVec (tQ m0))
  h : FW m0 d 80 root.height.toUInt64
  row : FW m0 d 88 root.row.toUInt64
  d3 : FW m0 d 96 root.digest[3]
  d2 : FW m0 d 104 root.digest[2]
  d1 : FW m0 d 112 root.digest[1]
  d0 : FW m0 d 120 root.digest[0]

/-- Root `i`, as the entry checks it. -/
structure RootOk (s : TState) (m0 : MachineData) (root : RootW) : Prop where
  get : s.roots[iQ m0]? = some root
  row : root.row ≤ root.width
  width : root.width ≤ 64
  height : root.height < 2 ^ 64

/-- **After the entry**: the frame's words, the `TState` and the queries as they were, the
`MerkleW` in RBX, the queries in R12, their count in R15, the width in RBP, the zeros in R14. -/
structure E [Kraken.Labels] (a : NativeRustcVm.Region) (s : TState) (Q : Array UInt64) (m0 : MachineData)
    (root : RootW) (d : MachineData) : Prop where
  fr : QF m0 8 d
  loc : Loc m0 root d
  ts : TStateAt d.dmem (tQ m0) a s
  qs : NativeRustcVm.WordsAt d.dmem (posQ m0) Q.toList
  rbx : reg d .rbx = mwQ m0
  r12 : reg d .r12 = posQ m0
  r15 : reg d .r15 = reg m0 .r8
  rbp : reg d .rbp = BitVec.ofNat 64 root.width
  r14 : reg d .r14 = BitVec.ofNat 64 (root.width - root.row)

end

public section

/-- A register after a block, from `RegsAre`. -/
theorem regA [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {known : List (Reg64 × Sym)} {junk : List Reg64} (h : RegsAre S known junk = true) (r : Reg64)
    (hj : junk.contains r = false) : reg d r = ((known.lookup r).getD (.reg r)).eval env :=
  hm.regs r _ (RegsAre.reg h hj)

/-- A register a block keeps, its value before it. -/
theorem regK [Kraken.Labels] {d0 : MachineData} {rs : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {d : MachineData} (hm : Match (Env.ofMachine d0 rs vs ret) S d)
    {known : List (Reg64 × Sym)} {junk : List Reg64} (h : RegsAre S known junk = true) (r : Reg64)
    (hj : junk.contains r = false) (hk : known.lookup r = none) : reg d r = reg d0 r := by
  rw [regA hm h r hj, hk]
  rfl

/-- A register a block sets, its value. -/
theorem regV [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {known : List (Reg64 × Sym)} {junk : List Reg64} (h : RegsAre S known junk = true) (r : Reg64)
    {v : Sym} (hj : junk.contains r = false) (hk : known.lookup r = some v) :
    reg d r = v.eval env := by
  rw [regA hm h r hj, hk]
  rfl

theorem mulC_small (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x * y < 2 ^ 64) :
    CmpOp.apply .mulC .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = false := by
  simp only [CmpOp.apply, low_W64, BitVec.unsigned, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt h]
  simp

/-- `x - y` of numbers below `2^64`, `y ≤ x`. -/
theorem ofNat_sub {x y : Nat} (h : y ≤ x) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  rw [show BitVec.ofNat 64 x = BitVec.ofNat 64 (x - y) + BitVec.ofNat 64 y by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel h], BitVec.add_sub_cancel]

theorem toNat_u64 {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toBitVec.toNat = n := by
  simp only [UInt64.toNat_toBitVec, Nat.toUInt64_eq, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

theorem ult_u64 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (x.toUInt64.toBitVec).ult (y.toUInt64.toBitVec) = decide (x < y) := by
  simp only [BitVec.ult, toNat_u64 hx, toNat_u64 hy]

theorem u64_ofNat (n : Nat) : n.toUInt64.toBitVec = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem c0_eval [Kraken.Labels] (env : Env) (b : Bool) (h1 : (env.regs .rdx).ult (env.load 1 720 8) = b)
    (h2 : (env.load 1 720 8).ult (BitVec.ofNat 64 7) = true) : c0.eval env = !b := by
  cases b <;>
    simp only [c0, setae, nRoots, SBool.eval, Sym.eval, CmpOp.apply, low_W64, h1, h2,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, BinOp.apply,
      low8_replaceLow, low_ext] <;> decide

/-- Root `i`'s address, from RSI and RDX. -/
theorem root_alias (t x : BitVec 64) :
    t + x * 56 = t + BitVec.ofNat 64 (384 + 56 * x.toNat) + BitVec.ofInt 64 (-384) := by
  have h1 : BitVec.ofNat 64 (384 + 56 * x.toNat) = 384 + 56 * x := by
    rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  have h2 : BitVec.ofInt 64 (-384) = -384 := by decide
  rw [h1, h2]; ring

section
variable [Kraken.Labels] {a : NativeRustcVm.Region} {s : TState} {Q : Array UInt64} {m0 : MachineData}

/-- A byte of the frame below its return address. -/
theorem inFr (L : Lay m0 a) {q : BitVec 64} :
    NativeRustcVm.InRange (fQ m0) 208 q ↔ (rspOf m0).toNat - 208 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat := by
  have := L.sp; have := L.sp8
  rw [inR (by rw [fQ_nat L]; omega), fQ_nat L]
  omega

/-- **The frame's words kept** where the changes miss offsets `16` to `32` and `80` to `128`. -/
theorem Loc.keep (L : Lay m0 a) {root : RootW} {d d' : MachineData} (h : Loc m0 root d)
    {R : BitVec 64 → Prop} (hs : NativeRustcVm.SameOutside d.dmem d'.dmem R)
    (hR : ∀ q, R q → ¬ ((rspOf m0).toNat - 192 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 176) ∧
      ¬ ((rspOf m0).toNat - 128 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 80)) :
    Loc m0 root d' := by
  have := L.sp
  have k : ∀ j, 16 ≤ j → j + 8 ≤ 128 → (j + 8 ≤ 32 ∨ 80 ≤ j) → ∀ {w : UInt64}, FW m0 d j w →
      FW m0 d' j w :=
    fun j h1 h2 h3 w hw ↦ fw_keep L (by omega) hw hs fun q hq h' ↦ by
      have := hR q hq; omega
  exact ⟨k 16 (by omega) (by omega) (by omega) h.out, k 24 (by omega) (by omega) (by omega) h.t,
    k 80 (by omega) (by omega) (by omega) h.h, k 88 (by omega) (by omega) (by omega) h.row,
    k 96 (by omega) (by omega) (by omega) h.d3, k 104 (by omega) (by omega) (by omega) h.d2,
    k 112 (by omega) (by omega) (by omega) h.d1, k 120 (by omega) (by omega) (by omega) h.d0⟩

/-- The frame's words of a state with the same memory. -/
theorem Loc.of_eq {root : RootW} {d d' : MachineData} (h : Loc m0 root d)
    (he : d'.dmem = d.dmem) : Loc m0 root d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨by rw [FW, he]; exact h1, by rw [FW, he]; exact h2, by rw [FW, he]; exact h3,
    by rw [FW, he]; exact h4, by rw [FW, he]; exact h5, by rw [FW, he]; exact h6,
    by rw [FW, he]; exact h7, by rw [FW, he]; exact h8⟩

/-- The `TState` kept where the changes miss it and the proof area. -/
theorem ts_keep (L : Lay m0 a) {d d' : Mem 64} {s' : TState} (h : TStateAt d (tQ m0) a s')
    (hk : Kept d d') {R : BitVec 64 → Prop} (hs : NativeRustcVm.SameOutside d d' R)
    (hR : ∀ q, R q → ¬ ((tQ m0).toNat ≤ q.toNat ∧ q.toNat < (tQ m0).toNat + 728) ∧
      ¬ (a.addr.toNat ≤ q.toNat ∧ q.toNat < a.addr.toNat + a.size)) :
    TStateAt d' (tQ m0) a s' :=
  h.frame hk (fun q hq ↦ by
    rw [show tstateBytes = 728 from rfl, inR L.nwT, inR L.nwA]
    exact hR q hq) hs

/-- The `TState` kept where only the frame changed. -/
theorem ts_frame (L : Lay m0 a) {d d' : Mem 64} (h : TStateAt d (tQ m0) a s) (hk : Kept d d')
    {R : BitVec 64 → Prop} (hs : NativeRustcVm.SameOutside d d' R)
    (hR : ∀ q, R q → (rspOf m0).toNat - 1184 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat) :
    TStateAt d' (tQ m0) a s :=
  h.frame hk (fun q hq ↦ by
    have := hR q hq; have := L.sT; have := L.sA
    rw [show tstateBytes = 728 from rfl, inR L.nwT, inR L.nwA]
    omega) hs

/-- The queries kept where only the stack changed. -/
theorem qs_frame (hpre : QueryOpeningsPre a s Q m0) {d d' : Mem 64}
    (h : NativeRustcVm.WordsAt d (posQ m0) Q.toList) {R : BitVec 64 → Prop}
    (hs : NativeRustcVm.SameOutside d d' R)
    (hR : ∀ q, R q → (rspOf m0).toNat - 1184 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat ∨
      (mwQ m0).toNat ≤ q.toNat ∧ q.toNat < (mwQ m0).toNat + 19888) :
    NativeRustcVm.WordsAt d' (posQ m0) Q.toList := by
  have L := lay hpre
  have hn : Q.toList.length = nQ m0 := by simp [pre_size hpre]
  refine words_keep h hs (by rw [hn]; exact L.nwP) fun q hq h' ↦ ?_
  have := hR q hq; have := L.sP; have := L.pM
  rw [hn] at h'
  omega

end

variable [Host] {a : NativeRustcVm.Region} {s : TState} {Q : Array UInt64} {m0 : MachineData}
  {k : Nat}

/-- **The entry**: the root's checks to `None`, or the frame's words stored and on to `b4` (with
queries) or `b10` (without). -/
theorem entry_spec (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    (cont : ∀ root st, RootOk s m0 root → E a s Q m0 root st.data →
      (st.pc = Host.addrOf (k + b4Offset) ∧ nQ m0 ≠ 0 ∨
        st.pc = Host.addrOf (k + b10Offset) ∧ nQ m0 = 0) →
      Eventually (step1 Host.exe) (Goal a s Q m0) st) :
    Eventually (step1 Host.exe) (Goal a s Q m0) ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have L := lay hpre
  have hst := pre_stack hpre
  have hts := pre_ts hpre
  have hsp := L.sp
  have hsp8 := L.sp8
  -- `b0`: the prologue, the root count.
  let env0 := envQ m0 m0 [(tQ m0, 728)] 0
  have hwf0 : env0.WF := by
    refine frame_wf ⟨frame_mapped hst (by decide), frame_noWrap hst (by decide)⟩
      (fun y hy ↦ ?_) (List.pairwise_pair.mpr ?_)
    · rw [List.mem_singleton] at hy
      subst hy
      exact ⟨hts.footprint.1.1, L.nwT⟩
    · show (fQ m0).toNat + (208 + 8) ≤ (tQ m0).toNat ∨ (tQ m0).toNat + 728 ≤ (fQ m0).toNat
      have := L.sT
      rw [fQ_nat L]
      omega
  have hm0 : Match env0 entryS m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rsp, known_ptr rfl rfl, trivial⟩ trivial trivial
      trivial
  have hnr : env0.load 1 720 8 = s.roots.size.toUInt64.toBitVec :=
    load_ofMachine (o := 720) rfl hts.n_roots
  have hnr6 : s.roots.size ≤ 6 := hts.roots_le
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwf0 nofun hm0
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hP1, hall1, hR1⟩ := ok_b0
  have hs1 : NativeRustcVm.SameOutside m0.dmem st1.data.dmem (NativeRustcVm.InRange (fQ m0) 208) :=
    sameOutside_low hwf0 hm1 (r := 0) rfl (hi := 208) (by omega) fun w hw ↦
      ⟨hall1 w hw, belowRet_spec (belowRet_of_pro hP1) w hw (hall1 w hw)⟩
  have hfr1 : QF m0 8 st1.data :=
    ⟨Frame.of_prologue Frame.entry hwf0 hm1 hP1 slots_le slots_cs,
      NativeRustcVm.SameOutside.mono hs1 fun q hq ↦ (chg_iff L).mpr
        (Or.inr (Or.inr (Or.inr (by rw [inFr L] at hq; omega))))⟩
  have hfrR : ∀ q, NativeRustcVm.InRange (fQ m0) 208 q →
      (rspOf m0).toNat - 1184 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat :=
    fun q hq ↦ by rw [inFr L] at hq; omega
  have hts1 : TStateAt st1.data.dmem (tQ m0) a s := ts_frame L hts (hm1.kept hwf0) hs1 hfrR
  have hqs1 : NativeRustcVm.WordsAt st1.data.dmem (posQ m0) Q.toList :=
    qs_frame hpre (pre_qs hpre) hs1 fun q hq ↦ Or.inl (hfrR q hq)
  have hrdi1 : reg st1.data .rdi = outQ m0 := regA hm1 hR1 .rdi rfl
  have hrdx1 : reg st1.data .rdx = reg m0 .rdx := regA hm1 hR1 .rdx rfl
  have hrsi1 : reg st1.data .rsi = tQ m0 := (regA hm1 hR1 .rsi rfl).trans (eval_ptr rfl)
  have hc0 : c0.eval env0 = !decide (iQ m0 < s.roots.size) := by
    refine c0_eval _ _ ?_ ?_
    · rw [hnr, Env.ofMachine_regs]
      simp only [BitVec.ult, toNat_u64 (show s.roots.size < 2 ^ 64 by omega)]
    · rw [hnr]
      simp only [BitVec.ult, toNat_u64 (show s.roots.size < 2 ^ 64 by omega)]
      exact decide_eq_true (show s.roots.size < (BitVec.ofNat 64 7).toNat by
        rw [BitVec.toNat_ofNat]; omega)
  simp only [PcOk, hc0] at hpc1
  by_cases hi : iQ m0 < s.roots.size
  swap
  · simp only [hi, decide_false, Bool.not_false, ↓reduceIte] at hpc1
    exact exit_b8' hp hpre (hpc1.trans (hp.label label_7_at)) hfr1 hrdi1 (run_no_root (by omega))
  simp only [hi, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc1
  -- `b1`: root `i`'s width and row.
  set root := s.roots[iQ m0] with hrootdef
  have hget : s.roots[iQ m0]? = some root := Array.getElem?_eq_getElem hi
  have hra := hts1.roots (iQ m0) hi
  obtain ⟨hh64, hw64, hr64, hdig, hhw, hww, hrw⟩ := hra
  set rb := off (tQ m0) (384 + 56 * iQ m0) with hrb
  have hrbn : rb.toNat = (tQ m0).toNat + 384 + 56 * iQ m0 := by
    rw [hrb, toNat_off (by have := L.nwT; omega)]; omega
  have hwf1 := wf1 hpre hfr1 (x := rb) (n := 56)
    (mapped_off (N := 728) hts.footprint.1.1 (by omega))
    (by have := L.nwT; omega) (by have := L.sT; omega) 0
  have hal1 : (addM .rsi .rdx 56).eval (envQ m0 st1.data [(rb, 56)] 0) =
      (envQ m0 st1.data [(rb, 56)] 0).base 1 + BitVec.ofInt 64 (-384) := by
    show reg st1.data .rsi + reg st1.data .rdx * BitVec.ofNat 64 56 = rb + _
    rw [hrsi1, hrdx1, hrb]
    exact root_alias _ _
  have hm1' : Match (envQ m0 st1.data [(rb, 56)] 0) rootS st1.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hfr1.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨hal1, trivial⟩
  refine stepM hp hpre b1_in_code (by simp [b1]) exit_b1 ok_b1.1 nofun
    (hpc1.trans (by rw [Nat.add_assoc, b0_next])) hfr1 hwf1 hm1'
    (Or.inl (by rw [ok_b1.2.1]; simp)) fun st2 hfr2 hs2 _ hm2 hpc2 ↦ ?_
  obtain ⟨-, hmem2, hR2⟩ := ok_b1
  have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq hwf1 hmem2
  have hlw : (envQ m0 st1.data [(rb, 56)] 0).load 1 40 8 = root.width.toUInt64.toBitVec :=
    load_ofMachine (o := 40) rfl hww
  have hlr : (envQ m0 st1.data [(rb, 56)] 0).load 1 48 8 = root.row.toUInt64.toBitVec :=
    load_ofMachine (o := 48) rfl hrw
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hlw, hlr] at hpc2
  rw [ult_u64 hw64 hr64] at hpc2
  by_cases hwr : root.width < root.row
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hwr))] at hpc2
    exact exit_b8' hp hpre (hpc2.trans (hp.label label_7_at)) hfr2
      ((regA hm2 hR2 .rdi rfl).trans hrdi1) (run_row hget hwr)
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hwr))] at hpc2
  have hrbp2 : reg st2.data .rbp = BitVec.ofNat 64 root.width := by
    rw [regA hm2 hR2 .rbp rfl]
    show (envQ m0 st1.data [(rb, 56)] 0).load 1 40 8 = _
    rw [hlw, u64_ofNat]
  -- `b2`: the width below `65`.
  have hwid : root.width ≤ 64 := pre_width hpre root hget
  refine stepR hp hpre b2_in_code (by simp [b2]) exit_b2 ok_b2.1 (ret := 0) nofun
    (hpc2.trans (by rw [Nat.add_assoc, b1_next])) hfr2 fun st3 hfr3 _ hd3 hm3 hpc3 ↦ ?_
  have hd3 := hd3 ok_b2.2.1
  have hc2 : (SBool.not (.cmp .ult .W64 (.reg .rbp) (.lit 65))).eval (envQ m0 st2.data [] 0) =
      false := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs]
    rw [show st2.data.regs.get64 .rbp = _ from hrbp2]
    rw [← u64_ofNat, show BitVec.ofNat 64 65 = (65 : Nat).toUInt64.toBitVec from rfl,
      ult_u64 hw64 (by decide)]
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    have := hwid
    rw [hrootdef] at this
    omega
  simp only [PcOk, hc2, Bool.false_eq_true, ↓reduceIte] at hpc3
  -- `b3`: the frame's words, the count's test.
  have hR2' := ok_b2.2.2
  have hrax3 : reg st3.data .rax = reg st1.data .rdx * BitVec.ofNat 64 56 :=
    (regA hm3 hR2' .rax rfl).trans (regA hm2 ok_b1.2.2 .rax rfl)
  have hrsi3 : reg st3.data .rsi = tQ m0 :=
    ((regA hm3 hR2' .rsi rfl).trans (regA hm2 ok_b1.2.2 .rsi rfl)).trans hrsi1
  have hwf3 := wf1 hpre hfr3 (x := rb) (n := 56)
    (mapped_off (N := 728) hts.footprint.1.1 (by omega))
    (by have := L.nwT; omega) (by have := L.sT; omega) 0
  have hal3 : (addR .rsi .rax).eval (envQ m0 st3.data [(rb, 56)] 0) =
      (envQ m0 st3.data [(rb, 56)] 0).base 1 + BitVec.ofInt 64 (-384) := by
    show reg st3.data .rsi + reg st3.data .rax = rb + _
    rw [hrsi3, hrax3, hrdx1, hrb]
    exact root_alias _ _
  have hm3' : Match (envQ m0 st3.data [(rb, 56)] 0) root3S st3.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hfr3.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨hal3, trivial⟩
  have hdd3 : st3.data.dmem = st1.data.dmem := hd3.trans hd2
  refine stepM hp hpre b3_in_code (by simp [b3]) exit_b3 ok_b3.1 nofun
    (hpc3.trans (by rw [Nat.add_assoc, b2_next])) hfr3 hwf3 hm3'
    (Or.inl fun w hw ↦ (ok_b3.2.1 w hw).1) fun st4 hfr4 _ hs4 hm4 hpc4 ↦ ?_
  obtain ⟨-, hW4, w16, w24, w80, w88, w96, w104, w112, w120, hR4⟩ := ok_b3
  let env3 := envQ m0 st3.data [(rb, 56)] 0
  have ld : ∀ o, o + 8 ≤ 56 → ∀ {w : UInt64}, NativeRustcVm.WordAt st1.data.dmem (off rb o) w →
      env3.load 1 o 8 = w.toBitVec := fun o _ w hw ↦
    load_ofMachine (r := 1) rfl (by rw [hdd3]; exact hw)
  have hdig' : ∀ j (hj : j < 4), NativeRustcVm.WordAt st1.data.dmem (off rb (8 * j)) root.digest[j] := by
    intro j hj
    rw [wordsAt_iff] at hdig
    have := hdig j (by simp; omega)
    simpa using this
  have wr : ∀ o, o + 8 ≤ 216 → ∀ {v : Sym}, WordW 0 o v (after b3 root3S) →
      FW m0 st4.data o (UInt64.ofBitVec (v.eval env3)) := fun o ho v hv ↦
    wordAt_written hm4 (r := 0) (o := o) rfl ho hv rfl
  have hloc : Loc m0 root st4.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := wr 16 (by omega) w16
      rwa [show (Sym.reg .rdi).eval env3 = outQ m0 from
        ((hm3.regs .rdi _ (RegsAre.reg hR2' rfl)).trans ((regA hm2 ok_b1.2.2 .rdi rfl).trans hrdi1))] at this
    · have := wr 24 (by omega) w24
      rwa [show (Sym.reg .rsi).eval env3 = tQ m0 from hrsi3] at this
    · have := wr 80 (by omega) w80
      rwa [show (Sym.load 1 32 8).eval env3 = _ from ld 32 (by omega) hhw] at this
    · have := wr 88 (by omega) w88
      rwa [show (Sym.reg .rcx).eval env3 = root.row.toUInt64.toBitVec from
        ((hm3.regs .rcx _ (RegsAre.reg hR2' rfl)).trans (regA hm2 ok_b1.2.2 .rcx rfl)).trans hlr] at this
    · have := wr 96 (by omega) w96
      rwa [show (Sym.load 1 24 8).eval env3 = _ from ld 24 (by omega) (hdig' 3 (by omega))] at this
    · have := wr 104 (by omega) w104
      rwa [show (Sym.load 1 16 8).eval env3 = _ from ld 16 (by omega) (hdig' 2 (by omega))] at this
    · have := wr 112 (by omega) w112
      rwa [show (Sym.load 1 8 8).eval env3 = _ from ld 8 (by omega) (hdig' 1 (by omega))] at this
    · have := wr 120 (by omega) w120
      rwa [show (Sym.load 1 0 8).eval env3 = _ from
        ld 0 (by omega) (by have := hdig' 0 (by omega); rwa [Nat.mul_zero] at this)] at this
  have hs4' := hs4 fun w hw ↦ (hW4 w hw).1
  have hts4 : TStateAt st4.data.dmem (tQ m0) a s := by
    rw [← hdd3] at hts1
    exact ts_frame L hts1 (hm4.kept hwf3) hs4' hfrR
  have hqs4 : NativeRustcVm.WordsAt st4.data.dmem (posQ m0) Q.toList := by
    rw [← hdd3] at hqs1
    exact qs_frame hpre hqs1 hs4' fun q hq ↦ Or.inl (hfrR q hq)
  -- The registers.
  have hR1' := ok_b1.2.2
  have r8_4 : reg st4.data .r8 = reg m0 .r8 :=
    ((((regA hm4 hR4 .r8 rfl).trans (regA hm3 hR2' .r8 rfl)).trans
      (regA hm2 hR1' .r8 rfl)).trans (regA hm1 hR1 .r8 rfl))
  have rbx4 : reg st4.data .rbx = mwQ m0 :=
    ((((regA hm4 hR4 .rbx rfl).trans (regA hm3 hR2' .r9 rfl)).trans
      (regA hm2 hR1' .r9 rfl)).trans (regA hm1 hR1 .r9 rfl))
  have r12_4 : reg st4.data .r12 = posQ m0 :=
    ((((regA hm4 hR4 .r12 rfl).trans (regA hm3 hR2' .r12 rfl)).trans
      (regA hm2 hR1' .r12 rfl)).trans (regA hm1 hR1 .r12 rfl))
  have r15_4 : reg st4.data .r15 = reg m0 .r8 :=
    ((((regA hm4 hR4 .r15 rfl).trans (regA hm3 hR2' .r8 rfl)).trans
      (regA hm2 hR1' .r8 rfl)).trans (regA hm1 hR1 .r8 rfl))
  have rbp4 : reg st4.data .rbp = BitVec.ofNat 64 root.width :=
    ((regA hm4 hR4 .rbp rfl).trans (regA hm3 hR2' .rbp rfl)).trans hrbp2
  have r14_4 : reg st4.data .r14 = BitVec.ofNat 64 (root.width - root.row) := by
    rw [((regA hm4 hR4 .r14 rfl).trans (regA hm3 hR2' .r14 rfl)).trans (regA hm2 hR1' .r14 rfl)]
    show (envQ m0 st1.data [(rb, 56)] 0).load 1 40 8 - (envQ m0 st1.data [(rb, 56)] 0).load 1 48 8 = _
    rw [hlw, hlr, u64_ofNat, u64_ofNat,
      show BitVec.ofNat 64 root.width = BitVec.ofNat 64 (root.width - root.row) +
        BitVec.ofNat 64 root.row by rw [← BitVec.ofNat_add, Nat.sub_add_cancel (by omega)],
      BitVec.add_sub_cancel]
  have hE : E a s Q m0 root st4.data :=
    ⟨hfr4, hloc, hts4, hqs4, rbx4, r12_4, r15_4, rbp4, r14_4⟩
  have hok : RootOk s m0 root := ⟨hget, by omega, hwid, hh64⟩
  have hcnt : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r8) (.reg .r8)) (.lit 0)).eval
      (envQ m0 st3.data [(rb, 56)] 0) =
      decide (nQ m0 = 0) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      BitVec.and_self, Env.ofMachine_regs]
    rw [show st3.data.regs.get64 .r8 = reg m0 .r8 from
      ((regA hm3 hR2' .r8 rfl).trans (regA hm2 hR1' .r8 rfl)).trans (regA hm1 hR1 .r8 rfl)]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
    rfl
  simp only [PcOk, hcnt] at hpc4
  by_cases hn : nQ m0 = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hn))] at hpc4
    exact cont root st4 hok hE (Or.inr ⟨hpc4.trans (hp.label label_8_at), hn⟩)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hn))] at hpc4
    exact cont root st4 hok hE (Or.inl ⟨hpc4.trans (by rw [Nat.add_assoc, b3_next]), hn⟩)
end

end NativeRustcVmX64.Sumcheck.QueryOpenings
