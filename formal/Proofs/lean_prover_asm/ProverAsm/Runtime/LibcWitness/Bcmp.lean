module

public import ProverAsm.Runtime.LibcWitness.Memmove

open Kraken.X64 (Operation)

/-!
# `bcmp`, `syscall`, `log10` and `__tls_get_addr` meet their contracts

`bcmp_spec`: the witness's `bcmp` compares byte by byte, RCX the offset, the bytes so far equal
(`CInv`); at the first difference it returns `1`, at the end `0`. With the two strings at one
address it returns `0` at once. It writes no memory.

`futexWake_spec`, `log10_spec`: `retq`. `tlsGetAddr_spec`: RAX is `tlsBase` plus the
`tls_index`'s offset (`wordOf_eq_ofBytes` reads the 8 bytes as `wordOf` does); the runtime's state
is unchanged.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

/-- The byte of `m` at `a + t`. -/
abbrev byteAt (m : MachineData) (a : BitVec 64) (t : Nat) : UInt8 :=
  (m.dmem.get? (a + BitVec.ofNat 64 t)).getD 0

theorem bytesOf_eq_iff (d : DataMem) (a b : BitVec 64) (n : Nat) :
    NativeRustcX64.bytesOf d a n = NativeRustcX64.bytesOf d b n ↔
      ∀ t < n, (d.get? (a + BitVec.ofNat 64 t)).getD 0 = (d.get? (b + BitVec.ofNat 64 t)).getD 0 := by
  unfold NativeRustcX64.bytesOf
  constructor
  · intro h t ht
    have := congrArg (·[t]?) h
    simpa [List.getElem?_map, List.getElem?_range ht] using this
  · intro h
    exact List.map_congr_left fun t ht => h t (List.mem_range.mp ht)

/-- `cmpl` of two zero-extended bytes. -/
theorem zext_eq [Kraken.Labels] (x y : BitVec 64) :
    (low .W32 (UnOp.apply (.zext .W8) .W32 x) == low .W32 (UnOp.apply (.zext .W8) .W32 y)) =
      decide (byteOf x 0 = byteOf y 0) := by
  rw [toNat_eq_iff]
  congr 1
  apply propext
  simp only [UnOp.apply, toNat_low, toNat_ext, BitVec.zeroExtend, BitVec.toNat_setWidth, Width.bits,
    byteOf_mod, Nat.pow_zero, Nat.mul_zero, Nat.div_one]
  constructor
  · intro h
    congr 1
    omega
  · intro h
    have := congrArg UInt8.toNat h
    simp only [UInt8.toNat_ofNat'] at this
    omega

/-- The `n` bytes from `a`, read as `wordOf` reads them, are their little-endian number. -/
theorem wordOf_eq_ofBytes (d : DataMem) (a : BitVec 64) (n : Nat) :
    wordOf d a n = Nat.ofBytes ((List.range n).map fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hw : wordOf d a n = ((List.range n).map fun i ↦
        ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat * 256 ^ i).sum := rfl
    rw [wordOf, List.range_succ, List.map_append, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [natOfBytes_append_single, List.length_map, List.length_range, ← hw, ih, Nat.mul_comm]

theorem wordOf_lt (d : DataMem) (a : BitVec 64) : wordOf d a 8 < 2 ^ 64 := by
  rw [wordOf_eq_ofBytes]
  have := natOfBytes_lt ((List.range 8).map fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0)
  simpa using this

section
variable [Host] {k S : Nat}

/-- A `retq` block of `libc` from a state at the entry's RSP whose return address is unchanged. -/
theorem ret0 (hp : Placed libc k) {i : Nat} {b : List Directive} (hb : blocks[i]? = some b)
    (hne : b ≠ []) {S' : SState} (hx : exec b sRet = some (S', .ret (.load 0 0 8)))
    (hrsp : S'.reg .rsp = some (.ptr 0 8)) (hrax : S'.reg .rax = some (.reg .rax))
    (hmem : S'.mem = []) (hk : keeps sRet S' = true) {m : MachineData} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + off i)) (hstk : StackOk m 0)
    (hsp : st.data.regs.get64 .rsp = rspOf m) (hd : st.data.dmem = m.dmem) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m ∧
      rspOf st'.data = rspOf m + 8#64 ∧ st'.data.dmem = m.dmem ∧
      reg st'.data .rax = reg st.data .rax ∧ Saved st.data st'.data) st :=
  Eventually.mono (ret_then (blk hp hb hne) hx hrsp hrax hmem hk hpc hstk hsp
    fun _ _ => by rw [hd]) fun _ ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3.trans hd, h4, h5⟩

/-- **`syscall` meets the futex wake's contract.** -/
theorem futexWake_spec (hp : Placed libc k) (hdf : DfKept) : FutexWakeSpec S := by
  refine spec_df hdf fun m hpre _ => ?_
  rw [lbl hp (i := 16) rfl]
  exact Eventually.mono (ret0 hp rfl (by simp [sysc]) e_sysc rfl rfl rfl (by decide)
    (st := ⟨m, _⟩) rfl (stackOk_zero hpre.1) rfl rfl) fun _ ⟨h1, h2, h3, _, h5⟩ =>
    ⟨h1, h2, fun _ _ => by rw [h3], h5⟩

/-- **`log10` meets its contract.** -/
theorem log10_spec (hp : Placed libc k) : Log10Spec S := by
  intro m hpre
  rw [lbl hp (i := 17) rfl]
  exact Eventually.mono (ret0 hp rfl (by simp [lg]) e_lg rfl rfl rfl (by decide)
    (st := ⟨m, _⟩) rfl (stackOk_zero hpre) rfl rfl) fun _ ⟨h1, h2, h3, _, h5⟩ =>
    ⟨h1, h2, fun _ _ => by rw [h3], h5⟩

/-- `__tls_get_addr`'s run for the thread block `tlsBase`. -/
theorem tlsGetAddr_run (hp : Placed libc k) (rt : Runtime) (σ : RtState) {m : MachineData}
    (hpre : RtPre rt S σ m) (hmap : Mapped m.dmem (reg m .rdi) 16) (hnw : NoWrap (reg m .rdi) 16) :
    Eventually (step1 Host.exe) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m st.data ∧ σ'.live = σ.live ∧
        reg st.data .rax = BitVec.ofNat 64 tlsBase +
          BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) ∧ HoleKept m st.data)
      ⟨m, Kraken.label! "__tls_get_addr"⟩ := by
  rw [lbl hp (i := 18) rfl]
  let env := Env.ofMachine m [(reg m .rdi, 16)]
  have hwf : env.WF := Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env sTls m := match_ofMachine ⟨rfl, trivial⟩
    ⟨by simp [Sym.eval, Env.base_ofMachine_eq], trivial⟩ trivial trivial trivial
  refine exec_then (blk hp rfl (by simp [tls])) e_tls hwf (fun _ h => nomatch h) hm
    fun st1 hm1 hpc1 => ?_
  simp only [PcOk] at hpc1
  rw [nxt (i := 18) rfl] at hpc1
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq hwf rfl
  have hrsp1 : st1.data.regs.get64 .rsp = rspOf m := Match.reg_eq hm hm1 rfl rfl
  have hs1 : Saved m st1.data := Match.saved hm hm1 hwf rfl (by decide)
  have hrax1 : reg st1.data .rax = BitVec.ofNat 64 tlsBase +
      BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) := by
    show st1.data.regs.get64 .rax = _
    rw [hm1.regs .rax _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    congr 1
    rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, wordOf_eq_ofBytes]
    congr 3
    funext i
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, ← addr_add]
  refine Eventually.mono (ret0 hp rfl (by simp [tlsr]) e_tlsr rfl rfl rfl (by decide) hpc1
    (stackOk_zero hpre.1) hrsp1 hd1) fun st ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, σ, ?_, rfl,
      h4.trans hrax1, fun _ _ h => by rw [h3]; exact h⟩
  exact rtPost_same hpre (hs1.trans h5) h3 _

/-- **The witness's procedure linkage table entry of `__tls_get_addr`** jumps through the
function's GOT slot: the label, then `jmpq *__tls_get_addr@GOTPCREL(%rip)`, which reads the slot. -/
theorem tlsGetAddr_plt (hp : Placed libc k) : PltJmp "__tls_get_addr" := by
  intro m hw
  have hl : Kraken.label! ("__tls_get_addr" ++ "@PLT") = Host.addrOf (k + off 62) := lbl hp rfl
  have hk : tlsp.IsInfixAt Host.prog (k + off 62) := blk hp rfl (by simp [tlsp])
  rw [hl]
  refine (Host.eventually_of_interp (p := tlsp.tail) hk
    (post := fun st ↦ st = ⟨m, Host.addrOf (k + off 62 + 1)⟩) ?_).bind fun st e ↦ ?_
  · simp [Directive.interp, Kraken.Effects.All]
  · subst e
    refine Host.eventually_of_interp (p := []) hk.cons.2 ?_
    have hld : Mem.loadInt m.dmem (gotAddr "__tls_get_addr") 8 =
        some ((Kraken.label! "__tls_get_addr").toBitVec.toNat : Int) := by
      rw [loadInt_of_get? m.dmem _ 8 (fun i ↦ (m.dmem.get? (gotAddr "__tls_get_addr" +
        BitVec.ofNat 64 i)).getD 0) fun i hi ↦ ?_, ofBytes_natCast, ← wordOf_eq_ofBytes, hw.2]
      have := hw.1 i hi
      revert this
      cases m.dmem.get? (gotAddr "__tls_get_addr" + BitVec.ofNat 64 i) <;> simp
    have ha : ∀ u : Int64, BitVec.zeroExtend 64 (BitVec.ofInt Width.W64.bits
        (u.toInt + 0 + (Kraken.label! "__tls_get_addr@GOTPCREL" - u).toInt)) =
        gotAddr "__tls_get_addr" := fun u ↦ by
      rw [gotAddr, gotLabel, show "__tls_get_addr" ++ "@GOTPCREL" = "__tls_get_addr@GOTPCREL" from rfl]
      generalize Kraken.label! "__tls_get_addr@GOTPCREL" = L
      simp only [Int.add_zero, Int64.toInt, Int64.toBitVec_sub, Width.bits]
      rw [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_toInt, BitVec.add_comm,
        BitVec.sub_add_cancel]
      rfl
    simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
      AddrExpr.interp, MachineData.load, ConstExpr.interp!]
    rw [ha, show Width.W64.bytes = 8 from rfl, hld]
    unfold Kraken.require_access
    dsimp only
    split <;> simp [Kraken.Effects.All, BitVec.ofInt_natCast]

/-- **`__tls_get_addr` meets its contract** for the thread block `tlsBase`. -/
theorem tlsGetAddr_spec (hp : Placed libc k) (hdf : DfKept) (rt : Runtime) :
    TlsGetAddrSpec rt S (BitVec.ofNat 64 tlsBase) := fun σ _ ⟨h1, h2, h3, h4⟩ =>
  Eventually.mono ((tlsGetAddr_run hp rt σ h1 h2 h3).dfKept hdf) fun _ ⟨⟨a, b, c⟩, d⟩ =>
    ⟨a, b, c, d.trans h4⟩

/-! ## `bcmp` -/

/-- `bcmp`'s loop head after `j` bytes, all equal. -/
structure CInv (m : MachineData) (k j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + off 11)
  rdi : reg st.data .rdi = reg m .rdi
  rsi : reg st.data .rsi = reg m .rsi
  rdx : reg st.data .rdx = reg m .rdx
  rsp : reg st.data .rsp = rspOf m
  saved : Saved m st.data
  dmem : st.data.dmem = m.dmem
  rcx : (st.data.regs.get64 .rcx).toNat = j
  le : j ≤ (reg m .rdx).toNat
  eq : ∀ t < j, byteAt m (reg m .rdi) t = byteAt m (reg m .rsi) t

/-- `bcmp`'s postcondition, reached. -/
abbrev CPost (S : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ BcmpPost S m st.data

/-- From `libcw_bc_ret` with RAX `v`, `0` exactly when the strings are equal. -/
theorem bc_finish (hp : Placed libc k) {m : MachineData} (hpre : BcmpPre S m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + off 15)) (hsp : reg st.data .rsp = rspOf m)
    (hs : Saved m st.data) (hd : st.data.dmem = m.dmem)
    (hv : (reg st.data .rax).setWidth 32 = 0 ↔ ∀ t < (reg m .rdx).toNat,
      byteAt m (reg m .rdi) t = byteAt m (reg m .rsi) t) :
    Eventually (step1 Host.exe) (CPost S m) st :=
  Eventually.mono (ret0 hp rfl (by simp [bc6]) e_bc6 rfl rfl rfl (by decide) hpc
    (stackOk_zero hpre.1) hsp hd) fun _ ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨h1, h2, by rw [h4, bytesOf_eq_iff]; exact hv, fun _ _ => by rw [h3], hs.trans h5⟩

omit [Host] in
theorem setWidth_one : (1#64).setWidth 32 ≠ 0 := fun h => by
  have := congrArg BitVec.toNat h
  simp at this

/-- **One byte compared**. -/
theorem bc_step (hp : Placed libc k) {m : MachineData} (hpre : BcmpPre S m)
    (hne : reg m .rdi ≠ reg m .rsi) {j : Nat} {st : MachineState} (hI : CInv m k j st) :
    Eventually (step1 Host.exe)
      (fun st' => CPost S m st' ∨ ∃ j' < (reg m .rdx).toNat - j, ∃ i,
        j' = (reg m .rdx).toNat - i ∧ CInv m k i st') st := by
  have hpre' := hpre
  obtain ⟨-, hma, hmb, hna, hnb⟩ := hpre'
  unfold NoWrap at hna hnb
  refine run0 hp rfl (by simp [bc2]) e_bc2 (fun _ h => nomatch h) hI.pc fun st1 hm1 hpc1 => ?_
  have hd1 : st1.data.dmem = m.dmem := (hm1.dmem_eq (Env.wf_nil _) rfl).trans hI.dmem
  have hs1 : Saved m st1.data :=
    hI.saved.trans (Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl (by decide))
  have hrdi1 : reg st1.data .rdi = reg m .rdi := (Match.reg_eq (match_nil _) hm1 rfl rfl).trans hI.rdi
  have hrsi1 : reg st1.data .rsi = reg m .rsi := (Match.reg_eq (match_nil _) hm1 rfl rfl).trans hI.rsi
  have hrdx1 : reg st1.data .rdx = reg m .rdx := (Match.reg_eq (match_nil _) hm1 rfl rfl).trans hI.rdx
  have hrsp1 : reg st1.data .rsp = rspOf m := (Match.reg_eq (match_nil _) hm1 rfl rfl).trans hI.rsp
  have hrcx1 : (st1.data.regs.get64 .rcx).toNat = j :=
    (congrArg BitVec.toNat (Match.reg_eq (r := .rcx) (match_nil _) hm1 rfl rfl)).trans hI.rcx
  have hpc1 := pc_cond (P := j = (reg m .rdx).toNat) hpc1 (by
    rw [eval_cmp_eq, toNat_eq_iff]
    simp [hI.rcx, hI.rdx])
  by_cases hj : j = (reg m .rdx).toNat
  · rw [ite_eq_left hj, lbl hp (i := 14) rfl] at hpc1
    refine run0 hp rfl (by simp [bc5]) e_bc5 (fun _ h => nomatch h) hpc1 fun st2 hm2 hpc2 => ?_
    simp only [PcOk] at hpc2
    refine Eventually.mono (bc_finish hp hpre hpc2 ((Match.reg_eq (match_nil _) hm2 rfl rfl).trans
      hrsp1) (hs1.trans (Match.saved (match_nil _) hm2 (Env.wf_nil _) rfl (by decide)))
      ((hm2.dmem_eq (Env.wf_nil _) rfl).trans hd1) ?_) fun _ h => .inl h
    rw [show reg st2.data .rax = 0#64 from hm2.regs .rax _ rfl]
    exact ⟨fun _ => hj ▸ hI.eq, fun _ => rfl⟩
  · rw [ite_eq_right hj] at hpc1
    have hn : j < (reg m .rdx).toNat := by have := hI.le; omega
    let env := Env.ofMachine st1.data
      [(reg m .rdi + BitVec.ofNat 64 j, 1), (reg m .rsi + BitVec.ofNat 64 j, 1)]
    have hdi : (reg m .rdi + BitVec.ofNat 64 j).toNat = (reg m .rdi).toNat + j :=
      toNat_add_ofNat _ _ (by omega)
    have hsi : (reg m .rsi + BitVec.ofNat 64 j).toNat = (reg m .rsi).toNat + j :=
      toNat_add_ofNat _ _ (by omega)
    have hne' : (reg m .rdi).toNat ≠ (reg m .rsi).toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
    have hwf : env.WF := by
      refine Env.wf_of ⟨⟨fun i hi => ?_, ?_⟩, ⟨fun i hi => ?_, ?_⟩, trivial⟩
        (List.pairwise_pair.mpr ?_)
      · rw [Env.ofMachine_mem0, addr_add, hd1]
        exact hma _ (by simp only at hi; omega)
      · show _ + 1 ≤ _
        omega
      · rw [Env.ofMachine_mem0, addr_add, hd1]
        exact hmb _ (by simp only at hi; omega)
      · show _ + 1 ≤ _
        omega
      · show (reg m .rdi + BitVec.ofNat 64 j).toNat + 1 ≤ (reg m .rsi + BitVec.ofNat 64 j).toNat ∨
          (reg m .rsi + BitVec.ofNat 64 j).toNat + 1 ≤ (reg m .rdi + BitVec.ofNat 64 j).toNat
        rw [hdi, hsi]
        omega
    have hm : Match env sCmp st1.data := match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial
      ⟨by
        simp only [eval_ix, Env.ofMachine_regs, Env.base_ofMachine_eq, hrdi1]
        rw [ofNat_toNat_eq hrcx1]
        simp,
       by
        simp only [eval_ix, Env.ofMachine_regs, Env.base_ofMachine_eq, hrsi1]
        rw [ofNat_toNat_eq hrcx1]
        simp, trivial⟩
    refine exec_at (blk hp rfl (by simp [bc3])) e_bc3 hwf (fun _ h => nomatch h) hpc1 hm
      fun st2 hm2 hpc2 => ?_
    have hd2 : st2.data.dmem = m.dmem := (hm2.dmem_eq hwf rfl).trans hd1
    have hs2 : Saved m st2.data := hs1.trans (Match.saved hm hm2 hwf rfl (by decide))
    have hrsp2 : reg st2.data .rsp = rspOf m := (Match.reg_eq hm hm2 rfl rfl).trans hrsp1
    have hpc2 := pc_cond (P := byteAt m (reg m .rdi) j = byteAt m (reg m .rsi) j) hpc2 (by
      simp only [SBool.eval, Sym.eval, CmpOp.apply]
      rw [zext_eq, byteOf_load (by decide) (by decide), byteOf_load (by decide) (by decide),
        Env.base_ofMachine _ _ _ _ rfl, Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, hd1,
        addr_add, addr_add]
      rfl)
    by_cases hb : byteAt m (reg m .rdi) j = byteAt m (reg m .rsi) j
    · rw [ite_eq_left hb, lbl hp (i := 11) rfl] at hpc2
      refine .done _ (.inr ⟨_, by omega, j + 1, rfl, ⟨hpc2,
        (Match.reg_eq hm hm2 rfl rfl).trans hrdi1, (Match.reg_eq hm hm2 rfl rfl).trans hrsi1,
        (Match.reg_eq hm hm2 rfl rfl).trans hrdx1, hrsp2, hs2, hd2, ?_, by omega,
        fun t ht => ?_⟩⟩)
      · rw [hm2.regs .rcx _ rfl]
        exact Memcpy.toNat_add_lit hrcx1 (by omega)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
        · exact hI.eq t ht
        · exact hb
    · rw [ite_eq_right hb] at hpc2
      refine run0 hp (i := 13) rfl (by simp [bc4]) e_bc4 (fun _ h => nomatch h) hpc2 fun st3 hm3 hpc3 => ?_
      simp only [PcOk] at hpc3
      rw [lbl hp (i := 15) rfl] at hpc3
      refine Eventually.mono (bc_finish hp hpre hpc3 ((Match.reg_eq (match_nil _) hm3 rfl rfl).trans
        hrsp2) (hs2.trans (Match.saved (match_nil _) hm3 (Env.wf_nil _) rfl (by decide)))
        ((hm3.dmem_eq (Env.wf_nil _) rfl).trans hd2) ?_) fun _ h => .inl h
      rw [show reg st3.data .rax = 1#64 from hm3.regs .rax _ rfl]
      exact ⟨fun h => absurd h setWidth_one, fun h => absurd (h j hn) hb⟩

/-- **`bcmp` meets its contract** wherever placed. -/
theorem bcmp_spec (hp : Placed libc k) : BcmpSpec S := by
  intro m hpre
  rw [lbl hp (i := 9) rfl]
  refine run0 hp rfl (by simp [bc0]) e_bc0 (fun _ h => nomatch h) rfl fun st1 hm1 hpc1 => ?_
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq (Env.wf_nil _) rfl
  have hs1 : Saved m st1.data := Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl (by decide)
  have hrsp1 : reg st1.data .rsp = rspOf m := Match.reg_eq (match_nil _) hm1 rfl rfl
  have hpc1 := pc_cond (P := reg m .rdi = reg m .rsi) hpc1 (by
    rw [eval_cmp_eq]
    simp only [Env.ofMachine_regs]
    rfl)
  by_cases he : reg m .rdi = reg m .rsi
  · rw [ite_eq_left he, lbl hp (i := 15) rfl] at hpc1
    refine bc_finish hp hpre hpc1 hrsp1 hs1 hd1 ?_
    rw [show reg st1.data .rax = 0#64 from hm1.regs .rax _ rfl]
    exact ⟨fun _ t _ => by rw [he], fun _ => rfl⟩
  · rw [ite_eq_right he] at hpc1
    refine run0 hp rfl (by simp [bc1]) e_bc1 (fun _ h => nomatch h) hpc1 fun st2 hm2 hpc2 => ?_
    simp only [PcOk] at hpc2
    have hI : CInv m k 0 st2 := ⟨hpc2, (Match.reg_eq (match_nil _) hm2 rfl rfl).trans
      (Match.reg_eq (match_nil _) hm1 rfl rfl),
      (Match.reg_eq (match_nil _) hm2 rfl rfl).trans (Match.reg_eq (match_nil _) hm1 rfl rfl),
      (Match.reg_eq (match_nil _) hm2 rfl rfl).trans (Match.reg_eq (match_nil _) hm1 rfl rfl),
      (Match.reg_eq (match_nil _) hm2 rfl rfl).trans hrsp1,
      hs1.trans (Match.saved (match_nil _) hm2 (Env.wf_nil _) rfl (by decide)),
      (hm2.dmem_eq (Env.wf_nil _) rfl).trans hd1, by rw [hm2.regs .rcx _ rfl]; rfl,
      Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    exact Sym.loop (fun μ st => ∃ i, μ = (reg m .rdx).toNat - i ∧ CInv m k i st)
      (fun _ _ ⟨i, hμ, hI⟩ => Eventually.mono (bc_step hp hpre he hI) fun _ h =>
        h.imp_right fun ⟨j', hj', i', h1, h2⟩ => ⟨j', hμ ▸ hj', i', h1, h2⟩) ⟨0, rfl, hI⟩

end

end

end ProverAsm.Runtime.LibcWitness
