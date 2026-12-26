module

public import ProverX64V3Clmul.Shim.Drop.Hints.Elem
import all Init.Data.Nat.Power2.Basic

/-!
# The hint map's drop: its contract

`drop_glue::<HashMap<u32, Vec<RHint>>>` gives the runtime back the map's blocks (`hintsBlocks`), in
order: each full bucket's `RHint`s' buffers and its `Vec`'s buffer, then the table's block.

- `bucket_end` (`b17` to `b19`): a bucket's `Vec`'s buffer freed if its capacity is not zero;
- `buckets`: the full buckets from the `t`th on, by induction on those left, to the end (`b20`);
- `tail_end` (`b20`, `b21`): the table's block freed by a tail call of `free`;
- `hints_spec`: the contract, in the form `Drop.Tail.callDrop` takes: `Pre` for the map's 32 bytes and
  the jump table, and `HX` (the map at RDI, its blocks, its table well formed, the jump table placed).
-/

namespace ProverX64V3Clmul.Shim.Drop.Hints

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Model.End ProverX64V3Clmul.Isa.IsaRHintHashMap

public section

/-- **The table's size does not wrap to zero**: `33 m + 49 ≠ 2 ^ 64` when `m + 1` is a power of two
(`2 ^ 64 - 16` is `16 (2 ^ 60 - 1)`, `33` times an odd number). -/
theorem tbl_ne {m : Nat} (hp : (m + 1).isPowerOfTwo) : 33 * m + 49 ≠ 2 ^ 64 := by
  obtain ⟨a, ha⟩ := hp
  have h64 : (2 : Nat) ^ 64 = 32 * 2 ^ 59 := by rw [show 64 = 5 + 59 from rfl, Nat.pow_add]
  have h59 : 1024 ≤ (2 : Nat) ^ 59 := Nat.pow_le_pow_right (n := 2) (by decide) (show 10 ≤ 59 by decide)
  rw [h64]
  generalize (2 : Nat) ^ 59 = N at h59 ⊢
  intro he
  rcases Nat.lt_or_ge a 5 with h5 | h5
  · have : 2 ^ a ≤ 2 ^ 4 := Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
    have : (2 : Nat) ^ 4 = 16 := rfl
    omega
  · have e : 2 ^ a = 32 * 2 ^ (a - 5) := by
      rw [show a = 5 + (a - 5) by omega, Nat.pow_add, Nat.add_sub_cancel_left]
    rw [e] at ha
    generalize 2 ^ (a - 5) = X at ha
    omega

/-- `x <<< 5` of a number. -/
theorem shl5 (m : Nat) : (BitVec.ofNat 64 m) <<< (5 : Nat) = BitVec.ofNat 64 (32 * m) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  show m % 2 ^ 64 * 32 % 2 ^ 64 = 32 * m % 2 ^ 64
  rw [Nat.mul_mod 32 m, Nat.mod_eq_of_lt (show 32 < 2 ^ 64 by decide), Nat.mul_comm]

/-- **`b20`'s test**: the mask's table is not of `2 ^ 64` bytes. -/
theorem b20_test {m : Nat} (hp : (m + 1).isPowerOfTwo) (hle : 33 * m + 49 ≤ 2 ^ 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 m)
      (BitVec.ofNat 64 5)) (BitVec.ofNat 64 m)) (BitVec.ofNat 64 18446744073709551567) = false := by
  have hne := tbl_ne hp
  have hlt : 33 * m < 2 ^ 64 - 49 := by
    generalize (2 : Nat) ^ 64 = N at hle hne ⊢
    omega
  have hs : shiftCount .W64 (BitVec.ofNat 64 5) = 5 := by decide
  have hv : (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 m) (BitVec.ofNat 64 5))
      (BitVec.ofNat 64 m)).toNat = 33 * m := by
    simp only [BinOp.apply, low_W64, ext_W64, hs]
    rw [shl5, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
    generalize (2 : Nat) ^ 64 = N at hlt ⊢
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [CmpOp.apply, low_W64, low_W64, beq_eq_false_iff_ne]
  intro he
  have := congrArg BitVec.toNat he
  rw [hv] at this
  have hc : (BitVec.ofNat 64 18446744073709551567).toNat = 2 ^ 64 - 49 := rfl
  rw [hc] at this
  generalize (2 : Nat) ^ 64 = N at this hlt
  omega

/-- `free`'s argument at `b21`: the table's block. -/
theorem b21_rdi (c : BitVec 64) (m : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (BinOp.apply .sub .W64 c
      (BinOp.apply .shl .W64 (BitVec.ofNat 64 m) (BitVec.ofNat 64 5))) = (table c m).1 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 5) = 5 := by decide
  have e : BitVec.ofNat 64 18446744073709551584 = -BitVec.ofNat 64 32 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hs, table]
  rw [shl5, show 32 * (m + 1) = 32 * m + 32 by omega, BitVec.ofNat_add, e, ← BitVec.sub_sub,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

theorem hF_cover {m0 : MachineData} {st : MachineState} {Sx : SState} : Cover hF m0 st Sx := by
  intro r hr
  left
  revert hr
  cases r <;> intro hr <;> first
    | exact absurd hr (by decide)
    | exact ⟨48, List.mem_cons_self⟩
    | exact ⟨56, List.mem_cons_of_mem _ List.mem_cons_self⟩
    | exact ⟨64, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    | exact ⟨72, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
    | exact ⟨80, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
    | exact ⟨88, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))⟩

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {h : BitVec 64}
  {m0 mp : MachineData} {st : MachineState} {t g B : Nat}

section
variable (C : Cx k rt S Sf σ h m0 mp)
include C

/-- A `Bk` after a call of `free`: the callee-saved registers and the locals as before. -/
theorem Cx.bk_call {st3 : MachineState} (K : Bk m0 h t g B st) 
    (hsv : ∀ r, calleeSaved r = true → st3.data.regs.get64 r = st.data.regs.get64 r)
    (hloc : ∀ a, Loc hF m0 a → st3.data.dmem.get? a = st.data.dmem.get? a) : Bk m0 h t g B st3 :=
  K.keep (fun r hr ↦ hsv r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> rfl)) fun off hoff ↦ C.loc_word hloc (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; omega) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; omega)

/-- **`b17` to `b19`**: the bucket's `Vec`'s buffer freed if its capacity is not zero; then `b4`. -/
theorem Cx.bucket_end (T : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp
      (pre m0 h t ++ ups (rbk m0 h t) (vlen m0 h t)) st) (K : Bk m0 h t g B st)
    (hpc : st.pc = Host.addrOf (k + b17Offset)) {R : MachineState → Prop}
    (cont : ∀ st', Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp (pre m0 h (t + 1)) st' →
      Bk m0 h t g B st' → st'.pc = Host.addrOf (k + b4Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have ht := K.ht
  have hd : pre m0 h t ++ ups (rbk m0 h t) (vlen m0 h t) <+: pre m0 h (itm m0 h) := pfx_el ht le_rfl
  refine C.run T b17_in_code (List.cons_ne_nil _ _) (q17_exit ▸ q17.run) (fun _ h ↦ by cases h)
    (wf1 (ret := 0) (a := (bk m0 h t, 32)) (C.frmOk T) (C.bkArea T hd ht)) (m_k T.rsp 0 K.l32)
    (by rw [q17_mem]; simp) ⟨q17_regs .rsp (by simp), rfl⟩ hpc fun st1 T1 hm1 hfw1 hpc1 ↦ ?_
  have K1 : Bk m0 h t g B st1 := K.keep
    (fun r hr ↦ reg_kept (m_k T.rsp 0 K.l32) hm1 (q17_regs r (reg_sub (by decide) hr))
      (by revert r; decide)) (words_nil q17_mem hfw1)
  have hcap : (SBool.cmp .eq .W64 (.load 1 8 8) (.lit 0)).eval (E m0 st.data [(bk m0 h t, 32)]) =
      decide (vcap m0 h t = 0) := by
    simp only [SBool.eval, Sym.eval]
    rw [load_rest (r := 0) rfl, C.bk_word T hd ht (off := 8) (n := 8) (by decide) (by decide), eq0,
      toNat_ofNat_word]
    rfl
  simp only [PcOk, hcap] at hpc1
  by_cases hc : vcap m0 h t = 0
  · simp only [hc, decide_true, ↓reduceIte, C.lbl label_14_at, label_14_eq] at hpc1
    have hv : vblk m0 h t = [] := by simp [vblk, vecBlock, hc]
    exact cont st1 (by rw [← pfx_vec, hv, List.append_nil]; exact T1) K1 hpc1
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b17_next] at hpc1
    have hv : vblk m0 h t = [(BitVec.ofNat 64 (vptr m0 h t), 40 * vcap m0 h t)] := by
      simp [vblk, vecBlock, hc]
    have hp : pre m0 h t ++ ups (rbk m0 h t) (vlen m0 h t) ++
        (BitVec.ofNat 64 (vptr m0 h t), 40 * vcap m0 h t) :: [] <+: hintsBlocks m0.dmem h := by
      rw [← hv, pfx_vec]
      exact C.pfx_pre (by omega)
    have hwf := wf1 (ret := (Host.addrOf (k + b18Offset + b18.length)).toBitVec) (a := got)
      (C.frmOk T1) (C.gotArea T1)
    refine T1.call C.V C.P C.hdk C.hSf C.hfree (b := (BitVec.ofNat 64 (vptr m0 h t), 40 * vcap m0 h t))
      (b18_in_code.trans C.hp.1 (List.cons_ne_nil _ _))
      (q18_exit ▸ q18.run) hwf rfl (m_f T1.rsp _ fun _ hi ↦ C.got_byte T1 hi) rfl rfl q18_mem
      q18_regs.1 q18_keeps q18_regs.2 (load_frameN K1.l16) hpc1 hp fun st3 T3 hpc3 hsv hloc ↦ ?_
    have K3 := C.bk_call K1 hsv hloc
    rw [show pre m0 h t ++ ups (rbk m0 h t) (vlen m0 h t) ++
      [(BitVec.ofNat 64 (vptr m0 h t), 40 * vcap m0 h t)] = pre m0 h (t + 1) by rw [← hv, pfx_vec]] at T3
    rw [Nat.add_assoc, b18_next] at hpc3
    -- `b19`: back to `b4`.
    refine C.run T3 b19_in_code (List.cons_ne_nil _ _) (q19_exit ▸ q19.run) (fun _ h ↦ by cases h)
      (wf0 (ret := 0) (C.frmOk T3)) (m_n T3.rsp 0) (by rw [q19_mem]; simp)
      ⟨q19_regs .rsp (by simp), rfl⟩ hpc3 fun st4 T4 hm4 hfw4 hpc4 ↦ ?_
    simp only [PcOk, C.lbl label_14_at, label_14_eq] at hpc4
    exact cont st4 T4 (K3.keep (fun r hr ↦ hm4.regs r _ ((q19_regs r (reg_sub (by decide) hr)).trans
      (nS_reg (reg_ne (by decide) hr)))) (words_nil q19_mem hfw4)) hpc4

/-- **The full buckets from the `t`th on**, from `b5`, by induction on those left: their blocks
given back, at the end (`b20`). -/
theorem Cx.buckets (T : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp (pre m0 h t) st)
    (I : Scan m0 h t g B st) (hrcx : (st.data.regs.get64 .rcx).toNat = itm m0 h - t)
    (hpc : st.pc = Host.addrOf (k + b5Offset)) {R : MachineState → Prop}
    (cont : ∀ st', Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp (pre m0 h (itm m0 h)) st' →
      LW m0 st'.data.dmem 8 h.toNat → LW m0 st'.data.dmem 24 (msk m0 h) →
      st'.pc = Host.addrOf (k + b20Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨N, hN⟩ : ∃ N, itm m0 h - t = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing t g B st with
  | _ N ih =>
  have ht : t < itm m0 h := by have := I.grp.tlt; rwa [C.fi_len] at this
  refine scan_to8 C T I (ups_prefix _ ht.le) hrcx hpc fun st1 g1 B1 T1 I1 h40 hB1 hpc1 ↦ ?_
  have after : ∀ st2, Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp
      (pre m0 h t ++ ups (rbk m0 h t) (vlen m0 h t)) st2 → Bk m0 h t g1 B1 st2 →
      st2.pc = Host.addrOf (k + b17Offset) → Eventually (step1 Host.exe) R st2 :=
    fun st2 T2 K2 hpc2 ↦ C.bucket_end T2 K2 hpc2 fun st3 T3 K3 hpc3 ↦
      scan_b4 C T3 K3.scan K3.hB K3.l40 hpc3 (fun st4 T4 h8 h24 hl hpc4 ↦ by
        rw [hl] at T4; exact cont st4 T4 h8 h24 hpc4)
        fun st4 T4 I4 hrcx4 hpc4 ↦ ih (itm m0 h - (t + 1)) (by omega) T4 I4 hrcx4 hpc4 rfl
  refine bucket_b8 C T1 I1 hB1 h40 hpc1 (fun st2 T2 K2 hv hpc2 ↦ ?_) fun st2 T2 L2 hpc2 ↦ ?_
  · refine after st2 ?_ K2 hpc2
    rw [hv, ups_zero, List.append_nil]
    exact T2
  · refine C.elems (j := 0) ?_ L2 hpc2 after
    rw [ups_zero, List.append_nil]
    exact T2

/-- **The end** (`b20`, `b21`): every bucket's blocks given back, the table's block by a tail call
of `free`. -/
theorem Cx.tail_end (T : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp (pre m0 h (itm m0 h)) st)
    (h8 : LW m0 st.data.dmem 8 h.toNat) (h24 : LW m0 st.data.dmem 24 (msk m0 h))
    (hpc : st.pc = Host.addrOf (k + b20Offset)) :
    Eventually (step1 Host.exe) (Done hF rt S σ (hintsBlocks m0.dmem h) m0) st := by
  have hwf := wf2 (ret := 0) (a := (h, 32)) (b := got) (C.frmOk T) (C.mapA T) (C.gotArea T) C.map_got
  have hm := m_t T.rsp 0 h8 fun _ hi ↦ C.got_byte T hi
  obtain ⟨h1, h2⟩ := C.table_nat
  have hpow := (C.tab C.mask).1
  have hmsk : (E m0 st.data [(h, 32), got]).load 0 24 8 = BitVec.ofNat 64 (msk m0 h) := load_frameN h24
  have hc : (SBool.cmp .eq .W64 (.bin .add .W64 (.bin .shl .W64 (.load 0 24 8) (.lit 5)) (.load 0 24 8))
      (.lit 18446744073709551567)).eval (E m0 st.data [(h, 32), got]) = false := by
    simp only [SBool.eval, Sym.eval]
    rw [hmsk]
    exact b20_test hpow (by
      generalize (2 : Nat) ^ 64 = N at h2 ⊢
      omega)
  refine C.run T b20_in_code (List.cons_ne_nil _ _) (q20_exit ▸ q20.run) (fun _ h ↦ by cases h) hwf hm
    (by rw [q20_mem]; simp) ⟨q20_rsp, rfl⟩ hpc fun st1 T1 hm1 _ hpc1 ↦ ?_
  simp only [PcOk, hc, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b20_next] at hpc1
  have hd1 : st.data.dmem = st1.data.dmem := (hm1.dmem_eq hwf q20_mem).symm
  obtain ⟨hrsp21, hrdi21, hsv21⟩ := q21_regs
  refine free_done_mem C.V C.P C.hdk C.hSf C.hfree (C.all_eq).symm T1 (stx := st) hd1 (rest := [(h, 32), got])
    (b21_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q21_exit ▸ q21.run) hwf hm1 q21_mem hrsp21
    hsv21 hF_cover hrdi21 ?_ hpc1
  show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (BinOp.apply .sub .W64
    ((E m0 st.data [(h, 32), got]).load 1 0 8)
    (BinOp.apply .shl .W64 ((E m0 st.data [(h, 32), got]).load 0 24 8) (BitVec.ofNat 64 5))) = _
  rw [hmsk, load_rest (r := 0) rfl]
  have hf0 := C.field T (j := 0) (by decide)
  rw [show h + BitVec.ofNat 64 (8 * 0) = h + BitVec.ofNat 64 0 from rfl] at hf0
  rw [hf0]
  exact b21_rdi _ _

end

/-! ## The contract -/

omit [Host] in
/-- Group `0`'s area. -/
theorem grp0 (c : BitVec 64) : c + BitVec.ofNat 64 (16 * 0) = c := by
  rw [Nat.mul_zero]; exact BitVec.add_zero _

/-- **The hint map's drop's contract**, the form `Drop.Tail.callDrop` takes: for the map at RDI
(`HX`), its blocks `all` given back to the runtime, its callees' stack `S`. -/
@[expose] def HintsDropSpec (rt : Runtime) (S : Nat) : Prop :=
  ∀ (h : BitVec 64) (all : List Blk) (σ : RtState), Spec (Kraken.label! entryLabel)
    (fun m ↦ Pre hF rt S σ (objs h) all m ∧ HX h all m)
      (fun m m' ↦ Post hF rt S σ all m m' ∧ HoleKept m m')

/-- **The hint map's drop meets its contract**, using `free`'s (`FreeSpec`, its stack `Sf` within the
drop's callees' `S`): the map at RDI, its blocks `all` given back. -/
theorem hints_spec (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
    (h : BitVec 64) (all : List Blk) (σ : RtState) :
    Spec (Kraken.label! entryLabel) (fun m ↦ Pre hF rt S σ (objs h) all m ∧ HX h all m)
      (fun m m' ↦ Post hF rt S σ all m m' ∧ HoleKept m m') := by
  intro m0 ⟨V, hrdi, hall, htab, hjt⟩
  subst hall
  rw [hp.label entry_at, entry_eq]
  have hst := Left.of_kept (σ := σ) (all := hintsBlocks m0.dmem h) (m := m0) (dm := (⟨m0, 0⟩ : MachineState).data.dmem) fun _ h ↦ h
  have hwf : (E m0 m0 [(h, 32)] 0).WF :=
    wf1 ⟨V.frm_mapped hst, V.frm_noWrap⟩ (V.area_obj hst (o := (h, 32)) (by simp [objs]) within_self (by simp))
  have hm := m_e hrdi
  have hld : ∀ {f : Nat}, f < 4 → (E m0 m0 [(h, 32)] 0).load 1 (8 * f) 8 = BitVec.ofNat 64 (fieldOf m0.dmem h f) :=
    fun _ ↦ by rw [load_rest (r := 0) rfl]; rfl
  refine df_then hdk (exec_at (R := fun st ↦ Match (E m0 m0 [(h, 32)] 0) q0.out st.data ∧
      PcOk (E m0 m0 [(h, 32)] 0) q0.exit (Host.addrOf (k + b0Offset + b0.length)) st)
    (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) q0.run hwf (fun _ h ↦ by rw [q0_exit] at h; cases h) rfl hm
    fun st h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  have hc0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 8 8) (.load 1 8 8)) (.lit 0)).eval
      (E m0 m0 [(h, 32)] 0) = decide (msk m0 h = 0) := by
    simp only [SBool.eval, Sym.eval]
    rw [hld (f := 1) (by decide), and_self_eq0, toNat_field]
  rw [q0_exit] at hpc1
  simp only [PcOk, hc0] at hpc1
  by_cases hm0 : msk m0 h = 0
  · -- The empty singleton: no block; the return.
    simp only [hm0, decide_true, ↓reduceIte, hp.label label_16_at, label_16_eq] at hpc1
    have hnil : hintsBlocks m0.dmem h = [] := by
      unfold hintsBlocks; simp only [show fieldOf m0.dmem h 1 = 0 from hm0, ↓reduceIte]
    have P := V.pushed hwf hm1 q0_find q0_written q0_rsp
    have T : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 st1.data [] st1 :=
      ⟨P.rsp, hdf1.trans V.df, ⟨σ, Frame.refl P.pre, rfl⟩, List.nil_prefix, ProverAsm.Runtime.HoleKept.refl _⟩
    rw [hnil] at V T ⊢
    exact ret_done V P hdk T (rest := []) (b22_in_code.trans hp.1 (List.cons_ne_nil _ _))
      (q22_exit ▸ q22.run) (wf0 ⟨V.frm_mapped (T.kept P), V.frm_noWrap⟩) (m_n T.rsp 0) q22_mem q22_regs.1
      q22_regs.2 hF_cover hpc1
  · simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b0_next] at hpc1
    -- `b1`: the mask and the map saved, the items tested.
    refine df_then hdk (exec_at (R := fun st ↦ Match (E m0 m0 [(h, 32)] 0) q1.out st.data ∧
        PcOk (E m0 m0 [(h, 32)] 0) q1.exit (Host.addrOf (k + b1Offset + b1.length)) st)
      (b1_in_code.trans hp.1 (List.cons_ne_nil _ _)) q1.run hwf (fun _ h ↦ by rw [q1_exit] at h; cases h)
      hpc1 hm1 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ ?_
    have P := V.pushed hwf hm2 q1_find q1_written q1_regs.1
    have C : Cx k rt S Sf σ h m0 st2.data := ⟨V, P, hp, hdk, hfree, hSf, hrdi, htab, hjt, hm0⟩
    have T : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 st2.data [] st2 :=
      ⟨P.rsp, hdf2.trans (hdf1.trans V.df), ⟨σ, Frame.refl P.pre, rfl⟩, List.nil_prefix,
        ProverAsm.Runtime.HoleKept.refl _⟩
    have h8 : LW m0 st2.data.dmem 8 h.toNat := by
      unfold LW
      rw [loc_written hm2 rfl (by decide) q1_find8]
      show (h + BitVec.ofInt 64 0).toNat = h.toNat
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have h24 : LW m0 st2.data.dmem 24 (msk m0 h) := by
      unfold LW
      rw [loc_written hm2 rfl (by decide) q1_find24]
      show ((E m0 m0 [(h, 32)] 0).load 1 (8 * 1) 8).toNat = _
      rw [hld (f := 1) (by decide), toNat_field]
    have hitm : (st2.data.regs.get64 .rcx).toNat = itm m0 h := by
      rw [hm2.regs _ _ q1_regs.2]
      show ((E m0 m0 [(h, 32)] 0).load 1 (8 * 3) 8).toNat = _
      rw [hld (f := 3) (by decide), toNat_field]
    have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 24 8) (.load 1 24 8)) (.lit 0)).eval
        (E m0 m0 [(h, 32)] 0) = decide (itm m0 h = 0) := by
      simp only [SBool.eval, Sym.eval]
      rw [hld (f := 3) (by decide), and_self_eq0, toNat_field]
    rw [q1_exit] at hpc2
    simp only [PcOk, hc1] at hpc2
    by_cases hi0 : itm m0 h = 0
    · -- No item: the table's block alone.
      simp only [hi0, decide_true, ↓reduceIte, hp.label label_15_at, label_15_eq] at hpc2
      refine C.tail_end ?_ h8 h24 hpc2
      rw [hi0]
      exact T
    · simp only [hi0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b1_next] at hpc2
      -- `b2`: group `0`'s mask, on to the scan.
      have hal := C.grp_al (g := 0) (by omega)
      rw [grp0] at hal
      have hwf2 := wf2 (ret := 0) (a := (h, 32)) (b := (ctl m0 h, 16)) (C.frmOk T)
        (C.mapA T) (by have := C.grpArea T List.nil_prefix (g := 0) (by omega); rwa [grp0] at this)
        (by have := C.map_grp (g := 0) (by omega); rwa [grp0] at this)
      have hc : wordOf st2.data.dmem h 8 = (ctl m0 h).toNat := by
        have := C.field T (j := 0) (by decide)
        rw [show h + BitVec.ofNat 64 (8 * 0) = h + BitVec.ofNat 64 0 from rfl, BitVec.add_zero] at this
        rw [this, toNat_field]
      refine C.run T b2_in_code (List.cons_ne_nil _ _) (q2_exit ▸ q2.run) (fun _ h ↦ by cases h) hwf2
        (m_g0 T.rsp 0 h8 hc hal.2) (by rw [q2_mem]; simp) ⟨q2_regs.1, rfl⟩ hpc2 fun st3 T3 hm3 hfw3 hpc3 ↦ ?_
      simp only [PcOk, hp.label label_3_at, label_3_eq] at hpc3
      obtain ⟨-, hr13, hrbp, hr15, hrcx, hrbx⟩ := q2_regs
      have hw3 : ∀ off, off + 8 ≤ hF.P + 16 → wordOf st3.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 =
          wordOf st2.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 := fun off hle ↦ hfw3 off hle (by rw [q2_mem]; simp)
      have hctl : (E m0 st2.data [(h, 32), (ctl m0 h, 16)]).load 1 0 8 = ctl m0 h := by
        rw [load_rest (r := 0) rfl, BitVec.add_zero, hc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      generalize hx : (grpMsk 2).eval (E m0 st2.data [(h, 32), (ctl m0 h, 16)]) = x
      have I : Scan m0 h 0 0 (nlo x) st3 := {
        rbx := by rw [hm3.regs _ _ hrbx, ← hx]; exact not32_lo _
        r13 := by
          rw [hm3.regs _ _ hr13]
          show (E m0 st2.data [(h, 32), (ctl m0 h, 16)]).load 1 0 8 = _
          rw [hctl, Nat.mul_zero, BitVec.sub_zero]
        rbp := by
          rw [hm3.regs _ _ hrbp]
          show BinOp.apply .add .W64 ((E m0 st2.data [(h, 32), (ctl m0 h, 16)]).load 1 0 8) (BitVec.ofNat 64 16) = _
          rw [hctl]
          simp only [BinOp.apply, low_W64, ext_W64, Nat.mul_zero, Nat.zero_add]
        r15 := by rw [hm3.regs _ _ hr15]; rfl
        l8 := (hw3 8 (by decide)).trans h8
        l24 := (hw3 24 (by decide)).trans h24
        grp := grpInv_start (by rw [C.fi_len]; omega) (nlo_lt x) fun j hj ↦ by
          rw [← hx, nlo_grp 2 hj]
          have := C.grp_byte T (List.nil_prefix) (g := 0) (by omega) hj
          rwa [grp0, Nat.mul_zero, Nat.zero_add] at this
        hg := Nat.zero_le _ }
      have hrcx3 : (st3.data.regs.get64 .rcx).toNat = itm m0 h - 0 := by
        rw [hm3.regs _ _ hrcx, Nat.sub_zero]
        exact hitm
      exact C.buckets (t := 0) T3 I hrcx3 hpc3 fun st4 T4 h84 h244 hpc4 ↦ C.tail_end T4 h84 h244 hpc4

/-- **The hint map's drop meets `HintsDropSpec`**. -/
theorem hintsDrop_spec (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) :
    HintsDropSpec rt S :=
  hints_spec hp hdk hfree hSf

end

end ProverX64V3Clmul.Shim.Drop.Hints
