module

public import ProverX64V3Clmul.Pool.FinishCall.Parts
public import ProverX64V3Clmul.Trace.Append.Tasks
public import ProverX64V3Clmul.KeccakGkr.Frame

/-!
# From `finish`'s passes to `RowSet::append`'s call in `segments::run` (x86-64)

From `L731` (`4567`), where the count pass leaves it, `finish` clears `IN_TASK`, appends the outputs' Keccak steps to
`steps` (`steps_loop`), makes the parts (`parts_spec`) and calls `RowSet::append` (`L747`, `4663`). `to_call` runs it
to `RowSet::append`'s entry, with the registers and the memory there in terms of `L731`'s memory `C.d0`.

`RestPre` states what this takes at `L731`: the loop's (`SFix`) and the parts' (`PFix`) hypotheses, `IN_TASK`'s byte
off everything they read, `steps` at its start and the frame's word that holds the `RowSet`'s address.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Pool.Fixups (reg_of_keepsAll load_eval wordAt_of_write)
open ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (InLive)

@[expose] public section

/-- The loop's context from memory `d` on. -/
def SCtx.at (C : SCtx) (d : DataMem) : SCtx := { C with d0 := d }

section
variable [Kraken.Labels]

/-- `IN_TASK`'s byte at `it`: none of the bytes the loop reads, mapped, no GOT slot's. -/
structure ItOff (C : SCtx) (it : BitVec 64) : Prop where
  itNe : ∀ q, (stk C.R C.S q ∨ InRange C.base (584 * C.L) q ∨
    (∃ j < C.L, InRange (C.ln j) (200 * C.nl j) q) ∨ InRange C.sv 24 q ∨ C.Born q) → q ≠ it
  itM : (C.d0.get? it).isSome
  itGot : GotApart it 1

/-- **What `finish` takes at `L731`** (`4567`), memory `C.d0`, `IN_TASK` at `it`, the `RowSet` at `rows`. -/
structure RestPre (rt : Runtime) (C : SCtx) (it : BitVec 64) (Sa : Nat) (rows : BitVec 64) : Prop where
  fix : SFix rt C
  pf : PFix C Sa
  itOff : ItOff C it
  itNw : NoWrap it 1
  hdr : VecHdrAt C.d0 C.sv C.h0 C.len0
  cap63 : 200 * C.h0.cap.toNat < 2 ^ 63
  bytes : BytesAt C.d0 C.h0.ptr C.B0
  blen : C.B0.length ≤ 200 * C.h0.cap.toNat
  wRows : WordAt C.d0 (C.R + BitVec.ofNat 64 992) 8 rows.toNat
  endNw : C.base.toNat + 584 * C.L < 2 ^ 64
  stkLive : ∀ q, stk C.R C.S q → ¬ InLive C.σ0 q

/-- **The machine at `RowSet::append`'s entry**: RSP the return slot, the `RowSet`, the parts and their count in RDI,
RSI and RDX, the parts in RBX too, the direction flag clear; the memory `m`'s of the call site (`SMem`, `PMem`, from `d1`, `IN_TASK` cleared)
but for the return slot. -/
structure CallMem (rt : Runtime) (C : SCtx) (rows pp : BitVec 64) (d1 : DataMem) (σ : RtState) (hh : VecHdr)
    (d : DataMem) (m1 : MachineData) : Prop where
  rsp : reg m1 .rsp = C.R - 8#64
  rdi : reg m1 .rdi = rows
  rsi : reg m1 .rsi = pp
  rdx : reg m1 .rdx = BitVec.ofNat 64 C.L
  rbx : reg m1 .rbx = pp
  df : m1.df = false
  sm : SMem rt (C.at d1) (C.at d1).lenE (C.at d1).BE σ hh d
  parts : C.L ≠ 0 → PMem rt (C.at d1) σ hh pp C.L d
  none : C.L = 0 → pp = BitVec.ofNat 64 8
  live : ∀ q, stk C.R C.S q → ¬ InLive σ q
  kept : Kept d m1.dmem
  same : SameOutside d m1.dmem (InRange (C.R - 8#64) 8)

end

/-! ## `IN_TASK` cleared -/

section
variable [Kraken.Labels] {rt : Runtime} {C : SCtx}

omit [Kraken.Labels] in
theorem born_at {d1 : DataMem} {it : BitVec 64} (hk : Kept C.d0 d1)
    (hs : SameOutside C.d0 d1 (InRange it 1)) (hm : (C.d0.get? it).isSome) (q : BitVec 64) :
    (C.at d1).Born q ↔ C.Born q := by
  have e : (d1.get? q).isNone = (C.d0.get? q).isNone := by
    by_cases hq : q = it
    · subst hq
      have := hk _ hm
      cases e1 : d1.get? q <;> cases e2 : C.d0.get? q <;> simp_all
    · rw [hs q fun h ↦ hq (eq_of_inRange_one h)]
  show (C.σ0.own q ∨ (d1.get? q).isNone ∨ InRegions (C.h0.block 200) q) ↔
    (C.σ0.own q ∨ (C.d0.get? q).isNone ∨ InRegions (C.h0.block 200) q)
  rw [e]

omit [Kraken.Labels] in
/-- A word off `IN_TASK` survives its clearing. -/
theorem word_at {d1 : DataMem} {it : BitVec 64} (hs : SameOutside C.d0 d1 (InRange it 1))
    {a : BitVec 64} {n v : Nat} (hne : ∀ i < n, a + BitVec.ofNat 64 i ≠ it) (hw : WordAt C.d0 a n v) :
    WordAt d1 a n v :=
  hw.of_agree fun i hi ↦ hs _ fun h ↦ hne i hi (eq_of_inRange_one h)

/-- **The loop's hypotheses after `IN_TASK`'s clearing**, `IN_TASK` none of the bytes they read. -/
theorem SFix.at {it : BitVec 64} (hf : SFix rt C) (h : ItOff C it) {d1 : DataMem} (hk : Kept C.d0 d1)
    (hs : SameOutside C.d0 d1 (InRange it 1)) : SFix rt (C.at d1) := by
  have hF := hf.frame
  have hb := born_at hk hs h.itM
  have hc : ∀ q, (C.at d1).Chg q ↔ C.Chg q := fun q ↦ by
    show ((C.at d1).Born q ∨ _) ↔ (C.Born q ∨ _)
    rw [hb q]; rfl
  have hstkW : ∀ {o n v : Nat}, o + n ≤ 2448 → 0 < n → WordAt C.d0 (C.R + BitVec.ofNat 64 o) n v →
      WordAt d1 (C.R + BitVec.ofNat 64 o) n v := fun ho hn hw ↦
    word_at hs (fun i hi ↦ h.itNe _ (.inl (hF.win_stk ho hn (inRange_add (by omega) hi)))) hw
  have hout : ∀ {j o v : Nat}, j < C.L → o + 8 ≤ 584 → WordAt C.d0 (outA C.base j + BitVec.ofNat 64 o) 8 v →
      WordAt d1 (outA C.base j + BitVec.ofNat 64 o) 8 v := fun hj ho hw ↦
    word_at hs (fun i hi ↦ h.itNe _ (.inr (.inl (by
      rw [outA, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact inRange_add hf.o64 (by omega))))) hw
  have hsvW : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt C.d0 (C.sv + BitVec.ofNat 64 o) 8 v →
      WordAt d1 (C.sv + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
    word_at hs (fun i hi ↦ h.itNe _ (.inr (.inr (.inr (.inl (by
      rw [add_ofNat_add_ofNat]; exact inRange_add (by decide) (by omega))))))) hw
  refine ⟨hF, hf.sr, hf.sm, fun q hq hb' ↦ hf.lowOk q hq ((hb q).mp hb'), hf.got,
    hstkW (o := 272) (by decide) (by decide) hf.wSv, hstkW (o := 104) (by decide) (by decide) hf.wEnd,
    hf.o64, hf.outNw, fun q hq ↦ ⟨fun hc' ↦ (hf.outOff q hq).1 ((hc q).mp hc'), (hf.outOff q hq).2⟩,
    fun j hj ↦ hout (o := 568) hj (by decide) (hf.outLn j hj),
    fun j hj ↦ hout (o := 576) hj (by decide) (hf.outNl j hj),
    fun j hj ↦ ⟨(hf.src j hj).1, fun q hq ↦ ⟨fun hc' ↦ ((hf.src j hj).2 q hq).1 ((hc q).mp hc'),
      ((hf.src j hj).2 q hq).2⟩⟩,
    hf.svNw, fun q hq ↦ ⟨fun hb' ↦ (hf.svOff q hq).1 ((hb q).mp hb'), (hf.svOff q hq).2⟩, hf.svGot,
    hf.B0len, RtAt.of_same hf.rt0 hk hs (fun q hq ho ↦ h.itNe q (.inr (.inr (.inr (.inr (.inl ho)))))
      (eq_of_inRange_one hq)) fun l hl i hi hq ↦ h.itGot l hl i hi (by
        rw [eq_of_inRange_one hq]
        have := inRange_add (a := it) (show 1 < 2 ^ 64 by decide) (show 0 < 1 by decide)
        rwa [BitVec.add_zero] at this),
    fun q hq ↦ hk q (hf.stkM q hq), fun i hi ↦ hk _ (hf.outM i hi),
    fun j hj i hi ↦ hk _ (hf.srcM j hj i hi),
    fun b hb' ↦ ⟨(hf.blk0 b hb').1, fun i hi ↦ hk _ ((hf.blk0 b hb').2.1 i hi), (hf.blk0 b hb').2.2⟩⟩

theorem RestPre.fixAt {it : BitVec 64} {Sa : Nat} {rows : BitVec 64}
    (h : RestPre rt C it Sa rows) {d1 : DataMem} (hk : Kept C.d0 d1)
    (hs : SameOutside C.d0 d1 (InRange it 1)) : SFix rt (C.at d1) :=
  h.fix.at h.itOff hk hs

end


/-! ## From `L731` to the call -/

section
variable [Host] {k : Nat} {rt : Runtime} {C : SCtx}

open ProverX64V3Clmul.Trace (ofNat_toNat' add_ofInt_zero)

omit [Host] in
/-- The call's stack and return slot are the frame's stack. -/
theorem scr_stk [Kraken.Labels] {S : Nat} {R q : BitVec 64} {m : MachineData} (hF : FrameFit S R)
    (hrsp : rspOf m = R) (h : scratchRet m S q) : stk R S q := by
  have hlo := hF.lo
  have hhi := hF.hi
  have e1 : (R - BitVec.ofNat 64 S).toNat = R.toNat - S := KeccakGkr.toNat_sub_of_le (by omega)
  have e2 : (R - BitVec.ofNat 64 (S + 8)).toNat = R.toNat - (S + 8) := KeccakGkr.toNat_sub_of_le (by omega)
  have n1 : (R - BitVec.ofNat 64 S).toNat + (S + 8) ≤ 2 ^ 64 := by
    rw [e1]; exact Nat.le_trans (by omega : R.toNat - S + (S + 8) ≤ R.toNat + 2448) hhi
  have n2 : (R - BitVec.ofNat 64 (S + 8)).toNat + (S + 2456) ≤ 2 ^ 64 := by
    rw [e2]
    have e3 : R.toNat - (S + 8) + (S + 2456) = R.toNat + 2448 := by
      rw [show S + 2456 = S + 8 + 2448 from rfl, ← Nat.add_assoc, Nat.sub_add_cancel hlo]
    rw [e3]; exact hhi
  unfold scratchRet at h
  rw [hrsp] at h
  have h' := (ProverX64V3Clmul.Runtime.inRange_iff n1).mp h
  unfold stk
  refine (ProverX64V3Clmul.Runtime.inRange_iff n2).mpr ?_
  rw [e1] at h'
  rw [e2]
  clear n1 n2 e1 e2 h
  omega


/-- **The loop's memory at its start**, after `IN_TASK`'s clearing. -/
theorem smem_start {it : BitVec 64} {Sa : Nat} {rows : BitVec 64}
    (h : RestPre rt C it Sa rows) {d1 : DataMem} (hk1 : Kept C.d0 d1)
    (hs1 : SameOutside C.d0 d1 (InRange it 1)) :
    SMem rt (C.at d1) (C.len0 + lanesLen C.nl 0) (C.B0 ++ lanesBytes d1 C.ln C.nl 0) C.σ0 C.h0 d1 := by
  have hf := h.fix
  have hfix1 := h.fixAt hk1 hs1
  have hb := born_at hk1 hs1 h.itOff.itM
  have hsvW1 : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt C.d0 (C.sv + BitVec.ofNat 64 o) 8 v →
      WordAt d1 (C.sv + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
    word_at hs1 (fun i hi ↦ by
      rw [add_ofNat_add_ofNat]
      exact h.itOff.itNe _ (.inr (.inr (.inr (.inl (inRange_add (by decide) (by omega))))))) hw
  have hdr0 : WordAt C.d0 (C.sv + BitVec.ofNat 64 0) 8 C.h0.cap.toNat := by
    rw [BitVec.add_zero]; exact h.hdr.1
  have hdr1 : VecHdrAt d1 C.sv C.h0 C.len0 := by
    refine ⟨?_, hsvW1 (o := 8) (by decide) h.hdr.2.1, hsvW1 (o := 16) (by decide) h.hdr.2.2.1, h.hdr.2.2.2⟩
    have := hsvW1 (o := 0) (by decide) hdr0
    rwa [BitVec.add_zero] at this
  refine ⟨hfix1.rt0, fun q ho ↦ (hb q).mpr (.inl ho), fun b hb' _ ↦ hb', hdr1, hfix1.blk0, h.cap63,
    fun q hq ↦ .inr (.inr hq), ?_, by simp only [lanesBytes, List.append_nil]; exact h.blen,
    fun q _ hq ↦ hq, fun q _ ↦ rfl, fun b hb ↦ .inl hb, ⟨rfl, rfl⟩⟩
  show BytesAt d1 C.h0.ptr (C.B0 ++ [])
  rw [List.append_nil]
  refine fun i hi ↦ (hs1 _ fun hin ↦ ?_).trans (h.bytes i hi)
  have hq : InRegions (C.h0.block 200) (C.h0.ptr + BitVec.ofNat 64 i) := by
    unfold VecHdr.block
    have hc : C.h0.cap ≠ 0 := fun h0 ↦ by
      have := h.blen
      have : C.h0.cap.toNat = 0 := by rw [h0]; rfl
      omega
    simp only [hc, ↓reduceIte]
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    have := h.blen
    have := h.cap63
    have hnw := (hf.blk0 (C.h0.ptr, 200 * C.h0.cap.toNat) (by unfold VecHdr.block; simp only [hc, ↓reduceIte, List.mem_singleton])).2.2
    exact inRange_add (by unfold NoWrap at hnw; simp only at hnw; omega) (by simp only; omega)
  exact h.itOff.itNe _ (.inr (.inr (.inr (.inr (.inr (.inr hq)))))) (eq_of_inRange_one hin)

/-- **`IN_TASK` cleared** (`L731`, `4567`): with no output at `RowSet::append`'s call site (`L747`),
else at the steps loop's head (`L735`) for output `0`. -/
theorem rest_start (hp : Placed code k) {it : BitVec 64} {Sa : Nat} {rows : BitVec 64} (h : RestPre rt C it Sa rows)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 4567)) (hrsp : reg st.data .rsp = C.R)
    (hrax : reg st.data .rax = it) (hdf : st.data.df = false) (hd : st.data.dmem = C.d0) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ d1, Kept C.d0 d1 ∧ SameOutside C.d0 d1 (InRange it 1) ∧
      WordAt d1 it 1 0 ∧ st'.data.dmem = d1 ∧ st'.data.df = false ∧
      ((C.L = 0 ∧ st'.pc = Host.addrOf (k + 4663) ∧ reg st'.data .rsp = C.R ∧
          reg st'.data .rbx = BitVec.ofNat 64 8) ∨
        (0 < C.L ∧ StepsAt k rt (C.at d1) 0 st'))) st := by
  have hf := h.fix
  have hF := hf.frame
  have hlo := hF.lo
  have hhi := hF.hi
  have hend := h.endNw
  have hfm : Mapped st.data.dmem (C.R - 8#64) 2456 := fun i hi ↦ hd ▸ hf.stkM _ (hF.frame_stk hi)
  have hsvm : Mapped st.data.dmem C.sv 24 := hd ▸
    ProverX64V3Clmul.Trace.mapped_append (n' := 8) (ProverX64V3Clmul.Trace.mapped16 h.hdr.1.1 h.hdr.2.1.1)
      h.hdr.2.2.1.1
  have hitm : Mapped st.data.dmem it 1 := fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero, hd]; exact h.itOff.itM
  have hitSv : ∀ i < 24, C.sv + BitVec.ofNat 64 i ≠ it := fun i hi ↦
    h.itOff.itNe _ (.inr (.inr (.inr (.inl (inRange_add (by decide) hi)))))
  let env : Env := renv C.R st.data [(it, 1), (C.sv, 24)] [] (fun _ ↦ 0)
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨hfm, hF.noWrap⟩, ⟨hitm, h.itNw⟩, ⟨hsvm, hf.svNw⟩, trivial⟩
      (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _)))
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hF.apart Nat.one_pos fun i hi hstk ↦ h.itOff.itNe _ (.inl hstk) (by
          obtain rfl : i = 0 := by omega
          exact BitVec.add_zero _)
      · exact hF.apart (show 0 < 24 by decide) fun i hi ↦ (hf.svOff _ (inRange_add (by decide) hi)).2
    · intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact ProverX64V3Clmul.Trace.apart_of_not_inRange Nat.one_pos (show 0 < 24 by decide)
        fun i hi hin ↦ hitSv i hi (eq_of_inRange_one hin)
  have hsvW : WordAt st.data.dmem (C.R + BitVec.ofNat 64 272) 8 C.sv.toNat := hd ▸ hf.wSv
  have hm : Match env tail0S st.data := by
    have hal : (Sym.load 0 280 8).eval env = env.base 2 + BitVec.ofInt 64 0 := by
      show (Sym.load 0 (272 + 8) 8).eval _ = _
      rw [renv_word hsvW, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact (BitVec.add_zero _).symm
    exact match_ofMachine_ro (m := st.data) (regions := [(C.R - 8#64, 2456), (it, 1), (C.sv, 24)])
      (vars := fun _ ↦ 0) (ret := 0) (ro := []) (sregions := [2456, 1, 24])
      (known := [(.rsp, .ptr 0 8), (.rax, .ptr 1 0)]) (labels := []) (bounds := [])
      (aliases := [(.load 0 280 8, 2, 0)])
      ⟨rfl, rfl, rfl, trivial⟩ ⟨renv_rsp hrsp, hrax.trans (add_ofInt_zero it).symm, trivial⟩
      trivial trivial ⟨hal, trivial⟩
  have hbase' : (Sym.load 0 32 8).eval env = BitVec.ofNat 64 C.base.toNat :=
    renv_word (o := 24) (hd ▸ h.pf.wBase)
  have hbase : (Sym.load 0 32 8).eval env = C.base := by rw [hbase', ofNat_toNat']
  have hendW : (Sym.load 0 112 8).eval env = BitVec.ofNat 64 (C.base.toNat + 584 * C.L) := by
    show (Sym.load 0 (104 + 8) 8).eval _ = _
    rw [renv_word (hd ▸ hf.wEnd), outA, KeccakGkr.toNat_add_of_lt (by omega)]
  have c_none : cNone.eval env = decide (C.L = 0) := by
    show CmpOp.apply .eq .W64 ((Sym.load 0 32 8).eval env) ((Sym.load 0 112 8).eval env) = _
    rw [hendW, hbase', ProverX64V3Clmul.Trace.eq_apply C.base.isLt (by omega)]
    by_cases e : C.L = 0 <;> simp [e]
  obtain ⟨s0sp, s0bx, s0mem, s1sp, s1bx, s1r13, s1r15, s1mem⟩ := t0_S
  have hb1 : env.regions[1]? = some (it, 1) := rfl
  have post : ∀ {S' : SState} {m : MachineData}, Match env S' m → S'.mem = [⟨1, 0, 1, .lit 0⟩] →
      Kept C.d0 m.dmem ∧ SameOutside C.d0 m.dmem (InRange it 1) ∧ WordAt m.dmem it 1 0 := fun hm2 hmem ↦
    ⟨hd ▸ hm2.kept_ro hwf.toWFRo, hd ▸ same_of_writes hm2 hwf.toWFRo hb1 (by rw [hmem]; decide), by
      have := ProverX64V3Clmul.Pool.Fixups.wordAt_of_write hm2 (r := 1) (off := 0) (n := 1) (x := 0)
        (v := .lit 0) hb1 (by decide)
        (fun i hi ↦ by obtain rfl : i = 0 := (by omega); rw [hmem]; rfl) rfl (by decide) (by decide)
      rwa [BitVec.add_zero] at this⟩
  refine walk_then hp t0_eq hwf.toWFRo ⟨trivial, trivial, trivial⟩ hpc hm ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨hm1, ⟨hc, -⟩, hpc1⟩
    rw [c_none] at hc
    obtain ⟨hk1, hs1, hz1⟩ := post hm1 s0mem
    exact .done _ ⟨_, hk1, hs1, hz1, rfl, hm1.df.trans hdf, .inl ⟨of_decide_eq_true hc, hpc1,
      (hm1.regs .rsp _ s0sp).trans ((renv_rsp hrsp).symm.trans hrsp), (hm1.regs .rbx _ s0bx).trans rfl⟩⟩
  · rintro st1 ⟨hm1, ⟨hc, -⟩, hpc1⟩
    rw [c_none] at hc
    have hL0 : C.L ≠ 0 := of_decide_eq_false hc
    obtain ⟨hk1, hs1, hz1⟩ := post hm1 s1mem
    set d1 := st1.data.dmem
    have hdr0 : WordAt C.d0 (C.sv + BitVec.ofNat 64 0) 8 C.h0.cap.toNat := by
      rw [BitVec.add_zero]; exact h.hdr.1
    have hl2 : ∀ {o v : Nat}, WordAt C.d0 (C.sv + BitVec.ofNat 64 o) 8 v →
        (Sym.load 2 o 8).eval env = BitVec.ofNat 64 v := fun hw ↦ load_eval (by
      show WordAt st.data.dmem (C.sv + BitVec.ofNat 64 _) 8 _
      rw [hd]; exact hw)
    refine .done _ ⟨d1, hk1, hs1, hz1, rfl, hm1.df.trans hdf, .inr ⟨Nat.pos_of_ne_zero hL0, hpc1,
      (hm1.regs .rsp _ s1sp).trans ((renv_rsp hrsp).symm.trans hrsp), ?_, hm1.df.trans hdf,
      C.σ0, C.h0, ?_, ?_, ?_⟩⟩
    · refine (hm1.regs .r15 _ s1r15).trans ?_
      rw [hbase]
      show C.base = C.base + BitVec.ofNat 64 (584 * 0)
      rw [Nat.mul_zero, BitVec.add_zero]
    · refine (hm1.regs .r13 _ s1r13).trans ?_
      rw [hl2 hdr0, ofNat_toNat']
    · exact (hm1.regs .rbx _ s1bx).trans (hl2 h.hdr.2.2.1)
    · exact smem_start h hk1 hs1

omit [Host] in
/-- **The stack in no live block of the loop's**: a live block is one of `L731`'s, none of which
holds a stack byte, or made of `Born` bytes, none of which is the stack's (`SMem.liveIn`). -/
theorem SMem.stkLive [Kraken.Labels] {it : BitVec 64} {Sa : Nat} {rows : BitVec 64} (h : RestPre rt C it Sa rows) {d1 : DataMem}
    (hk1 : Kept C.d0 d1) (hs1 : SameOutside C.d0 d1 (InRange it 1)) {σ : RtState} {hh : VecHdr}
    {len : Nat} {B : List UInt8} {d : DataMem} (hs : SMem rt (C.at d1) len B σ hh d) {q : BitVec 64}
    (hq : stk C.R C.S q) : ¬ InLive σ q := by
  rintro ⟨b, hb, hin⟩
  rcases hs.liveIn b hb with h0 | hborn
  · exact h.stkLive q hq ⟨b, h0, hin⟩
  · have := hborn _ hin
    rw [addr_of_sub'] at this
    exact (h.fixAt hk1 hs1).lowOk q hq this

omit [Host] in
/-- A word of the frame off the stack below it, from `L731` to the call site. -/
theorem RestPre.word {rows it : BitVec 64} {Sa : Nat} [Kraken.Labels] (h : RestPre rt C it Sa rows) {d1 : DataMem}
    (hk1 : Kept C.d0 d1) (hs1 : SameOutside C.d0 d1 (InRange it 1)) {σ : RtState} {hh : VecHdr} {len : Nat}
    {B : List UInt8} {d : DataMem} (hs : SMem rt (C.at d1) len B σ hh d) {o v : Nat} (ho : o + 8 ≤ 2448)
    (hw : WordAt C.d0 (C.R + BitVec.ofNat 64 o) 8 v) : WordAt d (C.R + BitVec.ofNat 64 o) 8 v :=
  hs.frame (h.fixAt hk1 hs1) ho (by decide) (word_at hs1 (fun i hi ↦
    h.itOff.itNe _ (.inl (h.fix.frame.win_stk ho (by decide) (inRange_add (by decide) hi)))) hw)

/-- **The call** (`L747`, `4663`): from the loop's and the parts' memory to `RowSet::append`'s entry. -/
theorem call_step (hp : Placed code k) {rows it : BitVec 64} {Sa : Nat} (h : RestPre rt C it Sa rows) {d1 : DataMem}
    (hk1 : Kept C.d0 d1) (hs1 : SameOutside C.d0 d1 (InRange it 1)) {σ : RtState} {hh : VecHdr} {pp : BitVec 64}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 4663))
    (hs : SMem rt (C.at d1) (C.at d1).lenE (C.at d1).BE σ hh st.data.dmem)
    (hpm : C.L ≠ 0 → PMem rt (C.at d1) σ hh pp C.L st.data.dmem) (hp8 : C.L = 0 → pp = BitVec.ofNat 64 8)
    (hrsp : reg st.data .rsp = C.R) (hdf : st.data.df = false) (hrbx : reg st.data .rbx = pp) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! rowSetAppendL ∧
      retOf st'.data = Host.addrOf (k + 4669) ∧ CallMem rt C rows pp d1 σ hh st.data.dmem st'.data) st := by
  have hF := h.fix.frame
  have hlo := hF.lo
  have hhi := hF.hi
  have hfix1 := h.fixAt hk1 hs1
  have h8 : 8 ≤ C.R.toNat := by omega
  let env : Env := renv C.R st.data [] [] (fun _ ↦ 0) (Host.addrOf (k + 4669)).toBitVec
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ hs.stkMap hfix1 (hF.frame_stk hi), hF.noWrap⟩, trivial⟩ ?_
    intro r r' b b' n n' _ hne h1 h2
    have h1' := (List.getElem?_eq_some_iff.mp h1).1
    have h2' := (List.getElem?_eq_some_iff.mp h2).1
    simp [env] at h1' h2'
    omega
  have hm : Match env tailFr st.data :=
    match_ofMachine_ro ⟨rfl, trivial⟩ ⟨renv_rsp hrsp, trivial⟩ trivial trivial trivial
  obtain ⟨hsp0, hdi0, hsi0, hdx0, hmem0, hkp0⟩ := tC_S
  refine walk_then hp tC_eq hwf (by walk_ret) hpc hm ⟨?_, trivial⟩
  rintro st1 ⟨hm1, -, hpc1⟩
  refine .done _ ⟨hpc1.1, hpc1.2, ⟨(hm1.regs .rsp _ hsp0).trans (BitVec.add_zero _), ?_, (hm1.regs .rsi _ hsi0).trans hrbx,
    ?_, (reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkp0 (r := .rbx) (by simp)).trans hrbx, hm1.df.trans hdf, hs, hpm, hp8, fun q hq ↦ SMem.stkLive h hk1 hs1 hs hq, hm1.kept_ro hwf, fun q hq ↦ ?_⟩⟩
  · refine (hm1.regs .rdi _ hdi0).trans ?_
    show (Sym.load 0 (992 + 8) 8).eval env = _
    rw [renv_word (h.word hk1 hs1 hs (by decide) h.wRows), ofNat_toNat']
  · refine (hm1.regs .rdx _ hdx0).trans ?_
    show (Sym.load 0 (16 + 8) 8).eval env = _
    exact renv_word (h.word hk1 hs1 hs (by decide) h.pf.wL)
  · refine hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, e1, e2⟩ ↦ ?_
    rw [hmem0, List.mem_singleton] at hw
    subst hw
    simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hq ((ProverX64V3Clmul.Runtime.inRange_iff (by rw [KeccakGkr.toNat_sub_of_le h8]; omega)).mpr
      ⟨by omega, by omega⟩)

/-- **`finish` from its passes to `RowSet::append`'s entry** (`L731`, `4567`): `IN_TASK` cleared, the steps loop, the
parts and the call; or a stop. -/
theorem to_call (hp : Placed code k) (hdk : DfKept) {rows it : BitVec 64} {Sa : Nat} (h : RestPre rt C it Sa rows)
    (hres : ReserveSpecFor coreReserveSym 200 8 true rt C.Sr) (hcpy : MemcpySpec C.Sm) (halloc : RustAllocSpec rt Sa)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 4567)) (hrsp : reg st.data .rsp = C.R)
    (hrax : reg st.data .rax = it) (hdf : st.data.df = false) (hd : st.data.dmem = C.d0) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Kraken.label! rowSetAppendL ∧
      retOf st'.data = Host.addrOf (k + 4669) ∧ ∃ (d1 : DataMem) (σ : RtState) (hh : VecHdr) (pp : BitVec 64)
        (d : DataMem), Kept C.d0 d1 ∧ SameOutside C.d0 d1 (InRange it 1) ∧ WordAt d1 it 1 0 ∧
        CallMem rt C rows pp d1 σ hh d st'.data)) st := by
  refine Eventually.bind (rest_start hp h hpc hrsp hrax hdf hd) fun st1 ⟨d1, hk1, hs1, hz1, hd1, hdf1, hbr⟩ ↦ ?_
  have hfix1 := h.fixAt hk1 hs1
  rcases hbr with ⟨hL0, hpc1, hrsp1, hrbx1⟩ | ⟨hL0, hat⟩
  · -- No output.
    have hs := smem_start h hk1 hs1
    have e1 : (C.at d1).lenE = C.len0 + lanesLen C.nl 0 := by
      show C.len0 + lanesLen C.nl C.L = _
      rw [hL0]
    have e2 : (C.at d1).BE = C.B0 ++ lanesBytes d1 C.ln C.nl 0 := by
      show C.B0 ++ lanesBytes d1 C.ln C.nl C.L = _
      rw [hL0]
    exact (call_step hp h hk1 hs1 (σ := C.σ0) (hh := C.h0) (pp := BitVec.ofNat 64 8) hpc1 (by rw [e1, e2, hd1]; exact hs) (fun h' ↦ absurd hL0 h') (fun _ ↦ rfl) hrsp1 hdf1
      hrbx1).mono fun s ⟨g1, g2, g3⟩ ↦ .inr ⟨g1, g2, d1, _, _, _, _, hk1, hs1, hz1, g3⟩
  · -- The steps loop and the parts.
    refine Eventually.bind (steps_loop hp hfix1 hres hcpy C.L 0 st1 (Nat.zero_add _) hL0 hat) fun st2 h2 ↦ ?_
    rcases h2 with hs2 | hd2
    · exact .done _ (.inl hs2)
    have pf1 : PFix (C.at d1) Sa := by
      have hF := h.fix.frame
      have fw : ∀ {o v : Nat}, o + 8 ≤ 2448 → WordAt C.d0 (C.R + BitVec.ofNat 64 o) 8 v →
          WordAt d1 (C.R + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
        word_at hs1 (fun i hi ↦ h.itOff.itNe _ (.inl (hF.win_stk ho (by decide) (inRange_add (by decide) hi)))) hw
      exact ⟨fw (by decide) h.pf.wL, fw (by decide) h.pf.wBase, fw (by decide) h.pf.wMask, h.pf.L55, h.pf.sa⟩
    refine Eventually.bind (parts_spec hp hdk hfix1 pf1 halloc hL0 hd2) fun st3 h3 ↦ ?_
    rcases h3 with hs3 | ⟨hdf3, σ, hh, pp, hfe⟩
    · exact .done _ (.inl hs3)
    unfold FillEnd at hfe
    obtain ⟨hpc3, hrsp3, hrbx3, hpm⟩ := hfe
    exact (call_step hp h hk1 hs1 hpc3 hpm.sm (fun _ ↦ hpm) (fun h' ↦ absurd h' (Nat.pos_iff_ne_zero.mp hL0)) hrsp3 hdf3
      hrbx3).mono fun s ⟨g1, g2, g3⟩ ↦ .inr ⟨g1, g2, d1, _, _, _, _, hk1, hs1, hz1, g3⟩

end

end

end ProverX64V3Clmul.Pool.FinishCall
