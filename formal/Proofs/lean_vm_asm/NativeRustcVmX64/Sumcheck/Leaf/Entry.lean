module

public import NativeRustcVmX64.Sumcheck.Leaf.Tail

/-! # The hash prologue, zero state, and choice of whole-block path -/

namespace NativeRustcVmX64.Sumcheck.Leaf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model LeanVM.Semantics
open NativeRustcVm.Keccak (wordBlocks)
open NativeRustcVmX64.Sumcheck.RowsLeaf (ult_ofNat beq_ofNat toBitVec_toUInt64)

@[expose] public section

/-- The state after reading the row's dimensions, before computing the row's bounds. -/
structure Dimensions (rows : RowsW) (m0 d : MachineData) : Prop where
  cm : Cm m0 8 d
  ln : LanesAt d.dmem (fb m0) (Keccak.lane (wordBlocks (wv rows (kk m0)) 0))
  nb : NativeRustcVm.WordAt d.dmem (off (fb m0) 16) (nbk rows).toUInt64
  rbp : reg d .rbp = reg m0 .rcx
  r12 : reg d .r12 = reg m0 .rdi
  r13 : reg d .r13 = BitVec.ofNat 64 (kk m0)
  r14 : reg d .r14 = BitVec.ofNat 64 (8 * wid rows)
  r15 : reg d .r15 = BitVec.ofNat 64 (wid rows)
  rbx : reg d .rbx = BitVec.ofNat 64 rows.zeros
  rsi : reg d .rsi = BitVec.ofNat 64 rows.bytes.length
  rcx : reg d .rcx = BitVec.ofNat 64 rows.row

end

public section

variable {a : NativeRustcVm.Region} {rows : RowsW} {m0 : MachineData} {P : BitVec 64}

section
variable [Labels]

/-- The four words used by the hash are mapped in the row descriptor. -/
theorem Geo.rowsWF (g : Geo a rows m0 P) {d : MachineData} {ret : BitVec 64} (h : Cm m0 8 d) :
    (frameEnv m0 d 336 [(reg m0 .rcx, 48)] (fun _ ↦ 0) ret).WF := by
  have hm : NativeRustcVm.Mapped m0.dmem (reg m0 .rcx) 48 := by
    -- Only these words are read, but the descriptor's symbolic region is the whole structure.
    exact g.mRows
  exact frame_wf ⟨Mapped.keeps (frame_mapped g.stk (by native_decide)) h.fr.kept, g.fnw⟩
    (fun x hx ↦ by rw [List.mem_singleton] at hx; subst x; exact ⟨Mapped.keeps hm h.fr.kept, g.nwR⟩)
    (List.pairwise_pair.mpr (apart_frame g.apR g.stk.1 (by native_decide)).symm)

/-- A load from the descriptor sees its entry value. -/
theorem Geo.rowsLoad (g : Geo a rows m0 P) {d : MachineData} (h : Cm m0 8 d) {o : Nat}
    {u : UInt64} (ho : o + 8 ≤ 48) (hw : NativeRustcVm.WordAt m0.dmem (off (reg m0 .rcx) o) u) :
    (frameEnv m0 d 336 [(reg m0 .rcx, 48)]).load 1 o 8 = u.toBitVec := by
  apply load_ofMachine rfl
  refine bytesAt_congr hw fun i hi ↦ ?_
  rw [off_add]
  exact h.so _ (g.notStk g.nwR g.apR (by have := length_wordBytes u; omega))

end

private theorem lanes_zero {d : Mem 64} {w : Nat → UInt64}
    (h : NativeRustcVm.BytesAt d (off (fb m0) 88) (List.replicate 200 0)) :
    LanesAt d (fb m0) (Keccak.lane (wordBlocks w 0)) := by
  intro i hi
  have hz : Keccak.lane (wordBlocks w 0) i = 0 := by
    simp [wordBlocks, Keccak.lane, Array.getD_eq_getD_getElem?, hi]
  rw [hz, show 88 + 8 * i = 88 + (8 * i) by rfl, ← off_off]
  have hs := h.slice (8 * i) 8
  change NativeRustcVm.BytesAt d (off (off (fb m0) 88) (8 * i))
    (LeanVM.Protocol.KeccakHash.wordBytes 0)
  simpa only [List.drop_replicate, List.take_replicate,
    min_eq_left (show 8 ≤ 200 - 8 * i by omega),
    show LeanVM.Protocol.KeccakHash.wordBytes 0 = List.replicate 8 0 from rfl] using hs

private theorem rowsS_some : ∀ r ∈ allRegs, (rowsS.reg r).isSome := by native_decide

variable [Host] {c0 : Nat}

/-- The prologue zeros all 25 lanes, then reads the width and row dimensions. -/
theorem dimensions (hp : Placed code c0) (g : Geo a rows m0 P)
    (hms : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost) :
    Eventually (step1 Host.exe) (fun st ↦
      st.pc = Host.addrOf (c0 + if nbk rows = 0 then b2Offset else b4Offset) ∧
      Dimensions rows m0 st.data) ⟨m0, Labels.label entryLabel⟩ := by
  let ret := (Host.addrOf (c0 + b0Offset + b0.length)).toBitVec
  let env := frameEnv m0 m0 336 [(gotAddr "memset", 8)] (fun _ ↦ 0) ret
  have hg := g.got.1 "memset" (by simp)
  have hwf : env.WF := frame_wf ⟨frame_mapped g.stk (by native_decide), g.fnw⟩
    (fun x hx ↦ by rw [List.mem_singleton] at hx; subst x; exact ⟨g.got.mapped (by simp), hg.2.1⟩)
    (List.pairwise_pair.mpr (apart_frame hg.2.2.1 g.stk.1 (by native_decide)).symm)
  have hm : Match env entryS m0 := by
    apply Match.withKnownBytes
    · exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial
        ⟨by simp [Sym.eval, Env.base, gotAddr], trivial⟩
    · intro i hi
      simpa [env, Sym.eval, Env.base, frameEnv] using
        g.got.byte (by simp : "memset" ∈ ["memcpy", "memset"]) hi
  refine exec_at (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwf (fun _ _ ↦ rfl)
    (hp.label entry_at) hm fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hpro, -, hdi, hdx, hsi, hbp, h12, h13, h14, h15, hmem⟩ := ok_b0
  have hf1 := Frame.of_prologue Frame.entry hwf hm1 hpro slots_le slots_cs
  have hc1 : Cm m0 0 st1.data := ⟨hf1, fun q hq ↦
    sameOutside_low hwf hm1 (r := 0) rfl (hi := 336) (by omega)
      (fun w hw ↦ by
        have hr := (hmem w hw).1
        exact ⟨hr, belowRet_spec (F := 336) (by
          simpa only [ProOk, Bool.and_eq_true] using
            (show belowRet 336 (after b0 entryS) = true from
              (by simp only [ProOk, Bool.and_eq_true] at hpro; exact hpro.1.1.2))) w hw hr⟩)
      q (fun h ↦ hq (g.stk_in h))⟩
  have hrdi : reg st1.data .rdi = off (fb m0) 88 := (hm1.regs .rdi _ hdi).trans (eval_ptr0 88)
  have hrdx : (reg st1.data .rdx).toNat = 200 := by
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx]; rfl
  have hrsi : reg st1.data .rsi = 0#64 := hm1.regs .rsi _ hsi
  have hsp : rspOf st1.data = fb m0 := by rw [hf1.sp, off_zero]
  have hpre : MemsetPre st1.data := by
    unfold MemsetPre
    rw [hrdi, hrdx, hsp]
    refine ⟨stackOk_callee g.stk hf1.kept hsp (by native_decide),
      mapped_off (Mapped.keeps (frame_mapped g.stk (by native_decide)) hf1.kept) (by omega), g.lanes_nw, ?_⟩
    have := g.off_toNat (j := 88) (by native_decide)
    unfold Apart; omega
  refine call_then hpc1 hms hpre fun st2 hpc2 hsp2 ⟨_, hz, hso, hsv⟩ ↦ ?_
  rw [hrdi, hrdx, hrsi] at hz
  rw [hrdi, hrdx] at hso
  have hf2 := Frame.call_slots hf1 hsv hsp2 hso
    (fun p hp i hi ↦ notLanes (Or.inr (by have := slots_ge p hp; omega))
      (by have := slots_le p hp; omega)) (fun j hj ↦ notLanes (Or.inr (by omega)) (by omega))
  have hc2 : Cm m0 8 st2.data := ⟨hf2, fun q hq ↦
    (hso q (fun h ↦ hq (stk_lanes g h))).trans (hc1.so q hq)⟩
  have hrbp : reg st2.data .rbp = reg m0 .rcx := (hsv.1 .rbp rfl).trans (hm1.regs .rbp _ hbp)
  have hr14 : reg st2.data .r14 = BitVec.ofNat 64 (8 * wid rows) := by
    rw [show reg st2.data .r14 = reg st1.data .r14 from hsv.1 .r14 rfl,
      show reg st1.data .r14 = reg m0 .rdx from hm1.regs .r14 _ h14, ← g.rdx]
    simp
  have hwf2 := g.rowsWF (ret := 0) hc2
  have hm2 : Match (frameEnv m0 st2.data 336 [(reg m0 .rcx, 48)]) rowsS st2.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf2.rsp_eval, known_ptr rfl hrbp, trivial⟩ trivial trivial trivial
  have hpc2' : st2.pc = Host.addrOf (c0 + b1Offset) := by
    rw [hpc2, ← b0_next]; rfl
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hwf2 nofun hpc2' hm2
    fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hmid, hmem3, hk, hbx, hcx, hsi3⟩ := ok_b1
  have hr3 := keepR hm2 hm3 hk rowsS_some
  have hf3 := Frame.of_block hf2 hwf2 hm3 hmid slots_le
  have hso3 := sameOutside_low hwf2 hm3 (r := 0) rfl (hi := 24) (by omega)
    (by rw [hmem3]; native_decide)
  have hc3 : Cm m0 8 st3.data := ⟨hf3, fun q hq ↦
    (hso3 q (fun h ↦ hq (g.stk_in (inRange_mono h (by omega))))).trans (hc2.so q hq)⟩
  have hb : nbk rows = 0 ↔ 8 * wid rows ≤ 135 := by simp only [nbk]; omega
  have hW := g.hW
  have htest := pcc hpc3 (b := decide (nbk rows ≠ 0)) (by
    show ((!(CmpOp.apply .ult .W64 (reg st2.data .r14) (BitVec.ofNat 64 135))) &&
      (!(CmpOp.apply .eq .W64 (reg st2.data .r14) (BitVec.ofNat 64 135)))) = _
    rw [hr14, ult_ofNat (by omega) (by omega), beq_ofNat (by omega) (by omega)]
    by_cases hlt : 8 * wid rows < 135 <;> by_cases he : 8 * wid rows = 135 <;> simp [hlt, he, hb] <;> omega)
  refine .done _ ⟨?_, hc3, ?_, ?_, (hr3 .rbp rfl).trans hrbp, ?_, ?_,
    (hr3 .r14 rfl).trans hr14, ?_, ?_, ?_, ?_⟩
  · by_cases h : nbk rows = 0
    · simp [h] at htest ⊢
      exact next_pc b1_next htest
    · simp [h] at htest ⊢
      exact htest.trans (hp.label label_2_at)
  · refine lanes_keep (fun j hj hj' ↦ hso3 _ ?_) (lanes_zero hz)
    rw [show stackBelow m0 336 = off (fb m0) 0 from (off_zero _).symm]
    rw [inRange_off_iff (by omega) (by native_decide)]; omega
  · have hw := wordAt_write hm3 (r := 0) (o := 16) rfl (by native_decide) (v := nbP)
      (by rw [hmem3]; native_decide)
    have hv : nbP.eval (frameEnv m0 st2.data 336 [(reg m0 .rcx, 48)]) = BitVec.ofNat 64 (nbk rows) := by
      show nbF (reg st2.data .r14) = _
      rw [hr14, nb_val _ (by omega)]
    rwa [hv, ← toBitVec_toUInt64, UInt64.ofBitVec_toBitVec] at hw
  · exact (hr3 .r12 rfl).trans ((hsv.1 .r12 rfl).trans (hm1.regs .r12 _ h12))
  · rw [hr3 .r13 rfl, show reg st2.data .r13 = reg st1.data .r13 from hsv.1 .r13 rfl,
      show reg st1.data .r13 = reg m0 .r8 from hm1.regs .r13 _ h13]
    simp [kk]
  · rw [hr3 .r15 rfl, show reg st2.data .r15 = reg st1.data .r15 from hsv.1 .r15 rfl,
      show reg st1.data .r15 = reg m0 .rsi from hm1.regs .r15 _ h15, ← g.rsi]
    simp
  · exact (hm3.regs .rbx _ hbx).trans (g.rowsLoad hc2 (by native_decide) g.w40)
  · exact (hm3.regs .rsi _ hsi3).trans (g.rowsLoad hc2 (by native_decide) g.w8)
  · exact (hm3.regs .rcx _ hcx).trans (g.rowsLoad hc2 (by native_decide) g.w32)

end

end NativeRustcVmX64.Sumcheck.Leaf
