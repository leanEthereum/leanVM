module

public import Bridge.NativeRustcX64.Code.Common.Memcpy.Names
public import Bridge.NativeRustcX64.Code.Common.Memset.Names

public import NativeRustcX64.Hasher.HashInv

/-!
# `keccak256::hash` (x86-64): the block

From the entry (`block_spec`): the prologue (`b0`) pushes the callee-saved registers and zeroes
the state's last 8 lanes (`Pro`), `memset` zeroes the block past the input's length and `b1`'s
`memcpy` copies the input over its start (`Stage`). Then (`final_spec`) `b2a` XORs `PAD_FIRST`
after the input, `b2b` XORs `PAD_LAST` into the block's last byte and copies its lanes into the
state (`b2b_byte`: the zero state XOR the final block) and calls `keccak_f`.
-/

namespace NativeRustcX64.Hasher.Hash

open NativeRustc NativeRustc.Keccak NativeRustcX64.Sym NativeRustcX64.Common.Hash
open NativeRustcX64.Hasher.Finalize (after after_eq getD_finalBlock byteOf_xorW8
  byteOf_ofNat_lt byteOf_ofNat_ofBytes)

@[expose] public section

/-- The block holds the input then zeros, `PAD_FIRST` after the input if `pad`; the state's last
8 lanes are zero. -/
structure Stage (m0 m : MachineData) (pad : Bool) : Prop where
  block : ∀ i < 136, frByte m0 m (8 + i) =
    (if i < nOf m0 then (input m0).getD i 0 else 0) ^^^ (if pad ∧ i = nOf m0 then 1 else 0)
  zero : ∀ j < 64, frByte m0 m (280 + j) = 0

end

public section

theorem length_input (m0 : MachineData) : (input m0).length = nOf m0 := length_bytesOf ..

theorem rdx_eq (m0 : MachineData) : reg m0 .rdx = BitVec.ofNat 64 (nOf m0) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (BitVec.isLt (reg m0 .rdx))).symm

/-- The writes `[padW]` give byte `j` of the frame. -/
theorem findWrite_padW (j : Nat) : findWrite 0 j [padW] =
    if j = 143 then some (padW.v, 0) else none := by
  by_cases h : j = 143
  · subst h; rfl
  · simp only [findWrite, padW, h, ↓reduceIte]
    rw [ite_neg' (by omega)]

/-- A write's footprint in the frame, as numbers. -/
theorem written_frame [Labels] {m0 : MachineData} {env : Env} {S : SState} {p : BitVec 64}
    {lo hi : Nat} (h0 : env.regions[0]? = some (frAt m0, 376))
    (hS : ∀ w ∈ S.mem, w.r = 0 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi) (hw : Written env S p) :
    (frAt m0).toNat + lo ≤ p.toNat ∧ p.toNat < (frAt m0).toNat + hi := by
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hw
  obtain ⟨hr0, hl, hh⟩ := hS w hw
  rw [hr0, h0] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  omega

section
variable [Labels]

/-- **A byte of the state after `b2b`**, from the frame's bytes before it. -/
theorem b2b_byte {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WF)
    {fr : BitVec 64} (hr : env.regions[0]? = some (fr, 376)) (hS : S.mem = finMem) {j : Nat}
    (hj : j < 200) :
    (m.dmem.get? (fr + BitVec.ofNat 64 (144 + j))).getD 0 =
      if j < 136 then (env.mem0.get? (fr + BitVec.ofNat 64 (8 + j))).getD 0 ^^^
        (if j = 135 then 0x80 else 0)
      else (env.mem0.get? (fr + BitVec.ofNat 64 (144 + j))).getD 0 := by
  have hb : env.base 0 = fr := Env.base_eq hr
  rw [hm.mem 0 fr 376 hr (144 + j) (by omega), hS]
  unfold memByte
  rw [findWrite_finMem j hj]
  by_cases h1 : j < 128
  · rw [ite_pos' h1, ite_pos' (by omega)]
    simp only [Option.getD_some, laneW, Sym.eval]
    rw [byteOf_load (by omega) (by omega), hb, show 8 + 8 * (j / 8) + j % 8 = 8 + j by omega,
      ite_neg' (by omega), UInt8.xor_zero]
  · rw [ite_neg' h1]
    by_cases h2 : j < 136
    · rw [ite_pos' h2, ite_pos' h2]
      simp only [Option.getD_some, lane16]
      rw [eval_assemble hb, byteOf_ofNat_ofBytes _ (by simp)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range
        (show j - 128 < 8 by omega), Option.map_some, Option.getD_some]
      have hmb := memByte_eq (ws := [padW]) hwf hr (j := 136 + (j - 128)) (by omega)
      unfold memByte at hmb
      rw [findWrite_padW] at hmb
      by_cases h3 : j = 135
      · subst h3
        rw [ite_pos' rfl] at hmb
        simp only [Option.some.injEq] at hmb
        rw [← hmb, ite_pos' rfl]
        simp only [padW, Sym.eval]
        rw [byteOf_xorW8, byteOf_load (by omega) (by omega), hb]
        rfl
      · rw [ite_neg' (by omega)] at hmb
        rw [ite_neg' h3, UInt8.xor_zero, show 136 + (j - 128) = 8 + j by omega] at *
        have : (env.mem0.get? (fr + BitVec.ofNat 64 (8 + j))).isSome :=
          hwf.mapped 0 fr 376 hr (8 + j) (by omega)
        revert hmb this
        cases env.mem0.get? (fr + BitVec.ofNat 64 (8 + j)) <;> simp
        exact fun h => h.symm
    · rw [ite_neg' h2, ite_neg' h2]

end

variable [Host] {k : Nat}

/-- **The prologue and the copies**: the block holds the input then zeros. -/
theorem block_spec (hp : Placed code k)
    (hmemcpy : Spec (Labels.label NativeRustcX64.Common.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmemset : Spec (Labels.label NativeRustcX64.Common.Memset.entryLabel) MemsetPre MemsetPost)
    {m0 : MachineData} (hpre : HashPre m0) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + b2Offset) ∧ ∃ m1, Pro m0 m1 ∧ Fr m0 m1 st.data ∧
        Stage m0 st.data false)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have g := geo_of hpre
  have hs := g.s
  have hs8 := g.s8
  have hf := frAt_toNat g
  have hn := g.n
  have hd := g.d
  have hFo : ∀ o, o < 376 → (frAt m0 + BitVec.ofNat 64 o).toNat = (frAt m0).toNat + o :=
    fun o ho => frAt_add g ho
  have hmapF := mapped_frame hpre
  -- The prologue.
  let env0 := Env.ofMachine m0 [(frAt m0, 376), (gotAddr "memset", 8)] (fun _ => 0)
    (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  have hwf0 : env0.WF := wf_got hpre (fun _ h => h) (by simp)
  have hbF0 : env0.base 0 = frAt m0 := rfl
  have hm0 : Match env0 entryS m0 :=
    (match_ofMachine (m := m0) (regions := [(frAt m0, 376), (gotAddr "memset", 8)])
      (vars := fun _ => 0) (ret := (Host.addrOf (k + b0Offset + b0.length)).toBitVec)
      (sregions := [376, 8]) (known := [(.rsp, .ptr 0 368)]) (labels := []) (bounds := [])
      (aliases := [(.gotSlot "memset", 1, 0)]) ⟨rfl, rfl, trivial⟩
      ⟨by
        simp only [Sym.eval]
        show spAt m0 = spAt m0 - 368#64 + 368#64
        exact (BitVec.sub_add_cancel _ _).symm, trivial⟩ trivial trivial
      ⟨(BitVec.add_zero _).symm, trivial⟩).withKnownBytes fun i hi => by
        simpa [env0, Env.base, Sym.eval] using (got_of hpre).byte (l := "memset") (by simp) hi
  refine exec_then (hb0 hp) run_b0 hwf0 (fun _ _ => rfl) hm0 fun st1 hm1 hpc1 => ?_
  rw [← after_eq run_b0] at hm1
  have h01 : SameOutside m0.dmem st1.data.dmem (InRange (frAt m0) 368) := fun p hp =>
    hm1.get?_mem0 hwf0 fun hw => hp ((inRange_iff (by omega)).mpr
      (written_frame (lo := 0) (hi := 368) rfl (fun w hw => by
        obtain ⟨h1, h2⟩ := b0_mem w hw; exact ⟨h1, Nat.zero_le _, by omega⟩) hw))
  have hzero1 : ∀ j < 64, frByte m0 st1.data (280 + j) = 0 := fun j hj => by
    unfold frByte
    rw [hm1.mem 0 (frAt m0) 376 rfl (280 + j) (by omega)]
    unfold memByte
    rw [b0_zero j hj]
    simp [Sym.eval, byteOf]
  have hpro : Pro m0 st1.data := ⟨h01, fun p hpm => hm1.bytesAt_write (r := 0) (o := p.1) (n := 8)
    (sz := 376) rfl (by
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with h | h | h <;> rw [h] <;> native_decide) (b0_slots p hpm), hzero1⟩
  have hk1 := hm1.kept hwf0
  have hX : ∀ r v, (after b0 entryS).reg r = some v → reg st1.data r = v.eval env0 :=
    fun r v h => hm1.regs r v h
  have hrdi1 : reg st1.data .rdi = frAt m0 + BitVec.ofNat 64 (8 + nOf m0) := by
    rw [hX .rdi _ (by rw [after_eq run_b0]; rfl)]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hbF0]
    rw [show env0.regs .rdx = reg m0 .rdx from rfl, rdx_eq,
      show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrdx1 : (reg st1.data .rdx).toNat = 136 - nOf m0 := by
    rw [hX .rdx _ (by rw [after_eq run_b0]; rfl)]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show (BitVec.ofNat 64 136 - reg m0 .rdx).toNat = _
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    show (2 ^ 64 - nOf m0 + 136 % 2 ^ 64) % 2 ^ 64 = _
    omega
  have hrsi1 : reg st1.data .rsi = 0#64 := by
    rw [hX .rsi _ (by rw [after_eq run_b0]; rfl)]; rfl
  have hrsp1 : st1.data.regs.get64 .rsp = frAt m0 := by
    show reg st1.data .rsp = _
    rw [hX .rsp _ (by rw [after_eq run_b0]; rfl)]; simp only [Sym.eval, hbF0]; simp
  have hrbx1 : st1.data.regs.get64 .rbx = oAt m0 := hX .rbx (.reg .rdi) (by rw [after_eq run_b0]; rfl)
  have hr141 : st1.data.regs.get64 .r14 = reg m0 .rdx := hX .r14 (.reg .rdx) (by rw [after_eq run_b0]; rfl)
  have hr151 : st1.data.regs.get64 .r15 = dAt m0 := hX .r15 (.reg .rsi) (by rw [after_eq run_b0]; rfl)
  have hP : (frAt m0 + BitVec.ofNat 64 (8 + nOf m0)).toNat = (frAt m0).toNat + 8 + nOf m0 := by
    rw [hFo _ (by omega)]; omega
  -- `memset`: the block past the input zeroed.
  refine call_then hpc1 hmemset ?pre1 fun st2 hpc2 hrsp2 hpost2 => ?_
  case pre1 =>
    refine ⟨⟨Nat.zero_le _, by rw [rspOf, hrsp1]; omega, fun i hi => ?_⟩, fun i hi => ?_, ?_, ?_⟩
    · rw [rspOf, hrsp1, BitVec.sub_zero]; exact hk1 _ (hmapF i (by omega))
    · rw [hrdi1, add_ofNat_add]; rw [hrdx1] at hi; exact hk1 _ (hmapF _ (by omega))
    · show (reg st1.data .rdi).toNat + (reg st1.data .rdx).toNat ≤ _
      rw [hrdi1, hrdx1, hP]; omega
    · show (reg st1.data .rdi).toNat + (reg st1.data .rdx).toNat ≤ (rspOf st1.data).toNat ∨
        (rspOf st1.data).toNat + 8 ≤ (reg st1.data .rdi).toNat
      rw [rspOf, hrsp1, hrdi1, hrdx1, hP]; omega
  obtain ⟨-, hbytes2, hsame2, hsaved2⟩ := hpost2
  rw [hrdi1, hrsi1, hrdx1] at hbytes2
  rw [hrdi1, hrdx1] at hsame2
  have hin2 : ∀ p, InRange (frAt m0 + BitVec.ofNat 64 (8 + nOf m0)) (136 - nOf m0) p →
      (frAt m0).toNat + 8 + nOf m0 ≤ p.toNat ∧ p.toNat < (frAt m0).toNat + 144 := fun p h => by
    rw [inRange_iff (by rw [hP]; omega), hP] at h
    omega
  have hfr2 : Fr m0 st1.data st2.data := by
    refine ⟨?_, ?_, ?_, fun r hr => ?_, fun p hp => ?_, fun p hp => hsaved2.2 p (hk1 p hp)⟩
    · show rspOf st2.data = _
      rw [hrsp2, rspOf, hrsp1]
    · show st2.data.regs.get64 .rbx = _
      rw [hsaved2.1 .rbx rfl, hrbx1]
    · show st2.data.regs.get64 .r14 = _
      rw [hsaved2.1 .r14 rfl, hr141]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      show st2.data.regs.get64 r = _
      rw [hsaved2.1 r (by rcases hr with rfl | rfl | rfl <;> rfl)]
      exact hX r (.reg r) (by rw [after_eq run_b0]; rcases hr with rfl | rfl | rfl <;> rfl)
    · exact hsame2 p fun h => hp (chg_lo g (o := 8) (n := 136) (by native_decide) (by
        have := hin2 p h; omega))
  -- `b1`: `memcpy` of the input.
  obtain ⟨d2, pc2⟩ := st2
  have hpc2' : pc2 = Host.addrOf (k + b1Offset) := by
    rw [show pc2 = _ from hpc2, Nat.add_assoc, b0_next]
  subst hpc2'
  have hb2 : BytesAt d2.dmem (frAt m0 + BitVec.ofNat 64 (8 + nOf m0))
      (List.replicate (136 - nOf m0) (UInt8.ofNat (0#64).toNat)) := hbytes2
  have hs2 : SameOutside st1.data.dmem d2.dmem
      (InRange (frAt m0 + BitVec.ofNat 64 (8 + nOf m0)) (136 - nOf m0)) := hsame2
  let env2 := Env.ofMachine d2 [(frAt m0, 376), (gotAddr "memcpy", 8)] (fun _ => 0)
    (Host.addrOf (k + b1Offset + b1.length)).toBitVec
  have hwf2 : env2.WF := wf_got hpre hfr2.kept (by simp)
  have hbF2 : env2.base 0 = frAt m0 := rfl
  have hm2 : Match env2 cpyS d2 :=
    (match_ofMachine (m := d2) (regions := [(frAt m0, 376), (gotAddr "memcpy", 8)])
      (vars := fun _ => 0) (ret := (Host.addrOf (k + b1Offset + b1.length)).toBitVec)
      (sregions := [376, 8]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := [(.gotSlot "memcpy", 1, 0)]) ⟨rfl, rfl, trivial⟩
      ⟨by simp only [Sym.eval]; exact hfr2.rsp, trivial⟩ trivial trivial
      ⟨(BitVec.add_zero _).symm, trivial⟩).withKnownBytes fun i hi => by
        simp only [Nat.zero_add]
        change d2.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) = _
        rw [got_same hpre hfr2.same hpro (l := "memcpy") (by simp) hi]
        exact (got_of hpre).byte (l := "memcpy") (by simp) hi
  refine exec_then (hb1 hp) run_b1 hwf2 (fun _ _ => rfl) hm2 fun st3 hm3 hpc3 => ?_
  rw [← after_eq run_b1] at hm3
  have hwr3 : ∀ p, Written env2 (after b1 cpyS) p →
      (frAt m0).toNat ≤ p.toNat ∧ p.toNat < (frAt m0).toNat + 8 := fun p hw => by
    have := written_frame (lo := 0) (hi := 8) rfl (fun w hw => by
      rw [b1_mem] at hw; simp only [List.mem_singleton] at hw; subst hw; native_decide) hw
    omega
  have hmem3 : ∀ i, 8 ≤ i → i < 376 → st3.data.dmem.get? (frAt m0 + BitVec.ofNat 64 i) =
      d2.dmem.get? (frAt m0 + BitVec.ofNat 64 i) := fun i h1 h2 =>
    hm3.get?_mem0 hwf2 fun hw => by have := hwr3 _ hw; rw [hFo _ h2] at this; omega
  have hrsp3 : st3.data.regs.get64 .rsp = frAt m0 := by
    rw [hm3.regs .rsp _ (by rw [after_eq run_b1]; rfl)]; simp only [Sym.eval, hbF2]; simp
  have hrdi3 : reg st3.data .rdi = frAt m0 + BitVec.ofNat 64 8 := by
    unfold reg; rw [hm3.regs .rdi _ (by rw [after_eq run_b1]; rfl)]; simp only [Sym.eval, hbF2]; rfl
  have hrsi3 : reg st3.data .rsi = dAt m0 := by
    unfold reg; rw [hm3.regs .rsi _ (by rw [after_eq run_b1]; rfl)]
    show d2.regs.get64 .r15 = _
    rw [hsaved2.1 .r15 rfl, hr151]
  have hrdx3 : (reg st3.data .rdx).toNat = nOf m0 := by
    unfold reg; rw [hm3.regs .rdx _ (by rw [after_eq run_b1]; rfl)]
    show (reg d2 .r14).toNat = _
    rw [hfr2.r14]; rfl
  have hF8 : (frAt m0 + BitVec.ofNat 64 8).toNat = (frAt m0).toNat + 8 := hFo _ (by omega)
  refine call_then hpc3 hmemcpy ?pre3 fun st4 hpc4 hrsp4 hpost4 => ?_
  case pre3 =>
    refine ⟨⟨Nat.zero_le _, by rw [rspOf, hrsp3]; omega, fun i hi => ?_⟩, fun i hi => ?_,
      fun i hi => ?_, ?_, ?_, ?_, ?_⟩
    · rw [rspOf, hrsp3, BitVec.sub_zero]
      exact hm3.kept hwf2 _ (hfr2.kept _ (hmapF i (by omega)))
    · rw [hrdi3, add_ofNat_add]; rw [hrdx3] at hi
      exact hm3.kept hwf2 _ (hfr2.kept _ (hmapF _ (by omega)))
    · rw [hrsi3]; rw [hrdx3] at hi
      exact hm3.kept hwf2 _ (hfr2.kept _ (hpre.2.2.2.1 i hi))
    · show (reg st3.data .rdi).toNat + (reg st3.data .rdx).toNat ≤ _
      rw [hrdi3, hrdx3, hF8]; omega
    · show (reg st3.data .rsi).toNat + (reg st3.data .rdx).toNat ≤ _
      rw [hrsi3, hrdx3]; exact hd
    · show (reg st3.data .rdi).toNat + (reg st3.data .rdx).toNat ≤ (reg st3.data .rsi).toNat ∨
        (reg st3.data .rsi).toNat + (reg st3.data .rdx).toNat ≤ (reg st3.data .rdi).toNat
      rw [hrdi3, hrsi3, hrdx3, hF8, hf]; have := g.ds; omega
    · show (reg st3.data .rdi).toNat + (reg st3.data .rdx).toNat ≤ (rspOf st3.data).toNat ∨
        (rspOf st3.data).toNat + 8 ≤ (reg st3.data .rdi).toNat
      rw [rspOf, hrsp3, hrdi3, hrdx3, hF8]; omega
  obtain ⟨-, hbytes4, hsame4, hsaved4⟩ := hpost4
  rw [hrdi3, hrsi3, hrdx3] at hbytes4
  rw [hrdi3, hrdx3] at hsame4
  have hsame3 : SameOutside st1.data.dmem st3.data.dmem (ChgF m0) := fun p hp => by
    rw [hm3.get?_mem0 hwf2 fun h => hp (chg_lo g (o := 0) (n := 8) (by native_decide) (by
      have := hwr3 p h; omega))]
    exact hfr2.same p hp
  rw [show bytesOf st3.data.dmem (dAt m0) (nOf m0) = input m0 from
    bytesOf_congr fun i hi => input_same g hsame3 hpro hi] at hbytes4
  have hout4 : ∀ i, 8 + nOf m0 ≤ i → i < 376 →
      st4.data.dmem.get? (frAt m0 + BitVec.ofNat 64 i) = d2.dmem.get? (frAt m0 + BitVec.ofNat 64 i) :=
    fun i hni hi => by
      rw [hsame4 _ fun h => by
          rcases Nat.eq_zero_or_pos (nOf m0) with h0 | h0
          · rw [h0] at h; exact absurd h (Nat.not_lt_zero _)
          rw [inRange_iff (by rw [hF8]; omega), hF8, hFo _ hi] at h
          omega]
      exact hmem3 i (by omega) hi
  refine Eventually.done _ ⟨by rw [hpc4, Nat.add_assoc, b1_next], st1.data, hpro, ?_, ?_, ?_⟩
  · exact hfr2.after_call hm3 hwf2 hbF2 (by rw [after_eq run_b1]; rfl)
      (fun r hr => by
        rw [after_eq run_b1]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)
      (fun p hw => chg_lo g (o := 0) (n := 8) (by native_decide) (by have := hwr3 p hw; omega))
      hrsp4 hsaved4 hsame4 (fun p h => chg_lo g (o := 8) (n := nOf m0) (by omega) (by
        rcases Nat.eq_zero_or_pos (nOf m0) with h0 | h0
        · rw [h0] at h; exact absurd h (Nat.not_lt_zero _)
        rw [inRange_iff (by rw [hF8]; omega), hF8] at h
        omega))
  · intro i hi
    simp only [Bool.false_eq_true, false_and, ↓reduceIte, UInt8.xor_zero]
    unfold frByte
    by_cases h1 : i < nOf m0
    · rw [ite_pos' h1, ← add_ofNat_add, hbytes4 i (by rw [length_input]; exact h1),
        Option.getD_some, getElem_eq_getD]
    · rw [ite_neg' h1, hout4 _ (by omega) (by omega),
        show 8 + i = 8 + nOf m0 + (i - nOf m0) by omega, ← add_ofNat_add,
        hb2 (i - nOf m0) (by rw [List.length_replicate]; omega), Option.getD_some,
        List.getElem_replicate]
      rfl
  · intro j hj
    unfold frByte
    rw [hout4 _ (by omega) (by omega), hs2 _ fun h => by
      have := hin2 _ h; rw [hFo _ (by omega)] at this; omega]
    exact hzero1 j hj

/-- **The final block absorbed**: `PAD_FIRST`, `PAD_LAST`, the lanes copied, `keccak_f`. -/
theorem final_spec (hp : Placed code k)
    (hkf : Spec (Labels.label NativeRustcX64.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {m0 m1 m : MachineData} (hpre : HashPre m0) (hpro : Pro m0 m1) (hfr : Fr m0 m1 m)
    (hst : Stage m0 m false) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + b3Offset) ∧ Fr m0 m1 st.data ∧
        stateIn m0 st.data = keccakF (xorBlock (List.replicate 200 0) (finalBlock (input m0))))
      ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  have g := geo_of hpre
  have hs := g.s
  have hs8 := g.s8
  have hf := frAt_toNat g
  have hn := g.n
  have hFo : ∀ o, o < 376 → (frAt m0 + BitVec.ofNat 64 o).toNat = (frAt m0).toNat + o :=
    fun o ho => frAt_add g ho
  have hmapF := mapped_frame hpre
  -- `b2a`: `PAD_FIRST`.
  have hpos : (frAt m0 + BitVec.ofNat 64 (8 + nOf m0)).toNat = (frAt m0).toNat + 8 + nOf m0 := by
    rw [hFo _ (by omega)]; omega
  have hwfa : (Env.ofMachine m [(frAt m0 + BitVec.ofNat 64 (8 + nOf m0), 1)]).WF :=
    Env.wf_of ⟨⟨fun i hi => by rw [add_ofNat_add]; exact hfr.kept _ (hmapF _ (by omega)),
      by show _ + 1 ≤ _; rw [hpos]; omega⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hba : (Env.ofMachine m [(frAt m0 + BitVec.ofNat 64 (8 + nOf m0), 1)]).base 0 =
      frAt m0 + BitVec.ofNat 64 (8 + nOf m0) := Env.base_ofMachine m _ _ _ rfl
  have hma : Match (Env.ofMachine m [(frAt m0 + BitVec.ofNat 64 (8 + nOf m0), 1)]) padS m :=
    match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨by
      simp only [padAddr, Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, hba]
      rw [show m.regs.get64 .rsp = _ from hfr.rsp, show m.regs.get64 .r14 = _ from hfr.r14,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc, rdx_eq,
        show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add], trivial⟩
  refine exec_then (hb2a hp) run_b2a hwfa (fun _ h => nomatch h) hma fun st1 hm1 hpc1 => ?_
  rw [← after_eq run_b2a] at hm1
  have hwra : ∀ p, Written (Env.ofMachine m [(frAt m0 + BitVec.ofNat 64 (8 + nOf m0), 1)])
      (after b2a padS) p → p = frAt m0 + BitVec.ofNat 64 (8 + nOf m0) := fun p hw => by
    have := written_lim (r := 0) (h := frAt m0 + BitVec.ofNat 64 (8 + nOf m0)) (sz := 1)
      rfl (lim := 1) (fun w hw => by
        rw [b2a_mem] at hw; simp only [List.mem_singleton] at hw; subst hw; native_decide) hw
    apply BitVec.eq_of_toNat_eq
    omega
  have hmem1 : ∀ p, ¬p = frAt m0 + BitVec.ofNat 64 (8 + nOf m0) →
      st1.data.dmem.get? p = m.dmem.get? p := fun p hp =>
    hm1.get?_mem0 hwfa fun hw => hp (hwra p hw)
  have hpad : st1.data.dmem.get? (frAt m0 + BitVec.ofNat 64 (8 + nOf m0)) =
      some ((m.dmem.get? (frAt m0 + BitVec.ofNat 64 (8 + nOf m0))).getD 0 ^^^ 1) := by
    have := hm1.mem 0 _ 1 rfl 0 (by omega)
    rw [BitVec.add_zero] at this
    rw [this, b2a_mem]
    simp only [memByte, findWrite, Nat.le_refl, Nat.zero_add, Nat.zero_lt_one, and_self,
      ↓reduceIte, Nat.sub_zero, Sym.eval]
    rw [byteOf_xorW8, byteOf_load (by omega) (by omega), hba, Env.ofMachine_mem0,
      Nat.add_zero, BitVec.add_zero, byteOf_ofNat_lt 1 (by omega)]
    rfl
  have hne : ∀ i, i < 376 → i ≠ 8 + nOf m0 →
      ¬frAt m0 + BitVec.ofNat 64 i = frAt m0 + BitVec.ofNat 64 (8 + nOf m0) := fun i hi h h' => by
    have := congrArg BitVec.toNat h'
    rw [hFo _ hi, hpos] at this
    omega
  have hfr1 : Fr m0 m1 st1.data := hfr.after_block hma hm1 hwfa
    (fun r hr => ⟨.reg r, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [after_eq run_b2a]
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩⟩)
    (fun p hw => by
      rw [hwra p hw]
      exact chg_lo g (o := 8 + nOf m0) (n := 1) (by omega) (by rw [hpos]; omega))
  have hblk : ∀ i < 136, frByte m0 st1.data (8 + i) =
      ((if i < nOf m0 then (input m0).getD i 0 else 0) ^^^ (if i = nOf m0 then 1 else 0)) :=
    fun i hi => by
      have := hst.block i hi
      simp only [Bool.false_eq_true, false_and, ↓reduceIte, UInt8.xor_zero] at this
      unfold frByte at this ⊢
      by_cases h : i = nOf m0
      · subst h
        rw [hpad, Option.getD_some, this, ite_pos' rfl]
      · rw [hmem1 _ (hne _ (by omega) (by omega)), this, ite_neg' h, UInt8.xor_zero]
  have hzero : ∀ j < 64, frByte m0 st1.data (280 + j) = 0 := fun j hj => by
    have := hst.zero j hj
    unfold frByte at this ⊢
    rw [hmem1 _ (hne _ (by omega) (by omega))]
    exact this
  -- `b2b` and `keccak_f`.
  obtain ⟨d1, pc1⟩ := st1
  have hpc1' : pc1 = Host.addrOf (k + (b2Offset + b2a.length)) := by
    rw [show pc1 = _ from hpc1, Nat.add_assoc]
  subst hpc1'
  let env2 := Env.ofMachine d1 [(frAt m0, 376)] (fun _ => 0)
    (Host.addrOf (k + (b2Offset + b2a.length) + b2b.length)).toBitVec
  have hwf2 : env2.WF :=
    Env.wf_of ⟨⟨fun i hi => hfr1.kept _ (hmapF i hi),
      by change (frAt m0).toNat + 376 ≤ 2 ^ 64; omega⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hbF2 : env2.base 0 = frAt m0 := rfl
  have hm2 := match_ofMachine (m := d1) (regions := [(frAt m0, 376)]) (vars := fun _ => 0)
    (ret := (Host.addrOf (k + (b2Offset + b2a.length) + b2b.length)).toBitVec) (sregions := [376])
    (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := []) (aliases := []) ⟨rfl, trivial⟩
    ⟨by simp only [Sym.eval]; exact hfr1.rsp, trivial⟩ trivial trivial trivial
  refine exec_then (hb2b hp) run_b2b hwf2 (fun _ _ => rfl) hm2 fun st2 hm2' hpc2 => ?_
  rw [← after_eq run_b2b] at hm2'
  have hxor : stateIn m0 st2.data =
      xorBlock (List.replicate 200 0) (finalBlock (input m0)) := by
    refine stateIn_eq (by simp [xorBlock, length_stateBytes]) fun j hj => ?_
    rw [getD_xorBlock _ _ hj]
    have := b2b_byte hm2' hwf2 rfl b2b_mem hj
    rw [show env2.mem0 = d1.dmem from rfl] at this
    unfold frByte
    rw [this]
    have h0 : (List.replicate 200 (0 : UInt8)).getD j 0 = 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_pos' hj]
      rfl
    rw [h0]
    by_cases h : j < 136
    · rw [ite_pos' h, ite_pos' h, getD_finalBlock (by rw [length_input]; omega) h, length_input]
      have hb := hblk j h
      unfold frByte at hb
      rw [hb, UInt8.zero_xor]
    · rw [ite_neg' h, ite_neg' h]
      have := hzero (j - 136) (by omega)
      unfold frByte at this
      rwa [show 280 + (j - 136) = 144 + j by omega] at this
  have hrsp2 : rspOf st2.data = frAt m0 := by
    show reg st2.data .rsp = _
    rw [show reg st2.data .rsp = _ from hm2'.regs .rsp _ (by rw [after_eq run_b2b]; rfl)]
    simp only [Sym.eval, hbF2]; simp
  have hrdi2 : reg st2.data .rdi = frAt m0 + BitVec.ofNat 64 144 := by
    rw [show reg st2.data .rdi = _ from hm2'.regs .rdi _ (by rw [after_eq run_b2b]; rfl)]
    simp only [Sym.eval, hbF2]; rfl
  have hwr2 : ∀ p, Written env2 (after b2b xorS) p → ChgF m0 p := fun p hw => by
    obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hw
    rw [b2b_mem] at hw
    obtain ⟨hr0, hoff⟩ := finMem_bounds w hw
    rw [hr0] at hb
    simp only [env2, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rcases hoff with hoff | hoff
    · exact chg_lo g (o := 0) (n := 8) (by native_decide) ⟨by omega, by omega⟩
    · exact chg_lo g (o := 143) (n := 137) (by native_decide) ⟨by omega, by omega⟩
  have hs2 : SameOutside m1.dmem st2.data.dmem (ChgF m0) := fun p hp => by
    rw [hm2'.get?_mem0 hwf2 fun h => hp (hwr2 p h)]
    exact hfr1.same p hp
  refine call_then hpc2 hkf (kf_pre hpre hrsp2 hrdi2
    (fun p h => hm2'.kept hwf2 p (hfr1.kept p h)) (rc_at hpre hpro hs2))
    fun st3 hpc3 hrsp3 hpost3 => ?_
  obtain ⟨hbytesK, hsameK, hsavedK⟩ := hpost3
  refine Eventually.done _ ⟨by rw [hpc3, Nat.add_assoc, b2_len], ?_, ?_⟩
  · exact hfr1.after_call hm2' hwf2 hbF2 (by rw [after_eq run_b2b]; rfl)
      (fun r hr => by
        rw [after_eq run_b2b]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)
      hwr2 hrsp3 hsavedK hsameK (kf_chg g hrsp2 hrdi2)
  · rw [stateIn_kf hrdi2 hbytesK, hxor]

end

end NativeRustcX64.Hasher.Hash
