module

public import NativeRustcProverX64.Transcript.Proof.NewInv

/-!
# `transcript_new` (x86-64): the state it builds

From the entry (`lanes_spec`): the prologue (`b0`) pushes the callee-saved registers, copies the
two digests into the frame and zeroes the tag of `ground` (`Pro`), `memset` zeroes the lanes past
the digests, `b1` copies the digests over the first 8 lanes (`seedBytes`) and calls `keccak_f`.
Then (`copy_spec`) `b2` zeroes the rate and `n_pending`, and `memcpy` copies the frame's state to
`fsAt m0`: a zero tag, 24 bytes the code never writes, the zeroed rate, the capacity, a zero
count.
-/

namespace NativeRustcProverX64.Transcript.New

open NativeRustc NativeRustc.Keccak NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Hasher
open NativeRustcX64.Hasher.Finalize (after after_eq)
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The lanes `transcript_new` permutes: the IV, the public input, then zeros. -/
def seedBytes (m0 : MachineData) : List UInt8 :=
  bytesOf m0.dmem (ivAt m0) 32 ++ bytesOf m0.dmem (piAt m0) 32 ++ List.replicate 136 0

end

public section

variable [Host] {k : Nat}

/-- **The prologue, the seed and its permutation**: the frame's lanes are `keccak_f` of the
digests. -/
theorem lanes_spec (hp : Placed code k)
    (hmemset : Spec (Kraken.Labels.label! NativeRustcX64.Common.Memset.entryLabel) MemsetPre MemsetPost)
    (hkf : Spec (Kraken.Labels.label! NativeRustcX64.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {m0 : MachineData} (hpre : NewPre m0) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = Host.addrOf (k + b2Offset) ∧ ∃ m1, Pro m0 m1 ∧ Fr m0 m1 st.data ∧
        lanesIn m0 st.data = keccakF (seedBytes m0))
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have g := geo_of hpre
  have hs := g.s
  have hs8 := g.s8
  have hf := frAt_toNat g
  have hFo : ∀ o, o < 344 → (frAt m0 + BitVec.ofNat 64 o).toNat = (frAt m0).toNat + o :=
    fun o ho ↦ frAt_add g ho
  have hmapF := mapped_frame hpre
  have hgot := got_geo hpre (l := "memset") (by simp)
  -- The prologue.
  let env0 : Env := { Env.ofMachine m0 [(frAt m0, 344), (ivAt m0, 32), (piAt m0, 32),
      (gotAddr "memset", 8)] (fun _ ↦ 0) (Host.addrOf (k + b0Offset + b0.length)).toBitVec with
      roRegions := [1, 2, 3] }
  have hwf0 : env0.WFRo := wfRo4 (m := m0) (vs := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b0Offset + b0.length)).toBitVec)
    ⟨hmapF, by show (frAt m0).toNat + 344 ≤ 2 ^ 64; omega⟩ ⟨hpre.2.2.2.2.1, g.i⟩
    ⟨hpre.2.2.2.2.2.2.1, g.p⟩ ⟨(got_of hpre).mapped (by simp), hgot.1⟩
    (by
      show (frAt m0).toNat + 344 ≤ (ivAt m0).toNat ∨ (ivAt m0).toNat + 32 ≤ (frAt m0).toNat
      have := g.is; omega)
    (by
      show (frAt m0).toNat + 344 ≤ (piAt m0).toNat ∨ (piAt m0).toNat + 32 ≤ (frAt m0).toNat
      have := g.ps; omega)
    (by
      show (frAt m0).toNat + 344 ≤ (gotAddr "memset").toNat ∨
        (gotAddr "memset").toNat + 8 ≤ (frAt m0).toNat
      omega)
  have hbF0 : env0.base 0 = frAt m0 := rfl
  have hm0 : Match env0 entryS m0 := by
    have h0 := match_ofMachine_ro (m := m0)
      (regions := [(frAt m0, 344), (ivAt m0, 32), (piAt m0, 32), (gotAddr "memset", 8)])
      (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b0Offset + b0.length)).toBitVec)
      (ro := [1, 2, 3]) (sregions := [344, 32, 32, 8])
      (known := [(.rsp, .ptr 0 336), (.rsi, .ptr 1 0), (.rdx, .ptr 2 0)]) (labels := [])
      (bounds := []) (aliases := [(.label "memset@GOTPCREL", 3, 0)]) ⟨rfl, rfl, rfl, rfl, trivial⟩
      ⟨(BitVec.sub_add_cancel (spAt m0) 336#64).symm, (BitVec.add_zero (ivAt m0)).symm,
        (BitVec.add_zero (piAt m0)).symm, trivial⟩ trivial trivial
      ⟨(BitVec.add_zero _).symm, trivial⟩
    refine h0.withKnownBytes (r := 3) (off := 0) (n := 8) (v := .label "memset") fun i hi ↦ ?_
    rw [show env0.mem0 = m0.dmem from rfl, show env0.base 3 = gotAddr "memset" from rfl,
      Nat.zero_add]
    exact (got_of hpre).byte (l := "memset") (by simp) hi
  refine exec_then_ro (hb0 hp) run_b0 hwf0 (fun _ _ ↦ rfl) hm0 fun st1 hm1 hpc1 ↦ ?_
  rw [← after_eq run_b0] at hm1
  have hb0r : env0.regions[0]? = some (frAt m0, 344) := rfl
  have h01 : SameOutside m0.dmem st1.data.dmem (InRange (frAt m0) 336) := fun p hp ↦
    hm1.get?_mem0_ro hwf0 fun hw ↦ hp ((inRange_iff (by omega)).mpr (by
      obtain ⟨w, hw, h1, h2⟩ := written_frame hb0r (fun w hw ↦ (b0_mem w hw).1) hw
      have := (b0_mem w hw).2
      omega))
  have hbyte1 : ∀ i < 344, st1.data.dmem.get? (frAt m0 + BitVec.ofNat 64 i) =
      memByte env0 (after b0 entryS).mem 0 (frAt m0) i := fun i hi ↦ hm1.mem 0 (frAt m0) 344 rfl i hi
  have hpro : Pro m0 st1.data := {
    same := h01
    slots := fun p hpm ↦ hm1.bytesAt_write (r := 0) (o := p.1) (n := 8) (sz := 344) rfl (by
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with h | h <;> rw [h] <;> decide) (b0_slots p hpm)
    iv := fun j hj ↦ by
      unfold frByte
      rw [hbyte1 _ (by omega)]
      unfold memByte
      rw [b0_iv j hj]
      simp only [Option.getD_some, Sym.eval]
      rw [byteOf_load (by omega) (by omega), show 8 * (j / 8) + j % 8 = j by omega]
      rfl
    input := fun j hj ↦ by
      unfold frByte
      rw [hbyte1 _ (by omega)]
      unfold memByte
      rw [b0_input j hj]
      simp only [Option.getD_some, Sym.eval]
      rw [byteOf_load (by omega) (by omega), show 8 * (j / 8) + j % 8 = j by omega]
      rfl
    tag := fun j hj ↦ by
      unfold frByte
      rw [hbyte1 _ (by omega)]
      unfold memByte
      rw [b0_tag j hj]
      simp [Sym.eval, byteOf] }
  have hk1 : Kept m0.dmem st1.data.dmem := hm1.kept_ro hwf0
  have hX : ∀ r v, (after b0 entryS).reg r = some v → reg st1.data r = v.eval env0 :=
    fun r v h ↦ hm1.regs r v h
  have hrsp1 : st1.data.regs.get64 .rsp = frAt m0 := by
    show reg st1.data .rsp = _
    rw [hX .rsp _ (by rw [after_eq run_b0]; rfl)]; simp only [Sym.eval, hbF0]; simp
  have hrdi1 : reg st1.data .rdi = frAt m0 + BitVec.ofNat 64 176 := by
    rw [hX .rdi _ (by rw [after_eq run_b0]; rfl)]; simp only [Sym.eval, hbF0]; rfl
  have hrdx1 : (reg st1.data .rdx).toNat = 144 := by
    rw [hX .rdx _ (by rw [after_eq run_b0]; rfl)]; rfl
  have hrsi1 : reg st1.data .rsi = 0#64 := by
    rw [hX .rsi _ (by rw [after_eq run_b0]; rfl)]; rfl
  have hrbx1 : st1.data.regs.get64 .rbx = fsAt m0 :=
    hX .rbx (.reg .rdi) (by rw [after_eq run_b0]; rfl)
  have hr141 : st1.data.regs.get64 .r14 = frAt m0 + BitVec.ofInt 64 112 :=
    hX .r14 (.ptr 0 112) (by rw [after_eq run_b0]; rfl)
  have hF176 : (frAt m0 + BitVec.ofNat 64 176).toNat = (frAt m0).toNat + 176 := hFo _ (by omega)
  -- `memset`: the lanes past the digests zeroed.
  refine call_then hpc1 hmemset ?pre1 fun st2 hpc2 hrsp2 hpost2 ↦ ?_
  case pre1 =>
    refine ⟨⟨Nat.zero_le _, by rw [rspOf, hrsp1]; omega, fun i hi ↦ ?_⟩, fun i hi ↦ ?_, ?_, ?_⟩
    · rw [rspOf, hrsp1, BitVec.sub_zero]; exact hk1 _ (hmapF i (by omega))
    · rw [hrdi1, add_ofNat_add]; rw [hrdx1] at hi; exact hk1 _ (hmapF _ (by omega))
    · show (reg st1.data .rdi).toNat + (reg st1.data .rdx).toNat ≤ _
      rw [hrdi1, hrdx1, hF176]; omega
    · show (reg st1.data .rdi).toNat + (reg st1.data .rdx).toNat ≤ (rspOf st1.data).toNat ∨
        (rspOf st1.data).toNat + 8 ≤ (reg st1.data .rdi).toNat
      rw [rspOf, hrsp1, hrdi1, hrdx1, hF176]; omega
  obtain ⟨-, hbytes2, hsame2, hsaved2⟩ := hpost2
  rw [hrdi1, hrsi1, hrdx1] at hbytes2
  rw [hrdi1, hrdx1] at hsame2
  have hin2 : ∀ p, InRange (frAt m0 + BitVec.ofNat 64 176) 144 p →
      (frAt m0).toNat + 176 ≤ p.toNat ∧ p.toNat < (frAt m0).toNat + 320 := fun p h ↦ by
    rw [inRange_iff (by rw [hF176]; omega), hF176] at h
    omega
  have hfr2 : Fr m0 st1.data st2.data := by
    refine ⟨?_, ?_, fun r hr ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ hsaved2.2 p (hk1 p hp)⟩
    · show rspOf st2.data = _
      rw [hrsp2, rspOf, hrsp1]
    · show st2.data.regs.get64 .rbx = _
      rw [hsaved2.1 .rbx rfl, hrbx1]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      show st2.data.regs.get64 r = _
      rw [hsaved2.1 r (by rcases hr with rfl | rfl | rfl | rfl <;> rfl)]
      exact hX r (.reg r) (by rw [after_eq run_b0]; rcases hr with rfl | rfl | rfl | rfl <;> rfl)
    · exact hsame2 p fun h ↦ hp (chg_lo g (o := 176) (n := 144) (by decide) (by
        have := hin2 p h; omega))
  -- `b1`: the digests over the first 8 lanes.
  obtain ⟨d2, pc2⟩ := st2
  have hpc2' : pc2 = Host.addrOf (k + b1Offset) := by
    rw [show pc2 = _ from hpc2, Nat.add_assoc, b0_next]
  subst hpc2'
  have hb2 : BytesAt d2.dmem (frAt m0 + BitVec.ofNat 64 176)
      (List.replicate 144 (UInt8.ofNat (0#64).toNat)) := hbytes2
  have hs2 : SameOutside st1.data.dmem d2.dmem (InRange (frAt m0 + BitVec.ofNat 64 176) 144) :=
    hsame2
  have hlow2 : ∀ i < 176, d2.dmem.get? (frAt m0 + BitVec.ofNat 64 i) =
      st1.data.dmem.get? (frAt m0 + BitVec.ofNat 64 i) := fun i hi ↦
    hs2 _ fun h ↦ by have := hin2 _ h; rw [hFo _ (by omega)] at this; omega
  let env2 := Env.ofMachine d2 [(frAt m0, 344)] (fun _ ↦ 0)
    (Host.addrOf (k + b1Offset + b1.length)).toBitVec
  have hwf2 : env2.WF := wf_frame hpre hfr2.kept
  have hbF2 : env2.base 0 = frAt m0 := rfl
  have hm2 : Match env2 seedS d2 :=
    match_ofMachine (m := d2) (regions := [(frAt m0, 344)]) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + b1Offset + b1.length)).toBitVec) (sregions := [344])
      (known := [(.rsp, .ptr 0 8), (.r14, .ptr 0 112)]) (labels := []) (bounds := [])
      (aliases := []) ⟨rfl, trivial⟩
      ⟨by simp only [Sym.eval]; exact hfr2.rsp, (hsaved2.1 .r14 rfl).trans hr141, trivial⟩
      trivial trivial trivial
  refine exec_then (hb1 hp) run_b1 hwf2 (fun _ _ ↦ rfl) hm2 fun st3 hm3 hpc3 ↦ ?_
  rw [← after_eq run_b1] at hm3
  have hwr3 : ∀ p, Written env2 (after b1 seedS) p → ChgF m0 p := fun p hw ↦ by
    obtain ⟨w, hw, h1, h2⟩ := written_frame (m0 := m0) rfl (fun w hw ↦ (b1_mem w hw).1) hw
    rcases (b1_mem w hw).2 with h | h
    · exact chg_lo g (o := 0) (n := 8) (by decide) ⟨by omega, by omega⟩
    · exact chg_lo g (o := 112) (n := 64) (by decide) ⟨by omega, by omega⟩
  have hs3 : SameOutside st1.data.dmem st3.data.dmem (ChgF m0) := fun p hp ↦ by
    rw [hm3.get?_mem0 hwf2 fun h ↦ hp (hwr3 p h)]
    exact hfr2.same p hp
  have hhi3 : ∀ i, 176 ≤ i → i < 344 → st3.data.dmem.get? (frAt m0 + BitVec.ofNat 64 i) =
      d2.dmem.get? (frAt m0 + BitVec.ofNat 64 i) := fun i h1 h2 ↦
    hm3.get?_mem0 hwf2 fun hw ↦ by
      obtain ⟨w, hw, h3, h4⟩ := written_frame (m0 := m0) rfl (fun w hw ↦ (b1_mem w hw).1) hw
      have := (b1_mem w hw).2
      rw [hFo _ h2] at h3 h4
      omega
  have hcopy : ∀ j < 64, frByte m0 st3.data (112 + j) = frByte m0 st1.data (16 + j) :=
    fun j hj ↦ by
      unfold frByte
      rw [hm3.mem 0 (frAt m0) 344 rfl (112 + j) (by omega)]
      unfold memByte
      rw [b1_lanes j hj]
      simp only [Option.getD_some, Sym.eval]
      rw [byteOf_load (by omega) (by omega), hbF2, Env.ofMachine_mem0,
        show 16 + 8 * (j / 8) + j % 8 = 16 + j by omega, hlow2 _ (by omega)]
  have hlanes3 : lanesIn m0 st3.data = seedBytes m0 := by
    rw [lanesIn, bytesOf_lanes, seedBytes]
    congr 1
    · congr 1
      · exact bytesOf_eq fun j hj ↦ by
          rw [add_ofNat_add]
          exact (hcopy j (by omega)).trans (hpro.iv j hj)
      · exact bytesOf_eq fun j hj ↦ by
          have h := hcopy (32 + j) (by omega)
          rw [show 112 + (32 + j) = 144 + j by omega, show 16 + (32 + j) = 48 + j by omega] at h
          rw [add_ofNat_add]
          exact h.trans (hpro.input j hj)
    · exact bytesOf_zero fun j hj ↦ by
        rw [add_ofNat_add, hhi3 _ (by omega) (by omega), ← add_ofNat_add,
          hb2 j (by rw [List.length_replicate]; omega), Option.getD_some, List.getElem_replicate]
        rfl
  have hrsp3 : rspOf st3.data = frAt m0 := by
    show reg st3.data .rsp = _
    rw [show reg st3.data .rsp = _ from hm3.regs .rsp _ (by rw [after_eq run_b1]; rfl)]
    simp only [Sym.eval, hbF2]; simp
  have hrdi3 : reg st3.data .rdi = frAt m0 + BitVec.ofNat 64 112 := by
    rw [show reg st3.data .rdi = _ from hm3.regs .rdi _ (by rw [after_eq run_b1]; rfl)]
    simp only [Sym.eval, hbF2]; rfl
  -- `keccak_f`.
  refine call_then hpc3 hkf (kf_pre hpre hrsp3 hrdi3
    (fun p h ↦ hm3.kept hwf2 p (hfr2.kept p h)) (rc_at hpre hpro hs3))
    fun st4 hpc4 hrsp4 hpost4 ↦ ?_
  obtain ⟨hbytesK, hsameK, hsavedK⟩ := hpost4
  refine Eventually.done _ ⟨by rw [hpc4, Nat.add_assoc, b1_next], st1.data, hpro, ?_, ?_⟩
  · exact hfr2.after_call hm3 hwf2 hbF2 (by rw [after_eq run_b1]; rfl)
      (fun r hr ↦ by
        rw [after_eq run_b1]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)
      hwr3 hrsp4 hsavedK hsameK (kf_chg g hrsp3 hrdi3)
  · rw [lanesIn_kf hrdi3 hbytesK, hlanes3]

/-- **The state copied out**: the rate and the count zeroed, `memcpy` to `fsAt m0`. -/
theorem copy_spec (hp : Placed code k)
    (hmemcpy : Spec (Kraken.Labels.label! NativeRustcX64.Common.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {m0 m1 m : MachineData} (hpre : NewPre m0) (hpro : Pro m0 m1) (hfr : Fr m0 m1 m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = Host.addrOf (k + b3Offset) ∧ Fr m0 m1 st.data ∧
        ∃ spare : List UInt8, spare.length = 24 ∧ bytesOf st.data.dmem (fsAt m0) 240 =
          wordBytes 0 ++ spare ++ (List.replicate 128 0 ++ (lanesIn m0 m).drop 128) ++
            wordBytes 0)
      ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  have g := geo_of hpre
  have hs := g.s
  have hs8 := g.s8
  have hf := frAt_toNat g
  have hFo : ∀ o, o < 344 → (frAt m0 + BitVec.ofNat 64 o).toNat = (frAt m0).toNat + o :=
    fun o ho ↦ frAt_add g ho
  have hmapF := mapped_frame hpre
  -- `b2`: the rate and `n_pending` zeroed.
  let env := Env.ofMachine m [(frAt m0, 344), (gotAddr "memcpy", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + b2Offset + b2.length)).toBitVec
  have hwf : env.WF := wf_got hpre hfr.kept (by simp)
  have hbF : env.base 0 = frAt m0 := rfl
  have hm : Match env zeroS m :=
    (match_ofMachine (m := m) (regions := [(frAt m0, 344), (gotAddr "memcpy", 8)])
      (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b2Offset + b2.length)).toBitVec)
      (sregions := [344, 8]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := [(.label "memcpy@GOTPCREL", 1, 0)]) ⟨rfl, rfl, trivial⟩
      ⟨by simp only [Sym.eval]; exact hfr.rsp, trivial⟩ trivial trivial
      ⟨(BitVec.add_zero _).symm, trivial⟩).withKnownBytes fun i hi ↦ by
        simp only [Nat.zero_add]
        change m.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) = _
        rw [got_same hpre hpro hfr.same (l := "memcpy") (by simp) hi]
        exact (got_of hpre).byte (l := "memcpy") (by simp) hi
  refine exec_then (hb2 hp) run_b2 hwf (fun _ _ ↦ rfl) hm fun st5 hm5 hpc5 ↦ ?_
  rw [← after_eq run_b2] at hm5
  have hbyte : ∀ i < 344, st5.data.dmem.get? (frAt m0 + BitVec.ofNat 64 i) =
      memByte env (after b2 zeroS).mem 0 (frAt m0) i := fun i hi ↦ hm5.mem 0 (frAt m0) 344 rfl i hi
  have hkeep : ∀ i < 344, 8 ≤ i → i < 112 ∨ 240 ≤ i ∧ i < 312 ∨ 320 ≤ i →
      st5.data.dmem.get? (frAt m0 + BitVec.ofNat 64 i) =
        m.dmem.get? (frAt m0 + BitVec.ofNat 64 i) := fun i hi h8 h ↦ by
    rw [hbyte i hi]
    unfold memByte
    rw [b2_none i hi h8 h]
    rfl
  have hwr : ∀ p, Written env (after b2 zeroS) p → ChgF m0 p := fun p hw ↦ by
    obtain ⟨w, hw, h1, h2⟩ := written_frame (m0 := m0) rfl (fun w hw ↦ (b2_mem w hw).1) hw
    rcases (b2_mem w hw).2 with h | h | h
    · exact chg_lo g (o := 0) (n := 8) (by decide) ⟨by omega, by omega⟩
    · exact chg_lo g (o := 112) (n := 128) (by decide) ⟨by omega, by omega⟩
    · exact chg_lo g (o := 312) (n := 8) (by decide) ⟨by omega, by omega⟩
  have hk5 : Kept m0.dmem st5.data.dmem := fun p h ↦ hm5.kept hwf p (hfr.kept p h)
  have hrsp5 : st5.data.regs.get64 .rsp = frAt m0 := by
    rw [hm5.regs .rsp _ (by rw [after_eq run_b2]; rfl)]; simp only [Sym.eval, hbF]; simp
  have hrdi5 : reg st5.data .rdi = fsAt m0 :=
    (hm5.regs .rdi (.reg .rbx) (by rw [after_eq run_b2]; rfl)).trans hfr.rbx
  have hrsi5 : reg st5.data .rsi = frAt m0 + BitVec.ofNat 64 80 := by
    rw [show reg st5.data .rsi = _ from hm5.regs .rsi _ (by rw [after_eq run_b2]; rfl)]
    simp only [Sym.eval, hbF]; rfl
  have hrdx5 : (reg st5.data .rdx).toNat = 240 := by
    rw [show reg st5.data .rdx = _ from hm5.regs .rdx _ (by rw [after_eq run_b2]; rfl)]; rfl
  have hF80 : (frAt m0 + BitVec.ofNat 64 80).toNat = (frAt m0).toNat + 80 := hFo _ (by omega)
  -- `memcpy`: the frame's state to `fs`.
  refine call_then hpc5 hmemcpy ?pre fun st6 hpc6 hrsp6 hpost6 ↦ ?_
  case pre =>
    refine ⟨⟨Nat.zero_le _, by rw [rspOf, hrsp5]; omega, fun i hi ↦ ?_⟩, fun i hi ↦ ?_,
      fun i hi ↦ ?_, ?_, ?_, ?_, ?_⟩
    · rw [rspOf, hrsp5, BitVec.sub_zero]
      exact hk5 _ (hmapF i (by omega))
    · rw [hrdi5]; rw [hrdx5] at hi
      exact hk5 _ (hpre.2.2.1 i hi)
    · rw [hrsi5, add_ofNat_add]; rw [hrdx5] at hi
      exact hk5 _ (hmapF _ (by omega))
    · show (reg st5.data .rdi).toNat + (reg st5.data .rdx).toNat ≤ _
      rw [hrdi5, hrdx5]; exact g.f
    · show (reg st5.data .rsi).toNat + (reg st5.data .rdx).toNat ≤ _
      rw [hrsi5, hrdx5, hF80]; omega
    · show (reg st5.data .rdi).toNat + (reg st5.data .rdx).toNat ≤ (reg st5.data .rsi).toNat ∨
        (reg st5.data .rsi).toNat + (reg st5.data .rdx).toNat ≤ (reg st5.data .rdi).toNat
      rw [hrdi5, hrsi5, hrdx5, hF80, hf]; have := g.fs; omega
    · show (reg st5.data .rdi).toNat + (reg st5.data .rdx).toNat ≤ (rspOf st5.data).toNat ∨
        (rspOf st5.data).toNat + 8 ≤ (reg st5.data .rdi).toNat
      rw [rspOf, hrsp5, hrdi5, hrdx5, hf]
      rcases g.fs with h | h
      · exact Or.inl (h.trans (Nat.sub_le_sub_left (by decide) _))
      · exact Or.inr (by omega)
  obtain ⟨-, hbytes6, hsame6, hsaved6⟩ := hpost6
  rw [hrdi5, hrsi5, hrdx5] at hbytes6
  rw [hrdi5, hrdx5] at hsame6
  refine Eventually.done _ ⟨by rw [hpc6, Nat.add_assoc, b2_next], ?_,
    bytesOf st5.data.dmem (frAt m0 + BitVec.ofNat 64 88) 24, length_bytesOf .., ?_⟩
  · exact hfr.after_call hm5 hwf hbF (by rw [after_eq run_b2]; rfl)
      (fun r hr ↦ by
        rw [after_eq run_b2]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)
      hwr hrsp6 hsaved6 hsame6 (fun p h ↦ Or.inr (Or.inr h))
  · have h6 := bytesOf_of_bytesAt hbytes6
    rw [length_bytesOf] at h6
    rw [h6, bytesOf_frameState]
    congr 1
    · congr 1
      · congr 1
        exact bytesOf_zero fun j hj ↦ by
          rw [add_ofNat_add, hkeep _ (by omega) (by omega) (by omega),
            hfr.frame g (by omega) (by omega)]
          exact hpro.tag j hj
      · congr 1
        · exact bytesOf_zero fun j hj ↦ by
            rw [add_ofNat_add, hbyte _ (by omega)]
            unfold memByte
            rw [b2_rate j hj]
            simp [Sym.eval, byteOf]
        · rw [lanesIn, drop_lanes]
          exact bytesOf_congr fun j hj ↦ by
            rw [add_ofNat_add, hkeep _ (by omega) (by omega) (by omega)]
    · exact bytesOf_zero fun j hj ↦ by
        rw [add_ofNat_add, hbyte _ (by omega)]
        unfold memByte
        rw [b2_count j hj]
        simp [Sym.eval, byteOf]

end

end NativeRustcProverX64.Transcript.New
