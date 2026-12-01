module

public import X86.Pilot.SdDefs

/-!
# `statement_digest`: the calls to `hash_to_scalars` and `hash_from_state`

`htsStep`: from a call to `hash_to_scalars` with RSP at `Z + 8`, the output at `Z + o` in the frame below the pushes
and the digest at `h`, the 32 bytes copied, the writes the output and the red zone, the frame kept. `hfsStep`: from a
call to `hash_from_state` from the zero state into `Z + 72`, Keccak-256 of the data (`SdModel.final_eq_keccak256L`),
the writes the output and the callee's stack.
-/

namespace X86.Pilot.Sd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Model.Keccak
open X86.Pilot.HasherModel (keccak256L)
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

section
variable [AllocModel]

/-- A place in the frame as a number. -/
theorem zN {m : MachineData} (g : Geo m) {a : Nat} (ha : a < 288) :
    (Z m + BitVec.ofNat 64 a).toNat = (Z m).toNat + a :=
  toNat_add_ofNat _ _ (by omega_only [g.hZ, g.e0, g.h0, ha])

theorem zSub {m : MachineData} (g : Geo m) {a : Nat} (ha : a ≤ stack + 2144) :
    (Z m - BitVec.ofNat 64 a).toNat = (Z m).toNat - a := by
  have := g.hZ; have := g.h0
  exact toNat_below (by omega)

/-- A range of the stack data memory at a later point. -/
theorem kPart {m : MachineData} (g : Geo m) (hkM : Mapped m.dmem (K m) (stack + 2432)) {d : DataMem}
    (hk : Kept m.dmem d) {b : BitVec 64} {n : Nat} (h1 : (K m).toNat ≤ b.toNat)
    (h2 : b.toNat + n ≤ (K m).toNat + (stack + 2432)) : Mapped d b n ∧ NoWrap b n :=
  part_ok hkM (by unfold NoWrap; exact g.k0) hk h1 h2

omit [AllocModel] in
/-- The zero state's words. -/
theorem zeroW {d : DataMem} {a : BitVec 64} (h : BytesAt d a (List.replicate 200 0)) {j : Nat} (hj : j < 25) :
    word d (a + BitVec.ofNat 64 (8 * j)) = 0 := by
  have h' : BytesAt d (a + BitVec.ofNat 64 (8 * j)) (List.replicate 8 0) := fun i hi => by
    simp only [List.length_replicate] at hi
    rw [← add_ofNat_add]
    have := h (8 * j + i) (by simp only [List.length_replicate]; omega)
    simp only [List.getElem_replicate] at this ⊢
    exact this
  rw [ImageFacts.word_of_bytesAt h' (by simp)]
  rfl

variable [XHostV]

/-- **A call to `hash_to_scalars`** from the frame. -/
theorem htsStep {k i : Nat} {m : MachineData} (g : Geo m) (hkM : Mapped m.dmem (K m) (stack + 2432)) {env : Env}
    {st : MachineState} (hpc : Stop.Ok env k st (.call X86.Code.F.Merkle_hash_to_scalars_729d8cd6.sym i))
    (hts : Spec (Labels.label X86.Code.F.Merkle_hash_to_scalars_729d8cd6.sym) HashScalars.Pre HashScalars.Post)
    (hcf : CallFrame m (Z m) (ws m) st.data) (hsp : rspOf st.data = Z m + BitVec.ofNat 64 8) {o : Nat}
    (ho1 : 16 ≤ o) (ho2 : o + 32 ≤ 232) (hdi : st.data.regs.get64 .rdi = Z m + BitVec.ofNat 64 o) {h : BitVec 64}
    (hsi : st.data.regs.get64 .rsi = h) (hhM : Mapped st.data.dmem h 32) (hhN : NoWrap h 32)
    (hhA : Apart (Z m + BitVec.ofNat 64 o) 32 h 32) (hhZ : Apart h 32 (Z m - BitVec.ofNat 64 56) 72)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = Z m + BitVec.ofNat 64 16 →
      (∀ t < 4, word st'.data.dmem (Z m + BitVec.ofNat 64 (o + 8 * t)) =
        word st.data.dmem (h + BitVec.ofNat 64 (8 * t))) →
      SameOutside st.data.dmem st'.data.dmem
        (fun p => InRange (Z m + BitVec.ofNat 64 o) 32 p ∨ InRange (Z m - BitVec.ofNat 64 56) 64 p) →
      CallFrame m (Z m) (ws m) st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually stepX R st') : Eventually stepX R st := by
  have hZ := g.hZ; have hK := g.hK; have h0 := g.h0; have k0 := g.k0
  have zo := zN g (a := o) (by omega_only [ho2])
  have z56 := zSub g (a := 56) (by omega_only [])
  have z8 := zN g (a := 8) (by omega_only [])
  have hz : HashScalars.zoneOf st.data = Z m - BitVec.ofNat 64 56 := by
    unfold HashScalars.zoneOf
    rw [hsp]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by omega_only [z8, hZ, h0]), z8, z56]
    omega_only [hZ, h0]
  have hout : HashScalars.outOf st.data = Z m + BitVec.ofNat 64 o := hdi
  have hhash : HashScalars.hashOf st.data = h := hsi
  obtain ⟨oM, oN⟩ := kPart g hkM hcf.kept (b := Z m + BitVec.ofNat 64 o) (n := 32) (by omega_only [zo, hZ, hK, h0])
    (by omega_only [zo, hZ, hK, h0, k0, ho2])
  obtain ⟨zM, zNw⟩ := kPart g hkM hcf.kept (b := Z m - BitVec.ofNat 64 56) (n := 72)
    (by omega_only [z56, hZ, hK, h0])
    (by omega_only [z56, hZ, hK, h0, k0])
  have hpre : HashScalars.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hout]; exact oM
    · rw [hout]; exact oN
    · rw [hhash]; exact hhM
    · rw [hhash]; exact hhN
    · rw [hz]; exact zM
    · rw [hz]; exact zNw
    · rw [hsp, z8]; omega_only [hZ, h0]
    · rw [hout, hhash]; exact hhA
    · rw [hout, hz]; unfold Apart; omega_only [zo, z56, hZ, h0, ho1]
    · rw [hhash, hz]; exact hhZ
  refine CallFrame.step hcf hpc hts hpre
    (X := fun p => InRange (Z m + BitVec.ofNat 64 o) 32 p ∨ InRange (Z m - BitVec.ofNat 64 56) 64 p)
    (fun d' hq => ⟨by have := hq.2.1; rw [hout, hz] at this; exact this, hq.2.2⟩) (fun q hq j hj hx => ?_)
    fun st' hpc' hsp' hq hcf' hcs => cont st' hpc' (rsp_back (o := 8) hsp hsp') (fun t ht => ?_) ?_ hcf' hcs
  · have hq1 : 232 ≤ q.1 ∧ q.1 ≤ 280 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [← add_ofNat_add] at hx
    have e := zN g (a := q.1 + j) (by omega_only [hq1, hj])
    rcases hx with hx | hx
    · rw [inRange_iff (by omega_only [zo, hZ, h0, k0, hK, ho2]), e] at hx; omega_only [hx, hq1, ho2, zo]
    · rw [inRange_iff (by omega_only [z56, hZ, h0, k0, hK]), e, z56] at hx; omega_only [hx, hq1, hZ, h0]
  · have := hq.1 t ht
    rw [hout, hhash, ← add_ofNat_add] at this
    exact this
  · have := hq.2.1
    rw [hout, hz] at this
    exact this

/-- **A call to `hash_from_state`** from the zero state, into `Z + 72`. -/
theorem hfsStep {k i : Nat} {m : MachineData} (g : Geo m) (hkM : Mapped m.dmem (K m) (stack + 2432))
    (hal : (rspOf m).toNat % 16 = 8) {env : Env} {st : MachineState}
    (hpc : Stop.Ok env k st (.call X86.Code.F.Keccak256_hash_from_state_5df1209d.sym i))
    (hfs : Spec (Labels.label X86.Code.F.Keccak256_hash_from_state_5df1209d.sym) HashFromState.Pre HashFromState.Post)
    (hcf : CallFrame m (Z m) (ws m) st.data) (hsp : rspOf st.data = Z m + BitVec.ofNat 64 8)
    (hdf : st.data.df = false) (hdi : st.data.regs.get64 .rdi = Z m + BitVec.ofNat 64 72) {a : BitVec 64} {n : Nat}
    (hsi : st.data.regs.get64 .rsi = a) (hdx : (st.data.regs.get64 .rdx).toNat = n)
    (hcx : st.data.regs.get64 .rcx = tbl zL) (haM : Mapped st.data.dmem a n) (haLt : a.toNat + n < 2 ^ 64)
    (haK : Apart a n (Z m - BitVec.ofNat 64 824) 840) (hz0 : BytesAt st.data.dmem (tbl zL) (List.replicate 200 0))
    (hzN : NoWrap (tbl zL) 200) (hzK : Apart (tbl zL) 200 (Z m - BitVec.ofNat 64 824) 840)
    (hrc : BytesAt st.data.dmem (tbl rcL) rcBytes) (hrcN : NoWrap (tbl rcL) 192)
    (hrcK : Apart (tbl rcL) 192 (Z m - BitVec.ofNat 64 824) 840) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = Z m + BitVec.ofNat 64 16 →
      (∀ j < 4, word st'.data.dmem (Z m + BitVec.ofNat 64 (72 + 8 * j)) =
        (lane (keccak256L (bytesOf st.data.dmem a n)) j).toBitVec) →
      SameOutside st.data.dmem st'.data.dmem
        (fun p => InRange (Z m + BitVec.ofNat 64 72) 32 p ∨ InRange (Z m - BitVec.ofNat 64 824) 832 p) →
      CallFrame m (Z m) (ws m) st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually stepX R st') : Eventually stepX R st := by
  have hZ := g.hZ; have hK := g.hK; have h0 := g.h0; have k0 := g.k0
  have z72 := zN g (a := 72) (by omega_only [])
  have z8 := zN g (a := 8) (by omega_only [])
  have z824 := zSub g (a := 824) (by omega_only [])
  have hF : HashFromState.F st.data = Z m - BitVec.ofNat 64 824 := by
    unfold HashFromState.F
    rw [hsp]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by omega_only [z8, hZ, h0]), z8, z824]
    omega_only [hZ, h0]
  have hout : HashFromState.outOf st.data = Z m + BitVec.ofNat 64 72 := hdi
  have hdat : HashFromState.dataOf st.data = a := hsi
  have hlen : HashFromState.lenOf st.data = n := hdx
  have hst : HashFromState.stOf st.data = tbl zL := hcx
  obtain ⟨oM, oN⟩ := kPart g hkM hcf.kept (b := Z m + BitVec.ofNat 64 72) (n := 32)
    (by omega_only [z72, hZ, hK, h0])
    (by omega_only [z72, hZ, hK, h0, k0])
  obtain ⟨fM, fN⟩ := kPart g hkM hcf.kept (b := Z m - BitVec.ofNat 64 824) (n := 840)
    (by omega_only [z824, hZ, hK, h0]) (by omega_only [z824, hZ, hK, h0, k0])
  have hpre : HashFromState.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdat, hlen]; exact haM
    · rw [hdat, hlen]; unfold NoWrap; omega_only [haLt]
    · rw [hdat, hlen]; exact haLt
    · rw [hst]
      intro i hi
      have := hz0 i (by simp only [List.length_replicate]; exact hi)
      rw [this]
      rfl
    · rw [hst]; exact hzN
    · rw [hout]; exact oM
    · rw [hout]; exact oN
    · rw [hsp, z8]; omega_only [hZ, h0]
    · rw [hF]; exact fM
    · rw [hF]; exact fN
    · rw [hsp, z8]; omega_only [hZ, h0, hal]
    · exact hdf
    · rw [hdat, hlen, hF]; exact haK
    · rw [hst, hF]; exact hzK
    · rw [hout, hF]; unfold Apart; omega_only [z72, z824, hZ, h0]
    · exact hrc
    · exact hrcN
    · rw [hF]; exact hrcK
  have hfin : HashFromState.final st.data = keccak256L (bytesOf st.data.dmem a n) := by
    rw [SdModel.final_eq_keccak256L (fun j hj => by rw [hst]; exact zeroW hz0 hj) (by rw [hdat, hlen]; exact haM),
      hdat, hlen]
  refine CallFrame.step hcf hpc hfs hpre
    (X := fun p => InRange (Z m + BitVec.ofNat 64 72) 32 p ∨ InRange (Z m - BitVec.ofNat 64 824) 832 p)
    (fun d' hq => ⟨by have := hq.2.1; rw [hout, hF] at this; exact this, hq.2.2⟩) (fun q hq j hj hx => ?_)
    fun st' hpc' hsp' hq hcf' hcs => cont st' hpc' (rsp_back (o := 8) hsp hsp') (fun t ht => ?_) ?_ hcf' hcs
  · have hq1 : 232 ≤ q.1 ∧ q.1 ≤ 280 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [← add_ofNat_add] at hx
    have e := zN g (a := q.1 + j) (by omega_only [hq1, hj])
    rcases hx with hx | hx
    · rw [inRange_iff (by omega_only [z72, hZ, h0, k0, hK]), e] at hx; omega_only [hx, hq1, z72]
    · rw [inRange_iff (by omega_only [z824, hZ, h0, k0, hK]), e, z824] at hx; omega_only [hx, hq1, hZ, h0]
  · have := hq.1 t ht
    rw [hout, hfin, ← add_ofNat_add] at this
    exact this
  · have := hq.2.1
    rw [hout, hF] at this
    exact this

end

end

end X86.Pilot.Sd
