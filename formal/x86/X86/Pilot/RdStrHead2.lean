module

public import X86.Pilot.RdStrHead

/-!
# `bytes::Reader::string`: the head's leaves without a call

`retCap0`: a byte at least `0x80` with no block, `None`'s return. `toSt`: an ASCII byte and room, the store.
-/

namespace X86.Pilot.RdStr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.RdStrWalks X86.Code.F.String_078c388f

@[expose] public section

theorem u8_lt {b : UInt8} : b < 128 ↔ b.toNat < 128 := by
  rw [UInt8.lt_iff_toNat_lt]
  rfl

/-- Not `okM`: a byte at least `0x80`. -/
theorem not_okM {m : MachineData} {i : Nat} (hi : i < nOf m) (hb : 128 ≤ (byteAt m i).toNat) : ¬okM m :=
  fun h => by have := u8_lt.mp (h.2 _ (byte_mem hi)); omega

variable [AllocModel]

/-- The registry through writes within `out`. -/
theorem live_out {m : MachineData} (hpre : Pre m) {d d' : DataMem} {n : Nat} (hn : n ≤ 24)
    (hf : SameOutside d d' (InRange (outOf m) n)) : ∀ q, live d' q = live d q :=
  MallocKit.live_eq hf fun _ hi hq =>
    not_inRange_of_apart (hpre.oG.mono hn (Nat.le_refl _)).symm base_nw (hpre.oN.mono hn) hi hq

/-- `self`'s words through writes within `out`. -/
theorem self_out {m : MachineData} (hpre : Pre m) {d d' : DataMem} {n : Nat} (hn : n ≤ 24)
    (hf : SameOutside d d' (InRange (outOf m) n)) {o : Nat} (ho : o + 8 ≤ 16) :
    word d' (selfOf m + BitVec.ofNat 64 o) = word d (selfOf m + BitVec.ofNat 64 o) :=
  hf.word fun j hj hq => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hq
    exact not_inRange_of_apart (hpre.so.mono (Nat.le_refl _) hn) hpre.sN (hpre.oN.mono hn) (by omega) hq

/-- **`None`'s postcondition** after `i` bytes, `out`'s capacity word written `-1`, the vector's block (if any) freed
or none (`hlv`), every byte outside `out`, the registry, the stack and the block as `SM`'s memory. -/
theorem postNone {m : MachineData} {i : Nat} {d : DataMem} {m' : MachineData} (hM : SM m i d)
    (hle : nOf m ≤ lnOf m) (hok : ¬okM m) (ho : word m'.dmem (outOf m) = BitVec.allOnes 64)
    (hs0 : word m'.dmem (selfOf m) = word d (selfOf m))
    (hs8 : word m'.dmem (selfOf m + BitVec.ofNat 64 8) = word d (selfOf m + BitVec.ofNat 64 8))
    (hlv : ∀ q, ((capAt d (hv m) ≠ 0 → q ≠ ptrAt d (hv m)) ∧ live m'.dmem q = live d q) ∨
      (live m'.dmem q = none ∧ m.dmem.get? q = none))
    {Y : BitVec 64 → Prop} (hY : ∀ q, Y q → InRange (outOf m) 24 q ∨ InRange base size q ∨
      InRange (W m) (stack + 280) q ∨ m.dmem.get? q = none)
    (hf : SameOutside d m'.dmem Y) (hcs : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r)
    (hk : Kept m.dmem m'.dmem) (hdf : m'.df = m.df) : Post m m' := by
  refine ⟨fun _ => ⟨hs0.trans hM.s0, hs8.trans hM.s8⟩, fun h => absurd h (by omega), fun h => absurd h hok,
    fun _ => ⟨ho, fun q => ?_⟩, (hM.fr.trans hf).mono fun q hq => ?_, hcs, hk, hdf⟩
  · rcases hlv q with h | h
    · rw [h.2]
      rcases hM.vr.lv q (fun h0 => absurd rfl h0) h.1 with h' | ⟨h1, h2 | h2⟩
      · exact .inl h'
      · exact .inr ⟨h1, h2⟩
      · exact absurd h2 not_in0
    · exact .inr h
  · rcases hq with (hq | hq | hq | hq) | hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr hq)))
    · rcases hY q hq with hq | hq | hq | hq
      · exact .inl hq
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr (.inl hq)))
      · exact .inr (.inr (.inr (.inr hq)))

variable [XHostV]

/-- **No block, a byte at least `0x80`**: `None`'s return. -/
theorem retCap0 {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {st st' : MachineState} (hH : H k m i st)
    (hm' : Match (EH k m st.data i) wH.S0 st'.data)
    (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 80 8).eval (EH k m st.data i)))
    (hc0 : capAt st.data.dmem (hv m) = 0) (hb : 128 ≤ (byteAt m i).toNat) : Ret m st' := by
  obtain ⟨hwf, -⟩ := EH_ok hpre hH
  have hM := hH.lp.mem
  obtain ⟨hBm, -⟩ := B_ok hpre hM.kept
  ok_split wH_ok with h0o h0pop h0sp h0ww h0rg h1o h1pop h1sp h1di h1ww h1rg h2di h2si h2dx h2cx h2r8 h2sp h2bp
    h2kp h2ret h2ww h2rg h3kp h3bp h3r15 h3sp h3mem
  have hf : SameOutside st.data.dmem st'.data.dmem (InRange (outOf m) 8) := by
    have h := hm'.sameOutside_range hwf h0ww (r := 2) (sz := 24) (lo := 0) (hi := 8) rfl (hpre.oN.mono (by decide))
      (by decide)
    simp only [add_ofNat_zero, Nat.sub_zero] at h
    exact h
  have ho : word st'.data.dmem (outOf m) = BitVec.allOnes 64 := by
    rw [← add_ofNat_zero (outOf m), hm'.word hwf (r := 2) (sz := 24) (by rw [h0rg]; rfl) rfl (by decide), h0o]
    rfl
  have hlv := live_out hpre (by decide) hf
  obtain ⟨r1, r2, r3⟩ := retRegs (R := [(B m, 88), (p0Of m + BitVec.ofNat 64 i, 1), (outOf m, 24)]) rfl hBm
    hH.lp.words hm' h0sp h0pop hpc'
  have hs0 := self_out hpre (by decide) hf (o := 0) (by decide)
  rw [add_ofNat_zero] at hs0
  refine ⟨r1, r2, postNone hM hH.lp.le (not_okM hH.lp.lt hb) ho hs0 (self_out hpre (by decide) hf (by decide))
    (fun q => .inl ⟨fun h => absurd hc0 h, hlv q⟩) (fun q hq => .inl (hq.mono (by decide))) hf r3
    (hM.kept.trans (hm'.kept hwf)) (hm'.df.trans hH.lp.df)⟩

/-- **An ASCII byte, room**: the store. -/
theorem toSt {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {st st' : MachineState} (hH : H k m i st)
    (hm' : Match (EH k m st.data i) wH.S3 st'.data) (hpc' : st'.pc = Host.addrOf (k + 35))
    (hfull : i ≠ capAt st.data.dmem (hv m)) (hb : ¬128 ≤ (byteAt m i).toNat) : St k m i st' := by
  obtain ⟨hwf, -⟩ := EH_ok hpre hH
  have hM := hH.lp.mem
  ok_split wH_ok with h0o h0pop h0sp h0ww h0rg h1o h1pop h1sp h1di h1ww h1rg h2di h2si h2dx h2cx h2r8 h2sp h2bp
    h2kp h2ret h2ww h2rg h3kp h3bp h3r15 h3sp h3mem
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf h3mem
  have hle := hM.vr.vec.le
  rw [hM.len] at hle
  refine ⟨hpc', ⟨hH.lp.lt, hH.lp.le, (reg_of hm' h3sp).trans (eval_ptr rfl 8),
    (reg_of hm' h3r15).trans (eval_ptr rfl 8), (reg_all hm' h3kp (by simp)).trans hH.lp.rbx,
    (reg_all hm' h3kp (by simp)).trans hH.lp.r12, (reg_all hm' h3kp (by simp)).trans hH.lp.r13,
    (reg_all hm' h3kp (by simp)).trans hH.lp.r14, by rw [hd]; exact hH.lp.words, hm'.df.trans hH.lp.df,
    by rw [hd]; exact hM⟩, by rw [hd]; exact (reg_all hm' h3kp (by simp)).trans hH.rax,
    by rw [show reg st'.data .rbp = _ from reg_of hm' h3bp]; exact bS_low hpre hH, u8_lt.mpr (by omega),
    by rw [hd]; omega⟩

end

end X86.Pilot.RdStr
