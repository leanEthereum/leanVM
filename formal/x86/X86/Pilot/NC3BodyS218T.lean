module

public import X86.Pilot.NC3BodyS218Out

/-!
# `New_call_3`'s pack turn: the cuts after it

From a leaf's `Out` and its registers: the next pack's head (218), the next run's (186), step's (152), row's (145), or
the first `map_sums` (298).
-/

namespace X86.Pilot.NC3BodyS218T

open X86.Sym X86.Pilot.NC3Model X86.Pilot.NC3BodyModel X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit2
open X86.Pilot.NC3BodyS218Kit X86.Pilot.NC3BodyS218Out

@[expose] public section

variable [AllocModel] [XHostV]

section
variable {k : Nat} {c : Cf} {m : MachineData} {i j : Nat} {d0 : DataMem} {sp bp : BitVec 64} {r z x q : Nat}
  {st st2 : MachineState}

theorem kz_of (hH : H218 k c m i j d0 sp bp r z x q st) (ho : Out c m i j d0 sp bp r z x q st st2) :
    Kz c m i j d0 sp bp r z st2 :=
  ⟨kr_of hH.kz.kr ho.bk (fun o h => ho.fwk o (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega))
      ho.acc, hH.kz.lr, hH.kz.lz, (ho.fwk 192 (by omega)).trans hH.kz.w192,
    (ho.fwk 200 (by omega)).trans hH.kz.w200, (ho.fwk 208 (by omega)).trans hH.kz.w208,
    fun c' hc => (ho.fwk (256 + 8 * c') (by omega)).trans (hH.kz.pos c' hc)⟩

theorem ext_of (hH : H218 k c m i j d0 sp bp r z x q st) (ho : Out c m i j d0 sp bp r z x q st st2) :
    ExtD m j r z st2.data.dmem 5 :=
  fun c' hc n hn l hl => (ho.fwk _ (by omega)).trans (hH.ext c' hc n hn l hl)

/-- **The next pack**. -/
theorem t218 (hH : H218 k c m i j d0 sp bp r z x q st) (ho : Out c m i j d0 sp bp r z x q st st2)
    (hpc : st2.pc = Host.addrOf (k + 218)) (hq : q + 1 < 32)
    (h8 : st2.data.regs.get64 .r8 = BitVec.ofNat 64 (q + 1))
    (h9 : st2.data.regs.get64 .r9 = BitVec.ofNat 64 (48 * (q + 1)))
    (hcx : st2.data.regs.get64 .rcx = st.data.regs.get64 .rcx)
    (hsi : st2.data.regs.get64 .rsi = st.data.regs.get64 .rsi)
    (hdi : st2.data.regs.get64 .rdi = st.data.regs.get64 .rdi)
    (hdx : st2.data.regs.get64 .rdx = st.data.regs.get64 .rdx)
    (hax : st2.data.regs.get64 .rax = st.data.regs.get64 .rax) :
    H218 k c m i j d0 sp bp r z x (q + 1) st2 :=
  ⟨hpc, kz_of hH ho, hH.lx, hq, h8, h9, hcx.trans hH.rcx, hsi.trans hH.rsi, hdi.trans hH.rdi, hdx.trans hH.rdx,
    hax.trans hH.rax, ho.vr, (ho.fwk 104 (by omega)).trans hH.w104, ext_of hH ho, ho.bits⟩

/-- **The next run**. -/
theorem t186 (hH : H218 k c m i j d0 sp bp r z x q st) (ho : Out c m i j d0 sp bp r z x q st st2)
    (hpc : st2.pc = Host.addrOf (k + 186)) (hq : q = 31) (hx : x + 1 < 5)
    (hdx : st2.data.regs.get64 .rdx = BitVec.ofNat 64 (x + 1)) :
    H186 k c m i j d0 sp bp r z (x + 1) st2 := by
  subst hq
  have hb := bitsT_next ho.bits
  rw [show 40 * r + 5 * z + x + 1 = 40 * r + 5 * z + (x + 1) by omega] at hb
  exact ⟨hpc, kz_of hH ho, hx, hdx, ho.vr, (ho.fwk 104 (by omega)).trans hH.w104, ext_of hH ho, hb⟩

/-- **The next step**. -/
theorem t152 (hH : H218 k c m i j d0 sp bp r z x q st) (ho : Out c m i j d0 sp bp r z x q st st2)
    (hpc : st2.pc = Host.addrOf (k + 152)) (hq : q = 31) (hx : x = 4) (hz : z + 1 < 8)
    (hax : st2.data.regs.get64 .rax = BitVec.ofNat 64 (jsN r (z + 1) 0))
    (h12 : st2.data.regs.get64 .r12 = F m + BitVec.ofNat 64 736) :
    H152 k c m i j d0 sp bp r (z + 1) st2 := by
  subst hq hx
  have hb := bitsT_next ho.bits
  rw [show 40 * r + 5 * z + 4 + 1 = 40 * r + 5 * (z + 1) by omega] at hb
  have hK := kz_of hH ho
  refine ⟨hpc, hK.kr, hK.lr, hz, hax, h12, ?_, hK.w192, hK.w200, hb⟩
  rw [ho.fwk 104 (by omega), hH.w104, show 7 - z = 8 - (z + 1) by omega]

/-- **The next row**. -/
theorem t145 (hH : H218 k c m i j d0 sp bp r z x q st) (ho : Out c m i j d0 sp bp r z x q st st2)
    (hpc : st2.pc = Host.addrOf (k + 145)) (hq : q = 31) (hx : x = 4) (hz : z = 7) (hr : r + 1 < 5)
    (hcx : st2.data.regs.get64 .rcx = BitVec.ofNat 64 (r + 1))
    (hax : st2.data.regs.get64 .rax = BitVec.ofNat 64 (320 * (r + 1)))
    (h12 : st2.data.regs.get64 .r12 = F m + BitVec.ofNat 64 736) :
    H145 k c m i j d0 sp bp (r + 1) st2 := by
  subst hq hx hz
  have hb := bitsT_next ho.bits
  rw [show 40 * r + 5 * 7 + 4 + 1 = 40 * (r + 1) by omega] at hb
  exact ⟨hpc, (kz_of hH ho).kr, hr, hcx, hax, h12, hb⟩

/-- **The first `map_sums`**. -/
theorem t298 (hH : H218 k c m i j d0 sp bp r z x q st) (ho : Out c m i j d0 sp bp r z x q st st2)
    (hpc : st2.pc = Host.addrOf (k + 298)) (hq : q = 31) (hx : x = 4) (hz : z = 7) (hr : r = 4)
    (hcx : st2.data.regs.get64 .rcx = BitVec.ofNat 64 38400) (hdx : st2.data.regs.get64 .rdx = bp)
    (h12 : st2.data.regs.get64 .r12 = BitVec.ofNat 64 0) :
    H298 k c m i j d0 sp bp 0 st2 := by
  subst hq hx hz hr
  have hb := bitsT_next ho.bits
  refine ⟨hpc, (kz_of hH ho).kr.kt, ho.acc, by decide, hcx, ?_, h12, hb, fun e he => absurd he (by omega)⟩
  rw [hdx, Nat.mul_zero, BitVec.add_zero]

end

end

end X86.Pilot.NC3BodyS218T
