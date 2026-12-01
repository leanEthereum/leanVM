module

public import X86.Pilot.NC35TurnBlkDefs
public import X86.Pilot.Memset
public import X86.Pilot.Memcpy

/-!
# `Terms::project`'s pool task (`New_call_35`): `sequences.block`'s kit for calls and rows

`memset` and `memcpy` into `words` (frame 1184) from a call at RSP `G - 8`: their preconditions (`ms_pre`, `mc_pre`)
and frames (`mem_sx`); a row's slice inside its vector (`row_in`) and its elements' addresses (`row_addr8`,
`row_addr16`).
-/

namespace X86.Pilot.NC35TurnBlkCall

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35Steps1
open X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnBlkDefs

@[expose] public section

/-! ## Rows -/

/-- A good row lies inside its vector. -/
theorem row_in {l n vl : BitVec 64} (hn : rowBad l n vl = false) : (l * n).toNat + n.toNat ≤ vl.toNat := by
  unfold rowBad at hn
  simp only [Bool.or_eq_false_iff, BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hn
  obtain ⟨h1, h2⟩ := hn
  have e : (l + 1) * n = l * n + n := by rw [BitVec.add_mul]; congr 1; exact BitVec.one_mul n
  rw [e, BitVec.toNat_add] at h1 h2
  have := (l * n).isLt
  have := n.isLt
  by_cases hc : (l * n).toNat + n.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hc] at h2; exact h2
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega

theorem row_addr8 {vb l n : BitVec 64} {j : Nat} :
    vb + l * n * 8 + BitVec.ofNat 64 (8 * j) = vb + BitVec.ofNat 64 (8 * ((l * n).toNat + j)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (8 : BitVec 64).toNat = 8 from rfl]
  omega

theorem row_addr16 {vb l n : BitVec 64} {j : Nat} :
    vb + (l * n) <<< 4 + BitVec.ofNat 64 (16 * j) = vb + BitVec.ofNat 64 (16 * ((l * n).toNat + j)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-! ## `memset` and `memcpy` into `words` -/

/-- `words`' word `x` as the call's destination's. -/
theorem fwd_w (m : MachineData) (d : DataMem) (x : Nat) :
    fwd m d (1184 + 8 * x) = word d (F m + BitVec.ofNat 64 1216 + BitVec.ofNat 64 (8 * x)) := by
  unfold fwd
  rw [add_off, show 1216 + 8 * x = (1184 + 8 * x) + 32 by omega, f_g]

section
variable [AllocModel]

/-- RSP at the call, the destination `words`, 512 bytes. -/
structure MemAt (m d : MachineData) : Prop where
  sp : rspOf d = F m + BitVec.ofNat 64 24
  di : d.regs.get64 .rdi = F m + BitVec.ofNat 64 1216
  dx : d.regs.get64 .rdx = BitVec.ofNat 64 512

theorem ms_pre {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) (h : MemAt m d)
    (hdf : d.df = false) : Memset.Pre d := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hSl := (SA m).isLt
  have hdst : Memset.dst d = F m + BitVec.ofNat 64 1216 := h.di
  have hlen : Memset.len d = 512 := by show (d.regs.get64 .rdx).toNat = _; rw [h.dx]; rfl
  have hzt : (Memset.zone d).toNat = (F m).toNat - 16 := by
    unfold Memset.zone
    rw [BitVec.toNat_sub, h.sp, f_add hpre (by decide), BitVec.toNat_ofNat]
    omega_only [f1, f2, hSl]
  have hDt : (F m + BitVec.ofNat 64 1216).toNat = (F m).toNat + 1216 := f_add hpre (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hdf⟩
  · rw [hdst, hlen]; exact mapped_sub hmF hnF (by rw [hDt]; omega_only []) (by rw [hDt]; omega_only [])
  · rw [hdst, hlen]; unfold NoWrap; rw [hDt]; omega_only [f2, hSl]
  · exact mapped_sub hpre.kMap hpre.kNw (by rw [hzt]; omega_only [f1]) (by rw [hzt]; omega_only [f1, f2, g0, g1])
      |>.of_kept hk
  · unfold NoWrap; rw [hzt]; omega_only [f1, f2, hSl]
  · rw [hdst, hlen]; unfold Apart; rw [hDt, hzt]; omega_only [f1]
  · rw [h.sp, f_add hpre (by decide)]; omega_only [f0, g2, g3]

theorem mc_pre {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) (h : MemAt m d)
    (hdf : d.df = false) {s : BitVec 64} (hsi : d.regs.get64 .rsi = s) (hsm : Mapped d.dmem s 512)
    (hsn : NoWrap s 512) (hsa : Apart s 512 (Z m) (stack + 8200)) : Memcpy.Pre d := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hP := ms_pre hpre hk h hdf
  have hzt : (Memset.zone d).toNat = (F m).toNat - 16 := by
    unfold Memset.zone
    rw [BitVec.toNat_sub, h.sp, f_add hpre (by decide), BitVec.toNat_ofNat]
    omega_only [f1, f2, (SA m).isLt]
  have hDt : (F m + BitVec.ofNat 64 1216).toNat = (F m).toNat + 1216 := f_add hpre (by decide)
  have hlen : Memcpy.len d = 512 := by show (d.regs.get64 .rdx).toNat = _; rw [h.dx]; rfl
  have hsrc : Memcpy.src d = s := hsi
  unfold Apart at hsa
  refine ⟨hP.dMap, hP.dNw, ?_, ?_, ?_, hP.zMap, hP.zNw, hP.dz, ?_, hP.al, hdf⟩
  · rw [hsrc, hlen]; exact hsm
  · rw [hsrc, hlen]; exact hsn
  · show Apart (Memset.dst d) (Memset.len d) _ _
    rw [hsrc, hlen, show Memset.dst d = F m + BitVec.ofNat 64 1216 from h.di,
      show Memset.len d = 512 from hlen]
    unfold Apart; rw [hDt]; omega_only [hsa, f1, f2, g0, g1]
  · rw [hsrc, hlen]
    show Apart s 512 (Memset.zone d) 48
    unfold Apart; rw [hzt]; omega_only [hsa, f1, f2, g0, g1]

/-- **`memset`'s and `memcpy`'s frame**: `words` and the red zone below the call's RSP. -/
theorem mem_sx {m : MachineData} (hpre : Pre m) {d : MachineData} (h : MemAt m d) :
    SX m [(1184, 1696)] (fun p => InRange (Memset.dst d) (Memset.len d) p ∨ InRange (Memset.zone d) 40 p) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hSl := (SA m).isLt
  have hzt : (Memset.zone d).toNat = (F m).toNat - 16 := by
    unfold Memset.zone
    rw [BitVec.toNat_sub, h.sp, f_add hpre (by decide), BitVec.toNat_ofNat]
    omega_only [f1, f2, hSl]
  have hDt : (F m + BitVec.ofNat 64 1216).toNat = (F m).toNat + 1216 := f_add hpre (by decide)
  have hlen : Memset.len d = 512 := by show (d.regs.get64 .rdx).toNat = _; rw [h.dx]; rfl
  intro q hq
  rcases hq with hq | hq
  · rw [show Memset.dst d = F m + BitVec.ofNat 64 1216 from h.di, hlen,
      inRange_iff (by omega_only [hDt, f2, hSl]), hDt] at hq
    exact ⟨⟨by omega_only [hq, f1], by omega_only [hq, f2]⟩,
      .inl ⟨(1184, 1696), .head _, by omega_only [hq, f0, g3], by omega_only [hq, f0, g3]⟩⟩
  · rw [inRange_iff (by omega_only [hzt, f1, f2, hSl]), hzt] at hq
    exact ⟨⟨by omega_only [hq, f1], by omega_only [hq, f2]⟩, .inr (.inl (by omega_only [hq, f0, g3]))⟩

end

section
variable [XHostV] [AllocModel]

/-- `h` below `2 ^ 57`. -/
theorem h57 {m : MachineData} (hP : BP m) {t h : Nat} {d0 : DataMem} {A : Alc} {st : MachineState}
    (hT : Tk m t h d0 A st) : h < 2 ^ 57 := by
  have := hP.nb57
  have := hT.hi
  have := Nat.min_le_right ((kOf m t + 1) * (perW m).toNat) (nbW m).toNat
  unfold bE at *
  omega

/-- **A read-only object's word** through a change of the stack. -/
theorem ro_keep {m : MachineData} (hpre : Pre m) (hP : BP m) {o : Ob} (ho : o.ok m) {d d' : DataMem}
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {lim : List (Nat × Nat)} (hX : SX m lim X) {j : Nat}
    (hj : j + 8 ≤ (oAt m o).2) :
    word d' ((oAt m o).1 + BitVec.ofNat 64 j) = word d ((oAt m o).1 + BitVec.ofNat 64 j) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨-, hn, hz, -, -⟩ := hP.ro o ho (by omega_only [hj])
  have hsp := hpre.sp
  unfold NoWrap at hn
  unfold Apart at hz
  refine hf.word fun i hi hx => ?_
  have := (hX _ hx).1
  rw [add_off, toNat_add_ofNat _ _ (by omega_only [hn, hj, hi])] at this
  omega_only [this, hz, hn, hj, hi, g0, g1, hsp, g5]

/-- **The block built** from `KB` and `words`. -/
theorem b234_of {k : Nat} {m : MachineData} {t h : Nat} {d0 : DataMem} {A : Alc} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 234)) (hK : KB m t h d0 A st)
    (hw : ∀ x < 64, fwd m st.data.dmem (1184 + 8 * x) = blk m t h x) : B234 k m t h d0 A st :=
  ⟨hpc, hK.tk, hK.w256, hK.w168, hw, hK.ps, hK.last⟩

end

end

end X86.Pilot.NC35TurnBlkCall
