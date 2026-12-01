module

public import X86.Pilot.ExecLogAtDefs
public import X86.Pilot.GPowNoteGoi
public import X86.Cfg.Tac2

/-!
# `cpu::execute::log_at`: `log_below`'s precondition at its call

At the call RSP is the frame's base, so `log_below`'s window `WL` is the window `W 536`'s bottom; the steps before it
changed only the window below the return address, which misses the `GPow`, its blocks, its box and `inv`'s table.
-/

namespace X86.Pilot.ExecLogAt

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.GPowX X86.Pilot.ExtKit

@[expose] public section

section
variable [XHostV] [AllocModel]

theorem wl_eq {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = R 112 m) : LogBelow.WL d = W 536 m := by
  obtain ⟨hR, hW, -⟩ := geo hpre.sp hpre.wNw
  have sp := hpre.sp
  apply BitVec.eq_of_toNat_eq
  unfold LogBelow.WL
  rw [hsp, toNat_below (x := R 112 m) (c := stack + 424) (by rw [hR]; omega), hR, hW]
  omega

/-- **`log_below`'s precondition** at its call: RSP the frame's base, RDI the `GPow`, RDX `MAX_CELLS`, memory the
entry's outside the window below the return address. -/
theorem lbPre {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = R 112 m) (hdi : reg d .rdi = gOf m)
    (hdx : reg d .rdx = BitVec.ofNat 64 (2 ^ 28)) (hdf : d.df = m.df)
    (hf : SameOutside m.dmem d.dmem (InRange (W 536 m) (stack + 536))) (hk : Kept m.dmem d.dmem) :
    LogBelow.Pre d := by
  obtain ⟨hR, hW, ht⟩ := geo hpre.sp hpre.wNw
  have sp := hpre.sp
  have hWL := wl_eq hpre hsp
  have hself : selfOf d = gOf m := hdi
  have wn := hpre.wNw
  have hf' : SameOutside m.dmem d.dmem (InRange (W 536 m) (stack + 560)) :=
    hf.mono fun q h => Nat.lt_of_lt_of_le h (Nat.add_le_add_left (by decide) _)
  obtain ⟨gp1, eP, eC, -, -, -, eiP, -, ecP⟩ := GPowN.GPowOk.frame hpre.gp hpre.aw hpre.wNw hpre.wG hf' hk
  have hhw : ∀ o, o + 8 ≤ 96 → word d.dmem (gOf m + BitVec.ofNat 64 o) = word m.dmem (gOf m + BitVec.ofNat 64 o) :=
    fun o ho => hf'.word fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact not_inRange_of_apart (i := o + i) hpre.sW hpre.sNw hpre.wNw (by omega_only [hi, ho])
  have eN24 : mN d.dmem (gOf m + BitVec.ofNat 64 24) = mN m.dmem (gOf m + BitVec.ofNat 64 24) := by
    unfold mN; rw [← add_ofNat_add, hhw _ (by decide)]
  have eN56 : mN d.dmem (gOf m + BitVec.ofNat 64 56) = mN m.dmem (gOf m + BitVec.ofNat 64 56) := by
    unfold mN; rw [← add_ofNat_add, hhw _ (by decide)]
  have eL24 : mL d.dmem (gOf m + BitVec.ofNat 64 24) = mL m.dmem (gOf m + BitVec.ofNat 64 24) := by
    unfold mL; rw [← add_ofNat_add, hhw _ (by decide)]
  have eL56 : mL d.dmem (gOf m + BitVec.ofNat 64 56) = mL m.dmem (gOf m + BitVec.ofNat 64 56) := by
    unfold mL; rw [← add_ofNat_add, hhw _ (by decide)]
  have eB : Dlog.boxOf d.dmem (gOf m) = Dlog.boxOf m.dmem (gOf m) := hhw 88 (by decide)
  have hlv : ∀ q, live d.dmem q = live m.dmem q := live_eq hf' fun i hi hx =>
    not_inRange_of_apart hpre.wG.symm base_nw hpre.wNw hi hx
  have e1 : (W 536 m).toNat ≤ (W 536 m).toNat := Nat.le_refl _
  have e2 : (W 536 m).toNat + (stack + 432) ≤ (W 536 m).toNat + (stack + 560) := by omega_only []
  have sub : ∀ {a : BitVec 64} {n : Nat}, Apart a n (W 536 m) (stack + 560) → Apart a n (W 536 m) (stack + 432) :=
    fun h => ExecDlogAt.apart_in h e1 e2
  obtain ⟨hwm, hwn⟩ := part_ok hpre.wMap hpre.wNw hk e1 e2
  have aw := hpre.aw
  have a88 := hpre.a88
  refine ⟨?_, ?_, ?_, ?_, ?_, hdf.trans hpre.df, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.tNw,
    hpre.tG, ?_, ?_, ?_⟩
  · rw [hsp, hR]; omega_only [sp]
  · have al := hpre.al; rw [hsp, hR]; omega_only [al, sp]
  · rw [hWL]; exact hwm
  · rw [hWL]; exact hwn
  · rw [hWL]; exact (sub hpre.wG.symm).symm
  · rw [hself]; exact gp1
  · rw [hself, hWL]
    refine ⟨sub aw.hs, by rw [eP, eC]; exact sub aw.hp, fun hn => ?_, fun hn => ?_⟩
    · rw [eiP, eN24]; exact sub (aw.hi (by rwa [eN24] at hn))
    · rw [ecP, eN56]; exact sub (aw.hc (by rwa [eN56] at hn))
  · rw [hself]
    refine ⟨a88.hs, by rw [eP, eC]; exact a88.hp, fun hn => ?_, fun hn => ?_⟩
    · rw [eiP, eN24]; exact a88.hi (by rwa [eN24] at hn)
    · rw [ecP, eN56]; exact a88.hc (by rwa [eN56] at hn)
  · rw [hself]; exact hpre.sMap.of_kept hk
  · rw [hself]; exact hpre.sNw
  · rw [hself]; exact hpre.sG
  · rw [hself, hWL]; exact sub hpre.sW
  · show (reg d .rdx).toNat ≤ 2 ^ 30
    rw [hdx]
    decide
  · rw [hself, eL56]; exact hpre.cl
  · rw [hself, eL24]; exact hpre.il
  · rw [hself, eN56, eL56]; exact hpre.cH
  · rw [hself, eN24, eL24]; exact hpre.iH
  · intro i hi
    rw [hf _ fun h => ?_]
    · exact hpre.tAt i hi
    · have hi' : i < 128 := F64Inv.stepBytes_length ▸ hi
      clear hi
      have w4 : stack + 536 ≤ stack + 560 := by omega_only []
      exact not_inRange_of_apart (hpre.tW.mono (Nat.le_refl _) w4) hpre.tNw (hpre.wNw.mono w4) hi' h
  · rw [hWL]; exact sub hpre.tW
  · rw [hself]; exact hpre.tS
  · rw [hself, eB]
    intro hne
    have bl := hpre.box hne
    have bw := bl.w
    have w4 : stack + 536 ≤ stack + 560 := by omega_only []
    have wn' : NoWrap (W 536 m) (stack + 536) := hpre.wNw.mono w4
    obtain ⟨hb', hP, hN⟩ := bl.ok.keep hf (fun i hi h => not_inRange_of_apart (bw.b.mono (Nat.le_refl _) w4)
      bl.ok.nw wn' hi h) (fun i hi h => not_inRange_of_apart (bw.t.mono (Nat.le_refl _) w4)
      (bl.ok.ok.tbl bl.ok.nz).2.1 wn' hi h) fun _ => hlv _
    refine ⟨hb', ?_, ?_, ?_, ?_, ?_⟩
    · rw [hWL]; exact ⟨sub bw.b, by rw [hP, hN]; exact sub bw.t⟩
    · rw [hself]; exact ⟨bl.s.b, by rw [hP, hN]; exact bl.s.t⟩
    · rw [hself, eP, eC]; exact ⟨bl.p.b, by rw [hP, hN]; exact bl.p.t⟩
    · intro hn
      rw [hself] at hn ⊢
      have h' := bl.i (by rwa [eN24] at hn)
      rw [eiP, eN24]
      exact ⟨h'.b, by rw [hP, hN]; exact h'.t⟩
    · intro hn
      rw [hself] at hn ⊢
      have h' := bl.c (by rwa [eN56] at hn)
      rw [ecP, eN56]
      exact ⟨h'.b, by rw [hP, hN]; exact h'.t⟩

end

end

end X86.Pilot.ExecLogAt
