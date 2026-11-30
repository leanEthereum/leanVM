module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7Steps5
public import X86.Cfg.SpecWNC7Steps1
public import X86.Cfg.SpecWNC7Steps2
public import X86.Cfg.SpecWNC7Steps3

/-!
# The Keccak permutation's pool task, every step's writes confined: `NC7Steps5`

`t58` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Steps5

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Inv1
  X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The head to the first `calloc`**. -/
theorem t58W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} (st : MachineState)
    (hT : TH k m g st) (hca : SpecWX Alloc.Reg (Labels.label "calloc") CallocPre Alloc.Win
        (MallocKit.NonNull CallocPost)) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st => ∃ sP, A74 k m g sP st) st := by
  have hP := hpre.toPre
  have hcf := hT.cf
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  have hmD := hP.dMap.of_kept hcf.kept
  have hmI := hP.iMap.of_kept hcf.kept
  have hmK := hP.kMap.of_kept hcf.kept
  have hnD := hP.dNw
  have hnI := hP.iNw
  have hnK := hP.kNw
  have hge : g ≤ eOf m := Nat.le_of_lt hT.hi
  have xD := notXT hP hP.dMap hnD hP.fD hP.oD hP.rD hge
  have xI := notXT hP hP.iMap hnI hP.fI hP.oI hP.rI hge
  have xK := notXT hP hP.kMap hnK hP.fK hP.oK hP.rK hge
  have w144 : word st.data.dmem (G m + BitVec.ofNat 64 144) = depthP m := hcf.word_at (by simp [wsG, wsE])
  have w136 : word st.data.dmem (G m + BitVec.ofNat 64 136) = inpP m := hcf.word_at (by simp [wsG, wsE])
  have w128 : word st.data.dmem (G m + BitVec.ofNat 64 128) = keepP m := hcf.word_at (by simp [wsG, wsE])
  have hiw : ∀ i, i < 4 → word st.data.dmem (inpP m + BitVec.ofNat 64 (8 * i)) = inW m i := fun i hi =>
    hT.frame.word fun j hj h => xI (8 * i + j) (by omega) (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact h)
  have hdw : word st.data.dmem (depthP m + BitVec.ofNat 64 0) = BitVec.ofNat 64 (depthOf m) := by
    rw [BitVec.add_zero, hT.frame.word fun j hj h => xD j hj h]
    exact toN _
  have hkb : st.data.dmem.get? (keepP m) = m.dmem.get? (keepP m) := by
    have := hT.frame (keepP m + BitVec.ofNat 64 0) (xK 0 (by decide))
    rwa [BitVec.add_zero] at this
  have aD := apartG hP hP.fD hnD (by decide)
  have aI := apartG hP hP.fI hnI (by decide)
  have aK := apartG hP hP.fK hnK (by decide)
  have dI := hpre.dI
  have dK := hpre.dK
  have iK := hpre.iK
  unfold Apart at aD aI aK dI dK iK
  unfold NoWrap at hnG hnD hnI hnK
  let E := Env.ofMachine st.data [(G m, 41720), (depthP m, 8), (inpP m, 32), (keepP m, 1)] (fun _ => 0)
    (Host.addrOf (k + 74)).toBitVec
  have hwf : E.WF := by env_auto
  have l144 : E.load 0 144 8 = depthP m := (load_eq (r := 0) rfl hmG (by decide)).trans w144
  have l136 : E.load 0 136 8 = inpP m := (load_eq (r := 0) rfl hmG (by decide)).trans w136
  have l128 : E.load 0 128 8 = keepP m := (load_eq (r := 0) rfl hmG (by decide)).trans w128
  have hm : Match E NC7Walks.ST st.data := by match_auto using [NC7Walks.ST] [hT.rsp, l144, l136, l128]
  ok_split yT_0 with di si sp r13 r14 r12 w112 w24 kr ww rg
  walk_leavesWX hp yT hwf
    (allWithin_box yT yT_w (r := 0) (lo := 0) (hi := 41712) rfl (by decide) (covG7 hP)) hT.pc hm [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 0) (120 - 0)) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 41720) (lo := 0) (hi := 120) rfl (by unfold NoWrap; omega)
      (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hw1 : ∀ o, o + 8 ≤ 41720 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
      (loadSym yT.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 41720) (by rw [rg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m := by reg_auto []
  have hcf0 : CallFrame m (G m) (wsG m g) st1.data := by cf_walk hcf hm1 hwf ww
  have hcf1 : CallFrame m (G m) (ws74 m g) st1.data := by
    refine ⟨fun p hp => ?_, hcf0.df, hcf0.kept⟩
    simp only [ws74, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | rfl | rfl
    · exact hcf0.words p hp
    · rw [hw1 112 (by decide), w112]
      exact (load_eq (r := 1) rfl hmD (by decide)).trans hdw
    · rw [hw1 24 (by decide), w24]
      exact (load_eq (r := 2) rfl hmI (by decide)).trans (hiw 1 (by decide))
  have hws : InFrame (ws74 m g) := inFrame_of (by simp [ws74, wsG, wsE, wsX])
  have hdi : reg st1.data .rdi = BitVec.ofNat 64 102400 := by show st1.data.regs.get64 .rdi = _; reg_auto []
  have hsi : reg st1.data .rsi = BitVec.ofNat 64 1 := by show st1.data.regs.get64 .rsi = _; reg_auto []
  have hb23 : st1.data.dmem.get? (G m + BitVec.ofNat 64 23) = some (keepB m) := by
    rw [hm1.mem 0 (G m) 41720 rfl 23 (by decide)]
    unfold memByte
    rw [yT_23]
    dsimp only
    rw [show (Sym.un .trunc .W8 (.un (.zext .W8) .W32 (.load 3 0 1))).eval E =
      UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 (E.load 3 0 1)) from rfl, byte_tz,
      load_eqN (r := 3) rfl hmK (by decide),
      BitVec.add_zero, byte1 (hmK.mono (by decide)), hkb]
    rfl
  refine calloc_stepW (env := E) hP hcf1 hws hpc1 hca hsp1 fun st2 hpc2 hsp2 hq hcf2 hf2 hcs =>
    .done _ ⟨reg st2.data .rax, ?_⟩
  obtain ⟨hB, hZ, hF, hL⟩ := calloc_blk hcf1.kept hq (n := 102400) (by rw [hdi, hsi]; rfl)
  have hk2 : Kept st1.data.dmem st2.data.dmem := hq.1.2.2.2.1
  have hkm1 : Kept m.dmem st1.data.dmem := hcf1.kept
  have hD1 : ∀ g', sOf m ≤ g' → g' < g → Done m g' st1.data.dmem := fun g' h1 h2 =>
    Done.keep hP hcf.kept (hT.done g' h1 h2) h1 (by omega) hf1 (fun q h => .inl (fr_in0 hP h (by decide))) hk1
      (MallocKit.live_eq hf1 (reg_notG hP (by decide)) _)
  have hne : ∀ g', sOf m ≤ g' → g' < g →
      word st1.data.dmem (slot m g' + BitVec.ofNat 64 8) ≠ reg st2.data .rax :=
    fun g' h1 h2 he => by
      have h0 := (hD1 g' h1 h2).blk.map 0 (by have := len_pos hP; omega)
      rw [he, hF.2.1 0 (by decide)] at h0
      exact absurd h0 (by decide)
  have hD2 : ∀ g', sOf m ≤ g' → g' < g → Done m g' st2.data.dmem := fun g' h1 h2 =>
    Done.keep hP hkm1 (hD1 g' h1 h2) h1 (by omega) hf2 (fun q h => ax_out hP hsp1 h) hk2 (hL _ (hne g' h1 h2))
  have i0 : (Sym.load 2 0 8).eval E = inW m 0 := (load_eq (r := 2) rfl hmI (by decide)).trans (hiw 0 (by decide))
  have i2 : (Sym.load 2 16 8).eval E = inW m 2 := (load_eq (r := 2) rfl hmI (by decide)).trans (hiw 2 (by decide))
  have i3 : (Sym.load 2 24 8).eval E = inW m 3 := (load_eq (r := 2) rfl hmI (by decide)).trans (hiw 3 (by decide))
  refine ⟨hpc2, hT.lo, hT.hi, hcf2, hsp2, rfl, ?_, ?_, ?_, ?_, hD2, ?_, ?_, hB, hZ, fun g' h1 h2 => ?_⟩
  · rw [show reg st2.data .rbx = reg st1.data .rbx from hcs .rbx rfl]
    show st1.data.regs.get64 .rbx = _
    reg_auto [hT.rbx]
  · rw [show reg st2.data .r12 = reg st1.data .r12 from hcs .r12 rfl,
      show reg st1.data .r12 = _ from reg_of hm1 r12]
    exact i3
  · rw [show reg st2.data .r13 = reg st1.data .r13 from hcs .r13 rfl,
      show reg st1.data .r13 = _ from reg_of hm1 r13]
    exact i0
  · rw [show reg st2.data .r14 = reg st1.data .r14 from hcs .r14 rfl,
      show reg st1.data .r14 = _ from reg_of hm1 r14]
    exact i2
  · refine (hT.frame.trans (hf1.trans hf2)).mono fun q h => ?_
    rcases h with h | h | h
    · exact h
    · exact .inl (fr_in0 hP h (by decide))
    · exact ax_xt hP hkm1 hsp1 h
  · rw [hf2 _ (frame_notAX hP hkm1 hsp1 (by decide))]
    exact hb23
  · rw [slot_word hP hkm1 h1 (by omega) hf2 (fun q h => ax_out hP hsp1 h) (by decide)]
    exact AllocZeroed.fresh_apart hF (by decide) (hD1 g' h1 h2).blk.map (by have := len_pos hP; omega)
      (hD1 g' h1 h2).blk.nw

end

end X86.Pilot.NC7Steps5

end
