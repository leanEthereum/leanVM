module

public import X86.Pilot.NC10RowHead

/-!
# `New_call_10`'s row: the padding (`w283`, `w295`, `w310`)

A row past `n_rows`: `padding[..skip.start]` to the row's first slots, `padding[skip.end..]` to the rest, each by
`memcpy` (`mc_slots`); then to the row's tail.
-/

namespace X86.Pilot.NC10RowPad

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowWalks X86.Pilot.NC10RowCall X86.Pilot.NC10RowHead

@[expose] public section

/-- `SHL` by 3. -/
theorem shl3 (x : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (8 * x) := by
  have h3 : shiftCount .W64 (BitVec.ofNat 64 3) = 3 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, h3]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
  show x % 2 ^ 64 * 8 % 2 ^ 64 = 8 * x % 2 ^ 64
  omega_only []

/-- A word as the number it holds. -/
theorem wT (w : BitVec 64) : w = BitVec.ofNat 64 w.toNat := ((BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)).symm

/-- A row's words lie in the frame. -/
theorem wsW_off (m : MachineData) (t : Nat) (c p : BitVec 64) (j i : Nat) : ∀ q ∈ wsW m t c p j i, q.1 + 8 ≤ 392 := by
  have h : ((wsW m t c p j i).map Prod.fst).all (fun o => o + 8 ≤ 392) = true := rfl
  intro q hq
  have := List.all_eq_true.mp h q.1 (List.mem_map_of_mem hq)
  simpa using this

variable [AllocModel] [XHost]

/-- The first copy's environment: the frame, `skip.start`, `padding`. -/
abbrev E283 (k : Nat) (d m : MachineData) : Env :=
  Env.ofMachine d [(G m, 392), (cw m 48, 8), (cw m 64, 24)] (fun _ => 0) (Host.addrOf (k + 295)).toBitVec
/-- The second copy's: the frame, `skip.end`, `padding`. -/
abbrev E295 (k : Nat) (d m : MachineData) : Env :=
  Env.ofMachine d [(G m, 392), (cw m 56, 8), (cw m 64, 24)] (fun _ => 0) (Host.addrOf (k + 310)).toBitVec

/-- **The padding** (283) to the row's tail. -/
theorem s283 {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) (hal : (rspOf m).toNat % 16 = 8) {t j : Nat}
    {c p : BitVec 64} {i : Nat} {st : MachineState} (h : AtH k rcv m t j c p i 283 st)
    (hR : nRows m ≤ rowOf t j i) : Eventually (stepX) (At393 k rcv m t j c p i) st := by
  have hF := h.fix
  have ht : InT m t := ⟨hF.lo, hF.hi⟩
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have hw0 := hb.wPos
  have wb := hpre.wBig
  have heo : t + 1 ≤ eOf m := hF.hi
  have hsl := hr.skLt
  have hsp := hr.skPad
  have hse := hr.skEnd
  have hlen := hr.padLen
  have fn := (frame_ok hpre).2
  have ap1 := g_apart hpre hr.skSR.win
  have ap2 := g_apart hpre hr.padR.win
  have ap3 := g_apart hpre hr.skER.win
  have a12 := hr.sp1
  have a32 := hr.sp2
  unfold Apart at a12 a32
  have nS : skS m < 2 ^ 64 := BitVec.isLt _
  have nE : skE m < 2 ^ 64 := BitVec.isLt _
  have nP : padN m < 2 ^ 64 := BitVec.isLt _
  have nW : widthOf m < 2 ^ 64 := by omega
  -- the first copy's walk
  have hk := h.cf.kept
  have hw := h.cf.words
  have hwf : (E283 k st.data m).WF := by
    env_with [⟨(frame_ok hpre).1.of_kept hk, fn⟩, ⟨hr.skSR.map.of_kept hk, hr.skSR.nw⟩,
      ⟨hr.padR.map.of_kept hk, hr.padR.nw⟩] [g2, ap1, ap2, a12]
  have hm : Match (E283 k st.data m) S283 st.data := by
    match_with using [S283] [hF.rsp] [g2]
    · show (E283 k st.data m).load 0 216 8 = _
      rw [load_eq (r := 0) rfl ((frame_ok hpre).1.of_kept hk) (by decide),
        hw (216, cw m 48) (by simp [wsW, wsJ, wsS, wsT, wsE])]
      show _ = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 1) rfl]
    · show st.data.regs.get64 .rdx = _
      rw [show st.data.regs.get64 .rdx = cw m 64 from h.rdx]
      show _ = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 2) rfl]
  have l1 : (E283 k st.data m).load 1 0 8 = BitVec.ofNat 64 (skS m) := by
    rw [load_eq (r := 1) rfl (hr.skSR.map.of_kept hk) (by decide), hr.skSR.word hpre heo hF.frame (by decide),
      BitVec.add_zero]
    exact wT _
  have l28 : (E283 k st.data m).load 2 8 8 = padP m := by
    rw [load_eq (r := 2) rfl (hr.padR.map.of_kept hk) (by decide), hr.padR.word hpre heo hF.frame (by decide)]
    rfl
  have l216 : (E283 k st.data m).load 2 16 8 = BitVec.ofNat 64 (padN m) := by
    rw [load_eq (r := 2) rfl (hr.padR.map.of_kept hk) (by decide), hr.padR.word hpre heo hF.frame (by decide)]
    exact wT _
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (widthOf m) := h.r14
  ok_split w283_ok with a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  walk_open hp w283 hwf h.pc hm [hr14, l1, l216] [nS, nW, nP, hsl, hsp] as st2 hm2 hc2 hpc2
  have hf2 : SameOutside st.data.dmem st2.data.dmem (InRange (G m) 384) := by
    frame_only [hm2.sameOutside_within hwf c9] [g2]
  have hcf2 := CallFrame.walk1 h.cf hm2 hwf c9 (r := 0) rfl rfl rfl
  have hRO1 := hr.padDR.sub' (o := 0) (w := 8 * skS m) (by omega) (by omega)
  rw [BitVec.add_zero] at hRO1
  refine mc_slots hmc hpre hb hal hF hf2 (hm2.kept hwf) hcf2 (wsW_off m t c p j i) hpc2 (by reg_fast [] [])
    (k0 := 0) (n := skS m) hw0 (by omega) hRO1 ?_ ?_ ?_ fun st3 hpc3 hsp3 hcs3 hcf3 hF3 hf3 hv3 => ?_
  · rw [reg_of hm2 c4, Nat.mul_zero, BitVec.add_zero]
    exact h.r13
  · rw [reg_of hm2 c3]
    exact l28
  · rw [reg_of hm2 c2]
    show BinOp.apply .mul .W64 ((E283 k st.data m).load 1 0 8) (BitVec.ofNat 64 8) = _
    rw [l1, mulN, Nat.mul_comm]
  -- the second copy's walk
  have hk3 := hcf3.kept
  have hw3 := hcf3.words
  have hwf3 : (E295 k st3.data m).WF := by
    env_with [⟨(frame_ok hpre).1.of_kept hk3, fn⟩, ⟨hr.skER.map.of_kept hk3, hr.skER.nw⟩,
      ⟨hr.padR.map.of_kept hk3, hr.padR.nw⟩] [g2, ap3, ap2, a32]
  have hm3 : Match (E295 k st3.data m) S295 st3.data := by
    match_with using [S295] [hF3.rsp] [g2]
    · show (E295 k st3.data m).load 0 200 8 = _
      rw [load_eq (r := 0) rfl ((frame_ok hpre).1.of_kept hk3) (by decide),
        hw3 (200, cw m 56) (by simp [wsW, wsJ, wsS, wsT, wsE])]
      show _ = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 1) rfl]
    · show (E295 k st3.data m).load 0 48 8 = _
      rw [load_eq (r := 0) rfl ((frame_ok hpre).1.of_kept hk3) (by decide),
        hw3 (48, cw m 64) (by simp [wsW, wsJ, wsS, wsT, wsE])]
      show _ = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 2) rfl]
  have hfr3 : SameOutside m.dmem st3.data.dmem (XT m (t + 1)) := hF3.frame
  have m1 : (E295 k st3.data m).load 1 0 8 = BitVec.ofNat 64 (skE m) := by
    rw [load_eq (r := 1) rfl (hr.skER.map.of_kept hk3) (by decide), hr.skER.word hpre heo hfr3 (by decide),
      BitVec.add_zero]
    exact wT _
  have m216 : (E295 k st3.data m).load 2 16 8 = BitVec.ofNat 64 (padN m) := by
    rw [load_eq (r := 2) rfl (hr.padR.map.of_kept hk3) (by decide), hr.padR.word hpre heo hfr3 (by decide)]
    exact wT _
  have m28 : (E295 k st3.data m).load 2 8 8 = padP m := by
    rw [load_eq (r := 2) rfl (hr.padR.map.of_kept hk3) (by decide), hr.padR.word hpre heo hfr3 (by decide)]
    rfl
  have hrbp3 : st3.data.regs.get64 .rbp = BitVec.ofNat 64 (widthOf m - skS m) := by
    rw [hcs3 .rbp rfl, reg_of hm2 c5]
    show BinOp.apply .sub .W64 (st.data.regs.get64 .r14) ((E283 k st.data m).load 1 0 8) = _
    rw [hr14, l1, subN (by omega)]
  have hr13 : st3.data.regs.get64 .r13 = vP m p i := by
    rw [hcs3 .r13 rfl, kreg hm2 c0 (by simp)]
    exact h.r13
  have hr15 : st3.data.regs.get64 .r15 = BitVec.ofNat 64 (skS m) := by
    rw [hcs3 .r15 rfl, reg_of hm2 c7]
    exact l1
  have hpc3' : st3.pc = Host.addrOf (k + 295) := hpc3
  ok_split w295_ok with d0 d1 d2 d3 d4 d5 d6 d7 e0 e1 e2 e3 e4 e5 e6 e7 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  walk_open hp w295 hwf3 hpc3' hm3 [m1, m216, hrbp3] [nS, nE, nP, nW, hsl, hse, hlen] as st4 hm4 hc4 hpc4
  have hf4 : SameOutside st3.data.dmem st4.data.dmem (InRange (G m) 384) := by
    frame_only [hm4.sameOutside_within hwf3 f9] [g2]
  have hcf4 := CallFrame.walk1 hcf3 hm4 hwf3 f9 (r := 0) rfl rfl rfl
  have hRO2 := hr.padDR.sub' (o := 8 * skE m) (w := 8 * (widthOf m - skS m)) (by omega) (by omega)
  refine mc_slots hmc hpre hb hal hF3 hf4 (hm4.kept hwf3) hcf4 (wsW_off m t c p j i) hpc4 (by reg_fast [] [])
    (k0 := skS m) (n := widthOf m - skS m) hsl (by omega) hRO2 ?_ ?_ ?_ fun st5 hpc5 hsp5 hcs5 hcf5 hF5 hf5 hv5 => ?_
  · rw [reg_of hm4 f5]
    show BinOp.apply .add .W64 (st3.data.regs.get64 .r13)
      (BinOp.apply .mul .W64 (st3.data.regs.get64 .r15) (BitVec.ofNat 64 8)) = _
    rw [hr13, hr15, mulN]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [Nat.mul_comm]
  · rw [reg_of hm4 f4]
    show BinOp.apply .add .W64 ((E295 k st3.data m).load 2 8 8)
      (BinOp.apply .shl .W64 ((E295 k st3.data m).load 1 0 8) (BitVec.ofNat 64 3)) = _
    rw [m28, m1, shl3]
    simp only [BinOp.apply, low_W64, ext_W64]
  · rw [reg_of hm4 f3]
    show BinOp.apply .shl .W64 (st3.data.regs.get64 .rbp) (BitVec.ofNat 64 3) = _
    rw [hrbp3, shl3]
  -- to the tail
  have hk5 := hcf5.kept
  have hwf5 : (EG st5.data m).WF := by env_with [⟨(frame_ok hpre).1.of_kept hk5, fn⟩] [g2]
  have hm5 : Match (EG st5.data m) S310 st5.data := by match_with using [S310] [hF5.rsp] [g2]
  have hpc5' : st5.pc = Host.addrOf (k + 310) := hpc5
  ok_split w310_ok with r0 r1 r2 r3 r4
  walk_open hp w310 hwf5 hpc5' hm5 [] [] as st6 hm6 hc6 hpc6
  have hd6 : st6.data.dmem = st5.data.dmem := hm6.dmem_eq hwf5 r3
  have hf6 : SameOutside st5.data.dmem st6.data.dmem (XS m p i 0 0) := fun _ _ => by rw [hd6]
  have hF6 := hF5.slots hpre hb (k0 := 0) (n :=
      0) (by omega) hf6 (fun q hq => by rw [hd6]; exact hq) (by reg_fast [] [])
  have hR' : nRows m ≤ rowOf t j i := hR
  have hs1 : SlotsW rcv m (rowOf t j i) (vP m p i) (· < skS m) st3.data.dmem := fun k hk hk' => by
    have e := hv3 k hk'
    rw [Nat.zero_add] at e
    rw [e, rcv_pad hR']
    simp only [padV, hk', ↓reduceIte]
  have hs1' := SlotsW.keepW hpre hF3 hb (k0 := skS m) (n := widthOf m - skS m) (by omega) hf5
    (D := (· < skS m)) (fun k hk => .inl hk) hs1
  have hs : SlotsW rcv m (rowOf t j i) (vP m p i) (fun _ => True) st6.data.dmem := fun k hk _ => by
    rw [hd6]
    by_cases hk' : k < skS m
    · exact hs1' k hk hk'
    · have e := hv5 (k - skS m) (by omega)
      rw [show skS m + (k - skS m) = k by omega] at e
      rw [e, rcv_pad hR', ← add_ofNat_add, show 8 * skE m + 8 * (k - skS m) = 8 * (k - skS m + skE m) by omega]
      simp only [padV, hk', ↓reduceIte]
  have hw5 : st6.data.regs.get64 .rbp = chE m t := by
    rw [reg_of hm6 r1]
    show (EG st5.data m).load 0 32 8 = _
    rw [load_eq rfl ((frame_ok hpre).1.of_kept hk5) (by decide)]
    exact hcf5.words (32, chE m t) (by simp [wsW, wsJ, wsS, chE])
  have e12 : st6.data.regs.get64 .r12 = st.data.regs.get64 .r12 := by
    rw [kreg hm6 r0 (by simp), hcs5 .r12 rfl, kreg hm4 f0 (by simp), hcs3 .r12 rfl, kreg hm2 c0 (by simp)]
  have e13 : st6.data.regs.get64 .r13 = st.data.regs.get64 .r13 := by
    rw [kreg hm6 r0 (by simp), hcs5 .r13 rfl, kreg hm4 f0 (by simp), hcs3 .r13 rfl, kreg hm2 c0 (by simp)]
  have e14 : st6.data.regs.get64 .r14 = st.data.regs.get64 .r14 := by
    rw [kreg hm6 r0 (by simp), hcs5 .r14 rfl, kreg hm4 f0 (by simp), hcs3 .r14 rfl, kreg hm2 c0 (by simp)]
  have ebx : st6.data.regs.get64 .rbx = st.data.regs.get64 .rbx := by
    rw [kreg hm6 r0 (by simp), hcs5 .rbx rfl, kreg hm4 f0 (by simp), hcs3 .rbx rfl, kreg hm2 c0 (by simp)]
  exact .done _ ⟨hpc6, hF6, e12.trans h.r12, e13.trans h.r13, e14.trans h.r14, ebx.trans h.rbx, hw5,
    CallFrame.walk1 hcf5 hm6 hwf5 (lim := []) (by simp only [writesWithin, r3, List.all_nil]) (r := 0) rfl rfl rfl,
    staged_next hb ht hF6.stgd hs⟩

end

end X86.Pilot.NC10RowPad
