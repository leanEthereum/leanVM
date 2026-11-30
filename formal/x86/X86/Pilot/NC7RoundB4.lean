module

public import X86.Pilot.NC7RoundB1
public import X86.Pilot.NC7RoundB3
public import X86.Pilot.NC7Round9L

/-!
# `New_call_7`: the output loop's latch (578), the loops, and the round's second half

`u578`: the next block, the next lane, or the round's latch with the segment complete. `blocks` and `lanes` run the
output loop; `roundB` is `RoundB`: from 533 by `m533` and the output loop, from χ's head by `qi` and `l518`.
-/

namespace X86.Pilot.NC7RoundB4

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps11 X86.Pilot.NC7Steps19
  X86.Pilot.NC7Facts3 X86.Pilot.NC7Round1 X86.Pilot.NC7Round2 X86.Pilot.NC7Round7 X86.Pilot.NC7Round8
  X86.Pilot.NC7Round9L X86.Pilot.NC7RoundB1 X86.Pilot.NC7RoundB2 X86.Pilot.NC7RoundB3

@[expose] public section

theorem litadd_ptr [Labels] {E : Env} {x : Sym} {b : BitVec 64} {a d : Nat} (hx : x.eval E = b + BitVec.ofNat 64 a) :
    (Sym.bin .add .W64 (.lit d) x).eval E = b + BitVec.ofNat 64 (a + d) := by
  show BinOp.apply .add .W64 (BitVec.ofNat 64 d) (x.eval E) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [hx, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

variable [XHost] [AllocModel]

/-- **578**: the next block, the next lane, or the latch. -/
theorem u578 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {g : Nat} {sP uP oP : BitVec 64}
    {r l w : Nat} (st : MachineState) (hU : U578 k m g sP uP oP r l w st) :
    Eventually stepX (fun st' => U556 k m g sP uP oP r l (w + 1) st' ∨ U551 k m g sP uP oP r (l + 1) st' ∨
      N306 k m g sP uP oP r st') st := by
  have hP := hpre.toPre
  have huf := hU.uf
  have hrf := huf.rf
  have htf := hrf.tf
  have hl := hU.l25
  have hw := hU.w8
  have hd1 := hP.d1
  obtain ⟨hmG, hnG⟩ := mapG hP htf.cf.kept
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [htf.rsp]
  have x15 : (Sym.reg .r15).eval E = BitVec.ofNat 64 (w + 1) := hU.r15
  have x13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (l + 1) := hU.r13
  have x14 : (Sym.reg .r14).eval E = BitVec.ofNat 64 (12800 * (r / depthOf m) + 512 * l + 64 * w) := hU.r14
  walk_leaves hp yU4 hwf hU.pc hm [] as st1 hm1 hc1 hpc1
  · ok_split yU4_0 with bx sp r14 ka kb mm rg
    have hw1 : w + 1 ≠ 8 := val_ne hc1.1 x15
    have hd2 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mm
    have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := by reg_auto [htf.rsp]
    refine .done _ (.inl ⟨hpc1, ⟨RF.of_eq hrf hd2 hm1.df (by rw [hsp1, htf.rsp]), huf.rl, huf.nk, huf.dv,
      by rw [hd2]; exact huf.w80, by rw [hd2]; exact huf.w96, ?_, by rw [hd2]; exact huf.sat, ?_⟩, hl,
      by omega, ?_, ?_, ?_, ?_, ?_⟩)
    · show st1.data.regs.get64 .rbp = _
      rw [reg_all hm1 ka (by simp)]
      exact huf.rbp
    · rw [hd2, show 12800 * (r / depthOf m) + (512 * l + 64 * (w + 1)) =
        12800 * (r / depthOf m) + (512 * l + 64 * w + 64) by omega]
      exact huf.out
    · show st1.data.regs.get64 .r13 = _
      rw [reg_all hm1 kb (by simp)]
      exact hU.r13
    · show st1.data.regs.get64 .r15 = _
      rw [reg_all hm1 kb (by simp)]
      exact hU.r15
    · show st1.data.regs.get64 .r12 = _
      rw [reg_all hm1 kb (by simp)]
      exact hU.r12
    · show st1.data.regs.get64 .rbx = _
      rw [reg_of hm1 bx, litadd_ptr (x := .reg .rbx) (E := E) hU.rbx,
        show 4096 * l + 8 * w + 8 = 4096 * l + 8 * (w + 1) by omega]
    · show st1.data.regs.get64 .r14 = _
      rw [reg_of hm1 r14, litadd_val x14, show 64 + (12800 * (r / depthOf m) + 512 * l + 64 * w) =
        12800 * (r / depthOf m) + 512 * l + 64 * (w + 1) by omega]
  all_goals
    ok_split yU4_1 with bx sp r12 r14 ka kb mm rg
    have hw7 : w + 1 = 8 := val_eq hc1.2.1 x15 (by omega) (by decide)
    have hd2 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mm
    have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := by reg_auto [htf.rsp]
    have hrf1 : RF m g sP uP oP st1.data := RF.of_eq hrf hd2 hm1.df (by rw [hsp1, htf.rsp])
    have hbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := reg_all hm1 ka (by simp)
    have h14 : st1.data.regs.get64 .r14 = BitVec.ofNat 64 (12800 * (r / depthOf m) + 512 * l + 512) := by
      rw [reg_of hm1 r14, litadd_val x14, show 64 + (12800 * (r / depthOf m) + 512 * l + 64 * w) =
        12800 * (r / depthOf m) + 512 * l + 512 by omega]
  · have hl1 : l + 1 ≠ 25 := val_ne hc1.1 x13
    refine .done _ (.inr (.inl ⟨hpc1, ⟨hrf1, huf.rl, huf.nk, huf.dv, by rw [hd2]; exact huf.w80,
      by rw [hd2]; exact huf.w96, hbp.trans huf.rbp, by rw [hd2]; exact huf.sat, ?_⟩, by omega, ?_, ?_, ?_⟩))
    · rw [hd2, show 12800 * (r / depthOf m) + 512 * (l + 1) = 12800 * (r / depthOf m) + (512 * l + 64 * w + 64)
        by omega]
      exact huf.out
    · show st1.data.regs.get64 .r13 = _
      rw [reg_all hm1 kb (by simp)]
      exact hU.r13
    · show st1.data.regs.get64 .r12 = _
      rw [reg_of hm1 r12, litadd_ptr (x := .reg .r12) (E := E) hU.r12, show 4096 * l + 4096 = 4096 * (l + 1) by omega]
    · show st1.data.regs.get64 .r14 = _
      rw [h14, show 12800 * (r / depthOf m) + 512 * l + 512 = 12800 * (r / depthOf m) + 512 * (l + 1) by omega]
  · have hl25 : l + 1 = 25 := val_eq hc1.1 x13 (by omega) (by decide)
    have hat : atOf m (r + 1) = 12800 * (r / depthOf m) + 12800 := by
      simp only [atOf, huf.nk, Bool.false_eq_true, ↓reduceIte]
      rw [div_up_next hd1 huf.dv]
      omega
    refine .done _ (.inr (.inr ⟨hpc1, hrf1, huf.rl, by rw [hd2]; exact huf.w80, by rw [hd2]; exact huf.w96, ?_,
      hbp.trans huf.rbp, by rw [hd2]; exact huf.sat, ?_⟩))
    · show st1.data.regs.get64 .r14 = _
      rw [h14, hat, show 12800 * (r / depthOf m) + 512 * l + 512 = 12800 * (r / depthOf m) + 12800 by omega]
    · simp only [wrOf, huf.nk, Bool.false_eq_true, ↓reduceIte]
      rw [hd2, hat, show 12800 * (r / depthOf m) + 12800 = 12800 * (r / depthOf m) + (512 * l + 64 * w + 64)
        by omega]
      exact huf.out

/-- **The output loop's blocks**: from lane `l`'s block `w`, to the next lane or the latch. -/
theorem blocks {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post) {g : Nat} {sP uP oP : BitVec 64}
    {r l w : Nat} (st : MachineState) (hU : U556 k m g sP uP oP r l w st) :
    Eventually stepX (fun st' => U551 k m g sP uP oP r (l + 1) st' ∨ N306 k m g sP uP oP r st') st :=
  Sym.loop (Q := fun st' => U551 k m g sP uP oP r (l + 1) st' ∨ N306 k m g sP uP oP r st')
    (fun n st => ∃ w, U556 k m g sP uP oP r l w st ∧ n = 8 - w)
    (fun _ st ⟨w, hU, hn⟩ => Eventually.bind (u556 hp hpre htr st hU) fun s1 h1 =>
      Eventually.bind (u567 hp hpre hmc s1 h1) fun s2 h2 =>
      Eventually.mono (u578 hp hpre s2 h2) fun _ h => by
        rcases h with h' | h' | h'
        · exact .inr ⟨8 - (w + 1), by have := h'.w8; omega, w + 1, h', rfl⟩
        · exact .inl (.inl h')
        · exact .inl (.inr h')) ⟨w, hU, rfl⟩

/-- **The output loop**: from lane `l`'s head, to the latch. -/
theorem lanes {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post) {g : Nat} {sP uP oP : BitVec 64}
    {r l : Nat} (st : MachineState) (hU : U551 k m g sP uP oP r l st) :
    Eventually stepX (N306 k m g sP uP oP r) st :=
  Sym.loop (Q := N306 k m g sP uP oP r) (fun n st => ∃ l, U551 k m g sP uP oP r l st ∧ n = 25 - l)
    (fun _ st ⟨l, hU, hn⟩ => Eventually.bind (u551 hp hpre st hU) fun s1 h1 =>
      Eventually.mono (blocks hp hpre hmc htr s1 h1) fun _ h => h.elim
        (fun h' => .inr ⟨25 - (l + 1), by have := h'.l25; omega, l + 1, h', rfl⟩) .inl) ⟨l, hU, rfl⟩

/-- **The round's second half**: from 533 or χ's head to the latch. -/
theorem roundB {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hal : Spec (Labels.label alongL) Along.Pre Along.Post)
    (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post) : ∀ m, PreR m → RoundB k m := fun m hpre =>
  have hM : ∀ g sP uP oP r st, M533 k m g sP uP oP r st → Eventually stepX (N306 k m g sP uP oP r) st :=
    fun _ _ _ _ _ st h => Eventually.bind (m533 hp hpre st h) fun s1 h1 =>
      h1.elim (fun h => .done _ h) fun h => lanes hp hpre hmc htr s1 h
  ⟨hM, fun g sP uP oP r st hQ => Eventually.bind (qi hp hpre hal st hQ) fun s1 h1 =>
    Eventually.bind (l518 hp hpre hmc s1 h1) fun s2 h2 => h2.elim (fun h => .done _ h) (hM g sP uP oP r s2)⟩

end

end X86.Pilot.NC7RoundB4
