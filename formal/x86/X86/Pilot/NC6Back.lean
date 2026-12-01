module

public import X86.Pilot.NC6CallKit

/-!
# `New_call_6`: back from `pair_values`

`w118`: pair `i`'s words XORed into the accumulator, then the next pair's head, or (the block's last pair) the
accumulator's spilled words stored and the registers between blocks reloaded, the slot store (`backStep`).
-/

namespace X86.Pilot.NC6Model

open X86.Sym X86.Cfg X86.Code.F.New_call_2f8a699f X86.Pilot.NC6Walks

@[expose] public section

/-- One pair into the accumulator. -/
theorem acc_step (P : PV) {m : MachineData} {b i j : Nat} (hi : lo m b ≤ i) {x y : BitVec 64}
    (hx : x = accV P m b (i - lo m b) j) (hy : y = P.val i j) :
    BinOp.apply .xor .W64 x y = accV P m b (i + 1 - lo m b) j := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [hx, hy, show i + 1 - lo m b = i - lo m b + 1 by omega, accV_succ, Nat.add_sub_cancel' hi]

section
variable [XHostV] {P : PV}

/-- **Back from `pair_values`**: the next pair's head, or the slot store. -/
theorem backStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre P m) {b i : Nat} (st : MachineState)
    (hA : A118 k P m b i st) : Eventually (stepX) (fun st' => I77 k P m b (i + 1) st' ∨ H35 k P m b st') st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hB := hA.bs
  have hk := hB.cf.kept
  have hbe : b ≤ eOf m := Nat.le_of_lt hA.lt
  have hiE : i < lo m (eOf m) := Nat.lt_of_lt_of_le hA.i2 (lo_mono m hA.lt)
  obtain ⟨fm, fn⟩ := frame_ok hpre hk
  let E := Env.ofMachine st.data [(B m, 312)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨fm, fn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S118 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have l0 : ∀ o, o + 8 ≤ 312 → (Sym.load 0 o 8).eval E = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl fm ho
  have hv : ∀ j < 8, (Sym.load 0 (184 + 8 * j) 8).eval E = P.val i j := fun j hj =>
    (l0 _ (by omega)).trans (hA.val j hj)
  have hcw : ∀ o v, (o, v) ∈ ws m → (Sym.load 0 o 8).eval E = v := fun o v h =>
    (l0 o (by simp only [ws, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; omega)).trans
      (hB.cf.word_at h)
  have hil : i + 1 < 2 ^ 64 := by
    have := hiE
    have := hpre.hiE
    have := (kw m 24).isLt
    unfold eqN at *
    omega
  have hhi : lo m (b + 1) < 2 ^ 64 := by
    have := lo_mono m (show b + 1 ≤ eOf m from hA.lt)
    have := hpre.hiE
    have := (kw m 24).isLt
    unfold eqN at *
    omega
  have h152 : (Sym.load 0 152 8).eval E = BitVec.ofNat 64 (i + 1) := (l0 152 (by decide)).trans hA.w152
  have h144 : (Sym.load 0 144 8).eval E = BitVec.ofNat 64 (lo m (b + 1)) := (l0 144 (by decide)).trans hA.w144
  have hs : ∀ c : Bool, (SBool.not (.cmp .eq .W64 (.load 0 144 8) (.load 0 152 8))).eval E = c →
      (c = true ↔ lo m (b + 1) ≠ i + 1) := fun c h => by
    have h' : (!CmpOp.apply .eq .W64 ((Sym.load 0 144 8).eval E) ((Sym.load 0 152 8).eval E)) = c := h
    rw [h144, h152, X86.Cfg.eqN, lt64 hhi, lt64 hil] at h'
    rw [← h']
    simp
  ok_split w118_ok with k0 ax0 bx0 cx0 di0 sp0 r80 r100 r110 r120 r130 r140 r150 mm0 rg0 k1 ax1 bx1 cx1 di1 bp1 sp1
    r81 r101 r111 r121 r131 r141 r151 n80 n72 n48 n40 ww1 rg1
  refine walk_then hp w118 hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hne : lo m (b + 1) ≠ i + 1 := (hs _ hc.1).mp rfl
    simp only [Stop.Ok] at hpc'
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf mm0
    refine ⟨hpc', hA.ge, hA.lt, by have := hA.i1; omega, by have := hA.i2; omega,
      ⟨⟨by rw [hd]; exact hB.cf.words, hm'.df.trans hB.cf.df, by rw [hd]; exact hk⟩, by rw [hd]; exact hB.done,
        by rw [hd]; exact hB.fr, (hm'.regs .rsp _ sp0).trans (eval_ptr rfl 8)⟩,
      (hm'.regs .rcx _ cx0).trans h152, ?_, by rw [hd]; exact hA.w128, by rw [hd]; exact hA.w144,
      (hm'.regs .r10 _ r100).trans (acc_step P hA.i1 hA.rbx (hv 0 (by decide))),
      (hm'.regs .r11 _ r110).trans (acc_step P hA.i1 hA.rbp (hv 1 (by decide))),
      (hm'.regs .r12 _ r120).trans (acc_step P hA.i1 ((l0 168 (by decide)).trans hA.w168) (hv 2 (by decide))),
      (hm'.regs .r14 _ r140).trans (acc_step P hA.i1 hA.r13 (hv 3 (by decide))),
      (hm'.regs .r8 _ r80).trans (acc_step P hA.i1 ((l0 176 (by decide)).trans hA.w176) (hv 4 (by decide))),
      (hm'.regs .rdi _ di0).trans (acc_step P hA.i1 ((l0 160 (by decide)).trans hA.w160) (hv 5 (by decide))),
      (hm'.regs .r15 _ r150).trans (acc_step P hA.i1 hA.r14 (hv 6 (by decide))),
      (hm'.regs .rbx _ bx0).trans (acc_step P hA.i1 hA.r15 (hv 7 (by decide)))⟩
    rw [hm'.regs .r13 _ r130]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r12) = _
    rw [hA.r12, addN]
    congr 1
    omega
  · have heq : lo m (b + 1) = i + 1 := Classical.byContradiction fun h => absurd ((hs _ hc.1).mpr h) (by decide)
    simp only [Stop.Ok] at hpc'
    have hf1 := stackW hpre hm' hwf ww1 rfl (by decide)
    have hW : ∀ o, o + 8 ≤ 312 → word st'.data.dmem (B m + BitVec.ofNat 64 o) =
        (loadSym w118.S1.mem 0 o 8).eval E := fun o ho => hm'.word hwf (r := 0) (sz := 312) (by rw [rg1]; rfl) rfl ho
    have hsl : ∀ j, slotV P m b j = accV P m b (i + 1 - lo m b) j := fun j => by unfold slotV; rw [heq]
    refine ⟨hpc', hA.ge, hA.lt, ⟨CallFrame.walk1 hB.cf hm' hwf ww1 (r := 0) rfl (by simp [wordsAvoid, ws])
        (by decide), by rw [heq]; exact hB.done.keepK hpre hbe (by omega) hf1, fr_keepK hB.fr hf1,
        (hm'.regs .rsp _ sp1).trans (eval_ptr rfl 8)⟩,
      ⟨(hm'.regs .r12 _ r121).trans (eval_ptr rfl 56), (hm'.regs .r13 _ r131).trans (hcw 104 _ (by simp [ws])),
        (hm'.regs .rbp _ bp1).trans (hcw 96 _ (by simp [ws])),
        (hm'.regs .r14 _ r141).trans ((l0 128 (by decide)).trans hA.w128),
        (hm'.regs .rbx _ bx1).trans (hcw 120 _ (by simp [ws])),
        (hm'.regs .r15 _ r151).trans (hcw 112 _ (by simp [ws]))⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hsl]
    · exact (hm'.regs .r10 _ r101).trans (acc_step P hA.i1 hA.rbx (hv 0 (by decide)))
    · exact (hm'.regs .r11 _ r111).trans (acc_step P hA.i1 hA.rbp (hv 1 (by decide)))
    · rw [hW 40 (by decide), n40]
      exact acc_step P hA.i1 ((l0 168 (by decide)).trans hA.w168) (hv 2 (by decide))
    · rw [hW 48 (by decide), n48]
      exact acc_step P hA.i1 hA.r13 (hv 3 (by decide))
    · exact (hm'.regs .r8 _ r81).trans (acc_step P hA.i1 ((l0 176 (by decide)).trans hA.w176) (hv 4 (by decide)))
    · exact (hm'.regs .rdi _ di1).trans (acc_step P hA.i1 ((l0 160 (by decide)).trans hA.w160) (hv 5 (by decide)))
    · rw [hW 72 (by decide), n72]
      exact acc_step P hA.i1 hA.r14 (hv 6 (by decide))
    · rw [hW 80 (by decide), n80]
      exact acc_step P hA.i1 hA.r15 (hv 7 (by decide))

end

end

end X86.Pilot.NC6Model
