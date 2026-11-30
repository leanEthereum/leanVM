module

public import X86.Pilot.LayoutBuildFnKit

/-!
# `cpu::layout::build`: after the slots' `malloc` (directive 761 to the `callq` at 780)

`At761`: back from `malloc(24 held)`, the block `T7` in RAX nonnull, owned and apart; `fnTail`: `wF1` (the null check
refuted, the slots' vector `(held, T7)` at 136, the closure at 264) to `At780`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildFnWalks X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

/-- The words the shape and the inputs leave in the frame (392 to 448). -/
def LW (m : MachineData) (B : Bufs) : List (Nat × BitVec 64) :=
  [(392, BitVec.ofNat 64 (nLog (nrows m))), (400, 12#64), (408, 2#64), (432, 0#64), (440, B.I),
    (448, BitVec.ofNat 64 (nrows m))]

section
variable [AllocModel] [XHost]

/-- **Back from the slots' `malloc`** (directive 761). -/
structure At761 (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 761)
  rsp : rspOf st.data = F m
  rax : reg st.data .rax ≠ 0
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nHeld m)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (slots * steps m)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (2 ^ nLog (nrows m))
  r13 : reg st.data .r13 = wptr m B 4
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nLog (nrows m))
  fw : WordsAt st.data.dmem (F m) (fws m B ++ LW m B)
  keep : st.data.dmem.get? (F m + BitVec.ofNat 64 240) = some 0
  cols : ColsP (fun c => c < 4 ∨ DoneB 6 c) V m st.data.dmem B
  bd : BodyF D V m B st.data
  t7 : Own m st.data.dmem (reg st.data .rax) (24 * nHeld m)
  t7d : Disj (B.listF m ++ [(reg st.data .rax, 24 * nHeld m)])

/-- **To `run_blocks`' dispatch** (761 to 780). -/
theorem fnTail {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k)
    (hlab7 : (Labels.label X86.Code.F.New_call_7.sym).toBitVec.toNat < 2 ^ 32) {m : MachineData} {B : Bufs}
    {st : MachineState} (h : Pre D TP m) (hA : At761 D V k m B st) :
    Eventually stepX (fun st' => ∃ T7, At780 D V k m B T7 st') st := by
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hb := hA.bd
  have hk0 := hb.cf.kept
  let E := Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hm : Match E SG st.data := by match_with using [SG] [hrsp] []
  have pt : ∀ o, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval E = F m + BitVec.ofNat 64 o :=
    fun o => (eval_ptr rfl (o + 8)).trans (f_b0 m o).symm
  ok_split wF1_ok with b_k b_sp b_di b_dx b_14 b_si b144 b152 b272 b280 b288 b296 b_ww b_rg b_rg0
  walk_open hp wF1 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have c : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
      (BitVec.ofNat 64 0) = true := hc1.1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at c
    exact hA.rax c
  have hrg : wF1.S1.regions[0]? = some 760 := by rw [b_rg]; rfl
  have hk01 := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
    have h' := hm1.sameOutside_range hwf b_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
      (b0n.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have cfx : CallFrame m (F m) (ws m ++ (fws m B ++ LW m B)) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hb.cf.words p) (hA.fw p), hb.cf.df, hk0⟩
  have cf1 := cfW cfx hm1 hwf b_ww rfl (by simp [wordsAvoid, sh, ws, fws, LW]) (by decide)
  have wd : ∀ o, o + 16 ≤ 760 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym wF1.S1.mem 0 (o + 8) 8).eval E := fun o ho => fword hm1 hwf rfl hrg ho
  have gO := hb.own (B.G, 8 * gpn m) (by simp [Bufs.listF])
  obtain ⟨-, kp1, hl1⟩ := memStep h gO hb.gV hb.kp hf1 fun a ha => b0X h ha
  have hX : BodyX m st.data.dmem (InRange (B0 m) 752) := fun a ha => .inl (b0X h ha).1
  have bd1 := BodyF.keep h hb ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1 hX
    (fun b _ _ => hl1 _) kp1
  have qO : Own m st.data.dmem B.Q (8 * qn m) := hb.own (B.Q, 8 * qn m) (by simp [Bufs.listF])
  have pO : Own m st.data.dmem B.P (8 * B.Pc) := hb.own (B.P, 8 * B.Pc) (by simp [Bufs.listF])
  have hpcB := hb.pc
  have kr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], reg st1.data q = reg st.data q := fun q hq =>
    keepR' hm1 b_k hq
  have hax : (Sym.reg .rax).eval E = reg st.data .rax := rfl
  have hbx : (Sym.reg .rbx).eval E = BitVec.ofNat 64 (nHeld m) := hA.rbx
  -- The byte at 240 is not written.
  have kb : st1.data.dmem.get? (F m + BitVec.ofNat 64 240) = some 0 := by
    rw [← hA.keep]
    refine hm1.sameOutside_within hwf b_ww _ fun ⟨p, hp, b, sz, hb', h1, h2⟩ => ?_
    have hf := hN.f
    have top := hN.top
    have hb0 := hN.b0
    have e0 : E.regions[0]? = some (B0 m, 760) := rfl
    have e240 : (F m + BitVec.ofNat 64 240).toNat = (F m).toNat + 240 := toNat_add_ofNat _ _ (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;>
    · simp only at hb' h1 h2
      rw [e0, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, -⟩ := hb'
      omega
  refine .done _ ⟨reg st.data .rax, hpc1, (hm1.regs .rsp _ b_sp).trans ((eval_ptr rfl 8).trans (fB hN)),
    (hm1.regs .rdi _ b_di).trans hbx, ?_, (hm1.regs .rdx _ b_dx).trans (pt 264),
    (kr .rbx (by simp)).trans hA.rbx, (kr .r12 (by simp)).trans hA.r12, (kr .r13 (by simp)).trans hA.r13,
    (kr .rbp (by simp)).trans hA.rbp, (hm1.regs .r14 _ b_14).trans (pt 264), (kr .r15 (by simp)).trans hA.r15,
    bd1.cf.df.trans h.df, fun p hp => ?_, kb,
    ColsP.keep h hA.cols (fun j hj => qO.word hf1 hX (by omega)) (fun x hx => pO.word hf1 hX (by omega)), bd1,
    hA.t7.keep (fun _ => hl1 _) hk01, hA.t7d⟩
  · rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ b_si]
    apply BitVec.eq_of_toNat_eq
    show (UnOp.apply .trunc .W32 (Labels.label X86.Code.F.New_call_7.sym).toBitVec).toNat = _
    simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
    omega
  · rcases List.mem_append.mp hp with hp | hp
    · exact cf1.words p (List.mem_append_right _ (List.mem_append_left _ hp))
    simp only [LFn, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cf1.words _ (List.mem_append_right _ (List.mem_append_right _ (by simp [LW])))
    · exact cf1.words _ (List.mem_append_right _ (List.mem_append_right _ (by simp [LW])))
    · exact cf1.words _ (List.mem_append_right _ (List.mem_append_right _ (by simp [LW])))
    · exact cf1.words _ (List.mem_append_right _ (List.mem_append_right _ (by simp [LW])))
    · exact cf1.words _ (List.mem_append_right _ (List.mem_append_right _ (by simp [LW])))
    · exact cf1.words _ (List.mem_append_right _ (List.mem_append_right _ (by simp [LW])))
    · rw [wd 136 (by decide), b144]; exact hbx
    · rw [wd 144 (by decide), b152]; exact hax
    · rw [wd 264 (by decide), b272]; exact pt 400
    · rw [wd 272 (by decide), b280]; exact pt 432
    · rw [wd 280 (by decide), b288]; exact pt 240
    · rw [wd 288 (by decide), b296]; exact hax

end

end

end X86.Pilot.LayoutBuild
