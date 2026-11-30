module

public import X86.Pilot.ConstraintsProvePoly4
public import X86.Pilot.ConstraintsProveSmpAt
import all X86.Pilot.ConstraintsProveWalksF
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: the challenge, the next claim and `u` (618 to 634)

Walk `w618`: `sample(ps)`, the challenge `r` in RDX:RAX (`SmpAt`: the round's sends and the sample complete the round,
`cont_round`); `w620`: `r` kept in RBX and R12, `poly_eval(h, 4, r)` (the next claim); `w627`: the claim at 96 and
128, `field::mul(u, r)` (the next `u`). `A634`: the products' result before `chi[m] = r` and the binds.
-/

namespace X86.Pilot.ConstraintsProvePoly5

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProvePolyKit X86.Pilot.ConstraintsProveLen X86.Pilot.ConstraintsProvePolyDefs
open X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveAccum2 (xorB pair_lohi)
open X86.Pilot.ConstraintsProveAccum3 (env0)
open X86.Pilot.ConstraintsProveAccumDefs (after_mul)
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.ConstraintsProveWalksF (w618 w618_ok w620 w620_ok w627 w627_ok)
open X86.Pilot.StackOpenDefs (at' psOf)

@[expose] public section

theorem w128_at {d : DataMem} {m : MachineData} {o : Nat} {x : V} (h8 : word d (fa m (o + 8)) = FieldPowers.hi x)
    (h0 : word d (fa m o) = FieldPowers.lo x) : word128 d (fa m o) = x := by
  show pair (word d (fa m o + BitVec.ofNat 64 8)) (word d (fa m o)) = x
  rw [fa_add, h8, h0, pair_lohi]

theorem list4 : ∀ (l : List V), l.length = 4 → l = [l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0]
  | [_, _, _, _], _ => rfl

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **The next claim and `u`** (634), the challenge `r`: `u r` in RDX:RAX, `r` in R12:RBX, the variable in R15, `h`'s
address in R14; the next claim at 96 and 128; the rest from the next round. -/
structure A634 (k K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (r : V) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 634)
  bd : Body K m st
  lt : j < nOf m
  regs : [reg st.data .rax, reg st.data .rdx, reg st.data .rbx, reg st.data .r12, reg st.data .r15] =
    [FieldPowers.lo (nextOf m j s r).u, FieldPowers.hi (nextOf m j s r).u, FieldPowers.lo r, FieldPowers.hi r,
      BitVec.ofNat 64 (mOf m j)]
  r14 : reg st.data .r14 = fa m 520
  ws : WordsAt st.data.dmem (G m) (wsN m tp ++ [(192, BitVec.ofNat 64 (mOf m j)),
    (680, BitVec.ofNat 64 (16 * mOf m j))] ++ [(64, FieldPowers.lo (eq0 m j)), (24, FieldPowers.hi (zmOf m j))] ++
    eW 96 128 (nextOf m j s r).claim)
  rd : InRounds K m tp st.data.dmem (tabsAt m j s (nA m)) (fun _ => mOf m j) (fun _ => 2 ^ (nOf m - j))
    (shrink s.eqr) s.chi
  cont : Cont (whole m) (s0 m) (restR (zetaOf m) (mOf m j) (nextOf m j s r)) (psAt m st.data.dmem)

/-- The environment of a walk from the frame with `h`'s address in R14. -/
theorem env14 (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) (h14 : reg st.data .r14 = fa m 520)
    (ret : BitVec 64) : Match (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) ret)
      ((init [832] [(.r14, .ptr 0 552), (.rsp, .ptr 0 32)]).withAlign 0 5) st.data := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  have h0 : Match (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) ret)
      (init [832] [(.r14, .ptr 0 552), (.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h14.trans ((r0_add m 520).symm.trans (eval_ptr rfl 552).symm),
      (hB.rsp.trans (r0_32 m).symm).trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
  refine h0.withAlign (r := 0) (k := 5) ?_
  rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega

def lim1 : List (Nat × Nat × Nat) := [(0, 24, 32)]
def lim3 : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 128, 136), (0, 160, 168)]

/-- The words `A618` fixes, `h` among them. -/
def ws618 (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) : List (Nat × BitVec 64) :=
  wsN m tp ++ [(192, BitVec.ofNat 64 (mOf m j)), (680, BitVec.ofNat 64 (16 * mOf m j))] ++
    eW 40 32 (pO m j s).2.2 ++ [(64, FieldPowers.lo (eq0 m j)), (24, FieldPowers.hi (zmOf m j))] ++ wsH m j s

/-- **618 to 634**: the challenge sampled, the next claim and `u`. -/
theorem from618 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc D m) {tp : BitVec 64} {j : Nat}
    {s : RS} {st : MachineState} (h : A618 k K m tp j s st) :
    Eventually stepX (fun st' => ∃ r, A634 k K m tp j s r st') st := by
  have hB := h.bd
  have w0 : ∀ o v, (o, v) ∈ ws618 m tp j s → word st.data.dmem (fa m o) = v := fun o v hv => h.ws _ hv
  have e1 : nOf m - j = mOf m j + 1 := by have := h.lt; unfold mOf; omega
  obtain ⟨σ, hc0, hr0⟩ := h.cont
  rw [e1] at hc0
  -- Walk `w618` and `sample`.
  obtain ⟨hwf, -, -⟩ := env0 hpre hB (Host.addrOf (k + 620)).toBitVec
  have hm := env14 hpre hB h.r14 (Host.addrOf (k + 620)).toBitVec
  ok_split w618_ok with kp1 di1 sp1 r141 _ra1 ww1 _rg1
  refine walk_then hp w618 hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have kp : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15],
      reg d1 q = reg st.data q := fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
  have hf1 : SameOutside st.data.dmem d1.dmem (Xof m lim1) := frR hm1 hwf ww1 (r := 0) rfl (by decide)
  have hX1 : ∀ q, Xof m lim1 q → Lo K m q := fun q hq => xof_lo hpre (by decide) hq
  have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
  have hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 24)
  have hdi : reg d1 .rdi = psP m := (hm1.regs .rdi _ di1).trans h.rbx
  refine call_leaf hpc1 hc.smp (smp_pre hpre hB hf1 hX1 hk1 hsp1 hdi) fun st2 hpc2 hsp2 hq2 => ?_
  have hS : SmpAt K m st (Xof m lim1) d1 st2.data :=
    ⟨hf1, hX1, hk1, hsp1, hm1.df, kp .rbp (by simp), hdi, hsp2, hq2⟩
  have hB2 : Body K m st2 := hS.body hpre hB st2.pc
  have cs2 : ∀ q, calleeSaved q = true → reg st2.data q = reg d1 q := hq2.2.2.2.1
  -- The challenge.
  generalize hr : pair (reg st2.data .rdx) (reg st2.data .rax) = r
  have hrl : reg st2.data .rax = FieldPowers.lo r := by rw [← hr]; exact (BitVec.extractLsb'_append64_lo _ _).symm
  have hrh : reg st2.data .rdx = FieldPowers.hi r := by rw [← hr]; exact (BitVec.extractLsb'_append64_hi _ _).symm
  have hc2 : Cont (whole m) (s0 m) (restR (zetaOf m) (mOf m j) (nextOf m j s r)) (psAt m st2.data.dmem) := by
    have := cont_round hc0 hr0 (hS.runs hpre hB)
    rw [hr] at this
    exact this
  have hR2 := hS.rounds hpre hB (fun q hq => (lo_avoid hpre (by decide) hq).2) h.rd (fun _ hr => pow_dvd8 hr)
  have k2 : ∀ o v, (o, v) ∈ ws618 m tp j s → missW lim1 o = true → o + 8 ≤ 800 →
      word st2.data.dmem (fa m o) = v := fun o v hv hm ho =>
    (hS.word hpre hB ho).trans ((kw hpre hf1 ho hm).trans (w0 o v hv))
  -- Walk `w620` and `poly_eval`.
  obtain ⟨hwf3, -, -⟩ := env0 hpre hB2 (Host.addrOf (k + 627)).toBitVec
  have hm3 := env14 hpre hB2 (by
    rw [cs2 .r14 rfl, show reg d1 .r14 = _ from hm1.regs .r14 _ r141]
    exact (eval_ptr rfl 552).trans (r0_add m 520)) (Host.addrOf (k + 627)).toBitVec
  ok_split w620_ok with kp3 bx3 cx3 dx3 si3 di3 sp3 r123 r143 _ra3 ww3 _rg3
  refine walk_then hp w620 hwf3 (by walk_ret) hpc2 hm3 ⟨fun ⟨d3, pc3⟩ ⟨hm3', _, hpc3⟩ => ?_, trivial⟩
  have kp3' : ∀ q ∈ [Reg64.rax, .rbp, .r8, .r9, .r10, .r11, .r13, .r15], reg d3 q = reg st2.data q :=
    fun q hq => hm3'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp3 q hq))
  have hf3 : SameOutside st2.data.dmem d3.dmem (Xof m lim1) := frR hm3' hwf3 ww3 (r := 0) rfl (by decide)
  have hk3 : Kept st2.data.dmem d3.dmem := hm3'.kept hwf3
  have hsp3 : rspOf d3 = R0 m + BitVec.ofNat 64 24 := (hm3'.regs .rsp _ sp3).trans (eval_ptr rfl 24)
  obtain ⟨hP3, hQ3⟩ := pe_call hpre hB2 hf3 hX1 hk3 hsp3
    ((hm3'.regs .rdi _ di3).trans ((eval_ptr rfl 552).trans (r0_add m 520))) ((hm3'.regs .rsi _ si3).trans rfl)
  have hw3 : ∀ o v, (o, v) ∈ wsH m j s → word d3.dmem (fa m o) = v := fun o v hv => by
    have hv' : (o, v) ∈ ws618 m tp j s := by simp only [ws618, List.mem_append]; exact .inr hv
    have hm' : missW lim1 o = true ∧ o + 8 ≤ 800 := by
      simp only [wsH, eW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc,
        Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        exact ⟨by decide, by decide⟩
    exact (kw hpre hf3 hm'.2 hm'.1).trans (k2 o v hv' hm'.1 hm'.2)
  have hco : (List.range 4).map (fun i => word128 d3.dmem (fa m 520 + BitVec.ofNat 64 (16 * i))) =
      hOf (zetaOf m) (mOf m j) s := by
    rw [list4 (hOf (zetaOf m) (mOf m j) s) (by rw [hOf_eq]; rfl)]
    show [word128 d3.dmem (fa m 520 + BitVec.ofNat 64 (16 * 0)), word128 d3.dmem (fa m 520 + BitVec.ofNat 64 (16 * 1)),
      word128 d3.dmem (fa m 520 + BitVec.ofNat 64 (16 * 2)), word128 d3.dmem (fa m 520 + BitVec.ofNat 64 (16 * 3))] = _
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [fa_add] <;>
      exact w128_at (hw3 _ _ (by simp [wsH, eW])) (hw3 _ _ (by simp [wsH, eW]))
  have hpt : pair (reg d3 .rcx) (reg d3 .rdx) = r := by
    rw [show reg d3 .rcx = _ from hm3'.regs .rcx _ cx3, show reg d3 .rdx = _ from hm3'.regs .rdx _ dx3]
    exact hr
  refine call_leaf hpc3 hc.pe hP3 fun st4 hpc4 hsp4 hq4 => ?_
  obtain ⟨hd4, hsv4, hcl⟩ := hQ3 st4.data hq4
  rw [hco, hpt] at hcl
  obtain ⟨hB4, hf4, hk4⟩ := after_mul (pc := st4.pc) hpre hB2 (by decide) hf3 hk3 hm3'.df hsp3
    (kp3' .rbp (by simp)) hd4 hsv4 hsp4
  have cs4 : ∀ q, calleeSaved q = true → reg st4.data q = reg d3 q := hsv4.1
  -- Walk `w627` and `field::mul`.
  obtain ⟨hwf5, -, ld5⟩ := env0 hpre hB4 (Host.addrOf (k + 634)).toBitVec
  have hm5 := env14 hpre hB4 (by
    rw [cs4 .r14 rfl, show reg d3 .r14 = _ from hm3'.regs .r14 _ r143]
    exact (eval_ptr rfl 552).trans (r0_add m 520)) (Host.addrOf (k + 634)).toBitVec
  ok_split w627_ok with kp5 cx5 dx5 si5 di5 sp5 r145 _ra5 m160 m128 ww5 rg5
  refine walk_then hp w627 hwf5 (by walk_ret) hpc4 hm5 ⟨fun ⟨d5, pc5⟩ ⟨hm5', _, hpc5⟩ => ?_, trivial⟩
  have kp5' : ∀ q ∈ [Reg64.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15], reg d5 q = reg st4.data q :=
    fun q hq => hm5'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp5 q hq))
  have hf5 : SameOutside st4.data.dmem d5.dmem (Xof m lim3) := frR hm5' hwf5 ww5 (r := 0) rfl (by decide)
  have hk5 : Kept st4.data.dmem d5.dmem := hm5'.kept hwf5
  have hsp5 : rspOf d5 = R0 m + BitVec.ofNat 64 24 := (hm5'.regs .rsp _ sp5).trans (eval_ptr rfl 24)
  have hX5 : ∀ q, Xof m lim3 q → Lo K m q := fun q hq => xof_lo hpre (by decide) hq
  obtain ⟨hP5, hQ5⟩ := mul_call hpre hB4 hf5 hX5 hk5 hsp5
  have k4 : ∀ o v, (o, v) ∈ ws618 m tp j s → missW lim1 o = true → o + 8 ≤ 800 →
      word st4.data.dmem (fa m o) = v := fun o v hv hm ho => (kw hpre hf4 ho hm).trans (k2 o v hv hm ho)
  have hrbx : reg st4.data .rbx = FieldPowers.lo r := by
    rw [cs4 .rbx rfl, show reg d3 .rbx = _ from hm3'.regs .rbx _ bx3]; exact hrl
  have hr12 : reg st4.data .r12 = FieldPowers.hi r := by
    rw [cs4 .r12 rfl, show reg d3 .r12 = _ from hm3'.regs .r12 _ r123]; exact hrh
  have pa5 : pair (reg d5 .rsi) (reg d5 .rdi) = (pO m j s).2.2 := by
    rw [show reg d5 .rsi = _ from hm5'.regs .rsi _ si5, show reg d5 .rdi = _ from hm5'.regs .rdi _ di5]
    show pair ((Sym.load 0 (32 + 32) 8).eval _) ((Sym.load 0 (40 + 32) 8).eval _) = _
    rw [ld5 32 (by decide), ld5 40 (by decide),
      k4 32 (FieldPowers.hi (pO m j s).2.2) (by simp [ws618, eW]) (by decide) (by decide),
      k4 40 (FieldPowers.lo (pO m j s).2.2) (by simp [ws618, eW]) (by decide) (by decide), pair_lohi]
  have pb5 : pair (reg d5 .rcx) (reg d5 .rdx) = r := by
    rw [show reg d5 .rcx = _ from hm5'.regs .rcx _ cx5, show reg d5 .rdx = _ from hm5'.regs .rdx _ dx5]
    show pair (reg st4.data .r12) (reg st4.data .rbx) = _
    rw [hrbx, hr12, pair_lohi]
  refine call_leaf hpc5 hc.mul hP5 fun st6 hpc6 hsp6 hq6 => ?_
  obtain ⟨hd6, hax6, hdx6, hsv6⟩ := hQ5 st6.data hq6
  rw [pa5, pb5] at hax6 hdx6
  obtain ⟨hB6, hf6, hk6⟩ := after_mul (pc := st6.pc) hpre hB4 (by decide) hf5 hk5 hm5'.df hsp5
    (kp5' .rbp (by simp)) hd6 hsv6 hsp6
  have cs6 : ∀ q, calleeSaved q = true → reg st6.data q = reg d5 q := hsv6.1
  have e5 : ∀ o, o + 8 ≤ 800 → word st6.data.dmem (fa m o) = (loadSym w627.S0.mem 0 (o + 32) 8).eval
      (Env.ofMachine st4.data [(R0 m, 832)] (fun _ => 0) (Host.addrOf (k + 634)).toBitVec) := fun o ho => by
    rw [hd6, ← r0_add]
    exact hm5'.word hwf5 (r := 0) (sz := 832) (by rw [rg5]; rfl) rfl (by omega)
  refine .done _ ⟨r, hpc6, hB6, h.lt, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.cons.injEq, and_true]
    refine ⟨hax6, hdx6, ?_, ?_, ?_⟩
    · rw [cs6 .rbx rfl, kp5' .rbx (by simp)]; exact hrbx
    · rw [cs6 .r12 rfl, kp5' .r12 (by simp)]; exact hr12
    · rw [cs6 .r15 rfl, kp5' .r15 (by simp), cs4 .r15 rfl, kp3' .r15 (by simp), cs2 .r15 rfl, kp .r15 (by simp)]
      exact h.r15
  · rw [cs6 .r14 rfl, show reg d5 .r14 = _ from hm5'.regs .r14 _ r145]
    exact (eval_ptr rfl 552).trans (r0_add m 520)
  · have kk : ∀ o v, (o, v) ∈ ws618 m tp j s → missW lim1 o = true → missW lim3 o = true → o + 8 ≤ 800 →
        word st6.data.dmem (fa m o) = v := fun o v hv h1 h3 ho => (kw hpre hf6 ho h3).trans (k4 o v hv h1 ho)
    rintro ⟨o, v⟩ hp
    show word st6.data.dmem (fa m o) = v
    simp only [wsN, eW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    rotate_right 2
    · show word st6.data.dmem (fa m 96) = _
      rw [e5 96 (by decide), m128]
      show reg st4.data .rax = _
      exact (BitVec.extractLsb'_append64_lo _ _).symm.trans (congrArg FieldPowers.lo hcl)
    · show word st6.data.dmem (fa m 128) = _
      rw [e5 128 (by decide), m160]
      show reg st4.data .rdx = _
      exact (BitVec.extractLsb'_append64_hi _ _).symm.trans (congrArg FieldPowers.hi hcl)
    all_goals exact kk _ _ (by simp [ws618, wsN, wsH, eW]) (by decide) (by decide) (by decide)
  · have hR4 := inRounds_walk hpre hR2 (fun _ hr => pow_dvd8 hr) (by decide) hf4 hk4 hB2.psSt
    exact inRounds_walk hpre hR4 (fun _ hr => pow_dvd8 hr) (by decide) hf6 hk6 hB4.psSt
  · show Cont _ _ _ (psAt m st6.data.dmem)
    rw [ps_lo hB4 hf6 fun q hq => xof_lo hpre (by decide) hq, ps_lo hB2 hf4 fun q hq => xof_lo hpre (by decide) hq]
    exact hc2

end

end

end X86.Pilot.ConstraintsProvePoly5
