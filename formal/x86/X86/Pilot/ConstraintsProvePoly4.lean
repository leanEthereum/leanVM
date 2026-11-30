module

public import X86.Pilot.ConstraintsProvePoly3
public import X86.Pilot.ConstraintsProveArpAt
import all X86.Pilot.ConstraintsProveWalksE
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: the round polynomial sent (591 to 618)

Walk `w591`: `h = [h_0, h_1, h_2, h_3]` written at frame 520 (`h_1 = claim + h_2 + h_3`), `add_round_poly(ps, h, 4,
false)`: the coefficients but `h_1` sent (`arp_ps`, a run of `Mv.sendAll` from the round's rest).
-/

namespace X86.Pilot.ConstraintsProvePoly4

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProvePolyKit X86.Pilot.ConstraintsProveLen X86.Pilot.ConstraintsProvePolyDefs
open X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveAccum2 (xorB pair_lohi)
open X86.Pilot.ConstraintsProveAccum3 (env0)
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.ConstraintsProveWalksE (w591 w591_ok)
open X86.Pilot.StackOpenDefs (at' psOf)

@[expose] public section

/-- `h_1 = claim + h_2 + h_3` with `h_2 = x + h_3`: `x + claim`. -/
theorem h1_alg (c x q : V) : c ^^^ (x ^^^ q) ^^^ q = x ^^^ c := by
  rw [BitVec.xor_assoc, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.xor_comm]

/-- `h`'s coefficients. -/
theorem h_vals (m : MachineData) (j : Nat) (s : RS) :
    (hOf (zetaOf m) (mOf m j) s).getD 0 0 = mulE (eq0 m j) (p01 m j s).1 ∧
    (hOf (zetaOf m) (mOf m j) s).getD 1 0 = mulE (eq0 m j) (pO m j s).1.2 ^^^ (p01 m j s).1 ^^^ (p01 m j s).2 ^^^
      s.claim ∧
    (hOf (zetaOf m) (mOf m j) s).getD 2 0 = h2Of m j s ∧ (hOf (zetaOf m) (mOf m j) s).getD 3 0 = (pO m j s).1.2 := by
  rw [hOf_eq]
  refine ⟨rfl, ?_, rfl, rfl⟩
  show s.claim ^^^ h2Of m j s ^^^ (pO m j s).1.2 = _
  unfold h2Of
  exact h1_alg _ _ _

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

def lim4 : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 552, 616)]

/-- **591 to 618**: `h` written at 520, `add_round_poly(ps, h, 4, false)`. -/
theorem from591 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc D m) {tp : BitVec 64} {j : Nat}
    {s : RS} {st : MachineState} (h : A591 k K m tp j s st) : Eventually stepX (A618 k K m tp j s) st := by
  have hB := h.bd
  have hrg := h.regs
  simp only [List.cons.injEq, and_true] at hrg
  obtain ⟨ax0, dx0, r130, bx0, r140, r120, r150⟩ := hrg
  have w0 : ∀ o v, (o, v) ∈ wsP m tp j s → word st.data.dmem (fa m o) = v := fun o v hv => h.ws _ hv
  have e1 : nOf m - j = mOf m j + 1 := by have := h.lt; unfold mOf; omega
  have hcont := h.cont
  rw [e1] at hcont
  obtain ⟨hwf, hm, ld⟩ := env0 hpre hB (Host.addrOf (k + 618)).toBitVec
  ok_split w591_ok with kp1 ax1 bx1 cx1 dx1 si1 di1 sp1 r141 _ra1 m608 m600 m592 m584 m576 m568 m560 m552 ww1 rg1
  refine walk_then hp w591 hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have kp : ∀ q ∈ [Reg64.rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15], reg d1 q = reg st.data q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
  have hf1 : SameOutside st.data.dmem d1.dmem (Xof m lim4) := frR hm1 hwf ww1 (r := 0) rfl (by decide)
  have hX : ∀ q, Xof m lim4 q → Lo K m q := fun q hq => xof_lo hpre (by decide) hq
  have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
  have hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 24)
  have h312 : (Sym.load 0 344 8).eval (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0)
      (Host.addrOf (k + 618)).toBitVec) = psP m := (ld 312 (by decide)).trans (h.rd.ws (312, psP m) (by simp [wsS]))
  have hdi : reg d1 .rdi = psP m := (hm1.regs .rdi _ di1).trans h312
  have hsi : reg d1 .rsi = fa m 520 := (hm1.regs .rsi _ si1).trans ((eval_ptr rfl 552).trans (r0_add m 520))
  have hdx : reg d1 .rdx = BitVec.ofNat 64 4 := (hm1.regs .rdx _ dx1).trans rfl
  have hcx : reg d1 .rcx = 0 := (hm1.regs .rcx _ cx1).trans rfl
  have hfit : lenAt st.data.dmem (at' (psP m) 232) + 4 < 2 ^ 58 := by
    have a := cont_fit (airs := airsOf m) hcont
    have b := hpre.sfit
    have c := stream_len st.data.dmem (psP m)
    have e := stream_len m.dmem (psP m)
    unfold psAt at a; unfold s0 at a
    omega
  have hP : RoundPoly.Pre d1 := arp_pre hpre hB hf1 hX hk1 hsp1 hm1.df hdi hsi hdx hcx hfit
  -- `h` at 520 after the walk.
  have e3 : ∀ o, o + 8 ≤ 800 → word d1.dmem (fa m o) = (loadSym w591.S0.mem 0 (o + 32) 8).eval
      (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) (Host.addrOf (k + 618)).toBitVec) := fun o ho => by
    rw [← r0_add]
    exact hm1.word hwf (r := 0) (sz := 832) (by rw [rg1]; rfl) rfl (by omega)
  obtain ⟨v0, v1, v2, v3⟩ := h_vals m j s
  have hw : ∀ o v, (o, v) ∈ wsH m j s → word d1.dmem (fa m o) = v := by
    intro o v hp
    simp only [wsH, eW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc,
      Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · rw [e3 520 (by decide), m552, v0]
      exact (ld 88 (by decide)).trans (w0 _ _ (by simp [wsP, eW]))
    · rw [e3 528 (by decide), m560, v0]
      exact (ld 120 (by decide)).trans (w0 _ _ (by simp [wsP, eW]))
    · rw [e3 536 (by decide), m568, v1]
      show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (reg st.data .rax)
        (reg st.data .r13)) ((Sym.load 0 (16 + 32) 8).eval _)) ((Sym.load 0 (96 + 32) 8).eval _) = _
      rw [xorB, xorB, xorB, ld 16 (by decide), ld 96 (by decide), ax0, r130,
        w0 16 (FieldPowers.lo (p01 m j s).2) (by simp [wsP, eW]), w0 96 (FieldPowers.lo s.claim) (by simp [wsP, eW]),
        lo_xor, lo_xor, lo_xor]
    · rw [e3 544 (by decide), m576, v1]
      show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (reg st.data .rdx)
        (reg st.data .rbx)) ((Sym.load 0 (736 + 32) 8).eval _)) ((Sym.load 0 (128 + 32) 8).eval _) = _
      rw [xorB, xorB, xorB, ld 736 (by decide), ld 128 (by decide), dx0, bx0,
        w0 736 (FieldPowers.hi (p01 m j s).2) (by simp [wsP, eW]), w0 128 (FieldPowers.hi s.claim) (by simp [wsP, eW]),
        hi_xor, hi_xor, hi_xor]
    · rw [e3 552 (by decide), m584, v2]
      show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (reg st.data .rax)
        (reg st.data .r13)) ((Sym.load 0 (16 + 32) 8).eval _)) (reg st.data .r14) = _
      rw [xorB, xorB, xorB, ld 16 (by decide), ax0, r130, r140,
        w0 16 (FieldPowers.lo (p01 m j s).2) (by simp [wsP, eW]), h2Of, lo_xor, lo_xor, lo_xor]
    · rw [e3 560 (by decide), m592, v2]
      show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (reg st.data .rdx)
        (reg st.data .rbx)) ((Sym.load 0 (736 + 32) 8).eval _)) (reg st.data .r12) = _
      rw [xorB, xorB, xorB, ld 736 (by decide), dx0, bx0, r120,
        w0 736 (FieldPowers.hi (p01 m j s).2) (by simp [wsP, eW]), h2Of, hi_xor, hi_xor, hi_xor]
    · rw [e3 568 (by decide), m600, v3]; exact r140
    · rw [e3 576 (by decide), m608, v3]; exact r120
  have he : ∀ t ∈ [0, 2, 3], RoundPoly.elemAt d1 t = [FieldPowers.lo ((hOf (zetaOf m) (mOf m j) s).getD t 0),
      FieldPowers.hi ((hOf (zetaOf m) (mOf m j) s).getD t 0)] := by
    intro t ht
    have hx : RoundPoly.xsP d1 = fa m 520 := hsi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    have r2 : List.range 2 = [0, 1] := rfl
    rcases ht with rfl | rfl | rfl <;>
      simp only [RoundPoly.elemAt, elem, hx, fa_add, r2, List.map_cons, List.map_nil, List.cons.injEq, and_true] <;>
      exact ⟨hw _ _ (by simp [wsH, eW]), hw _ _ (by simp [wsH, eW])⟩
  refine call_leaf hpc1 hc.arp hP fun st2 hpc2 hsp2 hq2 => ?_
  have hA : ArpAt K m st (Xof m lim4) d1 st2.data :=
    ⟨hf1, hX, hk1, hsp1, hm1.df, kp .rbp (by simp), hdi, hP, hsp2, hq2⟩
  have hsv := hq2.2.2.2.2.2.2.2
  have hg : (psAt m st.data.dmem).ground = none := cont_ground hcont
  have hps2 := hA.ps hpre hB (x := (hOf (zetaOf m) (mOf m j) s).getD 0 0) (y := (hOf (zetaOf m) (mOf m j) s).getD 2 0)
    (z := (hOf (zetaOf m) (mOf m j) s).getD 3 0) (by unfold RoundPoly.nOf; rw [hdx]; rfl)
    (by unfold RoundPoly.eqOf; rw [hcx]; decide) (he 0 (by simp)) (he 2 (by simp)) (he 3 (by simp))
  refine .done _ ⟨hpc2, hA.body hpre hB st2.pc, h.lt, ?_, ?_, ?_, ?_,
    hA.rounds hpre hB (fun q hq => (lo_avoid hpre (by decide) hq).2) h.rd (fun _ hr => pow_dvd8 hr),
    ⟨psAt m st.data.dmem, h.cont, ?_⟩⟩
  · rw [hsv.1 .rbx rfl, show reg d1 .rbx = _ from hm1.regs .rbx _ bx1]; exact h312
  · rw [hsv.1 .r14 rfl, show reg d1 .r14 = _ from hm1.regs .r14 _ r141]
    exact (eval_ptr rfl 552).trans (r0_add m 520)
  · rw [hsv.1 .r15 rfl, kp .r15 (by simp), r150]
  · intro p hp
    show word st2.data.dmem (fa m p.1) = p.2
    rw [hA.word hpre hB (o := p.1) ?_]
    · rcases List.mem_append.mp hp with hp | hp
      · simp only [wsN, eW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact (kw hpre hf1 (by dsimp only; decide) (by dsimp only; decide)).trans (w0 _ _ (by simp [wsP, wsN, eW]))
      · exact hw p.1 p.2 hp
    · simp only [wsN, wsH, eW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only; decide)
  · rw [hps2]
    exact StackOpenSpec.runs_sendAll _ hg

end

end

end X86.Pilot.ConstraintsProvePoly4
