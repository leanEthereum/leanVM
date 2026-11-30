module

public import X86.Pilot.ConstraintsProveAccumDefs
public import X86.Pilot.ConstraintsProveWalksU
import all X86.Pilot.ConstraintsProveWalksD
import all X86.Pilot.ConstraintsProveWalksU
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: a table's message accumulated, 406 to 413

Walk `w406u`: the quadratic coefficient stored at 640 and 152, the buffer freed when frame 56 is nonzero.
-/

namespace X86.Pilot.ConstraintsProveAccum1

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveAccumDefs X86.Pilot.ConstraintsProveWalksU X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveWalksD (S406)
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- Frame words through writes keeping the words at their offsets. -/
theorem wordsAt_os {d d' : DataMem} {B : BitVec 64} {ws : List (Nat × BitVec 64)} (h : WordsAt d B ws)
    {os : List Nat} (hos : ws.map Prod.fst = os)
    (hk : ∀ o ∈ os, word d' (B + BitVec.ofNat 64 o) = word d (B + BitVec.ofNat 64 o)) : WordsAt d' B ws :=
  fun p hp => (hk p.1 (hos ▸ List.mem_map_of_mem hp)).trans (h p hp)

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- The offsets of `wsA`. -/
def osA : List Nat := [160, 624, 24, 64, 88, 120, 192, 272, 632, 664, 672, 680, 16, 736, 296, 304, 40, 32, 96, 128]
def osM : List Nat := [656, 288, 144, 136, 112, 104, 648]

/-- **406 to 413**: the quadratic coefficient stored, the buffer freed. -/
theorem toA413 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc D m) {tp : BitVec 64} {j : Nat}
    {s : RS} {t : Nat} {st : MachineState} (h : C406 k K m tp j s t st) :
    Eventually stepX (A413 k K m tp j s t) st := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hB := h.bd
  have hn32 := hpre.n32
  have htl := h.tl
  have hT : (tp, 72 * nA m) ∈ blks m st.data.dmem tp := by simp [blks]
  have htn : tp.toNat + 72 * nA m ≤ 2 ^ 64 := (h.rd.hp.map _ hT).2
  have e2 : (tabA tp t).toNat = tp.toNat + 72 * t := toNat_add_ofNat _ _ (by omega)
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  obtain ⟨m1, n1⟩ := part_ok (B := tp) (N := 72 * nA m) (b := tabA tp t) (n := 72) (h.rd.hp.map _ hT).1 htn
    (Kept.refl _) (by omega) (by omega)
  have hS2 : Apart tp (72 * nA m) (W K m) (stack + K + 8) :=
    blk_wr h.rd.hp hT (w := Stack K m) (by simp [wrL]) (by show 72 * nA m ≠ 0; omega)
      (by show stack + K + 8 ≠ 0; omega)
  have a01 : Apart (R0 m) 832 (tabA tp t) 72 := by unfold Apart at hS2 ⊢; rw [e2]; omega
  let E := Env.ofMachine st.data [(R0 m, 832), (tabA tp t, 72)] (fun _ => 0) (Host.addrOf (k + 413)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, n1⟩, trivial⟩
    (List.Pairwise.cons (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact a01)
      (List.pairwise_singleton _ _))
  have hm : Match E S406 st.data := by
    have h0 : Match E (init [832, 72] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans ((eval_ptr rfl 32).trans (r0_32 m)).symm, trivial⟩
        trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
    · rw [Env.base_eq (b := tabA tp t) (n := 72) rfl]; exact h.r12.trans (BitVec.add_zero _).symm
  have h8 : ∀ i, 8 < (fun _ : Nat => 2 ^ (nOf m - j)) i → 8 ∣ (fun _ : Nat => 2 ^ (nOf m - j)) i :=
    fun _ hr => pow_dvd8 hr
  have hacc := h.acc
  simp only [List.cons.injEq, and_true] at hacc
  obtain ⟨a14, abx, a15, a13, asi, adx⟩ := hacc
  ok_split w406u_ok with cs0 _kp0 sp0 w0a w0b ww0 rg0 cs1 kp1 sp1 _ra1 w1a w1b ww1 rg1
  -- The quadratic coefficient's words, written by either leaf.
  have hwq : ∀ (S : SState) (d1 : MachineData), Match E S d1 → loadSym S.mem 0 184 8 = .reg .rdx →
      loadSym S.mem 0 672 8 = .reg .rsi → S.regions = [832, 72] →
      WordsAt d1.dmem (G m) (eW 640 152 (sumsOf m j s t).2.2) := by
    intro S d1 hm1 l1 l2 hrg p hp
    simp only [eW, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have hw := hm1.word hwf (r := 0) (sz := 832) (o := 640 + 32) (by rw [hrg]; rfl) rfl (by decide)
      rw [r0_add, l2] at hw
      exact hw.trans asi
    · have hw := hm1.word hwf (r := 0) (sz := 832) (o := 152 + 32) (by rw [hrg]; rfl) rfl (by decide)
      rw [r0_add, l1] at hw
      exact hw.trans adx
  refine walk_then hp w406u hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- No buffer: on to 413.
    simp only [Stop.Ok] at hpc1
    have hf1 : SameOutside st.data.dmem d1.dmem (Xof m [(0, 184, 192), (0, 672, 680)]) :=
      frR hm1 hwf ww0 (r := 0) rfl (by decide)
    have hL : ∀ q, Xof m [(0, 184, 192), (0, 672, 680)] q → Lo K m q := fun q hq => xof_lo hpre (by decide) hq
    have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
    have hsp1 : rspOf d1 = G m := (hm1.regs .rsp _ sp0).trans ((eval_ptr rfl 32).trans (r0_32 m))
    have hcs : ∀ q, calleeSaved q = true → reg d1 q = reg st.data q := fun q hq => hm1.calleeSaved cs0 q hq
    refine .done _ ⟨hpc1, body_lo hpre hB hf1 hL hk1 hm1.df hsp1 ((hcs .rbp rfl).trans hB.rbp), h.lt, h.tl,
      h.joins, (hcs .r12 rfl).trans h.r12, ?_, wordsAt_miss hpre h.ws hf1 (os := osA) rfl (by decide),
      wordsAt_miss hpre h.wm hf1 (os := osM) rfl (by decide), hwq _ d1 hm1 w0a w0b rg0, ?_,
      inRounds_walk hpre h.rd h8 (by decide) hf1 hk1 hB.psSt, ?_⟩
    · rw [hcs .r14 rfl, hcs .rbx rfl, hcs .r15 rfl, hcs .r13 rfl, a14, abx, a15, a13]
    · rw [show word d1.dmem (fa m 80) = word st.data.dmem (fa m 80) from
        word_congr fun _ hi => hf1 _ (miss_word hpre (o := 80) (by decide) (by decide) hi)]
      exact h.first
    · have hps : psAt m d1.dmem = psAt m st.data.dmem :=
        StackOpenPs.psOf_congr fun q hq => hf1 q fun hx => hB.psSt q hq (hL q hx)
      show Cont _ _ _ (psAt m d1.dmem)
      rw [hps]; exact h.cont
  · -- The buffer freed.
    have hcd : CmpOp.apply .eq .W64 ((Sym.load 0 88 8).eval E) (BitVec.ofNat 64 0) = false := hc1.1
    have hl56 : (Sym.load 0 88 8).eval E = word st.data.dmem (fa m 56) := by
      rw [show (Sym.load 0 88 8).eval E = E.load 0 (56 + 32) 8 from rfl, load_eq (r := 0) rfl m0 (by decide),
        r0_add]
    rw [hl56] at hcd
    have hne : word st.data.dmem (fa m 56) ≠ 0 := fun h0 => by rw [h0] at hcd; exact absurd hcd (by decide)
    have hbuf := h.buf hne
    have hr0 : (reg st.data .rdi, 48 * blocksOf (mOf m j)).2 ≠ 0 := by
      show 48 * blocksOf (mOf m j) ≠ 0; have := blocks_pos (mOf m j); omega
    have hf1 : SameOutside st.data.dmem d1.dmem (Xof m [(0, 24, 32), (0, 184, 192), (0, 672, 680)]) :=
      frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hX : ∀ q, Xof m [(0, 24, 32), (0, 184, 192), (0, 672, 680)] q → Lo K m q :=
      fun q hq => xof_lo hpre (by decide) hq
    have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
    have hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 24)
    have hrdi : reg d1 .rdi = (reg st.data .rdi, 48 * blocksOf (mOf m j)).1 :=
      hm1.regs .rdi _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 .rdi (by simp)))
    have hcs1 : ∀ q, calleeSaved q = true → reg d1 q = reg st.data q := fun q hq => hm1.calleeSaved cs1 q hq
    have hFP := free_pre hpre hB hbuf List.mem_cons_self hr0 hf1 hX hk1 hsp1 hrdi hm1.df
    refine call_leaf (env := E) hpc1 hc.fr hFP fun st2 hpc2 hsp2 hq => ?_
    obtain ⟨hB2, hH2, hKB, -, hps2, hcs2, hlv2, hfw2⟩ :=
      free_post hpre hB hbuf hr0 hf1 hX hk1 hsp1 hrdi hm1.df hcs1 hsp2 hq
    have hP : ∀ q, Xof m [(0, 24, 32), (0, 184, 192), (0, 672, 680)] q → ¬InP m q :=
      fun q hq => (lo_avoid hpre (by decide) hq).2
    have hfw : FrameKept m st.data.dmem st2.data.dmem := fun o ho => by
      obtain ⟨r, hr, a, b⟩ := ho
      have := protR_le r hr
      exact (hfw2 o (by omega)).trans (prot_word hpre hf1 hP ⟨r, hr, a, b⟩)
    have hW : ∀ os : List Nat, os.all (fun o => decide (o + 8 ≤ 800) && missW [(0, 24, 32), (0, 184, 192),
        (0, 672, 680)] o) = true → ∀ o ∈ os, word st2.data.dmem (G m + BitVec.ofNat 64 o) =
          word st.data.dmem (G m + BitVec.ofNat 64 o) := fun os hos o ho => by
      have := List.all_eq_true.mp hos o ho
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact (hfw2 o this.1).trans (word_congr fun _ hi => hf1 _ (miss_word hpre this.1 this.2 hi))
    have hq2 : WordsAt st2.data.dmem (G m) (eW 640 152 (sumsOf m j s t).2.2) :=
      wordsAt_os (hwq _ d1 hm1 w1a w1b rg1) (os := [640, 152]) rfl fun o ho => hfw2 o (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl | rfl <;> decide)
    refine .done _ ⟨hpc2, hB2, h.lt, h.tl, h.joins, (hcs2 .r12 rfl).trans h.r12, ?_,
      wordsAt_os h.ws rfl (hW osA (by decide)), wordsAt_os h.wm rfl (hW osM (by decide)), hq2, ?_,
      inRounds_keepB h.rd h8 hfw hKB (fun r hr hr0' => hlv2 r.1 (heap_ne hbuf hr0 hr hr0')) hH2, ?_⟩
    · rw [hcs2 .r14 rfl, hcs2 .rbx rfl, hcs2 .r15 rfl, hcs2 .r13 rfl, a14, abx, a15, a13]
    · rw [show word st2.data.dmem (fa m 80) = word st.data.dmem (fa m 80) from hW [80] (by decide) 80 (by simp)]
      exact h.first
    · rw [hps2]; exact h.cont

end

end

end X86.Pilot.ConstraintsProveAccum1
