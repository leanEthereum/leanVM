module

public import X86.Pilot.ConstraintsProveFold3Defs
import all X86.Pilot.ConstraintsProveWalksX
import X86.Pilot.ConstraintsProveEntry2
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: the fold at eight rows, to `unpack`'s arguments (702 to 711)

Walk `w702y` from `dispatch`'s return at `m = 3`: the state's length is nonzero (leaves 0 and 1 refuted), `m = 3`
(leaf 2 refuted), so its word at 16 is halved to the width (`B711`, the ghost facts `G3` on `dispatch`'s memory).
-/

namespace X86.Pilot.ConstraintsProveFold3a

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveBindDefs X86.Pilot.ConstraintsProveFoldDefs X86.Pilot.ConstraintsProveFoldKit
open X86.Pilot.ConstraintsProveFold3Kit X86.Pilot.ConstraintsProveFold3Defs
open X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveWalksX (w702y w702y_ok3 S702y)
open X86.Pilot.ConstraintsProveMax (toN)
open X86.Pilot.ConstraintsProveEntry (test_eq)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **At `unpack`'s arguments** (711, `m = 3`): as at `dispatch`'s return (`d0`), table `t`'s length word now the
width, nothing else written. -/
structure B711 (k K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (r : V) (t : Nat) (d0 : DataMem)
    (st0 : State) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 711)
  bd : Body K m st
  g : G3 K m tp j s r t d0 st0
  r13 : reg st.data .r13 = tabA tp t
  rbx : reg st.data .rbx = BitVec.ofNat 64 (72 * (nA m - t))
  r12 : reg st.data .r12 = FieldPowers.hi r
  r15 : reg st.data .r15 = BitVec.ofNat 64 (mOf m j)
  ws : WordsAt st.data.dmem (G m) (wsB m tp j s r)
  fr : SameOutside d0 st.data.dmem fun q => (tabA tp t).toNat + 16 ≤ q.toNat ∧ q.toNat < (tabA tp t).toNat + 24
  kp : Kept d0 st.data.dmem
  lv : ∀ q, live st.data.dmem q = live d0 q
  len : word st.data.dmem (at' (tabA tp t) 16) = BitVec.ofNat 64 (wOf m j s t)
  cont : Cont (whole m) (s0 m) (restR (zetaOf m) (nOf m - j - 1) (nextOf m j s r)) (psAt m st.data.dmem)

/-- **To `unpack`'s arguments** (702 to 711, `m = 3`). -/
theorem to711 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc D m) {tp : BitVec 64} {j : Nat}
    {s : RS} {r : V} {t : Nat} {st : MachineState} (h : F702 k K m tp j s r t st) (h3 : mOf m j = 3) :
    Eventually stepX (fun st' => ∃ st0, B711 k K m tp j s r t st.data.dmem st0 st') st := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hB := h.bd
  have hR := h.rd
  have hn32 := hpre.n32
  have htl := h.tl
  have hT : (tp, 72 * nA m) ∈ blks m st.data.dmem tp := by simp [blks]
  have htn : tp.toNat + 72 * nA m ≤ 2 ^ 64 := (hR.hp.map _ hT).2
  have e2 : (tabA tp t).toNat = tp.toNat + 72 * t := toNat_add_ofNat _ _ (by omega)
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  obtain ⟨m1, n1⟩ := part_ok (B := tp) (N := 72 * nA m) (b := tabA tp t) (n := 72) (hR.hp.map _ hT).1 htn
    (Kept.refl _) (by omega) (by omega)
  have hS2 : Apart tp (72 * nA m) (W K m) (stack + K + 8) :=
    blk_wr hR.hp hT (w := Stack K m) (by simp [wrL]) (by show 72 * nA m ≠ 0; omega)
      (by show stack + K + 8 ≠ 0; omega)
  have a01 : Apart (R0 m) 832 (tabA tp t) 72 := by unfold Apart at hS2 ⊢; rw [e2]; omega
  let E := Env.ofMachine st.data [(R0 m, 832), (tabA tp t, 72)] (fun _ => 0) (Host.addrOf (k + 735)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, n1⟩, trivial⟩
    (List.Pairwise.cons (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact a01)
      (List.pairwise_singleton _ _))
  have hl0 : ∀ o, o + 8 ≤ 832 → (Sym.load 0 o 8).eval E = word st.data.dmem (R0 m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (m := st.data) (r := 0) (off := o) (vars := fun _ => 0)
      (ret := (Host.addrOf (k + 735)).toBitVec) rfl m0 ho
  -- Table `t`.
  have hlen := l656_len m j s r htl h.sl
  have hgt : ((l656 m j s r t).set t (tabH r (tbOf m j s t))).getD t tab0 = tabH r (tbOf m j s t) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
  have hTt := hR.tabs.tab t htl
  rw [hgt] at hTt
  have hrow : rows656 m j t t = 16 := by
    unfold rows656 mOf
    simp only [Nat.lt_irrefl, ↓reduceIte]
    unfold mOf at h3
    rw [show nOf m - j = 4 by omega]
  rw [hrow] at hTt
  have hjs : (tbOf m j s t).state.isSome := by
    have hj := hR.tabs.joined t htl
    rw [hgt] at hj
    have := hj.mpr h.joins
    simpa [tabH] using this
  obtain ⟨st0, hs0⟩ := Option.isSome_iff_exists.mp hjs
  have e1 : (tabH r (tbOf m j s t)).state = some (halfSt r st0) := by simp [tabH, hs0]
  obtain ⟨hne, hlc, -, hSt⟩ : word st.data.dmem (tabA tp t) ≠ BitVec.allOnes 64 ∧
      lenAt st.data.dmem (tabA tp t) ≤ capAt st.data.dmem (tabA tp t) ∧
      (ptrAt st.data.dmem (tabA tp t)).toNat % 32 = 0 ∧ StateAt st.data.dmem (ptrAt st.data.dmem (tabA tp t))
        (lenAt st.data.dmem (tabA tp t)) (wOf m j s t) 16 (halfSt r st0) := by
    have := hTt.state
    rw [e1] at this
    exact this
  have hL : lenAt st.data.dmem (tabA tp t) = 2 * wOf m j s t := by
    obtain ⟨-, -, h4⟩ := hSt
    simp only [show 8 < 16 by decide, ↓reduceIte] at h4
    rw [h4.1]
  have hW1 : 1 ≤ wOf m j s t := by unfold wOf Form.width; omega
  have hlp : 0 < lenAt st.data.dmem (tabA tp t) := by omega
  have hbo : (blkR st.data.dmem (tabA tp t) 128).2 ≠ 0 := by
    simp only [blkR, blkAt]
    split <;> omega
  have hr15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (lenAt st.data.dmem (tabA tp t)) := h.r15.trans (toN _)
  have hlB : lenAt st.data.dmem (tabA tp t) < 2 ^ 64 := BitVec.isLt _
  have hmm : (Sym.load 0 224 8).eval E = BitVec.ofNat 64 (mOf m j) := by
    rw [hl0 224 (by decide), show R0 m + BitVec.ofNat 64 224 = G m + BitVec.ofNat 64 192 from r0_add m 192]
    exact h.ws (192, BitVec.ofNat 64 (mOf m j)) (by simp [wsB])
  have hm : Match E S702y st.data := by
    have h0 : Match E (init [832, 72] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans ((eval_ptr rfl 32).trans (r0_32 m)).symm, trivial⟩
        trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
    · rw [Env.base_eq (b := tabA tp t) (n := 72) rfl]; exact h.r13.trans (BitVec.add_zero _).symm
  ok_split w702y_ok3 with kp3 cx3 dx3 sp3 r153 w16 ww3 rg3
  refine walk_then hp w702y hwf ⟨rfl, trivial, rfl, trivial, trivial⟩ h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨_, hc1, _⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨_, hc1, _⟩ => ?_, fun ⟨d1, pc1⟩ ⟨_, hc1, _⟩ => ?_, fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .r15))
        (BitVec.ofNat 64 0) = true := hc1.2.1
    rw [hr15, test_eq hlB] at hc
    exact absurd (of_decide_eq_true hc) (by omega)
  · have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .r15))
        (BitVec.ofNat 64 0) = true := hc1.2.1
    rw [hr15, test_eq hlB] at hc
    exact absurd (of_decide_eq_true hc) (by omega)
  · have hc : (!(CmpOp.apply .eq .W64 ((Sym.load 0 224 8).eval E) (BitVec.ofNat 64 3))) = true := hc1.1
    rw [hmm, h3] at hc
    exact absurd hc (by decide)
  · simp only [Stop.Ok] at hpc1
    have kp : ∀ q ∈ [Reg64.rax, .rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14],
        reg d1 q = reg st.data q := fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp3 q hq))
    let XT : BitVec 64 → Prop := fun q => (tabA tp t).toNat + 16 ≤ q.toNat ∧ q.toNat < (tabA tp t).toNat + 24
    have hf : SameOutside st.data.dmem d1.dmem XT :=
      (hm1.sameOutside_within hwf ww3).mono fun q ⟨p, hp, b', sz', hbq, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        exact ⟨h1, h2⟩
    have hk : Kept st.data.dmem d1.dmem := hm1.kept hwf
    have hXT : ∀ q, XT q → InRange (tp, 72 * nA m).1 (tp, 72 * nA m).2 q := fun q hq => by
      have hq' : (tabA tp t).toNat + 16 ≤ q.toNat ∧ q.toNat < (tabA tp t).toNat + 24 := hq
      rw [e2] at hq'
      rw [inRange_iff htn]
      have : 72 * t + 72 ≤ 72 * nA m := by omega
      exact ⟨by omega, by omega⟩
    have hsp : rspOf d1 = G m := (hm1.regs .rsp _ sp3).trans ((eval_ptr rfl 32).trans (r0_32 m))
    have hbp : reg d1 .rbp = SA m + 40#64 := (kp .rbp (by simp)).trans hB.rbp
    have hlv : ∀ q, live d1.dmem q = live st.data.dmem q := live_eq hf fun i hi hx => by
      have hq' := hXT _ hx
      have hA := blk_wr hR.hp hT (w := (base, size)) (by simp [wrL]) (by show 72 * nA m ≠ 0; omega)
        (by show size ≠ 0; omega)
      have bn := AllocModel.base_nw
      unfold Apart at hA
      unfold NoWrap at bn
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hq'
      simp only at hA hq'
      omega
    have hd16 : word d1.dmem (at' (tabA tp t) 16) = BitVec.ofNat 64 (wOf m j s t) := by
      rw [show at' (tabA tp t) 16 = tabA tp t + BitVec.ofNat 64 16 from rfl,
        hm1.word hwf (r := 1) (sz := 72) (by rw [rg3]; rfl) rfl (by decide), w16]
      show reg st.data .r14 = _
      rw [h.r14, hL, Nat.mul_div_cancel_left _ (by decide)]
    refine .done _ ⟨st0, hpc1, body_blk hpre hB hR.hp hT hf hXT hk hm1.df hsp hbp,
      ⟨h.lt, htl, h.sl, h.joins, h3, hs0, hR, hB.ko, hne, hbo⟩, (kp .r13 (by simp)).trans h.r13,
      (kp .rbx (by simp)).trans h.rbx, (kp .r12 (by simp)).trans h.r12, ?_,
      ConstraintsProveInit.ws_blk hpre hR.hp hT h.ws (by simp [wsB, wsN, eW]) hf hXT, hf, hk, hlv, hd16, ?_⟩
    · rw [show reg d1 .r15 = _ from hm1.regs .r15 _ r153]; exact hmm
    · show Cont _ _ _ (psAt m d1.dmem)
      rw [show psAt m d1.dmem = psAt m st.data.dmem from
        StackOpenPs.psOf_congr fun q hq => hf q fun hx => hR.hp.ps _ hT q hq (hXT q hx)]
      exact h.cont

end

end

end X86.Pilot.ConstraintsProveFold3a
