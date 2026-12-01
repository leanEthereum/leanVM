module

public import X86.Pilot.NC13Steps1
public import X86.Pilot.Block
import all X86.Pilot.NC13Walks
public meta import X86.Code.F.New_call_48a0ed0b
public meta import X86.Sym

/-!
# `gkr::Layer::pass`'s pool task (`New_call_13`): what a step keeps, and `block`

A read-only word kept (`envKeep`), the blocks done kept by a write to the stack (`prog_keep`), a walk inside the frame
(`walkG`), and from a block's head through `block` (`hstep`, `wI`) to its return (`At38`).
-/

namespace X86.Pilot.NC13Steps2

open X86.Sym X86.Cfg X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv

@[expose] public section

def blockL : Label := "_RNvCs6Asrera4wPK_15stable_parallel5block"

/-- An alias of a loaded pointer: the word at offset `o` of region `r0` is region `r`'s base. -/
theorem alias_ld [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {r0 r : Nat} {B b : BitVec 64} {N n o : Nat} (h0 : R[r0]? = some (B, N)) (hmap : Mapped d.dmem B N)
    (ho : o + 8 ≤ N) (hr : R[r]? = some (b, n)) (hw : word d.dmem (B + BitVec.ofNat 64 o) = b) :
    (Sym.load r0 o 8).eval (Env.ofMachine d R vars ret) = (Env.ofMachine d R vars ret).base r + BitVec.ofInt 64 0 := by
  rw [Env.base_eq hr, show (Sym.load r0 o 8).eval (Env.ofMachine d R vars ret) =
    (Env.ofMachine d R vars ret).load r0 o 8 from rfl, load_eq h0 hmap ho, hw]
  simp

theorem wI_z : ((List.range 24).all fun o => loadSym wI.S0.mem 0 (512 + 8 * o) 8 == .lit 0) = true := by
  decide +kernel

theorem wI_1 : (csOk wI.S0 && wI.S0.reg .rdx == some (.load 2 0 8) && wI.S0.reg .rsi == some (.load 1 0 8) &&
    wI.S0.reg .rdi == some (.reg .rax) && wI.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym wI.S0.mem 0 136 8 == .reg .rax && writesWithin wI.S0 [(0, 24, 32), (0, 136, 144), (0, 512, 704)] &&
    wI.S0.regions == [2368, 8, 8]) = true := by decide +kernel

section
variable [XHostV]

/-- Two of the objects the walks read are apart (positions in `(Z, 8200) :: env0`). -/
theorem envAp {m : MachineData} (hpre : Pre m) {i j : Nat} (hij : i < j)
    (hj : j < ((Z m, 8200) :: env0 m).length) :
    Apart ((Z m, 8200) :: env0 m)[i].1 ((Z m, 8200) :: env0 m)[i].2 ((Z m, 8200) :: env0 m)[j].1
      ((Z m, 8200) :: env0 m)[j].2 :=
  List.pairwise_iff_getElem.mp hpre.eAp i j (by omega) hj hij

omit [XHostV] in
/-- The written bytes of blocks `s..b` are among the task's. -/
theorem fr_wr {m : MachineData} {b : Nat} {p : BitVec 64} (h : Fr m b p) : Wr m p := by
  rcases h with h | ⟨b', task, t, j, -, hg, h⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨b', task, t, j, hg, h⟩)
  · exact .inr (.inr h)

/-- A word of an object the walks read keeps its entry value. -/
theorem envKeep {m : MachineData} (hpre : Pre m) {b : Nat} {d : DataMem} (hf : SameOutside m.dmem d (Fr m b))
    {q : BitVec 64 × Nat} (hq : q ∈ env0 m) {o : Nat} (ho : o + 8 ≤ q.2) :
    word d (q.1 + BitVec.ofNat 64 o) = word m.dmem (q.1 + BitVec.ofNat 64 o) := by
  obtain ⟨-, hn, ha⟩ := envQ hpre hq
  have k0 := hpre.kNw
  unfold NoWrap at hn k0
  unfold Apart at ha
  have e : (q.1 + BitVec.ofNat 64 o).toNat = q.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine keepW hf (by rw [e]; omega) fun p hp => ?_
  rw [e]
  by_cases hz : InRange (Z m) 8200 p
  · rw [inRange_iff (by omega)] at hz
    omega
  · have h := (hpre.wAp p (fr_wr hp) hz).1 q hq
    rw [inRange_iff (by omega)] at h
    omega

/-- Block `b'`'s output word at offset `o`, as a number. -/
theorem outW_nat {m : MachineData} (hpre : Pre m) {b' o : Nat} (h1 : sOf m ≤ b') (h2 : b' < eOf m) (ho : o < 192) :
    (outB m + BitVec.ofNat 64 (192 * b' + o)).toNat = (outA m (sOf m)).toNat + 192 * (b' - sOf m) + o := by
  have hn := hpre.outNw
  unfold NoWrap at hn
  have hlt : (outA m (sOf m)).toNat + (192 * (b' - sOf m) + o) < 2 ^ 64 := by
    have : 192 * (b' - sOf m) + o < 192 * (eOf m - sOf m) := by
      have : b' - sOf m + 1 ≤ eOf m - sOf m := by omega
      omega
    unfold outA
    omega
  rw [show outB m + BitVec.ofNat 64 (192 * b' + o) = outA m (sOf m) + BitVec.ofNat 64 (192 * (b' - sOf m) + o) by
    unfold outA
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    have : 192 * b' = 192 * sOf m + 192 * (b' - sOf m) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' h1]
    omega, toNat_add_ofNat _ _ hlt]
  omega

/-- The blocks done, kept by writes to the stack. -/
theorem prog_keep {m : MachineData} (hpre : PreX m) {b : Nat} (hb : b ≤ eOf m) {d d' : DataMem}
    (hP : Prog m d b) {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ p, X p → InRange (Z m) 8200 p) :
    Prog m d' b := by
  have hz := hpre.zOut
  have k0 := hpre.kNw
  unfold NoWrap at k0
  refine ⟨fun b' h1 h2 t ht c hc w hw => ?_, fun b' task t j h2 hg q hq => ?_⟩
  · have e : (outB m + BitVec.ofNat 64 (192 * b' + 64 * t + 16 * c + 8 * w)).toNat =
        (outA m (sOf m)).toNat + 192 * (b' - sOf m) + (64 * t + 16 * c + 8 * w) := by
      rw [show 192 * b' + 64 * t + 16 * c + 8 * w = 192 * b' + (64 * t + 16 * c + 8 * w) by omega]
      exact outW_nat hpre.toPre h1 (by omega) (by omega)
    have hlt : 192 * (b' - sOf m) + 192 ≤ 192 * (eOf m - sOf m) := by
      have : b' - sOf m + 1 ≤ eOf m - sOf m := by omega
      omega
    have hn := hpre.outNw
    unfold NoWrap at hn
    unfold Apart at hz
    rw [← hP.out b' h1 h2 t ht c hc w hw]
    refine keepW hf (by rw [e]; unfold outA at e ⊢; omega) fun p hp => ?_
    have h := hX p hp
    rw [inRange_iff (by omega)] at h
    rw [e]
    unfold outA at *
    omega
  · have ha := hpre.zGrp b' task t j hg
    have hn := hpre.gNw b' task t j hg
    unfold Apart at ha
    unfold NoWrap at hn
    have e : (grA m t task j + BitVec.ofNat 64 (8 * q)).toNat = (grA m t task j).toNat + 8 * q :=
      toNat_add_ofNat _ _ (by omega)
    rw [← hP.grp b' task t j h2 hg q hq]
    refine keepW hf (by rw [e]; omega) fun p hp => ?_
    have h := hX p hp
    rw [inRange_iff (by omega)] at h
    rw [e]
    omega

/-- A walk writing inside the frame, past the constants: the saves, the constants, the blocks done kept. -/
theorem walkG [Labels] {m : MachineData} (hpre : PreX m) {b : Nat} {st : MachineState} {d : MachineData}
    {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    {lim : List (Nat × Nat × Nat)} (hR : R[0]? = some (G m, 2368))
    (hm : Match (Env.ofMachine st.data R vars ret) S d) (hwf : (Env.ofMachine st.data R vars ret).WF)
    (hw : writesWithin S lim = true)
    (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 2368) && (decide (q.2.2 ≤ 96) || decide (136 ≤ q.2.1)))
      = true)
    (hB : Base m st) (hb : Blk m b st) :
    CallFrame m (SA m) (svWs m) d ∧ Cst m d.dmem ∧ SameOutside m.dmem d.dmem (Fr m b) ∧ Prog m d.dmem b := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hf := hm.sameOutside_within hwf hw
  have hX : ∀ q : BitVec 64, (∃ p ∈ lim, ∃ b sz, (Env.ofMachine st.data R vars ret).regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) → (G m).toNat ≤ q.toNat ∧
      q.toNat < (G m).toNat + 2368 ∧ ((G m).toNat + 136 ≤ q.toNat ∨ q.toNat < (G m).toNat + 96) := by
    intro q ⟨p, hp, b, sz, hb, h1, h2⟩
    have hq := List.all_eq_true.mp hl p hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
    rw [Env.ofMachine_regions, hq.1.1, hR] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    omega
  have hZ : ∀ q, (∃ p ∈ lim, ∃ b sz, (Env.ofMachine st.data R vars ret).regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) → InRange (Z m) 8200 q := fun q h => by
    have := hX q h
    rw [inRange_iff (by omega)]
    omega
  have hc : ∀ o, 96 ≤ o → o + 8 ≤ 136 → fwd m d.dmem o = fwd m st.data.dmem o := fun o h1 h2 => by
    have e := g_add hP (o := o) (by omega)
    refine keepW hf (by rw [e]; omega) fun p hp => ?_
    have := hX p hp
    rw [e]
    omega
  have hC := hB.cst
  refine ⟨hB.cf.keep hf (fun p hp j hj h => svWs_G hP p hp j hj ⟨(hX _ h).1, (hX _ h).2.1⟩) hm.df (hm.kept hwf),
    ⟨(hc 96 (Nat.le_refl _) (by decide)).trans hC.c96, (hc 104 (by decide) (by decide)).trans hC.c104,
      (hc 112 (by decide) (by decide)).trans hC.c112, (hc 120 (by decide) (by decide)).trans hC.c120,
      (hc 128 (by decide) (by decide)).trans hC.c128⟩,
    (hb.frame.trans hf).mono fun q hq => hq.elim id fun h => .inr (.inr (hZ q h)),
    prog_keep hpre (Nat.le_of_lt hb.lt) hb.done hf hZ⟩

/-- Back from `block` (38): RAX and RDX its bounds, `b` at 136, the messages zero. -/
structure At38 (k : Nat) (m : MachineData) (b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 38)
  rax : st.data.regs.get64 .rax = nT m * BitVec.ofNat 64 b / nBl m
  rdx : st.data.regs.get64 .rdx = nT m * (BitVec.ofNat 64 b + 1) / nBl m
  w136 : fwd m st.data.dmem 136 = BitVec.ofNat 64 b
  msg : ∀ o < 24, fwd m st.data.dmem (512 + 8 * o) = 0
  blk : Blk m b st
  base : Base m st

/-- **A block's head through `block`**: its tasks' bounds, the messages zeroed. -/
theorem hstep {k : Nat} (hp : Placed code k) (hbl : Spec (Labels.label blockL) Block.Pre Block.Post)
    {m : MachineData} (hpre : PreX m) {b : Nat} (st : MachineState) (hH : At22 k m b st) :
    Eventually (stepX) (At38 k m b) st := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hB := hH.base
  have hk : Kept m.dmem st.data.dmem := hB.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  obtain ⟨hmN, hnN, haN⟩ := envQ hP (q := (nP m, 8)) (by simp [env0])
  obtain ⟨hmK, hnK, haK⟩ := envQ hP (q := (bP m, 8)) (by simp [env0])
  have aNK : Apart (nP m) 8 (bP m) 8 := envAp hP (i := 2) (j := 3) (by decide) (by simp [env0])
  dsimp only at haN haK
  unfold Apart at haN haK
  have aN : Apart (G m) 2368 (nP m) 8 := by unfold Apart; omega
  have aK : Apart (G m) 2368 (bP m) 8 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(G m, 2368), (nP m, 8), (bP m, 8)] (fun _ => 0) (Host.addrOf (k + 38)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmN.of_kept hk, hnN⟩, ⟨hmK.of_kept hk, hnK⟩, trivial⟩
    (by simp [E, aN, aK, aNK])
  have hm : Match E SI st.data := by
    have h0 : Match E (init [2368, 8, 8] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)).withAlias
      ?_).withAlias ?_
    · exact alias_ld (r0 := 0) (r := 1) rfl hmG (by decide) rfl hB.cst.c120
    · exact alias_ld (r0 := 0) (r := 2) rfl hmG (by decide) rfl hB.cst.c112
  ok_split wI_1 with hcs hdx hsi hdi hsp h136 hww hrg
  refine walk_then hp wI hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hcf1, hC1, hf1, hP1⟩ := walkG hpre rfl hm1 hwf hww (by decide) hB hH.blk
  have hw : ∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = (loadSym wI.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 2368) (by rw [hrg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)
  have hrsi : st1.data.regs.get64 .rsi = nT m := by
    have h0 := envKeep hP hH.blk.frame (q := (nP m, 8)) (by simp [env0]) (o := 0) (by simp)
    rw [hm1.regs .rsi _ hsi, show (Sym.load 1 0 8).eval E = E.load 1 0 8 from rfl,
      load_eq rfl (hmN.of_kept hk) (by simp), h0]
    rfl
  have hrdx : st1.data.regs.get64 .rdx = nBl m := by
    have h0 := envKeep hP hH.blk.frame (q := (bP m, 8)) (by simp [env0]) (o := 0) (by simp)
    rw [hm1.regs .rdx _ hdx, show (Sym.load 2 0 8).eval E = E.load 2 0 8 from rfl,
      load_eq rfl (hmK.of_kept hk) (by simp), h0]
    rfl
  have hrdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 b := (hm1.regs .rdi _ hdi).trans hH.rax
  have hBP : Block.Pre st1.data := by
    obtain ⟨h8m, h8n⟩ := mapG hP (hm1.kept hwf |> hk.trans) (o := 24) (n := 8) (by decide)
    exact ⟨by rw [hrdx]; exact hP.bNz, by rw [hsp1]; exact h8m, by rw [hsp1]; exact h8n⟩
  refine CallFrame.step hcf1 hpc1 hbl hBP (X := fun _ => False)
    (fun d' hq => ⟨fun p _ => by rw [hq.2.2.1], hq.2.2.2⟩) (fun _ _ _ _ h => h)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx2, hd2, -⟩ := hq
  refine ⟨hpc2, by rw [hax, hrsi, hrdi, hrdx], by rw [hdx2, hrsi, hrdi, hrdx], ?_, fun o ho => ?_,
    ⟨hH.blk.ge, hH.blk.lt, by rw [hd2]; exact hf1, by rw [hd2]; exact hP1⟩,
    ⟨by rw [rsp_back hsp1 hsp2], (hcs2 .rbp rfl).trans ((reg_cs hm1 hcs (q := .rbp) rfl).trans hB.rbp), hcf2,
      by rw [hd2]; exact hC1⟩⟩
  · unfold fwd
    rw [hd2]
    exact (hw 136 (by decide)).trans (by rw [h136]; exact hH.rax)
  · unfold fwd
    rw [hd2]
    refine (hw (512 + 8 * o) (by omega)).trans ?_
    rw [beq_iff_eq.mp (List.all_eq_true.mp wI_z o (List.mem_range.mpr ho))]
    rfl

end

end

end X86.Pilot.NC13Steps2
