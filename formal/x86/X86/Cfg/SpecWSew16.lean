module

public import X86.Cfg.SpecWXTac
public import X86.Cfg.SpecWRustAlloc
public import X86.Pilot.FromElemLvSew

/-!
# `spec_extend_with` for `F128`, without growth, every step's writes confined

`SpecExtendWith.turn`, `fromHead` and `specLv` over `wstepX Alloc.Reg (Wt m)`, `Wt m` the window, the header, the old
buffer and the bytes not data memory at the entry. With room for the `n` elements (`PreN`, as `from_elem` calls it)
the growth branch is refuted, so `grow_amortized` is not called (`specNGLv`).
-/

@[expose] public section

namespace X86.Pilot.SpecExtendWith

open X86.Sym X86.Code.F.Spec_extend_with_c4986e68 X86.Alloc X86.AllocModel X86.Pilot.ExtKit

theorem wA_w : allWithin (run code jumps [21] 0 SA) [(0, 0, 32)] = true := by decide +kernel
theorem wL_w : allWithin (run code jumps [21] 21 SL) [(1, 16, 24), (2, 0, 16)] = true := by decide +kernel

section
variable [AllocModel]

/-- What every step may write: the window, the header, the old buffer, the bytes not data memory at the entry. -/
def Wt (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (WS m) (stack + 240) q ∨ InRange (selfOf m) 24 q ∨ Old m q ∨ m.dmem.get? q = none

/-- The precondition with room for the `n` elements: no growth. -/
def PreN (m : MachineData) : Prop := Pre m ∧ ¬(capOf m - lenOf m < nOf m)

/-- The frame's words below the return address. -/
theorem covF {m : MachineData} (h : Pre m) (a : BitVec 64) (h1 : (F m).toNat + 0 ≤ a.toNat)
    (h2 : a.toNat < (F m).toNat + 32) : Wt m a := by
  obtain ⟨hW, hF, hE, hsp⟩ := fz h
  have w0 := h.wNw
  unfold NoWrap at w0
  exact .inl (inRange_of_nat w0 (by omega) (by omega))

variable [XHostV]

/-- Turn `i`'s slot: in the old buffer or not data memory at the entry (`Room.fresh`). -/
theorem covS {k : Nat} {m : MachineData} (h : Pre m) {i : Nat} {st : MachineState} (hH : LHead k m i st)
    (a : BitVec 64) (h1 : (slot m st.data.dmem i).toNat + 0 ≤ a.toNat)
    (h2 : a.toNat < (slot m st.data.dmem i).toNat + 16) : Wt m a := by
  have hlt := hH.lt
  have g := roomGeo h hH.room (by omega)
  have gle := g.le
  have pN := g.pNw
  unfold NoWrap at pN
  have e : (slot m st.data.dmem i).toNat = (ptrW st.data.dmem (selfOf m)).toNat + 16 * (lenOf m + i) := by
    unfold slot
    exact toNat_add_ofNat _ _ (by omega)
  have hle : ptrW st.data.dmem (selfOf m) ≤ a := BitVec.le_def.mpr (by omega)
  have hj : (a - ptrW st.data.dmem (selfOf m)).toNat < capW st.data.dmem (selfOf m) * 16 := by
    rw [BitVec.toNat_sub_of_le hle]
    omega
  have hf := hH.room.fresh _ hj
  rw [off_eq] at hf
  by_cases ho : InRange (ptrW m.dmem (selfOf m)) (oszW 16 m.dmem (selfOf m)) a
  · exact .inr (.inr (.inl ho))
  · exact .inr (.inr (.inr (hf ho)))

/-- A turn's writes: the length in the header, the slot. -/
theorem covL {k : Nat} {m : MachineData} (h : Pre m) {i : Nat} {st : MachineState} (hH : LHead k m i st) :
    ∀ p ∈ [((1 : Nat), (16 : Nat), (24 : Nat)), (2, 0, 16)], ∀ b sz,
      (Env.ofMachine st.data [(F m, 40), (selfOf m, 24), (slot m st.data.dmem i, 16)] (fun _ => 0) 0).regions[p.1]? =
        some (b, sz) → ∀ a : BitVec 64, b.toNat + p.2.1 ≤ a.toNat → a.toNat < b.toNat + p.2.2 → Wt m a := by
  intro p hp b sz hb a h1 h2
  have sN := h.hdr.sNw
  unfold NoWrap at sN
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact .inr (.inl (inRange_of_nat sN (by dsimp only at h1; omega) (by dsimp only at h2; omega)))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact covS h hH a h1 h2

end

end X86.Pilot.SpecExtendWith

namespace X86.Pilot.SpecExtendWith

open X86.Sym X86.Code.F.Spec_extend_with_c4986e68 X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit

section
variable [AllocModel] [XHostV]

theorem turnW {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {i : Nat} (st : MachineState)
    (hH : LHead k m i st) : Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => Ret m st' ∨ LHead k m (i + 1) st') st := by
  have hlt := hH.lt
  obtain ⟨hFm, hSm⟩ := fsMapped h hH.data
  obtain ⟨hFn, aFS⟩ := frame_geo h
  obtain ⟨hAm, hAn, aFA, aSA⟩ := turnGeo h hH
  let E := Env.ofMachine st.data [(F m, 40), (selfOf m, 24), (slot m st.data.dmem i, 16)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hSm, h.hdr.sNw⟩, ⟨hAm, hAn⟩, trivial⟩
    (List.Pairwise.cons (by simp [aFS, aFA]) (List.pairwise_pair.mpr aSA))
  have hm : Match E SL st.data := by
    have h0 : Match E (init [40, 24, 16] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
        ⟨hH.rsp.trans (eval_ptr rfl 8).symm, hH.rbx.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show reg st.data .rax = E.base 2 + BitVec.ofInt 64 8
    rw [Env.base_eq (b := slot m st.data.dmem i) (n := 16) rfl, hH.rax]
    rfl
  have hn64 : nOf m < 2 ^ 64 := (nB m).isLt
  ok_split wL0_ok with hax0 hcx0 hsi0 hsp0 hbx0 h140 h150 hkk0 hw0 hz0 hww0 hrg0
  ok_split wL1_ok with hsp1 hpop1 hl1 hw1 hz1 hww1 hrg1
  have hz : ∀ (S : SState) (st' : MachineState), Match E S st'.data → S.regions = [40, 24, 16] →
      loadSym S.mem 2 0 8 = .reg .r15 → loadSym S.mem 2 8 8 = .lit 0 →
      word st'.data.dmem (slot m st.data.dmem i) = valOf m ∧
        word st'.data.dmem (slot m st.data.dmem i + BitVec.ofNat 64 8) = 0 := by
    intro S st' hm' hr hw hw8
    refine ⟨?_, ?_⟩
    · rw [show slot m st.data.dmem i = slot m st.data.dmem i + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm,
        hm'.word hwf (r := 2) (sz := 16) (by rw [hr]; rfl) rfl (by decide), hw]
      exact hH.r15
    · rw [hm'.word hwf (r := 2) (sz := 16) (by rw [hr]; rfl) rfl (by decide), hw8]
      rfl
  refine walk_thenWX hp wL hwf (by walk_ret)
    (allWithin_cov wL wL_w (covL h hH)) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- back to the head
    have hne := (stepC_eval hlt hn64 hH.rcx hc.1).mp rfl
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (slot m st.data.dmem i) 16) := by
      have h' := hm'.sameOutside_range hwf hww0 (r := 2) (sz := 16) (lo := 0) (hi := 16) rfl hAn (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    obtain ⟨hz0', hz8'⟩ := hz _ _ hm' hrg0 hw0 hz0
    obtain ⟨hA, hp1, -⟩ := aft h hH (hf.mono fun q hq => .inl hq) (hm'.kept hwf) hz0' hz8'
    have hreg : ∀ q s, wL.S0.reg q = some s → reg st'.data q = s.eval E := fun q s hq => hm'.regs q s hq
    have hl16 : word st'.data.dmem (selfOf m + BitVec.ofNat 64 16) =
        word st.data.dmem (selfOf m + BitVec.ofNat 64 16) :=
      hf.word fun j hj hx => by
        have := aSA
        have := hAn
        have := h.hdr.sNw
        revert hx
        unfold Apart NoWrap at *
        range_omega
    refine ⟨hpc', by omega, ?_, ?_, (hreg _ _ hsi0).trans hH.rsi, (hreg _ _ hsp0).trans (eval_ptr rfl 8),
      (hreg _ _ hbx0).trans (ptr0 rfl), (hreg _ _ h140).trans hH.r14, (hreg _ _ h150).trans hH.r15,
      fun q hq => (hreg _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk0 q hq))).trans (hH.kept q hq), hA.room,
      hl16.trans hH.len, hA.done, hA.frame, hA.words, hA.data, by rw [hm'.df]; exact hH.df⟩
    · rw [hreg _ _ hax0]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .rax) = _
      rw [hH.rax]
      unfold slot
      rw [hp1]
      exact next_eq _ _ _
    · rw [hreg _ _ hcx0]
      show BinOp.apply .sub .W64 (reg st.data .rcx) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.rcx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
      omega
  · -- the length and the return
    have heq : i + 1 = nOf m := by
      have := stepC_eval hlt hn64 hH.rcx hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hf : SameOutside st.data.dmem st'.data.dmem (fun q => InRange (slot m st.data.dmem i) 16 q ∨
        InRange (selfOf m + BitVec.ofNat 64 16) 8 q) := by
      have sN := h.hdr.sNw
      have aN := hAn
      unfold NoWrap at sN aN
      refine (hm'.sameOutside_within hwf hww1).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        refine .inr ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr ?_)
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
    obtain ⟨hz0', hz8'⟩ := hz _ _ hm' hrg1 hw1 hz1
    obtain ⟨hA, -, -⟩ := aft h hH hf (hm'.kept hwf) hz0' hz8'
    have hw : ∀ p ∈ ws m, word st.data.dmem (F m + BitVec.ofNat 64 p.1) = p.2 := hH.words
    refine ⟨exit_ret (r := 0) rfl hFm (o := 32) (by decide) (hw (32, word m.dmem (rspOf m)) (by simp [ws])) hpc',
      exit_rsp hm' rfl hsp1 (k := 40) (f40 m), hA.room, ?_, fun t ht => hA.done t (by omega), hA.frame,
      ⟨exit_saved hm' rfl hFm hpop1 (fun p hp => ?_) (fun q hq hn => hH.kept q ?_), hA.data,
        by rw [hm'.df]; exact hH.df.trans h.df.symm⟩⟩
    · rw [hm'.word hwf (r := 1) (sz := 24) (by rw [hrg1]; rfl) rfl (by decide), hl1]
      show BinOp.apply .add .W64 (reg st.data .r14) (reg st.data .rsi) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.r14, hH.rsi]
      exact (SpecExtend.ofNat_add_toNat _ _).symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨by decide, hw (8, reg m .rbx) (by simp [ws])⟩
      · exact ⟨by decide, hw (16, reg m .r14) (by simp [ws])⟩
      · exact ⟨by decide, hw (24, reg m .r15) (by simp [ws])⟩
    · cases q <;> simp_all [calleeSaved, kept3]

/-- **From the loop's head** to the return. -/
theorem fromHeadW {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {i : Nat} (st : MachineState)
    (hH : LHead k m i st) : Eventually (wstepX Alloc.Reg (Wt m)) (Ret m) st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := Ret m) (fun n st => ∃ i, n = nOf m - i ∧ LHead k m i st)
    (fun _ st ⟨i, hn, hH⟩ => Eventually.monoWX (turnW hp h st hH) fun st' h' =>
      h'.elim .inl fun hH' => .inr ⟨nOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩)
    ⟨i, rfl, hH⟩

end

end X86.Pilot.SpecExtendWith

namespace X86.Pilot.SpecExtendWith

open X86.Sym X86.Code.F.Spec_extend_with_c4986e68 X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit

section
variable [AllocModel] [XHostV]

/-- **The contract with the registry kept for `n = 0`, without growth**: with room for the `n` elements. -/
theorem specNGLv {k : Nat} (hp : Placed code k)
 : SpecWX Alloc.Reg (Host.addrOf k) PreN Wt PostLv := by
  intro m hh
  obtain ⟨h, hng⟩ := hh
  obtain ⟨hW, hF, hE, hsp⟩ := fz h
  obtain ⟨hFm, hSm⟩ := fsMapped h (fun _ _ hs => hs)
  obtain ⟨hFn, aFS⟩ := frame_geo h
  let EA := Env.ofMachine m [(F m, 40), (selfOf m, 24)] (fun _ => 0) (Host.addrOf (k + 40)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hSm, h.hdr.sNw⟩, trivial⟩ (List.pairwise_pair.mpr aFS)
  have hm : Match EA SA m := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨((eval_ptr rfl 32).trans (f32 m)).symm, (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  have sN := h.hdr.sNw
  have sW := h.hdr.sW
  have sG := h.hdr.sG
  have wGa := h.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at sN b0
  unfold Apart at sW sG wGa
  have hsF : ∀ i < 24, ¬InRange (F m) 32 (selfOf m + BitVec.ofNat 64 i) := fun i hi hx => by
    rw [inRange_iff (by omega), hF, toNat_add_ofNat _ _ (by omega)] at hx; omega
  have hgF : ∀ i < size, ¬InRange (F m) 32 (base + BitVec.ofNat 64 i) := fun i hi hx => by
    rw [inRange_iff (by omega), hF, toNat_add_ofNat _ _ (by omega)] at hx; omega
  have hbF : ∀ i < lenW m.dmem (selfOf m) * 16, ¬InRange (F m) 32 (ptrW m.dmem (selfOf m) + BitVec.ofNat 64 i) := by
    intro i hi hx
    have hl := h.hdr.lenle
    have hc : capW m.dmem (selfOf m) ≠ 0 := by intro h0; rw [h0] at hl; omega
    obtain ⟨-, -, -, hnw, -, hw, -⟩ := h.hdr.own hc
    unfold NoWrap at hnw
    unfold Apart at hw
    rw [inRange_iff (by omega), hF, toNat_add_ofNat _ _ (by omega)] at hx
    omega
  have hFwin : ∀ q, InRange (F m) 32 q → InRange (WS m) (stack + 232) q := fun q hq => by
    rw [inRange_iff (by omega), hF] at hq
    rw [inRange_iff (h.wNw.mono (Nat.add_le_add_left (by decide) _))]
    omega
  have hframe : ∀ (S : SState) (st1 : MachineState), Match EA S st1.data →
      writesWithin S [(0, 8, 32)] = true → SameOutside m.dmem st1.data.dmem (InRange (F m) 32) := by
    intro S st1 hm1 hww
    have h' := hm1.sameOutside_range hwf hww (r := 0) (sz := 40) (lo := 0) (hi := 32) rfl (hFn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have hhdr : ∀ d, SameOutside m.dmem d (InRange (F m) 32) →
      ptrW d (selfOf m) = ptrW m.dmem (selfOf m) ∧ capW d (selfOf m) = capW m.dmem (selfOf m) ∧
        word d (selfOf m + BitVec.ofNat 64 16) = word m.dmem (selfOf m + BitVec.ofNat 64 16) := by
    intro d hf
    refine ⟨?_, ?_, hf.word fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hsF _ (by omega)⟩
    · unfold ptrW
      exact hf.word fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hsF _ (by omega)
    · unfold capW; rw [hf.word fun j hj => hsF j (by omega)]
  ok_split wA0_ok with hsp0 hpop0 hww0 hrg0
  ok_split wA1_ok with hdi hsi hdx hcx hr8 hsp1 hbx h14 h15 hkk hfo hww hrg
  ok_split wA2_ok with hat2 hfo2 hww2
  unfold at21 at hat2
  ok_split hat2 with hax2 hcx2 hsi2 hsp2 hbx2 h142 h152 hkk2 hrg2
  refine walk_thenWX hp wA hwf (by walk_ret)
    (allWithin_box wA wA_w (r := 0) (lo := 0) (hi := 32) rfl (by decide) (covF h)) rfl hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ =>
        .done _ ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · -- `n = 0`: the return
    have hn0 : nOf m = 0 := (n0_eval hc.1).mp rfl
    have hww0' : writesWithin wA.S0 [(0, 8, 32)] = true := hww0
    have hf1 := hframe _ _ hm1 hww0'
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    obtain ⟨-, -, hl1⟩ := hhdr _ hf1
    refine ⟨exit_ret (r := 0) rfl hFm (o := 32) (by decide) (by rw [f32]) hpc1,
      exit_rsp hm1 rfl hsp0 (k := 40) (f40 m),
      ⟨(Room.refl h.hdr (by rw [hn0]; exact h.hdr.lenle)).post hf1 hk1 (fun i hi => hsF i (by omega)) hbF hgF, ?_,
        fun t ht => absurd ht (by omega), hf1.mono fun q hq => .inr (.inr (.inr (.inr (hFwin q hq)))),
        exit_saved hm1 rfl hFm hpop0 (fun p hp => by simp at hp) (fun q _ _ => rfl), fun q _ hs => hk1 _ hs,
        by rw [hm1.df]; rfl⟩, fun _ => live_eq hf1 hgF⟩
    rw [hl1, hn0, Nat.add_zero]
    exact (ofNat_toNat' _).symm
  · exact absurd ((grC_eval h rfl hc.1).mp rfl) hng
  · -- no growth, `n ≠ 0`: the loop's head
    have hn0 : nOf m ≠ 0 := fun h0 => absurd ((n0_eval hc.2.1).mpr h0) (by decide)
    refine Eventually.monoWX (fromHeadW hp h (i := 0) st1 ?_) fun s ⟨a, b, c⟩ => ⟨a, b, c, fun h0 => absurd h0 hn0⟩
    have hreg : ∀ q s, wA.S2.reg q = some s → reg st1.data q = s.eval EA := fun q s hq => hm1.regs q s hq
    have hng : ¬(capOf m - lenOf m < nOf m) := fun hg => absurd ((grC_eval h rfl hc.1).mpr hg) (by decide)
    have hf1 := hframe _ _ hm1 hww2
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    obtain ⟨hp1, -, hl1⟩ := hhdr _ hf1
    have hl := h.hdr.lenle
    have hr : lenW m.dmem (selfOf m) + nOf m ≤ capW m.dmem (selfOf m) := by unfold capOf lenOf at hng; omega
    refine ⟨hpc1, by omega, ?_, ?_, ?_, (hreg _ _ hsp2).trans (eval_ptr rfl 8),
      (hreg _ _ hbx2).trans (ptr0 rfl), hreg _ _ h142, hreg _ _ h152,
      fun q hq => hreg _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk2 q hq)),
      (Room.refl h.hdr hr).post hf1 hk1 (fun i hi => hsF i (by omega)) hbF hgF, hl1,
      fun t ht => absurd ht (Nat.not_lt_zero _),
      hf1.mono fun q hq => .inr (.inr (.inr (.inr (hFwin q hq)))), wordsA h hm1 hwf hfo2 hrg2,
      fun q _ hs => hk1 _ hs, by rw [hm1.df]; exact h.df⟩
    · rw [hreg _ _ hax2]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (EA.load 1 16 8)
        (BitVec.ofNat 64 4)) (EA.load 1 8 8)) = _
      rw [load_eq (r := 1) (off := 8) rfl hSm (by decide), load_eq (r := 1) (off := 16) rfl hSm (by decide)]
      unfold slot
      rw [hp1]
      exact end16_eq _ _
    · rw [hreg _ _ hcx2, Nat.sub_zero]
      exact (ofNat_toNat' _).symm
    · rw [hreg _ _ hsi2]
      show EA.load 1 16 8 = _
      rw [load_eq (r := 1) rfl hSm (by decide)]

end

end X86.Pilot.SpecExtendWith

end
