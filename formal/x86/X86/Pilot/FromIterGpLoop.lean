module

public import X86.Pilot.FromIterGpRes
public meta import X86.Sym

/-!
# `Vec<F128>::from_iter` over bytes by `g_pow`: the loop's head

`Mem`: what every point of the loop keeps (the vector, the block, elements `0..i`). `Head`: the loop's head (54).
`Mem.keepW`: through writes below the frame or at its return-address slot. `fromD`: back from `reserve`, the empty
slice's return or the head.
-/

namespace X86.Pilot.FromIterGp

open X86.Sym X86.Code.F.From_iter_8f0289cc X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit

@[expose] public section

theorem zext8 (x : BitVec 64) : (UnOp.apply (.zext .W8) .W32 x).toNat = x.toNat % 256 := by
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
  omega

section
variable [AllocModel] [XHostV]

/-- What every point of the loop keeps: the vector, the block, elements `0..i` written. -/
structure Mem (m : MachineData) (p : BitVec 64) (i : Nat) (d : MachineData) : Prop where
  n0 : lenOf m ≠ 0
  le : i ≤ lenOf m
  cap : word d.dmem (slot m) = BitVec.ofNat 64 (lenOf m)
  ptr : word d.dmem (slot m + BitVec.ofNat 64 8) = p
  p0 : p ≠ 0
  fresh : Fresh m.dmem d.dmem p (16 * lenOf m)
  adds : Adds m.dmem d.dmem p (16 * lenOf m)
  done : ∀ t < i, word d.dmem (p + BitVec.ofNat 64 (16 * t)) = GPow.gLo m (bAt m t) ∧
    word d.dmem (p + BitVec.ofNat 64 (16 * t + 8)) = 0
  f : SameOutside m.dmem d.dmem (fun q => InRange p (16 * lenOf m) q ∨ InRange base size q ∨
    InRange (W m) (stack + 296) q)
  cf : CallFrame m (R 80 m) (ws m) d

/-- At the loop's head (54), elements `0..i` written. -/
structure Head (k : Nat) (m : MachineData) (p : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 54)
  lt : i < lenOf m
  rbx : reg st.data .rbx = outOf m
  rbp : reg st.data .rbp = p + BitVec.ofNat 64 (16 * i + 8)
  r12 : reg st.data .r12 = BitVec.ofNat 64 i
  r13 : reg st.data .r13 = 0
  r14 : reg st.data .r14 = srcOf m
  r15 : reg st.data .r15 = BitVec.ofNat 64 (lenOf m)
  rsp : rspOf st.data = R 80 m + BitVec.ofNat 64 8
  mem : Mem m p i st.data

/-- **Through writes below the frame or at its return-address slot**: the loop's memory kept. -/
theorem Mem.keepW {m : MachineData} (h : Pre m) {p : BitVec 64} {i : Nat} {d d' : MachineData} (hM : Mem m p i d)
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ q, X q → InRange (W m) (stack + 216) q ∨ InRange (R 80 m) 8 q) (hdf : d'.df = d.df)
    (hk : Kept d.dmem d'.dmem) : Mem m p i d' := by
  obtain ⟨hW, hR, hs, hE, hS⟩ := fz h
  obtain ⟨fM, fN, fG, fO, fS⟩ := h.frame
  have wN := h.wNw
  have hF := hM.fresh
  have h0 := h.sp
  have hn := hM.n0
  have aW : Apart p (16 * lenOf m) (W m) (stack + 304) :=
    AllocZeroed.fresh_apart hF (by omega) h.wMap (by omega) h.wNw
  have notX : ∀ q, X q → (q.toNat < (R 80 m).toNat + 8 ∧ (W m).toNat ≤ q.toNat) := fun q hq => by
    rcases hX q hq with hx | hx
    · rw [inRange_iff (wN.mono (by omega)), hW] at hx; rw [hR, hW]; omega
    · rw [inRange_iff (fN.mono (by omega)), hR] at hx; rw [hR, hW]; omega
  have kw : ∀ o, 8 ≤ o → o + 8 ≤ 88 → word d'.dmem (R 80 m + BitVec.ofNat 64 o) =
      word d.dmem (R 80 m + BitVec.ofNat 64 o) := fun o h1 h2 => hf.word fun j hj hx => by
    have := notX _ hx
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by unfold NoWrap at fN; omega)] at this
    omega
  have hlv : ∀ q, live d'.dmem q = live d.dmem q := live_eq hf fun j hj hx => by
    have := notX _ hx
    have g := h.wG
    have b0 := base_nw (self := ‹AllocModel›)
    unfold Apart at g
    unfold NoWrap at b0
    rw [toNat_add_ofNat _ _ (by omega)] at this
    rw [hW] at g
    omega
  have notB : ∀ j < 16 * lenOf m, ¬X (p + BitVec.ofNat 64 j) := fun j hj hx => by
    have := notX _ hx
    have a := aW
    have pN := hF.1
    unfold Apart at a
    unfold NoWrap at pN
    rw [toNat_add_ofNat _ _ (by omega)] at this
    rw [hW] at a
    omega
  refine ⟨hn, hM.le, ?_, ?_, hM.p0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk, hF.2.2.2⟩,
    ⟨by rw [hlv]; exact hM.adds.1, fun q hq => (hlv q).trans (hM.adds.2 q hq), hM.adds.3⟩, fun t ht => ?_,
    (hM.f.trans hf).mono fun q hq => ?_, hM.cf.keep hf (fun pr hpr j hj hx => ?_) hdf hk⟩
  · rw [show slot m = R 80 m + BitVec.ofNat 64 8 from rfl, kw 8 (by omega) (by omega)]; exact hM.cap
  · rw [← hsl m 8, kw 16 (by omega) (by omega)]; exact (congrArg _ (hsl m 8)).trans hM.ptr
  · have hl := hM.le
    have pN := hF.1
    unfold NoWrap at pN
    rw [hf.word fun j hj hx => notB (16 * t + j) (by omega)
        (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx; exact hx),
      hf.word fun j hj hx => notB (16 * t + 8 + j) (by omega)
        (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx; exact hx)]
    exact hM.done t ht
  · rcases hq with hq | hq
    · exact hq
    · rcases hX q hq with hx | hx
      · exact .inr (.inr (hx.mono (by omega)))
      · rw [inRange_iff (fN.mono (by omega)), hR] at hx
        exact .inr (.inr ((inRange_iff (wN.mono (by omega))).mpr (by rw [hW]; omega)))
  · have ho' : 32 ≤ pr.1 ∧ pr.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have := notX _ hx
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by unfold NoWrap at fN; omega)] at this
    omega

omit [AllocModel] [XHostV] in
/-- The pops: the caller's callee-saved registers from the frame. -/
theorem pops {m : MachineData} {d : MachineData} (hcf : CallFrame m (R 80 m) (ws m) d) :
    ∀ pr ∈ [(Reg64.rbx, 32), (.r12, 40), (.r13, 48), (.r14, 56), (.r15, 64), (.rbp, 72)],
      pr.2 + 8 ≤ 88 ∧ word d.dmem (R 80 m + BitVec.ofNat 64 pr.2) = reg m pr.1 := by
  intro pr hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, hcf.word_at (by simp [ws])⟩
  · exact ⟨by decide, hcf.word_at (by simp [ws])⟩
  · exact ⟨by decide, hcf.word_at (by simp [ws])⟩
  · exact ⟨by decide, hcf.word_at (by simp [ws])⟩
  · exact ⟨by decide, hcf.word_at (by simp [ws])⟩
  · exact ⟨by decide, hcf.word_at (by simp [ws])⟩

omit [AllocModel] [XHostV] in
/-- Every callee-saved register is popped. -/
theorem keepNone {m d : MachineData} :
    ∀ q, calleeSaved q = true → q ∉ ([(Reg64.rbx, 32), (.r12, 40), (.r13, 48), (.r14, 56), (.r15, 64), (.rbp, 72)] :
      List (Reg64 × Nat)).map Prod.fst → reg d q = reg m q := by
  intro q hq hq'
  have := calleeSaved_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp) hq'

/-- A frame through the walk's writes in the frame (from 24) and `out`. -/
theorem frameOut {m : MachineData} (h : Pre m) {p : BitVec 64} {d d' : DataMem}
    (hf0 : SameOutside m.dmem d (fun q => InRange p (16 * lenOf m) q ∨ InRange base size q ∨
      InRange (W m) (stack + 296) q))
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → InRange (R 80 m + BitVec.ofNat 64 24) 8 q ∨ InRange (outOf m) 24 q ∨
      InRange p (16 * lenOf m) q) :
    SameOutside m.dmem d' (fun q => InRange (outOf m) 24 q ∨ InRange p (16 * lenOf m) q ∨ InRange base size q ∨
      InRange (W m) (stack + 296) q) := by
  obtain ⟨hW, hR, hs, hE, -⟩ := fz h
  have fN := h.frame.2.1
  have wN := h.wNw
  refine (hf0.trans hf).mono fun q hq => ?_
  rcases hq with (hq | hq | hq) | hq
  · exact .inr (.inl hq)
  · exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr hq))
  · rcases hX q hq with hq | hq | hq
    · have hq' := hq.widen0 (by decide : 24 + 8 ≤ 32) (fN.mono (by omega))
      rw [inRange_iff (fN.mono (by omega)), hR] at hq'
      exact .inr (.inr (.inr ((inRange_iff (wN.mono (by omega))).mpr (by rw [hW]; omega))))
    · exact .inl hq
    · exact .inr (.inl hq)

/-- **Back from `reserve`**: the empty slice's return, or the loop's head. -/
theorem fromD {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {p : BitVec 64} {st : MachineState}
    (hD : AtD k m p st) : Eventually (stepX) (fun st' => Ret m st' ∨ Head k m p 0 st') st := by
  obtain ⟨hW, hR, hs, hE, hS⟩ := fz h
  obtain ⟨fM, fN, fG, fO, fS⟩ := h.frame
  have hle := h.le
  have hk := hD.o.cf.kept
  have fM1 := fM.of_kept hk
  have oM1 := h.oMap.of_kept hk
  let ED := Env.ofMachine st.data [(R 80 m, 88), (outOf m, 24)] (fun _ => 0) 0
  have hwf : ED.WF := Env.wf_of ⟨⟨fM1, fN⟩, ⟨oM1, h.oNw⟩, trivial⟩ (List.pairwise_pair.mpr fO)
  have hm : Match ED SD st.data := by
    have h0 : Match ED (init [88, 24] [(.r13, .ptr 0 8), (.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hD.r13.trans (eval_ptr rfl 8).symm, hD.rsp.trans (eval_ptr rfl 8).symm,
        trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show reg st.data .rbx = ED.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := outOf m) (n := 24) rfl, hD.rbx, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  have hz : ∀ b, (SBool.cmp .eq .W64 (.reg .r14) (.reg .r12)).eval ED = b → (b = true ↔ lenOf m = 0) :=
    fun b hb => by
      rw [← hb, lenOf_eq h]
      show (CmpOp.apply .eq .W64 (reg st.data .r14) (reg st.data .r12)) = true ↔ _
      simp only [CmpOp.apply, low_W64, beq_iff_eq]
      rw [hD.r12, hD.r14]
      unfold srcOf at hle ⊢
      constructor
      · intro e
        rw [← e]
        omega
      · intro e
        exact BitVec.eq_of_toNat_eq (by omega)
  have hL : ∀ o, o + 8 ≤ 88 → (Sym.load 0 o 8).eval ED = word st.data.dmem (R 80 m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl fM1 ho
  have hcap : (Sym.load 0 8 8).eval ED = BitVec.ofNat 64 (lenOf m) := (hL 8 (by decide)).trans hD.cap
  have hptr : (Sym.load 0 16 8).eval ED = p := (hL 16 (by decide)).trans
    ((congrArg (word st.data.dmem) (hsl m 8)).trans hD.ptr)
  have hlen : (Sym.load 0 24 8).eval ED = 0 := (hL 24 (by decide)).trans
    ((congrArg (word st.data.dmem) (hsl m 16)).trans hD.len)
  ok_split wD0_ok with hsp0 hpop0 hl0 hl8 hl16 hww0 hr0
  ok_split wD1_ok with hbp1 h121 h131 hsp1 hbx1 h141 h151 hmem1 hr1
  refine walk_then hp wD hwf (by walk_ret) hD.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · -- The empty slice.
    have hn : lenOf m = 0 := (hz _ hc.1).mp rfl
    obtain ⟨hp8, hSm⟩ := hD.o.z hn
    have hf : SameOutside st.data.dmem st'.data.dmem (fun q => InRange (R 80 m + BitVec.ofNat 64 24) 8 q ∨
        InRange (outOf m) 24 q) :=
      (hm'.sameOutside_within hwf hww0).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          unfold NoWrap at fN
          exact .inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
            ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inr ((inRange_iff h.oNw).mpr ⟨by omega, by omega⟩)
    have hk' := hm'.kept hwf
    have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hf fun i hi hx => by
      rcases hx with hx | hx
      · exact not_inRange_of_apart fG.symm base_nw fN hi (hx.widen0 (by decide : 24 + 8 ≤ 88) fN)
      · exact not_inRange_of_apart h.oG.symm base_nw h.oNw hi hx
    have hWo : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym wD.S0.mem 1 o 8).eval ED := fun o ho => hm'.word hwf (r := 1) (sz := 24) (by rw [hr0]; rfl) rfl ho
    have hb8 : blk m st'.data = p := by unfold blk; rw [hWo 8 (by decide), hl8, hptr]
    refine ⟨exit_ret (r := 0) rfl fM1 (o := 80) (by decide) (hD.o.cf.word_at (by simp [ws])) hpc',
      exit_rsp hm' rfl hsp0 (k := 88) (r88 m), ?_⟩
    unfold Post
    rw [hb8]
    refine ⟨?_, by rw [hWo 16 (by decide), hl16, hlen, hn]; rfl, fun _ => ⟨hp8, fun q => (hlv q).trans (hSm q)⟩,
      fun h' => absurd hn h', frameOut h hD.o.f hf fun q hq => hq.elim .inl (.inr ∘ .inl),
      exit_saved hm' rfl fM1 hpop0 (pops hD.o.cf) keepNone, hk.trans hk', hm'.df.trans hD.o.cf.df⟩
    have e := hWo 0 (by decide)
    rw [BitVec.add_zero] at e
    rw [e, hl0, hcap]
  · -- The loop's head.
    have hn : lenOf m ≠ 0 := fun h0 => absurd ((hz _ hc.1).mpr h0) (by decide)
    obtain ⟨hp0, hF, hA⟩ := hD.o.own hn
    have hww1 : writesWithin wD.S1 [] = true := by unfold writesWithin; rw [hmem1]; rfl
    have hf : SameOutside st.data.dmem st'.data.dmem (fun _ => False) :=
      (hm'.sameOutside_within hwf hww1).mono fun q ⟨pr, hpr, _⟩ => absurd hpr List.not_mem_nil
    have hk' := hm'.kept hwf
    have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hf fun _ _ hx => hx
    have hreg : ∀ q s, wD.S1.reg q = some s → reg st'.data q = s.eval ED := fun q s hq => hm'.regs q s hq
    refine ⟨hpc', by omega, (hreg _ _ hbx1).trans hD.rbx, ?_, (hreg _ _ h121).trans rfl, (hreg _ _ h131).trans hlen,
      (hreg _ _ h141).trans hD.r14, (hreg _ _ h151).trans hD.r15, (hreg _ _ hsp1).trans (eval_ptr rfl 8),
      ⟨hn, Nat.zero_le _, (hf.word fun _ _ h => h).trans hD.cap, (hf.word fun _ _ h => h).trans hD.ptr, hp0,
        ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩,
        ⟨by rw [hlv]; exact hA.1, fun q hq => (hlv q).trans (hA.2 q hq),
            hA.3⟩, fun t ht => absurd ht (Nat.not_lt_zero _),
        (hD.o.f.trans hf).mono fun q hq => hq.elim id False.elim, hD.o.cf.keep hf (fun _ _ _ _ h => h) hm'.df hk'⟩⟩
    rw [hreg _ _ hbp1]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64
      (BinOp.apply .shl .W64 ((Sym.load 0 24 8).eval ED) (BitVec.ofNat 64 4)) ((Sym.load 0 16 8).eval ED)) = _
    rw [hptr, hlen, show BinOp.apply .shl .W64 (0 : BitVec 64) (BitVec.ofNat 64 4) = 0 from rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show (0 : BitVec 64) + p = p from BitVec.zero_add p, BitVec.add_comm]

end

end

end X86.Pilot.FromIterGp
