module

public import X86.Pilot.FromIter4Res
public meta import X86.Sym

/-!
# `Vec<E>::from_iter` over a slice of `F128`: the copy loop

`fromD`: back from `reserve`, the empty slice's return or the loop's head (`Head`, RDX `-i`, R15 `-n`). `turn`: element
`i` moved, the head with `i + 1`, or `out` and the return.
-/

namespace X86.Pilot.FromIter4

open X86.Sym X86.Code.F.From_iter_d085f9ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit

@[expose] public section

theorem neg_sub1 (i : Nat) : -BitVec.ofNat 64 i - 1#64 = -BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.ofNat_add, BitVec.neg_add, BitVec.sub_eq_add_neg]

theorem neg_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    -BitVec.ofNat 64 a = -BitVec.ofNat 64 b ↔ a = b := by
  rw [BitVec.neg_inj]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  · intro h; rw [h]

theorem zero_sub_neg (i : Nat) : (0 : BitVec 64) - -BitVec.ofNat 64 i = BitVec.ofNat 64 i := by
  show 0#64 - _ = _
  rw [BitVec.zero_sub, BitVec.neg_neg]

section
variable [AllocModel] [XHostV]

/-- At the copy loop's head, elements `0..i` moved. -/
structure Head (k : Nat) (m : MachineData) (p : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 48)
  lt : i < cntOf m
  rax : reg st.data .rax = 0
  rbx : reg st.data .rbx = outOf m
  rcx : reg st.data .rcx = p
  rdx : reg st.data .rdx = -BitVec.ofNat 64 i
  rsi : reg st.data .rsi = BitVec.ofNat 64 (8 + 16 * i)
  r13 : reg st.data .r13 = slot m
  r14 : reg st.data .r14 = srcOf m
  r15 : reg st.data .r15 = -BitVec.ofNat 64 (cntOf m)
  rbp : reg st.data .rbp = reg m .rbp
  rsp : rspOf st.data = R 80 m + BitVec.ofNat 64 8
  cap : word st.data.dmem (slot m) = BitVec.ofNat 64 (cntOf m)
  ptr : word st.data.dmem (slot m + BitVec.ofNat 64 8) = p
  p0 : p ≠ 0
  fresh : Fresh m.dmem st.data.dmem p (lenOf m)
  adds : Adds m.dmem st.data.dmem p (lenOf m)
  done : ∀ t < i, Moved m.dmem st.data.dmem (srcOf m) p t
  f : SameOutside m.dmem st.data.dmem (fun q => InRange p (lenOf m) q ∨ InRange base size q ∨
    InRange (W m) (stack + 296) q)
  cf : CallFrame m (R 80 m) (ws m) st.data

omit [AllocModel] [XHostV] in
/-- The pops: the caller's callee-saved registers from the frame. -/
theorem pops {m : MachineData} {d : MachineData} (hcf : CallFrame m (R 80 m) (ws m) d) :
    ∀ pr ∈ [(Reg64.rbx, 40), (.r12, 48), (.r13, 56), (.r14, 64), (.r15, 72)],
      pr.2 + 8 ≤ 88 ∧ word d.dmem (R 80 m + BitVec.ofNat 64 pr.2) = reg m pr.1 := by
  intro pr hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, hcf.word_at (by simp [ws])⟩
  · exact ⟨by decide, hcf.word_at (by simp [ws])⟩
  · exact ⟨by decide, hcf.word_at (by simp [ws])⟩
  · exact ⟨by decide, hcf.word_at (by simp [ws])⟩
  · exact ⟨by decide, hcf.word_at (by simp [ws])⟩

omit [AllocModel] [XHostV] in
/-- The callee-saved register no pop restores: RBP. -/
theorem keepBp {m : MachineData} {d : MachineData} (h : reg d .rbp = reg m .rbp) :
    ∀ q, calleeSaved q = true → q ∉ ([(Reg64.rbx, 40), (.r12, 48), (.r13, 56), (.r14, 64), (.r15, 72)] :
      List (Reg64 × Nat)).map Prod.fst → reg d q = reg m q := by
  intro q hq hq'
  have := calleeSaved_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (by simp) hq'
  · exact h
  · exact absurd (by simp) hq'
  · exact absurd (by simp) hq'
  · exact absurd (by simp) hq'
  · exact absurd (by simp) hq'

omit [XHostV] in
/-- A frame through the walk's writes in the frame (from 32) and `out`. -/
theorem frameOut {m : MachineData} (h : Pre m) {p : BitVec 64} {d d' : DataMem}
    (hf0 : SameOutside m.dmem d (fun q => InRange p (lenOf m) q ∨ InRange base size q ∨
      InRange (W m) (stack + 296) q))
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → InRange (R 80 m + BitVec.ofNat 64 32) 8 q ∨ InRange (outOf m) 24 q ∨ InRange p (lenOf m) q) :
    SameOutside m.dmem d' (fun q => InRange (outOf m) 24 q ∨ InRange p (lenOf m) q ∨ InRange base size q ∨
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
    · have hq' := hq.widen0 (by decide : 32 + 8 ≤ 40) (fN.mono (by omega))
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
    have h0 : Match ED (init [88, 24] [(.r13, .ptr 0 16), (.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hD.r13.trans (eval_ptr rfl 16).symm, hD.rsp.trans (eval_ptr rfl 8).symm,
        trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show reg st.data .rbx = ED.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := outOf m) (n := 24) rfl, hD.rbx, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  have hz : ∀ b, (SBool.cmp .eq .W64 (.reg .r12) (.reg .r14)).eval ED = b → (b = true ↔ lenOf m = 0) :=
    fun b hb => by
      rw [← hb, lenOf_eq h]
      show (CmpOp.apply .eq .W64 (reg st.data .r12) (reg st.data .r14)) = true ↔ _
      simp only [CmpOp.apply, low_W64, beq_iff_eq]
      rw [hD.r12, hD.r14]
      unfold srcOf at hle ⊢
      constructor
      · intro e
        rw [e]
        omega
      · intro e
        exact BitVec.eq_of_toNat_eq (by omega)
  have hL : ∀ o, o + 8 ≤ 88 → (Sym.load 0 o 8).eval ED = word st.data.dmem (R 80 m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl fM1 ho
  have hcap : (Sym.load 0 16 8).eval ED = BitVec.ofNat 64 (cntOf m) := (hL 16 (by decide)).trans hD.cap
  have hptr : (Sym.load 0 24 8).eval ED = p := (hL 24 (by decide)).trans
    ((congrArg (word st.data.dmem) (hsl m 8)).trans hD.ptr)
  have hlen : (Sym.load 0 32 8).eval ED = 0 := (hL 32 (by decide)).trans
    ((congrArg (word st.data.dmem) (hsl m 16)).trans hD.len)
  ok_split wD0_ok with hsp0 hpop0 hl0 hl8 hl16 hww0 hr0
  ok_split wD1_ok with hax1 hcx1 hdx1 hsi1 hsp1 h131 h151 hbx1 hbp1 h141 hmem1 hr1
  refine walk_then hp wD hwf (by walk_ret) hD.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · -- The empty slice.
    have hn : lenOf m = 0 := (hz _ hc.1).mp rfl
    have hc0 : cntOf m = 0 := by unfold cntOf; rw [hn]
    obtain ⟨hp8, hSm⟩ := hD.o.z hn
    have hf : SameOutside st.data.dmem st'.data.dmem (fun q => InRange (R 80 m + BitVec.ofNat 64 32) 8 q ∨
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
      · exact not_inRange_of_apart fG.symm base_nw fN hi (hx.widen0 (by decide : 32 + 8 ≤ 88) fN)
      · exact not_inRange_of_apart h.oG.symm base_nw h.oNw hi hx
    have hWo : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym wD.S0.mem 1 o 8).eval ED := fun o ho => hm'.word hwf (r := 1) (sz := 24) (by rw [hr0]; rfl) rfl ho
    have hb8 : blk m st'.data = p := by unfold blk; rw [hWo 8 (by decide), hl8, hptr]
    refine ⟨exit_ret (r := 0) rfl fM1 (o := 80) (by decide) (hD.o.cf.word_at (by simp [ws])) hpc',
      exit_rsp hm' rfl hsp0 (k := 88) (r88 m), ?_⟩
    unfold Post
    rw [hb8]
    refine ⟨?_, by rw [hWo 16 (by decide), hl16, hlen, hc0]; rfl, fun _ => ⟨hp8, fun q => (hlv q).trans (hSm q)⟩,
      fun h' => absurd hn h', frameOut h hD.o.f hf fun q hq => hq.elim .inl (.inr ∘ .inl),
      exit_saved hm' rfl fM1 hpop0 (pops hD.o.cf) (keepBp hD.rbp), hk.trans hk', hm'.df.trans hD.o.cf.df⟩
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
    refine ⟨hpc', by unfold cntOf; have := h.l16; omega, (hreg _ _ hax1).trans hlen, (hreg _ _ hbx1).trans hD.rbx,
      ?_, (hreg _ _ hdx1).trans (by show BitVec.ofNat 64 0 = -BitVec.ofNat 64 0; rfl), (hreg _ _ hsi1).trans rfl,
      (hreg _ _ h131).trans (eval_ptr rfl 16), (hreg _ _ h141).trans hD.r14, ?_, (hreg _ _ hbp1).trans hD.rbp,
      (hreg _ _ hsp1).trans (eval_ptr rfl 8), (hf.word fun _ _ h => h).trans hD.cap,
      (hf.word fun _ _ h => h).trans hD.ptr, hp0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩,
      ⟨by rw [hlv]; exact hA.1, fun q hq => (hlv q).trans (hA.2 q hq), hA.3⟩, fun t ht => absurd ht (Nat.not_lt_zero _),
      (hD.o.f.trans hf).mono fun q hq => hq.elim id False.elim, hD.o.cf.keep hf (fun _ _ _ _ h => h) hm'.df hk'⟩
    · rw [hreg _ _ hcx1]
      show BinOp.apply .add .W64 ((Sym.load 0 24 8).eval ED)
        (BinOp.apply .shl .W64 ((Sym.load 0 32 8).eval ED) (BitVec.ofNat 64 4)) = p
      rw [hptr, hlen, show BinOp.apply .shl .W64 (0 : BitVec 64) (BitVec.ofNat 64 4) = 0 from rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_zero p
    · rw [hreg _ _ h151]
      show UnOp.apply .neg .W64 (reg st.data .r15) = _
      simp only [UnOp.apply, low_W64, ext_W64]
      rw [hD.r15]

end

end

end X86.Pilot.FromIter4
