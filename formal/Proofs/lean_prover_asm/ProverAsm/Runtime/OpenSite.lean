module

public import ProverAsm.Runtime.OpenView

/-!
# A site's state at the opening, for the check

`openSt` (`OpenCheck`) is the check's state at a site's opening: RSP, the register of the pool, each other register and each own slot by its variable. The two certificates that the
check takes besides are computed from the site's code: the state at the loop's cut (`cutOf`) and the callee-saved registers at `drain`'s call (`finalsOf`). Nothing is trusted in
them: `check` accepts or refuses them.

`ctx_ok_of`, `mem_of` and `sat_open` give the premises of `quietOpen_view` from the runtime's state at the opening (`RtAt`: the live blocks are mapped and do not wrap
around) and `PoolThere`.
-/

namespace ProverAsm.Runtime.Open

open NativeRustcX64 NativeRustcX64.Sym

public section

variable [Kraken.Labels] {K : Ctx}

omit [Kraken.Labels] in
theorem v_reg {t : Nat} {w : BitVec 64} {i : Nat} (hi : i < 16) : K.v t w (20 + i) = K.ini ((allRegs[i]?).getD .rax) := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [Kraken.Labels] in
theorem v_slot {t : Nat} {w : BitVec 64} {o : Nat} : K.v t w (100 + o) = K.sl o := by
  rw [Nat.add_comm]
  show (if o + 100 < 100 then _ else K.sl (o + 100 - 100)) = _
  rw [ite_eq_right (by omega), Nat.add_sub_cancel]

/-- **The site's state at the opening is the one that the check starts from.** -/
theorem sat_open {pR : Reg64} {ps : List Nat} {d : MachineData} (hm : Mem K d.dmem) (hF : d.regs.get64 .rsp = K.F) (hp : d.regs.get64 pR = K.p)
    (hini : K.ini = fun r ↦ d.regs.get64 r) (hg : Bytes d.dmem K.p 8 K.g0) (hsl : ∀ o ∈ K.C.rd, Bytes d.dmem (K.F + BitVec.ofNat 64 o) 8 (K.sl o))
    (hps : ∀ o ∈ ps, K.sl o = K.p) (hdf : d.df = false) : Sat K 0 1#64 (openSt pR ps K.C) d := by
  refine ⟨⟨fun x hx ↦ ?_, fun _ h ↦ (by cases h)⟩, ⟨fun x hx ↦ ?_, ⟨rfl, hg⟩, hm, fun h ↦ (by cases h), fun h ↦ (by rcases h with h | h <;> cases h), by decide,
    fun h ↦ (by cases h)⟩, hdf⟩
  · have hall : ∀ y ∈ allRegs.zipIdx, y.2 < 16 ∧ (allRegs[y.2]?).getD .rax = y.1 := by decide
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨rfl, hF⟩
    · obtain ⟨y, hy, he⟩ := List.mem_filterMap.1 hx
      obtain ⟨h1, h2⟩ := hall y hy
      split at he
      · cases he
      · split at he
        · rename_i h
          cases he
          refine ⟨rfl, ?_⟩
          show d.regs.get64 y.1 = K.p
          rw [h]; exact hp
        · cases he
          refine ⟨rfl, ?_⟩
          show d.regs.get64 y.1 = K.v 0 1#64 (20 + y.2)
          rw [v_reg h1, h2, hini]
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
    by_cases h : ps.contains o = true
    · simp only [h, ite_true]
      refine ⟨by decide, List.mem_append_left _ ho, ?_⟩
      show Bytes d.dmem (K.F + BitVec.ofNat 64 o) 8 K.p
      rw [← hps o (List.contains_iff_mem.1 h)]
      exact hsl o ho
    · simp only [Bool.not_eq_true] at h
      simp only [h, Bool.false_eq_true, ite_false]
      refine ⟨?_, List.mem_append_left _ ho, ?_⟩
      · show (!([4, 5, 7] : List Nat).contains (100 + o)) = true
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_cons, List.not_mem_nil, or_false]
        omega
      · show Bytes d.dmem (K.F + BitVec.ofNat 64 o) 8 (K.v 0 1#64 (100 + o))
        rw [v_slot]
        exact hsl o ho

section
variable {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {cell : BitVec 64} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {job : Job} {m : MachineData}

/-- **What a site must know of its addresses**, from the runtime's state in a memory `d` and the pool at the view `m`. The site shows of its frame: there is room below it (`hF`), its own slots
do not wrap around (`hown`) and are apart (`hsep`), and none of them is the pool's, its threads', the runtime's GOT's or `drain`'s stack (`hoff`). -/
theorem ctx_ok_of {d : DataMem} (hrt : RtAt rt σ d) (h : PoolThere S K.T tbs off cell σ lines job K.wp m) (hp : reg m .rdi = K.p) (hsp : rspOf m = K.F - 8#64)
    (hthr : K.thr = σ.thr) (hN : K.N = S + drainFrame) (hap : Apart K.p poolBytes K.wp (workerBytes * K.T)) (hgs : ∀ q, scratchRet m (S + drainFrame) q → GotApart q 1)
    (hF : K.N + 8 ≤ K.F.toNat) (hown : ∀ o ∈ K.C.own, K.F.toNat + o + 8 ≤ 2 ^ 64) (hsep : ∀ o ∈ K.C.own, ∀ o' ∈ K.C.own, o ≠ o' → o + 8 ≤ o' ∨ o' + 8 ≤ o)
    (hoff : ∀ q, K.In .own q → ¬ PoolMem K.p K.wp K.T m.dmem q ∧ ¬ LateMem σ K.T tbs q ∧ GotApart q 1 ∧ ¬ scratchRet m (S + drainFrame) q) : K.Ok := by
  have hl := h.live
  have hfar := h.far
  have hlate := h.late h.two
  rw [hp] at hl hfar hlate
  have hlm := hrt.2.1.2.2
  have hstk : ∀ q, K.In .stk q → scratchRet m (S + drainFrame) q := fun q hq ↦ by
    have hq : InRange (K.F - 8#64 - BitVec.ofNat 64 K.N) (K.N + 8) q := hq
    show InRange (rspOf m - BitVec.ofNat 64 (S + drainFrame)) (S + drainFrame + 8) q
    rw [hsp, ← hN]
    exact hq
  have hpm : ∀ q, K.In .pool q → PoolMem K.p K.wp K.T m.dmem q := fun q hq ↦ ⟨h.two, .inl hq⟩
  have ham : ∀ q, K.In .arr q → PoolMem K.p K.wp K.T m.dmem q := fun q hq ↦ ⟨h.two, .inr (.inl hq)⟩
  have hrm : ∀ q, K.In .recd q → LateMem σ K.T tbs q := by
    rintro q ⟨i, h0, hi, hq⟩
    rw [hthr] at hq
    exact .inl (.inl ⟨i, h0, hi, .inl hq⟩)
  have hgm : ∀ q, K.In .got q → ¬ GotApart q 1 := fun q hq ha ↦ by
    refine ha "syscall" (by simp [runtimeSyms]) (q - gotAddr "syscall").toNat hq ?_
    rw [at_off]
    simp [InRange]
  have hpnw : NoWrap K.p poolBytes := (hlm _ hl.1).2.1
  have hanw : NoWrap K.wp (workerBytes * K.T) := (hlm _ hl.2.1).2.1
  have e1 : ∀ q, K.In .pool q → K.In .arr q → False := fun q h1 h2 ↦ by
    have h1 : InRange K.p poolBytes q := h1
    have h2 : InRange K.wp (workerBytes * K.T) q := h2
    unfold NoWrap at hpnw hanw
    unfold Apart at hap
    rw [inRange_iff hpnw] at h1
    rw [inRange_iff hanw] at h2
    omega
  have e2 : ∀ q, K.In .pool q → K.In .recd q → False := fun q h1 h2 ↦ (hlate q (hrm q h2)).1 h1
  have e3 : ∀ q, K.In .pool q → K.In .own q → False := fun q h1 h2 ↦ (hoff q h2).1 (hpm q h1)
  have e4 : ∀ q, K.In .pool q → K.In .stk q → False := fun q h1 h2 ↦ (hfar q (.inl (hpm q h1))).2 (hstk q h2)
  have e5 : ∀ q, K.In .pool q → K.In .got q → False := fun q h1 h2 ↦ hgm q h2 (hfar q (.inl (hpm q h1))).1.2.1
  have e6 : ∀ q, K.In .arr q → K.In .recd q → False := fun q h1 h2 ↦ (hlate q (hrm q h2)).2.1 h1
  have e7 : ∀ q, K.In .arr q → K.In .own q → False := fun q h1 h2 ↦ (hoff q h2).1 (ham q h1)
  have e8 : ∀ q, K.In .arr q → K.In .stk q → False := fun q h1 h2 ↦ (hfar q (.inl (ham q h1))).2 (hstk q h2)
  have e9 : ∀ q, K.In .arr q → K.In .got q → False := fun q h1 h2 ↦ hgm q h2 (hfar q (.inl (ham q h1))).1.2.1
  have e10 : ∀ q, K.In .recd q → K.In .own q → False := fun q h1 h2 ↦ (hoff q h2).2.1 (hrm q h1)
  have hrf : ∀ q, K.In .recd q → _ := fun q h1 ↦ hfar q (.inr (.inr (.inr (.inl (hrm q h1)))))
  have e11 : ∀ q, K.In .recd q → K.In .stk q → False := fun q h1 h2 ↦ (hrf q h1).2 (hstk q h2)
  have e12 : ∀ q, K.In .recd q → K.In .got q → False := fun q h1 h2 ↦ hgm q h2 (hrf q h1).1.2.1
  have e13 : ∀ q, K.In .own q → K.In .stk q → False := fun q h1 h2 ↦ (hoff q h1).2.2.2 (hstk q h2)
  have e14 : ∀ q, K.In .own q → K.In .got q → False := fun q h1 h2 ↦ hgm q h2 (hoff q h1).2.2.1
  have e15 : ∀ q, K.In .stk q → K.In .got q → False := fun q h1 h2 ↦ hgm q h2 (hgs q (hstk q h1))
  refine ⟨h.two, hanw, hpnw, fun i h0 hi ↦ ?_, (hrt.2.2.1 "syscall" (by simp [runtimeSyms])).2.1, hF, hown, hsep, fun z z' q h1 h2 ↦ ?_⟩
  · rw [hthr]
    exact (hlm _ (hl.2.2.2 i h0 hi).1).2.1
  · cases z <;> cases z' <;> first
      | rfl
      | exact (e1 q h1 h2).elim | exact (e1 q h2 h1).elim | exact (e2 q h1 h2).elim | exact (e2 q h2 h1).elim | exact (e3 q h1 h2).elim | exact (e3 q h2 h1).elim
      | exact (e4 q h1 h2).elim | exact (e4 q h2 h1).elim | exact (e5 q h1 h2).elim | exact (e5 q h2 h1).elim | exact (e6 q h1 h2).elim | exact (e6 q h2 h1).elim
      | exact (e7 q h1 h2).elim | exact (e7 q h2 h1).elim | exact (e8 q h1 h2).elim | exact (e8 q h2 h1).elim | exact (e9 q h1 h2).elim | exact (e9 q h2 h1).elim
      | exact (e10 q h1 h2).elim | exact (e10 q h2 h1).elim | exact (e11 q h1 h2).elim | exact (e11 q h2 h1).elim | exact (e12 q h1 h2).elim | exact (e12 q h2 h1).elim
      | exact (e13 q h1 h2).elim | exact (e13 q h2 h1).elim | exact (e14 q h1 h2).elim | exact (e14 q h2 h1).elim | exact (e15 q h1 h2).elim | exact (e15 q h2 h1).elim

/-- **The memory that the window reads and does not write**, at the opening. -/
theorem mem_of {d : DataMem} (hrt : RtAt rt σ d) (hl : PoolLive σ K.p K.wp K.T d) (hthr : K.thr = σ.thr) (hT : 24 * K.T ≤ 2 ^ 64)
    (hwp : WordAt d (K.p + BitVec.ofNat 64 poolWorkers) 8 K.wp.toNat) (hlen : WordAt d (K.p + BitVec.ofNat 64 poolWorkersLen) 8 K.T)
    (hown : ∀ q, K.In .own q → (d.get? q).isSome) (hstk : ∀ q, K.In .stk q → (d.get? q).isSome) : Mem K d := by
  have hlm := hrt.2.1.2.2
  have hg := (hrt.2.2.1 "syscall" (by simp [runtimeSyms])).1
  have blk : ∀ {b : BitVec 64 × Nat} {q : BitVec 64}, b ∈ σ.live → InRange b.1 b.2 q → (d.get? q).isSome := fun {b q} hb hq ↦ by
    have := (hlm b hb).1 _ hq
    rwa [at_off] at this
  have arr : ∀ q, K.In .arr q → (d.get? q).isSome := fun q hq ↦ blk (b := (K.wp, workerBytes * K.T)) hl.2.1 hq
  refine ⟨?_, ?_, ?_, fun z q hq ↦ ?_, fun i h0 hi ho ↦ ?_⟩
  · have h := Bytes.of_wordAt hwp K.wp.isLt
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  · exact Bytes.of_wordAt hlen (by omega)
  · have h := Bytes.of_wordAt hg (Kraken.label! "syscall").toBitVec.isLt
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  · cases z
    · exact blk (b := (K.p, poolBytes)) hl.1 hq
    · exact arr q hq
    · obtain ⟨i, h0, hi, hq⟩ := hq
      rw [hthr] at hq
      exact blk (hl.2.2.2 i h0 hi).1 hq
    · exact hown q hq
    · exact hstk q hq
    · have hq : InRange (gotAddr "syscall") 8 q := hq
      have := hg.1 _ hq
      rwa [at_off] at this
  · rw [hthr]
    refine thr_bytes (fun o ho' ↦ arr _ ?_) ((hl.2.2.2 i h0 hi).2.2 ho)
    show InRange K.wp (24 * K.T) _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_at (by omega) hT

end

end

end ProverAsm.Runtime.Open
