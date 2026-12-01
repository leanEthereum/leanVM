module

public import X86.Pilot.NC37Kit

/-!
# `induce_basis`' tables task: the head and the entry

`Bs` is what every point keeps (queries `s..b` done, the closure's fields in the frame), `H28` the query head. `w0`
from the entry: an empty range returns at once; otherwise the pushes, the closure's fields in the frame and the
registers, query `s`'s head (`toHead`).
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.New_call_ccde8afd X86.Pilot.NC37Walks

@[expose] public section

/-- The closure's fields the entry walk stores in the frame (offsets in region 0). -/
def fw (m : MachineData) : List (Nat × BitVec 64) :=
  [(32, loP m), (40, muP m), (136, wP m), (160, qP m), (168, cw m 16), (176, outP m), (184, reg m .rdx),
    (208, cw m 40)]

/-- A register a walk keeps. -/
theorem keeps_reg {S : SState} {qs : List Reg64} (h : NC37Walks.keeps S qs = true) {q : Reg64} (hq : q ∈ qs) :
    S.reg q = some (.reg q) := by
  unfold NC37Walks.keeps at h
  exact beq_iff_eq.mp (List.all_eq_true.mp h q hq)

theorem rng [Labels] {E : Env} {b : Bool} (h : (SBool.not (.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b) :
    b = true ↔ (E.regs .rdx).toNat ≤ (E.regs .rsi).toNat := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BitVec.ult] at h
  rw [← h]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  omega

section
variable [XHostV] [AllocModel]

/-- What every point keeps, queries `s..b` done. -/
structure Bs (m : MachineData) (b : Nat) (d : MachineData) : Prop where
  cf : CallFrame m (B m) (ws m) d
  fw : WordsAt d.dmem (B m) (fw m)
  done : Done m d.dmem b
  fr : SameOutside m.dmem d.dmem (XT m b)
  lv : ∀ a, (m.dmem.get? a).isSome → live d.dmem a = live m.dmem a

/-- The query head. -/
structure H28 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 28)
  si : sOf m ≤ i
  ie : i < eOf m
  bs : Bs m i st.data
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  r12 : reg st.data .r12 = B m + BitVec.ofNat 64 288
  rsi : reg st.data .rsi = BitVec.ofNat 64 i
  rcx : reg st.data .rcx = qP m
  rbx : reg st.data .rbx = cw m 16

omit [XHostV] [AllocModel] in
theorem b376 (m : MachineData) : B m + BitVec.ofNat 64 376 = rspOf m := r_add 376 m

omit [XHostV] [AllocModel] in
theorem b384 (m : MachineData) : B m + BitVec.ofNat 64 384 = rspOf m + 8#64 := by
  rw [← b376 m, BitVec.add_assoc]
  rfl

/-- The entry's environment: the frame (region 0), the closure (1). -/
abbrev EE (m : MachineData) : Env := Env.ofMachine m [(B m, 384), (clOf m, 56)] (fun _ => 0) 0

theorem ee_wf {m : MachineData} (hpre : Pre m) : (EE m).WF := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre (Kept.refl _)
  have ek := hpre.cl.w
  unfold Apart at ek
  rw [g1] at ek
  exact Env.wf_of ⟨⟨fm, fn⟩, ⟨hpre.cl.map, hpre.cl.nw⟩, trivial⟩
    (List.pairwise_pair.mpr (show Apart (B m) 384 (clOf m) 56 by unfold Apart; rw [g2]; omega_only [ek, g0, g3]))

/-- The frame's words after the entry walk. -/
theorem cf_entry {m : MachineData} (hpre : Pre m) {S : SState} {st : MachineState}
    (hm : Match (EE m) S st.data) (hr : S.regions = [384, 56])
    (h1 : loadSym S.mem 0 328 8 = .reg .rbx) (h2 : loadSym S.mem 0 336 8 = .reg .r12)
    (h3 : loadSym S.mem 0 344 8 = .reg .r13) (h4 : loadSym S.mem 0 352 8 = .reg .r14)
    (h5 : loadSym S.mem 0 360 8 = .reg .r15) (h6 : loadSym S.mem 0 368 8 = .reg .rbp)
    {lim : List (Nat × Nat × Nat)} (hww : writesWithin S lim = true)
    (hl : lim.all (fun p => p.1 == 0 && decide (p.2.2 ≤ 376)) = true) :
    CallFrame m (B m) (ws m) st.data := by
  have hwf := ee_wf hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre (Kept.refl _)
  have hW : ∀ o, o + 8 ≤ 384 →
      word st.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval (EE m) :=
    fun o ho => hm.word hwf (r := 0) (sz := 384) (by rw [hr]; rfl) rfl ho
  refine ⟨fun p hp => ?_, hm.df, hm.kept hwf⟩
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hW 328 (by decide), h1]; rfl
  · rw [hW 336 (by decide), h2]; rfl
  · rw [hW 344 (by decide), h3]; rfl
  · rw [hW 352 (by decide), h4]; rfl
  · rw [hW 360 (by decide), h5]; rfl
  · rw [hW 368 (by decide), h6]; rfl
  · have hf := (hm.sameOutside_within hwf hww)
    refine (hf.word fun i hi ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_).trans
      (show word m.dmem (B m + BitVec.ofNat 64 376) = word m.dmem (rspOf m) by rw [b376])
    have hp' := List.all_eq_true.mp hl p hp
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp'
    obtain ⟨hp0, hp2⟩ := hp'
    rw [hp0] at hb
    simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    unfold NoWrap at fn
    have e : (B m + BitVec.ofNat 64 376 + BitVec.ofNat 64 i).toNat = (B m).toNat + (376 + i) := by
      rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)]
    rw [e] at h1 h2
    omega

/-- **The entry**: the return for an empty range, else query `s`'s head. -/
theorem toHead {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => H28 k m (sOf m) st ∨ Ret m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre (Kept.refl _)
  have hwf := ee_wf hpre
  have hal : ((EE m).base 0).toNat % 2 ^ 4 = 0 := by
    rw [Env.base_eq (b := B m) (n := 384) rfl, g2]
    have := hpre.al
    omega_only [this, g0]
  have h0 : Match (EE m) (init [384, 56] [(.rsp, .ptr 0 376)]) m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 376).trans (b376 m)).symm, trivial⟩ trivial trivial
      trivial
  have hm : Match (EE m) S0 m :=
    (h0.withAlign hal).withAlias (by
        rw [Env.base_eq (b := clOf m) (n := 56) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
        rfl)
  have ld : ∀ o, o + 8 ≤ 56 → (EE m).load 1 o 8 = cw m o :=
    fun o ho => load_eq (r := 1) rfl hpre.cl.map ho
  ok_split w0_ok with s0cs s0k s0sp m328 m336 m344 m352 m360 m368 s0ww s0r k1 r1ax r1bx r1cx r1sp r1r12 n160 n168
    n184 n208 n136 n32 n40 n176 n328 n336 n344 n352 n360 n368 s1ww s1r
  refine walk_then hp w0 hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hle : eOf m ≤ sOf m := (rng hc.1).mp rfl
    have hk := hm'.kept hwf
    have hf1 : SameOutside m.dmem st'.data.dmem (InRange (B m + BitVec.ofNat 64 328) 48) :=
      hm'.sameOutside_range hwf s0ww (r := 0) (sz := 384) (lo := 328) (hi := 376) rfl (fn.mono (by decide))
        (by decide)
    obtain ⟨hx, hlv⟩ := frame_xt hpre (eOf m) (by decide) hf1
    refine ⟨exit_ret (r := 0) (o := 376) rfl fm (by decide) (by rw [b376]) hpc', exit_rsp hm' rfl s0sp (b384 m),
      ⟨fun i h1 h2 => absurd h2 (by omega), fun _ _ h1 h2 h3 => absurd h3 (by omega)⟩, hx, fun a _ => hlv a,
      hm'.calleeSaved s0cs, hk, hm'.df⟩
  · have hlt : sOf m < eOf m := Nat.lt_of_not_le fun h => absurd ((rng hc.1).mpr h) (by decide)
    simp only [Stop.Ok] at hpc'
    have hf1 : SameOutside m.dmem st'.data.dmem (InRange (B m + BitVec.ofNat 64 32) 344) :=
      hm'.sameOutside_range hwf s1ww (r := 0) (sz := 384) (lo := 32) (hi := 376) rfl (fn.mono (by decide))
        (by decide)
    obtain ⟨hx, hlv⟩ := frame_xt hpre (sOf m) (by decide) hf1
    have hW : ∀ o, o + 8 ≤ 384 →
        word st'.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym w0.S1.mem 0 o 8).eval (EE m) :=
      fun o ho => hm'.word hwf (r := 0) (sz := 384) (by rw [s1r]; rfl) rfl ho
    have hs : (EE m).regs .rsi = BitVec.ofNat 64 (sOf m) := by
      show m.regs.get64 .rsi = BitVec.ofNat 64 (m.regs.get64 .rsi).toNat
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hsl : sOf m < 2 ^ 64 := (reg m .rsi).isLt
    have hse := hpre.se
    have hnq := hpre.eq
    have hmax : (Sym.ite (.or (.cmp .ult .W64 (.load 1 16 8) (.reg .rsi)) (.cmp .eq .W64 (.load 1 16 8) (.reg .rsi)))
        (.reg .rsi) (.load 1 16 8)).eval (EE m) = cw m 16 := by
      have h16 : (EE m).load 1 16 8 = cw m 16 := ld 16 (by decide)
      simp only [Sym.eval, SBool.eval, h16, ultN, eqN, hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsl]
      split
      · rename_i h
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsl]
        unfold nQ at hnq
        omega
      · rfl
    have hfw : WordsAt st'.data.dmem (B m) (fw m) := by
      intro p hp
      simp only [fw, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hW 32 (by decide), n32]; exact ld 24 (by decide)
      · rw [hW 40 (by decide), n40]; exact ld 0 (by decide)
      · rw [hW 136 (by decide), n136]; exact ld 32 (by decide)
      · rw [hW 160 (by decide), n160]; exact ld 8 (by decide)
      · rw [hW 168 (by decide), n168]; exact hmax
      · rw [hW 176 (by decide), n176]; exact ld 48 (by decide)
      · rw [hW 184 (by decide), n184]; rfl
      · rw [hW 208 (by decide), n208]; exact ld 40 (by decide)
    refine ⟨hpc', Nat.le_refl _, hlt, ⟨cf_entry hpre hm' s1r n328 n336 n344 n352 n360 n368 s1ww (by decide), hfw,
      ⟨fun i h1 h2 => absurd h2 (by omega), fun _ _ h1 h2 h3 => absurd h3 (by omega)⟩, hx, fun a _ => hlv a⟩,
      (hm'.regs .rsp _ r1sp).trans (eval_ptr rfl 16), (hm'.regs .r12 _ r1r12).trans (eval_ptr rfl 288),
      (hm'.regs .rsi (.reg .rsi) (keeps_reg k1 (by simp))).trans hs,
      (hm'.regs .rcx _ r1cx).trans (ld 8 (by decide)), (hm'.regs .rbx _ r1bx).trans hmax⟩

end

end

end X86.Pilot.NC37Model
