module

public import X86.Pilot.NC38Prod

/-!
# Pilot: `eq_table`'s pool task (`New_call_38`)

The entry (the pushes, the closure's words into registers, the reduction table into XMM0, or the return on an empty
range), then per element the head (`headStep`: the bounds check, `high[i >> 10]`, the `DIV` at 64 or 32 bits) and the
product (`prodStep`: Karatsuba over `VPCLMULQDQ`, the reduction, the store). `out[i]`'s coefficients are `mulE`'s
(`NC38Mul.sv_lane`).
-/

namespace X86.Pilot.NC38

open X86 X86.Sym X86.Cfg X86.Code.F.New_call_38 X86.Pilot.NC38Walks
open X86.Pilot.LayerMulAdd (mulE tV tVal tV_val)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

section
variable [Host]

/-- **The entry**: the return on an empty range, else element `s`'s head. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => Ret m st ∨ Head k m (sOf m) st) ⟨m, Host.addrOf k⟩ := by
  have cK := hpre.cK
  have kT := hpre.kT
  have cT := hpre.cT
  have k0 := hpre.kNw
  unfold Apart at cK kT cT
  unfold NoWrap at k0
  let E := Env.ofMachine m [(F m, 24), (T, 16), (clo m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.tMap, hpre.tNw⟩, ⟨hpre.cMap, hpre.cNw⟩] [cK, kT, cT]
  have h0 : Match E (init [24, 16, 24] [(.rsp, .ptr 0 16)] [(tblL, 1)]) m :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 16).trans (fk m)).symm, trivial⟩ ⟨rfl, trivial⟩
      trivial trivial
  have hm : Match E SE m := by
    refine ((h0.withAlign ?_).withKnownWords ?_).withAlias ?_
    · rw [Env.base_eq (b := T) (n := 16) rfl]
      exact hpre.tAl
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨rfl, T, 16, rfl, hpre.tMap.shift (by decide), by rw [BitVec.add_zero]; exact hpre.t0⟩
      · exact ⟨rfl, T, 16, rfl, hpre.tMap.shift (by decide), hpre.t1⟩
    · show m.regs.get64 .rdi = _
      rw [Env.base_eq (b := clo m) (n := 24) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
      rfl
  have hL : ∀ o, o + 8 ≤ 24 → E.load 2 o 8 = cw m o := fun o ho => load_eq (r := 2) rfl hpre.cMap ho
  ok_split wE_ok with e0cs e0sp e0ww e0rg e1k e1cx e1di e1r8 e1r9 e1sp e1v0 e1w0 e1w8 e1w16 e1ww e1rg
  refine walk_then hp wE hwf (by walk_ret) (by rw [Nat.add_zero]) hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hes : eOf m ≤ sOf m := by
      have h0 : (!CmpOp.apply .ult .W64 (m.regs.get64 .rsi) (m.regs.get64 .rdx)) = true := hc.1
      simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at h0
      exact h0
    refine ⟨exit_ret (r := 0) rfl hpre.kMap (o := 16) (by decide) (by rw [fk]) hpc',
      exit_rsp hm' rfl e0sp (k := 24) (by rw [← fk m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun t h1 h2 => absurd h2 (by omega), ?_, fun r hr => hm'.calleeSaved e0cs r hr, hm'.kept hwf, hm'.df⟩
    have h := hm'.sameOutside_range hwf e0ww (r := 0) (sz := 24) (lo := 0) (hi := 16) rfl
      (hpre.kNw.mono (by omega)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h.mono fun p h => .inr h
  · have hlt : sOf m < eOf m := by
      have h0 : (!CmpOp.apply .ult .W64 (m.regs.get64 .rsi) (m.regs.get64 .rdx)) = false := hc.1
      simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_false', decide_eq_true_eq] at h0
      exact h0
    have hW : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (F m + BitVec.ofNat 64 o) =
        (loadSym wE.S1.mem 0 o 8).eval E := fun o ho => hm'.word hwf (r := 0) (sz := 24) (by rw [e1rg]; rfl) rfl ho
    have hf : SameOutside m.dmem st'.data.dmem (InRange (F m) 16) := by
      have h := hm'.sameOutside_range hwf e1ww (r := 0) (sz := 24) (lo := 0) (hi := 16) rfl
        (hpre.kNw.mono (by omega)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hcf : CallFrame m (F m) (ws m) st'.data := by
      refine ⟨fun p hp => ?_, hm'.df, hm'.kept hwf⟩
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · rw [hW 0 (by decide), e1w0]
        rfl
      · rw [hW 8 (by decide), e1w8]
        rfl
      · rw [hW 16 (by decide), e1w16]
        show E.load 0 16 8 = _
        rw [load_eq (r := 0) rfl hpre.kMap (by decide), fk]
    have kr : ∀ q ∈ [Reg64.rsi, .rbp, .r12, .r13, .r15], st'.data.regs.get64 q = m.regs.get64 q :=
      fun q hq => kreg hm' e1k hq
    refine ⟨hpc', ⟨Nat.le_refl _, hlt, hm'.regs .rcx _ e1cx, (kr .rsi (by simp)).trans (ofNatTo _),
      (hm'.regs .r8 _ e1r8).trans (hL 0 (by decide)), (hm'.regs .rdi _ e1di).trans (hL 8 (by decide)), ?_,
      (hm'.regs .rsp _ e1sp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      (hm'.vregs .mm0 _ e1v0).trans (tV_val _), fun r hr => ?_, hcf, fun t h1 h2 => absurd h2 (by omega),
      hf.mono fun p h => .inr h⟩⟩
    · rw [hm'.regs .r9 _ e1r9]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64 (BinOp.apply .shl .W64
        (m.regs.get64 .rsi) (BitVec.ofNat 64 4)) (E.load 2 16 8)) = _
      rw [hL 16 (by decide), shlB _ (by decide)]
      simp only [BinOp.apply, low_W64, ext_W64]
      unfold rowA outP sOf
      rw [show (m.regs.get64 .rsi).toNat * 2 ^ 4 = 16 * (m.regs.get64 .rsi).toNat by omega]
      ac_rfl
    · have hr' : r ∈ [Reg64.rsi, .rbp, .r12, .r13, .r15] := by
        simp only [kept4, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> simp
      exact kr r hr'

/-- **The contract**: placed anywhere, the task writes `out[i] = high[i >> 10] * low[i % low.len()]` for each `i` of
its range. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h => ?_
  rcases h with h | h
  · exact .done _ h
  · exact Sym.loop (Q := Ret m) (fun n st => ∃ i, n = eOf m - i ∧ Head k m i st)
      (fun _ st ⟨i, hn, hH⟩ => Eventually.mono (Eventually.bind (headStep hp hpre st hH)
        fun st1 ⟨_, h1⟩ => prodStep hp hpre st1 h1)
        fun st' h => h.elim .inl fun hH' => .inr ⟨eOf m - (i + 1), by have := hH.fx.lt; omega, i + 1, rfl, hH'⟩)
      ⟨sOf m, rfl, h⟩

end

end

end X86.Pilot.NC38
