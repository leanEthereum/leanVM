module

public import X86.Pilot.NC32Exit

/-!
# Pilot: `Folded::transpose`'s pool task (`New_call_32`)

The entry (the pushes, the closure's words into registers and the stack, or the return on an empty range), then per
chunk the head (`headStep`), the eight element turns (`innerLoop`) and the copy (`exitStep`).
-/

namespace X86.Pilot.NC32

open X86 X86.Sym X86.Cfg X86.Code.F.New_call_32 X86.Pilot.NC32Walks

@[expose] public section

section
variable [Host]

/-- **The entry**: the return on an empty range, else chunk `s`'s head. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => Ret m st ∨ Head k m (sOf m) st) ⟨m, Host.addrOf k⟩ := by
  have cK := hpre.cK
  have k0 := hpre.kNw
  unfold Apart at cK
  unfold NoWrap at k0
  have hrsp : m.regs.get64 .rsp = F m + BitVec.ofNat 64 320 := (fk m).symm
  let E := Env.ofMachine m [(F m, 328), (clo m, 48)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.cMap, hpre.cNw⟩] [cK]
  have hm : Match E SA m := by match_with using [SA] [hrsp, clo] []
  have hL : ∀ o, o + 8 ≤ 48 → E.load 1 o 8 = cw m o := fun o ho => load_eq (r := 1) rfl hpre.cMap ho
  ok_split wA_ok with a0cs a0sp a0ww a0rg a1k a1bx a1cx a1di a1sp a1r8 a1r10 a1r11 a1w0 a1w272 a1w280 a1w288
    a1w296 a1w304 a1w312 a1w320 a1ww a1rg
  refine walk_then hp wA hwf (by walk_ret) (by rw [Nat.add_zero]) hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hes : eOf m ≤ sOf m := by
      have h0 : (!CmpOp.apply .ult .W64 (m.regs.get64 .rsi) (m.regs.get64 .rdx)) = true := hc.1
      simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at h0
      exact h0
    refine ⟨exit_ret (r := 0) rfl hpre.kMap (o := 320) (by decide) (by rw [fk]) hpc',
      exit_rsp hm' rfl a0sp (k := 328) (by rw [← fk m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun t h1 h2 => absurd h2 (by omega), ?_, fun r hr => hm'.calleeSaved a0cs r hr, hm'.kept hwf, hm'.df⟩
    exact (hm'.sameOutside_range hwf a0ww (r := 0) (sz := 328) (lo := 272) (hi := 320) rfl
      (hpre.kNw.mono (by omega)) (by decide)).mono fun p h => .inr (h.widen (by omega) (hpre.kNw.mono (by omega))
        (by decide))
  · have hlt : sOf m < eOf m := by
      have h0 : (!CmpOp.apply .ult .W64 (m.regs.get64 .rsi) (m.regs.get64 .rdx)) = false := hc.1
      simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_false', decide_eq_true_eq] at h0
      exact h0
    have hW : ∀ o, o + 8 ≤ 328 → word st'.data.dmem (F m + BitVec.ofNat 64 o) =
        (loadSym wA.S1.mem 0 o 8).eval E := fun o ho => hm'.word hwf (r := 0) (sz := 328) (by rw [a1rg]; rfl) rfl ho
    have hf : SameOutside m.dmem st'.data.dmem (InRange (F m) 320) := by
      have h := hm'.sameOutside_range hwf a1ww (r := 0) (sz := 328) (lo := 0) (hi := 320) rfl
        (hpre.kNw.mono (by omega)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hcf : CallFrame m (F m) (ws m) st'.data := by
      refine ⟨fun p hp => ?_, hm'.df, hm'.kept hwf⟩
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hW 0 (by decide), a1w0]
        exact hL 0 (by decide)
      · rw [hW 272 (by decide), a1w272]
        rfl
      · rw [hW 280 (by decide), a1w280]
        rfl
      · rw [hW 288 (by decide), a1w288]
        rfl
      · rw [hW 296 (by decide), a1w296]
        rfl
      · rw [hW 304 (by decide), a1w304]
        rfl
      · rw [hW 312 (by decide), a1w312]
        rfl
      · rw [hW 320 (by decide), a1w320]
        show E.load 0 320 8 = _
        rw [load_eq (r := 0) rfl hpre.kMap (by decide), fk]
    exact ⟨hpc', Nat.le_refl _, hlt, hm'.regs .rcx _ a1cx, (hm'.regs .r8 _ a1r8).trans (hL 40 (by decide)),
      (hm'.regs .r10 _ a1r10).trans (hL 8 (by decide)), (hm'.regs .r11 _ a1r11).trans (hL 16 (by decide)),
      (hm'.regs .rbx _ a1bx).trans (hL 24 (by decide)), (hm'.regs .rdi _ a1di).trans (hL 32 (by decide)),
      (kreg hm' a1k (q := .rsi) (by simp)).trans (ofNat_toNat64 _), (hm'.regs .rsp _ a1sp).trans (eval_ptr rfl 120),
      hcf, fun t h1 h2 => absurd h2 (by omega), hf.mono fun p h => .inr h⟩

/-- **The contract**: placed anywhere, the task writes chunk `i` of `Folded::transpose` for each `i` of its range. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h => ?_
  rcases h with h | h
  · exact .done _ h
  · exact Sym.loop (Q := Ret m) (fun n st => ∃ i, n = eOf m - i ∧ Head k m i st)
      (fun _ st ⟨i, hn, hH⟩ => Eventually.mono (Eventually.bind (headStep hp hpre st hH)
        fun st1 h1 => Eventually.bind (innerLoop hp hpre st1 h1) fun st2 h2 => exitStep hp hpre st2 h2)
        fun st' h => h.elim .inl fun hH' => .inr ⟨eOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩)
      ⟨sOf m, rfl, h⟩

end

end

end X86.Pilot.NC32
