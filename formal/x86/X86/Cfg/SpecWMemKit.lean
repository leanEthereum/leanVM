module

public import X86.Cfg.SpecWKit
public import X86.Sym.String

/-!
# Kit for confining `memcpy`'s and `memset`'s steps

`rep_movsb_okW`, `rep_stosb_okW`: `rep movsb` and `rep stosb`, their one step writing only the destination.
`run_reachesW`: `run_reaches` confined. `written_below`: a leaf's writes from a decided `writesBelow`.
-/

namespace X86

open Sym

@[expose] public section

variable [XHostV]

namespace Sym

omit [XHostV] in
/-- A `rep` string instruction's stores, DF clear: the `RCX` bytes at `RDI`. -/
theorem rep_stores {m : MachineData} (hdf : m.df = false) {t : BitVec 64} {n : Nat} (ht : m.regs.get64 .rdi = t)
    (hn : m.regs.get64 .rcx = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64) {W : BitVec 64 → Prop}
    (hW : ∀ a, InRange t n a → W a) :
    ∀ r ∈ [Conc.stringRange .W64 .W8 m.regs m.df true], ∀ a, InRange r.1 r.2 a → W a := by
  intro r hr a ha
  rw [List.mem_singleton] at hr
  subst hr
  simp only [Conc.stringRange, hdf, Bool.false_eq_true, ↓reduceIte, get_low64, hn, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn64, ht, Width.bytes, Nat.mul_one] at ha
  exact hW a ha

/-- **`rep movsb`, its step confined** to a set holding the destination. -/
theorem rep_movsb_okW {k : Nat} {p : Program} (hdp : (movsbD :: p).IsInfixAt Host.prog k) {m : MachineData}
    (hdf : m.df = false) {s t : BitVec 64} {n : Nat} (hs : m.regs.get64 .rsi = s) (ht : m.regs.get64 .rdi = t)
    (hn : m.regs.get64 .rcx = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64) (hsm : Mapped m.dmem s n)
    (htm : Mapped m.dmem t n) (hsw : NoWrap s n) (htw : NoWrap t n) (hap : Apart s n t n) {W : BitVec 64 → Prop}
    (hW : ∀ a, InRange t n a → W a) :
    Eventually (wstep W) (fun st => st.pc = Host.addrOf (k + 1) ∧ RepOut m s t n st.data)
      ⟨m, Host.addrOf k⟩ := by
  refine eventually_of_interpW rfl hdp (rep_stores hdf ht hn hn64 hW) ?_ fun st h => h.2.frame.mono hW
  show (@Operation.interp _ ⟨.W64⟩ .W8 (.movs true) ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ m
    (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All _
  unfold Operation.interp
  simp only [hdf, Bool.false_eq_true, ↓reduceIte]
  unfold MachineData.repString
  simp only [get_low64, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hW : (Width.W64 == Width.W32) = false := rfl
  simp only [hW, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  refine rep_loop (j := 0) (next := fun s' => .done ⟨s', Host.addrOf (k + 1)⟩)
    (post := fun st => st.pc = Host.addrOf (k + 1) ∧ RepOut m s t n st.data) hsm htm hsw htw hap
    (fun d hM => ⟨rfl, hM.copied, hM.frame, hM.regs, ?_, hM.rsi, hM.rdi, hM.status, hM.zmms, hM.df⟩) n m
    ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => rfl, fun _ _ _ _ => rfl, by rw [hn, Nat.sub_zero],
      by rw [hs, BitVec.add_zero], by rw [ht, BitVec.add_zero], rfl, rfl, rfl⟩ (by omega)
  (rw [hM.rcx, Nat.sub_self]) <;> rfl

/-- **`rep stosb`, its step confined** to a set holding the destination. -/
theorem rep_stosb_okW {k : Nat} {p : Program} (hdp : (stosbD :: p).IsInfixAt Host.prog k) {m : MachineData}
    (hdf : m.df = false) {t : BitVec 64} {n : Nat} (ht : m.regs.get64 .rdi = t)
    (hn : m.regs.get64 .rcx = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64) (htm : Mapped m.dmem t n) (htw : NoWrap t n)
    {W : BitVec 64 → Prop} (hW : ∀ a, InRange t n a → W a) :
    Eventually (wstep W) (fun st => st.pc = Host.addrOf (k + 1) ∧ StosOut m t n st.data)
      ⟨m, Host.addrOf k⟩ := by
  refine eventually_of_interpW rfl hdp (rep_stores hdf ht hn hn64 hW) ?_ fun st h => h.2.frame.mono hW
  show (@Operation.interp _ ⟨.W64⟩ .W8 (.stos true) ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ m
    (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All _
  unfold Operation.interp
  simp only [hdf, Bool.false_eq_true, ↓reduceIte]
  unfold MachineData.repString
  simp only [get_low64, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hW : (Width.W64 == Width.W32) = false := rfl
  simp only [hW, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  refine stos_loop (j := 0) (next := fun s' => .done ⟨s', Host.addrOf (k + 1)⟩)
    (post := fun st => st.pc = Host.addrOf (k + 1) ∧ StosOut m t n st.data) htm htw hn64 (fun d hM => ⟨rfl, hM.filled,
      hM.frame, hM.regs, ?_, hM.rdi, hM.status, hM.zmms, hM.df⟩) n m ⟨fun i hi => absurd hi (Nat.not_lt_zero i),
      fun _ _ => rfl, fun _ _ _ => rfl, by rw [hn, Nat.sub_zero], by rw [ht, BitVec.add_zero], rfl, rfl, rfl⟩ (by omega)
  (rw [hM.rcx, Nat.sub_self]) <;> rfl

/-- **`run_reaches`, its steps confined** to `W`, which holds every leaf's writes. -/
theorem run_reachesW {env : Env} {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}
    {W : BitVec 64 → Prop} (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf} {fuel : Nat}
    (hw : run code jt cuts i S fuel = some lv) (hwf : env.WF) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k)
    (hcov : CovL env W lv) {m : MachineData} (hm : Match env S m) :
    Eventually (wstep W) (fun st => ∃ lf ∈ lv, lf.Holds env k st) ⟨m, Host.addrOf (k + i)⟩ :=
  walk_okW hp hwf _ [] i _ S lv (run_eq hw).2 rfl hret hcov trivial m hm

omit [XHostV] in
/-- **A leaf's writes below bounds** (`writesBelow`): each in its region's first bytes. -/
theorem written_below {env : Env} {S : SState} {lim : List (Nat × Nat)} (h : writesBelow S lim = true)
    {a : BitVec 64} (hw : Written env S a) :
    ∃ p ∈ lim, ∃ b sz, env.regions[p.1]? = some (b, sz) ∧ b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + p.2 := by
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hw
  obtain ⟨p, hp, hpw⟩ := List.any_eq_true.mp (List.all_eq_true.mp h w hw)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpw
  exact ⟨p, hp, b, sz, hpw.1 ▸ hb, by omega, by omega⟩

end Sym

end

end X86
