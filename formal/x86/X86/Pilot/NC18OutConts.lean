module

public import X86.Pilot.NC18LaneSrch

/-!
# `build_leaves`' pool task: the lanes' row out, as leaves

`endE`: the row's end test. `outConts`: the two leaves of a walk putting row `r` out from the lanes, to row `r + 1`'s
head or the return.
-/

namespace X86.Pilot.NC18OutConts

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Pilot.NC18Turn X86.Pilot.NC18Call X86.Pilot.NC18Disp
open X86.Pilot.NC18Out X86.Pilot.NC18After X86.Pilot.NC18Lane X86.Pilot.NC18RowOut X86.Cfg

@[expose] public section

variable [XHostV]

/-- The row's end test against `hi`'s slot. -/
theorem endE {m : MachineData} (hpre : Pre m) {r : Nat} {d : MachineData} (hfx : Fix m r d) {E : Env}
    (h14 : E.regs .r14 = reg d .r14) (h24 : E.load 0 24 8 = reg m .rdx) :
    (endS (.load 0 24 8)).eval E = !decide (r + 1 = hiN m) := by
  have hr1 : r + 1 < 2 ^ 64 := by have := hpre.hiLt; have := hfx.lt; omega
  simp only [endS, k1, SBool.eval, CmpOp.apply, low_W64, Sym.eval, h14, hfx.r14, h24, addN]
  by_cases h : r + 1 = hiN m
  · rw [h]
    simp [hiN]
  · have : BitVec.ofNat 64 (r + 1) ≠ reg m .rdx := fun he => h (by
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr1] at this
      exact this)
    simp [h, this]

/-- **A walk putting row `r` out from the lanes**: its two leaves, to row `r + 1`'s head or the return. -/
theorem outConts {k : Nat} {m : MachineData} (hpre : Pre m) {r : Nat} {st : MachineState} (hfx : Fix m r st.data)
    {R : List (BitVec 64 × Nat)} (hwf : (Env.ofMachine st.data R (fun _ => 0) 0).WF) (hR0 : R[0]? = some (B m, 360))
    {rr : Nat} (hrr : rr ≠ 0) (hRr : R[rr]? = some (rowP m r, 128)) {v : Nat → Sym} {cs : List (SBool × Bool)}
    (hsrc : CondsOk (Env.ofMachine st.data R (fun _ => 0) 0) cs →
      ∀ e < 8, ∀ c < 2, (lanesRow v (2 * e + c)).eval (Env.ofMachine st.data R (fun _ => 0) 0) = rowW m r e c)
    {ks : List (Reg64 × Sym)}
    (hks : ∀ (S : SState) (st' : MachineState), Match (Env.ofMachine st.data R (fun _ => 0) 0) S st'.data →
      regsAre S (ks.take 4).tail = true → reg st'.data .rbx = atP m ∧ reg st'.data .r12 = ncolsW m ∧
        reg st'.data .r13 = lenP m)
    {l0 l0' : Leaf}
    (hn : rowNext ((endS (.load 0 24 8), true) :: cs) ks rr v l0 = true)
    (hr : rowRet ((endS (.load 0 24 8), false) :: cs) rr v l0' = true) :
    (∀ st', l0.Holds (Env.ofMachine st.data R (fun _ => 0) 0) k st' →
      Eventually (stepX) (fun st' => Ret m st' ∨ Row k m (r + 1) st') st') ∧
    (∀ st', l0'.Holds (Env.ofMachine st.data R (fun _ => 0) 0) k st' →
      Eventually (stepX) (fun st' => Ret m st' ∨ Row k m (r + 1) st') st') := by
  have bM := (mapB hpre hfx.cf.kept).1
  have h24 : (Env.ofMachine st.data R (fun _ => 0) 0).load 0 24 8 = reg m .rdx := by
    rw [load_eq (r := 0) hR0 bM (by decide)]
    exact hfx.cf.word_at (by simp [ws])
  have he := endE hpre hfx (E := Env.ofMachine st.data R (fun _ => 0) 0) rfl h24
  unfold rowNext at hn
  unfold rowRet at hr
  ok_split hn with nc ns nr0 nrr nrg nks nrow nww
  ok_split hr with rc rs rrr rsp rpop rrow rww
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at nrg
  obtain ⟨nsp, n14, n15⟩ := nrg
  refine ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_)⟩
  · rw [nc] at hc
    have q : (endS (.load 0 24 8)).eval (Env.ofMachine st.data R (fun _ => 0) 0) = true := hc.1
    rw [he] at q
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at q
    rw [ns] at hpc'
    obtain ⟨hcf, hd, hf⟩ := outLeaf hpre hfx hm' hwf hR0 hrr hRr nww (rowW_of hwf hm' nrr hRr nrow (hsrc hc.2))
    obtain ⟨kbx, k12, k13⟩ := hks _ st' hm' nks
    have hlt := hfx.lt
    refine ⟨hpc', ⟨hcf, kbx, k12, k13, (hm'.regs .r14 _ n14).trans ?_,
      (hm'.regs .rsp _ nsp).trans (eval_ptr hR0 8), by have := hfx.ge; omega, by omega, hd, hf⟩,
      (hm'.regs .r15 _ n15).trans h24⟩
    simp only [k1, Sym.eval, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .r14 = _ from hfx.r14, addN]
  · rw [rc] at hc
    have q : (endS (.load 0 24 8)).eval (Env.ofMachine st.data R (fun _ => 0) 0) = false := hc.1
    rw [he] at q
    simp only [Bool.not_eq_false', decide_eq_true_eq] at q
    rw [rs] at hpc'
    obtain ⟨hcf, hd, hf⟩ := outLeaf hpre hfx hm' hwf hR0 hrr hRr rww (rowW_of hwf hm' rrr hRr rrow (hsrc hc.2))
    obtain ⟨e1, e2, e3⟩ := exitOk hpre hfx.cf hR0 hm' hpc' rsp rpop
    exact ⟨e1, e2, post_of (fun k' g1 g2 => hd k' g1 (by omega)) (by rw [← q]; exact hf) ⟨e3, hcf.kept, hcf.df⟩⟩

end

end X86.Pilot.NC18OutConts
