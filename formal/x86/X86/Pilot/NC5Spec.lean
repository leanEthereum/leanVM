module

public import X86.Pilot.NC5Entry
public import X86.Pilot.NC5Gather3
public import X86.Pilot.NC5Tab
public import X86.Pilot.NC5Row

/-!
# `keccak_gkr::open::slices`' pool task: the contract

The steps joined: the gathered words and the rows by induction on the turns left, the instances, the fold chunks and
the slots by `Sym.loop` on what is left; the exit's pops and return.
-/

namespace X86.Pilot.NC5Model

open X86.Sym X86.Code.F.New_call_5 X86.Pilot.NC5Walks X86.Pilot.Transpose64 X86.Cfg

@[expose] public section

section
variable [Host]

/-- **The exit**: the pops, the return. -/
theorem exit {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hX : EX k m st) :
    Eventually (step1 Host.exe) (Ret m) st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hX.cf.kept
  let E := Env.ofMachine st.data [(Fb m, 1256)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SF st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wX_ok with hsp hsv hmem hrg
  refine walk_then hp wX hwf (by walk_ret) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hreg : ∀ i < 6, st'.data.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) =
      m.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) := fun i hi => by
    rw [hm'.regs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hsv i (by simp; omega)))]
    show E.load 0 (1200 + 8 * i) 8 = _
    rw [load_eq (r := 0) rfl hmF (by omega)]
    apply hX.cf.word_at
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [wsX]
  refine ⟨exit_ret (r := 0) (o := 1248) rfl hmF (by decide) (hX.cf.word_at (by simp [wsX])) hpc',
    exit_rsp hm' (k := 1256) rfl hsp (by
      unfold Fb
      rw [show (1256 : Nat) = 1248 + 8 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc, below_add]),
    hd ▸ hX.done, hd ▸ hX.frame, fun q hq => ?_, hd ▸ hX.cf.kept, hm'.df.trans hX.cf.df⟩
  have hc : q = .rbx ∨ q = .r12 ∨ q = .r13 ∨ q = .r14 ∨ q = .r15 ∨ q = .rbp := by
    cases q <;> simp_all [calleeSaved]
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hreg 0 (by decide)
  · exact hreg 1 (by decide)
  · exact hreg 2 (by decide)
  · exact hreg 3 (by decide)
  · exact hreg 4 (by decide)
  · exact hreg 5 (by decide)

/-- The callees' contracts. -/
structure Callees : Prop where
  mc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post
  t64 : Spec (Labels.label t64L) Transpose64.Pre Transpose64.Post

variable {k : Nat} (hp : Placed code k) (hc : Callees) {m : MachineData} (hpre : Pre m)
include hp hpre

include hc in
theorem gloop {j c i : Nat} : ∀ d t, d = 63 - t → t ≤ 63 → ∀ st, P111 k m j c i t st →
    Eventually (step1 Host.exe) (P123 k m j c i) st := by
  intro d
  induction d with
  | zero =>
    intro t hd ht st hP
    obtain rfl : t = 63 := by omega
    exact Eventually.bind (sAL hp hc.mc hpre st hP) fun st' h =>
      h.elim (fun h => sBL hp hc.mc hpre st' h) fun h => .done _ h
  | succ d ih =>
    intro t hd ht st hP
    exact Eventually.bind (sA hp hpre (by omega) st hP) fun st' h => h.elim
      (fun h => ih (t + 1) (by omega) (by omega) st' h)
      fun h => Eventually.bind (sB hp hpre (by omega) st' h) fun st'' h' => ih (t + 1) (by omega) (by omega) st'' h'

theorem rloop {j c i : Nat} : ∀ d r, d = 63 - r → r ≤ 63 → ∀ st, P143 k m j c i r st →
    Eventually (step1 Host.exe) (P90 k m j c i) st := by
  intro d
  induction d with
  | zero =>
    intro r hd hr st hP
    exact Eventually.bind (sR hp hpre st hP) fun st' h =>
      h.elim (fun h => absurd h.hr (by omega)) fun h => .done _ h
  | succ d ih =>
    intro r hd hr st hP
    exact Eventually.bind (sR hp hpre st hP) fun st' h =>
      h.elim (fun h => ih (r + 1) (by omega) (by omega) st' h) fun h => .done _ h

include hc in
/-- **An instance**: its words gathered, copied, transposed, copied, folded into its output. -/
theorem inst {j c i : Nat} (st : MachineState) (hP : P96 k m j c i st) :
    Eventually (step1 Host.exe) (P90 k m j c i) st :=
  Eventually.bind (s96 hp hpre st hP) fun s1 h1 =>
  Eventually.bind (gloop hp hc hpre 63 0 rfl (by decide) s1 h1) fun s2 h2 =>
  Eventually.bind (s123 hp hc.t64 hpre s2 h2) fun s3 h3 =>
  Eventually.bind (s125 hp hc.mc hpre s3 h3) fun s4 h4 =>
  Eventually.bind (s130 hp hpre s4 h4) fun s5 h5 => rloop hp hpre 63 0 rfl (by decide) s5 h5

include hc in
/-- **A fold chunk**: its instances. -/
theorem chunk {j c : Nat} (st : MachineState) (hP : P83 k m j c st) :
    Eventually (step1 Host.exe) (fun st' => P83 k m j (c + 1) st' ∨ P30 k m j st') st :=
  Eventually.bind (s83 hp hpre st hP) fun s1 h1 =>
    Sym.loop (Q := fun st' => P83 k m j (c + 1) st' ∨ P30 k m j st') (fun n st => ∃ i, n = 16 - i ∧ P96 k m j c i st)
      (fun _ st ⟨i, hn, hI⟩ => Eventually.bind (inst hp hc hpre st hI) fun st' h =>
        Eventually.mono (s90 hp hpre st' h) fun st'' h' => h'.elim
          (fun h' => .inr ⟨16 - (i + 1), by have := hI.inn.hi; omega, i + 1, rfl, h'⟩) fun h' => .inl h')
      ⟨0, rfl, h1⟩

include hc in
/-- **A slot**: its fold chunks, to its latch. -/
theorem slot {j : Nat} (st : MachineState) (hH : H37 k m j st) : Eventually (step1 Host.exe) (P30 k m j) st :=
  Eventually.bind (s37 hp hpre st hH) fun s1 h1 => h1.elim
    (fun h => Sym.loop (Q := P30 k m j) (fun n st => ∃ c, n = fN m - c ∧ P83 k m j c st)
      (fun _ st ⟨c, hn, hP⟩ => Eventually.mono (chunk hp hc hpre st hP) fun st' h' => h'.elim
        (fun h' => .inr ⟨fN m - (c + 1), by have := hP.hc; omega, c + 1, rfl, h'⟩) fun h' => .inl h')
      ⟨0, rfl, h⟩)
    fun h => .done _ h

end

/-- **The contract**: placed anywhere, the task adds to every value of its slots the folds of its gathered and
transposed words. -/
theorem spec [Host] {k : Nat} (hp : Placed code k) (hc : Callees) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h => ?_
  rcases h with hH | hX
  · refine Sym.loop (Q := Ret m) (fun n st => ∃ j, n = eOf m - j ∧ H37 k m j st)
      (fun _ st ⟨j, hn, hH⟩ => Eventually.bind (slot hp hc hpre st hH) fun st' h =>
        Eventually.bind (s30 hp hpre st' h) fun st'' h' => h'.elim
          (fun h' => .done _ (.inr ⟨eOf m - (j + 1), by have := hH.lt; omega, j + 1, rfl, h'⟩))
          fun hX => Eventually.mono (exit hp hpre st'' hX) fun _ h => .inl h)
      ⟨sOf m, rfl, hH⟩
  · exact exit hp hpre st hX

end

end X86.Pilot.NC5Model
