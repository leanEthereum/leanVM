module

public import X86.Pilot.NC10StageKit
public import X86.Pilot.NC10StageWalks
public import X86.Cfg.Tac2

/-!
# `New_call_10`'s stage: the rows' end to the column loop (`w404`)
-/

namespace X86.Pilot.NC10StageCols

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageWalks

@[expose] public section

/-- A register a walk keeps. -/
theorem kreg [Labels] {d0 : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {d : MachineData} (hm : Match (Env.ofMachine d0 R vars ret) S d) {qs : List Reg64}
    (h : keeps S qs = true) {q : Reg64} (hq : q ∈ qs) : d.regs.get64 q = d0.regs.get64 q := by
  rw [reg_of hm (beq_iff_eq.mp (List.all_eq_true.mp h q hq))]
  rfl

variable [AllocModel] [Host]

/-- The environment of a walk over the frame alone. -/
abbrev EG (d : MachineData) (m : MachineData) : Env := Env.ofMachine d [(G m, 392)] (fun _ => 0) 0

/-- **The rows' end** (404) to column 0's head. -/
theorem s404 {k : Nat} (hp : Placed code k) {cv : Cv} {m : MachineData} (hpre : Pre m) (hb : BPc m) {t j : Nat}
    {c p : BitVec 64} {st : MachineState} (h : At404 k cv m t j c p st) :
    Eventually (step1 Host.exe) (At414 k cv m t j c p 0) st := by
  have hB := h.base
  have ht : InT m t := ⟨hB.lo, hB.hi⟩
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  obtain ⟨sl1, sl2, sl3⟩ := sl_le hB.jlt
  have hk := h.cf.kept
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hk
  have fn := (frame_ok hpre).2
  have hwf : (EG st.data m).WF := by env_with [⟨fm, fn⟩] [g2]
  have hm : Match (EG st.data m) S404 st.data := by match_with using [S404] [hB.rsp] [g2]
  ok_split w404_ok with akp aax acx asi adi asp ar8 ar12 ar13 aw96 aww arg
  walk_open hp w404 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have hw := h.cf.words
  have hL : ∀ o, o + 8 ≤ 392 → (Sym.load 0 o 8).eval (EG st.data m) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl fm ho
  have hf : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 384) := by
    frame_only [hm1.sameOutside_within hwf aww] [g2]
  have h96 : word st1.data.dmem (G m + BitVec.ofNat 64 96) = BitVec.ofNat 64 (j + 1) := by
    rw [hm1.word hwf (r := 0) (sz := 392) (by rw [arg]; rfl) rfl (by decide), aw96]
    show BinOp.apply .add .W64 ((Sym.load 0 96 8).eval (EG st.data m)) (BitVec.ofNat 64 1) = _
    rw [hL 96 (by decide), hw (96, BitVec.ofNat 64 j) (by simp [wsR]), addN]
  have hcf : CallFrame m (G m) (wsJ m t c p j ++ wsC m t j) st1.data := by
    have h0 : CallFrame m (G m) (wsJ m t c p j ++ [(56, BitVec.ofNat 64 (sl m t j)),
        (64, BitVec.ofNat 64 (64 * j))]) st.data :=
      ⟨WordsAt.sub hw (mem_app fun x hx => by
        simp only [wsR, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with rfl | rfl <;> simp), h.cf.df, hk⟩
    have h1 := CallFrame.walk h0 hm1 hwf aww (r := 0) rfl rfl fun q hq hne => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact absurd rfl hne
    refine ⟨WordsAt.sub (WordsAt.append h1.words (B := G m) (t₂ := [(96, BitVec.ofNat 64 (j + 1))])
      fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact h96) ?_, h1.df, h1.kept⟩
    rw [List.append_assoc]
    refine mem_app fun x hx => ?_
    simp only [wsC, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp
  refine .done _ ⟨hpc1, hB.step hpre hf (hm1.kept hwf) (by reg_fast [] []) ((kreg hm1 akp (by simp)).trans hB.rbp),
    Nat.pos_of_ne_zero (hpre.nchPos t ht), ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcf,
    Staged.keep hb ht hB.stg sl3 (fun _ h => g_some hpre h) hf h.stgd, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  · show st1.data.regs.get64 .rax = _
    rw [reg_of hm1 aax, hL 64 (by decide)]
    exact hw (64, BitVec.ofNat 64 (64 * j)) (by simp [wsR])
  · show st1.data.regs.get64 .rcx = _
    rw [reg_of hm1 acx]
    show BinOp.apply .add .W64 ((Sym.load 0 64 8).eval (EG st.data m)) ((Sym.load 0 56 8).eval (EG st.data m)) = _
    rw [hL 64 (by decide), hL 56 (by decide), hw (64, BitVec.ofNat 64 (64 * j)) (by simp [wsR]),
      hw (56, BitVec.ofNat 64 (sl m t j)) (by simp [wsR]), addN]
  · show st1.data.regs.get64 .rsi = _
    rw [reg_of hm1 asi, hL 88 (by decide), hw (88, p) (by simp [wsJ]), Nat.mul_zero, BitVec.add_zero]
  · show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 adi]
    rfl
  · show st1.data.regs.get64 .r8 = _
    rw [reg_of hm1 ar8, hL 24 (by decide), hw (24, chP m t) (by simp [wsJ, wsS]), Nat.mul_zero, BitVec.add_zero]
  · show st1.data.regs.get64 .r12 = _
    rw [reg_of hm1 ar12, hL 168 (by decide)]
    exact hw (168, BitVec.ofNat 64 t) (by simp [wsJ, wsS])
  · show st1.data.regs.get64 .r13 = _
    rw [reg_of hm1 ar13, hL 160 (by decide)]
    exact hw (160, widthP m) (by simp [wsJ, wsS, wsT, wsE])

end

end X86.Pilot.NC10StageCols
