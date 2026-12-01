module

public import X86.Pilot.NC6Lem

/-!
# `New_call_6`: back from `block`

`w60`: an empty block goes to the slot store with the accumulator zero; otherwise to its first pair's head, `b` and
the block's end kept at 128 and 144 (`afterBlock`).
-/

namespace X86.Pilot.NC6Model

open X86.Sym X86.Cfg X86.Code.F.New_call_2f8a699f X86.Pilot.NC6Walks

@[expose] public section

theorem slotV_empty (P : PV) {m : MachineData} {b : Nat} (h : lo m (b + 1) = lo m b) (j : Nat) :
    slotV P m b j = 0 := by
  unfold slotV
  rw [h, Nat.sub_self]
  rfl

theorem accV_zero (P : PV) (m : MachineData) (b : Nat) (j : Nat) : accV P m b 0 j = 0 := rfl

section
variable [XHostV] {P : PV}

/-- **Back from `block`**: the slot store of an empty block, or the head of the block's first pair. -/
theorem afterBlock {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre P m) {b : Nat} (st : MachineState)
    (hA : A60 k P m b st) : Eventually (stepX) (fun st' => H35 k P m b st' ∨ I77 k P m b (lo m b) st') st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hB := hA.bs
  have hk := hB.cf.kept
  have hbe : b ≤ eOf m := Nat.le_of_lt hA.lt
  have hle : lo m b ≤ lo m (b + 1) := lo_mono m (Nat.le_succ b)
  have hle' : lo m (b + 1) ≤ lo m (eOf m) := lo_mono m hA.lt
  obtain ⟨fm, fn⟩ := frame_ok hpre hk
  let E := Env.ofMachine st.data [(B m, 312)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨fm, fn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S60 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rg.r12.trans (eval_ptr rfl 56).symm, hB.rsp.trans (eval_ptr rfl 8).symm,
      trivial⟩ trivial trivial trivial
  have hz : ∀ o ∈ zs, E.load 0 o 8 = 0 := fun o ho => by
    have h8 : o + 8 ≤ 312 := by
      simp only [zs, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [load_eq (r := 0) rfl fm h8]
    exact hA.z o ho
  have hax : (Sym.reg .rax).eval E = BitVec.ofNat 64 (lo m b) := hA.rax
  have hdx : (Sym.reg .rdx).eval E = BitVec.ofNat 64 (lo m (b + 1)) := hA.rdx
  have hloE : lo m (eOf m) < 2 ^ 64 := by
    have := hpre.hiE
    have := hpre.eC.nw
    unfold NoWrap at this
    have := (eqP m).isLt
    omega
  ok_split w60_ok with k0 di0 sp0 r80 r100 r110 r120 w0 ww0 rg0 k1 bx1 cx1 di1 sp1 r81 r101 r111 r121 r131 r141 r151
    w1a w1b ww1 rg1
  refine walk_then hp w60 hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · -- an empty block
    have heq : lo m (b + 1) = lo m b := by
      have h := (nult hc.1).mp rfl
      rw [hax, hdx, lt64 (by omega), lt64 (by omega)] at h
      omega
    simp only [Stop.Ok] at hpc'
    have hf1 := stackW hpre hm' hwf ww0 rfl (by decide)
    have hW : ∀ o, o + 8 ≤ 312 → word st'.data.dmem (B m + BitVec.ofNat 64 o) =
        (loadSym w60.S0.mem 0 o 8).eval E := fun o ho => hm'.word hwf (r := 0) (sz := 312) (by rw [rg0]; rfl) rfl ho
    have hkp := List.all_eq_true.mp w60_keep
    have hkw : ∀ o, (o, Sym.load 0 o 8) ∈ [(40, Sym.load 0 40 8), (48, Sym.load 0 48 8), (72, Sym.load 0 72 8),
        (80, Sym.load 0 80 8)] → o ∈ zs → word st'.data.dmem (B m + BitVec.ofNat 64 o) = 0 := fun o ho hz' => by
      have h1 := beq_iff_eq.mp (hkp _ ho)
      have h8 : o + 8 ≤ 312 := by
        simp only [zs, List.mem_cons, List.not_mem_nil, or_false] at hz'
        rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hW o h8, h1]
      exact hz o hz'
    refine ⟨hpc', hA.ge, hA.lt, ⟨CallFrame.walk1 hB.cf hm' hwf ww0 (r := 0) rfl (by simp [wordsAvoid, ws])
        (by decide), by rw [heq]; exact hB.done.keepK hpre hbe (lo_mono m hbe) hf1, fr_keepK hB.fr hf1,
        (hm'.regs .rsp _ sp0).trans (eval_ptr rfl 8)⟩,
      ⟨(hm'.regs .r12 _ r120).trans (eval_ptr rfl 56), (reg_all hm' k0 (q := .r13) (by simp)).trans hA.rg.r13,
        (reg_all hm' k0 (q := .rbp) (by simp)).trans hA.rg.rbp, (reg_all hm' k0 (q := .r14) (by simp)).trans hA.rg.r14,
        (reg_all hm' k0 (q := .rbx) (by simp)).trans hA.rg.rbx, (reg_all hm' k0 (q := .r15) (by simp)).trans hA.rg.r15⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [slotV_empty P heq]
    · exact (hm'.regs .r10 _ r100).trans (hz 24 (by simp [zs]))
    · exact (hm'.regs .r11 _ r110).trans (hz 32 (by simp [zs]))
    · exact hkw 40 (by simp) (by simp [zs])
    · exact hkw 48 (by simp) (by simp [zs])
    · exact (hm'.regs .r8 _ r80).trans (hz 56 (by simp [zs]))
    · exact (hm'.regs .rdi _ di0).trans (hz 64 (by simp [zs]))
    · exact hkw 72 (by simp) (by simp [zs])
    · exact hkw 80 (by simp) (by simp [zs])
  · -- the first pair
    have hlt : lo m b < lo m (b + 1) := by
      have h : ¬((Sym.reg .rdx).eval E).toNat ≤ ((Sym.reg .rax).eval E).toNat := fun h' =>
        absurd ((nult hc.1).mpr h') (by decide)
      rw [hax, hdx, lt64 (by omega), lt64 (by omega)] at h
      omega
    simp only [Stop.Ok] at hpc'
    have hf1 := stackW hpre hm' hwf ww1 rfl (by decide)
    have hW : ∀ o, o + 8 ≤ 312 → word st'.data.dmem (B m + BitVec.ofNat 64 o) =
        (loadSym w60.S1.mem 0 o 8).eval E := fun o ho => hm'.word hwf (r := 0) (sz := 312) (by rw [rg1]; rfl) rfl ho
    have hr13 : 16 * lo m b + 8 < 2 ^ 64 := by
      have := hpre.hiE
      have := hpre.eC.nw
      unfold NoWrap at this
      omega
    refine ⟨hpc', hA.ge, hA.lt, Nat.le_refl _, hlt, ⟨CallFrame.walk1 hB.cf hm' hwf ww1 (r := 0) rfl
        (by simp [wordsAvoid, ws]) (by decide), hB.done.keepK hpre hbe (lo_mono m hbe) hf1, fr_keepK hB.fr hf1,
        (hm'.regs .rsp _ sp1).trans (eval_ptr rfl 8)⟩, (hm'.regs .rcx _ cx1).trans hax, ?_,
      by rw [hW 128 (by decide), w1a]; exact hA.rg.r14, by rw [hW 144 (by decide), w1b]; exact hdx, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩ <;> try simp only [Nat.sub_self, accV_zero]
    · rw [hm'.regs .r13 _ r131]
      show BinOp.apply .or .W64 (BinOp.apply .shl .W64 ((Sym.reg .rax).eval E) (BitVec.ofNat 64 4))
        (BitVec.ofNat 64 8) = _
      rw [hax, r13_eval]
    · exact (hm'.regs .r10 _ r101).trans (hz 24 (by simp [zs]))
    · exact (hm'.regs .r11 _ r111).trans (hz 32 (by simp [zs]))
    · exact (hm'.regs .r12 _ r121).trans (hz 40 (by simp [zs]))
    · exact (hm'.regs .r14 _ r141).trans (hz 48 (by simp [zs]))
    · exact (hm'.regs .r8 _ r81).trans (hz 56 (by simp [zs]))
    · exact (hm'.regs .rdi _ di1).trans (hz 64 (by simp [zs]))
    · exact (hm'.regs .r15 _ r151).trans (hz 72 (by simp [zs]))
    · exact (hm'.regs .rbx _ bx1).trans (hz 80 (by simp [zs]))

end

end

end X86.Pilot.NC6Model
