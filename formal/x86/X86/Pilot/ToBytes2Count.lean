module

public import X86.Pilot.ToBytes2Turn

/-!
# `AggregateClaims::to_bytes`: a scheme's claims

After the count's `spec_extend` (back at `r`): an empty slice goes to the cut `e`, else to the loop's head `h` at pair 0
(`afterCount`); the loop runs to `e` (`loop`), the vector then holding the scheme's encoding.
-/

namespace X86.Pilot.ToBytes2

open X86.Sym X86.Code.F.To_bytes_2 X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Cfg X86.Pilot.MallocKit

@[expose] public section

theorem shl6 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 6) = BitVec.ofNat 64 (64 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

theorem zero_test [Labels] {E : Env} (x : Reg64) (b : Bool)
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg x) (.reg x)) (.lit 0)).eval E = b) :
    b = true ↔ E.regs x = 0 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at h
  rw [← h, beq_iff_eq]
  rfl

section
variable [AllocModel] [Host]

/-- **After a count's `spec_extend`**: to the cut `e` for no pairs, else to the loop's head `h` at pair 0. -/
theorem afterCount {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {bs : List UInt8}
    {p c : BitVec 64} {r h e : Nat}
    (hw : run code jumps cuts r SF = some [⟨[(zC, true)], wC21.S0, .at e⟩, ⟨[(zC, false)], wC21.S1, .at h⟩])
    (st : MachineState) (hpc : st.pc = Host.addrOf (k + r)) (hsp : rspOf st.data = B m + BitVec.ofNat 64 16)
    (hM : Mid m bs st.data) (hbx : reg st.data .rbx = c) (h15 : reg st.data .r15 = p) :
    Eventually (step1 Host.exe) (fun st' => (c.toNat = 0 ∧ AtC k m bs e st') ∨ Head k m bs p c.toNat h 0 st')
      st := by
  obtain ⟨hW, hB, hE, hal⟩ := geo hpre
  obtain ⟨fM, fN, -⟩ := frame_ok hpre hM.cf.kept
  let E := Env.ofMachine st.data [(B m, 192)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hm : Match E SF st.data := by match_with using [SF] [hsp] [hal]
  ok_split wC_ok with s0 k0 m0 g0 k1 bx1 r12 r13 r14 rbp sp1 m1 g1
  refine walk_then hp hw hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hz := (zero_test .rbx true hc.1).mp rfl
    have hz' : c = 0 := by rw [← hbx]; exact hz
    have hww : writesWithin wC21.S0 [] = true := by simp only [writesWithin, m0, List.all_nil]
    exact ⟨by rw [hz']; rfl, hpc', (reg_of hm' s0).trans (eval_ptr rfl 16),
      hM.walk hpre hm' hwf hww rfl (by decide) (by simp [wordsAvoid, ws, hdrW])⟩
  · have hz : ¬E.regs .rbx = 0 := fun h0 => by
      have := (zero_test .rbx false hc.1).mpr h0
      exact absurd this (by decide)
    have hc0 : c.toNat ≠ 0 := fun h0 => hz (by
      show reg st.data .rbx = 0
      rw [hbx]
      exact BitVec.eq_of_toNat_eq h0)
    have hww : writesWithin wC21.S1 [] = true := by simp only [writesWithin, m1, List.all_nil]
    have hM' := hM.walk hpre hm' hwf hww rfl (by decide) (by simp [wordsAvoid, ws, hdrW])
    refine ⟨hpc', Nat.pos_of_ne_zero hc0, ?_, ?_, (reg_of hm' r12).trans (eval_ptr rfl 128),
      (reg_of hm' r13).trans (eval_ptr rfl 24), (reg_of hm' r14).trans (eval_ptr rfl 64),
      (reg_of hm' rbp).trans (eval_ptr rfl 96), (reg_of hm' sp1).trans (eval_ptr rfl 16), ?_⟩
    · refine (reg_all hm' k1 (q := .r15) (by simp)).trans ?_
      rw [Nat.mul_zero, BitVec.add_zero]
      exact h15
    · refine (reg_of hm' bx1).trans ?_
      show BinOp.apply .add .W64 (reg st.data .r15) (BinOp.apply .shl .W64 (reg st.data .rbx) (BitVec.ofNat 64 6)) = _
      rw [h15, hbx, shl6]
      rfl
    · rw [show bytesOf m.dmem p (64 * 0) = [] from rfl, List.append_nil]
      exact hM'

/-- **A loop** from its head at pair `i` to its exit, the vector then holding `pre` and the `n` pairs. -/
theorem loop {k : Nat} (hp : Placed code k) (hse : Spec (Labels.label seL) SpecExtend.Pre SpecExtend.Post)
    {m : MachineData} (hpre : Pre m) {pre : List UInt8} {p : BitVec 64} {n h e : Nat} (hP : Pairs m p n)
    (hlen : pre.length + 64 * n ≤ 2 ^ 60)
    (hwL : run code jumps cuts h SL = some [⟨[], wL29.S0, .call seL (h + 13)⟩])
    (hwM : run code jumps cuts (h + 13) SM = some [⟨[], wM42.S0, .call seL (h + 18)⟩])
    (hwE : run code jumps cuts (h + 18) SM =
      some [⟨[(eC, true)], wE47.S0, .at h⟩, ⟨[(eC, false)], wE47.S0, .at e⟩]) :
    ∀ j i st, n - i = j → Head k m pre p n h i st →
      Eventually (step1 Host.exe) (AtC k m (pre ++ bytesOf m.dmem p (64 * n)) e) st := by
  intro j
  induction j with
  | zero => intro i st hj hH; have := hH.lt; omega
  | succ j ih =>
    intro i st hj hH
    refine Eventually.bind (turn hp hse hpre hP hlen hwL hwM hwE st hH) fun st' h' => ?_
    rcases h' with h' | ⟨-, h'⟩
    · exact ih (i + 1) st' (by omega) h'
    · exact .done _ h'

end

end

end X86.Pilot.ToBytes2
