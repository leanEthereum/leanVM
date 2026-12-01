module

public import X86.Pilot.STStreamDefs
public meta import X86.Code.F.Stream_8ace1ff9
public meta import X86.Sym

/-!
# `Hints::stream`: the pushes and the length's test

`A`: after the pushes, the arguments and the header's words in registers. `H m d i`: the search's head at element
`i`, every earlier element a miss; `I m d i j`: the byte loop's head, element `i`'s length `n` and its first `j`
bytes the name's; `N m d`: no element a hit. `entry`: the pushes and the length tested, to `H 0` or `N`.
-/

namespace X86.Pilot.STStream

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.STStreamWalks
  X86.Code.F.Stream_8ace1ff9

@[expose] public section

theorem m48_eval (x : BitVec 64) :
    BinOp.apply .shl .W64 (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4) =
      BitVec.ofNat 64 (48 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Width.bits]
  rw [show (2 : Nat) % 2 ^ 64 = 2 from rfl]
  omega

variable [AllocModel]

/-- After the pushes: the arguments and the header's words in registers, the caller's words, memory the entry's but
the frame. -/
structure A (m d : MachineData) : Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 8
  rbx : reg d .rbx = vOf m
  r15 : reg d .r15 = nmOf m
  r14 : reg d .r14 = reg m .rdx
  r13 : reg d .r13 = ptrM m
  rbp : reg d .rbp = BitVec.ofNat 64 (lenM m)
  r12 : reg d .r12 = BitVec.ofNat 64 (48 * lenM m)
  cf : CallFrame m (B m) (ws m) d
  fr : SameOutside m.dmem d.dmem (InRange (B m) 64)

/-- The search's head at element `i`. -/
structure H (m d : MachineData) (i : Nat) : Prop where
  a : A m d
  lt : i < lenM m
  miss : ∀ j < i, hitAt m.dmem (ptrM m) (nmOf m) (nOf m) j = false
  rax : reg d .rax = BitVec.ofNat 64 i
  rdx : reg d .rdx = ptrM m + BitVec.ofNat 64 (48 * i)
  rcx : reg d .rcx = ptrM m + BitVec.ofNat 64 (48 * lenM m)

/-- The byte loop's head: element `i`'s length the name's, its first `j` bytes the name's. -/
structure I (m d : MachineData) (i j : Nat) : Prop where
  h : H m d i
  len : sLen m.dmem (ptrM m) i = nOf m
  le : j ≤ nOf m
  eq : ∀ t < j, (m.dmem.get? (sPtr m.dmem (ptrM m) i + BitVec.ofNat 64 t)).getD 0 =
    (m.dmem.get? (nmOf m + BitVec.ofNat 64 t)).getD 0
  rsi : reg d .rsi = sPtr m.dmem (ptrM m) i
  rdi : reg d .rdi = BitVec.ofNat 64 j

/-- No element a hit. -/
structure N (m d : MachineData) : Prop where
  a : A m d
  none : idxOf m = none

theorem lenM_lt {m : MachineData} (hpre : Pre m) : lenM m < 2 ^ 63 := by
  have h1 := hpre.vec.le
  have h2 := hpre.vec.capOk
  unfold lenM
  omega

omit [AllocModel] in
theorem ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

variable [XHostV]

/-- The entry's environment: the frame, the header. -/
abbrev env0 (m : MachineData) : Env := Env.ofMachine m [(B m, 72), (vOf m, 24)] (fun _ => 0) 0

theorem env0_ok {m : MachineData} (hpre : Pre m) : (env0 m).WF ∧ Match (env0 m) SE m := by
  obtain ⟨hB, hW, h0, w0, -, -, vN, vW, -⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := frame_ok hpre
  have hBn' := hBn
  unfold NoWrap at hBn'
  have bv : (B m).toNat + 72 ≤ (vOf m).toNat ∨ (vOf m).toNat + 24 ≤ (B m).toNat := by
    omega_only [vW, hB, hW, h0]
  have hrsp : rspOf m = B m + BitVec.ofNat 64 64 := (B_ret m).symm
  have hdi : reg m .rdi = vOf m := rfl
  refine ⟨by unfold env0; env_with [⟨hBm, hBn⟩, ⟨hpre.vM, hpre.vN⟩] [hBn', bv, vN], ?_⟩
  unfold env0
  match_with using [SE] [hrsp, hdi] []

/-- **A point after the pushes** from `aOk`. -/
theorem a_of {m d : MachineData} (hpre : Pre m) {S : SState} (hm' : Match (env0 m) S d) (ha : aOk S = true) :
    A m d := by
  obtain ⟨hwf, -⟩ := env0_ok hpre
  obtain ⟨hBm, hBn⟩ := frame_ok hpre
  simp only [aOk, Bool.and_eq_true, beq_iff_eq] at ha
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpu, hsp⟩, hbx⟩, h15⟩, h14⟩, h13⟩, hbp⟩, h12⟩, hww⟩, hrg⟩ := ha
  have hf : SameOutside m.dmem d.dmem (InRange (B m + BitVec.ofNat 64 8) (64 - 8)) :=
    hm'.sameOutside_range hwf hww (r := 0) (sz := 72) (lo := 8) (hi := 64) rfl (hBn.mono (by decide)) (by decide)
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hf' : SameOutside m.dmem d.dmem (InRange (B m) 64) := hf.mono fun q h => by
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
    rw [inRange_iff (by omega)]
    omega
  have hpw : ∀ p ∈ pushes, word d.dmem (B m + BitVec.ofNat 64 p.2) = reg m p.1 := fun p hp => by
    have h := List.all_eq_true.mp hpu p hp
    simp only [beq_iff_eq] at h
    have hle : p.2 + 8 ≤ 72 := by
      simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hm'.word hwf (r := 0) (sz := 72) (by rw [hrg]; rfl) rfl hle, h]
    rfl
  have l8 : (env0 m).load 1 8 8 = ptrM m := load_eq (r := 1) rfl hpre.vM (by decide)
  have l16 : (env0 m).load 1 16 8 = BitVec.ofNat 64 (lenM m) := by
    rw [load_eq (r := 1) rfl hpre.vM (by decide)]
    unfold lenM lenAt
    rw [ofNat_toNat]
  refine ⟨(reg_of hm' hsp).trans (eval_ptr rfl 8), (reg_of hm' hbx).trans (ptr0 rfl), reg_of hm' h15,
    reg_of hm' h14, (reg_of hm' h13).trans l8, (reg_of hm' hbp).trans l16, (reg_of hm' h12).trans ?_,
    ⟨fun p hp => ?_, hm'.df, hm'.kept hwf⟩, hf'⟩
  · show BinOp.apply .shl .W64 (BinOp.apply .add .W64 ((env0 m).load 1 16 8) (BinOp.apply .mul .W64
      ((env0 m).load 1 16 8) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4) = _
    rw [m48_eval, l16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := lenM_lt hpre; omega)]
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpw (.rbx, 16) (by simp [pushes])
  · exact hpw (.r12, 24) (by simp [pushes])
  · exact hpw (.r13, 32) (by simp [pushes])
  · exact hpw (.r14, 40) (by simp [pushes])
  · exact hpw (.r15, 48) (by simp [pushes])
  · exact hpw (.rbp, 56) (by simp [pushes])
  · show word d.dmem (B m + BitVec.ofNat 64 64) = word m.dmem (rspOf m)
    rw [hf'.word fun j hj => ?_, B_ret]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega

/-- **The entry**: the pushes and the length's test, to the search's head or the miss. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => (st.pc = Host.addrOf (k + 38) ∧ N m st.data) ∨
      (st.pc = Host.addrOf (k + 21) ∧ H m st.data 0)) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hwf, hm⟩ := env0_ok hpre
  ok_split wE_ok with a0 a1 x1 d1 c1
  have l8 : (env0 m).load 1 8 8 = ptrM m := load_eq (r := 1) rfl hpre.vM (by decide)
  have l16 : (env0 m).load 1 16 8 = BitVec.ofNat 64 (lenM m) := by
    rw [load_eq (r := 1) rfl hpre.vM (by decide)]
    unfold lenM lenAt
    rw [ofNat_toNat]
  have hl := lenM_lt hpre
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval (env0 m) =
      decide (lenM m = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((env0 m).load 1 16 8) ((env0 m).load 1 16 8))
      (BitVec.ofNat 64 0) = _
    rw [andZ, eqN, l16, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine walk_then hp wE hwf (by unfold env0; walk_ret) rfl hm ⟨fun st' ⟨hm', hc', hpc'⟩ => ?_,
    fun st' ⟨hm', hc', hpc'⟩ => ?_, trivial⟩
  · have h0 : lenM m = 0 := by
      have h := hc'.1
      dsimp only at h
      rw [hz] at h
      simpa using h
    refine .done _ (.inl ⟨hpc', a_of hpre hm' a0, ?_⟩)
    unfold idxOf idxIn
    rw [h0]
    rfl
  · have h0 : lenM m ≠ 0 := by
      have h := hc'.1
      dsimp only at h
      rw [hz] at h
      simpa using h
    refine .done _ (.inr ⟨hpc', a_of hpre hm' a1, Nat.pos_of_ne_zero h0, fun j hj => absurd hj (by omega),
      reg_of hm' x1, ?_, ?_⟩)
    · refine (reg_of hm' d1).trans ?_
      rw [Nat.mul_zero, BitVec.add_zero]
      exact l8
    · refine (reg_of hm' c1).trans ?_
      show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BinOp.apply .add .W64 ((env0 m).load 1 16 8)
        (BinOp.apply .mul .W64 ((env0 m).load 1 16 8) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4))
        ((env0 m).load 1 8 8) = _
      rw [m48_eval, l16, l8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _

end

end X86.Pilot.STStream
