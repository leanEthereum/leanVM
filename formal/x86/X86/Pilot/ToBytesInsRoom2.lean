module

public import X86.Pilot.ToBytesInsGrow2
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: room for the insertion

`room`: from `A161`, `w161` goes on to 170 when `distinct` has room, or calls `grow_one` on it (`growPre`,
`afterGrow`) and `w168` reloads its pointer: `A170`.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort

@[expose] public section

theorem distinct_len (key : Nat → Nat) (n : Nat) : (distinctOf key n).length ≤ n := by
  induction n with
  | zero => simp [distinctOf]
  | succ n ih =>
    rw [distinctOf_succ]
    unfold insOne
    split
    · omega
    · have := congrArg List.length
        (List.takeWhile_append_dropWhile (p := fun x => decide (key x < key n)) (l := distinctOf key n))
      simp only [List.length_append, List.length_cons] at this ⊢
      omega

section
variable [AllocModel] [XHost]

/-- **Room for the insertion.** -/
theorem room {k : Nat} (hp : Placed code k)
    (hgo : Spec (Labels.label X86.Code.F.Grow_one_23.sym) (GrowOne.PreNN 8 8) (GrowOne.Post 8 8))
    {m : MachineData} (hpre : Pre m) (p i : Nat) (c q : BitVec 64) (pos : Nat) (st : MachineState)
    (hA : A161 k m p i c q pos st) : Eventually (stepX) (fun st' => ∃ c' q', A170 k m p i c' q' pos st') st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  have hph := hpre.phase p hA.lt
  have hdv := hA.dv
  have hlen := hdv.lenLt
  have hl256 : (dlI m p i).length ≤ 256 := by
    have := hph.le
    have := hA.hi
    have : (dlI m p i).length ≤ i := distinct_len (pkey m p) i
    omega
  let E := Env.ofMachine st.data [(B G m, 288)] (fun _ => 0) (Host.addrOf (k + 168)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hm : Match E S161 st.data := by match_with using [S161] [hA.rsp, hA.r14] [hal]
  have w144 : word st.data.dmem (fa m 144) = c := hM.cf.word_at (o := 144) (v := c) (by simp [ws131, wsQ])
  have w152 : word st.data.dmem (fa m 152) = q := hM.cf.word_at (o := 152) (v := q) (by simp [ws131, wsQ])
  have l144 : E.load 0 144 8 = c := by rw [load_eq (r := 0) rfl fM (by decide)]; exact w144
  ok_split w161_ok with a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 b6 b7 b8
  walk_open hp w161 hwf hA.ip hm [] [] as st1 hm1 hc1 hpc1
  · -- room already
    have he : (!CmpOp.apply .eq .W64 (st.data.regs.get64 .r9) (E.load 0 144 8)) = true := hc1.1
    rw [Bool.not_eq_true', hA.r9, l144] at he
    have hne : (dlI m p i).length ≠ c.toNat := fun e => by
      rw [e, ← wN, (ceq _ _).mpr rfl] at he
      exact absurd he (by decide)
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a4
    have hww : writesWithin w161.S0 [] = true := by simp only [writesWithin, a4, List.all_nil]
    refine .done _ ⟨c, q, hpc1, hA.lt, hA.hi, hA.new, hA.ins, (reg_of hm1 a2).trans (eval_ptr rfl 16),
      (keepR hm1 a1 (by simp)).trans hA.r15, (keepR hm1 a1 (by simp)).trans hA.rbp,
      (keepR hm1 a1 (by simp)).trans hA.r9, (keepR hm1 a1 (by simp)).trans hA.r10,
      (keepR hm1 a1 (by simp)).trans hA.r12, (keepR hm1 a1 (by simp)).trans hA.rbx,
      (reg_of hm1 a3).trans (eval_ptr rfl 36), Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hdv,
      by have := hdv.le; omega⟩
  · -- full: `grow_one`
    have he : (!CmpOp.apply .eq .W64 (st.data.regs.get64 .r9) (E.load 0 144 8)) = false := hc1.1
    rw [Bool.not_eq_false', hA.r9, l144, ceq] at he
    have hfull : (dlI m p i).length = c.toNat := by
      rw [← he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hM1 := Mid.walk0 hwin hM hm1 hwf b7 rfl rfl rfl
    have hdv1 := DV.walk0 hwin hdv hm1 hwf b7 rfl rfl
    have hk1 := hM1.cf.kept
    obtain ⟨fM1, -, -⟩ := frameT hwin hk1
    have hW1 : ∀ o, o + 8 ≤ 288 → word st1.data.dmem (fa m o) = (loadSym w161.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 288) (by rw [b8]; rfl) rfl ho
    have hsp1 : rspOf st1.data = fa m 8 := (reg_of hm1 b3).trans (eval_ptr rfl 8)
    have hdi1 : st1.data.regs.get64 .rdi = fa m 144 := (reg_of hm1 b2).trans (eval_ptr rfl 144)
    have w144' : word st1.data.dmem (fa m 144) = c := hM1.cf.word_at (o := 144) (v := c) (by simp [ws131, wsQ])
    have w152' : word st1.data.dmem (fa m 152) = q := hM1.cf.word_at (o := 152) (v := q) (by simp [ws131, wsQ])
    refine call_leaf hpc1 hgo (growPre hwin hM1 w144' w152' hsp1 hdi1 hdv1 (by omega)) fun st2 hpc2 hsp2 hq => ?_
    have hcs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r := hq.2.2.2.1
    obtain ⟨hM2, h144, hdv2, hroom, hncle⟩ := afterGrow hwin hM1 hdv1 hfull (by omega) hsp1 hdi1 hq
    have hk2 := hM2.cf.kept
    obtain ⟨fM2, -, -⟩ := frameT hwin hk2
    let E2 := Env.ofMachine st2.data [(B G m, 288)] (fun _ => 0) 0
    have hwf2 : E2.WF := by env_with [⟨fM2, fN⟩] []
    have hsp2' : rspOf st2.data = fa m 16 := by rw [hsp2, hsp1, ← add_ofNat_add]
    have h14 : st2.data.regs.get64 .r14 = fa m 36 := (hcs .r14 rfl).trans ((reg_of hm1 b5).trans (eval_ptr rfl 36))
    have hm2 : Match E2 S168 st2.data := by match_with using [S168] [hsp2', h14] [hal]
    ok_split w168_ok with c1 c2 c3 c4 c5 c6 c7
    walk_open hp w168 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
    have hd : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 c6
    have hww : writesWithin w168.S0 [] = true := by simp only [writesWithin, c6, List.all_nil]
    have hM3 := Mid.walk0 hwin hM2 hm3 hwf2 hww rfl rfl rfl
    have hnc : (BitVec.ofNat 64 (GrowOne.newCap 8 st1.data)).toNat = GrowOne.newCap 8 st1.data := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [hncle, hfull, hl256])]
    have kk : ∀ r, calleeSaved r = true → r ∈ [Reg64.rbx, .rbp, .r12, .r15] →
        st3.data.regs.get64 r = st.data.regs.get64 r := fun r hr hm' => by
      have h1 : r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r11, .r12, .r13, .r15] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm' ⊢
        rcases hm' with rfl | rfl | rfl | rfl <;> simp
      have h2 : r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm' ⊢
        rcases hm' with rfl | rfl | rfl | rfl <;> simp
      exact (keepR hm3 c1 h1).trans ((hcs r hr).trans (keepR hm1 b1 h2))
    have w144'' : word st3.data.dmem (fa m 144) = BitVec.ofNat 64 (GrowOne.newCap 8 st1.data) := by rw [hd]; exact h144
    have w152'' : word st3.data.dmem (fa m 152) = word st2.data.dmem (fa m 152) := by rw [hd]
    refine .done _ ⟨_, word st2.data.dmem (fa m 152), hpc3, hA.lt, hA.hi, hA.new, hA.ins,
      (reg_of hm3 c2).trans (eval_ptr rfl 16), (kk .r15 rfl (by simp)).trans hA.r15,
      (kk .rbp rfl (by simp)).trans hA.rbp, ?_, ?_, (kk .r12 rfl (by simp)).trans hA.r12,
      (kk .rbx rfl (by simp)).trans hA.rbx, (reg_of hm3 c5).trans (eval_ptr rfl 36),
      ?_, by rw [hd]; exact hdv2, by rw [hnc]; exact hroom⟩
    · rw [reg_of hm3 c3]
      exact (hcs .r13 rfl).trans ((reg_of hm1 b4).trans hA.r9)
    · rw [reg_of hm3 c4]
      show E2.load 0 152 8 = _
      rw [load_eq (r := 0) rfl fM2 (by decide)]
    · refine Mid.sub (Mid.add (Mid.add hM3 w144'') w152'') fun x hx => ?_
      simp only [ws131, wsQ, ws131o, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with ((hx | hx | hx | hx | hx | hx | hx) | hx | hx) <;> simp [hx]

end

end

end X86.Pilot.ToBytes
