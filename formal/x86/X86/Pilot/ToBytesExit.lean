module

public import X86.Pilot.ToBytesKit
public import X86.Pilot.ToBytesWalksA
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `AggregateProof::to_bytes`: the exit

`exit513`: from `A513`, `w513` copies the vector's header to `out`, pops the saves and returns: `Ret`.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA

@[expose] public section

section
variable [AllocModel] [XHost]

omit [XHost] in
/-- The pops: the caller's callee-saved registers. -/
theorem pops_ok {m d : MachineData} {bs : List UInt8} (hM : Mid G (wsB m) m bs d) :
    ∀ p ∈ pops, p.2 + 8 ≤ 288 ∧ word d.dmem (B G m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1 := by
  intro p hp
  simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, hM.cf.word_at (o := 232) (v := reg m .rbx) (by simp [wsB])⟩
  · exact ⟨by decide, hM.cf.word_at (o := 240) (v := reg m .r12) (by simp [wsB])⟩
  · exact ⟨by decide, hM.cf.word_at (o := 248) (v := reg m .r13) (by simp [wsB])⟩
  · exact ⟨by decide, hM.cf.word_at (o := 256) (v := reg m .r14) (by simp [wsB])⟩
  · exact ⟨by decide, hM.cf.word_at (o := 264) (v := reg m .r15) (by simp [wsB])⟩
  · exact ⟨by decide, hM.cf.word_at (o := 272) (v := reg m .rbp) (by simp [wsB])⟩

omit [AllocModel] [XHost] in
theorem pops_all : ∀ q, calleeSaved q = true → q ∉ pops.map Prod.fst → False := by
  intro q hq hq'
  have := calleeSaved_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hq' (by simp [pops])

/-- **The exit**: `out` gets the vector's header, the frame's pops, `ret`. -/
theorem exit513 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hA : A513 k m st) : Eventually (stepX) (Ret m) st := by
  have hwin := hpre.win
  obtain ⟨hB, hW, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  have oM := hpre.oMap.of_kept hk
  have oN := hpre.oNw
  have oW := hpre.oW
  unfold NoWrap at oN
  unfold Apart at oW
  have oF : Apart (outOf m) 24 (B G m) 288 := by unfold Apart; omega_only [oW, hB, hW]
  have oF' := oF
  unfold Apart at oF'
  have hO : word st.data.dmem (B G m + BitVec.ofNat 64 176) = outOf m :=
    hM.cf.word_at (o := 176) (v := outOf m) (by simp [wsB])
  have hR : word st.data.dmem (B G m + BitVec.ofNat 64 280) = word m.dmem (rspOf m) :=
    hM.cf.word_at (o := 280) (v := word m.dmem (rspOf m)) (by simp [wsB])
  let E := Env.ofMachine st.data [(B G m, 288), (outOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨oM, hpre.oNw⟩] [oF']
  have hm : Match E S513 st.data := by
    match_with using [S513] [hA.rsp] [hal]
    show (Sym.load 0 176 8).eval E = outOf m + BitVec.ofNat 64 0
    rw [show (Sym.load 0 176 8).eval E = E.load 0 176 8 from rfl, load_eq (r := 0) rfl fM (by decide), hO,
      BitVec.add_zero]
  refine walk_then hp w513 hwf ⟨trivial, trivial⟩ hA.ip hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  ok_split w513_ok with a1 a2 a3 a4 a5 sp a7 a8 a9 a10 o8 o0 o16 ww rg
  have hf := frR hm' hwf ww (r := 1) rfl (by decide)
  have hk1 := hm'.kept hwf
  have hX : ∀ q : BitVec 64, (∃ p ∈ [((1 : Nat), (0 : Nat), (24 : Nat))], (outOf m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (outOf m).toNat + p.2.2) → InRange (outOf m) 24 q := fun q hq => by
    obtain ⟨p, hp, h1, h2⟩ := hq
    simp only [List.mem_singleton] at hp
    subst hp
    exact (inRange_iff hpre.oNw).mpr ⟨by simpa using h1, by simpa using h2⟩
  have hf' : SameOutside st.data.dmem st'.data.dmem (InRange (outOf m) 24) := hf.mono hX
  have hhd : ∀ j < 24, ¬InRange (outOf m) 24 (V G m + BitVec.ofNat 64 j) := fun j hj hx => by
    rw [inRange_iff hpre.oNw, toNat_add_ofNat _ _ (by omega_only [hV, hB, hE, hj]), hV] at hx
    omega_only [hx, oF', hj]
  have hv : VecOk G m st'.data.dmem (enc m) := Sd.vecOk_keep hM.vec hf' hk1 fun q hq => by
    obtain ⟨j, hj, rfl⟩ := of_inRange hq
    refine ⟨hpre.oMap j hj, fun hx => ?_, fun hx => ?_⟩
    · rw [inRange_iff (by omega_only [hV, hB, hE]), toNat_add_ofNat _ _ (by omega_only [oN, hj]), hV] at hx
      omega_only [hx, oF', hj]
    · have := hpre.oG
      have b0 := base_nw (self := ‹AllocModel›)
      unfold NoWrap at b0
      unfold Apart at this
      rw [inRange_iff b0, toNat_add_ofNat _ _ (by omega_only [oN, hj])] at hx
      omega_only [hx, this, hj, oN]
  have hW1 : ∀ o, o + 8 ≤ 24 →
      word st'.data.dmem (outOf m + BitVec.ofNat 64 o) = (loadSym w513.S0.mem 1 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 1) (sz := 24) (by rw [rg]; rfl) rfl ho
  have hL : ∀ o, o + 8 ≤ 288 → (Sym.load 0 o 8).eval E = word st.data.dmem (B G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl fM ho
  have hkV : ∀ o, o + 8 ≤ 24 →
      word st'.data.dmem (V G m + BitVec.ofNat 64 o) = word st.data.dmem (V G m + BitVec.ofNat 64 o) :=
    fun o ho => hf'.word fun j hj => by rw [← add_ofNat_add]; exact hhd _ (by omega)
  have hVB : ∀ o, o ≤ 16 → V G m + BitVec.ofNat 64 o = B G m + BitVec.ofNat 64 (120 + o) := fun o ho => by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega_only [hV, hB, hE, ho]), hV, toNat_add_ofNat _ _ (by omega_only [hB, hE, ho])]
    omega
  have h288 : B G m + BitVec.ofNat 64 288 = rspOf m + 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega_only [hB, hE]
  refine ⟨exit_ret (r := 0) rfl fM (o := 280) (by decide) hR hpc',
    exit_rsp hm' rfl sp (k := 288) h288, post_of hv ((hM.fr.trans hf').mono fun q hq => ?_)
      (hk.trans hk1) (hm'.df.trans hM.cf.df)
      (exit_saved hm' rfl fM w513_pops (pops_ok hM) fun q hq hq' => (pops_all q hq hq').elim) ?_ ?_ ?_,
    fun q hq => ?_⟩
  · rcases hq with hq | hq
    · exact .inr hq
    · exact .inl hq
  · have e := hW1 0 (by decide)
    have e' := hkV 0 (by decide)
    simp only [BitVec.add_zero] at e e'
    rw [e, o0, hL 120 (by decide), e']
    rw [← hVB 0 (by decide), BitVec.add_zero]
  · unfold outP
    rw [hW1 8 (by decide), o8, hL 128 (by decide)]
    unfold ptrW
    rw [hkV 8 (by decide), hVB 8 (by decide)]
  · rw [hW1 16 (by decide), o16, hL 136 (by decide), ← hVB 16 (by decide)]
    have hl := hM.vec.len
    have h1 := hM.vec.hdr.lenle
    have h2 := hM.vec.hdr.capOk
    rw [hl] at h1
    unfold lenW at hl
    apply BitVec.eq_of_toNat_eq
    rw [hl, BitVec.toNat_ofNat]
    omega
  · rw [MallocKit.live_eq hf' (fun i hi hx => not_inRange_of_apart (Apart.symm hpre.oG) base_nw hpre.oNw hi hx) q]
    exact hM.lv q hq

end

end

end X86.Pilot.ToBytes
