module

public import X86.Pilot.SdCall
public meta import X86.Code.F.Statement_statement_digest_33f03de4
public meta import X86.Sym

/-!
# `statement_digest`: the entry

`w0`: the pushes, `out` and `defer` saved at 40 and 24 of the frame, then `hash_to_scalars(&header[0], guest + 128)`
(`htsStep`): the seed's words at `Z + 104` (`A17`).
-/

namespace X86.Pilot.Sd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Statement_statement_digest_33f03de4 X86.Pilot.SdWalks

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The saved arguments: `defer` at 24, `out` at 40. -/
def sv (m : MachineData) : List (Nat × BitVec 64) := [(24, dfOf m), (40, outOf m)]

/-- Back from the seed's copy at directive 17. -/
structure A17 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 17)
  rsp : rspOf st.data = Z m + BitVec.ofNat 64 16
  cf : CallFrame m (Z m) (ws m) st.data
  sv : WordsAt st.data.dmem (Z m) (sv m)
  rbp : st.data.regs.get64 .rbp = lsOf m
  r13 : st.data.regs.get64 .r13 = daOf m
  r14 : st.data.regs.get64 .r14 = Z m + BitVec.ofNat 64 104
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 128
  seed : ∀ t < 4, word st.data.dmem (Z m + BitVec.ofNat 64 (104 + 8 * t)) =
    word m.dmem (gOf m + BitVec.ofNat 64 (128 + 8 * t))
  fr : SameOutside m.dmem st.data.dmem (InRange (K m) (stack + 2424))

/-- The entry walk's environment: the frame. -/
abbrev E0 (k : Nat) (m : MachineData) : Env := Env.ofMachine m [(Z m, 288)] (fun _ => 0) (Host.addrOf (k + 17)).toBitVec

/-- **The entry**: the pushes, the saves, the seed's copy. -/
theorem entry {k : Nat} (hp : Placed code k)
    (hts : Spec (Labels.label X86.Code.F.Merkle_hash_to_scalars_729d8cd6.sym) HashScalars.Pre HashScalars.Post)
    {m : MachineData} (hpre : Pre m) : Eventually stepX (A17 k m) ⟨m, Host.addrOf k⟩ := by
  have g := geo hpre.sp hpre.kNw
  have hZ := g.hZ; have hK := g.hK; have h0 := g.h0; have k0 := g.k0; have e0 := g.e0
  have hal := hpre.al
  obtain ⟨zM, zNw⟩ := kPart g hpre.kMap (Kept.refl _) (b := Z m) (n := 288) (by omega_only [hZ, hK, h0])
    (by omega_only [hZ, hK, h0, k0])
  have hwf : (E0 k m).WF := by env_with [⟨zM, zNw⟩] []
  have h280 : Z m + BitVec.ofNat 64 280 = rspOf m := below_add _ _
  have h0m : Match (E0 k m) (init [288] [(.rsp, .ptr 0 280)]) m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 280).trans h280).symm, trivial⟩ trivial trivial trivial
  have hm : Match (E0 k m) S0 m := h0m.withAlign (by align_omega)
  ok_split w0_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
  walk_open hp w0 hwf rfl hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hf1 := frR hm1 hwf a18 (r := 0) rfl rfl
  -- what the walk writes: the frame below the return address
  have hW1 : ∀ q : BitVec 64,
      (∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat)), (0, 24, 32), (0, 40, 48), (0, 232, 280)],
      (Z m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (Z m).toNat + p.2.2) →
      (Z m).toNat + 8 ≤ q.toNat ∧ q.toNat < (Z m).toNat + 280 := fun q ⟨p, hp, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> dsimp only at h1 h2 <;> omega_only [h1, h2]
  have a20 : loadSym w0.S0.mem 0 280 8 = .load 0 280 8 :=
    beq_iff_eq.mp w0_ret
  have hw1 : ∀ o, o + 8 ≤ 288 →
      word st1.data.dmem (Z m + BitVec.ofNat 64 o) = (loadSym w0.S0.mem 0 o 8).eval (E0 k m) :=
    fun o ho => hm1.word hwf (r := 0) (by rw [a19]; rfl) rfl ho
  have hcf : CallFrame m (Z m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hw1 232 (by decide), a12]; rfl
    · rw [hw1 240 (by decide), a13]; rfl
    · rw [hw1 248 (by decide), a14]; rfl
    · rw [hw1 256 (by decide), a15]; rfl
    · rw [hw1 264 (by decide), a16]; rfl
    · rw [hw1 272 (by decide), a17]; rfl
    · rw [hw1 280 (by decide), a20]
      show (E0 k m).load 0 280 8 = _
      rw [load_eq (r := 0) rfl zM (by decide), h280]
  have hsv1 : WordsAt st1.data.dmem (Z m) (sv m) := by
    intro p hp
    simp only [sv, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [hw1 24 (by decide), a11]; rfl
    · rw [hw1 40 (by decide), a10]; rfl
  have hr : ∀ q s, w0.S0.reg q = some s → st1.data.regs.get64 q = s.eval (E0 k m) := fun q s hq => hm1.regs q s hq
  have hsp1 : rspOf st1.data = Z m + BitVec.ofNat 64 8 := (hr _ _ a5).trans (eval_ptr rfl 8)
  have hdi1 : st1.data.regs.get64 .rdi = Z m + BitVec.ofNat 64 104 := (hr _ _ a3).trans (eval_ptr rfl 104)
  have hsi1 : st1.data.regs.get64 .rsi = gOf m + BitVec.ofNat 64 128 := by
    rw [hr _ _ a2]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 128) (m.regs.get64 .rsi) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _
  have gK := hpre.gK
  have gN := hpre.gNw
  unfold Apart at gK
  unfold NoWrap at gN
  have z104 := zN g (a := 104) (by omega_only [])
  have z56 := zSub g (a := 56) (by omega_only [])
  -- the seed's words through the walk
  have hseed : ∀ t < 4, word st1.data.dmem (gOf m + BitVec.ofNat 64 128 + BitVec.ofNat 64 (8 * t)) =
      word m.dmem (gOf m + BitVec.ofNat 64 128 + BitVec.ofNat 64 (8 * t)) := fun t ht => by
    refine (hf1.word fun j hj hx => ?_)
    have := hW1 _ hx
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega_only [gN, ht])]; omega_only [gN, ht, hj]),
      toNat_add_ofNat _ _ (by omega_only [gN, ht])] at this
    omega_only [this, gK, hZ, hK, h0, ht, hj]
  refine htsStep g hpre.kMap hpc1 hts hcf hsp1 (o := 104) (by decide) (by decide) hdi1 hsi1
    (hpre.gMap.of_kept hk1) gN (by unfold Apart; omega_only [z104, gK, hZ, hK, h0])
    (by unfold Apart; omega_only [z56, gK, hZ, hK, h0]) fun st' hpc' hsp' hw hf hcf' hcs => .done _ ?_
  have hs : ∀ q, (InRange (Z m + BitVec.ofNat 64 104) 32 q ∨ InRange (Z m - BitVec.ofNat 64 56) 64 q) →
      ((Z m).toNat + 104 ≤ q.toNat ∧ q.toNat < (Z m).toNat + 136) ∨
        ((Z m).toNat - 56 ≤ q.toNat ∧ q.toNat < (Z m).toNat + 8) := fun q hq => by
    rcases hq with hq | hq
    · rw [inRange_iff (by omega_only [z104, hZ, e0]), z104] at hq; exact .inl hq
    · rw [inRange_iff (by omega_only [z56, hZ, e0, h0]), z56] at hq; right; omega_only [hq, hZ, h0]
  refine ⟨hpc', hsp', hcf', hsv1.keep hf fun p hp j hj hx => ?_, ?_, ?_, ?_, ?_, fun t ht => ?_, ?_⟩
  · have hp' : 24 ≤ p.1 ∧ p.1 ≤ 40 := by
      simp only [sv, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp
    rw [← add_ofNat_add] at hx
    have e := zN g (a := p.1 + j) (by omega_only [hp', hj])
    rcases hs _ hx with h' | h' <;> rw [e] at h' <;> omega_only [h', hp', hj]
  · rw [hcs .rbp rfl, hr _ _ a4]; rfl
  · rw [hcs .r13 rfl, hr _ _ a6]; rfl
  · rw [hcs .r14 rfl, hr _ _ a7]; exact eval_ptr rfl 104
  · rw [hcs .r15 rfl, hr _ _ a8]; rfl
  · rw [hw t ht, hseed t ht, ← add_ofNat_add]
  · refine (hf1.trans hf).mono fun q hq => ?_
    rw [inRange_iff (by omega_only [hK, h0, e0])]
    rcases hq with hq | hq
    · have := hW1 _ hq
      omega_only [this, hZ, hK, h0]
    · rcases hs _ hq with h' | h' <;> omega_only [h', hZ, hK, h0]

end

end

end X86.Pilot.Sd
