module

public import X86.Pilot.LayAlloc

/-!
# `AdditiveNttF64::layers`: the entry and the contract

From the entry: `g = 0` (no allocation, `pairs` dangling at 8) to the first chunk or the end, else `aCall`
(`entry`); the contract from the steps (`spec`).
-/

namespace X86.Pilot.Lay

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Code.F.Layers_5895b2a7

@[expose] public section

theorem reg0 {S : SState} (h : S.regions.head? = some 168) : S.regions[0]? = some 168 := by
  cases hS : S.regions with
  | nil => rw [hS] at h; simp at h
  | cons a l => rw [hS] at h; simpa using h

section
variable [AllocModel] [XHostV]

/-- **The entry.** -/
theorem entry {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (h : Pre m) :
    EntryOk k m := by
  have hn := h.nums
  have hg32 := h.g32
  have hcap := cap_lt hg32
  have hL := h.Llt
  have h2a : 1 ≤ 2 ^ gOf m := Nat.one_le_two_pow
  have h2b : 2 ^ gOf m < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hcz : gOf m = 0 ∧ capOf m = 0 ∨ 1 ≤ gOf m ∧ 1 ≤ capOf m := by
    rcases Nat.eq_zero_or_pos (gOf m) with h0 | h0
    · exact .inl ⟨h0, by unfold capOf; rw [h0]⟩
    · exact .inr ⟨h0, by unfold capOf; exact Nat.le_trans h0 (Nat.le_mul_of_pos_right _ h2a)⟩
  obtain ⟨fM, fN, -, fR, -, -⟩ := h.frame
  have aFR := fR
  unfold Apart at aFR
  have hn1 : 1 ≤ nOf m := by rw [h.pw]; exact h2a
  have hwf : (E0 m k).WF := by
    env_with [⟨fM, fN⟩, ⟨h.rsMap.mono (by omega), h.rsNw.mono (by omega)⟩] [aFR, hn1]
  have hrsp : m.regs.get64 .rsp = B m + BitVec.ofNat 64 160 := (B_add m).symm
  have hrsi : m.regs.get64 .rsi = rsOf m := rfl
  have hm : Match (E0 m k) S0 m := by match_with using [S0] [hrsp, hrsi] []
  have l18 : (E0 m k).load 1 8 8 = BitVec.ofNat 64 (LOf m) :=
    (load_eq (r := 1) rfl (hwf.mapped 1 _ _ rfl) (by decide)).trans (ofNat_toNat' _).symm
  ok_split w0_ok with s2sp s2ws s2rg s2w56 s2w64 s2w72 s2w104 s2ww s3sp s3ws s3rg s3cx s3r12 s3r14 s3kp s3w8 s3w16
    s3w24 s3w48 s3w56 s3w64 s3w72 s3w104 s3ww b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13
  simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq] at s3kp
  refine walk_then hp w0 hwf ?_ rfl hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  refine ⟨fun st1 hl1 => ?_, fun st1 hl1 => ?_, fun st1 hl1 => ?_, fun st1 hl1 => ?_, fun st1 hl1 => ?_,
    fun st1 hl1 => ?_⟩ <;> obtain ⟨hm1, hc1, hpc1⟩ := hl1
  · exfalso
    leaf_only hc1 [hn.rdx] [h2a, h2b]
  · exfalso
    leaf_only hc1 [hn.rdx, hn.lz, hn.gx, hn.sh, hn.c63] [hcz, hcap, h2a, h2b]
  · have hc : LOf m = 0 ∧ gOf m = 0 := by
      leaf_only hc1 [l18, hn.rdx, hn.lz, hn.gx, hn.sh, hn.c63] [hcz, hcap, hL, h2a, h2b]
    have hfr := walk_fr h hm1 hwf s2ww (lo := 8) (hi := 160) (by decide) (by decide) (by decide)
    have hX : ∀ q, InRange (B m + BitVec.ofNat 64 8) (160 - 8) q → InRange (W m) (stack + 192) q :=
      fun q hq => inW h (by decide) (by decide) hq
    have hd : ∀ o, o + 8 ≤ 168 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
        (loadSym w0.S2.mem 0 o 8).eval (E0 m k) :=
      fun o ho => hm1.word hwf (r := 0) (sz := 168) (o := o) (reg0 s2rg) rfl ho
    have hcap0 : capOf m = 0 := by unfold capOf; rw [hc.2]
    refine .done _ (.inr (.inr ⟨8#64, hpc1, (reg_of hm1 s2sp).trans (eval_ptr rfl 8),
      ⟨⟨fun _ => ⟨rfl, live_W h hfr hX⟩, fun h' => absurd hc.2 h'⟩, hfr.mono fun q hq => .inr (.inr (.inl (hX q hq))),
        ⟨ws_entry h hm1 hwf s2ws s2rg, hm1.df, hm1.kept hwf⟩, ?_⟩, fun _ _ w hw => absurd hw (by omega)⟩))
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rw [hd 56 (by decide), s2w56]; rfl
    · rw [hd 64 (by decide), s2w64, hcap0]; rfl
    · rw [hd 72 (by decide), s2w72]; rfl
    · rw [hd 104 (by decide), s2w104]; rfl
  · have hc : LOf m ≠ 0 ∧ gOf m = 0 := by
      leaf_only hc1 [l18, hn.rdx, hn.lz, hn.gx, hn.sh, hn.c63] [hcz, hcap, hL, h2a, h2b]
    have hfr := walk_fr h hm1 hwf s3ww (lo := 8) (hi := 160) (by decide) (by decide) (by decide)
    have hX : ∀ q, InRange (B m + BitVec.ofNat 64 8) (160 - 8) q → InRange (W m) (stack + 192) q :=
      fun q hq => inW h (by decide) (by decide) hq
    have hd : ∀ o, o + 8 ≤ 168 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
        (loadSym w0.S3.mem 0 o 8).eval (E0 m k) :=
      fun o ho => hm1.word hwf (r := 0) (sz := 168) (o := o) (reg0 s3rg) rfl ho
    have hcap0 : capOf m = 0 := by unfold capOf; rw [hc.2]
    have hP0 : P m = [] := by unfold P; rw [hc.2]; rfl
    have hpf : SameOutside m.dmem st1.data.dmem (Fr m) := hfr.mono fun q hq => .inr (.inl (hX q hq))
    refine .done _ (.inr (.inl ⟨8#64, hpc1, by unfold ncOf; omega, (reg_of hm1 s3sp).trans (eval_ptr rfl 8),
      (reg_of hm1 s3cx).trans ((ncS_eval (by omega) hL l18).trans (by rw [Nat.sub_zero]; rfl)), reg_of hm1 s3r12,
      reg_of hm1 s3r14, reg_of hm1 s3kp, ?_,
      ⟨⟨fun _ => ⟨rfl, live_W h hfr hX⟩, fun h' => absurd hc.2 h'⟩, hpf.mono fun _ h => .inr h,
        ⟨ws_entry h hm1 hwf s3ws s3rg, hm1.df, hm1.kept hwf⟩, ?_⟩,
      fun q hq => absurd hq (by rw [hP0]; exact Nat.not_lt_zero _), runs0 h hpf⟩))
    · intro p hp
      simp only [bw, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · rw [hd 8 (by decide), s3w8, hP0]; rfl
      · rw [hd 16 (by decide), s3w16]; exact l18
      · rw [hd 24 (by decide), s3w24]; rfl
      · rw [hd 48 (by decide), s3w48, hP0]; rfl
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · rw [hd 56 (by decide), s3w56]; rfl
      · rw [hd 64 (by decide), s3w64, hcap0]; rfl
      · rw [hd 72 (by decide), s3w72]; rfl
      · rw [hd 104 (by decide), s3w104]; rfl
  · have hc : gOf m ≠ 0 := by leaf_only hc1 [hn.rdx, hn.lz, hn.gx, hn.sh] [hcz, hcap, h2a, h2b]
    exact Eventually.mono (aCall hp hra h hm1 hpc1 hwf hc) fun _ hx => .inl hx
  · exfalso
    have e : (CmpOp.apply .ult .W64 (capS.eval (E0 m k)) (BitVec.ofNat 64 384307168202282325) ||
      CmpOp.apply .eq .W64 (capS.eval (E0 m k)) (BitVec.ofNat 64 384307168202282325)) = false := hc1.1
    rw [capS_eval hn, ultN, eqN, lt64 (by omega), lt64 (by decide)] at e
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at e
    omega

/-- **`AdditiveNttF64::layers`'s contract**, given its callees'. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (htw : Spec (Labels.label twL) Twiddle.Pre Twiddle.Post)
    (hbf : Spec (Labels.label bfL) NttButterfly.Pre NttButterfly.Post)
    (hfree : Spec (Labels.label "free") FreePre FreePost) : Spec (Host.addrOf k) Pre Post :=
  spec_of hp fun _ h => ⟨entry hp hra h, s72 hp htw h, s133 hp h, s146 hp hbf h, fin hp hfree h⟩

end

end

end X86.Pilot.Lay
