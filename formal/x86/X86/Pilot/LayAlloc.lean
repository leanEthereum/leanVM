module

public import X86.Pilot.LayS72

/-!
# `AdditiveNttF64::layers`: `pairs`' allocation

`g = log2(n)` from `lzcnt`, the capacity `g << g` and `24 (g << g)` bytes, decided over `g < 32` (`lz_fin`, ...).
`aCall`: from the call leaf of the entry's walk, `__rust_alloc(24 g 2^g, 8)` (nonnull), then layer 0's head.
-/

namespace X86.Pilot.Lay

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Code.F.Layers_5895b2a7

@[expose] public section

def raL : Label := X86.Code.F.Rustc_rust_alloc_f38707ec.sym

theorem lz_fin : ∀ g : Fin 32,
    UnOp.apply .lzcnt .W64 (BitVec.ofNat 64 (2 ^ g.val)) = BitVec.ofNat 64 (63 - g.val) := by decide +kernel

theorem gx_fin : ∀ g : Fin 32,
    BinOp.apply .xor .W64 (BitVec.ofNat 64 (63 - g.val)) (BitVec.ofNat 64 63) = BitVec.ofNat 64 g.val := by
  decide +kernel

theorem sh_fin : ∀ g : Fin 32,
    BinOp.apply .shl .W64 (BitVec.ofNat 64 g.val) (BitVec.ofNat 64 g.val) = BitVec.ofNat 64 (g.val * 2 ^ g.val) := by
  decide +kernel

theorem c63_fin : ∀ g : Fin 32,
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 (63 - g.val)) (BitVec.ofNat 64 63) = decide (g.val = 0) := by decide +kernel

theorem rc_fin : ∀ g : Fin 32, BinOp.apply .shr .W64 (BitVec.ofNat 64 9223372036854775808)
    (BitVec.ofNat 64 (63 - g.val)) = BitVec.ofNat 64 (2 ^ g.val) := by decide +kernel

theorem avoid4 {a b c d : BitVec 64} {r sz : Nat} {lim : List (Nat × Nat × Nat)}
    (h : wordsAvoid [(16, (0 : BitVec 64)), (24, 0), (56, 0), (104, 0)] r sz lim = true) :
    wordsAvoid [(16, a), (24, b), (56, c), (104, d)] r sz lim = true := h

section
variable [AllocModel] [XHostV]

/-- The entry's environment: the frame, `runs[0]`. -/
abbrev E0 (m : MachineData) (k : Nat) : Env :=
  Env.ofMachine m [(B m, 168), (rsOf m, 16)] (fun _ => 0) (Host.addrOf (k + 32)).toBitVec

/-- The entry's numbers. -/
structure Nums (m : MachineData) : Prop where
  rdx : m.regs.get64 .rdx = BitVec.ofNat 64 (2 ^ gOf m)
  lz : UnOp.apply .lzcnt .W64 (BitVec.ofNat 64 (2 ^ gOf m)) = BitVec.ofNat 64 (63 - gOf m)
  gx : BinOp.apply .xor .W64 (BitVec.ofNat 64 (63 - gOf m)) (BitVec.ofNat 64 63) = BitVec.ofNat 64 (gOf m)
  sh : BinOp.apply .shl .W64 (BitVec.ofNat 64 (gOf m)) (BitVec.ofNat 64 (gOf m)) = BitVec.ofNat 64 (capOf m)
  c63 : CmpOp.apply .eq .W32 (BitVec.ofNat 64 (63 - gOf m)) (BitVec.ofNat 64 63) = decide (gOf m = 0)
  rc : BinOp.apply .shr .W64 (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 (63 - gOf m)) =
    BitVec.ofNat 64 (2 ^ gOf m)

theorem Pre.nums {m : MachineData} (h : Pre m) : Nums m := by
  have hg := h.g32
  refine ⟨?_, lz_fin ⟨gOf m, hg⟩, gx_fin ⟨gOf m, hg⟩, sh_fin ⟨gOf m, hg⟩, c63_fin ⟨gOf m, hg⟩, rc_fin ⟨gOf m, hg⟩⟩
  rw [← h.pw]
  exact (ofNat_toNat' _).symm

omit [AllocModel] in
theorem capS_eval {m : MachineData} {k : Nat} (hn : Nums m) : capS.eval (E0 m k) = BitVec.ofNat 64 (capOf m) := by
  simp only [capS, gS, lzS, Sym.eval, Env.ofMachine_regs, hn.rdx, hn.lz, hn.gx, hn.sh]

omit [AllocModel] in
theorem c24S_eval {m : MachineData} {k : Nat} (hn : Nums m) :
    c24S.eval (E0 m k) = BitVec.ofNat 64 (24 * capOf m) := by
  simp only [c24S, Sym.eval]
  rw [capS_eval hn, mulN, mulN, addN]
  congr 1
  omega

/-- **`pairs`' allocation**: from the call leaf of the entry's walk to layer 0's head. -/
theorem aCall {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (h : Pre m)
    {st1 : MachineState} (hm1 : Match (E0 m k) w0.S4 st1.data) (hpc1 : Stop.Ok (E0 m k) k st1 (.call raL 32))
    (hwf : (E0 m k).WF) (hg : gOf m ≠ 0) : Eventually (stepX) (fun st => ∃ pb, At55 k m pb 0 st) st1 := by
  have hn := h.nums
  have hg32 := h.g32
  have hcap := cap_lt hg32
  have hcz : 1 ≤ capOf m := by
    unfold capOf
    have := Nat.one_le_two_pow (n := gOf m)
    exact Nat.le_trans (by omega) (Nat.mul_le_mul (Nat.one_le_iff_ne_zero.mpr hg) this)
  have g := h.geo
  have gb := g.b
  have gl := g.lo
  have gt := g.top
  have hst := h.stk
  have hWR := hst.nat.1
  obtain ⟨fM, fN, fG, fR, -, -⟩ := h.frame
  ok_split w0_ok with a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 s4sp s4ws s4rg
    s4di s4si s4bx s4r13 s4r14 s4r15 s4w16 s4w24 s4w56 s4w104 s4ww
  have hk1 := hm1.kept hwf
  have hf1 := walk_fr h hm1 hwf s4ww (lo := 0) (hi := 160) (by decide) (by decide) (by decide)
  rw [add_ofNat_zero] at hf1
  have hsp1 : rspOf st1.data = R 160 m := (reg_of hm1 s4sp).trans ((eval_ptr rfl 0).trans (add_ofNat_zero _))
  have hcf1 : CallFrame m (B m) (ws m) st1.data := ⟨ws_entry h hm1 hwf s4ws s4rg, hm1.df, hk1⟩
  have hdi : (reg st1.data .rdi).toNat = 24 * capOf m := by
    rw [show reg st1.data .rdi = _ from reg_of hm1 s4di, c24S_eval hn, lt64 (by omega)]
  have hsi : (reg st1.data .rsi).toNat = 8 := by rw [show reg st1.data .rsi = _ from reg_of hm1 s4si]; rfl
  have hpre1 := rustAllocPre hst hsp1 hk1 hm1.df (by unfold RustAlloc.alignOf; rw [hsi]; rfl)
  refine call_leaf (env := E0 m k) (k := k) (i := 32) hpc1 hra hpre1 fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hp0, hF, -, hadd, hfr, hfr1, hsv⟩ := afterRustAlloc hst hsp1 hk1 hf1 hq
  rw [hdi] at hF hadd hfr hfr1
  have notX2 : ∀ o, o + 8 ≤ 168 → ∀ j < 8, ¬(InRange (reg st2.data .rax) (24 * capOf m) (B m + BitVec.ofNat 64 o +
      BitVec.ofNat 64 j) ∨ InRange base size (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange (WR 160 m) (stack + 32) (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := fun o ho j hj hx => by
    have fN' := fN
    unfold NoWrap at fN'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact fresh_out' hF (fM _ (by omega)) hx
    · exact not_inRange_of_apart fG fN base_nw (by omega) hx
    · rw [inRange_iff (hst.wNw.mono (by omega)), toNat_add_ofNat _ _ (by omega_only [gb, gl, gt, ho, hj]), gb,
        hWR] at hx
      omega_only [hx, gb, gl, ho]
  have hcf2 : CallFrame m (B m) (ws m) st2.data := hcf1.call hsv hfr1 fun pr hpr j hj =>
    notX2 pr.1 (by have := ws_off hpr; omega) j hj
  have kw : ∀ o, o + 8 ≤ 168 → word st2.data.dmem (B m + BitVec.ofNat 64 o) =
      word st1.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho => hfr1.word fun j hj => notX2 o ho j hj
  have hd1 : ∀ o, o + 8 ≤ 168 → word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym w0.S4.mem 0 o 8).eval
      (E0 m k) := fun o ho => hm1.word hwf (r := 0) (sz := 168) (o := o) (by
        cases hS : w0.S4.regions with
        | nil => rw [hS] at s4rg; simp at s4rg
        | cons a l => rw [hS] at s4rg; simpa using s4rg) rfl ho
  have hsp2' : rspOf st2.data = B m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1]; rfl)
  have hreg2 : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q := fun q hq => hsv.1 q hq
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have rsp2 : st2.data.regs.get64 .rsp = B m + BitVec.ofNat 64 8 := hsp2'
  have r14 : st2.data.regs.get64 .r14 = rsOf m := (hreg2 .r14 rfl).trans (reg_of hm1 s4r14)
  have rbx : st2.data.regs.get64 .rbx = BitVec.ofNat 64 (63 - gOf m) := (hreg2 .rbx rfl).trans
    ((reg_of hm1 s4bx).trans (by simp only [lzS, Sym.eval, Env.ofMachine_regs, hn.rdx, hn.lz]))
  have r13 : st2.data.regs.get64 .r13 = BitVec.ofNat 64 (gOf m) := (hreg2 .r13 rfl).trans
    ((reg_of hm1 s4r13).trans (by simp only [gS, lzS, Sym.eval, Env.ofMachine_regs, hn.rdx, hn.lz, hn.gx]))
  have r15 : st2.data.regs.get64 .r15 = BitVec.ofNat 64 (capOf m) := (hreg2 .r15 rfl).trans
    ((reg_of hm1 s4r15).trans (capS_eval hn))
  have rsN := h.rsNw
  have aFR := fR
  unfold NoWrap at rsN
  unfold Apart at aFR
  have hn1 : 1 ≤ nOf m := by rw [h.pw]; exact Nat.one_le_two_pow
  let EB := Env.ofMachine st2.data [(B m, 168), (rsOf m, 16)] (fun _ => 0) 0
  have hwfB : EB.WF := by
    env_with [⟨fM.of_kept hk2, fN⟩, ⟨(h.rsMap.mono (by omega)).of_kept hk2, h.rsNw.mono (by omega)⟩] [aFR, hn1]
      using [EB]
  have hmB : Match EB S32 st2.data := by match_with using [S32] [rsp2, r14] []
  ok_split w32_ok with t1sp t1kp t1cx t1dx t1bp t1r12 t1w88 t1w96 t1w8 t1w80 t1w72 t1w64 t1ww t1rg
  simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at t1kp
  obtain ⟨k13, k14, k15⟩ := t1kp
  refine walk_then hp w32 hwfB ?_ hpc2 hmB ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  refine ⟨fun st3 hl3 => ?_, fun st3 hl3 => ?_, fun st3 hl3 => ?_, fun st3 hl3 => ?_⟩ <;>
    obtain ⟨hm3, hc3, hpc3⟩ := hl3
  · exfalso
    have e : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st2.data.regs.get64 .rax) (st2.data.regs.get64 .rax))
      (BitVec.ofNat 64 0) = true := hc3.1
    rw [andZ] at e
    simp only [CmpOp.apply, low_W64, beq_iff_eq] at e
    exact hp0 e
  rotate_left
  · exfalso
    have e : (!CmpOp.apply .eq .W32 (st2.data.regs.get64 .rbx) (BitVec.ofNat 64 63)) = false := hc3.2.1
    rw [rbx, hn.c63] at e
    simp only [Bool.not_eq_false', decide_eq_true_eq] at e
    exact hg e
  · exfalso
    have e : (!CmpOp.apply .eq .W32 (st2.data.regs.get64 .rbx) (BitVec.ofNat 64 63)) = false := hc3.2.1
    rw [rbx, hn.c63] at e
    simp only [Bool.not_eq_false', decide_eq_true_eq] at e
    exact hg e
  have hk3 := hm3.kept hwfB
  have hfw := walk_fr h hm3 hwfB (lim := [(0, 8, 16), (0, 64, 104)]) t1ww (lo := 8) (hi := 104) (by decide)
    (by decide) (by decide)
  have hX3 : ∀ q, InRange (B m + BitVec.ofNat 64 8) (104 - 8) q → InRange (W m) (stack + 192) q :=
    fun q hq => inW h (by decide) (by decide) hq
  have hd3 : ∀ o, o + 8 ≤ 168 → word st3.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym w32.S1.mem 0 o 8).eval EB :=
    fun o ho => hm3.word hwfB (r := 0) (sz := 168) (o := o) (by rw [t1rg]; rfl) rfl ho
  have hW4 : WordsAt st3.data.dmem (B m) [(16, idxOf m), (24, reg m .rcx), (56, reg m .rdx), (104, selfOf m)] :=
    WordsAt.walk (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact (kw 16 (by decide)).trans ((hd1 16 (by decide)).trans (by rw [s4w16]; rfl))
      · exact (kw 24 (by decide)).trans ((hd1 24 (by decide)).trans (by rw [s4w24]; rfl))
      · exact (kw 56 (by decide)).trans ((hd1 56 (by decide)).trans (by rw [s4w56]; rfl))
      · exact (kw 104 (by decide)).trans ((hd1 104 (by decide)).trans (by rw [s4w104]; rfl)))
      hm3 hwfB t1ww (r := 0) (sz := 168) rfl (avoid4 (by decide)) fun q hq hne => absurd (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> rfl) hne
  have hfr3 : SameOutside m.dmem st3.data.dmem (Fr m) := (hfr.trans hfw).mono fun q hq => by
    rcases hq with (hq | hq | hq) | hq
    · exact .inr (.inr (fresh_none' hF hq))
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inl (hX3 q hq))
  have hlv3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_W h hfw hX3
  refine .done _ ⟨reg st2.data .rax, hpc3, Nat.pos_of_ne_zero hg, (reg_of hm3 t1sp).trans (eval_ptr rfl 8),
    reg_of hm3 t1bp, (reg_of hm3 t1cx).trans (by
      show BinOp.apply .shr .W64 (BitVec.ofNat 64 9223372036854775808) (st2.data.regs.get64 .rbx) = _
      rw [rbx, hn.rc]), (reg_of hm3 k13).trans r13, reg_of hm3 t1r12, (reg_of hm3 k14).trans r14,
    (reg_of hm3 t1dx).trans ((load_eq (r := 0) rfl (hwfB.mapped 0 _ _ rfl) (by decide)).trans
      ((kw 56 (by decide)).trans ((hd1 56 (by decide)).trans (by rw [s4w56]; rfl)))), ?_, hfr3,
    ⟨⟨fun h' => absurd h' hg, fun _ => ⟨hp0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk3, hF.2.2.2⟩,
      by rw [hlv3]; exact hadd.1, fun q hq => (hlv3 q).trans (hadd.2 q hq)⟩⟩,
      hfr3.mono fun _ h => .inr h,
      hcf2.walk hm3 hwfB t1ww (r := 0) (sz := 168) rfl (avoid_ws m (by decide)) fun q hq hne => absurd (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> rfl) hne, ?_⟩,
    fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  · intro p hp
    simp only [pw, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hd3 8 (by decide), t1w8]; rfl
    · exact hW4 (16, _) (.head _)
    · exact hW4 (24, _) (.tail _ (.head _))
    · rw [hd3 80 (by decide), t1w80]; rfl
    · rw [hd3 88 (by decide), t1w88]
      show BinOp.apply .shr .W64 (BitVec.ofNat 64 9223372036854775808) (st2.data.regs.get64 .rbx) = _
      rw [rbx, hn.rc]
    · rw [hd3 96 (by decide), t1w96]
      exact r13
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hW4 (56, _) (.tail _ (.tail _ (.head _)))
    · rw [hd3 64 (by decide), t1w64]
      exact r15
    · rw [hd3 72 (by decide), t1w72]
      rfl
    · exact hW4 (104, _) (.tail _ (.tail _ (.tail _ (.head _))))

end

end

end X86.Pilot.Lay
