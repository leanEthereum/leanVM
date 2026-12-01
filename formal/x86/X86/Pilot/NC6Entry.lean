module

public import X86.Pilot.NC6Kit

/-!
# `New_call_6`: the entry

`w0` from the entry: an empty range returns at once; otherwise the pushes, the closure's fields in the frame and the
registers, block `s`'s head (`entry`).
-/

namespace X86.Pilot.NC6Model

open X86.Sym X86.Cfg X86.Code.F.New_call_2f8a699f X86.Pilot.NC6Walks

@[expose] public section

/-- The range test: `s < e` fails. -/
theorem rng [Labels] {E : Env} {b : Bool} (h : (SBool.not (.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b) :
    b = true ↔ (E.regs .rdx).toNat ≤ (E.regs .rsi).toNat := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BitVec.ult] at h
  rw [← h]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  omega

section
variable [XHostV] {P : PV}

/-- The entry's environment: the frame (region 0), the closure (1). -/
abbrev EE (m : MachineData) (d : MachineData) : Env :=
  Env.ofMachine d [(B m, 312), (clOf m, 40)] (fun _ => 0) 0

theorem ee_wf {m : MachineData} (hpre : Pre P m) : (EE m m).WF := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre (Kept.refl _)
  have ek := hpre.cl.k
  unfold Apart at ek
  exact Env.wf_of ⟨⟨fm, fn⟩, ⟨hpre.cl.map, hpre.cl.nw⟩, trivial⟩
    (List.pairwise_pair.mpr (show Apart (B m) 312 (clOf m) 40 by unfold Apart; omega))

/-- The frame's words after the entry walk. -/
theorem cf_entry {m : MachineData} (hpre : Pre P m) {S : SState} {st : MachineState}
    (hm : Match (EE m m) S st.data) (hr : S.regions = [312, 40])
    (h96 : loadSym S.mem 0 96 8 = .load 1 16 8) (h104 : loadSym S.mem 0 104 8 = .load 1 8 8)
    (h112 : loadSym S.mem 0 112 8 = .load 1 32 8) (h120 : loadSym S.mem 0 120 8 = .reg .rdx)
    (h136 : loadSym S.mem 0 136 8 = .load 1 24 8)
    (h256 : loadSym S.mem 0 256 8 = .reg .rbx) (h264 : loadSym S.mem 0 264 8 = .reg .r12)
    (h272 : loadSym S.mem 0 272 8 = .reg .r13) (h280 : loadSym S.mem 0 280 8 = .reg .r14)
    (h288 : loadSym S.mem 0 288 8 = .reg .r15) (h296 : loadSym S.mem 0 296 8 = .reg .rbp)
    (hww : writesWithin S [(0, 96, 128), (0, 136, 144), (0, 256, 304)] = true) :
    CallFrame m (B m) (ws m) st.data := by
  have hwf := ee_wf hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre (Kept.refl _)
  have hW : ∀ o, o + 8 ≤ 312 →
      word st.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval (EE m m) :=
    fun o ho => hm.word hwf (r := 0) (sz := 312) (by rw [hr]; rfl) rfl ho
  have ld : ∀ o, o + 8 ≤ 40 → (EE m m).load 1 o 8 = word m.dmem (clOf m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl hpre.cl.map ho
  refine ⟨fun p hp => ?_, hm.df, hm.kept hwf⟩
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hW 96 (by decide), h96]; exact ld 16 (by decide)
  · rw [hW 104 (by decide), h104]; exact ld 8 (by decide)
  · rw [hW 112 (by decide), h112]; exact ld 32 (by decide)
  · rw [hW 120 (by decide), h120]; rfl
  · rw [hW 136 (by decide), h136]; exact ld 24 (by decide)
  · rw [hW 256 (by decide), h256]; rfl
  · rw [hW 264 (by decide), h264]; rfl
  · rw [hW 272 (by decide), h272]; rfl
  · rw [hW 280 (by decide), h280]; rfl
  · rw [hW 288 (by decide), h288]; rfl
  · rw [hW 296 (by decide), h296]; rfl
  · have hf := (hm.sameOutside_within hwf hww)
    refine (hf.word fun i hi ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_).trans
      (show word m.dmem (B m + BitVec.ofNat 64 304) = word m.dmem (rspOf m) by rw [b304])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    unfold NoWrap at fn
    have e : (B m + BitVec.ofNat 64 304 + BitVec.ofNat 64 i).toNat = (B m).toNat + (304 + i) := by
      rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)]
    rcases hp with rfl | rfl | rfl <;>
    · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      omega

/-- **The entry**: the return for an empty range, else block `s`'s head. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre P m) :
    Eventually (stepX) (fun st => H51 k P m (sOf m) st ∨ Ret P m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre (Kept.refl _)
  have hwf := ee_wf hpre
  have h0 : Match (EE m m) (init [312, 40] [(.rsp, .ptr 0 304)]) m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 304).trans (b304 m)).symm, trivial⟩ trivial trivial trivial
  have hm : Match (EE m m) S0 m :=
    h0.withAlias (by
        rw [Env.base_eq (b := clOf m) (n := 40) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
        rfl)
  have ld : ∀ o, o + 8 ≤ 40 → (EE m m).load 1 o 8 = word m.dmem (clOf m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl hpre.cl.map ho
  ok_split w0_ok with s0cs s0k s0sp m256 m264 m272 m280 m288 m296 s0ww s0r k1 r1ax r1bx r1bp r1sp r1r12 r1r13 r1r14
    r1r15 n96 n104 n112 n120 n136 n256 n264 n272 n280 n288 n296 s1ww s1r
  refine walk_then hp w0 hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hle : eOf m ≤ sOf m := (rng hc.1).mp rfl
    have hk := hm'.kept hwf
    have hfr := stackW hpre hm' hwf s0ww rfl (by decide)
    refine ⟨exit_ret (r := 0) (o := 304) rfl fm (by decide) (by rw [b304]) hpc', exit_rsp hm' rfl s0sp (b312 m),
      ⟨fun b h1 h2 => absurd h2 (by omega), fun i h1 h2 => absurd h2 (by have := lo_mono m hle; omega),
        hfr.mono fun _ h => .inl h, hm'.calleeSaved s0cs, hk, hm'.df⟩⟩
  · have hlt : sOf m < eOf m := Nat.lt_of_not_le fun h => absurd ((rng hc.1).mpr h) (by decide)
    simp only [Stop.Ok] at hpc'
    have hfr := stackW hpre hm' hwf s1ww rfl (by decide)
    refine ⟨hpc', Nat.le_refl _, hlt, ⟨cf_entry hpre hm' s1r n96 n104 n112 n120 n136 n256 n264 n272 n280 n288 n296
      s1ww, ⟨fun b h1 h2 => absurd h2 (by omega), fun i h1 h2 => absurd h2 (by omega)⟩,
      hfr.mono fun _ h => .inl h, (hm'.regs .rsp _ r1sp).trans (eval_ptr rfl 8)⟩,
      ⟨(hm'.regs .r12 _ r1r12).trans (eval_ptr rfl 56), (hm'.regs .r13 _ r1r13).trans (ld 8 (by decide)),
        (hm'.regs .rbp _ r1bp).trans (ld 16 (by decide)),
        (hm'.regs .r14 _ r1r14).trans (by
          show m.regs.get64 .rsi = BitVec.ofNat 64 (m.regs.get64 .rsi).toNat
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]), hm'.regs .rbx _ r1bx,
        (hm'.regs .r15 _ r1r15).trans (ld 32 (by decide))⟩⟩

end

end

end X86.Pilot.NC6Model
