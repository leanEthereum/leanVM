module

public import ProverAsm.Layout.FillJob.Tramp.Env
public import ProverAsm.Runtime.LibcWitness.Heap

/-!
# The fills' trampolines: from the entry to the first task's head

`entry_at`: the entry is at the cut `entry`. `entry_step`: the claim is not empty, so the entry's walk reaches the
first task's head (`c47`), the environment's words loaded into the frame, the memory as at the entry
(`MemOk.init`, `WinOk` with nothing written).

The offsets' own facts (`OffsOk`: the entry's aligned stores 16-aligned, the frame's slots apart) are checked per
trampoline by `decide`.
-/

namespace ProverAsm.Contract.Layout.FillTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Contract.Layout
open ProverAsm.Witness.X64.Tramp (inRange_one)
open ProverAsm.Runtime.LibcWitness (load_of_wordAt)
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

/-- **The offsets' facts**: the entry's aligned stores 16-aligned (RSP is `8` modulo `16` at the entry). -/
structure OffsOk (O : Offs) : Prop where
  al : ∀ o ∈ O.entryAl, (O.fsz + 8) % 16 = o % 16
  alIn : ∀ o ∈ O.entryAl, o < O.fsz
  fsz48 : 56 ≤ O.fsz

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (O : Offs) (x : Ctx) : Nat → BitVec 64 := entryG x.m0 O.fsz (gotLabs ["memcpy"])

end

public section

section
variable [Kraken.Labels] {O : Offs} {x : Ctx}

/-! ## The memory at the entry -/

omit [Kraken.Labels] in
theorem not_newLive_self {σ : RtState} {T : Nat} {lines : Nat → BitVec 64 × Nat} {p : BitVec 64} :
    ¬ NewLive σ σ T lines lines p := by
  rintro ⟨b, hb, hnew, hnl, -⟩
  rcases hnew with h | ⟨i, hi, he⟩
  · exact h hb
  · exact hnl i hi he

/-- **The memory at the entry.** -/
theorem Ok.memOk (hx : Ok O x) : MemOk x x.m0 :=
  ⟨⟨x.σ0, hx.rtAt, hx.tls, hx.heap.1, fun _ h ↦ .inl h, fun _ h _ ↦ h, fun _ h ↦ (not_newLive_self h).elim,
      fun _ hb hb0 ↦ (hb0 hb).elim⟩,
    hx.inv.2.2.2.2.2.2.2.2.1.1, fun _ ↦ rfl,
    fun b hb _ hi ↦ hx.heap.2 b hb _ (inRange_off _ hi), hx.df, fun _ _ _ ↦ rfl,
    fun h b hb ↦ (by rw [h] at hb; cases hb), HoleKept.refl _⟩

omit [Kraken.Labels] in
/-- **The windows at the entry**: nothing written. -/
theorem winOk_init (x : Ctx) : WinOk x x.cl.start 0 0 x.m0.dmem := by
  intro i' _ _ o _
  have h : ¬ x.Wr x.cl.start 0 0 i' o := by
    rintro ⟨h1, h2 | ⟨_, h3 | ⟨_, h4⟩⟩⟩ <;> omega
  simp only [h, ↓reduceIte]

/-! ## The entry's regions -/

end

section
variable [Host] {O : Offs} {x : Ctx}

theorem g0_17 : g0 O x 17 = x.fr O := by
  show entryG _ _ _ 17 = _
  rw [entryG_low (by decide)]; rfl

theorem g0_5 (hx : Ok O x) : g0 O x 5 = x.y.data := by
  show entryG _ _ _ 5 = _
  rw [entryG_low (by decide), ← hx.rdi]; exact fixedG_reg x.m0 O.fsz .rdi

theorem g0_18 : g0 O x 18 = gotAddr "memcpy" := by
  show entryG _ _ _ 18 = _
  unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl

theorem g0_3 : g0 O x 3 = reg x.m0 .rdx := by
  show entryG _ _ _ 3 = _
  rw [entryG_low (j := 3) (by decide)]; exact fixedG_reg x.m0 O.fsz .rdx

theorem g0_4 : g0 O x 4 = reg x.m0 .rsi := by
  show entryG _ _ _ 4 = _
  rw [entryG_low (j := 4) (by decide)]; exact fixedG_reg x.m0 O.fsz .rsi

theorem entry_regions (hx : Ok O x) :
    (entry O).regions (g0 O x) = (x.fr O, O.fsz + 8) :: [(x.y.data, 40), (gotAddr "memcpy", 8)] := by
  simp only [Cut.regions, entry, Cut2.entry, Cut.entry, gotLabs, List.mapIdx_cons, List.mapIdx_nil,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  rw [g0_17, g0_5 hx, show g0 O x (18 + 0) = gotAddr "memcpy" from g0_18]

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hx : Ok O x) {k : Nat} : ((entry O).envAt k (g0 O x) x.m0).WFRo := by
  have hE : ∀ q ∈ [(x.y.data, 40), (gotAddr "memcpy", 8)], RegOk O x q := fun q hq ↦
    hx.envRegs_ok q (by simp only [envRegs, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; tauto)
  have hreg : ((entry O).envAt k (g0 O x) x.m0).regions = _ := entry_regions hx
  have hfr := hx.frame_ok
  have hd := (hE _ List.mem_cons_self)
  have hg := (hE _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨fun r b n h ↦ ?_, fun r b n h i hi ↦ ?_, fun r r' b b' n n' hr hne h h' ↦ ?_⟩
  · rw [hreg] at h
    match r, h with
    | 0, h => simp at h; obtain ⟨rfl, rfl⟩ := h; exact hfr.1
    | 1, h => simp at h; obtain ⟨rfl, rfl⟩ := h; exact hd.2.1
    | 2, h => simp at h; obtain ⟨rfl, rfl⟩ := h; exact hg.2.1
  · rw [hreg] at h
    show (x.m0.dmem.get? _).isSome
    match r, h with
    | 0, h => simp at h; obtain ⟨rfl, rfl⟩ := h; exact (hfr.2 i hi).1
    | 1, h => simp at h; obtain ⟨rfl, rfl⟩ := h; exact (hd.2.2 i hi).1
    | 2, h => simp at h; obtain ⟨rfl, rfl⟩ := h; exact (hg.2.2 i hi).1
  · rw [hreg] at h h'
    have hro : ((entry O).envAt k (g0 O x) x.m0).roRegions = [2] := rfl
    rw [hro] at hr
    have dataJ : ∀ i < 40, x.J (x.y.data + BitVec.ofNat 64 i) := fun i hi ↦
      .inr (.inl ⟨(x.y.data, 40), List.mem_append_left _ (fillEnvRegions_mem.1), inRange_off _ hi⟩)
    have gotNJ : ∀ j < 8, ¬ x.J (gotAddr "memcpy" + BitVec.ofNat 64 j) := fun j hj hJ ↦
      (hx.offRt _ (.inl hJ)).2.1 "memcpy" memcpy_mem j hj (inRange_one.mpr rfl)
    match r, r', h, h' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, h, h' | 0, 2, h, h' =>
      simp at h h'; obtain ⟨rfl, rfl⟩ := h; obtain ⟨rfl, rfl⟩ := h'
      first
      | exact apart_of_bytes (by omega) hd.1 (fun i hi ↦ (hx.frameByte hi).1) fun j hj ↦ (hd.2.2 j hj).2.1
      | exact apart_of_bytes (by omega) hg.1 (fun i hi ↦ (hx.frameByte hi).1) fun j hj ↦ (hg.2.2 j hj).2.1
    | 1, 0, h, h' =>
      simp at h h'; obtain ⟨rfl, rfl⟩ := h; obtain ⟨rfl, rfl⟩ := h'
      exact apart_of_bytes (P := fun p ↦ ¬ scratchRet x.m0 x.S p) hd.1 (by omega) (fun j hj ↦ (hd.2.2 j hj).2.1) fun i hi ↦ not_not.mpr (hx.frameByte hi).1
    | 1, 1, _, _ => exact absurd rfl hne
    | 1, 2, h, h' =>
      simp at h h'; obtain ⟨rfl, rfl⟩ := h; obtain ⟨rfl, rfl⟩ := h'
      exact apart_of_bytes hd.1 hg.1 dataJ gotNJ
    | 2, _, _, _ => exact absurd (by decide) hr

/-! ## The entry -/

omit [Host] in
theorem gotLabs_memcpy : (gotLabs ["memcpy"]) = [("memcpy@GOTPCREL", 8)] := rfl

/-- **The entry is at the cut `entry`.** -/
theorem entry_at {k : Nat} (ho : OffsOk O) (hx : Ok O x) :
    At2 k x.m0 O.fsz (x.Out O) NoH (entry O) (fun _ _ ↦ True) (g0 O x) ⟨x.m0, Host.addrOf k⟩ := by
  have hreg := entry_regions (O := O) hx
  have hE : ∀ q ∈ [(x.y.data, 40), (gotAddr "memcpy", 8)], RegOk O x q := fun q hq ↦
    hx.envRegs_ok q (by simp only [envRegs, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; tauto)
  refine At2.entry2b (fsz := O.fsz) (rest := [(5, 40)]) (labs := gotLabs ["memcpy"])
    (lw := gotWords 1 ["memcpy"]) (ret := 0) (ro := gotRo 1 1)
    (bd := O.entryAl.map fun o ↦ alignFactAt 0 o 16) (entry_wf hx) (fun w hw i hi ↦ ?_) (outer_of_regs hx hreg hE) (fun q hq ↦ ?_) (P := fun _ _ ↦ True) trivial
  · simp only [gotWords, List.mapIdx_cons, List.mapIdx_nil, List.mem_singleton] at hw
    subst hw
    have hb : ((entry O).envAt k (g0 O x) x.m0).base 2 = gotAddr "memcpy" := by
      show (((entry O).regions (g0 O x))[2]?.map (·.1)).getD 0 = _
      rw [hreg]; rfl
    have hi' : i < 8 := hi
    show x.m0.dmem.get? (((entry O).envAt k (g0 O x) x.m0).base 2 + BitVec.ofNat 64 (0 + i)) = _
    rw [hb, Nat.zero_add, WordAt.byte (hx.rtAt.2.2.1 "memcpy" memcpy_mem).1 hi']
    simp only [Sym.eval, Sym.byteOf, Nat.pow_mul, show (2 : Nat) ^ 8 = 256 from rfl]
  · simp only [List.mem_map] at hq
    obtain ⟨o, ho', rfl⟩ := hq
    have hb : ((entry O).envAt k (g0 O x) x.m0).base 0 = x.fr O := by
      show (((entry O).regions (g0 O x))[0]?.map (·.1)).getD 0 = _
      rw [hreg]; rfl
    suffices h : ∀ env : Env, env.base 0 = x.fr O →
        ((Sym.bin .and .W64 (.ptr 0 (o : Int)) (.lit (16 - 1))).eval env).toNat < 1 from h _ hb
    intro env hb
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hb, BitVec.ofInt_natCast]
    have hf := hx.fr_toNat
    have hal := ho.al o ho'
    have ha := hx.align
    have := hx.rsp0_lt; have := hx.big; have h1 : x.S ≤ x.rsp0.toNat := hx.stack.1
    rw [BitVec.toNat_and, show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, toNat_add_ofNat _ _ (by
        have := hx.frame_ok.1; have := ho.alIn o ho'; unfold NoWrap at *; omega)]
    show _ < 1
    omega

/-! ## The first task's head -/

omit [Host] in
theorem shl_lit (a : BitVec 64) (s : Nat) :
    a <<< s = BitVec.ofNat 64 (2 ^ s * a.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

/-- `x << s` as the executor evaluates it, `s < 64`. -/
theorem eval_shl {env : Env} (a : Sym) {s : Nat} (hs : s < 64) :
    (Sym.bin .shl .W64 a (.lit s)).eval env = BitVec.ofNat 64 (2 ^ s * (a.eval env).toNat) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [← shl_lit _ s]
  congr 1
  simp only [shiftCount, shiftMask, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show s < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show s < 2 ^ 8 by omega)]
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : s < 2 ^ 6)]

/-- The ghosts after the edge into the first task. -/
abbrev gE (k : Nat) (O : Offs) (x : Ctx) : Nat → BitVec 64 := gOf σE ((entry O).envAt k (g0 O x) x.m0)

/-- A word of the environment, as the entry's environment loads it. -/
theorem load_env {k : Nat} (hx : Ok O x) {o : Nat} {v : BitVec 64}
    (hw : WordAt x.m0.dmem (x.y.data + BitVec.ofNat 64 o) 8 v.toNat) :
    ((entry O).envAt k (g0 O x) x.m0).load 1 o 8 = v := by
  rw [load_of_wordAt (v := v.toNat), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hb : ((entry O).envAt k (g0 O x) x.m0).base 1 = x.y.data := by
    show (((entry O).regions (g0 O x))[1]?.map (·.1)).getD 0 = _
    rw [entry_regions hx]; rfl
  rw [hb]
  exact hw

/-- **The ghosts at the first task's head.** -/
theorem gE_base {k : Nat} (hx : Ok O x) :
    RegG O x (gE k O x) ∧ TaskG x (gE k O x) ∧ (gE k O x 25).toNat = x.cl.start := by
  have env := hx.inv.1
  obtain ⟨w0, w8, w16, w24, w32, -⟩ := env
  have h0 : WordAt x.m0.dmem (x.y.data + BitVec.ofNat 64 0) 8 x.y.hp.toNat := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact w0
  have e25 : gE k O x 25 = reg x.m0 .rsi := g0_4 (O := O)
  have t25 : (gE k O x 25).toNat = x.cl.start := by rw [e25]; exact hx.rsi
  have hc := hx.claim
  have hstart : x.cl.start < 2 ^ 64 := by rw [← hx.rsi]; exact BitVec.isLt _
  refine ⟨⟨g0_17 (O := O) (x := x), g0_18 (O := O) (x := x), g0_5 hx, load_env hx h0, load_env hx w8, load_env hx w16, load_env hx w24,
    load_env hx w32, ?_⟩, ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩, t25⟩
  · show g0 O x 3 = _
    rw [g0_3 (O := O), ← hx.rdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · show (Sym.bin .shl .W64 (.var 4) (.lit 5)).eval _ = _
    rw [eval_shl _ (by decide)]
    show BitVec.ofNat 64 (32 * (g0 O x 4).toNat) = _
    rfl
  · have h := eval_shl (env := (entry O).envAt k (g0 O x) x.m0) (.var 4) (s := 5) (by decide)
    show Sym.eval _ (.un .neg .W64 (.bin .shl .W64 (.var 4) (.lit 5))) = _
    simp only [Sym.eval, UnOp.apply, BinOp.apply, low_W64, ext_W64] at h ⊢
    rw [h, BitVec.zero_sub]
    rfl
  · have h := eval_shl (env := (entry O).envAt k (g0 O x) x.m0) (.var 4) (s := 8) (by decide)
    show Sym.eval _ (.bin .add .W64 (.lit 63) (.bin .shl .W64 (.var 4) (.lit 8))) = _
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at h ⊢
    rw [h, BitVec.add_comm, ← BitVec.ofNat_add]
    rfl
  · have h := eval_shl (env := (entry O).envAt k (g0 O x) x.m0) (.var 4) (s := 8) (by decide)
    show Sym.eval _ (.un .neg .W64 (.bin .shl .W64 (.var 4) (.lit 8))) = _
    simp only [Sym.eval, UnOp.apply, BinOp.apply, low_W64, ext_W64] at h ⊢
    rw [h, BitVec.zero_sub]
    rfl
  · show (Sym.bin .shl .W64 (.var 4) (.lit 8)).eval _ = _
    rw [eval_shl _ (by decide)]
    rfl

end

end

end ProverAsm.Contract.Layout.FillTramp
