module

public import X86.Pilot.FvPGOpKit

/-!
# `leanvm_fv_prove`'s guest: the dispatch's environment

`E3`: region 0 the stack from 16 below the frame, regions 1 and 2 `.LJTI79_0` and the enum bytes (`E3_wf`). Its
matches: `mSB` (nothing known), `mSD` (the tag and its table entry), `mSV` (and the enum's index and byte). Loads of
the record's words (`ld3`, `ofBytes8`); the conditions' and fields' values (`cmpN`, `bigS_eval`, `alZS_eval`,
`merge8`, `flagS_eval`).
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn X86.Pilot.FvPOut X86.Pilot.FvPGOpWalks
open X86.Pilot.FvPGuest

@[expose] public section

/-! ## Values -/

theorem cmpN {w : Width} (hw : 32 ≤ w.bits) {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    CmpOp.apply .eq w (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x = y) ∧
      CmpOp.apply .ult w (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) := by
  have h32 : 2 ^ 32 ≤ 2 ^ w.bits := Nat.pow_le_pow_right (by decide) hw
  have hw64 : w.bits ≤ 64 := by cases w <;> decide
  have h64 : 2 ^ w.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hw64
  have ex : (low w (BitVec.ofNat 64 x)).toNat = x := by
    rw [toNat_low, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have ey : (low w (BitVec.ofNat 64 y)).toNat = y := by
    rw [toNat_low, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  constructor
  · show (low w (BitVec.ofNat 64 x) == low w (BitVec.ofNat 64 y)) = _
    by_cases h : x = y
    · subst h; simp
    · rw [decide_eq_false h, beq_eq_false_iff_ne]
      intro e
      exact h (by rw [← ex, ← ey, e])
  · show (low w (BitVec.ofNat 64 x)).ult (low w (BitVec.ofNat 64 y)) = _
    rw [BitVec.ult, ex, ey]

/-- `bigS`: the `u32` above `k`. -/
theorem bigS_eval [Labels] {env : Sym.Env} {w : Width} (hw : 32 ≤ w.bits) {o k x : Nat}
    (h : env.load 0 o 4 = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) (hk : k < 2 ^ 32) :
    (bigS w o k).eval env = decide (k < x) := by
  obtain ⟨e1, e2⟩ := cmpN hw hx hk
  show (!(CmpOp.apply .ult w (env.load 0 o 4) (BitVec.ofNat 64 k)) &&
    !(CmpOp.apply .eq w (env.load 0 o 4) (BitVec.ofNat 64 k))) = _
  rw [h, e1, e2]
  by_cases h1 : x < k <;> by_cases h2 : x = k <;> simp [h1, h2] <;> omega

theorem alZS_eval [Labels] (env : Sym.Env) : alZS.eval env = (low .W8 (env.regs .rax) == 0) := alZ env

/-- A byte merged into a register's low byte. -/
theorem merge8 (x y : BitVec 64) : (x.replaceLow (low .W8 y)).toNat % 256 = y.toNat % 256 := by
  have h := congrArg UInt8.toNat (byteOf_merge_lo x y .W8 (t := 0) (by decide))
  simpa [byteOf, UInt8.toNat_ofNat'] using h

theorem flagS_eval [Labels] {env : Sym.Env} {r : Reg64} {o x : Nat} (h : env.load 0 o 4 = BitVec.ofNat 64 x)
    (hx : x < 2 ^ 32) : ((flagS r o).eval env).toNat % 256 = if x = 1 then 1 else 0 := by
  show (BinOp.apply .merge .W8 (env.regs r)
    (if CmpOp.apply .eq .W32 (env.load 0 o 4) (BitVec.ofNat 64 1) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)).toNat
      % 256 = _
  rw [h, (cmpN (w := .W32) (by decide) hx (by decide)).1]
  show ((env.regs r).replaceLow (low .W8 _)).toNat % 256 = _
  rw [merge8]
  by_cases h1 : x = 1 <;> simp [h1]

/-- Eight bytes as two `u32`s. -/
theorem ofBytes8 (f : Nat → UInt8) : Nat.ofBytes ((List.range 8).map f) =
    Nat.ofBytes ((List.range 4).map f) + 2 ^ 32 * Nat.ofBytes ((List.range 4).map fun t => f (4 + t)) := by
  show Nat.ofBytes [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7] =
    Nat.ofBytes [f 0, f 1, f 2, f 3] + 2 ^ 32 * Nat.ofBytes [f 4, f 5, f 6, f 7]
  simp only [Nat.ofBytes, List.foldr]
  omega

/-- A known-bytes fact from a load's value. -/
theorem kb_of_load {env : Sym.Env} {r off n : Nat} {x : BitVec 64} (hn : n ≤ 8)
    (hmap : ∀ i < n, (env.mem0.get? (env.base r + BitVec.ofNat 64 (off + i))).isSome) (hx : env.load r off n = x) :
    ∀ i < n, env.mem0.get? (env.base r + BitVec.ofNat 64 (off + i)) = some (byteOf x i) := by
  intro i hi
  rw [← hx, byteOf_load hi hn]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap i hi)
  rw [hy]
  rfl

section
variable [XHostV] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

/-- The dispatch's environment. -/
def E3 (m d : MachineData) (ret : BitVec 64) : Sym.Env :=
  Sym.Env.ofMachine d [(G m - 16#64, 19680), (jt0T, 48), (anonT, 3)] (fun _ => 0) ret

omit [AllocModel] in
omit [AllocModel] in
theorem anon_data {d : MachineData} (h : ImageLoaded d) : Mapped d.dmem anonT 3 := fun i hi => by
  rw [anon_img h i hi]; rfl

omit [AllocModel] in
theorem E3_base (m d : MachineData) (ret : BitVec 64) (o : Nat) :
    (Sym.ptr 0 o).eval (E3 m d ret) = G m - 16#64 + BitVec.ofNat 64 o := eval_ptr rfl o

omit [AllocModel] in
theorem mSB {st : MachineState} (hsp : rspOf st.data = G m) (ret : BitVec 64) :
    Match (E3 m st.data ret) SB st.data :=
  match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hsp.trans ((BitVec.sub_add_cancel _ _).symm.trans
    (E3_base m st.data ret 16).symm), trivial⟩ ⟨rfl, rfl, trivial⟩ trivial trivial

omit [AllocModel] in
/-- A load of region 0 at frame bytes the reader knows. -/
theorem ld3 {d : MachineData} {ret : BitVec 64} {o n : Nat} {f : Nat → UInt8}
    (h : ∀ i < n, d.dmem.get? (fa m (o + i)) = some (f i)) :
    (E3 m d ret).load 0 (o + 16) n = BitVec.ofNat 64 (Nat.ofBytes ((List.range n).map f)) := by
  unfold Env.load
  rw [List.map_congr_left fun i hi => by
    show (d.dmem.get? (G m - 16#64 + BitVec.ofNat 64 (o + 16 + i))).getD 0 = f i
    rw [show o + 16 + i = o + i + 16 by omega, fa_ptr, h i (List.mem_range.mp hi)]; rfl,
    ofBytes_natCast, BitVec.ofInt_natCast]

/-- Frame bytes of region 0 mapped. -/
theorem fr_map (hpre : Pre K Kn M m) {d : MachineData} (hk : Kept m.dmem d.dmem) (ret : BitVec 64) {off n : Nat}
    (h : off + n ≤ 19680) :
    ∀ i < n, ((E3 m d ret).mem0.get? ((E3 m d ret).base 0 + BitVec.ofNat 64 (off + i))).isSome :=
  fun i hi => (reg0 hpre hk).1 (off + i) (by omega)

/-- **The enum's index known** (`v < 3`): its bytes and the enum's byte. -/
theorem mSV (hpre : Pre K Kn M m) {st : MachineState} (hk : Kept m.dmem st.data.dmem) (himg : ImageLoaded st.data)
    {ret : BitVec 64} {t v : Nat} (hm : Match (E3 m st.data ret) (SD t) st.data) (hv : v < 3)
    (hx : (E3 m st.data ret).load 0 (vOff t) 4 = BitVec.ofNat 64 v) : Match (E3 m st.data ret) (SV t v) st.data := by
  have ho : vOff t + 4 ≤ 19680 := by unfold vOff; split <;> omega
  have h1 : Match (E3 m st.data ret) ((SD t).withKnownBytes 0 (vOff t) 4 (.lit v)) st.data :=
    hm.withKnownBytes (v := .lit v) (kb_of_load (by decide) (fr_map hpre hk ret ho) hx)
  refine h1.withKnownBytes fun i hi => ?_
  have hi0 : i = 0 := by omega
  subst hi0
  show st.data.dmem.get? ((E3 m st.data ret).base 2 + BitVec.ofNat 64 (v + 0)) = _
  rw [Nat.add_zero, Env.base_eq (b := anonT) (n := 3) rfl, anon_img himg v (by simpa using hv)]
  rcases v with _ | _ | _ | v
  · simp [Sym.eval, byteOf]
  · simp [Sym.eval, byteOf]
  · simp [Sym.eval, byteOf]
  · omega

end

end

end X86.Pilot.FvPG
