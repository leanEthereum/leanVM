module

public import X86.Pilot.DigHMem
public import X86.Code.F.Field_g_pow_4c6df8db
public meta import X86.Code.F.Hints_digit_hints_05ea7afd
public meta import X86.Sym

/-!
# `hints::digit_hints`: a group's digits and `g_pow`

`DPt`: what every point of a group keeps (the elements so far, the remaining length, the frame). From the groups'
head (`OH`), the group's length and end (`outer`), then each digit (`inner`, `IH`): `index * 4 + digit`; after the
group's first digit, `g_pow(index)` (`P32`).
-/

namespace X86.Pilot.DigH

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.DigHWalks X86.Code.F.Hints_digit_hints_05ea7afd

@[expose] public section

def gpL : Label := X86.Code.F.Field_g_pow_4c6df8db.sym

theorem zext8 : ∀ b < 2 ^ 8, UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 b) = BitVec.ofNat 64 b := by
  decide +kernel

theorem load1 (E : Env) (r off : Nat) :
    E.load r off 1 = BitVec.ofNat 64 ((E.mem0.get? (E.base r + BitVec.ofNat 64 off)).getD 0).toNat := by
  show BitVec.ofInt 64 (Int.ofBytes [(E.mem0.get? (E.base r + BitVec.ofNat 64 (off + 0))).getD 0]) = _
  rw [ofBytes_natCast, BitVec.ofInt_natCast, Nat.add_zero]
  show BitVec.ofNat 64 (Nat.ofBytes [] * 256 + _) = _
  rw [show Nat.ofBytes [] = 0 from rfl, Nat.zero_mul, Nat.zero_add]

theorem ofNat_mod (x : Nat) : BitVec.ofNat 64 (x % 2 ^ 64) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- A digit's step as the binary computes it. -/
theorem dig_step (b a : Nat) (hb : b < 2 ^ 8) :
    BinOp.apply .add .W64 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 b))
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 4)) = BitVec.ofNat 64 ((b + a * 4) % 2 ^ 64) := by
  rw [zext8 b hb, ofNat_mod]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]

/-- `min(len, size)` as the binary picks it. -/
theorem gl_eval [Labels] (E : Env) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h1 : E.regs .r15 = BitVec.ofNat 64 a)
    (h2 : E.load 0 40 8 = BitVec.ofNat 64 b) : glS.eval E = BitVec.ofNat 64 (min b a) := by
  show (if CmpOp.apply .ult .W64 (E.regs .r15) (E.load 0 40 8) = true then E.regs .r15 else E.load 0 40 8) = _
  rw [h1, h2, ultN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases h : a < b
  · simp only [h, decide_true, ite_true]
    rw [Nat.min_eq_right (by omega)]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    rw [Nat.min_eq_left (by omega)]

variable [AllocModel] [XHostV]

/-- **What every point of group `g` keeps**. -/
structure DPt (m : MachineData) (g : Nat) (st : MachineState) : Prop where
  lt : g < nG m
  rbx : reg st.data .rbx = BitVec.ofNat 64 g
  r12 : reg st.data .r12 = ptrAt st.data.dmem (hv m)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (lenOf m - g * szOf m)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  mem : DigM m g st.data.dmem

/-- The groups' head. -/
structure OH (k : Nat) (m : MachineData) (g : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 18)
  pt : DPt m g st
  r13 : reg st.data .r13 = gs m g

/-- The digits' head, `j` digits of group `g` read. -/
structure IH (k : Nat) (m : MachineData) (g j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 26)
  pt : DPt m g st
  lt : j < gl m g
  rax : reg st.data .rax = gs m g
  rcx : reg st.data .rcx = BitVec.ofNat 64 (gl m g - j)
  rdi : reg st.data .rdi = BitVec.ofNat 64 (digN m.dmem (gs m g) (gl m g) j)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (gl m g)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (gl m g) + gs m g

/-- Back from `g_pow`: the group's element in RAX. -/
structure P32 (k : Nat) (m : MachineData) (g : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 32)
  pt : DPt m g st
  rax : reg st.data .rax = gpE m.dmem (BitVec.ofNat 64 (idx m g))
  r14 : reg st.data .r14 = BitVec.ofNat 64 (gl m g)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (gl m g) + gs m g

/-- The frame's environment. -/
abbrev E1 (m d : MachineData) (ret : BitVec 64) : Env := Env.ofMachine d [(B m, 104)] (fun _ => 0) ret

theorem E1_ok {m : MachineData} (hpre : Pre m) {g : Nat} {st : MachineState} (h : DPt m g st) (ret : BitVec 64) :
    (E1 m st.data ret).WF ∧ Match (E1 m st.data ret) SL st.data := by
  obtain ⟨hBm, hBn⟩ := B_ok hpre h.mem.kept
  exact ⟨Env.wf_of ⟨⟨hBm, hBn⟩, trivial⟩ (List.pairwise_singleton _ _),
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial⟩

theorem gl_pos {m : MachineData} (hpre : Pre m) {g : Nat} (hg : g < nG m) : 1 ≤ gl m g := by
  have := (ng_iff hpre.s1 g).mp hg
  have := hpre.s1
  unfold gl
  omega

omit [AllocModel] [XHostV] in
theorem gl_le {m : MachineData} (g : Nat) : g * szOf m + gl m g ≤ lenOf m ∨ lenOf m ≤ g * szOf m := by
  unfold gl
  omega

omit [AllocModel] [XHostV] in
theorem len_lt (m : MachineData) : lenOf m < 2 ^ 64 := (reg m .rdx).isLt
omit [AllocModel] [XHostV] in
theorem sz_lt (m : MachineData) : szOf m < 2 ^ 64 := (reg m .rcx).isLt

/-- **A group's length and end**: the digits' head. -/
theorem outer {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g : Nat} {st : MachineState}
    (hO : OH k m g st) : Eventually stepX (IH k m g 0) st := by
  have hP := hO.pt
  obtain ⟨hwf, hm⟩ := E1_ok hpre hP 0
  obtain ⟨hBm, hBn⟩ := B_ok hpre hP.mem.kept
  ok_split wO_ok with sks sax scx sdi ssp s13 s14 smem
  have hsz : (E1 m st.data 0).load 0 40 8 = BitVec.ofNat 64 (szOf m) := by
    rw [load_eq (r := 0) rfl hBm (by decide), hP.words (40, reg m .rcx) (by simp [ws])]
    unfold szOf
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hgl : glS.eval (E1 m st.data 0) = BitVec.ofNat 64 (gl m g) :=
    gl_eval _ (by have := len_lt m; omega) (sz_lt m) hP.r15 hsz
  refine walk_then hp wO hwf (by walk_ret) hO.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf smem
  have h12 : reg st'.data .r12 = ptrAt st'.data.dmem (hv m) := by
    rw [hd]; exact (reg_all hm' sks (by simp)).trans hP.r12
  refine ⟨hpc', ⟨hP.lt, (reg_all hm' sks (by simp)).trans hP.rbx, h12,
    (reg_all hm' sks (by simp)).trans hP.r15, (reg_of hm' ssp).trans (eval_ptr rfl 8),
    by rw [hd]; exact hP.words, hm'.df.trans hP.df, by rw [hd]; exact hP.mem⟩, gl_pos hpre hP.lt,
    (reg_of hm' sax).trans hO.r13, by rw [Nat.sub_zero]; exact (reg_of hm' scx).trans hgl, reg_of hm' sdi,
    (reg_of hm' s14).trans hgl, ?_⟩
  rw [show reg st'.data .r13 = _ from reg_of hm' s13]
  show BinOp.apply .add .W64 (glS.eval (E1 m st.data 0)) (reg st.data .r13) = _
  rw [hgl, hO.r13]
  simp only [BinOp.apply, low_W64, ext_W64]

end

end X86.Pilot.DigH
