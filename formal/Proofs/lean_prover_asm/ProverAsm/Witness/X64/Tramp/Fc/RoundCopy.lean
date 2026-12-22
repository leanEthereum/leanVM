module

public import ProverAsm.Witness.X64.Tramp.Fc.RoundCopyWalks
public import ProverAsm.Witness.X64.Lanes.Commit
public import ProverAsm.Runtime.LibcWitness.Heap
public import Elf.X64.Got

/-!
# A round's stream copy into the extent

From directive `730` (after `linear`), `from_committed`'s trampoline copies `u`'s 102400 bytes into
the slot's round `r` (R14) at `D = base + 8·stride·r`: `memcpy` of the `h` bytes up to the next
64-byte boundary, the loop of non-temporal stores over `rbOf h` bytes (`ntLoop`, `rloop_iter`),
`memcpy` of the rest, and reaches directive `774`.

- `RcOk S m F u base D stride r`: the copy's start: the frame at RSP (`F`) and the stack below it for
  `memcpy`, the frame words the copy reads (`24` `u`, `48` `base`, `80` `stride`, `96` `D + 63`,
  `192` `u - D`), `u` and `D` apart from each other and from the frame, `memcpy`'s GOT slot;
- `RcPost`: `D`'s 102400 bytes are `u`'s, memory changed only there, on the stack below the frame
  and in the frame's words `256` to `328`; RSP, RBP and R14 kept;
- `roundCopy_spec`: under `memcpy`'s contract, the copy reaches `774` with `RcPost`.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0
open ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (load_of_wordAt wordAt_of_byteOf)
open ProverAsm.Witness.X64.Lanes (Tpl hOf hOf_lt hOf_eq hOf_mod or_eq_add mapped_shift frame8_eq
  toNat_F8 toNat_FS f8_add)

@[expose] public section

section
variable [Kraken.Labels]

/-- **The round copy's start.** -/
structure RcOk (S : Nat) (m : MachineData) (F u base D : BitVec 64) (stride r : Nat) : Prop where
  rsp : rspOf m = F
  stack : S + 8 ≤ F.toNat
  top : F.toNat + 1408 ≤ 2 ^ 64
  frame : Mapped m.dmem (F - BitVec.ofNat 64 (S + 8)) (S + 1416)
  r14 : m.regs.get64 .r14 = BitVec.ofNat 64 r
  f24 : WordAt m.dmem (F + 24#64) 8 u.toNat
  f48 : WordAt m.dmem (F + 48#64) 8 base.toNat
  f80 : WordAt m.dmem (F + 80#64) 8 stride
  f96 : WordAt m.dmem (F + 96#64) 8 (D + 63#64).toNat
  f192 : WordAt m.dmem (F + 192#64) 8 (u - D).toNat
  hD : D = base + BitVec.ofNat 64 r * BitVec.ofNat 64 stride * 8#64
  dstM : Mapped m.dmem D 102400
  dstNW : D.toNat + 102400 < 2 ^ 64
  srcM : Mapped m.dmem u 102400
  srcNW : u.toNat + 102400 < 2 ^ 64
  frameD : Apart (F - BitVec.ofNat 64 (S + 8)) (S + 1416) D 102400
  frameU : Apart (F - BitVec.ofNat 64 (S + 8)) (S + 1416) u 102400
  dU : Apart D 102400 u 102400
  got : GotAt m (S + 8) [(F, 1408), (D, 102400)] ["memcpy"]
  df : m.df = false

/-- What the round copy writes: the destination, the stack below the frame and the return address,
and the frame's words `256` to `328`. -/
def RcW (S : Nat) (F D : BitVec 64) (p : BitVec 64) : Prop :=
  InRange D 102400 p ∨ InRange (F - BitVec.ofNat 64 (S + 8)) (S + 8) p ∨ InRange (F + 256#64) 72 p

/-- **After the round copy**: `D`'s 102400 bytes are `u`'s; memory changed only in `RcW`; RSP,
RBP and R14 kept; the direction flag clear. -/
structure RcPost (S : Nat) (m m' : MachineData) (F u D : BitVec 64) : Prop where
  rsp : rspOf m' = F
  rbp : m'.regs.get64 .rbp = m.regs.get64 .rbp
  r14 : m'.regs.get64 .r14 = m.regs.get64 .r14
  copied : ProverAsm.Witness.X64.Tramp.Copied m.dmem m'.dmem D u 102400
  same : SameOutside m.dmem m'.dmem (RcW S F D)
  kept : Kept m.dmem m'.dmem
  df : m'.df = false

/-- The first walk's regions: the frame from 8 bytes below RSP, `memcpy`'s GOT slot. -/
def rRegions (F : BitVec 64) : List (BitVec 64 × Nat) := [(F - 8#64, rfSize), (gotAddr "memcpy", 8)]

end

end

public section

variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem toNat_off' {x : BitVec 64} {i n : Nat} (hx : x.toNat + n ≤ 2 ^ 64) (hi : i < n) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

omit [Kraken.Labels] in
theorem toNat_Fo {F : BitVec 64} {o : Nat} (h : F.toNat + o < 2 ^ 64) :
    (F + BitVec.ofNat 64 o).toNat = F.toNat + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem rc_wf {S : Nat} {m : MachineData} {F u base D : BitVec 64} {stride r : Nat}
    (h : RcOk S m F u base D stride r) {T : Tpl} (hT : T.ro = [1]) (vars : Nat → BitVec 64)
    (ret : BitVec 64) {m' : MachineData} (hk : Kept m.dmem m'.dmem) :
    (T.env m' (rRegions F) vars ret).WFRo := by
  have hs := h.stack
  have ht := h.top
  have hfs := toNat_FS hs
  have hf8 := toNat_F8 (show 8 ≤ F.toNat by omega)
  obtain ⟨-, hgnw, hgst, hgar⟩ := h.got.1 "memcpy" (List.mem_singleton_self _)
  have hgF := hgar (F, 1408) (by simp)
  simp only at hgF
  unfold NoWrap at hgnw
  unfold Apart at hgst hgF
  rw [h.rsp, hfs] at hgst
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro hne hb hb' ↦ ?_)
  · simp only [rRegions, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨?_, show (F - 8#64).toNat + rfSize ≤ 2 ^ 64 by rw [hf8]; simp only [rfSize]; omega⟩
      have := mapped_shift h.frame (k := S) (n := rfSize) (by simp only [rfSize]; omega)
      rw [frame8_eq hs] at this
      exact fun i hi ↦ hk _ (this i hi)
    · exact ⟨fun i hi ↦ hk _ (h.got.mapped (List.mem_singleton_self _) i hi), hgnw⟩
  · have hr : r = 0 := by
      refine Classical.byContradiction fun h0 ↦ hro ?_
      have hlt := (List.getElem?_eq_some_iff.mp hb).1
      simp only [rRegions, List.length_cons, List.length_nil] at hlt
      show r ∈ T.ro
      rw [hT, List.mem_singleton]
      omega
    subst hr
    simp only [rRegions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rcases r' with _ | _ | r'
    · exact absurd rfl hne
    · simp only [rRegions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      unfold Apart
      rw [hf8, show rfSize = 1416 from rfl]
      omega
    · simp [rRegions] at hb'

/-- A frame word, as an environment over the frame region loads it. -/
theorem rc_load {T : Tpl} {m : MachineData} {F : BitVec 64} (h8 : 8 ≤ F.toNat)
    (vars : Nat → BitVec 64) (ret : BitVec 64) {o v : Nat}
    (hw : WordAt m.dmem (F + BitVec.ofNat 64 o) 8 v) :
    (T.env m (rRegions F) vars ret).load 0 (o + 8) 8 = BitVec.ofNat 64 v := by
  refine load_of_wordAt ?_
  show WordAt m.dmem (F - 8#64 + BitVec.ofNat 64 (o + 8)) 8 v
  rw [f8_add h8]
  exact hw

theorem rc_match_got {T : Tpl} (hal : T.aliases = [(.label rGotMemcpy, 1, 0)])
    (hkn : T.known = [⟨1, 0, 8, .label "memcpy"⟩]) {m : MachineData}
    {F : BitVec 64} (vars : Nat → BitVec 64)
    (ret : BitVec 64)
    (hbytes : ∀ i < 8, m.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) =
      some (byteOf (Kraken.Labels.label! "memcpy").toBitVec i)) :
    (∀ p ∈ T.aliases, p.1.eval (T.env m (rRegions F) vars ret) =
      (T.env m (rRegions F) vars ret).base p.2.1 + BitVec.ofInt 64 p.2.2) ∧
    (∀ w ∈ T.known, ∀ i < w.n, m.dmem.get? ((T.env m (rRegions F) vars ret).base w.r +
      BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval (T.env m (rRegions F) vars ret)) i)) := by
  refine ⟨fun p hp ↦ ?_, fun w hw i hi ↦ ?_⟩
  · rw [hal, List.mem_singleton] at hp
    subst hp
    show (Kraken.Labels.label! rGotMemcpy).toBitVec = gotAddr "memcpy" + BitVec.ofInt 64 0
    simp [gotAddr, gotLabel, rGotMemcpy]
  · rw [hkn, List.mem_singleton] at hw
    subst hw
    show m.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 (0 + i)) = _
    rw [Nat.zero_add]
    exact hbytes i hi

end

/-- After the first `memcpy`: RSP, the registers, the frame words the walk wrote, the destination's
first `h` bytes `u`'s, memory as it was outside them and the stack below the frame. -/
public structure Rc1Done [Kraken.Labels] (S : Nat) (m d : MachineData) (F u D : BitVec 64) : Prop where
  rsp : rspOf d = F
  rbx : d.regs.get64 .rbx = D + BitVec.ofNat 64 (hOf D.toNat)
  r12 : d.regs.get64 .r12 = u + BitVec.ofNat 64 (hOf D.toNat)
  r13 : d.regs.get64 .r13 = BitVec.ofNat 64 (hOf D.toNat)
  r15 : d.regs.get64 .r15 = BitVec.ofNat 64 (rbOf (hOf D.toNat))
  rbp : d.regs.get64 .rbp = m.regs.get64 .rbp
  r14 : d.regs.get64 .r14 = m.regs.get64 .r14
  f320 : WordAt d.dmem (F + 320#64) 8 D.toNat
  f288 : WordAt d.dmem (F + 288#64) 8 (102400 - hOf D.toNat)
  head : ∀ i < hOf D.toNat, d.dmem.get? (D + BitVec.ofNat 64 i) = m.dmem.get? (u + BitVec.ofNat 64 i)
  same : SameOutside m.dmem d.dmem (fun p ↦ InRange D (hOf D.toNat) p ∨
    InRange (F - BitVec.ofNat 64 (S + 8)) (S + 8) p ∨ InRange (F + 256#64) 72 p)
  kept : Kept m.dmem d.dmem
  df : d.df = false

section
variable [Host] {k : Nat}

set_option maxRecDepth 8000 in
/-- **The copy to the first `memcpy`'s return.** -/
public theorem rc_part1 (hp : Placed code k) {S : Nat} (hcpy : MemcpySpec S) {m : MachineData}
    {F u base D : BitVec 64} {stride r : Nat} (h : RcOk S m F u base D stride r) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + rc1Ret) ∧
      Rc1Done S m st.data F u D) ⟨m, Host.addrOf (k + rcAt)⟩ := by
  let env := r1T.env m (rRegions F) (fun _ ↦ 0) (Host.addrOf (k + rc1Ret)).toBitVec
  have hwf : env.WFRo := rc_wf h (T := r1T) rfl _ _ (m' := m) (Kept.refl _)
  have hs := h.stack
  have ht := h.top
  have h8 : 8 ≤ F.toNat := by omega
  have hdnw : D.toNat + 102400 ≤ 2 ^ 64 := Nat.le_of_lt h.dstNW
  have hdlt := h.dstNW
  have hunw : u.toNat + 102400 ≤ 2 ^ 64 := Nat.le_of_lt h.srcNW
  have hult := h.srcNW
  have hfD := h.frameD
  have hfU := h.frameU
  have hdu := h.dU
  unfold Apart at hfD hfU hdu
  rw [toNat_FS hs] at hfD hfU
  have hhl := hOf_lt D.toNat
  have hm0 : Match env r1T.S m := by
    obtain ⟨ha, hkn⟩ := rc_match_got (T := r1T) rfl rfl (m := m) (F := F)
      (fun _ ↦ 0) (Host.addrOf (k + rc1Ret)).toBitVec
      (fun i hi ↦ h.got.byte (List.mem_singleton_self _) hi)
    refine Tpl.match_of (by simp [RegionsOk, rRegions, r1T, rfSize]) (fun p hp ↦ ?_)
      (fun p hp ↦ by simp [r1T] at hp) (fun p hp ↦ by simp [r1T] at hp) ha hkn
      (fun p hp ↦ by simp [r1T] at hp)
    simp only [r1T, List.mem_singleton] at hp
    subst hp
    show m.regs.get64 .rsp = (F - 8#64) + BitVec.ofInt 64 8
    rw [show m.regs.get64 .rsp = rspOf m from rfl, h.rsp]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, toNat_F8 h8]
    simp only [BitVec.ofInt_ofNat, BitVec.toNat_ofNat]
    have := F.isLt
    omega
  have hD : rdS.eval env = D := by
    have l56 : env.load 0 56 8 = base := by
      rw [rc_load (o := 48) h8 _ _ h.f48]; simp
    have l88 : env.load 0 88 8 = BitVec.ofNat 64 stride := rc_load (o := 80) h8 _ _ h.f80
    simp only [rdS, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [l56, l88, h.hD]
    show base + (m.regs.get64 .r14 * BitVec.ofNat 64 stride) * BitVec.ofNat 64 8 = _
    rw [h.r14]
  refine walk_then hp wR1_leaf hwf ⟨rfl, trivial⟩ rfl hm0 ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1, hret1⟩ := hl
  obtain ⟨hrdi, hrsi, hrdx, hrbx, hr12, hr13, hr15, hrsp, hrbp, hr14⟩ := wR1_regs
  have e_rdi : st1.data.regs.get64 .rdi = D := (hm1.regs _ _ hrdi).trans hD
  have e_rsi : st1.data.regs.get64 .rsi = u := by
    rw [hm1.regs _ _ hrsi]
    show env.load 0 (24 + 8) 8 = u
    rw [rc_load h8 _ _ h.f24]; simp
  have e_rdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (hOf D.toNat) :=
    (hm1.regs _ _ hrdx).trans (eval_rhS hD hdnw)
  have e_rsp : rspOf st1.data = F - 8#64 := by
    rw [rspOf, hm1.regs _ _ hrsp]
    show F - 8#64 + BitVec.ofInt 64 0 = _
    simp
  have hFo : ∀ o, o < 1408 → (F + BitVec.ofNat 64 o).toNat = F.toNat + o := fun o ho ↦
    toNat_Fo (by omega)
  -- Memory at the call: the start's outside the return address and the frame words written.
  have hso1 : SameOutside m.dmem st1.data.dmem (fun p ↦ InRange (F - 8#64) 8 p ∨
      InRange (F + 256#64) 72 p) := by
    refine (hm1.sameOutside_ro hwf).mono fun a ⟨wr, hw, b, sz, hb, h1, h2⟩ ↦ ?_
    rw [wR1_mem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have hb0 : env.regions[0]? = some (F - 8#64, rfSize) := rfl
    rcases hw with rfl | rfl | rfl | rfl <;> simp only at hb h1 h2 <;> rw [hb0] at hb <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ Option.some.inj hb <;> rw [toNat_F8 h8] at h1 h2
    · exact .inl (by rw [inRange_iff (by rw [toNat_F8 h8]; omega), toNat_F8 h8]; omega)
    all_goals
      refine .inr ?_
      rw [inRange_iff (by rw [hFo 256 (by omega)]; omega), hFo 256 (by omega)]
      omega
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept_ro hwf
  have hFS : F - BitVec.ofNat 64 (S + 8) = F - 8#64 - BitVec.ofNat 64 S := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_FS hs, BitVec.toNat_sub, toNat_F8 h8, BitVec.toNat_ofNat]
    have := F.isLt
    omega
  have hpre : MemcpyPre st1.data ∧ StackOk st1.data S ∧ st1.data.df = false := by
    refine ⟨⟨⟨by omega, by rw [e_rsp, toNat_F8 h8]; omega, fun i hi ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨by rw [e_rsp, toNat_F8 h8]; omega, by rw [e_rsp, toNat_F8 h8]; omega, fun i hi ↦ ?_⟩,
      hm1.df.trans h.df⟩
    · rw [e_rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
      have := h.frame (S + i) (by omega)
      rw [hFS, show F - 8#64 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S + i) =
        F - 8#64 + BitVec.ofNat 64 i by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this
      exact hk1 _ this
    · simp only [NativeRustcX64.reg, e_rdi, e_rdx, BitVec.toNat_ofNat]
      exact fun i hi ↦ hk1 _ (h.dstM i (by omega))
    · simp only [NativeRustcX64.reg, e_rsi, e_rdx, BitVec.toNat_ofNat]
      exact fun i hi ↦ hk1 _ (h.srcM i (by omega))
    · simp only [NativeRustcX64.reg, e_rdi, e_rdx, BitVec.toNat_ofNat, NoWrap]; omega
    · simp only [NativeRustcX64.reg, e_rsi, e_rdx, BitVec.toNat_ofNat, NoWrap]; omega
    · simp only [NativeRustcX64.reg, e_rdi, e_rsi, e_rdx, BitVec.toNat_ofNat, Apart]; omega
    · simp only [NativeRustcX64.reg, e_rdi, e_rdx, e_rsp, BitVec.toNat_ofNat, Apart, toNat_F8 h8]
      omega
    · rw [e_rsp, ← hFS]
      exact hk1 _ (h.frame i (by omega))
  refine (Spec.apply hcpy hpc1 hpre).mono fun st2 ⟨hpc2, hrsp2, ⟨⟨d, hpost, hsc⟩, hk2⟩, hdf2⟩ ↦ ?_
  obtain ⟨-, hby, hsd, hsv, -⟩ := hpost
  simp only [NativeRustcX64.reg, e_rdi, e_rsi, e_rdx, BitVec.toNat_ofNat] at hby hsd
  rw [Nat.mod_eq_of_lt (by omega)] at hby hsd
  have hsc' : SameOutside d st2.data.dmem (InRange (F - BitVec.ofNat 64 (S + 8)) S) := by
    rw [hFS, ← e_rsp]; exact hsc
  have hso2 : SameOutside st1.data.dmem st2.data.dmem (fun p ↦ InRange D (hOf D.toNat) p ∨
      InRange (F - BitVec.ofNat 64 (S + 8)) S p) :=
    (hsd.trans hsc').mono fun _ h ↦ h
  have hr1 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r := hsv
  have hFr : ∀ o, o + 8 ≤ 1408 → ∀ i < 8, ¬ (InRange D (hOf D.toNat) (F + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
      InRange (F - BitVec.ofNat 64 (S + 8)) S (F + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) := by
    intro o ho i hi hin
    have e : (F + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = F.toNat + o + i := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rcases hin with hin | hin
    · rw [inRange_iff (by omega), e] at hin; omega
    · rw [inRange_iff (by rw [toNat_FS hs]; omega), e, toNat_FS hs] at hin; omega
  have hw2 : ∀ {o v}, o + 8 ≤ 1408 → WordAt st1.data.dmem (F + BitVec.ofNat 64 o) 8 v →
      WordAt st2.data.dmem (F + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
    hw.of_agree fun i hi ↦ hso2 _ (hFr _ ho i hi)
  have hregs : ∀ r, calleeSaved r = true → wR1.S0.reg r = some (.reg r) →
      st2.data.regs.get64 r = m.regs.get64 r := fun r hc hr ↦
    (hr1 r hc).trans (hm1.regs _ _ hr)
  have hwr : ∀ {o : Nat} {v : Sym}, o + 16 ≤ rfSize → (∀ i < 8, findWrite 0 (o + 8 + i) wR1.S0.mem = some (v, i)) →
      WordAt st1.data.dmem (F + BitVec.ofNat 64 o) 8 (v.eval env).toNat := by
    intro o v ho hw
    have := hm1.bytesAt_write (show env.regions[0]? = some (F - 8#64, rfSize) from rfl) (by omega) hw
    rw [f8_add h8] at this
    exact wordAt_of_byteOf this
  have l104 : env.load 0 104 8 = D + 63#64 := by
    rw [rc_load (o := 96) h8 _ _ h.f96, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have l200 : env.load 0 200 8 = u - D := by
    rw [rc_load (o := 192) h8 _ _ h.f192, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have eA : raS.eval env = D + BitVec.ofNat 64 (hOf D.toNat) := by
    simp only [raS, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [l104]
    apply BitVec.eq_of_toNat_eq
    have e1 : (D + 63#64).toNat = D.toNat + 63 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have e2 : (D + BitVec.ofNat 64 (hOf D.toNat)).toNat = D.toNat + hOf D.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [ProverAsm.Witness.X64.Lanes.and_m64, e1, e2, hOf_eq]
  refine ⟨hpc2.trans hret1, ?_, ?_, ?_, ?_, ?_, hregs .rbp rfl hrbp, hregs .r14 rfl hr14, ?_, ?_,
    fun i hi ↦ ?_, ?_, fun p hp ↦ hk2 _ (hk1 _ hp), hdf2⟩
  · rw [hrsp2, e_rsp]; exact BitVec.sub_add_cancel F 8#64
  · rw [hr1 .rbx rfl, hm1.regs _ _ hrbx, eA]
  · rw [hr1 .r12 rfl, hm1.regs _ _ hr12]
    show env.load 0 200 8 + raS.eval env = _
    rw [l200, eA, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · rw [hr1 .r13 rfl, hm1.regs _ _ hr13, eval_rhS hD hdnw]
  · rw [hr1 .r15 rfl, hm1.regs _ _ hr15, eval_rbS hD hdnw]
  · have := hwr (o := 320) (v := rdS) (by simp [rfSize]) wR1_w328
    rw [hD] at this
    exact hw2 (by decide) this
  · have := hwr (o := 288) (v := rtS) (by simp [rfSize]) wR1_w296
    rw [eval_rtS hD hdnw, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 102400 - hOf D.toNat < 2 ^ 64 by omega)] at this
    exact hw2 (by decide) this
  · -- The destination's first bytes.
    have hDi : (D + BitVec.ofNat 64 i).toNat = D.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hsc' _ fun hin ↦ by
      rw [inRange_iff (by rw [toNat_FS hs]; omega), hDi, toNat_FS hs] at hin; omega]
    rw [hby i (by simp [NativeRustcX64.bytesOf]; omega)]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    have hUi : (u + BitVec.ofNat 64 i).toNat = u.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hn1 : ¬ (InRange (F - 8#64) 8 (u + BitVec.ofNat 64 i) ∨
        InRange (F + 256#64) 72 (u + BitVec.ofNat 64 i)) := by
      rintro (h' | h')
      · rw [inRange_iff (by rw [toNat_F8 h8]; omega), toNat_F8 h8, hUi] at h'; omega
      · rw [inRange_iff (by rw [hFo 256 (by omega)]; omega), hFo 256 (by omega), hUi] at h'; omega
    have hmap := hk1 _ (h.srcM i (by omega))
    rw [hso1 _ hn1] at hmap ⊢
    revert hmap
    cases m.dmem.get? (u + BitVec.ofNat 64 i) <;> simp
  · intro p hp
    have a1 : ¬ (InRange D (hOf D.toNat) p ∨ InRange (F - BitVec.ofNat 64 (S + 8)) S p) := by
      rintro (h' | h')
      · exact hp (.inl h')
      · refine hp (.inr (.inl ?_))
        rw [inRange_iff (by rw [toNat_FS hs]; omega), toNat_FS hs] at h' ⊢; omega
    have a2 : ¬ (InRange (F - 8#64) 8 p ∨ InRange (F + 256#64) 72 p) := by
      rintro (h' | h')
      · refine hp (.inr (.inl ?_))
        rw [inRange_iff (by rw [toNat_F8 h8]; omega), toNat_F8 h8] at h'
        rw [inRange_iff (by rw [toNat_FS hs]; omega), toNat_FS hs]; omega
      · exact hp (.inr (.inr h'))
    rw [hso2 p a1, hso1 p a2]

end

/-- After the loop: RSP, the registers the tail reads, the frame words, the destination's first
`h + rbOf h` bytes `u`'s, memory as it was outside `RcW`. -/
public structure Rc2Done [Kraken.Labels] (S : Nat) (m d : MachineData) (F u D : BitVec 64) : Prop where
  rsp : rspOf d = F
  r13 : d.regs.get64 .r13 = BitVec.ofNat 64 (hOf D.toNat)
  r15 : d.regs.get64 .r15 = BitVec.ofNat 64 (rbOf (hOf D.toNat))
  rbp : d.regs.get64 .rbp = m.regs.get64 .rbp
  r14 : d.regs.get64 .r14 = m.regs.get64 .r14
  f24 : WordAt d.dmem (F + 24#64) 8 u.toNat
  f320 : WordAt d.dmem (F + 320#64) 8 D.toNat
  f288 : WordAt d.dmem (F + 288#64) 8 (102400 - hOf D.toNat)
  head : ∀ i < hOf D.toNat + rbOf (hOf D.toNat), d.dmem.get? (D + BitVec.ofNat 64 i) =
    m.dmem.get? (u + BitVec.ofNat 64 i)
  same : SameOutside m.dmem d.dmem (RcW S F D)
  kept : Kept m.dmem d.dmem
  df : d.df = false

section
variable [Kraken.Labels]

/-- The second walk's ghosts: RBX `A`, R12 `Sv`, R15 the bound. -/
@[expose] public def rVars2 (A Sv : BitVec 64) (B : Nat) (j : Nat) : BitVec 64 :=
  if j = 70 then A else if j = 72 then Sv else if j = 61 then BitVec.ofNat 64 B else 0

/-- The third walk's ghosts: R13 `h`, R15 the bound. -/
@[expose] public def rVars3 (hh B : Nat) (j : Nat) : BitVec 64 :=
  if j = 73 then BitVec.ofNat 64 hh else if j = 61 then BitVec.ofNat 64 B else 0

/-- A byte of the frame is in no other region the copy writes. -/
theorem frame_not_rcw {S : Nat} {m : MachineData} {F u base D : BitVec 64} {stride r : Nat}
    (h : RcOk S m F u base D stride r) {o i : Nat} (ho : o + 8 ≤ 256) (hi : i < 8) :
    ¬ RcW S F D (F + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have hs := h.stack
  have ht := h.top
  have hfD := h.frameD
  unfold Apart at hfD
  rw [toNat_FS hs] at hfD
  have e : (F + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = F.toNat + o + i := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have e256 : (F + 256#64).toNat = F.toNat + 256 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hdnw : D.toNat + 102400 ≤ 2 ^ 64 := Nat.le_of_lt h.dstNW
  have hdlt := h.dstNW
  rintro (h' | h' | h')
  · rw [inRange_iff (by omega), e] at h'; omega
  · rw [inRange_iff (by rw [toNat_FS hs]; omega), e, toNat_FS hs] at h'; omega
  · rw [inRange_iff (by rw [e256]; omega), e256, e] at h'; omega

/-- A byte of `u` is in no region the copy writes. -/
theorem src_not_rcw {S : Nat} {m : MachineData} {F u base D : BitVec 64} {stride r : Nat}
    (h : RcOk S m F u base D stride r) {i : Nat} (hi : i < 102400) :
    ¬ RcW S F D (u + BitVec.ofNat 64 i) := by
  have hs := h.stack
  have ht := h.top
  have hfU := h.frameU
  have hdu := h.dU
  have hunw : u.toNat + 102400 ≤ 2 ^ 64 := Nat.le_of_lt h.srcNW
  have hult := h.srcNW
  have hdnw : D.toNat + 102400 ≤ 2 ^ 64 := Nat.le_of_lt h.dstNW
  have hdlt := h.dstNW
  unfold Apart at hfU hdu
  rw [toNat_FS hs] at hfU
  have e : (u + BitVec.ofNat 64 i).toNat = u.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e256 : (F + 256#64).toNat = F.toNat + 256 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  rintro (h' | h' | h')
  · rw [inRange_iff (by omega), e] at h'; omega
  · rw [inRange_iff (by rw [toNat_FS hs]; omega), e, toNat_FS hs] at h'; omega
  · rw [inRange_iff (by rw [e256]; omega), e256, e] at h'; omega

end

section
variable [Host] {k : Nat}

set_option maxRecDepth 8000 in
/-- **From the first `memcpy`'s return to the loop's exit.** -/
public theorem rc_part2 (hp : Placed code k) {S : Nat} {m d : MachineData}
    {F u base D : BitVec 64} {stride r : Nat} (h : RcOk S m F u base D stride r)
    (h1 : Rc1Done S m d F u D) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + rlOut) ∧
      Rc2Done S m st.data F u D) ⟨d, Host.addrOf (k + rc1Ret)⟩ := by
  have hs := h.stack
  have ht := h.top
  have hdnw : D.toNat + 102400 ≤ 2 ^ 64 := Nat.le_of_lt h.dstNW
  have hdlt := h.dstNW
  have hunw : u.toNat + 102400 ≤ 2 ^ 64 := Nat.le_of_lt h.srcNW
  have hult := h.srcNW
  have hdu := h.dU
  unfold Apart at hdu
  have hhl := hOf_lt D.toNat
  have hBl := rbOf_le (hOf D.toNat)
  have hBg := rbOf_ge hhl
  have hBm := rbOf_mod (hOf D.toNat)
  let A := D + BitVec.ofNat 64 (hOf D.toNat)
  let Sv := u + BitVec.ofNat 64 (hOf D.toNat)
  let env := r2T.env d [] (rVars2 A Sv (rbOf (hOf D.toNat))) 0
  have hwf : env.WFRo :=
    Tpl.wf_of (fun e he ↦ by simp at he) (fun r r' b b' n n' _ _ hb ↦ by simp at hb)
  have hm2 : Match env r2T.S d := by
    refine Tpl.match_of (by simp [RegionsOk, r2T]) (fun p hp ↦ ?_) (fun p hp ↦ by
      simp [r2T] at hp) (fun p hp ↦ by simp [r2T] at hp) (fun p hp ↦ by simp [r2T] at hp)
      (fun wr hw ↦ by simp [r2T] at hw) (fun p hp ↦ by simp [r2T] at hp)
    simp only [r2T, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h1.rbx
    · exact h1.r12
    · exact h1.r15
  refine walk_then hp wR2_leaf hwf ⟨trivial, trivial⟩ rfl hm2 ⟨fun st3 hl ↦ ?_, trivial⟩
  obtain ⟨hm3, -, hpc3⟩ := hl
  obtain ⟨hrax, hmem, -⟩ := wR2_regs
  have hd3 : st3.data.dmem = d.dmem := hm3.dmem_eq_ro hwf hmem
  obtain ⟨krbx, kr12, kr15, kkeep⟩ := wR2_keep
  have hreg3' : ∀ r ∈ [Reg64.rsp, .rbp, .r13, .r14], st3.data.regs.get64 r = d.regs.get64 r :=
    fun r hr ↦ hm3.regs _ _ (kkeep r hr)
  have hAn : A.toNat = D.toNat + (hOf D.toNat) := by
    show (D + BitVec.ofNat 64 (hOf D.toNat)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hSn : Sv.toNat = u.toNat + (hOf D.toNat) := by
    show (u + BitVec.ofNat 64 (hOf D.toNat)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hloop : RLoopOk st3.data A Sv (rbOf (hOf D.toNat)) 0 := by
    refine ⟨hm3.regs _ _ krbx, hm3.regs _ _ kr12, hm3.regs _ _ kr15,
      hm3.regs _ _ hrax, by omega, hBm, rfl, by omega, by rw [hAn]; exact hOf_mod _,
      fun i hi ↦ ?_, ?_, fun i hi ↦ ?_, ?_, ?_⟩
    · rw [hd3, BitVec.add_zero]
      show (d.dmem.get? (D + BitVec.ofNat 64 (hOf D.toNat) + BitVec.ofNat 64 i)).isSome
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h1.kept _ (h.dstM _ (by omega))
    · rw [BitVec.add_zero, hAn]; omega
    · rw [hd3, BitVec.add_zero]
      show (d.dmem.get? (u + BitVec.ofNat 64 (hOf D.toNat) + BitVec.ofNat 64 i)).isSome
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h1.kept _ (h.srcM _ (by omega))
    · rw [BitVec.add_zero, hSn]; omega
    · unfold Apart
      rw [BitVec.add_zero, BitVec.add_zero, hAn, hSn]
      omega
  obtain ⟨d3, pc3⟩ := st3
  simp only [Stop.Ok] at hpc3
  subst hpc3
  have hnt := ProverAsm.Witness.X64.Tramp.ntLoop (head := Host.addrOf (k + rlAt))
    (out := Host.addrOf (k + rlOut)) (A := A) (Sv := Sv) (B := rbOf (hOf D.toNat))
    (fun c m ↦ RLoopOk m A Sv (rbOf (hOf D.toNat)) c)
    (fun a b ↦ (∀ r, r ≠ .rax → r ≠ .rcx → b.regs.get64 r = a.regs.get64 r) ∧ b.df = a.df)
    (fun {_ _ _} ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨fun r (ha : r ≠ .rax) (hc : r ≠ .rcx) ↦
      (h3 r ha hc).trans (h1 r ha hc), h4.trans h2⟩)
    (by unfold NoWrap; rw [hAn]; omega) (by unfold NoWrap; rw [hSn]; omega)
    (by unfold Apart; rw [hAn, hSn]; omega)
    (fun c m _ hc ↦ rloop_iter hp c m hc) ((rbOf (hOf D.toNat)) / 64 - 1) (c := 0) (by omega) hloop
  refine hnt.mono fun st4 ⟨hpc4, hby4, hso4, hk4, hr4, hdf4⟩ ↦ ?_
  simp only [Nat.sub_zero, BitVec.add_zero] at hby4 hso4
  simp only at hd3 hm3 hreg3'
  have hInA : ∀ p, InRange A (rbOf (hOf D.toNat)) p → InRange D 102400 p := by
    intro p hp'
    rw [inRange_iff (by rw [hAn]; omega), hAn] at hp'
    rw [inRange_iff (by omega)]; omega
  have hfr : ∀ {o v}, o + 8 ≤ 1408 → WordAt d.dmem (F + BitVec.ofNat 64 o) 8 v →
      WordAt st4.data.dmem (F + BitVec.ofNat 64 o) 8 v := by
    intro o v ho hw
    refine hw.of_agree fun i hi ↦ ?_
    rw [hso4 _ fun hin ↦ ?_, hd3]
    have e : (F + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = F.toNat + o + i := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hfD := h.frameD
    unfold Apart at hfD
    rw [toNat_FS hs] at hfD
    have := hInA _ hin
    rw [inRange_iff (by omega), e] at this
    omega
  have hsame1 : SameOutside m.dmem d.dmem (RcW S F D) := h1.same.mono fun p hp' ↦ by
    rcases hp' with h' | h' | h'
    · left
      rw [inRange_iff (by omega)] at h' ⊢; omega
    · exact .inr (.inl h')
    · exact .inr (.inr h')
  refine ⟨hpc4, ?_, ?_, ?_, ?_, ?_, ?_, hfr (by decide) h1.f320, hfr (by decide) h1.f288,
    fun i hi ↦ ?_, fun p hp' ↦ ?_, fun p hp' ↦ hk4 _ (by rw [hd3]; exact h1.kept _ hp'),
    hdf4.trans (hm3.df.trans h1.df)⟩
  · rw [rspOf, hr4 .rsp (by decide) (by decide), hreg3' .rsp (by simp)]; exact h1.rsp
  · rw [hr4 .r13 (by decide) (by decide), hreg3' .r13 (by simp)]; exact h1.r13
  · rw [hr4 .r15 (by decide) (by decide), hm3.regs _ _ kr15]; rfl
  · rw [hr4 .rbp (by decide) (by decide), hreg3' .rbp (by simp)]; exact h1.rbp
  · rw [hr4 .r14 (by decide) (by decide), hreg3' .r14 (by simp)]; exact h1.r14
  · exact hfr (by decide) (h.f24.of_agree fun i hi ↦ (hsame1 _ (frame_not_rcw h (by decide) hi)))
  · by_cases hih : i < (hOf D.toNat)
    · rw [hso4 _ fun hin ↦ ?_, hd3]
      · exact h1.head i hih
      · rw [inRange_iff (by rw [hAn]; omega), hAn, BitVec.toNat_add, BitVec.toNat_ofNat] at hin
        omega
    · have := hby4 (i - (hOf D.toNat)) (by omega)
      have e1 : A + BitVec.ofNat 64 (i - (hOf D.toNat)) = D + BitVec.ofNat 64 i := by
        show D + BitVec.ofNat 64 (hOf D.toNat) + BitVec.ofNat 64 (i - (hOf D.toNat)) = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show (hOf D.toNat) + (i - (hOf D.toNat)) = i by omega]
      have e2 : Sv + BitVec.ofNat 64 (i - (hOf D.toNat)) = u + BitVec.ofNat 64 i := by
        show u + BitVec.ofNat 64 (hOf D.toNat) + BitVec.ofNat 64 (i - (hOf D.toNat)) = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show (hOf D.toNat) + (i - (hOf D.toNat)) = i by omega]
      rw [e1, e2, hd3] at this
      rw [this]
      exact (hsame1 _ (src_not_rcw h (by omega)))
  · rw [hso4 p fun hin ↦ hp' (.inl (hInA _ hin)), hd3]
    exact hsame1 p hp'

set_option maxRecDepth 8000 in
/-- **From the loop's exit to the second `memcpy`'s return.** -/
public theorem rc_part3 (hp : Placed code k) {S : Nat} (hcpy : MemcpySpec S) {m d : MachineData}
    {F u base D : BitVec 64} {stride r : Nat} (h : RcOk S m F u base D stride r)
    (h2 : Rc2Done S m d F u D) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + rc2Ret) ∧
      RcPost S m st.data F u D) ⟨d, Host.addrOf (k + rlOut)⟩ := by
  have hs := h.stack
  have ht := h.top
  have h8 : 8 ≤ F.toNat := by omega
  have hdnw : D.toNat + 102400 ≤ 2 ^ 64 := Nat.le_of_lt h.dstNW
  have hdlt := h.dstNW
  have hunw : u.toNat + 102400 ≤ 2 ^ 64 := Nat.le_of_lt h.srcNW
  have hult := h.srcNW
  have hfD := h.frameD
  have hfU := h.frameU
  have hdu := h.dU
  unfold Apart at hfD hfU hdu
  rw [toNat_FS hs] at hfD hfU
  have hhl := hOf_lt D.toNat
  have hBl := rbOf_le (hOf D.toNat)
  have hBg := rbOf_ge hhl
  have hBm := rbOf_mod (hOf D.toNat)
  have htl := rbOf_tail hhl
  let env := r3T.env d (rRegions F) (rVars3 (hOf D.toNat) (rbOf (hOf D.toNat)))
    (Host.addrOf (k + rc2Ret)).toBitVec
  have hwf : env.WFRo := rc_wf h (T := r3T) rfl _ _ (m' := d) h2.kept
  -- `memcpy`'s GOT slot, which the copy does not write.
  have hgot : ∀ i < 8, d.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) =
      some (byteOf (Kraken.Labels.label! "memcpy").toBitVec i) := by
    intro i hi
    rw [h2.same _ ?_, h.got.byte (List.mem_singleton_self _) hi]
    obtain ⟨-, hgnw, hgst, hgar⟩ := h.got.1 "memcpy" (List.mem_singleton_self _)
    have hgF := hgar (F, 1408) (by simp)
    have hgD := hgar (D, 102400) (by simp)
    simp only at hgF hgD
    unfold NoWrap at hgnw
    unfold Apart at hgst hgF hgD
    rw [h.rsp, toNat_FS hs] at hgst
    have e : (gotAddr "memcpy" + BitVec.ofNat 64 i).toNat = (gotAddr "memcpy").toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e256 : (F + 256#64).toNat = F.toNat + 256 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    rintro (h' | h' | h')
    · rw [inRange_iff (by omega), e] at h'; omega
    · rw [inRange_iff (by rw [toNat_FS hs]; omega), e, toNat_FS hs] at h'; omega
    · rw [inRange_iff (by rw [e256]; omega), e256, e] at h'; omega
  have hm3 : Match env r3T.S d := by
    obtain ⟨ha, hkn⟩ := rc_match_got (T := r3T) rfl rfl (m := d) (F := F) _ _ hgot
    refine Tpl.match_of (by simp [RegionsOk, rRegions, r3T, rfSize]) (fun p hp ↦ ?_)
      (fun p hp ↦ by simp [r3T] at hp) (fun p hp ↦ by simp [r3T] at hp) ha hkn
      (fun p hp ↦ by simp [r3T] at hp)
    simp only [r3T, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show d.regs.get64 .rsp = (F - 8#64) + BitVec.ofInt 64 8
      rw [show d.regs.get64 .rsp = rspOf d from rfl, h2.rsp]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, toNat_F8 h8]
      simp only [BitVec.ofInt_ofNat, BitVec.toNat_ofNat]
      have := F.isLt
      omega
    · exact h2.r13
    · exact h2.r15
  have hoS : roS.eval env = BitVec.ofNat 64 (rbOf (hOf D.toNat) + hOf D.toNat) := by
    show BinOp.apply .or .W64 (BitVec.ofNat 64 (rbOf (hOf D.toNat))) (BitVec.ofNat 64 (hOf D.toNat)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show rbOf (hOf D.toNat) < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show hOf D.toNat < 2 ^ 64 by omega), or_eq_add hBm hhl]
    simp only [Width.bits]
    omega
  refine walk_then hp wR3_leaf hwf ⟨rfl, trivial⟩ rfl hm3 ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1, hret1⟩ := hl
  obtain ⟨hrdi, hrsi, hrdx, hrsp, hmem, hkeep⟩ := wR3_regs
  let o := rbOf (hOf D.toNat) + hOf D.toNat
  let tl := 102400 - hOf D.toNat - rbOf (hOf D.toNat)
  have hoD : o = rbOf (hOf D.toNat) + hOf D.toNat := rfl
  have htD : tl = 102400 - hOf D.toNat - rbOf (hOf D.toNat) := rfl
  have e_rdi : st1.data.regs.get64 .rdi = D + BitVec.ofNat 64 o := by
    rw [hm1.regs _ _ hrdi]
    show roS.eval env + env.load 0 (320 + 8) 8 = _
    rw [hoS, rc_load h8 _ _ h2.f320, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
  have e_rsi : st1.data.regs.get64 .rsi = u + BitVec.ofNat 64 o := by
    rw [hm1.regs _ _ hrsi]
    show env.load 0 (24 + 8) 8 + roS.eval env = _
    rw [hoS, rc_load h8 _ _ h2.f24, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e_rdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 tl := by
    rw [hm1.regs _ _ hrdx]
    show BinOp.apply .and .W32 (env.load 0 (288 + 8) 8) (BitVec.ofNat 64 63) = _
    rw [rc_load h8 _ _ h2.f288]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, Sym.ext, Sym.low, BitVec.toNat_setWidth, BitVec.toNat_and,
      BitVec.toNat_ofNat, Width.bits]
    rw [show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have e_rsp : rspOf st1.data = F - 8#64 := by
    rw [rspOf, hm1.regs _ _ hrsp]
    show F - 8#64 + BitVec.ofInt 64 0 = _
    simp
  have hso1 : SameOutside d.dmem st1.data.dmem (InRange (F - 8#64) 8) := by
    refine (hm1.sameOutside_ro hwf).mono fun a ⟨wr, hw, b, sz, hb, h1, h2'⟩ ↦ ?_
    rw [hmem, List.mem_singleton] at hw
    subst hw
    have hb0 : env.regions[0]? = some (F - 8#64, rfSize) := rfl
    simp only at hb h1 h2'
    rw [hb0] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ Option.some.inj hb
    rw [toNat_F8 h8] at h1 h2'
    rw [inRange_iff (by rw [toNat_F8 h8]; omega), toNat_F8 h8]; omega
  have hk1 : Kept d.dmem st1.data.dmem := hm1.kept_ro hwf
  have hkm : Kept m.dmem st1.data.dmem := fun p hp ↦ hk1 _ (h2.kept _ hp)
  have hFS : F - BitVec.ofNat 64 (S + 8) = F - 8#64 - BitVec.ofNat 64 S := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_FS hs, BitVec.toNat_sub, toNat_F8 h8, BitVec.toNat_ofNat]
    have := F.isLt
    omega
  have hDo : ∀ i, i ≤ 102400 → (D + BitVec.ofNat 64 i).toNat = D.toNat + i := fun i hi ↦
    toNat_off' (n := 102401) (by omega) (by omega)
  have hUo : ∀ i, i ≤ 102400 → (u + BitVec.ofNat 64 i).toNat = u.toNat + i := fun i hi ↦
    toNat_off' (n := 102401) (by omega) (by omega)
  have ho : o + tl = 102400 := by omega
  have hpre : MemcpyPre st1.data ∧ StackOk st1.data S ∧ st1.data.df = false := by
    refine ⟨⟨⟨by omega, by rw [e_rsp, toNat_F8 h8]; omega, fun i hi ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨by rw [e_rsp, toNat_F8 h8]; omega, by rw [e_rsp, toNat_F8 h8]; omega, fun i hi ↦ ?_⟩,
      hm1.df.trans h2.df⟩
    · rw [e_rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
      have := h.frame (S + i) (by omega)
      rw [hFS, show F - 8#64 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S + i) =
        F - 8#64 + BitVec.ofNat 64 i by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this
      exact hkm _ this
    · simp only [NativeRustcX64.reg, e_rdi, e_rdx, BitVec.toNat_ofNat]
      intro i hi
      rw [add_add_ofNat]
      exact hkm _ (h.dstM _ (by omega))
    · simp only [NativeRustcX64.reg, e_rsi, e_rdx, BitVec.toNat_ofNat]
      intro i hi
      rw [add_add_ofNat]
      exact hkm _ (h.srcM _ (by omega))
    · simp only [NativeRustcX64.reg, e_rdi, e_rdx, BitVec.toNat_ofNat, NoWrap]
      rw [hDo o (by omega)]; omega
    · simp only [NativeRustcX64.reg, e_rsi, e_rdx, BitVec.toNat_ofNat, NoWrap]
      rw [hUo o (by omega)]; omega
    · simp only [NativeRustcX64.reg, e_rdi, e_rsi, e_rdx, BitVec.toNat_ofNat, Apart]
      rw [hDo o (by omega), hUo o (by omega)]; omega
    · simp only [NativeRustcX64.reg, e_rdi, e_rdx, e_rsp, BitVec.toNat_ofNat, Apart, toNat_F8 h8]
      rw [hDo o (by omega)]; omega
    · rw [e_rsp, ← hFS]
      exact hkm _ (h.frame i (by omega))
  refine (Spec.apply hcpy hpc1 hpre).mono fun st2 ⟨hpc2, hrsp2, ⟨⟨d', hpost, hsc⟩, hk2⟩, hdf2⟩ ↦ ?_
  obtain ⟨-, hby, hsd, hsv, -⟩ := hpost
  simp only [NativeRustcX64.reg, e_rdi, e_rsi, e_rdx, BitVec.toNat_ofNat] at hby hsd
  rw [Nat.mod_eq_of_lt (show tl < 2 ^ 64 by omega)] at hby hsd
  have hsc' : SameOutside d' st2.data.dmem (InRange (F - BitVec.ofNat 64 (S + 8)) S) := by
    rw [hFS, ← e_rsp]; exact hsc
  have hso2 : SameOutside st1.data.dmem st2.data.dmem (fun p ↦ InRange (D + BitVec.ofNat 64 o) tl p ∨
      InRange (F - BitVec.ofNat 64 (S + 8)) S p) :=
    (hsd.trans hsc').mono fun _ h ↦ h
  have hregs : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r14], st2.data.regs.get64 r = d.regs.get64 r :=
    fun r hr ↦ (hsv r (by revert hr; decide +revert)).trans (hm1.regs _ _ (hkeep r hr))
  -- A byte of the destination below `o`, or of `u`, is in neither write of the call.
  have hnD : ∀ i < o, ¬ (InRange (D + BitVec.ofNat 64 o) tl (D + BitVec.ofNat 64 i) ∨
      InRange (F - BitVec.ofNat 64 (S + 8)) S (D + BitVec.ofNat 64 i)) := by
    intro i hi hin
    rcases hin with hin | hin
    · rw [inRange_iff (by rw [hDo o (by omega)]; omega), hDo o (by omega), hDo i (by omega)] at hin
      omega
    · rw [inRange_iff (by rw [toNat_FS hs]; omega), toNat_FS hs, hDo i (by omega)] at hin
      omega
  have hnF8 : ∀ p, ¬ RcW S F D p → ¬ InRange (F - 8#64) 8 p := by
    intro p hp hin
    refine hp (.inr (.inl ?_))
    rw [inRange_iff (by rw [toNat_F8 h8]; omega), toNat_F8 h8] at hin
    rw [inRange_iff (by rw [toNat_FS hs]; omega), toNat_FS hs]; omega
  refine ⟨hpc2.trans hret1, ⟨?_, ?_, ?_, fun i hi ↦ ?_, fun p hp' ↦ ?_,
    fun p hp' ↦ hk2 _ (hkm _ hp'), hdf2⟩⟩
  · rw [hrsp2, e_rsp]; exact BitVec.sub_add_cancel F 8#64
  · rw [hregs .rbp (by simp)]; exact h2.rbp
  · rw [hregs .r14 (by simp)]; exact h2.r14
  · by_cases hio : i < o
    · rw [hso2 _ (hnD i hio), hso1 _ fun hin ↦ by
        rw [inRange_iff (by rw [toNat_F8 h8]; omega), toNat_F8 h8, hDo i (by omega)] at hin; omega]
      exact h2.head i (by omega)
    · have hi' : i - o < tl := by omega
      have eD : D + BitVec.ofNat 64 i = D + BitVec.ofNat 64 o + BitVec.ofNat 64 (i - o) := by
        rw [add_add_ofNat, show o + (i - o) = i by omega]
      have eU : u + BitVec.ofNat 64 o + BitVec.ofNat 64 (i - o) = u + BitVec.ofNat 64 i := by
        rw [add_add_ofNat, show o + (i - o) = i by omega]
      rw [eD, hsc' _ fun hin ↦ ?_]
      · rw [hby (i - o) (by simp [NativeRustcX64.bytesOf]; omega)]
        simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
        rw [eU]
        have hnu := src_not_rcw h hi
        have hmap := hkm _ (h.srcM i hi)
        rw [hso1 _ (hnF8 _ hnu), h2.same _ hnu] at hmap ⊢
        revert hmap
        cases m.dmem.get? (u + BitVec.ofNat 64 i) <;> simp
      · rw [← eD, inRange_iff (by rw [toNat_FS hs]; omega), toNat_FS hs, hDo i (by omega)] at hin
        omega
  · have hnot : ¬ (InRange (D + BitVec.ofNat 64 o) tl p ∨
        InRange (F - BitVec.ofNat 64 (S + 8)) S p) := by
      rintro (hin | hin)
      · refine hp' (.inl ?_)
        rw [inRange_iff (by rw [hDo o (by omega)]; omega), hDo o (by omega)] at hin
        rw [inRange_iff (by omega)]; omega
      · refine hp' (.inr (.inl ?_))
        rw [inRange_iff (by rw [toNat_FS hs]; omega), toNat_FS hs] at hin ⊢; omega
    rw [hso2 p hnot, hso1 p (hnF8 p hp'), h2.same p hp']

/-- **A round's stream copy**: from `730`, under `memcpy`'s contract, the machine reaches `774`
with the slot's round `D` holding `u`'s 102400 bytes (`RcPost`). -/
public theorem roundCopy_spec (hp : Placed code k) {S : Nat} (hcpy : MemcpySpec S) {m : MachineData}
    {F u base D : BitVec 64} {stride r : Nat} (h : RcOk S m F u base D stride r) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + rc2Ret) ∧
      RcPost S m st.data F u D) ⟨m, Host.addrOf (k + rcAt)⟩ :=
  (rc_part1 hp hcpy h).bind fun st1 ⟨hpc1, h1⟩ ↦ by
    obtain ⟨d1, pc1⟩ := st1
    simp only at hpc1
    subst hpc1
    exact (rc_part2 hp h h1).bind fun st2 ⟨hpc2, h2⟩ ↦ by
      obtain ⟨d2, pc2⟩ := st2
      simp only at hpc2
      subst hpc2
      exact rc_part3 hp hcpy h h2

end

end ProverAsm.Witness.X64.Tramp.Fc
