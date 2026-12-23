module

public import ProverAsm.Witness.X64.Lanes.CommitFacts
public import ProverAsm.Witness.X64.Lanes.Contract
public import ProverAsm.Runtime.LibcWitness.Heap
public import Elf.X64.Got
import Mathlib.Data.BitVec
import Mathlib.Tactic.LinearCombination

/-!
# The commit of the `lanes` closure on the machine

From `commitAt`, `run`'s `commit` copies the 512 bytes at frame offset `96` (the transposed rows)
to the destination `D`: `memcpy` of the `h` bytes up to the next 64-byte boundary, the loop of
non-temporal stores (`loop_spec`) over `bOf h` bytes, `memcpy` of the rest.

- `CommitOk`: the commit's start: the frame at RSP (`F`), the stack below for `memcpy`, the column's
  two words at `cp`, the block index at `gp`, the frame words the code reads (`v8`, `v16`, `v24`, the
  slot `s` and `gp`), the destination `D` as the code forms it, `memcpy`'s GOT slot;
- `commit_spec`: under `memcpy`'s contract, the machine reaches `call2Ret` with the destination's
  512 bytes the frame's from `96`, memory outside the destination, the stack below the frame and
  the frame words the commit writes as it was, and RSP, R13, RBP and R14 the start's.
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure1Closure1 ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (load_of_wordAt wordAt_of_byteOf)

@[expose] public section

section
variable [Kraken.Labels]

/-- **The commit's start.** -/
structure CommitOk (S' : Nat) (m : MachineData) (F cp gp R D W v8 v16 v24 : BitVec 64)
    (n s g w : Nat) : Prop where
  rsp : rspOf m = F
  stack : S' + 8 ≤ F.toNat
  top : F.toNat + 1248 ≤ 2 ^ 64
  frame : Mapped m.dmem (F - BitVec.ofNat 64 (S' + 8)) (S' + 1256)
  rax : m.regs.get64 .rax = BitVec.ofNat 64 w
  r13 : m.regs.get64 .r13 = R
  rcx : m.regs.get64 .rcx = cp
  cpW : WordAt m.dmem cp 8 W.toNat
  cpN : WordAt m.dmem (cp + 8#64) 8 n
  gpG : WordAt m.dmem gp 8 g
  f56 : WordAt m.dmem (F + 56#64) 8 gp.toNat
  f72 : WordAt m.dmem (F + 72#64) 8 s
  f8 : WordAt m.dmem (F + 8#64) 8 v8.toNat
  f16 : WordAt m.dmem (F + 16#64) 8 v16.toNat
  f24 : WordAt m.dmem (F + 24#64) 8 v24.toNat
  hD : D = ((BitVec.ofNat 64 g <<< 12) + (W + BitVec.ofNat 64 n * BitVec.ofNat 64 s * 8#64)) +
    (BitVec.ofNat 64 w <<< 9)
  hA : v16 * BitVec.ofNat 64 n + ((BitVec.ofNat 64 g <<< 12) + (W + v24)) = D + 63#64
  h8 : BitVec.ofNat 64 n * v8 = -(v16 * BitVec.ofNat 64 n)
  h24 : v24 = 63#64 + (BitVec.ofNat 64 w <<< 9)
  hR : R = F + 96#64 - (BitVec.ofNat 64 w <<< 9)
  dstM : Mapped m.dmem D 512
  dstNW : D.toNat + 512 ≤ 2 ^ 64
  cpM : Mapped m.dmem cp 16
  cpNW : cp.toNat + 16 ≤ 2 ^ 64
  gpM : Mapped m.dmem gp 8
  gpNW : gp.toNat + 8 ≤ 2 ^ 64
  frameCp : Apart (F - BitVec.ofNat 64 (S' + 8)) (S' + 1256) cp 16
  frameGp : Apart (F - BitVec.ofNat 64 (S' + 8)) (S' + 1256) gp 8
  frameD : Apart (F - BitVec.ofNat 64 (S' + 8)) (S' + 1256) D 512
  dCp : Apart D 512 cp 16
  dGp : Apart D 512 gp 8
  got : GotAt m (S' + 8) [(F, 1248), (D, 512)] ["memcpy"]
  df : m.df = false

end

end

section
variable [Kraken.Labels]

/-- The first walk's regions: the frame from 8 bytes below RSP, the column's two words, the block
index, `memcpy`'s GOT slot. -/
@[expose] public def regions1 (F cp gp : BitVec 64) : List (BitVec 64 × Nat) :=
  [(F - 8#64, fSize), (cp, 16), (gp, 8), (gotAddr "memcpy", 8)]

/-- The first walk's ghosts: RAX the word `w`, R13. -/
@[expose] public def vars1 (w : Nat) (R : BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 18 then BitVec.ofNat 64 w else if j = 30 then R else 0

end

public section

theorem mapped_shift {d : DataMem} {a : BitVec 64} {N k n : Nat} (h : Mapped d a N) (hk : k + n ≤ N) :
    Mapped d (a + BitVec.ofNat 64 k) n := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h (k + i) (by omega)

theorem frame8_eq {F : BitVec 64} {S' : Nat} (_hs : S' + 8 ≤ F.toNat) :
    F - BitVec.ofNat 64 (S' + 8) + BitVec.ofNat 64 S' = F - 8#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := F.isLt
  simp only [BitVec.toNat_ofNat]
  omega

theorem toNat_F8 {F : BitVec 64} (h : 8 ≤ F.toNat) : (F - 8#64).toNat = F.toNat - 8 := by
  rw [BitVec.toNat_sub]; have := F.isLt; simp only [BitVec.toNat_ofNat]; omega

theorem toNat_FS {F : BitVec 64} {S' : Nat} (hs : S' + 8 ≤ F.toNat) :
    (F - BitVec.ofNat 64 (S' + 8)).toNat = F.toNat - (S' + 8) := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := F.isLt; omega

theorem f8_add {F : BitVec 64} (h : 8 ≤ F.toNat) (o : Nat) :
    F - 8#64 + BitVec.ofNat 64 (o + 8) = F + BitVec.ofNat 64 o := by
  apply BitVec.eq_of_toNat_eq
  have := F.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add, toNat_F8 h, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

variable [Kraken.Labels]

set_option maxRecDepth 8000 in
theorem commit_wf1 {S' : Nat} {m : MachineData} {F cp gp R D W v8 v16 v24 : BitVec 64}
    {n s g w : Nat} (h : CommitOk S' m F cp gp R D W v8 v16 v24 n s g w) (ret : BitVec 64) :
    (c1T.env m (regions1 F cp gp) (vars1 w R) ret).WFRo := by
  have hs := h.stack
  have ht := h.top
  have hfs := toNat_FS hs
  have hf8 := toNat_F8 (show 8 ≤ F.toNat by omega)
  obtain ⟨-, hgnw, hgst, hgar⟩ := h.got.1 "memcpy" (List.mem_singleton_self _)
  have hgF := hgar (F, 1248) (by simp)
  simp only at hgF
  unfold NoWrap at hgnw
  unfold Apart at hgst hgF
  rw [h.rsp, hfs] at hgst
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro hne hb hb' ↦ ?_)
  · simp only [regions1, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · refine ⟨?_, show (F - 8#64).toNat + fSize ≤ 2 ^ 64 by rw [hf8]; simp only [fSize]; omega⟩
      have := mapped_shift h.frame (k := S') (n := fSize) (by simp only [fSize]; omega)
      rwa [frame8_eq hs] at this
    · exact ⟨h.cpM, h.cpNW⟩
    · exact ⟨h.gpM, h.gpNW⟩
    · exact ⟨h.got.mapped (List.mem_singleton_self _), hgnw⟩
  · have hr : r = 0 := by
      refine Classical.byContradiction fun h0 ↦ hro ?_
      have hlt := (List.getElem?_eq_some_iff.mp hb).1
      simp only [regions1, List.length_cons, List.length_nil] at hlt
      show r ∈ [1, 2, 3]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    subst hr
    simp only [regions1, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hcp := h.frameCp
    have hgp := h.frameGp
    unfold Apart at hcp hgp ⊢
    rw [hfs] at hcp hgp
    rw [hf8]
    rcases r' with _ | _ | _ | _ | r'
    · exact absurd rfl hne
    · simp only [regions1, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [show fSize = 1256 from rfl]
      clear hgst hgF hro hne
      omega
    · simp only [regions1, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [show fSize = 1256 from rfl]
      clear hgst hgF hro hne
      omega
    · simp only [regions1, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [show fSize = 1256 from rfl]
      clear hro hne hcp hgp
      omega
    · simp [regions1] at hb'

theorem env1_base0 (m : MachineData) (F cp gp : BitVec 64) (w : Nat) (R ret : BitVec 64) :
    (c1T.env m (regions1 F cp gp) (vars1 w R) ret).base 0 = F - 8#64 := rfl

theorem env1_mem0 (m : MachineData) (F cp gp : BitVec 64) (w : Nat) (R ret : BitVec 64) :
    (c1T.env m (regions1 F cp gp) (vars1 w R) ret).mem0 = m.dmem := rfl

/-- A frame word at the start, as the environment loads it. -/
theorem env1_load {S' : Nat} {m : MachineData} {F cp gp R D W v8 v16 v24 : BitVec 64}
    {n s g w : Nat} (h : CommitOk S' m F cp gp R D W v8 v16 v24 n s g w) (ret : BitVec 64)
    {o v : Nat} (hw : WordAt m.dmem (F + BitVec.ofNat 64 o) 8 v) :
    (c1T.env m (regions1 F cp gp) (vars1 w R) ret).load 0 (o + 8) 8 = BitVec.ofNat 64 v := by
  refine load_of_wordAt ?_
  rw [env1_base0, env1_mem0, f8_add (by have := h.stack; omega)]
  exact hw

theorem commit_match1 {S' : Nat} {m : MachineData} {F cp gp R D W v8 v16 v24 : BitVec 64}
    {n s g w : Nat} (h : CommitOk S' m F cp gp R D W v8 v16 v24 n s g w) (ret : BitVec 64) :
    Match (c1T.env m (regions1 F cp gp) (vars1 w R) ret) c1T.S m := by
  have h8 : 8 ≤ F.toNat := by have := h.stack; omega
  refine Tpl.match_of (by simp [RegionsOk, regions1, c1T, fSize]) (fun p hp ↦ ?_) (fun p hp ↦ by
    simp [c1T] at hp) (fun p hp ↦ by simp [c1T] at hp) (fun p hp ↦ ?_) (fun wr hw i hi ↦ ?_)
    (fun p hp ↦ by simp [c1T] at hp)
  · simp only [c1T, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show m.regs.get64 .rsp = (F - 8#64) + BitVec.ofInt 64 8
      rw [show m.regs.get64 .rsp = rspOf m from rfl, h.rsp]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, toNat_F8 h8]
      simp only [BitVec.ofInt_ofNat, BitVec.toNat_ofNat]
      have := F.isLt
      omega
    · exact h.rax
    · exact h.r13
    · show m.regs.get64 .rcx = cp + BitVec.ofInt 64 0
      rw [h.rcx]; simp
  · simp only [c1T, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show (Kraken.Labels.label! gotMemcpy).toBitVec = gotAddr "memcpy" + BitVec.ofInt 64 0
      simp [gotAddr, gotLabel, gotMemcpy]
    · show (c1T.env m (regions1 F cp gp) (vars1 w R) ret).load 0 (56 + 8) 8 = gp + BitVec.ofInt 64 0
      rw [env1_load h ret h.f56]
      simp
  · simp only [c1T, List.mem_singleton] at hw
    subst hw
    show m.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 (0 + i)) = _
    rw [Nat.zero_add, h.got.byte (List.mem_singleton_self _) hi]
    rfl

/-- **The destination**, as the first walk forms it. -/
theorem eval_dS1 {S' : Nat} {m : MachineData} {F cp gp R D W v8 v16 v24 : BitVec 64}
    {n s g w : Nat} (h : CommitOk S' m F cp gp R D W v8 v16 v24 n s g w) (ret : BitVec 64) :
    dS.eval (c1T.env m (regions1 F cp gp) (vars1 w R) ret) = D := by
  let env := c1T.env m (regions1 F cp gp) (vars1 w R) ret
  have hg : env.load 2 0 8 = BitVec.ofNat 64 g :=
    load_of_wordAt (by rw [show env.base 2 = gp from rfl, BitVec.add_zero]; exact h.gpG)
  have hW : env.load 1 0 8 = W := by
    rw [load_of_wordAt (by rw [show env.base 1 = cp from rfl, BitVec.add_zero]; exact h.cpW)]; simp
  have hn : env.load 1 8 8 = BitVec.ofNat 64 n :=
    load_of_wordAt (by rw [show env.base 1 = cp from rfl]; exact h.cpN)
  have hs : env.load 0 80 8 = BitVec.ofNat 64 s := env1_load h ret h.f72
  have e : dS.eval env = (env.load 2 0 8 <<< 12) + (env.load 1 0 8 + env.load 1 8 8 * env.load 0 80 8 * 8#64) +
      (BitVec.ofNat 64 w <<< 9) := by
    simp only [dS, baseS, rowS, wS9, gS', Sym.eval, BinOp.apply, low_W64, ext_W64]
    rfl
  rw [e, hg, hW, hn, hs, h.hD]

theorem env1_regions0 (m : MachineData) (F cp gp : BitVec 64) (w : Nat) (R ret : BitVec 64) :
    (c1T.env m (regions1 F cp gp) (vars1 w R) ret).regions[0]? = some (F - 8#64, fSize) := rfl

/-- A word the first walk writes in the frame. -/
theorem wordAt_w1 {S' : Nat} {m d : MachineData} {F cp gp R D W v8 v16 v24 : BitVec 64}
    {n s g w : Nat} (h : CommitOk S' m F cp gp R D W v8 v16 v24 n s g w) {ret : BitVec 64}
    (hm : Match (c1T.env m (regions1 F cp gp) (vars1 w R) ret) wC1.S0 d) {o : Nat} {v : Sym}
    (ho : o + 16 ≤ fSize) (hw : ∀ i < 8, findWrite 0 (o + 8 + i) wC1.S0.mem = some (v, i)) :
    WordAt d.dmem (F + BitVec.ofNat 64 o) 8
      (v.eval (c1T.env m (regions1 F cp gp) (vars1 w R) ret)).toNat := by
  have := hm.bytesAt_write (env1_regions0 m F cp gp w R ret) (by omega) hw
  rw [f8_add (by have := h.stack; omega)] at this
  exact wordAt_of_byteOf this

/-- After the first `memcpy`: RSP, the registers, the words the first walk wrote, the destination's
first `h` bytes the frame's from `96`, memory as it was outside them, the stack below the frame. -/
structure C1Done (S' : Nat) (m d : MachineData) (F R D W : BitVec 64) (n g : Nat) : Prop where
  rsp : rspOf d = F
  rbx : d.regs.get64 .rbx = BitVec.ofNat 64 (hOf D.toNat)
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (bOf (hOf D.toNat))
  r13 : d.regs.get64 .r13 = BitVec.ofNat 64 g <<< 12
  r15 : d.regs.get64 .r15 = BitVec.ofNat 64 n
  rbp : d.regs.get64 .rbp = m.regs.get64 .rbp
  r14 : d.regs.get64 .r14 = m.regs.get64 .r14
  f80 : WordAt d.dmem (F + 80#64) 8 W.toNat
  f672 : WordAt d.dmem (F + 672#64) 8 R.toNat
  f640 : WordAt d.dmem (F + 640#64) 8 D.toNat
  f608 : WordAt d.dmem (F + 608#64) 8 (512 - hOf D.toNat)
  head : ∀ i < hOf D.toNat, d.dmem.get? (D + BitVec.ofNat 64 i) =
    m.dmem.get? (F + 96#64 + BitVec.ofNat 64 i)
  same : SameOutside m.dmem d.dmem (fun p ↦ InRange D (hOf D.toNat) p ∨
    InRange (F - BitVec.ofNat 64 (S' + 8)) (S' + 8) p ∨ InRange (F + 80#64) 8 p ∨
    InRange (F + 608#64) 72 p)
  kept : Kept m.dmem d.dmem
  df : d.df = false

end

section
variable [Host] {k : Nat}

set_option maxRecDepth 8000 in
/-- **The commit to the first `memcpy`'s return.** -/
public theorem commit_part1 (hp : Placed code k) {S' : Nat} (hcpy : MemcpySpec S') {m : MachineData}
    {F cp gp R D W v8 v16 v24 : BitVec 64} {n s g w : Nat}
    (h : CommitOk S' m F cp gp R D W v8 v16 v24 n s g w) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + call1Ret) ∧
      C1Done S' m st.data F R D W n g) ⟨m, Host.addrOf (k + commitAt)⟩ := by
  let env := c1T.env m (regions1 F cp gp) (vars1 w R) (Host.addrOf (k + call1Ret)).toBitVec
  have hwf : env.WFRo := commit_wf1 h _
  have hs := h.stack
  have ht := h.top
  have h8 : 8 ≤ F.toNat := by omega
  have hdnw := h.dstNW
  have hfD := h.frameD
  unfold Apart at hfD
  rw [toNat_FS hs] at hfD
  have hhl := hOf_lt D.toNat
  refine walk_then hp wC1 hwf ⟨rfl, trivial⟩ rfl (commit_match1 h _) ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1, hret1⟩ := hl
  obtain ⟨hrdi, hrsi, hrdx, hrbx, hr12, hr13, hr15, hrsp, hrbp, hr14⟩ := wC1_regs
  have hD := eval_dS1 h (Host.addrOf (k + call1Ret)).toBitVec
  have e_rdi : st1.data.regs.get64 .rdi = D := (hm1.regs _ _ hrdi).trans hD
  have e_rsi : st1.data.regs.get64 .rsi = F + 96#64 := by
    rw [hm1.regs _ _ hrsi]
    show F - 8#64 + BitVec.ofInt 64 104 = _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, toNat_F8 h8, BitVec.ofInt_ofNat, BitVec.toNat_ofNat]
    omega
  have e_rdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (hOf D.toNat) :=
    (hm1.regs _ _ hrdx).trans (eval_hS hD hdnw)
  have e_rsp : rspOf st1.data = F - 8#64 := by
    rw [rspOf, hm1.regs _ _ hrsp]
    show F - 8#64 + BitVec.ofInt 64 0 = _
    simp
  -- Memory at the call: the start's outside the frame words the walk wrote and the return address.
  have hso1 : SameOutside m.dmem st1.data.dmem (fun p ↦ InRange (F - 8#64) 8 p ∨
      InRange (F + 80#64) 8 p ∨ InRange (F + 608#64) 72 p) := by
    refine (hm1.sameOutside_within hwf wC1_lim).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
    have hb' : q.1 = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> rfl
    rw [hb', env1_regions0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [toNat_F8 h8] at h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only at h1 h2
    · exact .inl (by rw [inRange_iff (by rw [toNat_F8 h8]; omega), toNat_F8 h8]; omega)
    · refine .inr (.inl ?_)
      rw [inRange_iff (by rw [BitVec.toNat_add]; simp; omega)]
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    · refine .inr (.inr ?_)
      rw [inRange_iff (by rw [BitVec.toNat_add]; simp; omega)]
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept_ro hwf
  have hF96 : (F + 96#64).toNat = F.toNat + 96 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hFS : F - BitVec.ofNat 64 (S' + 8) = F - 8#64 - BitVec.ofNat 64 S' := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_FS hs, BitVec.toNat_sub, toNat_F8 h8, BitVec.toNat_ofNat]
    have := F.isLt
    omega
  have hfr8 : Mapped m.dmem (F - 8#64) fSize := by
    have := mapped_shift h.frame (k := S') (n := fSize) (by simp only [fSize]; omega)
    rwa [frame8_eq hs] at this
  have hpre : MemcpyPre st1.data ∧ StackOk st1.data S' ∧ st1.data.df = false := by
    refine ⟨⟨⟨by omega, by rw [e_rsp, toNat_F8 h8]; omega, fun i hi ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨by rw [e_rsp, toNat_F8 h8]; omega, by rw [e_rsp, toNat_F8 h8]; omega, fun i hi ↦ ?_⟩,
      hm1.df.trans h.df⟩
    · rw [e_rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
      exact hk1 _ (hfr8 i (by simp only [fSize]; omega))
    · simp only [NativeRustcX64.reg, e_rdi, e_rdx, BitVec.toNat_ofNat]
      exact fun i hi ↦ hk1 _ (h.dstM i (by have := hOf_lt D.toNat; omega))
    · simp only [NativeRustcX64.reg, e_rsi, e_rdx, BitVec.toNat_ofNat]
      intro i hi
      have := hfr8 (104 + i) (by simp only [fSize]; omega)
      rw [show (104 + i) = (96 + i) + 8 by omega, f8_add h8, BitVec.ofNat_add, ← BitVec.add_assoc] at this
      exact hk1 _ this
    · simp only [NativeRustcX64.reg, e_rdi, e_rdx, BitVec.toNat_ofNat, NoWrap]; omega
    · simp only [NativeRustcX64.reg, e_rsi, e_rdx, BitVec.toNat_ofNat, NoWrap]; omega
    · simp only [NativeRustcX64.reg, e_rdi, e_rsi, e_rdx, BitVec.toNat_ofNat, Apart]; omega
    · simp only [NativeRustcX64.reg, e_rdi, e_rdx, e_rsp, BitVec.toNat_ofNat, Apart, toNat_F8 h8]; omega
    · rw [e_rsp, ← hFS]
      exact hk1 _ (h.frame i (by omega))
  refine (Spec.apply hcpy hpc1 hpre).mono fun st2 ⟨hpc2, hrsp2, ⟨⟨d, hpost, hsc⟩, hk2⟩, hdf2⟩ ↦ ?_
  obtain ⟨-, hby, hsd, hsv, -⟩ := hpost
  simp only [NativeRustcX64.reg, e_rdi, e_rsi, e_rdx, BitVec.toNat_ofNat] at hby hsd
  rw [Nat.mod_eq_of_lt (by omega)] at hby hsd
  have hsc' : SameOutside d st2.data.dmem (InRange (F - BitVec.ofNat 64 (S' + 8)) S') := by
    rw [hFS, ← e_rsp]; exact hsc
  -- Memory after `memcpy`: the call's but for the destination's first bytes and the stack below.
  have hso2 : SameOutside st1.data.dmem st2.data.dmem (fun p ↦ InRange D (hOf D.toNat) p ∨
      InRange (F - BitVec.ofNat 64 (S' + 8)) S' p) :=
    (hsd.trans hsc').mono fun _ h ↦ h
  have hr1 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r :=
    hsv
  have hFr : ∀ o, o + 8 ≤ 1248 → ∀ i < 8, ¬ (InRange D (hOf D.toNat) (F + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
      InRange (F - BitVec.ofNat 64 (S' + 8)) S' (F + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) := by
    intro o ho i hi hin
    have e : (F + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = F.toNat + o + i := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rcases hin with hin | hin
    · rw [inRange_iff (by omega), e] at hin; omega
    · rw [inRange_iff (by rw [toNat_FS hs]; omega), e, toNat_FS hs] at hin; omega
  have hw2 : ∀ {o v}, o + 8 ≤ 1248 → WordAt st1.data.dmem (F + BitVec.ofNat 64 o) 8 v →
      WordAt st2.data.dmem (F + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
    hw.of_agree fun i hi ↦ hso2 _ (hFr _ ho i hi)
  have hregs : ∀ r, calleeSaved r = true → wC1.S0.reg r = some (.reg r) →
      st2.data.regs.get64 r = m.regs.get64 r := fun r hc hr ↦
    (hr1 r hc).trans (hm1.regs _ _ hr)
  refine ⟨hpc2.trans hret1, ?_, ?_, ?_, ?_, ?_, hregs .rbp rfl hrbp, hregs .r14 rfl hr14, ?_, ?_, ?_,
    ?_, fun i hi ↦ ?_, ?_, fun p hp ↦ hk2 _ (hk1 _ hp), hdf2⟩
  · rw [hrsp2, e_rsp]; exact BitVec.sub_add_cancel F 8#64
  · rw [hr1 .rbx rfl, hm1.regs _ _ hrbx, eval_hS hD hdnw]
  · rw [hr1 .r12 rfl, hm1.regs _ _ hr12, eval_bS hD hdnw]
  · rw [hr1 .r13 rfl, hm1.regs _ _ hr13]
    simp only [gS', Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [load_of_wordAt (by rw [show env.base 2 = gp from rfl, BitVec.add_zero]; exact h.gpG)]
    rfl
  · rw [hr1 .r15 rfl, hm1.regs _ _ hr15]
    exact load_of_wordAt (by rw [show env.base 1 = cp from rfl]; exact h.cpN)
  · have := wordAt_w1 h hm1 (o := 80) (by simp [fSize]) wC1_w88
    rw [show (Sym.load 1 0 8).eval env = W by
      show env.load 1 0 8 = W
      rw [load_of_wordAt (by rw [show env.base 1 = cp from rfl, BitVec.add_zero]; exact h.cpW)]
      simp] at this
    exact hw2 (by decide) this
  · have := wordAt_w1 h hm1 (o := 672) (by simp [fSize]) wC1_w680
    exact hw2 (by decide) this
  · have := wordAt_w1 h hm1 (o := 640) (by simp [fSize]) wC1_w648
    rw [hD] at this
    exact hw2 (by decide) this
  · have := wordAt_w1 h hm1 (o := 608) (by simp [fSize]) wC1_w616
    rw [eval_tS hD hdnw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact hw2 (by decide) this
  · -- The destination's first bytes.
    have hDi : (D + BitVec.ofNat 64 i).toNat = D.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hsc' _ fun hin ↦ by
      rw [inRange_iff (by rw [toNat_FS hs]; omega), hDi, toNat_FS hs] at hin; omega]
    rw [hby i (by simp [NativeRustcX64.bytesOf]; omega)]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    have hmap := hk1 _ (h.frame (S' + 8 + 96 + i) (by omega))
    have ea : F - BitVec.ofNat 64 (S' + 8) + BitVec.ofNat 64 (S' + 8 + 96 + i) =
        F + 96#64 + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, toNat_FS hs, hF96, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [ea] at hmap
    have hn1 : ¬ (InRange (F - 8#64) 8 (F + 96#64 + BitVec.ofNat 64 i) ∨
        InRange (F + 80#64) 8 (F + 96#64 + BitVec.ofNat 64 i) ∨
        InRange (F + 608#64) 72 (F + 96#64 + BitVec.ofNat 64 i)) := by
      have e : (F + 96#64 + BitVec.ofNat 64 i).toNat = F.toNat + 96 + i := by
        rw [BitVec.toNat_add, hF96, BitVec.toNat_ofNat]; omega
      have e80 : (F + 80#64).toNat = F.toNat + 80 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      have e608 : (F + 608#64).toNat = F.toNat + 608 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      rintro (h' | h' | h')
      · rw [inRange_iff (by rw [toNat_F8 h8]; omega), toNat_F8 h8, e] at h'; omega
      · rw [inRange_iff (by rw [e80]; omega), e80, e] at h'; omega
      · rw [inRange_iff (by rw [e608]; omega), e608, e] at h'; omega
    rw [hso1 _ hn1]
    revert hmap
    rw [hso1 _ hn1]
    cases m.dmem.get? (F + 96#64 + BitVec.ofNat 64 i) <;> simp
  · intro p hp
    have a1 : ¬ (InRange D (hOf D.toNat) p ∨ InRange (F - BitVec.ofNat 64 (S' + 8)) S' p) := by
      rintro (h' | h')
      · exact hp (.inl h')
      · refine hp (.inr (.inl ?_))
        rw [inRange_iff (by rw [toNat_FS hs]; omega), toNat_FS hs] at h' ⊢; omega
    have a2 : ¬ (InRange (F - 8#64) 8 p ∨ InRange (F + 80#64) 8 p ∨ InRange (F + 608#64) 72 p) := by
      rintro (h' | h' | h')
      · refine hp (.inr (.inl ?_))
        rw [inRange_iff (by rw [toNat_F8 h8]; omega), toNat_F8 h8] at h'
        rw [inRange_iff (by rw [toNat_FS hs]; omega), toNat_FS hs]; omega
      · exact hp (.inr (.inr (.inl h')))
      · exact hp (.inr (.inr (.inr h')))
    rw [hso2 p a1, hso1 p a2]

end

section
variable [Kraken.Labels]

/-- The second walk's ghosts: RBX `h`, R12 the loop's bound, R13 `g << 12`, R15 `n`. -/
@[expose] public def vars2 (h B g n : Nat) (j : Nat) : BitVec 64 :=
  if j = 60 then BitVec.ofNat 64 h else if j = 61 then BitVec.ofNat 64 B
  else if j = 62 then BitVec.ofNat 64 g <<< 12 else if j = 51 then BitVec.ofNat 64 n else 0

/-- After the loop: RSP, the registers, the destination's first `h + bOf h` bytes the frame's from
`96`, the words the first walk wrote, memory as it was outside the destination, the stack below the
frame and those words. -/
public structure C2Done (S' : Nat) (m d : MachineData) (F R D : BitVec 64) : Prop where
  rsp : rspOf d = F
  rbx : d.regs.get64 .rbx = BitVec.ofNat 64 (hOf D.toNat)
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (bOf (hOf D.toNat))
  r13 : d.regs.get64 .r13 = R
  rbp : d.regs.get64 .rbp = m.regs.get64 .rbp
  r14 : d.regs.get64 .r14 = m.regs.get64 .r14
  f640 : WordAt d.dmem (F + 640#64) 8 D.toNat
  f608 : WordAt d.dmem (F + 608#64) 8 (512 - hOf D.toNat)
  head : ∀ i < hOf D.toNat + bOf (hOf D.toNat), d.dmem.get? (D + BitVec.ofNat 64 i) =
    m.dmem.get? (F + 96#64 + BitVec.ofNat 64 i)
  same : SameOutside m.dmem d.dmem (fun p ↦ InRange D 512 p ∨
    InRange (F - BitVec.ofNat 64 (S' + 8)) (S' + 8) p ∨ InRange (F + 80#64) 8 p ∨
    InRange (F + 608#64) 72 p)
  kept : Kept m.dmem d.dmem
  df : d.df = false

end

section
variable [Host] {k : Nat}

set_option maxRecDepth 8000 in
/-- **From the first `memcpy`'s return to the loop's exit.** -/
public theorem commit_part2 (hp : Placed code k) {S' : Nat} {m d : MachineData}
    {F cp gp R D W v8 v16 v24 : BitVec 64} {n s g w : Nat}
    (h : CommitOk S' m F cp gp R D W v8 v16 v24 n s g w) (h1 : C1Done S' m d F R D W n g) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + loopOut) ∧
      C2Done S' m st.data F R D) ⟨d, Host.addrOf (k + call1Ret)⟩ := by
  have hs := h.stack
  have ht := h.top
  have h8 : 8 ≤ F.toNat := by omega
  have hdnw := h.dstNW
  have hfD := h.frameD
  unfold Apart at hfD
  rw [toNat_FS hs] at hfD
  have hhl := hOf_lt D.toNat
  have hBl := bOf_le (hOf D.toNat)
  have hBg := bOf_ge hhl
  have hBm := bOf_mod (hOf D.toNat)
  let env := c2T.env d [(F - 8#64, fSize)] (vars2 (hOf D.toNat) (bOf (hOf D.toNat)) g n) 0
  have hfr8 : Mapped m.dmem (F - 8#64) fSize := by
    have := mapped_shift h.frame (k := S') (n := fSize) (by simp only [fSize]; omega)
    rwa [frame8_eq hs] at this
  have hwf : env.WFRo := by
    refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro hne hb hb' ↦ ?_)
    · simp only [List.mem_singleton] at he
      subst he
      exact ⟨fun i hi ↦ h1.kept _ (hfr8 i hi),
        show (F - 8#64).toNat + fSize ≤ 2 ^ 64 by rw [toNat_F8 h8]; simp only [fSize]; omega⟩
    · have := (List.getElem?_eq_some_iff.mp hb).1
      have := (List.getElem?_eq_some_iff.mp hb').1
      simp only [List.length_cons, List.length_nil] at *
      omega
  have hm2 : Match env c2T.S d := by
    refine Tpl.match_of (by simp [RegionsOk, c2T, fSize]) (fun p hp ↦ ?_) (fun p hp ↦ by
      simp [c2T] at hp) (fun p hp ↦ by simp [c2T] at hp) (fun p hp ↦ by simp [c2T] at hp)
      (fun wr hw ↦ by simp [c2T] at hw) (fun p hp ↦ by simp [c2T] at hp)
    simp only [c2T, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · show d.regs.get64 .rsp = (F - 8#64) + BitVec.ofInt 64 8
      rw [show d.regs.get64 .rsp = rspOf d from rfl, h1.rsp]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, toNat_F8 h8]
      simp only [BitVec.ofInt_ofNat, BitVec.toNat_ofNat]
      have := F.isLt
      omega
    · exact h1.rbx
    · exact h1.r12
    · exact h1.r13
    · exact h1.r15
  -- The frame's words at the second walk's start.
  have hfw : ∀ {o v}, o + 8 ≤ 1248 → WordAt d.dmem (F + BitVec.ofNat 64 o) 8 v →
      env.load 0 (o + 8) 8 = BitVec.ofNat 64 v := fun _ hw ↦
    load_of_wordAt (by rw [show env.base 0 = F - 8#64 from rfl, f8_add h8]; exact hw)
  have hkeep : ∀ {o v}, o + 8 ≤ 80 → WordAt m.dmem (F + BitVec.ofNat 64 o) 8 v →
      WordAt d.dmem (F + BitVec.ofNat 64 o) 8 v := by
    intro o v ho hw
    exact hw.of_agree fun i hi ↦ h1.same _ (by
      have e : (F + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = F.toNat + o + i := by
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have e80 : (F + 80#64).toNat = F.toNat + 80 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      have e608 : (F + 608#64).toNat = F.toNat + 608 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      rintro (h' | h' | h' | h')
      · rw [inRange_iff (by omega), e] at h'; omega
      · rw [inRange_iff (by rw [toNat_FS hs]; omega), e, toNat_FS hs] at h'; omega
      · rw [inRange_iff (by rw [e80]; omega), e80, e] at h'; omega
      · rw [inRange_iff (by rw [e608]; omega), e608, e] at h'; omega)
  have l16 : env.load 0 24 8 = v16 := by
    rw [hfw (o := 16) (by decide) (hkeep (by decide) h.f16)]; simp
  have l24 : env.load 0 32 8 = v24 := by
    rw [hfw (o := 24) (by decide) (hkeep (by decide) h.f24)]; simp
  have l8 : env.load 0 16 8 = v8 := by
    rw [hfw (o := 8) (by decide) (hkeep (by decide) h.f8)]; simp
  have l80 : env.load 0 88 8 = W := by
    rw [hfw (o := 80) (by decide) h1.f80]; simp
  have l672 : env.load 0 680 8 = R := by
    rw [hfw (o := 672) (by decide) h1.f672]; simp
  -- The aligned destination and its source.
  have eA : aS.eval env = D + BitVec.ofNat 64 (hOf D.toNat) := by
    have e : aS.eval env = (v16 * BitVec.ofNat 64 n + ((BitVec.ofNat 64 g <<< 12) + (W + v24))) &&&
        BitVec.ofNat 64 M64 := by
      simp only [aS, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [l16, l80, l24]
      rfl
    rw [e, h.hA]
    apply BitVec.eq_of_toNat_eq
    rw [and_m64, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := hOf_eq D.toNat
    simp only [Nat.reducePow] at *
    omega
  have eSv : svS.eval env = F + 96#64 + BitVec.ofNat 64 (hOf D.toNat) := by
    have e : svS.eval env = R + ((aS.eval env + BitVec.ofNat 64 n * v8 - W) - (BitVec.ofNat 64 g <<< 12)) := by
      simp only [svS, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [l672, l8, l80]
      rfl
    rw [e, eA, h.h8, h.hR]
    have hA := h.hA
    rw [h.h24] at hA
    linear_combination -hA
  refine walk_then hp wC2 hwf ⟨trivial, trivial⟩ rfl hm2 ⟨fun st3 hl ↦ ?_, trivial⟩
  obtain ⟨hm3, -, hpc3⟩ := hl
  obtain ⟨hrax, hr15, hrcx, hr12, hrbx, hr13, hrsp, hrbp, hr14, hmem⟩ := wC2_regs
  have hd3 : st3.data.dmem = d.dmem := hm3.dmem_eq_ro hwf hmem
  have e_rsp : rspOf st3.data = F := by
    rw [rspOf, hm3.regs _ _ hrsp]
    show F - 8#64 + BitVec.ofInt 64 8 = F
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, toNat_F8 h8]
    simp only [BitVec.ofInt_ofNat, BitVec.toNat_ofNat]
    have := F.isLt
    omega
  have hAn : (D + BitVec.ofNat 64 (hOf D.toNat)).toNat = D.toNat + hOf D.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hSn : (F + 96#64 + BitVec.ofNat 64 (hOf D.toNat)).toNat = F.toNat + 96 + hOf D.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [BitVec.toNat_ofNat]; omega
  have hloop : LoopOk st3.data (D + BitVec.ofNat 64 (hOf D.toNat)) (F + 96#64 + BitVec.ofNat 64 (hOf D.toNat))
      (bOf (hOf D.toNat)) 0 := by
    refine ⟨(hm3.regs _ _ hrax).trans eA, (hm3.regs _ _ hr15).trans eSv, hm3.regs _ _ hr12,
      hm3.regs _ _ hrcx, by omega, hBm, rfl, by omega, by rw [hAn]; exact hOf_mod _, fun i hi ↦ ?_,
      ?_, fun i hi ↦ ?_, ?_, ?_⟩
    · rw [hd3, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h1.kept _ (h.dstM _ (by omega))
    · rw [BitVec.add_zero, hAn]; omega
    · rw [hd3]
      have := hfr8 (104 + hOf D.toNat + i) (by simp only [fSize]; omega)
      rw [show 104 + hOf D.toNat + i = 96 + hOf D.toNat + i + 8 by omega, f8_add h8] at this
      rw [BitVec.add_zero, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
        show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, ← BitVec.ofNat_add,
        ← Nat.add_assoc]
      exact h1.kept _ this
    · rw [BitVec.add_zero, hSn]; omega
    · unfold Apart
      rw [BitVec.add_zero, BitVec.add_zero, hAn, hSn]
      omega
  obtain ⟨d3, pc3⟩ := st3
  simp only [Stop.Ok] at hpc3
  subst hpc3
  refine (loop_spec hp (bOf (hOf D.toNat) / 64 - 1) (by omega) hloop).mono fun st4 hst4 ↦ ?_
  obtain ⟨hpc4, hby4, hso4, hr4, hk4, hdf4⟩ := hst4
  simp only [Nat.sub_zero, BitVec.add_zero] at hby4 hso4
  simp only at hd3 e_rsp hm3
  have hInA : ∀ p, InRange (D + BitVec.ofNat 64 (hOf D.toNat)) (bOf (hOf D.toNat)) p → InRange D 512 p := by
    intro p hp'
    rw [inRange_iff (by rw [hAn]; omega), hAn] at hp'
    rw [inRange_iff (by omega)]; omega
  have hrk : ∀ r, r ≠ .rcx → r ≠ .rdx → wC2.S0.reg r = some (.reg r) →
      st4.data.regs.get64 r = d.regs.get64 r := fun r h1' h2' hr ↦
    (hr4 r h1' h2').trans (hm3.regs _ _ hr)
  have hfr : ∀ {o v}, o + 8 ≤ 1248 → WordAt d.dmem (F + BitVec.ofNat 64 o) 8 v →
      WordAt st4.data.dmem (F + BitVec.ofNat 64 o) 8 v := by
    intro o v ho hw
    refine hw.of_agree fun i hi ↦ ?_
    rw [hso4 _ fun hin ↦ ?_, hd3]
    have e : (F + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = F.toNat + o + i := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have := hInA _ hin
    rw [inRange_iff (by omega), e] at this
    omega
  refine ⟨hpc4, ?_, ?_, ?_, ?_, ?_, ?_, hfr (by decide) h1.f640, hfr (by decide) h1.f608,
    fun i hi ↦ ?_, fun p hp' ↦ ?_, fun p hp' ↦ hk4 _ (by rw [hd3]; exact h1.kept _ hp'),
    hdf4.trans (hm3.df.trans h1.df)⟩
  · rw [rspOf, hr4 .rsp (by decide) (by decide)]; exact e_rsp
  · rw [hr4 .rbx (by decide) (by decide), hm3.regs _ _ hrbx]; rfl
  · rw [hr4 .r12 (by decide) (by decide), hm3.regs _ _ hr12]; rfl
  · rw [hr4 .r13 (by decide) (by decide), hm3.regs _ _ hr13]; exact l672
  · rw [hrk .rbp (by decide) (by decide) hrbp]; exact h1.rbp
  · rw [hrk .r14 (by decide) (by decide) hr14]; exact h1.r14
  · by_cases hih : i < hOf D.toNat
    · rw [hso4 _ fun hin ↦ ?_, hd3]
      · exact h1.head i hih
      · rw [inRange_iff (by rw [hAn]; omega), hAn, BitVec.toNat_add, BitVec.toNat_ofNat] at hin
        omega
    · have := hby4 (i - hOf D.toNat) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show hOf D.toNat + (i - hOf D.toNat) = i by omega,
        BitVec.add_assoc, ← BitVec.ofNat_add, show hOf D.toNat + (i - hOf D.toNat) = i by omega,
        hd3] at this
      rw [this]
      refine h1.same _ ?_
      have e : (F + 96#64 + BitVec.ofNat 64 i).toNat = F.toNat + 96 + i := by
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [BitVec.toNat_ofNat]; omega
      have e80 : (F + 80#64).toNat = F.toNat + 80 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      have e608 : (F + 608#64).toNat = F.toNat + 608 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      rintro (h' | h' | h' | h')
      · rw [inRange_iff (by omega), e] at h'; omega
      · rw [inRange_iff (by rw [toNat_FS hs]; omega), e, toNat_FS hs] at h'; omega
      · rw [inRange_iff (by rw [e80]; omega), e80, e] at h'; omega
      · rw [inRange_iff (by rw [e608]; omega), e608, e] at h'; omega
  · rw [hso4 p fun hin ↦ hp' (.inl (hInA _ hin)), hd3]
    exact h1.same p fun hin ↦ hp' (hin.elim (fun h' ↦ .inl (by
      rw [inRange_iff (by omega)] at h' ⊢; omega)) .inr)

end

section
variable [Kraken.Labels]

/-- The third walk's regions: the frame from 8 bytes below RSP, `memcpy`'s GOT slot. -/
@[expose] public def regions3 (F : BitVec 64) : List (BitVec 64 × Nat) :=
  [(F - 8#64, fSize), (gotAddr "memcpy", 8)]

/-- The third walk's ghosts: RBX `h`, R12 the loop's bound. -/
@[expose] public def vars3 (h B : Nat) (j : Nat) : BitVec 64 :=
  if j = 60 then BitVec.ofNat 64 h else if j = 61 then BitVec.ofNat 64 B else 0

/-- **After the commit**: RSP, R13, RBP and R14; the destination's 512 bytes the start's frame
bytes from `96`; memory as it was outside the destination, the stack below the frame and the frame
words the commit writes. -/
public structure CommitDone (S' : Nat) (m d : MachineData) (F R D : BitVec 64) : Prop where
  rsp : rspOf d = F
  r13 : d.regs.get64 .r13 = R
  rbp : d.regs.get64 .rbp = m.regs.get64 .rbp
  r14 : d.regs.get64 .r14 = m.regs.get64 .r14
  bytes : ∀ i < 512, d.dmem.get? (D + BitVec.ofNat 64 i) = m.dmem.get? (F + 96#64 + BitVec.ofNat 64 i)
  same : SameOutside m.dmem d.dmem (fun p ↦ InRange D 512 p ∨
    InRange (F - BitVec.ofNat 64 (S' + 8)) (S' + 8) p ∨ InRange (F + 80#64) 8 p ∨
    InRange (F + 608#64) 72 p)
  kept : Kept m.dmem d.dmem
  df : d.df = false

/-- At the second `memcpy`'s call (`d5`, from `d` after the loop): its arguments, the rest of the
destination after the `h + bOf h` bytes copied and the frame's bytes for it; RSP at the return
address; R13, RBP and R14 as after the loop; memory as after the loop but for the return address. -/
public structure C3Call (d d5 : MachineData) (F D : BitVec 64) : Prop where
  rdi : d5.regs.get64 .rdi = D + BitVec.ofNat 64 (hOf D.toNat + bOf (hOf D.toNat))
  rsi : d5.regs.get64 .rsi = F + 96#64 + BitVec.ofNat 64 (hOf D.toNat + bOf (hOf D.toNat))
  rdx : d5.regs.get64 .rdx = BitVec.ofNat 64 (512 - hOf D.toNat - bOf (hOf D.toNat))
  rsp : rspOf d5 = F - 8#64
  r13 : d5.regs.get64 .r13 = d.regs.get64 .r13
  rbp : d5.regs.get64 .rbp = d.regs.get64 .rbp
  r14 : d5.regs.get64 .r14 = d.regs.get64 .r14
  kept : Kept d.dmem d5.dmem
  same : SameOutside d.dmem d5.dmem (InRange (F - 8#64) 8)
  df : d5.df = false

end

public section

/-- An address away from the destination, the stack below the frame and the frame words the commit
writes is none of them. -/
theorem not_commitW {S' : Nat} {F D p : BitVec 64} (hs : S' + 8 ≤ F.toNat)
    (ht : F.toNat + 1248 ≤ 2 ^ 64) (hdnw : D.toNat + 512 ≤ 2 ^ 64)
    (h1 : p.toNat < D.toNat ∨ D.toNat + 512 ≤ p.toNat)
    (h2 : p.toNat < F.toNat - (S' + 8) ∨ F.toNat ≤ p.toNat)
    (h3 : p.toNat < F.toNat + 80 ∨ F.toNat + 88 ≤ p.toNat)
    (h4 : p.toNat < F.toNat + 608 ∨ F.toNat + 680 ≤ p.toNat) :
    ¬ (InRange D 512 p ∨ InRange (F - BitVec.ofNat 64 (S' + 8)) (S' + 8) p ∨
      InRange (F + 80#64) 8 p ∨ InRange (F + 608#64) 72 p) := by
  have e80 : (F + 80#64).toNat = F.toNat + 80 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have e608 : (F + 608#64).toNat = F.toNat + 608 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  rintro (h' | h' | h' | h')
  · rw [inRange_iff (by omega)] at h'; omega
  · rw [inRange_iff (by rw [toNat_FS hs]; omega), toNat_FS hs] at h'; omega
  · rw [inRange_iff (by rw [e80]; omega), e80] at h'; omega
  · rw [inRange_iff (by rw [e608]; omega), e608] at h'; omega

/-- The `512 - q` bytes from `D + q` are among the destination's last `512 - q`. -/
theorem inRange_rest {D p : BitVec 64} {q : Nat} (hq : q ≤ 512) (hdnw : D.toNat + 512 ≤ 2 ^ 64)
    (hin : InRange (D + BitVec.ofNat 64 q) (512 - q) p) :
    D.toNat + q ≤ p.toNat ∧ p.toNat < D.toNat + 512 := by
  rcases Nat.eq_zero_or_pos (512 - q) with h0 | h0
  · rw [h0] at hin; unfold InRange at hin; omega
  · have e : (D + BitVec.ofNat 64 q).toNat = D.toNat + q := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := q) (by omega)]; omega
    rw [inRange_iff (by omega), e] at hin
    omega

theorem frameS_eq {F : BitVec 64} {S' : Nat} (hs : S' + 8 ≤ F.toNat) :
    F - BitVec.ofNat 64 (S' + 8) = F - 8#64 - BitVec.ofNat 64 S' := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_FS hs, BitVec.toNat_sub, toNat_F8 (by omega), BitVec.toNat_ofNat]
  have := F.isLt
  omega

/-- Memory after the second `memcpy` (`d6`, from `d6'` before its scratch stack): as after the loop
(`d`) away from the stack below the frame and the destination's bytes from `h + bOf h`. -/
theorem commit_keep3 {S' : Nat} {d d5 : MachineData} {d6' d6 : DataMem} {F D p : BitVec 64}
    (hs : S' + 8 ≤ F.toNat) (ht : F.toNat + 1248 ≤ 2 ^ 64) (hdnw : D.toNat + 512 ≤ 2 ^ 64)
    (hc : C3Call d d5 F D)
    (hsd : SameOutside d5.dmem d6' (InRange (D + BitVec.ofNat 64 (hOf D.toNat + bOf (hOf D.toNat)))
      (512 - hOf D.toNat - bOf (hOf D.toNat))))
    (hsc : SameOutside d6' d6 (InRange (F - BitVec.ofNat 64 (S' + 8)) S'))
    (h1 : p.toNat < F.toNat - (S' + 8) ∨ F.toNat ≤ p.toNat)
    (h2 : p.toNat < D.toNat + (hOf D.toNat + bOf (hOf D.toNat)) ∨ D.toNat + 512 ≤ p.toNat) :
    d6.get? p = d.dmem.get? p := by
  have hhl := hOf_lt D.toNat
  have hBl := bOf_le (hOf D.toNat)
  have h8 : 8 ≤ F.toNat := by omega
  rw [hsc p ?_, hsd p ?_, hc.same p ?_]
  · rw [inRange_iff (by rw [toNat_F8 h8]; omega), toNat_F8 h8]; omega
  · intro hin
    rw [Nat.sub_sub] at hin
    have := inRange_rest (by omega) hdnw hin
    omega
  · rw [inRange_iff (by rw [toNat_FS hs]; omega), toNat_FS hs]; omega

variable [Kraken.Labels]

/-- `memcpy`'s GOT slot after the loop. -/
theorem commit_got3 {S' : Nat} {m d : MachineData} {F cp gp R D W v8 v16 v24 : BitVec 64}
    {n s g w : Nat} (h : CommitOk S' m F cp gp R D W v8 v16 v24 n s g w) (h2 : C2Done S' m d F R D)
    {i : Nat} (hi : i < 8) :
    d.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) =
      some (Sym.byteOf (Kraken.Labels.label! "memcpy").toBitVec i) := by
  have hs := h.stack
  have ht := h.top
  obtain ⟨-, hgnw, hgst, hgar⟩ := h.got.1 "memcpy" (List.mem_singleton_self _)
  have hgF := hgar (F, 1248) (by simp)
  have hgD := hgar (D, 512) (by simp)
  simp only at hgF hgD
  unfold NoWrap at hgnw
  unfold Apart at hgst hgF hgD
  rw [h.rsp, toNat_FS hs] at hgst
  have e : (gotAddr "memcpy" + BitVec.ofNat 64 i).toNat = (gotAddr "memcpy").toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [h2.same _ (not_commitW hs ht h.dstNW (by omega) (by omega) (by omega) (by omega)),
    h.got.byte (List.mem_singleton_self _) hi]

set_option maxRecDepth 8000 in
theorem commit_wf3 {S' : Nat} {m d : MachineData} {F cp gp R D W v8 v16 v24 : BitVec 64}
    {n s g w : Nat} (h : CommitOk S' m F cp gp R D W v8 v16 v24 n s g w) (h2 : C2Done S' m d F R D)
    (ret : BitVec 64) :
    (c3T.env d (regions3 F) (vars3 (hOf D.toNat) (bOf (hOf D.toNat))) ret).WFRo := by
  have hs := h.stack
  have ht := h.top
  have h8 : 8 ≤ F.toNat := by omega
  obtain ⟨-, hgnw, hgst, hgar⟩ := h.got.1 "memcpy" (List.mem_singleton_self _)
  have hgF := hgar (F, 1248) (by simp)
  simp only at hgF
  unfold NoWrap at hgnw
  unfold Apart at hgst hgF
  rw [h.rsp, toNat_FS hs] at hgst
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro hne hb hb' ↦ ?_)
  · simp only [regions3, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · have hfr8 := mapped_shift h.frame (k := S') (n := fSize) (by simp only [fSize]; omega)
      rw [frame8_eq hs] at hfr8
      exact ⟨fun i hi ↦ h2.kept _ (hfr8 i hi),
        show (F - 8#64).toNat + fSize ≤ 2 ^ 64 by rw [toNat_F8 h8]; simp only [fSize]; omega⟩
    · exact ⟨fun i hi ↦ by rw [commit_got3 h h2 hi]; rfl, hgnw⟩
  · have hr : r = 0 := by
      refine Classical.byContradiction fun h0 ↦ hro ?_
      have hlt := (List.getElem?_eq_some_iff.mp hb).1
      simp only [regions3, List.length_cons, List.length_nil] at hlt
      show r ∈ [1]
      simp only [List.mem_singleton]
      omega
    subst hr
    simp only [regions3, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rcases r' with _ | _ | r'
    · exact absurd rfl hne
    · simp only [regions3, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      unfold Apart
      rw [toNat_F8 h8, show fSize = 1256 from rfl]
      omega
    · simp [regions3] at hb'

set_option maxRecDepth 8000 in
theorem commit_match3 {S' : Nat} {m d : MachineData} {F cp gp R D W v8 v16 v24 : BitVec 64}
    {n s g w : Nat} (h : CommitOk S' m F cp gp R D W v8 v16 v24 n s g w) (h2 : C2Done S' m d F R D)
    (ret : BitVec 64) :
    Match (c3T.env d (regions3 F) (vars3 (hOf D.toNat) (bOf (hOf D.toNat))) ret) c3T.S d := by
  have h8 : 8 ≤ F.toNat := by have := h.stack; omega
  refine Tpl.match_of (by simp [RegionsOk, regions3, c3T, fSize]) (fun p hp ↦ ?_) (fun p hp ↦ by
    simp [c3T] at hp) (fun p hp ↦ by simp [c3T] at hp) (fun p hp ↦ ?_) (fun wr hw i hi ↦ ?_)
    (fun p hp ↦ by simp [c3T] at hp)
  · simp only [c3T, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show d.regs.get64 .rsp = (F - 8#64) + BitVec.ofInt 64 8
      rw [show d.regs.get64 .rsp = rspOf d from rfl, h2.rsp]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, toNat_F8 h8]
      simp only [BitVec.ofInt_ofNat, BitVec.toNat_ofNat]
      have := F.isLt
      omega
    · exact h2.rbx
    · exact h2.r12
  · simp only [c3T, List.mem_singleton] at hp
    subst hp
    show (Kraken.Labels.label! gotMemcpy).toBitVec = gotAddr "memcpy" + BitVec.ofInt 64 0
    simp [gotAddr, gotLabel, gotMemcpy]
  · simp only [c3T, List.mem_singleton] at hw
    subst hw
    show d.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 (0 + i)) = _
    rw [Nat.zero_add, commit_got3 h h2 hi]
    rfl

/-- **The third walk's leaf** is the second `memcpy`'s call. -/
theorem commit_call3 {S' : Nat} {m d d5 : MachineData} {F cp gp R D W v8 v16 v24 : BitVec 64}
    {n s g w : Nat} (h : CommitOk S' m F cp gp R D W v8 v16 v24 n s g w) (h2 : C2Done S' m d F R D)
    {ret : BitVec 64}
    (hm5 : Match (c3T.env d (regions3 F) (vars3 (hOf D.toNat) (bOf (hOf D.toNat))) ret) wC3.S0 d5) :
    C3Call d d5 F D := by
  have hs := h.stack
  have ht := h.top
  have h8 : 8 ≤ F.toNat := by omega
  have hhl := hOf_lt D.toNat
  have hBl := bOf_le (hOf D.toNat)
  have hBm := bOf_mod (hOf D.toNat)
  have htl := bOf_tail hhl
  let env := c3T.env d (regions3 F) (vars3 (hOf D.toNat) (bOf (hOf D.toNat))) ret
  have hwf : env.WFRo := commit_wf3 h h2 ret
  obtain ⟨hrdi, hrsi, hrdx, hrsp, hr13, hrbp, hr14, hmem⟩ := wC3_regs
  have hfw : ∀ {o v}, o + 8 ≤ 1248 → WordAt d.dmem (F + BitVec.ofNat 64 o) 8 v →
      env.load 0 (o + 8) 8 = BitVec.ofNat 64 v := fun _ hw ↦
    load_of_wordAt (by rw [show env.base 0 = F - 8#64 from rfl, f8_add h8]; exact hw)
  have l640 : env.load 0 648 8 = D := by rw [hfw (o := 640) (by decide) h2.f640]; simp
  have l608 : env.load 0 616 8 = BitVec.ofNat 64 (512 - hOf D.toNat) :=
    hfw (o := 608) (by decide) h2.f608
  have eor : orS.eval env = BitVec.ofNat 64 (hOf D.toNat + bOf (hOf D.toNat)) := by
    simp only [orS, Sym.eval, BinOp.apply, low_W64, ext_W64]
    show BitVec.ofNat 64 (bOf (hOf D.toNat)) ||| BitVec.ofNat 64 (hOf D.toNat) = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      or_eq_add hBm hhl, Nat.add_comm]
  refine ⟨?_, ?_, ?_, ?_, hm5.regs _ _ hr13, hm5.regs _ _ hrbp, hm5.regs _ _ hr14, hm5.kept_ro hwf,
    ?_, hm5.df.trans h2.df⟩
  · rw [hm5.regs _ _ hrdi]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [eor, l640, BitVec.add_comm]
  · rw [hm5.regs _ _ hrsi]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [eor]
    show BitVec.ofNat 64 96 + (F - 8#64 + BitVec.ofInt 64 8 + _) = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      toNat_F8 h8]
    simp only [BitVec.toNat_ofNat, BitVec.ofInt_ofNat]
    omega
  · rw [hm5.regs _ _ hrdx]
    simp only [Sym.eval, BinOp.apply]
    rw [l608]
    apply BitVec.eq_of_toNat_eq
    rw [Sym.ext, BitVec.toNat_setWidth, BitVec.toNat_and, Sym.low, Sym.low, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Width.bits]
    rw [show (63 % 2 ^ 64 % 2 ^ 32 : Nat) = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · rw [rspOf, hm5.regs _ _ hrsp]
    show F - 8#64 + BitVec.ofInt 64 0 = _
    simp
  · refine (hm5.sameOutside_ro hwf).mono fun a ⟨wr, hw, b, sz, hb, h1, h2⟩ ↦ ?_
    rw [hmem] at hw
    simp only [List.mem_singleton] at hw
    subst hw
    simp only at hb h1 h2
    rw [show env.regions[0]? = some (F - 8#64, fSize) from rfl, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [inRange_iff (by rw [toNat_F8 h8]; omega), toNat_F8 h8]
    rw [toNat_F8 h8] at h1 h2
    omega

/-- **The second `memcpy`'s precondition.** -/
theorem commit_pre3 {S' : Nat} {m d d5 : MachineData} {F cp gp R D W v8 v16 v24 : BitVec 64}
    {n s g w : Nat} (h : CommitOk S' m F cp gp R D W v8 v16 v24 n s g w) (h2 : C2Done S' m d F R D)
    (hc : C3Call d d5 F D) : MemcpyPre d5 ∧ StackOk d5 S' ∧ d5.df = false := by
  have hs := h.stack
  have ht := h.top
  have h8 : 8 ≤ F.toNat := by omega
  have hdnw := h.dstNW
  have hfD := h.frameD
  unfold Apart at hfD
  rw [toNat_FS hs] at hfD
  have hhl := hOf_lt D.toNat
  have hBl := bOf_le (hOf D.toNat)
  have hfr8 : Mapped m.dmem (F - 8#64) fSize := by
    have := mapped_shift h.frame (k := S') (n := fSize) (by simp only [fSize]; omega)
    rwa [frame8_eq hs] at this
  have hq : hOf D.toNat + bOf (hOf D.toNat) ≤ 512 := by omega
  -- The rest's destination: its address, when it has bytes.
  have hDq0 : (D + BitVec.ofNat 64 (hOf D.toNat + bOf (hOf D.toNat))).toNat =
      (D.toNat + (hOf D.toNat + bOf (hOf D.toNat))) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := hOf D.toNat + bOf (hOf D.toNat)) (by omega)]
  have hSq : (F + 96#64 + BitVec.ofNat 64 (hOf D.toNat + bOf (hOf D.toNat))).toNat =
      F.toNat + 96 + (hOf D.toNat + bOf (hOf D.toNat)) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hk5 := hc.kept
  refine ⟨⟨⟨by omega, by rw [hc.rsp, toNat_F8 h8]; omega, fun i hi ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨by rw [hc.rsp, toNat_F8 h8]; omega, by rw [hc.rsp, toNat_F8 h8]; omega, fun i hi ↦ ?_⟩, hc.df⟩
  · rw [hc.rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
    exact hk5 _ (h2.kept _ (hfr8 i (by simp only [fSize]; omega)))
  · simp only [NativeRustcX64.reg, hc.rdi, hc.rdx, BitVec.toNat_ofNat]
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hk5 _ (h2.kept _ (h.dstM _ (by omega)))
  · simp only [NativeRustcX64.reg, hc.rsi, hc.rdx, BitVec.toNat_ofNat]
    intro i hi
    have := hfr8 (104 + (hOf D.toNat + bOf (hOf D.toNat)) + i) (by simp only [fSize]; omega)
    rw [show 104 + (hOf D.toNat + bOf (hOf D.toNat)) + i =
      (96 + ((hOf D.toNat + bOf (hOf D.toNat)) + i)) + 8 by omega, f8_add h8, BitVec.ofNat_add,
      ← BitVec.add_assoc, BitVec.ofNat_add, ← BitVec.add_assoc] at this
    exact hk5 _ (h2.kept _ this)
  · simp only [NativeRustcX64.reg, hc.rdi, hc.rdx, BitVec.toNat_ofNat, NoWrap, hDq0]
    omega
  · simp only [NativeRustcX64.reg, hc.rsi, hc.rdx, BitVec.toNat_ofNat, NoWrap, hSq]; omega
  · simp only [NativeRustcX64.reg, hc.rdi, hc.rsi, hc.rdx, BitVec.toNat_ofNat, Apart, hSq, hDq0]
    omega
  · simp only [NativeRustcX64.reg, hc.rdi, hc.rdx, hc.rsp, BitVec.toNat_ofNat, Apart, toNat_F8 h8,
      hDq0]
    omega
  · rw [hc.rsp, ← frameS_eq hs]
    exact hk5 _ (h2.kept _ (h.frame i (by omega)))

/-- **The destination after the second `memcpy`**: the frame's bytes from `96`. -/
theorem commit_bytes3 {S' : Nat} {m d d5 : MachineData} {d6' d6 : DataMem}
    {F cp gp R D W v8 v16 v24 : BitVec 64} {n s g w : Nat}
    (h : CommitOk S' m F cp gp R D W v8 v16 v24 n s g w) (h2 : C2Done S' m d F R D)
    (hc : C3Call d d5 F D)
    (hby : BytesAt d6' (D + BitVec.ofNat 64 (hOf D.toNat + bOf (hOf D.toNat)))
      (NativeRustcX64.bytesOf d5.dmem (F + 96#64 + BitVec.ofNat 64 (hOf D.toNat + bOf (hOf D.toNat)))
        (512 - hOf D.toNat - bOf (hOf D.toNat))))
    (hsd : SameOutside d5.dmem d6' (InRange (D + BitVec.ofNat 64 (hOf D.toNat + bOf (hOf D.toNat)))
      (512 - hOf D.toNat - bOf (hOf D.toNat))))
    (hsc : SameOutside d6' d6 (InRange (F - BitVec.ofNat 64 (S' + 8)) S'))
    {i : Nat} (hi : i < 512) :
    d6.get? (D + BitVec.ofNat 64 i) = m.dmem.get? (F + 96#64 + BitVec.ofNat 64 i) := by
  have hs := h.stack
  have ht := h.top
  have h8 : 8 ≤ F.toNat := by omega
  have hdnw := h.dstNW
  have hfD := h.frameD
  unfold Apart at hfD
  rw [toNat_FS hs] at hfD
  have hhl := hOf_lt D.toNat
  have hBl := bOf_le (hOf D.toNat)
  have hDi : (D + BitVec.ofNat 64 i).toNat = D.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hFi : (F + 96#64 + BitVec.ofNat 64 i).toNat = F.toNat + 96 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  by_cases hiq : i < hOf D.toNat + bOf (hOf D.toNat)
  · rw [commit_keep3 hs ht hdnw hc hsd hsc (by rw [hDi]; omega) (by rw [hDi]; omega)]
    exact h2.head i hiq
  -- The rest: `memcpy`'s copy of the frame's bytes, as they were at the start.
  have hiq' : hOf D.toNat + bOf (hOf D.toNat) + (i - (hOf D.toNat + bOf (hOf D.toNat))) = i := by
    omega
  rw [hsc _ fun hin ↦ by
    rw [inRange_iff (by rw [toNat_FS hs]; omega), hDi, toNat_FS hs] at hin; omega]
  have hj := hby (i - (hOf D.toNat + bOf (hOf D.toNat))) (by simp [NativeRustcX64.bytesOf]; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hiq'] at hj
  rw [hj]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [BitVec.add_assoc (F + 96#64), ← BitVec.ofNat_add, hiq']
  have hmap := h.frame (S' + 8 + 96 + i) (by omega)
  have ea : F - BitVec.ofNat 64 (S' + 8) + BitVec.ofNat 64 (S' + 8 + 96 + i) =
      F + 96#64 + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hFi, toNat_FS hs, BitVec.toNat_ofNat]
    omega
  rw [ea] at hmap
  have hn5 : ¬ InRange (F - 8#64) 8 (F + 96#64 + BitVec.ofNat 64 i) := fun hin ↦ by
    rw [inRange_iff (by rw [toNat_F8 h8]; omega), toNat_F8 h8, hFi] at hin; omega
  rw [hc.same _ hn5, h2.same _ (not_commitW hs ht hdnw (by rw [hFi]; omega) (by rw [hFi]; omega)
    (by rw [hFi]; omega) (by rw [hFi]; omega))]
  revert hmap
  cases m.dmem.get? (F + 96#64 + BitVec.ofNat 64 i) <;> simp

/-- **After the second `memcpy`.** -/
theorem commit_done3 {S' : Nat} {m d d5 d6 : MachineData} {F cp gp R D W v8 v16 v24 : BitVec 64}
    {n s g w : Nat} (h : CommitOk S' m F cp gp R D W v8 v16 v24 n s g w) (h2 : C2Done S' m d F R D)
    (hc : C3Call d d5 F D) (hrsp6 : rspOf d6 = rspOf d5 + 8#64)
    (hpost : UpToScratch S' MemcpyPost d5 d6) (hdf6 : d6.df = false) :
    CommitDone S' m d6 F R D := by
  have hs := h.stack
  have ht := h.top
  have hdnw := h.dstNW
  have hhl := hOf_lt D.toNat
  have hBl := bOf_le (hOf D.toNat)
  obtain ⟨⟨d6', hpost, hsc⟩, hk6⟩ := hpost
  obtain ⟨-, hby, hsd, hsv, -⟩ := hpost
  simp only [NativeRustcX64.reg, hc.rdi, hc.rsi, hc.rdx, BitVec.toNat_ofNat] at hby hsd
  rw [Nat.mod_eq_of_lt (by omega)] at hby hsd
  have hsc' : SameOutside d6' d6.dmem (InRange (F - BitVec.ofNat 64 (S' + 8)) S') := by
    rw [frameS_eq hs, ← hc.rsp]; exact hsc
  refine ⟨?_, ?_, ?_, ?_, fun i hi ↦ commit_bytes3 h h2 hc hby hsd hsc' hi, fun p hp ↦ ?_,
    fun p hp ↦ hk6 _ (hc.kept _ (h2.kept _ hp)), hdf6⟩
  · rw [hrsp6, hc.rsp]; exact BitVec.sub_add_cancel F 8#64
  · rw [show d6.regs.get64 .r13 = d5.regs.get64 .r13 from hsv .r13 rfl, hc.r13]; exact h2.r13
  · rw [show d6.regs.get64 .rbp = d5.regs.get64 .rbp from hsv .rbp rfl, hc.rbp]; exact h2.rbp
  · rw [show d6.regs.get64 .r14 = d5.regs.get64 .r14 from hsv .r14 rfl, hc.r14]; exact h2.r14
  · have hp1 : p.toNat < F.toNat - (S' + 8) ∨ F.toNat ≤ p.toNat := by
      by_contra hc'
      exact hp (.inr (.inl (by rw [inRange_iff (by rw [toNat_FS hs]; omega), toNat_FS hs]; omega)))
    have hp2 : p.toNat < D.toNat + (hOf D.toNat + bOf (hOf D.toNat)) ∨ D.toNat + 512 ≤ p.toNat := by
      by_contra hc'
      exact hp (.inl (by rw [inRange_iff (by omega)]; omega))
    rw [commit_keep3 hs ht hdnw hc hsd hsc' hp1 hp2, h2.same p hp]

end

section
variable [Host] {k : Nat}

set_option maxRecDepth 8000 in
/-- **From the loop's exit to the second `memcpy`'s return.** -/
public theorem commit_part3 (hp : Placed code k) {S' : Nat} (hcpy : MemcpySpec S') {m d : MachineData}
    {F cp gp R D W v8 v16 v24 : BitVec 64} {n s g w : Nat}
    (h : CommitOk S' m F cp gp R D W v8 v16 v24 n s g w) (h2 : C2Done S' m d F R D) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + call2Ret) ∧
      CommitDone S' m st.data F R D) ⟨d, Host.addrOf (k + loopOut)⟩ := by
  refine walk_then hp wC3 (commit_wf3 h h2 _) ⟨rfl, trivial⟩ rfl (commit_match3 h h2 _)
    ⟨fun st5 hl ↦ ?_, trivial⟩
  obtain ⟨hm5, -, hpc5, hret5⟩ := hl
  have hc := commit_call3 h h2 hm5
  exact (Spec.apply hcpy hpc5 (commit_pre3 h h2 hc)).mono fun st6 ⟨hpc6, hrsp6, hpost, hdf6⟩ ↦
    ⟨hpc6.trans hret5, commit_done3 h h2 hc hrsp6 hpost hdf6⟩

/-- **The commit**: from `commitAt` to the second `memcpy`'s return. -/
public theorem commit_spec (hp : Placed code k) {S' : Nat} (hcpy : MemcpySpec S') {m : MachineData}
    {F cp gp R D W v8 v16 v24 : BitVec 64} {n s g w : Nat}
    (h : CommitOk S' m F cp gp R D W v8 v16 v24 n s g w) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + call2Ret) ∧
      CommitDone S' m st.data F R D) ⟨m, Host.addrOf (k + commitAt)⟩ :=
  (commit_part1 hp hcpy h).bind fun ⟨d1, _⟩ ⟨hpc1, h1⟩ ↦ by
    simp only at hpc1
    subst hpc1
    exact (commit_part2 hp h h1).bind fun ⟨d2, _⟩ ⟨hpc2, h2⟩ ↦ by
      simp only at hpc2
      subst hpc2
      exact commit_part3 hp hcpy h h2

end

end ProverAsm.Witness.X64.Lanes
