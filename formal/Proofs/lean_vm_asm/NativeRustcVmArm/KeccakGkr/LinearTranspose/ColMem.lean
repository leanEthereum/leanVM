module

public import NativeRustcVmArm.KeccakGkr.LinearTranspose.Defs

/-! Each column block XORs five cubic elements and writes one complete element. -/
namespace NativeRustcVmArm.KeccakGkr.LinearTranspose

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Sumcheck
open NativeRustcVmArm.Arrays
open NativeRustcVm (Region addr_add_add)
open NativeRustcVm.KeccakGkr (weightsBytes colW)

@[expose] public section

def colTree (d : Nat) : Sym :=
  let load (row : Nat) := Sym.load 0 (7680 * row + d) 8
  let xor := Sym.bin .eor .W64
  xor (load 4) (xor (xor (load 3) (load 2)) (xor (load 1) (load 0)))

def colWrites : List Write := [⟨1, 16, 8, colTree 16⟩, ⟨1, 8, 8, colTree 8⟩, ⟨1, 0, 8, colTree 0⟩]

structure ColMem (m0 : MachineData) (ws : Array EW) (n : Nat) (s : MachineData) : Prop where
  g : ElemsAt s.dmem (gA m0) (gF ws) 1600
  c : ElemsAt s.dmem (cA m0) (cF ws) n

end

public section

variable [Labels] {m0 s s' : MachineData} {ws : Array EW}

omit [Labels] in
private theorem col_ew (a0 a1 a2 a3 a4 : EW) :
    let x (p : EW → UInt64) := UInt64.ofBitVec ((p a4).toBitVec ^^^ (((p a3).toBitVec ^^^ (p a2).toBitVec) ^^^
      ((p a1).toBitVec ^^^ (p a0).toBitVec)))
    (⟨x EW.c0, x EW.c1, x EW.c2⟩ : EW) = a0 + a1 + a2 + a3 + a4 := by
  change EW.mk _ _ _ = EW.mk ((((a0.c0 ^^^ a1.c0) ^^^ a2.c0) ^^^ a3.c0) ^^^ a4.c0)
    ((((a0.c1 ^^^ a1.c1) ^^^ a2.c1) ^^^ a3.c1) ^^^ a4.c1)
    ((((a0.c2 ^^^ a1.c2) ^^^ a2.c2) ^^^ a3.c2) ^^^ a4.c2)
  congr 1 <;> apply UInt64.toBitVec_inj.mp <;> simp only [UInt64.toBitVec_xor] <;> ac_rfl

theorem gc_apart (hpre : LinearTransposePre ws m0) : Apart (gA m0) 38400 (cA m0) 7680 :=
  Areas.apart_ws (pre_areas hpre) (i := 0) (j := 1) (by simp [wsR]) (by simp [wsR]) (by native_decide)

omit [Labels] in
theorem keep_apart {a b : BitVec 64} {f : Nat → EW} {n o N : Nat} (h : ElemsAt s.dmem a f n)
    (hs : SameOutside s.dmem s'.dmem (InRange (b + BitVec.ofNat 64 o) 24))
    (hap : Apart a (24 * n) b N) (ha : NoWrap a (24 * n)) (hb : NoWrap b N) (hle : o + 24 ≤ N) :
    ElemsAt s'.dmem a f n :=
  h.keep hs (fun _ hx hy ↦ NativeRustcVm.Apart.not_inRange hap ha hb hx (inRange_mono hy hle)) ha

/-- The selected column's five `g` entries, at stride 7680 from its first entry. -/
@[expose]
def colEnv (m0 s : MachineData) (x z : Nat) : Env := Env.ofMachine s
  [(gA m0 + BitVec.ofNat 64 (24 * (64 * x + z)), 30744), (cA m0 + BitVec.ofNat 64 (24 * (64 * x + z)), 24)]

omit [Labels] in
theorem colEnv_base0 (m0 s : MachineData) (x z : Nat) :
    (colEnv m0 s x z).base 0 = gA m0 + BitVec.ofNat 64 (24 * (64 * x + z)) := rfl

omit [Labels] in
theorem colEnv_base1 (m0 s : MachineData) (x z : Nat) :
    (colEnv m0 s x z).base 1 = cA m0 + BitVec.ofNat 64 (24 * (64 * x + z)) := rfl

omit [Labels] in
theorem colEnv_regs (m0 s : MachineData) (x z : Nat) (r : XReg) :
    (colEnv m0 s x z).regs r = (s.regs.getXReg r).toBitVec := rfl

theorem col_wf (hpre : LinearTransposePre ws m0) (hb : Body m0 s) {x z : Nat} (hx : x < 5) (hz : z < 64) :
    (colEnv m0 s x z).WF := by
  have hg := gok hpre
  have hc := cok hpre
  have hL : 24 * (64 * x + z) + 30744 ≤ 38400 := by omega
  have hR : 24 * (64 * x + z) + 24 ≤ 7680 := by omega
  exact Env.wf_of ⟨slice_ok hg hb hL, slice_ok hc hb hR, trivial⟩
    (List.pairwise_pair.mpr (Apart.sub (gc_apart hpre) hg.2 hc.2 hL hR (by show 0 < 30744; native_decide)
      (by show 0 < 24; native_decide)))

theorem col_mem (hpre : LinearTransposePre ws m0) (hb : Body m0 s) {x z : Nat} (hx : x < 5) (hz : z < 64)
    (h : ColMem m0 ws (64 * x + z) s) {S T : SState} (hm : Match (colEnv m0 s x z) S s)
    (hm' : Match (colEnv m0 s x z) T s') (hwf : (colEnv m0 s x z).WF)
    (hw : T.mem = colWrites) (hk : keepsRegs S T [.X28, .X29] = true) :
    Body m0 s' ∧ ColMem m0 ws (64 * x + (z + 1)) s' := by
  let n := 64 * x + z
  have hL : 24 * n + 24 ≤ 7680 := by omega
  have hW : ∀ w ∈ T.mem, w.r = 1 ∧ w.off + w.n ≤ 24 := by
    rw [hw]; intro w hw
    simp only [colWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> exact ⟨rfl, by decide⟩
  obtain ⟨hb', hsame⟩ := writeElement hpre hb hm hm' hwf rfl (r := ⟨cA m0, 7680⟩)
    (by simp [wsR]) hL rfl hk hW
  have hl (y : Nat) (hy : y < 5) :
      let e := gF ws (64 * (x + 5 * y) + z)
      let env := colEnv m0 s x z
      env.load 0 (7680 * y + 0) 8 = e.c0.toBitVec ∧ env.load 0 (7680 * y + 8) 8 = e.c1.toBitVec ∧
        env.load 0 (7680 * y + 16) 8 = e.c2.toBitVec := by
    apply load_ew
    have haddr : (colEnv m0 s x z).base 0 + BitVec.ofNat 64 (7680 * y) =
        gA m0 + BitVec.ofNat 64 (24 * (64 * (x + 5 * y) + z)) := by
      change (gA m0 + BitVec.ofNat 64 (24 * n)) + _ = _
      rw [addr_add_add]; congr 2; omega
    rw [show (colEnv m0 s x z).mem0 = s.dmem from rfl, Nat.add_zero, haddr]
    exact h.g _ (by omega)
  have he := KeccakGkr.Match.ewAt_write3 hm' (pre := []) (r := 1) (o := 0) hw (by simp) rfl (by native_decide)
  simp only [colTree, Sym.eval, BinOp.apply, low_W64, ext_W64, NativeRustcVm.addr_add_zero] at he
  have h0 := hl 0 (by native_decide); have h1 := hl 1 (by native_decide); have h2 := hl 2 (by native_decide)
  have h3 := hl 3 (by native_decide); have h4 := hl 4 (by native_decide)
  rw [h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2,
    h4.1, h4.2.1, h4.2.2, col_ew] at he
  have hval : NativeRustcVm.EWAt s'.dmem (cA m0 + BitVec.ofNat 64 (24 * n)) (cF ws n) := by
    rw [c_index ws hz, colW]
    change NativeRustcVm.EWAt s'.dmem (cA m0 + BitVec.ofNat 64 (24 * (64 * x + z))) _
    simpa only [g_index ws hz, Nat.mul_zero, Nat.add_zero] using he
  exact ⟨hb', keep_apart h.g hsame (gc_apart hpre) (gok hpre).2 (cok hpre).2 hL,
    grow h.c (NativeRustcVm.NoWrap.mono (cok hpre).2 (by omega)) hsame hval⟩

end

end NativeRustcVmArm.KeccakGkr.LinearTranspose
