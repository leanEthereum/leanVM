module

public import X86.Auto.FindFirstInv

/-!
# `find_first`: `first_nonce`'s arguments, precondition and result at the call

`fnPre`: the precondition from the views (`FirstNonce.preV` over `Sep.sub`). `fnTag`: the postcondition's RAX as the
predicate. The arguments the walk computes (`max(64 b, from)`, `(64 b).saturating_add(64)`, `(1 << bits) - 1`, the
binary's `cmova`/`cmovb`/`shlx`) as the model's (`stT_eval`, `enT_eval`, `mkT_eval`, over `GrindTask`'s lemmas).
-/

namespace X86.Auto.FindFirst

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Find_first_c2cd4347
open X86.Pilot.FoldReduce (predV firstIn Enc stV enV bbV)
open X86.Pilot.KeccakF (lanesAt)

@[expose] public section

/-- Batch `w + i`'s base, `start`, `end`, the mask, as the call leaf holds them. -/
def bbT : Sym := .bin .shl .W64 (.bin .add .W64 (.var 24) (.var 23)) (.lit 6)
def stT : Sym :=
  .ite ((SBool.cmp .ult .W64 bbT (.load 1 0 8)).not.and (SBool.cmp .eq .W64 bbT (.load 1 0 8)).not) bbT (.load 1 0 8)
def enT : Sym := .ite (.cmp .addC .W64 (.lit 64) bbT) (.lit mOne) (.bin .add .W64 (.lit 64) bbT)
def mkT : Sym := .un .not .W64 (.bin .shl .W64 (.lit mOne) (.bin .merge .W8 (.var 20) (.un .trunc .W8 (.load 3 0 1))))

/-- The exit test `i - 1 - n == -1` at the head (`neg`) and back from the call (`* -1`). -/
def endC : SBool := .cmp .eq .W64 (.bin .add .W64 (.un .neg .W64 (.var 18)) (.bin .add .W64 (.var 24) (.lit mOne)))
  (.lit mOne)
def endC2 : SBool :=
  .cmp .eq .W64 (.bin .add .W64 (.bin .add .W64 (.bin .mul .W64 (.var 18) (.lit mOne)) (.var 24)) (.lit mOne))
    (.lit mOne)

section
variable [Labels] {env : Env}

omit [Labels] in
theorem neg_add_eq (x y c : BitVec 64) : (-x + (y + c) = c) ↔ y = x := by
  constructor
  · intro h
    have h1 : -x + y = 0#64 := (BitVec.add_left_inj c).mp (by rw [BitVec.add_assoc, h, BitVec.zero_add])
    have h2 := congrArg (· + x) h1
    simp only [BitVec.zero_add] at h2
    rwa [BitVec.add_comm (-x) y, BitVec.add_assoc, BitVec.add_left_neg, BitVec.add_zero] at h2
  · rintro rfl; rw [← BitVec.add_assoc, BitVec.add_left_neg, BitVec.zero_add]

omit [Labels] in
theorem mul_mOne (x : BitVec 64) : x * BitVec.ofNat 64 mOne = -x := by
  rw [show BitVec.ofNat 64 mOne = -1#64 by decide, BitVec.mul_neg, BitVec.mul_one]

omit [Labels] in
theorem ofNat_iff {i n : Nat} (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 i = BitVec.ofNat 64 n ↔ i = n := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hn] at this

theorem endC_eval {n i : Nat} (h18 : env.vars 18 = BitVec.ofNat 64 n) (h24 : env.vars 24 = BitVec.ofNat 64 i)
    (hn : n < 2 ^ 64) (hi : i < 2 ^ 64) : endC.eval env = decide (i = n) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (UnOp.apply .neg .W64 (env.vars 18))
    (BinOp.apply .add .W64 (env.vars 24) (BitVec.ofNat 64 mOne))) (BitVec.ofNat 64 mOne) = _
  simp only [CmpOp.apply, BinOp.apply, UnOp.apply, low_W64, ext_W64, h18, h24]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, neg_add_eq, ofNat_iff hi hn]

theorem endC2_eval {n i : Nat} (h18 : env.vars 18 = BitVec.ofNat 64 n) (h24 : env.vars 24 = BitVec.ofNat 64 i)
    (hn : n < 2 ^ 64) (hi : i < 2 ^ 64) : endC2.eval env = decide (i = n) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (env.vars 18)
    (BitVec.ofNat 64 mOne)) (env.vars 24)) (BitVec.ofNat 64 mOne)) (BitVec.ofNat 64 mOne) = _
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, h18, h24]
  rw [mul_mOne, BitVec.add_assoc, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, neg_add_eq, ofNat_iff hi hn]

theorem bbT_eval {i : Nat} {w : BitVec 64} (hi : env.vars 24 = BitVec.ofNat 64 i) (hw : env.vars 23 = w) :
    bbT.eval env = bbV w i := by
  simp only [bbT, ev_bin, ev_var, ev_lit, hi, hw, BinOp.apply, low_W64, ext_W64, bbV]
  rfl

theorem stT_eval {i : Nat} {w fr : BitVec 64} (hi : env.vars 24 = BitVec.ofNat 64 i) (hw : env.vars 23 = w)
    (hf : env.load 1 0 8 = fr) : stT.eval env = stV w fr i := by
  show (if ((!(CmpOp.apply .ult .W64 (bbT.eval env) (env.load 1 0 8))) &&
    !(CmpOp.apply .eq .W64 (bbT.eval env) (env.load 1 0 8))) = true then bbT.eval env else env.load 1 0 8) = _
  rw [bbT_eval hi hw, hf]
  simp only [CmpOp.apply, low_W64]
  exact GrindTask.start_eq _ _

theorem enT_eval {i : Nat} {w : BitVec 64} (hi : env.vars 24 = BitVec.ofNat 64 i) (hw : env.vars 23 = w) :
    enT.eval env = enV w i := by
  show (if CmpOp.apply .addC .W64 (BitVec.ofNat 64 64) (bbT.eval env) = true then BitVec.ofNat 64 mOne else
    BinOp.apply .add .W64 (BitVec.ofNat 64 64) (bbT.eval env)) = _
  rw [bbT_eval hi hw]
  exact GrindTask.end_eq _

theorem mkT_eval {b : Nat} (hb : (env.load 3 0 1).toNat = b) (h64 : b < 64) :
    mkT.eval env = (1 <<< b : BitVec 64) - 1 := by
  show UnOp.apply .not .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 mOne) (BinOp.apply .merge .W8 (env.vars 20)
    (UnOp.apply .trunc .W8 (env.load 3 0 1)))) = _
  have hb' : env.load 3 0 1 = BitVec.ofNat 64 b := by rw [← hb]; simp
  rw [hb']
  simp only [UnOp.apply, BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 ((env.vars 20).replaceLow (low .W8 (ext .W8 (low .W8 (BitVec.ofNat 64 b))))) = b by
    have := GrindTask.cnt_eq (env.vars 20) b (by omega)
    simp only [BinOp.apply, UnOp.apply] at this
    rw [this, Nat.mod_eq_of_lt h64]]
  exact GrindTask.mask_eq _ h64

end

section
variable [XHost] [AllocModel] {k : Nat} {m : MachineData}

omit [AllocModel] in
/-- `first_nonce` writes its window only. -/
theorem fnS (hfn : Spec (Labels.label X86.Code.F.Lanes_first_nonce_b25aaf49.sym) FirstNonce.Pre FirstNonce.Post) :
    StackSpec X86.Code.F.Lanes_first_nonce_b25aaf49.sym FirstNonce.Pre FirstNonce.Post 2832 :=
  ⟨hfn, fun _ _ h => ⟨h.2.1, h.2.2⟩⟩

/-- **`first_nonce`'s precondition** at the call (its window at `W m`), from the views. -/
theorem fnPre (hpre : PreV m) {d : MachineData} (hk : Kept m.dmem d.dmem) (hw : Wr m d.dmem)
    (ht : FirstNonce.tplOf d = tplP m) (ha : FirstNonce.atOf d = lane m)
    (hsp : rspOf d = W m + BitVec.ofNat 64 2832) (hdf : d.df = false) : FirstNonce.Pre d := by
  have hn := nwW hpre
  unfold NoWrap at hn
  have hT : FirstNonce.TOf d = W m := by unfold FirstNonce.TOf; rw [hsp, BitVec.add_sub_cancel]
  refine FirstNonce.preV ((hpre.sep.kept hk).sub (I := [0]) (J := [5, 6, 7, 8]) (by decide)
    (.cons ⟨_, rfl, by rw [hT]; exact ⟨Nat.le_refl _, by dsimp only; omega⟩⟩ .nil)
    (by rw [FirstNonce.roV, ht]
        exact .cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wi_refl _⟩
          (.cons ⟨_, rfl, wi_refl _⟩ .nil)))) (by decide))
    (hpre.tabs.keep (keep hpre hw (j := 6) rfl (by decide)) (keep hpre hw (j := 7) rfl (by decide))
      (keep hpre hw (j := 8) rfl (by decide))) (ha ▸ hpre.lane25) ?_ hdf
  rw [hsp, toNat_add_ofNat _ _ (by omega)]
  omega

open Classical in
/-- **`first_nonce`'s result**: RAX whether batch `w + i` finds a nonce. -/
theorem fnTag (hpre : PreV m) {d d' : MachineData} (hw : Wr m d.dmem) (ht : FirstNonce.tplOf d = tplP m)
    (ha : FirstNonce.atOf d = lane m) {i : Nat} (hs : FirstNonce.sOf d = (stV (wOf m) (frm m) i).toNat)
    (he : FirstNonce.eOf d = (enV (wOf m) i).toNat) (hmk : FirstNonce.maskOf d = (1 <<< bits m) - 1)
    (hq : FirstNonce.Post d d') : d'.regs.get64 .rax = if predB m i then 1 else 0 := by
  have hst : FirstNonce.tplState d = lanesAt m.dmem (tplP m) := by
    unfold FirstNonce.tplState; rw [ht]; exact (words hpre hw).2.2.2
  obtain ⟨hres, -, -⟩ := hq
  rw [hst, ha, hs, he, hmk] at hres
  unfold predB pred predV
  rcases hres with ⟨h1, g, -, hg1, hg2, hg3, -⟩ | ⟨h0, hn⟩
  · rw [h1, decide_eq_true ⟨g, hg1, hg2, hg3⟩]; rfl
  · rw [h0, decide_eq_false fun ⟨g, hg1, hg2, hg3⟩ => hn g hg1 hg2 hg3]; rfl

omit [XHost] [AllocModel] in
/-- The callee's window inside the frame. -/
theorem Wr.call {d d' : DataMem} (hw : Wr m d) (h : SameOutside d d' (InRange (W m) 2832)) : Wr m d' :=
  fun a ha => (h a fun h' => ha ⟨_, List.mem_singleton_self _, by unfold In InRange at *; dsimp only at *; omega⟩).trans
    (hw a ha)

end

end

end X86.Auto.FindFirst
