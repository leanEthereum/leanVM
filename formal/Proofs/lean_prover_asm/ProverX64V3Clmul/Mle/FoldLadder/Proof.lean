module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.FoldLadder.Outer
public import ProverX64V3Clmul.Mle.EqTab.Proof

/-!
# `fold_ladder`'s contract (x86-64)

`fold_ladder_spec`: `fold_ladder` meets `FoldLadderSpec`, given `free`'s contract. The run: the
pushes and the spills (`wEntry`, the frame `F` 80 below the entry's RSP, memory `m1`); for each
coordinate a pass (`outer_run`); at `L7` (`wL7`) `cur[0]` stored at `out`, the pops and the tail
call of `free` on the buffer (the panic on an empty `cur` contradicts `lenPos`; so does a zero
capacity, the plain return, with `lenCap`).
-/

namespace ProverX64V3Clmul.Mle.FoldLadder

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
  ProverX64V3Clmul.Field.MultilinearFoldLadder
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt load_of_wordAt' load_eq_wordOf' ofNat_toNat_eq)
open ProverX64V3Clmul.Mle.FillDbl (eAt_of_agree wordAt_of_find addr_ofNat_add)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_sub_of toNat_add apart_of_out inRange_add eq_add_of_inRange)
open ProverX64V3Clmul.Mle.EqTab (frame_of_rtAt rtAt_of_frame)
open ProverX64V3Clmul.KeccakGkr (Frame Frame.trans Frame.mono not_isNone_of_isSome free_call_off)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)
open ProverX64V3Clmul.Field.Powers (apart_of_ne)

public section

/-- `x &&& !1`, as the length's bound rounds down to even. -/
theorem and_not1 (x : BitVec 64) :
    (x &&& BitVec.ofNat 64 18446744073709551614).toNat = x.toNat / 2 * 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.toNat_and, Nat.testBit_and,
    show (BitVec.ofNat 64 18446744073709551614).toNat = 2 ^ 64 - 2 from rfl]
  rw [show x.toNat / 2 * 2 = (x.toNat >>> 1) <<< 1 by simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]]
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  rcases i with _ | i
  · simp
  · have hall : ∀ j < 63, Nat.testBit 18446744073709551614 (j + 1) = true := by decide
    by_cases hi : i < 63
    · simp [hall i hi, Nat.add_comm]
    · have h1 : x.toNat.testBit (i + 1) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h1, Nat.add_comm]

/-- A GOT slot is apart from `n > 0` bytes that hold none of its bytes. -/
theorem apart_got [Kraken.Labels] {a : BitVec 64} {n : Nat} {l : Label} (hl : l ∈ runtimeSyms)
    (hn : 0 < n) (hnw : NoWrap a n) (hg : GotApart a n) :
    Apart a n (gotAddr l) 8 :=
  apart_of_ne hn (by omega) hnw fun i hi j hj he ↦ hg l hl j hj (by rw [← he]; exact inRange_add hnw hi)

theorem Apart.symm' {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at *; omega

theorem Apart.mono' {a b : BitVec 64} {n m n' m' : Nat} (h : Apart a n b m) (hn : n' ≤ n) (hm : m' ≤ m) :
    Apart a n' b m' := by
  unfold Apart at *; omega

/-- `G_SPILL_256` is the table's two words. -/
theorem pair_constWord :
    ProverAsm.FieldE.pair (BitVec.ofNat 64 (mleConstWord % 2 ^ 64)) (BitVec.ofNat 64 (mleConstWord / 2 ^ 64)) =
      ProverAsm.FieldE.gSpill := by
  decide

end

public section

variable [Host] {k : Nat} {rt : Runtime} {Sc : Nat}

/-- **`fold_ladder` meets its contract.** -/
theorem fold_ladder_spec (hp : Placed code k) (hfree : FreeSpec rt Sc) : FoldLadderSpec rt Sc := by
  intro S σ c point buf cap len m0 hpre
  rw [hp.label entry_at, show entryOffset = 0 from rfl]
  obtain ⟨⟨hSR, hR8, hsmap⟩, hinv, hlive, hsown, hgot, hgoff⟩ := hpre.rt
  have hS := hpre.hS
  unfold frameSize at hS
  have hSc := hpre.hSc
  set R := (rspOf m0).toNat with hRdef
  set F := stackBelow m0 80 with hFdef
  set out := reg m0 .rdi with houtdef
  set hdr := reg m0 .rsi with hhdrdef
  set rdx0 := reg m0 .rdx with hrdx0def
  have hF : F.toNat = R - 80 := toNat_sub_of (by omega)
  have hsr : ∀ {p : BitVec 64}, scratchRet m0 S p ↔ R - S ≤ p.toNat ∧ p.toNat < R + 8 :=
    ProverX64V3Clmul.KeccakGkr.scratchRet_iff hSR hR8
  have hscr : ∀ {p : BitVec 64}, scratch m0 S p ↔ R - S ≤ p.toNat ∧ p.toNat < R :=
    ProverX64V3Clmul.KeccakGkr.scratch_iff hSR
  have hsmap' : ∀ p, scratchRet m0 S p → (m0.dmem.get? p).isSome := fun p hp ↦ by
    have := hsmap _ hp
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  have hFnw : NoWrap F 88 := by unfold NoWrap; omega
  have hFin : ∀ {p : BitVec 64}, InRange F 88 p → R - 80 ≤ p.toNat ∧ p.toNat < R + 8 := fun h ↦ by
    have := (Runtime.inRange_iff (show F.toNat + 88 ≤ 2 ^ 64 by omega)).mp h
    omega
  have hFstk : ∀ {p : BitVec 64}, InRange F 88 p → scratchRet m0 S p :=
    fun h ↦ by have := hFin h; exact hsr.mpr ⟨by omega, by omega⟩
  have hFmap : Mapped m0.dmem F 88 := fun i hi ↦ hsmap' _ (hFstk (inRange_add hFnw hi))
  have hsb0 : (rspOf m0 - BitVec.ofNat 64 S).toNat = R - S := toNat_sub_of hSR
  -- An `Area` is apart from the frame.
  have areaF : ∀ {a : BitVec 64} {n : Nat}, Area S σ m0 a n → Apart F 88 a n := fun {a n} h ↦ by
    have hap := h.2.2.1
    unfold Apart at hap ⊢
    rw [hsb0] at hap
    rw [hF]
    omega
  -- The buffer's block.
  have hbm : Mapped m0.dmem buf (24 * cap) := (hlive.2.2 _ hpre.live).1
  have hbnw : NoWrap buf (24 * cap) := (hlive.2.2 _ hpre.live).2.1
  have hb63 : 24 * cap < 2 ^ 63 := (hlive.2.2 _ hpre.live).2.2.2.1
  have hbnw' := hbnw
  unfold NoWrap at hbnw'
  have hlc := hpre.lenCap
  have hcap : 0 < cap := Nat.lt_of_lt_of_le hpre.lenPos hlc
  have hbufF : Apart F 88 buf (24 * cap) := by
    have hap := hpre.bufStk
    unfold Apart at hap ⊢
    rw [hsb0] at hap
    rw [hF]
    omega
  have hbufOwn : ∀ i < 24 * cap, ¬ σ.own (buf + BitVec.ofNat 64 i) := hlive.1 _ hpre.live
  have hbufGot : GotApart buf (24 * cap) := hgot.2.1 _ hpre.live
  -- The table and the header.
  have hcA : Area S σ m0 (addrOf foldConst) 16 := hpre.constA
  have hhA : Area S σ m0 hdr 24 := hpre.hdrA
  have hoA : Area S σ m0 out 24 := hpre.outA
  have hptA : Area S σ m0 rdx0 (24 * point.length) := hpre.pointA
  have hhnw : hdr.toNat + 24 ≤ 2 ^ 64 := hhA.2.1
  have honw : out.toNat + 24 ≤ 2 ^ 64 := hoA.2.1
  have hbnw0 : buf.toNat + 24 * cap ≤ 2 ^ 64 := hbnw
  have hFt : F.toNat + 88 ≤ 2 ^ 64 := hFnw
  have hRF : F.toNat + 80 = R := by omega
  have hcm : Mapped m0.dmem (addrOf foldConst) 16 := hcA.1
  have hFgot : ∀ l ∈ runtimeSyms, Apart F 88 (gotAddr l) 8 := fun l hl ↦
    apart_of_out (by omega) (by omega) hFnw fun j hj hin ↦ hgoff l hl j hj (hFstk hin)
  have hlen64 : len + 1 < 2 ^ 63 := by omega
  -- The entry's walk.
  let env0 : Env := { Env.ofMachine m0 [(F, 88), (hdr, 24), (addrOf foldConst, 16)] (fun _ ↦ 0) 0 with
    roRegions := [1, 2] }
  have hwf0 : env0.WFRo := by
    refine Env.wf_of_ro ⟨⟨hFmap, hFnw⟩, ⟨hhA.1, hhA.2.1⟩, ⟨hcm, hcA.2.1⟩, trivial⟩
      fun q q' b b' n n' hq hne h1 h2 ↦ ?_
    have hq2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env0, Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
    have hq0 : q = 0 := by simp only [env0, List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    subst hq0
    rcases (by omega : q' = 1 ∨ q' = 2) with rfl | rfl <;>
      simp only [env0, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at h1 h2 <;>
      obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
    · exact areaF hhA
    · exact areaF hcA
  have hm0 : Match env0 entryS m0 :=
    match_ofMachine_ro (m := m0) (regions := [(F, 88), (hdr, 24), (addrOf foldConst, 16)])
      (vars := fun _ ↦ 0) (ret := 0) (ro := [1, 2]) (sregions := [88, 24, 16])
      (known := [(.rsp, .ptr 0 80), (.rsi, .ptr 1 0)]) (labels := [(foldConst, 2)])
      (bounds := [alignFact 2 16]) (aliases := []) ⟨rfl, rfl, rfl, trivial⟩
      ⟨by
        show reg m0 .rsp = F + BitVec.ofInt 64 80
        rw [show BitVec.ofInt 64 80 = BitVec.ofNat 64 80 from rfl]
        exact (BitVec.sub_add_cancel _ _).symm,
        by show reg m0 .rsi = hdr + BitVec.ofInt 64 0; exact (BitVec.add_zero _).symm, trivial⟩
      ⟨rfl, trivial⟩ ⟨by
        simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64]
        show ((addrOf foldConst + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 15).toNat < 1
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and,
          show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        have := hpre.constAl
        omega, trivial⟩ trivial
  -- The header's words, the table's.
  have hl1 : ∀ o v, WordAt m0.dmem (hdr + BitVec.ofNat 64 o) 8 v → env0.load 1 o 8 = BitVec.ofNat 64 v :=
    fun o v h ↦ load_of_wordAt' h
  have hlenE : (Sym.load 1 16 8).eval env0 = BitVec.ofNat 64 len := hl1 16 len hpre.lenW
  have hbufE : (Sym.load 1 8 8).eval env0 = buf :=
    (hl1 8 _ hpre.bufW).trans (ofNat_toNat_eq _)
  have hconst := ProverX64V3Clmul.Pool.GPowers.wordAt16 hpre.const
  have hx0E : ProverAsm.FieldE.pair ((Sym.load 2 0 8).eval env0) ((Sym.load 2 8 8).eval env0) =
      ProverAsm.FieldE.gSpill := by
    simp only [Sym.eval]
    rw [load_eq_wordOf', load_eq_wordOf']
    show ProverAsm.FieldE.pair (BitVec.ofNat 64 (wordOf m0.dmem (addrOf foldConst + BitVec.ofNat 64 0) 8))
      (BitVec.ofNat 64 (wordOf m0.dmem (addrOf foldConst + BitVec.ofNat 64 8) 8)) = _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hconst.1,
      show BitVec.ofNat 64 8 = 8#64 from rfl, hconst.2, pair_constWord]
  -- A byte off the frame and the buffer is the entry's along the run.
  have hbufLen : ∀ {q : BitVec 64}, InRange buf (24 * len) q → InRange buf (24 * cap) q := fun {q} h ↦ by
    unfold InRange at *; omega
  -- **The exit** at `L7` (102).
  set V := ProverAsm.Mle.foldLadder c len point with hV
  have exit : ∀ (m1 : MachineData) (st : MachineState) (cf : ProverAsm.Mle.Buf E),
      Kept m0.dmem m1.dmem → SameOutside m0.dmem m1.dmem (InRange F 80) →
      (∀ j < 6, WordAt m1.dmem (F + BitVec.ofNat 64 (32 + 8 * j)) 8 (reg m0 (pushedAt j)).toNat) →
      WordAt m1.dmem (F + BitVec.ofNat 64 16) 8 hdr.toNat →
      WordAt m1.dmem (F + BitVec.ofNat 64 24) 8 out.toNat →
      st.pc = Host.addrOf (k + 102) → reg st.data .rsp = F + 8#64 →
      reg st.data .rsi = BitVec.ofNat 64 len → st.data.df = false → Kept m1.dmem st.data.dmem →
      SameOutside m1.dmem st.data.dmem (InRange buf (24 * len)) →
      BufAt st.data.dmem buf len cf → cf 0 = V →
      Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
        FoldPost rt S σ c point buf cap len m0 st.data) st := by
    intro m1 st cf k01 s01 hpush hsp16 hsp24 hpc hrsp hrsi hdf k1 s1 hbuf hcf
    set d := st.data with hd
    have k0d : Kept m0.dmem d.dmem := fun q h ↦ k1 q (k01 q h)
    -- A byte off the frame's written part and the buffer is the entry's.
    have agree0 : ∀ q, ¬ InRange F 80 q → ¬ InRange buf (24 * cap) q → d.dmem.get? q = m0.dmem.get? q :=
      fun q h1 h2 ↦ (s1 q fun h ↦ h2 (hbufLen h)).trans (s01 q h1)
    have frameAgree : ∀ o, o < 88 → d.dmem.get? (F + BitVec.ofNat 64 o) = m1.dmem.get? (F + BitVec.ofNat 64 o) :=
      fun o ho ↦ s1 _ fun h ↦ by
        have hb := hbufF
        unfold Apart at hb
        rw [Runtime.inRange_iff (by omega), toNat_add (by omega), hF] at h
        omega
    have hagF : ∀ o v, o + 8 ≤ 88 → WordAt m1.dmem (F + BitVec.ofNat 64 o) 8 v →
        WordAt d.dmem (F + BitVec.ofNat 64 o) 8 v := fun o v ho h ↦
      h.of_agree fun i hi ↦ by rw [addr_ofNat_add]; exact frameAgree _ (by omega)
    obtain ⟨hFw, hFgnw, -⟩ := hgot.1 "free" (by simp [runtimeSyms])
    have hfreeIn : "free" ∈ runtimeSyms := by simp [runtimeSyms]
    let env : Env := { Env.ofMachine d [(F, 88), (hdr, 24), (buf, 24), (out, 24), (gotAddr "free", 8)]
      (fun _ ↦ 0) (Host.addrOf (k + 142)).toBitVec with roRegions := [1, 4] }
    have hbuf24 : Apart F 88 buf 24 := Apart.mono' hbufF le_rfl (by omega)
    have hwf : env.WFRo := by
      refine (Env.wf_of (env := env) ⟨⟨Mapped.of_kept hFmap k0d, hFnw⟩, ⟨Mapped.of_kept hhA.1 k0d, hhA.2.1⟩,
        ⟨fun i hi ↦ k0d _ (hbm i (by omega)), by show buf.toNat + 24 ≤ 2 ^ 64; omega⟩,
        ⟨Mapped.of_kept hoA.1 k0d, hoA.2.1⟩, ⟨fun i hi ↦ k0d _ (hFw.1 i hi), hFgnw⟩, trivial⟩ ?_).toWFRo
      show List.Pairwise (fun e e' : BitVec 64 × Nat ↦ Apart e.1 e.2 e'.1 e'.2)
        [(F, 88), (hdr, 24), (buf, 24), (out, 24), (gotAddr "free", 8)]
      have a01 := areaF hhA
      have a03 := areaF hoA
      have a04 := hFgot _ hfreeIn
      have a12 : Apart hdr 24 buf 24 := Apart.mono' hpre.hdrBuf le_rfl (by omega)
      have a13 : Apart hdr 24 out 24 := Apart.symm' hpre.outHdr
      have a14 := apart_got hfreeIn (by omega) hhA.2.1 hhA.2.2.2.1
      have a23 : Apart buf 24 out 24 := Apart.symm' (Apart.mono' hpre.outBuf le_rfl (by omega))
      have a24 : Apart buf 24 (gotAddr "free") 8 :=
        Apart.mono' (apart_got hfreeIn (by omega) hbnw hbufGot) (by omega) le_rfl
      have a34 := apart_got hfreeIn (by omega) hoA.2.1 hoA.2.2.2.1
      refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))) <;> intro e he <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      · rcases he with rfl | rfl | rfl | rfl
        exacts [a01, hbuf24, a03, a04]
      · rcases he with rfl | rfl | rfl
        exacts [a12, a13, a14]
      · rcases he with rfl | rfl
        exacts [a23, a24]
      · rcases he with rfl
        exact a34
    have hld0 : ∀ o v, o + 8 ≤ 88 → WordAt m1.dmem (F + BitVec.ofNat 64 o) 8 v →
        env.load 0 o 8 = BitVec.ofNat 64 v := fun o v ho h ↦ load_of_wordAt' (hagF o v ho h)
    have hagH : ∀ o v, o + 8 ≤ 24 → WordAt m0.dmem (hdr + BitVec.ofNat 64 o) 8 v →
        env.load 1 o 8 = BitVec.ofNat 64 v := fun o v ho h ↦ load_of_wordAt' (h.of_agree fun i hi ↦ by
          rw [addr_ofNat_add]
          refine agree0 _ (fun hin ↦ ?_) fun hin ↦ ?_
          · have := areaF hhA
            unfold Apart at this
            rw [Runtime.inRange_iff (by omega), toNat_add (by have := hhA.2.1; unfold NoWrap at this; omega), hF] at hin
            have := hhA.2.1; unfold NoWrap at this
            omega
          · have : Apart hdr 24 buf (24 * cap) := hpre.hdrBuf
            unfold Apart at this
            have := hhA.2.1; unfold NoWrap at this
            rw [Runtime.inRange_iff (by omega), toNat_add (by omega)] at hin
            omega)
    have hm : Match env l7S d := by
      have h0 := match_ofMachine_ro (m := d) (regions := [(F, 88), (hdr, 24), (buf, 24), (out, 24),
        (gotAddr "free", 8)]) (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 142)).toBitVec) (ro := [1, 4])
        (sregions := [88, 24, 24, 24, 8]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
        (aliases := [(.load 0 16 8, 1, 0), (.load 1 8 8, 2, 0), (.load 0 24 8, 3, 0),
          (.label "free@GOTPCREL", 4, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
        ⟨by show reg d .rsp = F + BitVec.ofInt 64 8; rw [hrsp]; rfl, trivial⟩ trivial trivial
        ⟨by
          show env.load 0 16 8 = hdr + BitVec.ofInt 64 0
          rw [hld0 16 _ (by omega) hsp16, ofNat_toNat_eq, show BitVec.ofInt 64 0 = 0#64 from rfl,
            BitVec.add_zero],
          by
          show env.load 1 8 8 = buf + BitVec.ofInt 64 0
          rw [hagH 8 _ (by omega) hpre.bufW, ofNat_toNat_eq, show BitVec.ofInt 64 0 = 0#64 from rfl,
            BitVec.add_zero],
          by
          show env.load 0 24 8 = out + BitVec.ofInt 64 0
          rw [hld0 24 _ (by omega) hsp24, ofNat_toNat_eq, show BitVec.ofInt 64 0 = 0#64 from rfl,
            BitVec.add_zero],
          (BitVec.add_zero _).symm, trivial⟩
      refine h0.withKnownBytes (r := 4) (off := 0) (n := 8) (v := .label "free") fun i hi ↦ ?_
      rw [show env.mem0 = d.dmem from rfl, show env.base 4 = gotAddr "free" from rfl, Nat.zero_add,
        (hFw.of_agree (d' := d.dmem) fun j hj ↦ agree0 _ (fun hin ↦ ?_) fun hin ↦ ?_).byte hi]
      · rw [Sym.eval, Sym.byteOf, Nat.pow_mul]
      · exact (hFgot _ hfreeIn) |> fun h ↦ by
          unfold Apart at h
          unfold NoWrap at hFgnw
          rw [Runtime.inRange_iff (by omega), toNat_add (by omega), hF] at hin
          omega
      · exact hbufGot "free" hfreeIn j hj hin
    have hcapE : (Sym.load 1 0 8).eval env = BitVec.ofNat 64 cap :=
      hagH 0 cap (by omega) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hpre.capW)
    have hcap64 : cap < 2 ^ 64 := by omega
    have hcapNZ : (SBool.cmp .eq .W64 (.load 1 0 8) (.lit 0)).eval env = false := by
      simp only [SBool.eval, CmpOp.apply, low_W64]
      rw [hcapE, beq_eq_false_iff_ne]
      intro he
      have := congrArg BitVec.toNat he
      simp only [Sym.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap64] at this
      omega
    have hrsiE : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval env =
        decide (len = 0) := by
      simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
      show (reg d .rsi == _) = _
      rw [hrsi]
      by_cases h : len = 0
      · simp [h]
      · rw [decide_eq_false h, beq_eq_false_iff_ne]
        intro he
        have := congrArg BitVec.toNat he
        simp only [BitVec.toNat_ofNat] at this
        omega
    refine walk_then hp wL7 hwf (by simp [AllOf, Stop.RetOk, env]) hpc hm
      ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
    · -- An empty `cur`, the panic: impossible.
      have hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval env = true :=
        h.2.1.1
      rw [hrsiE] at hc
      exact absurd (of_decide_eq_true hc) (Nat.ne_of_gt hpre.lenPos)
    · -- No capacity: impossible.
      have hc : (SBool.cmp .eq .W64 (.load 1 0 8) (.lit 0)).eval env = true := h.2.1.1
      rw [hcapNZ] at hc
      exact absurd hc (by decide)
    -- The tail call of `free`.
    obtain ⟨hm', -, hpc'⟩ := h
    obtain ⟨hmem', hsp', hdi', hpop'⟩ := l7Free
    set m' := st'.data with hm'def
    have hrsp' : rspOf m' = rspOf m0 := by
      refine (hm'.regs _ _ hsp').trans ?_
      show F + BitVec.ofInt 64 80 = _
      rw [show BitVec.ofInt 64 80 = BitVec.ofNat 64 80 from rfl]
      exact BitVec.sub_add_cancel _ _
    have c' : SameOutside d.dmem m'.dmem (InRange out 24) := fun q hq ↦
      hm'.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
        rw [hmem'] at hw
        obtain ⟨hr, hwn⟩ := outWrites_in w hw
        rw [hr] at hb
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        have := hoA.2.1
        unfold NoWrap at this
        rw [Runtime.inRange_iff (by omega)]
        omega)
    have k' : Kept d.dmem m'.dmem := hm'.kept_ro hwf
    have k0' : Kept m0.dmem m'.dmem := fun q h ↦ k' q (k0d q h)
    have hdf' : m'.df = false := hm'.df.trans hdf
    -- The run so far: the frame, the buffer and `out` written, the runtime's state kept.
    have hF80 : ∀ {q}, InRange F 80 q → InRange F 88 q := fun {q} h ↦ by unfold InRange at *; omega
    have Fx : Frame rt σ σ (fun q ↦ InRange F 80 q ∨ InRange buf (24 * cap) q ∨ InRange out 24 q)
        (fun _ ↦ False) m0 m' := by
      refine frame_of_rtAt ⟨hinv, hlive, hgot⟩ k0' (fun q hq ↦ ?_) (fun q hq ↦ ?_) fun l hl i hi hq ↦ ?_
      · rw [c' q fun h ↦ hq (.inr (.inr h))]
        exact agree0 q (fun h ↦ hq (.inl h)) fun h ↦ hq (.inr (.inl h))
      · rcases hq with h | h | h
        · exact hsown q (hFstk (hF80 h))
        · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
          exact hbufOwn j hj
        · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
          exact (hoA.2.2.2.2 j hj)
      · rcases hq with h | h | h
        · exact hgoff l hl i hi (hFstk (hF80 h))
        · exact hbufGot l hl i hi h
        · exact hoA.2.2.2.1 l hl i hi h
    have hhk' : HoleKept m0 m' := HoleKept.of_sameOutside
      (R := fun q ↦ InRange F 80 q ∨ InRange buf (24 * cap) q ∨ InRange out 24 q) (fun q hq ↦ by
        rw [c' q fun h ↦ hq (.inr (.inr h))]
        exact agree0 q (fun h ↦ hq (.inl h)) fun h ↦ hq (.inr (.inl h))) fun q hq ↦
      hq.elim (fun h ↦ hsmap' q (hFstk (hF80 h))) fun h ↦
        h.elim (fun h ↦ hbm.isSome_of_inRange h) fun h ↦ hoA.1.isSome_of_inRange h
    have hpreF : RtPre rt Sc σ m' :=
      EqTab.RtPre.of_frame_below (d := 0) hpre.rt Fx
        (by rw [hrsp', show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]) (by omega)
        fun _ h ↦ h.elim
    have hrdi' : reg m' .rdi = buf := (hm'.regs _ _ hdi').trans (by
      show env.load 1 8 8 = buf
      rw [hagH 8 _ (by omega) hpre.bufW, ofNat_toNat_eq])
    have hbufOff : ∀ i < 24 * cap, ¬ scratchRet m' Sc (buf + BitVec.ofNat 64 i) := fun i hi hs ↦ by
      have hap := hpre.bufStk
      unfold Apart at hap
      rw [hsb0] at hap
      have hr' : (rspOf m').toNat = R := by rw [hrsp']
      rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by omega) (by omega), hr', toNat_add (by omega)] at hs
      omega
    refine free_call_off (n := 24 * cap) hfree hpc' hpreF hdf' (by rw [hrdi']; exact hpre.live)
      (by rw [hrdi']; exact hbufOff) fun st'' σf hpc'' hrsp'' hsv'' hdf'' Ff hlf hhkf ↦ ?_
    rw [hrdi'] at Ff hlf
    set m'' := st''.data with hm''def
    have hscr' : ∀ q, scratch m' Sc q → scratch m0 S q := fun q hq ↦ by
      unfold scratch at hq
      have e1 : (rspOf m0 - BitVec.ofNat 64 Sc).toNat = R - Sc := toNat_sub_of (by omega)
      rw [hrsp', Runtime.inRange_iff (by rw [e1]; omega), e1] at hq
      exact hscr.mpr ⟨by omega, by omega⟩
    -- `out`'s bytes, kept by `free`.
    have houtKeep : ∀ i < 24, m''.dmem.get? (out + BitVec.ofNat 64 i) = m'.dmem.get? (out + BitVec.ofNat 64 i) :=
      fun i hi ↦ ProverX64V3Clmul.KeccakGkr.Frame.get_eq Ff (hoA.2.2.2.2 i hi) (fun h ↦ by
          have hs := hscr' _ h
          have hap := hoA.2.2.1
          unfold Apart at hap
          rw [hsb0] at hap
          have := hoA.2.1; unfold NoWrap at this
          rw [hscr, toNat_add (by omega)] at hs
          omega) (fun h ↦ by
          have hap : Apart out 24 buf (24 * cap) := hpre.outBuf
          unfold Apart at hap
          have := hoA.2.1; unfold NoWrap at this
          rw [Runtime.inRange_iff (by omega), toNat_add (by omega)] at h
          omega) (k' _ (k0d _ (hoA.1 i hi)))
    -- The result's words.
    have hcur0 : EAt env.mem0 (env.base 2 + BitVec.ofNat 64 0) V := by
      have := hbuf 0 hpre.lenPos
      rw [Nat.mul_zero, hcf] at this
      exact this
    obtain ⟨hv0, hv1, hv2⟩ := eAt_loads hcur0
    have hword : ∀ o (v : Sym), o + 8 ≤ 24 → (∀ t < 8, findWrite 3 (o + t) outWrites = some (v, t)) →
        WordAt m''.dmem (out + BitVec.ofNat 64 o) 8 (v.eval env).toNat := fun o v ho hf ↦
      (wordAt_of_find (q := 3) hm' rfl ho fun t ht ↦ by rw [hmem']; exact hf t ht).of_agree
        fun i hi ↦ by rw [addr_ofNat_add]; exact houtKeep _ (by omega)
    have hpopV : ∀ j < 6, reg m' (pushedAt j) = reg m0 (pushedAt j) := fun j hj ↦ by
      refine (hm'.regs _ _ (hpop' j hj)).trans ?_
      show env.load 0 (32 + 8 * j) 8 = _
      rw [hld0 _ _ (by omega) (hpush j hj), ofNat_toNat_eq]
    have hretx : ∀ j < 8, m'.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
        m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) := fun j hj ↦ by
      have ht : (rspOf m0 + BitVec.ofNat 64 j).toNat = R + j := toNat_add (by omega)
      rw [c' _ fun h ↦ by
          have hap := hoA.2.2.1
          unfold Apart at hap
          rw [hsb0] at hap
          have := hoA.2.1; unfold NoWrap at this
          rw [Runtime.inRange_iff (by omega), ht] at h
          omega]
      refine agree0 _ (fun h ↦ ?_) fun h ↦ ?_
      · rw [Runtime.inRange_iff (by omega), ht, hF] at h; omega
      · have hap := hpre.bufStk
        unfold Apart at hap
        rw [hsb0] at hap
        rw [Runtime.inRange_iff (by omega), ht] at h
        omega
    refine .done _ ⟨by rw [hpc'']; exact ProverX64V3Clmul.Runtime.retOf_congr hrsp' hretx,
      by rw [hrsp'', hrsp'], SavedOff.of (fun q hq ↦ (hsv'' q hq).trans ?_) (KeptOff.trans_off (R := fun _ ↦ False)
        (Kept.off k0') Ff.1 (fun _ h ↦ h.elim) fun _ ↦ .inl),
      hdf'', hhk'.trans hhkf, ⟨?_, ?_, ?_⟩, σf, (Fx.trans Ff).mono (fun q hq ↦ ?_) (fun q hq ↦ ?_), hlf⟩
    · cases q <;> simp [calleeSaved] at hq
      · exact hpopV 0 (by omega)
      · exact hpopV 5 (by omega)
      · exact hpopV 1 (by omega)
      · exact hpopV 2 (by omega)
      · exact hpopV 3 (by omega)
      · exact hpopV 4 (by omega)
    · have := hword 0 _ (by omega) fun t ht ↦ (outWrites_find t ht).1
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Sym.eval, hv0] at this
    · have := hword 8 _ (by omega) fun t ht ↦ (outWrites_find t ht).2.1
      rwa [Sym.eval, hv1] at this
    · have := hword 16 _ (by omega) fun t ht ↦ (outWrites_find t ht).2.2
      rwa [Sym.eval, hv2] at this
    · rcases hq with (h | h | h) | h
      · exact .inl (hscr.mpr (by
          have := (Runtime.inRange_iff (show F.toNat + 80 ≤ 2 ^ 64 by omega)).mp h
          omega))
      · exact .inr (.inr h)
      · exact .inr (.inl h)
      · exact .inl (hscr' q h)
    · rcases hq with h | h
      · exact h.elim
      · exact h
  -- The entry's writes, in either leaf.
  have entry : ∀ (S' : SState) (st1 : MachineState), Match env0 S' st1.data → S'.mem = entryWrites →
      Kept m0.dmem st1.data.dmem ∧ SameOutside m0.dmem st1.data.dmem (InRange F 80) ∧
      (∀ j < 6, WordAt st1.data.dmem (F + BitVec.ofNat 64 (32 + 8 * j)) 8 (reg m0 (pushedAt j)).toNat) ∧
      WordAt st1.data.dmem (F + BitVec.ofNat 64 16) 8 hdr.toNat ∧
      WordAt st1.data.dmem (F + BitVec.ofNat 64 24) 8 out.toNat ∧
      BufAt st1.data.dmem buf len c := by
    intro S' st1 hm1 hmem1
    have s01 : SameOutside m0.dmem st1.data.dmem (InRange F 80) := fun q hq ↦
      hm1.get?_mem0_ro hwf0 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
        rw [hmem1] at hw
        obtain ⟨hr, hoff, hwn⟩ := entryWrites_in w hw
        rw [hr] at hb
        simp only [env0, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [Runtime.inRange_iff (by omega)]
        omega)
    refine ⟨hm1.kept_ro hwf0, s01, fun j hj ↦ ?_, ?_, ?_, fun x hx ↦ ?_⟩
    · have := wordAt_of_find (q := 0) (o := 32 + 8 * j) (v := .reg (pushedAt j)) hm1 rfl (by omega)
        fun t ht ↦ by rw [hmem1]; exact entryWrites_pushed j hj t ht
      exact this
    · have := wordAt_of_find (q := 0) (o := 16) (v := .ptr 1 0) hm1 rfl (by omega)
        fun t ht ↦ by rw [hmem1]; exact (entryWrites_spill t ht).1
      simp only [Sym.eval, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      exact this
    · exact wordAt_of_find (q := 0) (o := 24) (v := .reg .rdi) hm1 rfl (by omega)
        fun t ht ↦ by rw [hmem1]; exact (entryWrites_spill t ht).2
    · refine eAt_of_agree (hpre.cur x hx) fun t ht ↦ s01 _ fun hin ↦ ?_
      have hb := hbufF
      unfold Apart at hb
      rw [addr_ofNat_add, Runtime.inRange_iff (by omega), toNat_add (by omega)] at hin
      omega
  refine walk_then hp wEntry hwf0 (by simp [AllOf, Stop.RetOk]) rfl hm0
    ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩ <;> obtain ⟨hm1, hc1, hpc1⟩ := h
  · -- No coordinate: `L7`.
    obtain ⟨hmem1, hsp1, hsi1⟩ := entryNone
    obtain ⟨k01', s01, hpush, h16, h24, hbuf1⟩ := entry _ st1 hm1 hmem1
    have hn0 : point.length = 0 := by
      have hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx)) (.lit 0)).eval env0 = true :=
        hc1.1
      simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
        beq_iff_eq] at hc
      change reg m0 .rcx = _ at hc
      rw [hpre.rcx] at hc
      have := congrArg BitVec.toNat hc
      have := hptA.2.1
      unfold NoWrap at this
      simp only [BitVec.toNat_ofNat] at *
      omega
    have hnil : point = [] := List.eq_nil_of_length_eq_zero hn0
    exact exit st1.data st1 c k01' s01 hpush h16 h24 hpc1
      ((hm1.regs _ _ hsp1).trans (by show F + BitVec.ofInt 64 8 = _; rfl))
      ((hm1.regs _ _ hsi1).trans hlenE) (hm1.df.trans hpre.df) (fun _ h ↦ h) (fun _ _ ↦ rfl) hbuf1
      (by rw [hV, hnil]; rfl)
  -- The coordinates.
  obtain ⟨hmem1, hsp1, hax1, hsi1, hdi1, hr91, hr101, hr111, hr141, hv01⟩ := entryLoop
  obtain ⟨k01', s01, hpush, h16, h24, hbuf1⟩ := entry _ st1 hm1 hmem1
  have hn0 : point.length ≠ 0 := by
    have hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx)) (.lit 0)).eval env0 = false :=
      hc1.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
      beq_eq_false_iff_ne] at hc
    change reg m0 .rcx ≠ _ at hc
    rw [hpre.rcx] at hc
    intro h0
    exact hc (by rw [h0])
  have hptnw : NoWrap rdx0 (24 * point.length) := hptA.2.1
  have hptnw' : rdx0.toNat + 24 * point.length ≤ 2 ^ 64 := hptnw
  set pend := rdx0 + BitVec.ofNat 64 (24 * point.length) with hpend
  have hrdiE : rdiS.eval env0 = pend := by
    simp only [rdiS, Sym.eval, BinOp.apply, low_W64, ext_W64]
    show reg m0 .rdx + (reg m0 .rcx + reg m0 .rcx * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = pend
    rw [hpre.rcx, hpend]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hlenR : (Sym.load 1 16 8).eval env0 = BitVec.ofNat 64 len := hlenE
  refine outer_run (F := F) (pend := pend) (rdx0 := rdx0) (m1 := st1.data) (v := V) hp
    (fun i hi ↦ k01' _ (hbm i (by omega))) (by unfold NoWrap at hbnw ⊢; omega)
    (fun i hi ↦ eAt_of_agree (hpre.pointAt i hi) fun t ht ↦ s01 _ fun hin ↦ ?_)
    hptnw (Apart.mono' hpre.pointBuf le_rfl (by omega)) hpend
    (fun st c' hpc B hbuf hv ↦ exit st1.data st c' k01' s01 hpush h16 h24 hpc B.rsp B.rsi B.df B.kept B.same
      hbuf hv) _ 0 len c st1 rfl rfl
    ⟨hpc1, ⟨(hm1.regs _ _ hsp1).trans (by show F + BitVec.ofInt 64 8 = _; rfl),
      (hm1.regs _ _ hsi1).trans hlenR, (hm1.regs _ _ hdi1).trans hrdiE,
      (hm1.regs _ _ hr91).trans hbufE, ?_, ?_, ?_, hm1.df.trans hpre.df, fun _ h ↦ h, fun _ _ ↦ rfl⟩,
      (hm1.regs _ _ hax1).trans (by
        rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl),
      (hm1.regs _ _ hr141).trans hlenR, Nat.pos_of_ne_zero hn0, le_rfl, hbuf1⟩
  · have ha := areaF hptA
    unfold Apart at ha
    rw [addr_ofNat_add, Runtime.inRange_iff (by omega), toNat_add (by omega), hF] at hin
    omega
  · rw [show reg st1.data .r10 = r10S.eval env0 from hm1.regs _ _ hr101]
    simp only [r10S, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (Sym.load 1 16 8).eval env0 = env0.load 1 16 8 from rfl] at hlenR
    rw [hlenR, and_not1, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [show reg st1.data .r11 = r11S.eval env0 from hm1.regs _ _ hr111]
    simp only [r11S, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (Sym.load 1 16 8).eval env0 = env0.load 1 16 8 from rfl] at hlenR
    rw [hlenR, and_not1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [xmm_of_vreg hm1 hv01]
    exact hx0E

end

#guard_axioms ProverX64V3Clmul.Mle.FoldLadder.fold_ladder_spec

end ProverX64V3Clmul.Mle.FoldLadder
