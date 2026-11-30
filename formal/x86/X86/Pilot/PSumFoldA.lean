module

public import X86.Pilot.PSumFoldKit
public meta import X86.Code.F.Sumcheck_product_sumcheck
public meta import X86.Sym

/-!
# `sumcheck::product_sumcheck`: the push and `fold(a)` (176 to 195)

`w176` writes the challenge at the point's slot `ptr + 16 len` (region 1), the new length to the point's header and
to its copy at 0 (`afterNew` with `H` the frame's first 32 bytes, the point's block "moved" onto itself), then calls
`fold(a)` into 104 (`foldCall`).
-/

namespace X86.Pilot.PSumFoldA

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumStep X86.Pilot.PSumSmp X86.Pilot.PSumFreeKit X86.Pilot.PSumNewKit X86.Pilot.PSumFoldKit
  X86.Pilot.PSumWalks X86.Code.F.Sumcheck_product_sumcheck
open X86.Pilot.StackOpenDefs (psOf PSOk at')
open X86.Pilot.ADCallees (InAny blkR)

@[expose] public section

theorem shl4 (i : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * i) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount Width.W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
  omega

/-- A push: the first `n` elements' bytes kept. -/
theorem elP_push {d d' : DataMem} {p : BitVec 64} {n : Nat}
    (h : ∀ i < 16 * n, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    elP d' p (n + 1) = elP d p n ++
      [(word d' (p + BitVec.ofNat 64 (16 * n)), word d' (p + BitVec.ofNat 64 (16 * n + 8)))] := by
  unfold elP
  rw [List.range_succ, List.map_append]
  congr 1
  exact elP_moved h

section
variable [AllocModel] [XHost]

/-- What the push leaves at the call. -/
structure PushOut (m : MachineData) (g : G) (c : V) (d d2 : DataMem) : Prop where
  fr : SameOutside m.dmem d2 (Wr m)
  ko : KeptOut m.dmem d2 (Blk0 m)
  lv : LiveK m d2
  ws : WordsAt d2 (B m) (svWs m ++ rWs m)
  mem : Mem m d2 (vs0 m)
  ep : vecP d2 (pV m) = g.pt ++ [ofV c]
  lp : word d2 (B m) = BitVec.ofNat 64 (g.pt.length + 1)
  cap : word d2 (pV m) = word d (pV m)
  hdr : ∀ v ∈ [aV m, bV m, sV m], word d2 v = word d v ∧ ptrAt d2 v = ptrAt d v ∧ lenAt d2 v = lenAt d v
  vec : ∀ v ∈ [aV m, bV m, sV m], vecP d2 v = vecP d v
  ps : psAt m d2 = psAt m d

/-- **The push's writes**: the length copy, the point's length, the slot. -/
theorem pushState {k : Nat} {m : MachineData} (hpre : Pre m) {g : G} {c : V} {st : MachineState}
    (hA : At176 k m g c st) {sl : BitVec 64} (hsl : sl = ptrAt st.data.dmem (pV m) + BitVec.ofNat 64 (16 * g.pt.length))
    {d2 : DataMem} (hfw : SameOutside st.data.dmem d2 fun a =>
      ((rspOf m).toNat - 208 ≤ a.toNat ∧ a.toNat < (rspOf m).toNat - 192) ∨
        ((rspOf m).toNat - 176 ≤ a.toNat ∧ a.toNat < (rspOf m).toNat - 168) ∨
        (sl.toNat ≤ a.toNat ∧ a.toNat < sl.toNat + 16))
    (hk2 : Kept st.data.dmem d2) (wB : word d2 (B m) = BitVec.ofNat 64 (g.pt.length + 1))
    (wL : word d2 (B m + BitVec.ofNat 64 24) = BitVec.ofNat 64 (g.pt.length + 1))
    (wS0 : word d2 sl = (ofV c).1) (wS8 : word d2 (sl + BitVec.ofNat 64 8) = (ofV c).2) :
    PushOut m g c st.data.dmem d2 := by
  have bd := hA.bd
  obtain ⟨hsp0, hhi, hb0, hr0, hs0, hsz0, hal0⟩ := geo hpre
  have hK : KS = 856 := rfl
  have hSG := hpre.sG
  unfold Apart at hSG
  rw [hs0, hsz0] at hSG
  -- the point's slot, in its block
  have hV := hA.mem.vec (pV m) (by simp [vs0])
  have hlen : lenAt st.data.dmem (pV m) = g.pt.length := by rw [← vecP_len, hA.ep]
  have hroom := hA.room
  have hcp := hV.capOk
  have hc : capAt st.data.dmem (pV m) ≠ 0 := by omega
  obtain ⟨-, hlv0, hM0, hN0, hG0, hH0⟩ := hV.own hc
  have hR : blkR st.data.dmem (pV m) 16 = (ptrAt st.data.dmem (pV m), capAt st.data.dmem (pV m) * 16) := by
    simp only [blkR, blkAt, hc, ↓reduceIte]
  have hN0' := hN0
  unfold NoWrap at hN0'
  have hslT : sl.toNat = (ptrAt st.data.dmem (pV m)).toNat + 16 * g.pt.length := by
    rw [hsl, toNat_add_ofNat _ _ (by omega)]
  have hslM : Mapped st.data.dmem sl 16 := by rw [hsl]; exact hM0.shift (by omega)
  have hslN : NoWrap sl 16 := by unfold NoWrap; rw [hslT]; omega
  have hSB : Apart (Stack m).1 (Stack m).2 (ptrAt st.data.dmem (pV m)) (capAt st.data.dmem (pV m) * 16) := by
    have h := (List.pairwise_append.mp hA.mem.sep).2.2 (Stack m) (by simp [wrL]) _
      (List.mem_map_of_mem (show pV m ∈ vs0 m by simp [vs0]))
    rw [hR] at h
    exact h (by simp [Stack]) (by omega)
  have hAB : Apart (aV m) 24 (ptrAt st.data.dmem (pV m)) (capAt st.data.dmem (pV m) * 16) := by
    have h := (List.pairwise_append.mp hA.mem.sep).2.2 (aV m, 24) (by simp [wrL]) _
      (List.mem_map_of_mem (show pV m ∈ vs0 m by simp [vs0]))
    rw [hR] at h
    exact h (by simp) (by omega)
  unfold Apart at hSB hAB
  rw [hs0, hsz0] at hSB
  have haM : Mapped st.data.dmem (aV m) 24 :=
    mapped_wr hpre bd (r := (aV m, 24)) (by simp [wrL]) (hpre.wMap (aV m, 24) (by simp)).1
  have haN : NoWrap (aV m) 24 := (hpre.wMap (aV m, 24) (by simp)).2
  obtain ⟨a1, -, -⟩ := PSumHead.sep3 hpre
  unfold Apart at a1
  rw [hs0, hsz0] at a1
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  unfold Apart at hG0
  have hl2 : ∀ q, live d2 q = live st.data.dmem q := live_eq hfw fun i hi h => by
    have e := toNat_add_ofNat base i (by omega)
    rcases h with h | h | h <;> rw [e] at h <;> omega
  have hBN : NoWrap (B m) 32 := by unfold NoWrap; rw [hb0]; omega
  have hBS : ∀ q, InRange (B m) 32 q → InRange (Stack m).1 (Stack m).2 q := fun q h => by
    rw [inRange_iff hBN, hb0] at h; rw [stack_iff hpre]; omega
  have o1 : NewOut m (B m, 32) st.data.dmem d2 [aV m, bV m, sV m] (blkR st.data.dmem (pV m) 16) := by
    refine afterNew (ol := [pV m]) hpre bd.fr bd.ko bd.lv bd.ws hA.mem (by simp [hd5, vs0]) (hfw.mono fun a h => ?_)
      (fun q h => ⟨0, by decide, Stack m, rfl, hBS q h⟩) (fun o ho h => ?_) (fun v hv i hi h => ?_)
      (fun q _ _ _ => hl2 q) (KeptOut.of_kept hk2 _)
      (fun i hi ho => absurd ⟨_, List.mem_singleton_self _, inRange_add (blk_nw hV) hi⟩ ho)
      (fun _ => ⟨blk_nw hV, by rw [hR]; unfold Apart; exact hG0⟩)
    · rcases h with h | h | h
      · by_cases hlt : a.toNat < (rspOf m).toNat - 200
        · refine .inl ?_
          have hw : (W KS m).toNat = (rspOf m).toNat - (stack + KS) := hs0
          rw [Blw, inRange_iff (by rw [hw]; omega), hw]
          omega
        · exact .inr (.inl (by rw [inRange_iff hBN, hb0]; omega))
      · exact .inr (.inl (by rw [inRange_iff hBN, hb0]; omega))
      · refine .inr (.inr (.inl ⟨_, List.mem_singleton_self _, ?_⟩))
        show InRange (blkR st.data.dmem (pV m) 16).1 (blkR st.data.dmem (pV m) 16).2 a
        rw [hR, inRange_iff hN0]
        omega
    · rw [inRange_iff hBN, fa_nat hpre (by omega), hb0] at h
      omega
    · have hs := hBS _ h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact wrT_out hpre (r := (aV m, 24)) (by simp [wrT]) hi hs
      · exact wrT_out hpre (r := (bV m, 24)) (by simp [wrT]) hi hs
      · rw [sV, at_add] at hs; exact ps_out hpre (by omega) hs
  -- the point at the call
  have hpw : ∀ o, o + 8 ≤ 16 → word d2 (pV m + BitVec.ofNat 64 o) =
      word st.data.dmem (pV m + BitVec.ofNat 64 o) := fun o ho => hfw.word fun i hi h => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, pV, fa, BitVec.add_assoc, ← BitVec.ofNat_add] at h
    have e : (B m + BitVec.ofNat 64 (8 + (o + i))).toNat = (rspOf m).toNat - 200 + (8 + (o + i)) :=
      fa_nat hpre (by omega)
    rcases h with h | h | h <;> rw [e] at h <;> omega
  have hp0 : word d2 (pV m) = word st.data.dmem (pV m) := by
    have := hpw 0 (by decide); simp only [BitVec.add_zero] at this; exact this
  have hp8 : ptrAt d2 (pV m) = ptrAt st.data.dmem (pV m) := hpw 8 (by decide)
  have hcap2 : capAt d2 (pV m) = capAt st.data.dmem (pV m) := by unfold capAt; rw [hp0]
  have hlen2 : lenAt d2 (pV m) = g.pt.length + 1 := by
    show (word d2 (pV m + BitVec.ofNat 64 16)).toNat = _
    rw [show pV m + BitVec.ofNat 64 16 = B m + BitVec.ofNat 64 24 by
      unfold pV fa; rw [BitVec.add_assoc, ← BitVec.ofNat_add], wL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hV2 : VecAt d2 (pV m) 16 := by
    refine ⟨by rw [hlen2, hcap2]; omega, by rw [hcap2]; exact hcp, fun h0 => ?_⟩
    rw [hcap2] at h0 ⊢
    rw [hp8]
    obtain ⟨o1', -, -, -, -, -⟩ := hV.own hc
    exact ⟨o1', by rw [hl2]; exact hlv0, hM0.of_kept hk2, hN0, by unfold Apart; exact hG0, hH0⟩
  have hb2 : blkR d2 (pV m) 16 = blkR st.data.dmem (pV m) 16 := by
    simp only [blkR, blkAt, hcap2, hp8]
  have psK1 := o1.psKeep hpre bd.fr (fun i hi h => ps_out hpre hi (hBS _ h)) (by simp)
    (hA.mem.vec (sV m) (by simp [vs0]))
  have mem2 : Mem m d2 (vs0 m) := memNew o1 hV2 hb2 ⟨(o1.vec (sV m) (by simp)).1, o1.mkv⟩
    (psK1.2.1.trans hA.mem.ground) (by rw [psK1.2.2]; exact hA.mem.n4)
  have hep2 : vecP d2 (pV m) = g.pt ++ [ofV c] := by
    show elP d2 (ptrAt d2 (pV m)) (lenAt d2 (pV m)) = _
    rw [hlen2, hp8, elP_push fun i hi => hfw _ fun h => ?_]
    · rw [← hsl, wS0, show ptrAt st.data.dmem (pV m) + BitVec.ofNat 64 (16 * g.pt.length + 8) =
        sl + BitVec.ofNat 64 8 by rw [hsl, BitVec.add_assoc, ← BitVec.ofNat_add], wS8]
      show elP st.data.dmem (ptrAt st.data.dmem (pV m)) g.pt.length ++ [((ofV c).1, (ofV c).2)] = g.pt ++ [ofV c]
      rw [← hlen]
      exact congrArg (· ++ [ofV c]) hA.ep
    · have e := toNat_add_ofNat (ptrAt st.data.dmem (pV m)) i (by omega)
      rcases h with h | h | h <;> rw [e] at h
      · omega
      · omega
      · rw [hslT] at h; omega
  exact ⟨o1.fr, o1.ko, o1.lv, o1.ws, mem2, hep2, wB, hp0, o1.hdr, fun v hv => (o1.vec v hv).2.1, psK1.1⟩

/-- **The push and `fold(a)`.** -/
theorem foldAOk {k : Nat} (hp : Placed code k)
    (hfo : Spec (Labels.label X86.Code.F.Multilinear_fold.sym) MlFold.Pre MlFold.Post) : FoldAOk k := by
  intro m g c st hpre hA
  have bd := hA.bd
  obtain ⟨hsp0, hhi, hb0, hr0, hs0, hsz0, hal0⟩ := geo hpre
  have hK : KS = 856 := rfl
  have hSG := hpre.sG
  unfold Apart at hSG
  rw [hs0, hsz0] at hSG
  -- the point's slot, in its block
  have hV := hA.mem.vec (pV m) (by simp [vs0])
  have hlen : lenAt st.data.dmem (pV m) = g.pt.length := by rw [← vecP_len, hA.ep]
  have hroom := hA.room
  have hcp := hV.capOk
  have hc : capAt st.data.dmem (pV m) ≠ 0 := by omega
  obtain ⟨-, hlv0, hM0, hN0, hG0, hH0⟩ := hV.own hc
  have hR : blkR st.data.dmem (pV m) 16 = (ptrAt st.data.dmem (pV m), capAt st.data.dmem (pV m) * 16) := by
    simp only [blkR, blkAt, hc, ↓reduceIte]
  have hN0' := hN0
  unfold NoWrap at hN0'
  obtain ⟨sl, hsl⟩ : ∃ sl, sl = ptrAt st.data.dmem (pV m) + BitVec.ofNat 64 (16 * g.pt.length) := ⟨_, rfl⟩
  have hslT : sl.toNat = (ptrAt st.data.dmem (pV m)).toNat + 16 * g.pt.length := by
    rw [hsl, toNat_add_ofNat _ _ (by omega)]
  have hslM : Mapped st.data.dmem sl 16 := by rw [hsl]; exact hM0.shift (by omega)
  have hslN : NoWrap sl 16 := by unfold NoWrap; rw [hslT]; omega
  have hSB : Apart (Stack m).1 (Stack m).2 (ptrAt st.data.dmem (pV m)) (capAt st.data.dmem (pV m) * 16) := by
    have h := (List.pairwise_append.mp hA.mem.sep).2.2 (Stack m) (by simp [wrL]) _
      (List.mem_map_of_mem (show pV m ∈ vs0 m by simp [vs0]))
    rw [hR] at h
    exact h (by simp [Stack]) (by omega)
  have hAB : Apart (aV m) 24 (ptrAt st.data.dmem (pV m)) (capAt st.data.dmem (pV m) * 16) := by
    have h := (List.pairwise_append.mp hA.mem.sep).2.2 (aV m, 24) (by simp [wrL]) _
      (List.mem_map_of_mem (show pV m ∈ vs0 m by simp [vs0]))
    rw [hR] at h
    exact h (by simp) (by omega)
  unfold Apart at hSB hAB
  rw [hs0, hsz0] at hSB
  have haM : Mapped st.data.dmem (aV m) 24 :=
    mapped_wr hpre bd (r := (aV m, 24)) (by simp [wrL]) (hpre.wMap (aV m, 24) (by simp)).1
  have haN : NoWrap (aV m) 24 := (hpre.wMap (aV m, 24) (by simp)).2
  obtain ⟨a1, -, -⟩ := PSumHead.sep3 hpre
  unfold Apart at a1
  rw [hs0, hsz0] at a1
  -- the walk
  let E := Env.ofMachine st.data [(r0 m, 232), (sl, 16), (aV m, 24)] (fun _ => 0) (Host.addrOf (k + 195)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨r0_ok hpre bd, ⟨hslM, hslN⟩, ⟨haM, haN⟩, trivial⟩
    (List.Pairwise.cons (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · show Apart (r0 m) 232 sl 16; unfold Apart; rw [hr0, hslT]; omega
      · show Apart (r0 m) 232 (aV m) 24; unfold Apart; rw [hr0]; omega)
      (List.Pairwise.cons (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; show Apart sl 16 (aV m) 24; unfold Apart; rw [hslT]; omega)
        (List.Pairwise.cons (fun _ h => by cases h) .nil)))
  have hsp : rspOf st.data = r0 m + BitVec.ofNat 64 16 := bd.rsp.trans (b_r0 m)
  have hl0 : ∀ o, o + 16 + 8 ≤ 232 → E.load 0 (o + 16) 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => by rw [load_eq (r := 0) rfl (r0_ok hpre bd).1 ho, r0_add]
  have hptrw : word st.data.dmem (B m + BitVec.ofNat 64 16) = ptrAt st.data.dmem (pV m) := by
    unfold ptrAt pV fa; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hm0 : Match E (init [232, 16, 24] [(.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  have hm : Match E S176 st.data := ((hm0.withAlign (r := 0) (k := 4) (r0_al hpre)).withAlias
    (x := .bin .add .W64 (.load 0 32 8) (.bin .shl .W64 (.reg .r15) (.lit 4))) (r := 1) (o := 0) (by
      rw [Env.base_eq (r := 1) rfl]
      show BinOp.apply .add .W64 (E.load 0 (16 + 16) 8)
        (BinOp.apply .shl .W64 (reg st.data .r15) (BitVec.ofNat 64 4)) = _
      rw [hl0 16 (by decide), hptrw, hA.r15, shl4, PSumHead.add_ev, ← hsl]
      simp)).withAlias (x := .load 0 72 8) (r := 2) (o := 0) (by
      rw [Env.base_eq (r := 2) rfl]
      show E.load 0 (56 + 16) 8 = _
      rw [hl0 56 (by decide), bd.ws (56, aV m) (by simp [svWs, rWs])]
      simp)
  ok_split w176_ok with k0 ax cx dx si di bp sp r8' r9' r13' r15' ra m40 m16 m18 m10 ww rg
  simp only [PSumWalks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at k0
  obtain ⟨hbx, -, -, h12, h14⟩ := k0
  refine walk_then hp w176 hwf (by walk_ret) hA.pc hm ⟨fun st2 ⟨hm2, _, hpc2⟩ => ?_, trivial⟩
  have hfw := hm2.sameOutside_within hwf ww
  have hk2 : Kept st.data.dmem st2.data.dmem := hm2.kept hwf
  have hwd : ∀ (r o : Nat) (b : BitVec 64) (sz : Nat), E.regions[r]? = some (b, sz) → w176.S0.regions[r]? = some sz →
      o + 8 ≤ sz → word st2.data.dmem (b + BitVec.ofNat 64 o) = (loadSym w176.S0.mem r o 8).eval E :=
    fun r o b sz hb hr ho => Sym.Match.word hm2 hwf hr hb ho
  -- the written words
  have wB : word st2.data.dmem (B m) = BitVec.ofNat 64 (g.pt.length + 1) := by
    have h := hwd 0 16 (r0 m) 232 rfl (by rw [rg]; rfl) (by decide)
    rw [m16, show r0 m + BitVec.ofNat 64 16 = B m by rw [b_r0]] at h
    rw [h]
    show BinOp.apply .add .W64 (reg st.data .r15) (BitVec.ofNat 64 1) = _
    rw [hA.r15, PSumHead.add_ev, BitVec.ofNat_add]
  have wL : word st2.data.dmem (B m + BitVec.ofNat 64 24) = BitVec.ofNat 64 (g.pt.length + 1) := by
    have h := hwd 0 40 (r0 m) 232 rfl (by rw [rg]; rfl) (by decide)
    rw [m40, show r0 m + BitVec.ofNat 64 40 = B m + BitVec.ofNat 64 24 from r0_add m 24] at h
    rw [h]
    show BinOp.apply .add .W64 (reg st.data .r15) (BitVec.ofNat 64 1) = _
    rw [hA.r15, PSumHead.add_ev, BitVec.ofNat_add]
  have wS0 : word st2.data.dmem sl = (ofV c).1 := by
    have h := hwd 1 0 sl 16 rfl (by rw [rg]; rfl) (by decide)
    rw [m10, BitVec.add_zero] at h
    rw [h]
    exact hA.rbx
  have wS8 : word st2.data.dmem (sl + BitVec.ofNat 64 8) = (ofV c).2 := by
    have h := hwd 1 8 sl 16 rfl (by rw [rg]; rfl) (by decide)
    rw [m18] at h
    rw [h]
    exact hA.r12
  -- what the walk writes: the frame's first bytes, the slot
  have e0 : E.regions[0]? = some (r0 m, 232) := rfl
  have e1 : E.regions[1]? = some (sl, 16) := rfl
  have hcl : ∀ a : BitVec 64, (∃ p ∈ [(0, 8, 24), (0, 40, 48), (1, 0, 16)], ∃ b sz, E.regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) →
      ((rspOf m).toNat - 208 ≤ a.toNat ∧ a.toNat < (rspOf m).toNat - 192) ∨
        ((rspOf m).toNat - 176 ≤ a.toNat ∧ a.toNat < (rspOf m).toNat - 168) ∨
        (sl.toNat ≤ a.toNat ∧ a.toNat < sl.toNat + 16) := by
    rintro a ⟨p, hp, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · have hb' := Option.some.inj (e0.symm.trans hb); cases hb'; simp only at h1 h2; rw [hr0] at h1 h2; omega
    · have hb' := Option.some.inj (e0.symm.trans hb); cases hb'; simp only at h1 h2; rw [hr0] at h1 h2; omega
    · have hb' := Option.some.inj (e1.symm.trans hb); cases hb'; simp only at h1 h2; omega
  have po := pushState hpre hA hsl (hfw.mono hcl) hk2 wB wL wS0 wS8
  -- `fold(a)`
  have hhd : ∀ v ∈ vs0 m, ∀ j < 24, ¬InRange (oV m) 24 (v + BitVec.ofNat 64 j) := by
    intro v hv j hj h
    have hs := ov_stack hpre h
    simp only [vs0, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact wrT_out hpre (r := (aV m, 24)) (by simp [wrT]) hj hs
    · exact wrT_out hpre (r := (bV m, 24)) (by simp [wrT]) hj hs
    · rw [sV, at_add] at hs; exact ps_out hpre (by omega) hs
    · rw [inRange_iff (show NoWrap (oV m) 24 by unfold NoWrap; rw [ov_nat hpre]; omega), ov_nat hpre, pV, fa,
        BitVec.add_assoc,
        ← BitVec.ofNat_add, fa_nat hpre (by omega)] at h
      omega
  have hla : E.load 2 8 8 = ptrAt st.data.dmem (aV m) := load_eq (r := 2) rfl haM (by decide)
  have hla16 : E.load 2 16 8 = word st.data.dmem (aV m + BitVec.ofNat 64 16) := load_eq (r := 2) rfl haM (by decide)
  have hw48 : E.load 0 (48 + 16) 8 = BitVec.ofNat 64 (wOf m) :=
    (hl0 48 (by decide)).trans (bd.ws (48, BitVec.ofNat 64 (wOf m)) (by simp [svWs, rWs]))
  have hw56 : E.load 0 (56 + 16) 8 = aV m := (hl0 56 (by decide)).trans (bd.ws (56, aV m) (by simp [svWs, rWs]))
  have hoa := po.hdr (aV m) (by simp)
  refine foldCall hfo hpre po.fr po.ko po.lv po.ws po.mem (by simp [hd5, vs0]) hhd (by simp [vs0])
    (show aV m ∈ vs0 m by simp [vs0]) (by rw [hoa.2.2, ← vecP_len, hA.ea]; exact hA.gk.gt)
    ((hm2.regs .rsp _ sp).trans (eval_ptr rfl 8)) (hm2.df.trans bd.df)
    ((reg_of hm2 di).trans ((eval_ptr rfl 120).trans (r0_add m 104))) ((reg_of hm2 si).trans (hla.trans hoa.2.1.symm))
    ((reg_of hm2 dx).trans (by
      show E.load 2 16 8 = _
      rw [hla16, hoa.2.2]; unfold lenAt; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]))
    ((reg_of hm2 cx).trans hw48) ((reg_of hm2 r8').trans hA.rbx) ((reg_of hm2 r9').trans hA.r12) hpc2
    fun st3 hpc3 hsp3 hdf3 hcs o3 mem3 hea psK3 => .done _ ?_
  have hnl : (nx m g c).pt.length = g.pt.length + 1 := by simp [nx]
  refine ⟨hpc3, ⟨⟨hsp3, o3.ws, hdf3, o3.fr, o3.ko, o3.lv⟩, hA.gk, (o3.vec (pV m) (by simp [vs0])).2.1.trans po.ep,
    ?_, ?_, ⟨?_, fun r s' h => hA.tr.cont r s' ?_⟩, (hcs .r13 rfl).trans ((reg_of hm2 r13').trans hw56),
    (hcs .r14 rfl).trans ((hm2.regs .r14 _ h14).trans hA.r14), (hcs .r15 rfl).trans ((reg_of hm2 r15').trans hw48)⟩,
    mem3, by rw [hea, po.vec (aV m) (by simp), hA.ea]; rfl,
    (o3.vec (bV m) (by simp [vs0])).2.1.trans ((po.vec (bV m) (by simp)).trans hA.eb), ?_,
    (hcs .rbx rfl).trans ((hm2.regs .rbx _ hbx).trans hA.rbx),
    (hcs .r12 rfl).trans ((hm2.regs .r12 _ h12).trans hA.r12)⟩
  · rw [hnl, o3.lp fun i hi h => by
      rw [inRange_iff (show NoWrap (oV m) 24 by unfold NoWrap; rw [ov_nat hpre]; omega), ov_nat hpre,
        fa_nat hpre (by omega)] at h
      omega]
    exact po.lp
  · rw [hnl]
    show (word st3.data.dmem (pV m)).toNat ≤ _
    rw [(o3.hdr (pV m) (by simp [vs0])).1, po.cap]
    exact hA.pcap
  · rw [(o3.hdr (sV m) (by simp [vs0])).2.2, (po.hdr (sV m) (by simp)).2.2]; exact hA.tr.slen
  · rw [← po.ps, ← psK3]; exact h
  · rw [(hcs .rbp rfl).trans ((reg_of hm2 bp).trans hla), (o3.hdr (aV m) (by simp [vs0])).2.1, hoa.2.1]

end

end

end X86.Pilot.PSumFoldA
