module

public import X86.Pilot.ADGrind3
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s grind: the batches

A batch (`turn187`): `first_nonce` over `64 b` to `64 b + 64` (saturated) on the clone's lanes, the nonce's lane
`lnB`, mask `3`; it finds the least passing nonce `n` (`F196`), or nothing and the loop goes on. `searchLoop`: from the
loop's head to the find, by `Sym.loop` over `n / 64 - b`.
-/

namespace X86.Pilot.ADGrind

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.SampleVecModel
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

/-- **A transcript in the frame, through writes that miss it.** -/
theorem fsO_keep {m : MachineData} {d d' : DataMem} {o : Nat} {f : Fs} (h : FsAtO m d o f) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ i < 232, ¬X (fa m o + BitVec.ofNat 64 i)) : FsAtO m d' o f :=
  ⟨(fsOf_congr fun i hi => hf _ (hX i hi)).trans h.1, (hf.word fun i hi => hX i (by omega)).trans h.2⟩

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

theorem faI_nat (hpre : Pre K Kc m) {o i : Nat} (h : o + i < 1000) :
    (fa m o + BitVec.ofNat 64 i).toNat = (R0 m).toNat + 8 + o + i := by
  obtain ⟨f0, -, f2⟩ := fa_win hpre (o := o) (n := i) (by omega)
  obtain ⟨-, -, h3, -, -, -, hr, -⟩ := geo hpre
  rw [toNat_add_ofNat _ _ (by omega), f0]

/-- **The nonce found** (196): RAX 1, RDX the nonce `n`. -/
structure F196 (k K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop extends GB K m st where
  pc : st.pc = Host.addrOf (k + 196)
  fs : FsAt m st.data.dmem (f1 (inOf m))
  r13 : st.data.regs.get64 .r13 = fa m 744
  rax : st.data.regs.get64 .rax = 1
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 n

/-- **A batch** (187 to 196, or back to 187). -/
theorem turn187 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n b : Nat}
    (hn : IsNonce (f1 (inOf m)) lamBits n) (hn1 : n + 1 < 2 ^ 64) {st : MachineState} (hA : L187 k K m n b st) :
    Eventually stepX (fun st' => F196 k K m n st' ∨ L187 k K m n (b + 1) st' ∧ b < n / 64) st := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨-, -, h3, -, hg, -, hr, -⟩ := geo hpre
  have hle := hA.le
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 196)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr13 : st.data.regs.get64 .r13 = R0 m + BitVec.ofNat 64 752 := hA.r13.trans (r0_fa m rfl).symm
  have hm : Match E S187 st.data := by match_with using [S187] [hrsp, hr13] []
  ok_split w187_ok with k187 hbx hcx hdx hsi hdi hsp h8 h13 r0 hww hrg
  walk_open hp w187 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 744 := (reg_of hm1 hdi).trans ((eval_ptr rfl 752).trans (r0_fa m rfl))
  have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 (lnB m) := (reg_of hm1 hsi).trans hA.r12
  have hlnB : lnB m ≤ 16 := laneN_fs (f1_pend m)
  have hE1 : Env0 K m st1.data := (env0_body hpre hA.bd).lo hpre hf1 (lim_lo hpre (by decide)) hk1 hm1.df
  have hmk := masks_lo hpre hf1 (lim_lo hpre (by decide)) (masks_body hpre hA.bd)
  have hb64 : 64 * b < 2 ^ 64 := by omega
  have hP := fn_pre hpre hE1 hsp1 hdi1 (a := lnB m) (by omega) hsi1 hmk
  have hcl1 : FsAtO m st1.data.dmem 720 (fB m) := fsO_keep hA.cl hf1 fun i hi ⟨p, hp, a, b'⟩ => by
    rw [faI_nat hpre (by omega)] at a b'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; dsimp only at a b'; omega
  refine call_leaf hpc1 hc.fn hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hres, hf2, hsv2⟩ := hq
  have htpl : FirstNonce.tplState st1.data = (fB m).state := by
    unfold FirstNonce.tplState
    rw [show FirstNonce.tplOf st1.data = fa m 744 from hdi1, ← fa_off m 720 24, ← hcl1.1]
    rfl
  have hat : FirstNonce.atOf st1.data = lnB m := by
    unfold FirstNonce.atOf
    rw [show st1.data.regs.get64 .rsi = _ from hsi1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show lnB m < 2 ^ 64 by omega)]
  have hmask : FirstNonce.maskOf st1.data = BitVec.ofNat 64 3 := reg_of hm1 h8
  have hs : FirstNonce.sOf st1.data = 64 * b := by
    unfold FirstNonce.sOf
    rw [show st1.data.regs.get64 .rdx = _ from (reg_of hm1 hdx).trans hA.r14, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hb64]
  have hcx1 : reg st1.data .rcx = GFr.enB (BitVec.ofNat 64 (64 * b)) := by
    refine (reg_of hm1 hcx).trans ?_
    show (if CmpOp.apply .addC .W64 (BitVec.ofNat 64 64) (st.data.regs.get64 .rbx) = true then
      st.data.regs.get64 .r15 else BinOp.apply .add .W64 (BitVec.ofNat 64 64) (st.data.regs.get64 .rbx)) = _
    rw [hA.r15, hA.rbx, GrindTask.end_eq]
    rfl
  have he : FirstNonce.eOf st1.data = (GFr.enB (BitVec.ofNat 64 (64 * b))).toNat := by
    unfold FirstNonce.eOf; rw [show st1.data.regs.get64 .rcx = _ from hcx1]
  have e64 : (BitVec.ofNat 64 (64 * b)).toNat = 64 * b := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb64]
  obtain ⟨n1, n2⟩ := GFr.enB_toNat (bb := BitVec.ofNat 64 (64 * b))
  rw [e64] at n1 n2
  have hen1 : b = n / 64 → n < (GFr.enB (BitVec.ofNat 64 (64 * b))).toNat := fun hq => by
    by_cases hc : 64 * b + 64 < 2 ^ 64
    · rw [n1 hc]; omega
    · rw [n2 (by omega)]; omega
  have hen2 : (GFr.enB (BitVec.ofNat 64 (64 * b))).toNat ≤ 64 * b + 64 := by
    by_cases hc : 64 * b + 64 < 2 ^ 64
    · have := n1 hc; omega
    · rw [n2 (by omega)]; omega
  rw [htpl, hat, hmask, hs, he] at hres
  have hR2 := batch_fs (P := FirstNonce.good (fB m).state (lnB m) (BitVec.ofNat 64 3)) hn hle hen1 hen2
    (fun g => good_fs (f1_pend m) g) hres
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1, ← r0_8]
  have hY : ∀ q, InRange (FirstNonce.TOf st1.data) 2832 q →
      (R0 m).toNat - 2832 ≤ q.toNat ∧ q.toNat < (R0 m).toNat := fun q h => fn_fr hpre hsp1 h
  have hX : ∀ q, InLim m [(0, 0, 8)] q ∨ InRange (FirstNonce.TOf st1.data) 2832 q → Off K m q := fun q h => by
    rcases h with h | h
    · exact lim_off hpre h (by decide)
    · have := hY q h; exact off_nat hpre (by omega) (by omega) (by omega)
  have hG2 : GB K m st2 := gb_call hpre hA.toGB hf1 hf2 hX hk1 hsv2 hm1.df hsp2'
  have hlow : ∀ q, InLim m [(0, 0, 8)] q ∨ InRange (FirstNonce.TOf st1.data) 2832 q →
      q.toNat < (R0 m).toNat + 8 := fun q h => by
    rcases h with ⟨p, hp, a, b'⟩ | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at b'; omega
    · have := hY q h; omega
  have hfs2 : FsAt m st2.data.dmem (f1 (inOf m)) :=
    fsAt_keep hA.fs (hf1.trans hf2) fun i hi hx => by have := hlow _ hx; rw [fs_nat hpre hi] at this; omega
  have hcl2 : FsAtO m st2.data.dmem 720 (fB m) := fsO_keep hcl1 hf2 fun i hi hx => by
    have := hY _ hx; rw [faI_nat hpre (by omega)] at this; omega
  have h132 : st2.data.regs.get64 .r13 = fa m 744 := by
    rw [hsv2.1 .r13 rfl, reg_of hm1 h13]; exact (eval_ptr rfl 752).trans (r0_fa m rfl)
  rcases hR2 with ⟨hax2, hdx2⟩ | ⟨hax2, hlt⟩
  · exact .done _ (.inl ⟨hG2, hpc2, hfs2, h132, hax2, hdx2⟩)
  · have hR2 := r0_map hpre hG2.bd.ko
    let E2 := Env.ofMachine st2.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 207)).toBitVec
    have hwf2 : E2.WF := Env.wf_of ⟨hR2, trivial⟩ (List.pairwise_singleton _ _)
    have hrsp2 : rspOf st2.data = R0 m + BitVec.ofNat 64 8 := hsp2'.trans (r0_8 m).symm
    have hr132 : st2.data.regs.get64 .r13 = R0 m + BitVec.ofNat 64 752 := h132.trans (r0_fa m rfl).symm
    have hm2 : Match E2 S196 st2.data := by match_with using [S196] [hrsp2, hr132] []
    ok_split w196_ok with k0 sp0 r130 r140 mem0 rg0 k1 cx1 dx1 si1 di1 bp1 sp1 r121 r131 r141 r151 ra1 ww1 rg1
    have hax2' : st2.data.regs.get64 .rax = BitVec.ofNat 64 0 := hax2
    walk_open hp w196 hwf2 hpc2 hm2 [hax2'] [] as st3 hm3 hc3 hpc3
    have hd : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 mem0
    have hbx2 : st2.data.regs.get64 .rbx = BitVec.ofNat 64 (64 * (b + 1)) := by
      rw [hsv2.1 .rbx rfl, reg_of hm1 hbx]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (st.data.regs.get64 .rbx) = _
      rw [hA.rbx, addN, show 64 + 64 * b = 64 * (b + 1) by omega]
    refine .done _ (.inr ⟨⟨gb_keep hpre hG2 (X := fun _ => False) (fun q _ => by rw [hd]) (fun _ h => h.elim)
      (by rw [hd]; exact Kept.refl _) hm3.df ((reg_of hm3 sp0).trans ((eval_ptr rfl 8).trans (r0_8 m))), hpc3,
      by rw [hd]; exact hfs2, by rw [hd]; exact hcl2, by omega, ?_, ?_, ?_, ?_, ?_⟩, hlt⟩)
    · rw [reg_all hm3 k0 (by simp)]
      show st2.data.regs.get64 .r12 = _
      rw [hsv2.1 .r12 rfl, reg_all hm1 k187 (by simp)]
      exact hA.r12
    · rw [reg_of hm3 r130]; exact (eval_ptr rfl 752).trans (r0_fa m rfl)
    · rw [reg_all hm3 k0 (by simp)]
      show st2.data.regs.get64 .r15 = _
      rw [hsv2.1 .r15 rfl, reg_all hm1 k187 (by simp)]
      exact hA.r15
    · rw [reg_all hm3 k0 (by simp)]; exact hbx2
    · rw [reg_of hm3 r140]; exact hbx2

end

end

end X86.Pilot.ADGrind
