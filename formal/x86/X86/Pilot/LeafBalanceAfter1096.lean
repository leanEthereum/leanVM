module

public import X86.Pilot.LeafBalancePassPre1
public import X86.Pilot.LeafBalanceRootPushKit
public import X86.Pilot.LeafBalanceLayerPs
public import X86.Pilot.LeafBalanceRedKeep

/-!
# `prove_balance`: back from the pass's `dispatch` (1096)

`dispatch` wrote its outputs (the spare buffers' groups and the partials, owned blocks) and its window, the call its
return address (both in the stack below the frame): `X1096`. So the round's state `RN`, `Body` and the blocks are
kept, every byte off `X1096` too (`after1096`: `P1096` to `Q1096`). `R1096` from the rest past this cut (`r1096`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.NC13Model (Grp grA outB blkMsg grpW)
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)
open X86.Code.F.Leaf_prove_balance (code)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- What the call and `dispatch` may change: the stack below the frame, the spare buffers and the partials. -/
def X1096 (K : Nat) (m : MachineData) (d : DataMem) (L : LSt) (p q : BitVec 64) : Prop :=
  (InRange (Stack K m).1 (Stack K m).2 q ∧ q.toNat < (B m).toNat) ∨
    ∃ x, (x ∈ spBlks d m ∨ x ∈ parB L p) ∧ InRange x.1 x.2 q

variable (C : LeafBalanceModel.Callees) (I : In) (k K : Nat)

/-- **Back from the pass's `dispatch`**, the round's state kept. -/
structure Q1096 (D : Nat) (m : MachineData) (al : List V) (be : V) (point : List V)
    (ls : List (List (List V × Ones))) (lam : V) (j : Nat) (r : Option V) (L : LSt) (chi : List V) (p : BitVec 64)
    (st0 : MachineState) (d1 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1096)
  rsp : rspOf st.data = B m
  src : P1095 C I k K m al be point ls lam j r L chi p st0
  cl : Call1095 m st0.data d1
  post : DispatchKit.Post D famP d1 st.data
  rn : RN C I K m al be point ls lam j r L chi st
  regs : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st.data q = reg st0.data q
  fr : SameOutside st0.data.dmem st.data.dmem (X1096 K m st0.data.dmem L p)
  kept : Kept st0.data.dmem st.data.dmem
  own : Own K m st.data.dmem (rcBlks st0.data.dmem m ++
    (spBlks st0.data.dmem m ++ eqBlks st0.data.dmem m (eqOf point j) ++ parB L p))
  df : st.data.df = m.df
  ws : WordsAt st.data.dmem (B m) (spWs st.data.dmem m point j)
  tag : st.data.dmem.get? (fa m 1408) = some (if r.isSome then 1 else 0)
  eq : EqAt st.data.dmem m (eqOf point j)
  sp : ∀ t < 3, VecAt st.data.dmem (fa m (544 + 24 * t)) 16 ∧ lenAt st.data.dmem (fa m (544 + 24 * t)) = spLen L t
  blk : rcBlks st.data.dmem m = rcBlks st0.data.dmem m ∧ spBlks st.data.dmem m = spBlks st0.data.dmem m ∧
    eqBlks st.data.dmem m (eqOf point j) = eqBlks st0.data.dmem m (eqOf point j)
  lv : ∀ q, live st.data.dmem q = live st0.data.dmem q

variable (Kc Kg D : Nat)

/-- **The rest of a round past the pass's `dispatch`**, from `Q1096`. -/
def R1096Q : Prop := Placed code k → Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be point ls lam j r L chi p st0 d1 st,
  Q1096 C I k K D m al be point ls lam j r L chi p st0 d1 st →
  Eventually stepX (RoundEnd C I k K m al be point ls lam j chi) st

variable {C I k K Kc Kg D} {m : MachineData} {al : List V} {be : V} {point : List V}
  {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V} {p : BitVec 64}
  {st0 : MachineState} {d1 : MachineData}

/-- A byte the call or `dispatch` writes. -/
theorem x_of (hpre : Pre C I K m) (hK : 32 ≤ K) (hKp : D + 8200 ≤ K)
    (h : P1095 C I k K m al be point ls lam j r L chi p st0) (hcl : Call1095 m st0.data d1) {q : BitVec 64}
    (hq : (famP.out d1 0 (DispatchKit.nOf d1) q ∨ DispatchKit.Win D famP d1 q) ∨ InRange (B m - 8#64) 8 q) :
    X1096 K m st0.data.dmem L p q := by
  have hv := dvOf hK hpre h hcl
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨-, eB⟩ := b0_toNat hpre hK
  have hB8 : (B m - 8#64).toNat = (B m).toNat - 8 := toNat_below (by omega)
  rcases hq with (hq | hq) | hq
  · exact .inr (outIn h hv (Nat.le_of_eq hv.n) hq)
  · have hs1 : (rspOf d1).toNat = (B m).toNat - 8 := by rw [hcl.rsp, hB8]
    have hWn : (X86.End.stackWin (D + 8192) d1).toNat = (B m).toNat - 8 - (D + 8192) := by
      unfold X86.End.stackWin; rw [toNat_below (by rw [hs1]; omega_only [g1, g2, eB, hKp]), hs1]
    have hq' : InRange (X86.End.stackWin (D + 8192) d1) (D + 8192) q := hq
    rw [X86.Sym.inRange_iff (by rw [hWn]; omega_only [g1, g2, eB, hKp]), hWn] at hq'
    refine .inl ⟨?_, by omega_only [g1, g2, eB, hKp, hq']⟩
    rw [inStack_iff hpre]
    omega_only [g1, g2, g3, g4, g5, eB, hKp, hq']
  · refine .inl ⟨b8_stack hpre hK hq, ?_⟩
    rw [X86.Sym.inRange_iff (by rw [hB8]; omega), hB8] at hq
    omega

/-- A stack byte at or above the frame's base is not written. -/
theorem x_not (hpre : Pre C I K m) (h : P1095 C I k K m al be point ls lam j r L chi p st0) {q : BitVec 64}
    (hS : InRange (Stack K m).1 (Stack K m).2 q) (hB : (B m).toNat ≤ q.toNat) : ¬X1096 K m st0.data.dmem L p q := by
  rintro (⟨-, hlt⟩ | ⟨x, hx, hq⟩)
  · omega
  · exact own_stack hpre h.own (mem_sp hx) hq hS

theorem x_fr (hpre : Pre C I K m) (h : P1095 C I k K m al be point ls lam j r L chi p st0) {o n : Nat}
    (ho : o + n ≤ 2400) {q : BitVec 64} (hq : InRange (fa m o) n q) : ¬X1096 K m st0.data.dmem L p q := by
  rw [inF_iff hpre ho] at hq
  exact x_not hpre h (fr_stack hpre (by omega) (by omega)) (by omega)

/-- **Back from the pass's `dispatch`.** -/
theorem after1096 (hK : 32 ≤ K) (hKp : D + 8200 ≤ K) (hpre : Pre C I K m) {st : MachineState}
    (hP : P1096 C I k K D m al be point ls lam j r L chi p st) :
    ∃ st0 d1, Q1096 C I k K D m al be point ls lam j r L chi p st0 d1 st := by
  obtain ⟨hpc, hrsp, st0, d1, h, hcl, hpost⟩ := hP
  have hbd := h.rn.bd
  have hown := h.own
  obtain ⟨hJ, hfD, hcs, hkD, hdfD⟩ := hpost
  have hf : SameOutside st0.data.dmem st.data.dmem (X1096 K m st0.data.dmem L p) := fun q hq =>
    (hfD q fun hx => hq (x_of hpre hK hKp h hcl (.inl hx))).trans
      (hcl.fr q fun hx => hq (x_of hpre hK hKp h hcl (.inr hx)))
  have hk : Kept st0.data.dmem st.data.dmem := hcl.kept.trans hkD
  have hW : ∀ q, X1096 K m st0.data.dmem L p q → InRange (Stack K m).1 (Stack K m).2 q ∨
      ∃ x ∈ rcBlks st0.data.dmem m ++ (spBlks st0.data.dmem m ++ eqBlks st0.data.dmem m (eqOf point j) ++ parB L p),
        InRange x.1 x.2 q := fun q hq => by
    rcases hq with ⟨hS, -⟩ | ⟨x, hx, hq⟩
    · exact .inl hS
    · exact .inr ⟨x, mem_sp hx, hq⟩
  have hmiss := fun q hq => LeafBalanceRoot.owned_miss hpre hbd hown (hW q hq)
  have hlv : ∀ q, live st.data.dmem q = live st0.data.dmem q :=
    live_eq hf fun i hi hx => (hmiss _ hx).2.1 (inRange_add base_nw hi)
  have hpsA : ∀ q, PsBytes st0.data.dmem (psR m) q → st.data.dmem.get? q = st0.data.dmem.get? q :=
    fun q hq => hf q fun hx => (hmiss q hx).2.2.1 hq
  have h280 : ∀ q, InRange (psR m) 280 q → st.data.dmem.get? q = st0.data.dmem.get? q :=
    fun q hq => hf q fun hx => (hmiss q hx).1 hq
  have hdf : st.data.df = m.df := hdfD.trans (hcl.df.trans hbd.df)
  have hrbp : reg st.data .rbp = reg st0.data .rbp :=
    (hcs .rbp rfl).trans (hcl.regs .rbp (by simp))
  have hb : Body K m st := by
    refine LeafBalanceRoot.Body.ownedKeep hpre hbd hown hW hf hk (fun p hp i hi hx => ?_)
      (fun p hp i hi hx => ?_) hrsp (hrbp.trans hbd.rbp) hdf
    · obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
      have ho : p.1 ≤ 48 := by
        simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have e := sa_toNat hpre (m := m) (o := p.1 + i) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      exact x_not hpre h (by have := sv_stack hpre p hp i hi; rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this)
        (by rw [e]; omega) hx
    · have ho : p.1 ≤ 624 := by
        simp only [fixW, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
      rw [b_add] at hx
      exact x_fr hpre h (o := p.1 + i) (n := 1) (by omega) (inF m (Nat.le_refl _) (by omega)) hx
  have hag : ∀ x ∈ rcBlks st0.data.dmem m ++ eqBlks st0.data.dmem m (eqOf point j),
      Ag st0.data.dmem st.data.dmem x.1 x.2 := fun x hx q hq => hf q fun hX => by
    have hx' : x ∈ rcBlks st0.data.dmem m ∨ x ∈ eqBlks st0.data.dmem m (eqOf point j) := List.mem_append.mp hx
    rcases hX with ⟨hS, -⟩ | ⟨y, hy, hq'⟩
    · exact own_stack hpre hown (mem_rc hx') hq hS
    · exact sep_no (sepRO hown hx' hy) (own_nw hown (mem_rc hx') hq) (own_nw hown (mem_sp hy) hq') hq hq'
  have hF : ∀ q, X1096 K m st0.data.dmem L p q → ¬InRange (fa m 24) 16 q ∧ ¬InRange (fa m 64) 8 q ∧
      ¬InRange (fa m 80) 40 q ∧ ¬InRange (fa m 128) 16 q ∧ ¬InRange (fa m 376) 168 q ∧
      ¬InRange (fa m 1728) 72 q ∧ ¬InRange (fa m 2080) 264 q := fun q hX =>
    ⟨fun hq => x_fr hpre h (by decide) hq hX, fun hq => x_fr hpre h (by decide) hq hX,
      fun hq => x_fr hpre h (by decide) hq hX, fun hq => x_fr hpre h (by decide) hq hX,
      fun hq => x_fr hpre h (by decide) hq hX, fun hq => x_fr hpre h (by decide) hq hX,
      fun hq => x_fr hpre h (by decide) hq hX⟩
  obtain ⟨hrn, hrcE, -⟩ := RN.keepAg h.rn hb hag (fun x _ _ => hlv x.1) hf hF (StackOpenPs.psOf_congr hpsA)
  have hpsI := ConstraintsProvePs.psBytes_congr hpsA
  have hpcE := LeafBalanceStepKit.psCap_congr (LeafBalanceStepKit.hdr_of_280 h280)
  -- the frame kept: the setup's words, `r`'s tag, `eq` and the spare buffers' headers
  have hAgF : ∀ o n, o + n ≤ 2400 → Ag st0.data.dmem st.data.dmem (fa m o) n :=
    fun o n ho q hq => hf q (x_fr hpre h ho hq)
  have hQ : QAg m st0.data.dmem st.data.dmem := ⟨hAgF _ _ (by decide), hAgF _ _ (by decide),
    hAgF _ _ (by decide), hAgF _ _ (by decide), hAgF _ _ (by decide), hAgF _ _ (by decide)⟩
  have hws0 : WordsAt st0.data.dmem (B m) (spWs st0.data.dmem m point j) :=
    fun w hw => h.ws w (List.mem_append_left _ (List.mem_append_left _ hw))
  obtain ⟨hws, heq, heqB, hsp⟩ := keepQ2 hQ
    (fun x hx => ⟨hag x (List.mem_append_right _ hx), fun _ => hlv x.1⟩) hlv hk hws0 h.eq
    (fun t ht => (h.sp t ht).1)
  have hspB : spBlks st.data.dmem m = spBlks st0.data.dmem m := by
    unfold spBlks
    exact List.map_congr_left fun t ht => (hsp t (List.mem_range.mp ht)).2.2
  refine ⟨st0, d1, ⟨hpc, hrsp, h, hcl, ⟨hJ, hfD, hcs, hkD, hdfD⟩, hrn, fun q hq => ?_, hf, hk,
    LeafBalanceRoot.Own.keepK hown hlv hk (fun q hq => (hpsI q).mp hq) (fun q hq => (hpcE q).mp hq), hdf, hws,
    (hf _ (x_fr hpre h (o := 1408) (n := 1) (by decide) (inF m (Nat.le_refl _) (by omega)))).trans h.tag, heq,
    fun t ht => ⟨(hsp t ht).1, (hsp t ht).2.1.trans (h.sp t ht).2⟩, ⟨hrcE, hspB, heqB⟩, hlv⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (hcs _ rfl).trans (hcl.regs _ (by simp))

/-- **`R1096` from the rest past `Q1096`.** -/
theorem r1096 (hK : 32 ≤ K) (hKp : D + 8200 ≤ K) (hq : R1096Q C I k K Kc Kg D) : R1096 C I k K Kc Kg D :=
  fun hp hc m hpre al be point ls lam j r L chi p st hP => by
    obtain ⟨st0, d1, hQ⟩ := after1096 hK hKp hpre hP
    exact hq hp hc m hpre al be point ls lam j r L chi p st0 d1 st hQ

end

end

end X86.Pilot.LeafBalanceRound
