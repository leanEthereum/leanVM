module

public import X86.Pilot.GFrFR
public import X86.Pilot.GFrLoop
public meta import X86.Code.F.Grind_from_836b3d50
public meta import X86.Sym

/-!
# `grind_from`: the window loop's head and the found window's batch

`HHead`: the window loop's head (177), window `w ≤ n0 / 64`. `hiFN`: the batch `n0 / 64` searched again by
`first_nonce` (its range as `startS`, `endS`, `maskS` evaluate, `batch_eval`): `n0` found.
-/

namespace X86.Pilot.GFr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Model.Keccak X86.Pilot.ProverTr
  X86.Pilot.GrindN X86.Pilot.GFrWalks X86.Code.F.Grind_from_836b3d50
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.AddScalar (selfOf keep_of)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The window loop's words: `self` and the captures' copies. -/
def wsC (m : MachineData) : List (Nat × BitVec 64) :=
  [(24, selfOf m), (72, G m + BitVec.ofNat 64 36), (80, G m + BitVec.ofNat 64 112), (88, G m + BitVec.ofNat 64 136),
    (96, G m + BitVec.ofNat 64 376)]

omit [AllocModel] [XHostV] in
theorem wsC_o {m : MachineData} : ∀ p ∈ wsC m, 8 ≤ p.1 ∧ p.1 + 8 ≤ 632 := by
  intro p hp
  simp only [wsC, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp

/-- **The window loop's head** (177), window `w`. -/
structure HHead (K k : Nat) (m : MachineData) (n0 w : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 177)
  b10 : 10 ≤ bitsOf m
  le : w ≤ n0 / 64
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = G m + BitVec.ofNat 64 16
  r15 : reg st.data .r15 = G m + BitVec.ofNat 64 120
  r13 : reg st.data .r13 = BitVec.allOnes 64
  r12 : reg st.data .r12 = BitVec.ofNat 64 (Wn (bitsOf m))
  r14 : reg st.data .r14 = BitVec.ofNat 64 w
  rbp : reg st.data .rbp = G m + BitVec.ofNat 64 376
  cp : WordsAt st.data.dmem (G m) (wsC m)
  fx : Fix K m st.data

omit [AllocModel] [XHostV] in
theorem shl6 {a b : Nat} (h : 64 * (a + b) < 2 ^ 64) :
    BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) (BitVec.ofNat 64 6) =
      BitVec.ofNat 64 (64 * (a + b)) := by
  have h6 : shiftCount .W64 (BitVec.ofNat 64 6) = 6 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, h6]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, show 2 ^ 6 = 64 from rfl]
  simp only [show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
  have : a + b < 2 ^ 58 := by omega
  rw [Nat.mod_eq_of_lt (a := a) (by omega), Nat.mod_eq_of_lt (a := b) (by omega),
    Nat.mod_eq_of_lt (a := a + b) (by omega), Nat.mul_comm]

/-- **The found window's batch**: `first_nonce` over batch `n0 / 64` from the frame's base finds `n0`. -/
theorem hiFN {K D k i : Nat} {m : MachineData} (h : Pre K D m)
    (hfn : Spec (Labels.label fnL) FirstNonce.Pre FirstNonce.Post) {n0 : Nat}
    (hl : IsNonce (tIn m) (bitsOf m) (frmOf m) n0) (hn0 : n0 + 1 < 2 ^ 64) {env : Env} {st : MachineState}
    (hpc : Stop.Ok env k st (.call fnL i)) (hsp : rspOf st.data = G m)
    (hdi : reg st.data .rdi = G m + BitVec.ofNat 64 376) (hsi : reg st.data .rsi = BitVec.ofNat 64 (laneN (tIn m)))
    (hdx : reg st.data .rdx = stB (BitVec.ofNat 64 (64 * (n0 / 64))) (BitVec.ofNat 64 (frmOf m)))
    (hcx : reg st.data .rcx = enB (BitVec.ofNat 64 (64 * (n0 / 64))))
    (h8 : reg st.data .r8 = (1 : BitVec 64) <<< bitsOf m - 1) (hF : Fix K m st.data)
    {ex : List (Nat × BitVec 64)} (hex : WordsAt st.data.dmem (G m) ex)
    (hexo : ∀ p ∈ ex, 8 ≤ p.1 ∧ p.1 + 8 ≤ 632) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = G m + BitVec.ofNat 64 8 →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Fix K m st'.data →
      WordsAt st'.data.dmem (G m) ex → reg st'.data .rax = 1 → reg st'.data .rdx = BitVec.ofNat 64 n0 →
      Eventually stepX R st') :
    Eventually stepX R st := by
  obtain ⟨hG, hW, h0, k6, ww, sN, sW, wG, sG, b0⟩ := geo h
  refine call_leaf hpc hfn (fnPre h hF hsp (.inr rfl) hdi hsi) fun st2 hpc2 hsp2 hQ => ?_
  have hF2 := fnFix h hF hsp hQ
  obtain ⟨hres, hfc, hcs, -, -⟩ := hQ
  rw [fnTpl hF (.inr rfl) hdi] at hres
  have ha : FirstNonce.atOf st.data = laneN (tIn m) := by
    unfold FirstNonce.atOf
    rw [show st.data.regs.get64 .rsi = _ from hsi, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (laneN_lt h.gf.n4) (by decide))]
  have hs : FirstNonce.sOf st.data = (stB (BitVec.ofNat 64 (64 * (n0 / 64))) (BitVec.ofNat 64 (frmOf m))).toNat := by
    unfold FirstNonce.sOf; rw [show st.data.regs.get64 .rdx = _ from hdx]
  have he : FirstNonce.eOf st.data = (enB (BitVec.ofNat 64 (64 * (n0 / 64)))).toNat := by
    unfold FirstNonce.eOf; rw [show st.data.regs.get64 .rcx = _ from hcx]
  rw [ha, show FirstNonce.maskOf st.data = _ from h8, hs, he] at hres
  have hT : (FirstNonce.TOf st.data).toNat = (G m).toNat - 2832 := by
    unfold FirstNonce.TOf; rw [hsp, toNat_below (by omega)]
  rcases batch_res hl hn0 h.gf.n4 (bits64 h) (Nat.le_refl _) hres with ⟨h1, h2, -⟩ | ⟨-, h3⟩
  · refine cont st2 hpc2 (by rw [hsp2, hsp]) hcs hF2 (fun p hp => ?_) h1 h2
    have ho := hexo p hp
    refine (hfc.word fun j hj hr => ?_).trans (hex p hp)
    rw [← add_ofNat_add, inRange_iff (by omega), hT, toNat_add_ofNat _ _ (by omega)] at hr
    omega
  · omega

/-- The ranges `lim` of the frame miss `wsC`'s words. -/
def limC (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun p => decide (p.2.1 < p.2.2) && decide (p.2.2 ≤ 632) &&
    [24, 72, 80, 88, 96].all fun o => decide (o + 8 ≤ p.2.1) || decide (p.2.2 ≤ o)

/-- `wsC`'s words through writes to the ranges `lim` of the frame. -/
theorem wsC_frame {K D : Nat} {m d d' : MachineData} (h : Pre K D m) (hc : WordsAt d.dmem (G m) (wsC m))
    {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d.dmem d'.dmem (fun a => ∃ p ∈ lim, InRange (G m + BitVec.ofNat 64 p.2.1) (p.2.2 - p.2.1) a))
    (hok : limC lim = true) : WordsAt d'.dmem (G m) (wsC m) := by
  obtain ⟨hG, hW, h0, k6, ww, -, -, -, -, -⟩ := geo h
  have g1 : (G m).toNat + 632 ≤ 2 ^ 64 := by omega_only [hG, h0, k6, ww, hW]
  refine hc.keep hf fun q hq i hi ⟨p, hpl, hr⟩ => ?_
  have hp := List.all_eq_true.mp hok p hpl
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
  obtain ⟨⟨a1, a2⟩, a3⟩ := hp
  have ho : q.1 = 24 ∨ q.1 = 72 ∨ q.1 = 80 ∨ q.1 = 88 ∨ q.1 = 96 := by
    simp only [wsC, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp
  have hq' : q.1 ∈ [24, 72, 80, 88, 96] := by
    rcases ho with h' | h' | h' | h' | h' <;> simp [h']
  have a4 := a3 q.1 hq'
  have e1 : (G m + BitVec.ofNat 64 p.2.1).toNat = (G m).toNat + p.2.1 :=
    toNat_add_ofNat _ _ (by omega_only [g1, a1, a2])
  rw [← add_ofNat_add, inRange_iff (by rw [e1]; omega_only [g1, a1, a2]), e1,
    toNat_add_ofNat _ _ (by omega_only [g1, ho, hi])] at hr
  omega_only [hr, a4, hi]

end

end

end X86.Pilot.GFr
