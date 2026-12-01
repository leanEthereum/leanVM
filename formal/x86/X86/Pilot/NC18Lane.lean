module

public import X86.Pilot.NC18After

/-!
# `build_leaves`' pool task: the lanes' points

`LaneFx`: what every point of lane `j` keeps (the row's `Fix`, R15 the lane, RBP `8r`, the formula `at(8r)` under
eight rows, the lanes before in their slots, the lane's index below `len`). The second search's points (`Srch2`,
`Last2`, `Disp2`) and the return from the lane's call (`After2`). `Fix.walk0`: a walk writing the frame's scratch
keeps `Fix`. The lane walks' leaves (`wL_lt`, `wL_7`, `wC_lt`, `wC_7`).
-/

namespace X86.Pilot.NC18Lane

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Pilot.NC18Turn X86.Pilot.NC18Call X86.Pilot.NC18Disp
open X86.Pilot.NC18Out X86.Pilot.NC18After X86.Cfg

@[expose] public section

variable [XHostV]

/-- What every point of lane `j` of row `r` keeps. -/
structure LaneFx (m : MachineData) (r j : Nat) (d : MachineData) : Prop where
  fx : Fix m r d
  j8 : j < 8
  r15 : reg d .r15 = BitVec.ofNat 64 j
  rbp : reg d .rbp = BitVec.ofNat 64 (8 * r)
  small : size m (fi m (8 * r)) < 8
  slots : ∀ l < j, ∀ c < 2, word d.dmem (B m + BitVec.ofNat 64 (176 + 16 * l + 8 * c)) = rowW m r l c
  live : 8 * r + j < lenN m

/-- The second search's head, at `8r + j`. -/
structure Srch2 (k : Nat) (m : MachineData) (r j base size : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 81)
  lf : LaneFx m r j st.data
  rax : reg st.data .rax = fsP m
  rcx : reg st.data .rcx = BitVec.ofNat 64 (nF m)
  r8 : reg st.data .r8 = BitVec.ofNat 64 (8 * r + j)
  rdx : reg st.data .rdx = BitVec.ofNat 64 base
  rsi : reg st.data .rsi = BitVec.ofNat 64 size
  fuel : ∃ f, hs (off m) (8 * r + j) f base size = hs (off m) (8 * r + j) (nF m) 0 (nF m) ∧ size ≤ f + 1
  two : 2 ≤ size
  le : base + size ≤ nF m

/-- The second search's last step. -/
structure Last2 (k : Nat) (m : MachineData) (r j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 100)
  lf : LaneFx m r j st.data
  rax : reg st.data .rax = fsP m
  rcx : reg st.data .rcx = BitVec.ofNat 64 (nF m)
  r8 : reg st.data .r8 = BitVec.ofNat 64 (8 * r + j)
  rdx : reg st.data .rdx = BitVec.ofNat 64 (hs (off m) (8 * r + j) (nF m) 0 (nF m))

/-- The formula `at(8r + j)` found. -/
structure Disp2 (k : Nat) (m : MachineData) (r j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 108)
  lf : LaneFx m r j st.data
  rax : reg st.data .rax = fsP m
  r8 : reg st.data .r8 = BitVec.ofNat 64 (8 * r + j)
  rdx : reg st.data .rdx = BitVec.ofNat 64 (fi m (8 * r + j))

/-- Back from lane `j`'s call: its leaf at 40. -/
structure After2 (k : Nat) (m : MachineData) (r j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 116)
  lf : LaneFx m r j st.data
  lv : ∀ c < 2, word st.data.dmem (B m + BitVec.ofNat 64 (40 + 8 * c)) = rowW m r j c

/-! ## The lane walks' leaves -/

omit [XHostV] in
theorem wL_lt {j : Nat} (hj : j < 7) : ∃ l0 l1 l2 l3, wL j = some [l0, l1, l2, l3] ∧
    nextOk [(pastS j, true)] keptL j oneS l0 = true ∧ srch j l1 l2 l3 = true := by
  have h := wL_ok j (by omega)
  unfold wLOk at h
  split at h
  next l0 l1 l2 l3 hw =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨l0, l1, l2, l3, hw, h.1.2, h.2⟩
  next hw =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    omega
  next => exact absurd h Bool.false_ne_true

omit [XHostV] in
theorem wL_7 : ∃ l0 l0' l1 l2 l3, wL 7 = some [l0, l0', l1, l2, l3] ∧
    rowNext [(endS (.load 0 24 8), true), (pastS 7, true)] keptL 4 oneS l0 = true ∧
    rowRet [(endS (.load 0 24 8), false), (pastS 7, true)] 4 oneS l0' = true ∧ srch 7 l1 l2 l3 = true := by
  have h := wL_ok 7 (by omega)
  unfold wLOk at h
  split at h
  next => simp at h
  next l0 l0' l1 l2 l3 hw =>
    simp only [Bool.and_eq_true] at h
    exact ⟨l0, l0', l1, l2, l3, hw, h.1.1.2, h.1.2, h.2⟩
  next => exact absurd h Bool.false_ne_true

omit [XHostV] in
theorem wC_lt {j : Nat} (hj : j < 7) : ∃ l0, wC j = some [l0] ∧ nextOk [] keptC j callS l0 = true := by
  have h := wC_ok j (by omega)
  unfold wCOk at h
  split at h
  next l0 hw =>
    simp only [Bool.and_eq_true] at h
    exact ⟨l0, hw, h.2⟩
  next hw =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    omega
  next => exact absurd h Bool.false_ne_true

omit [XHostV] in
theorem wC_7 : ∃ l0 l0', wC 7 = some [l0, l0'] ∧ rowNext [(endS (.load 0 24 8), true)] keptC 1 callS l0 = true ∧
    rowRet [(endS (.load 0 24 8), false)] 1 callS l0' = true := by
  have h := wC_ok 7 (by omega)
  unfold wCOk at h
  split at h
  next => simp at h
  next l0 l0' hw =>
    simp only [Bool.and_eq_true] at h
    exact ⟨l0, l0', hw, h.1.2, h.2⟩
  next => exact absurd h Bool.false_ne_true

/-! ## Walks writing the scratch -/

omit [XHostV] in
theorem avoid0 (m : MachineData) {lo hi : Nat} (h40 : 40 ≤ lo) (hhi : hi ≤ 304) :
    wordsAvoid (ws m) 0 360 [(0, lo, hi)] = true := by
  simp only [wordsAvoid, ws, List.all_cons, List.all_nil, Bool.and_true, bne_self_eq_false, Bool.false_or,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- **A walk writing the frame's scratch** `[lo, hi)` keeps `Fix`, the shared registers kept. -/
theorem Fix.walk0 {m : MachineData} (hpre : Pre m) {r : Nat} {d : MachineData} (hfx : Fix m r d)
    {R : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState} {st' : MachineState}
    (hm : Match (Env.ofMachine d R (fun _ => 0) ret) S st'.data) (hwf : (Env.ofMachine d R (fun _ => 0) ret).WF)
    (hR : R[0]? = some (B m, 360)) {lo hi : Nat} (hww : writesWithin S [(0, lo, hi)] = true) (h40 : 40 ≤ lo)
    (hlo : lo ≤ hi) (hhi : hi ≤ 304) (hbx : reg st'.data .rbx = reg d .rbx) (h12 : reg st'.data .r12 = reg d .r12)
    (h13 : reg st'.data .r13 = reg d .r13) (h14 : reg st'.data .r14 = reg d .r14)
    (hsp : rspOf st'.data = rspOf d) :
    Fix m r st'.data ∧ SameOutside d.dmem st'.data.dmem (InRange (B m + BitVec.ofNat 64 lo) (hi - lo)) := by
  have hb := (mapB hpre hfx.cf.kept).2
  have hf : SameOutside d.dmem st'.data.dmem (InRange (B m + BitVec.ofNat 64 lo) (hi - lo)) :=
    hm.sameOutside_range hwf hww (r := 0) (sz := 360) (lo := lo) (hi := hi) hR (hb.mono (by omega))
      (by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq];
          exact ⟨⟨trivial, Nat.le_refl _⟩, Nat.le_refl _⟩)
  have hY : ∀ q, InRange (B m + BitVec.ofNat 64 lo) (hi - lo) q → InRange (K m) 1456 q := fun q h =>
    inK hpre h (by omega)
  refine ⟨⟨hfx.cf.walk hm hwf hww hR (avoid0 m h40 hhi) fun q hq hne => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact absurd rfl hne, hbx.trans hfx.rbx, h12.trans hfx.r12, h13.trans hfx.r13, h14.trans hfx.r14,
    hsp.trans hfx.rsp, hfx.ge, hfx.lt,
    done_keep hpre (Nat.le_of_lt hfx.lt) hfx.done hf fun q h => (hY q h).mono (by decide),
    (hfx.fr.trans hf).mono fun q h => h.elim id fun h => .inl (hY q h)⟩, hf⟩

end

end X86.Pilot.NC18Lane
