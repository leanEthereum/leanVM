module

public import NativeRustcVmX64.Sumcheck.QueryOpenings.Climb

/-!
# `TState::query_openings`: the top's check and the result (x86-64)

`b27` skips the check when the top level is empty; `b28` points RDX past the first top node's
position and RAX at the level's bytes; `b29` to `b32` compare node `i`'s digest with the root's,
word by word (a difference: `None`, `b25`), `b33` steps to the next node (`DI`, `check_step`).
`b34` copies the `Rows` from the frame to the output and returns (`exit_ok`). `check_spec`: from
`.L24`, the postcondition.
-/

namespace NativeRustcVmX64.Sumcheck.QueryOpenings

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeVm.Model NativeRustcVm.Transcript
open NativeVm.Transcript (sortD)

@[expose] public section

/-- **The check's invariant** at `.L26`: the first `i` top nodes match the root. -/
structure DI [Labels] (a : NativeRustcVm.Region) (s : TState) (Q : Array UInt64) (m0 : MachineData)
    (root : RootW) (top : List NodeW) (sh : TState) (i : Nat) (d : MachineData) : Prop where
  fr : QF m0 8 d
  loc : Loc m0 root d
  rows : RowsAt d.dmem (off (fQ m0) 32) a (mwQ m0) (rowsQ s Q root)
  ts : TStateAt d.dmem (tQ m0) a sh
  nodes : NodesAt d.dmem (arrQ m0 (root.height % 2)) top
  rcx : reg d .rcx = outQ m0
  rdx : reg d .rdx = off (arrQ m0 (root.height % 2)) 32
  rax : reg d .rax = BitVec.ofNat 64 (40 * top.length)
  rsi : reg d .rsi = BitVec.ofNat 64 (40 * i)
  tl : top.length ≤ 226
  ok : ∀ i' (h : i' < top.length), i' < i → top[i'].digest = root.digest

end

public section

/-- **The opening once the levels are climbed**: the rows when every top node is the root. -/
theorem run_top {s : TState} {Q : Array UInt64} {m0 : MachineData} {root : RootW}
    (hok : RootOk s m0 root) (hlen : nB Q root ≤ s.proof.length) {top : List NodeW} {sh : TState}
    (hrun : (climbLevels root.height (lvQ s Q root)).run (s1Q s Q root) = some (top, sh)) :
    (queryOpenings (iQ m0) Q).run s =
      if top.all (·.digest == root.digest) then some (rowsQ s Q root, sh) else none := by
  rw [run_eq _ Q s root hok.get hok.row hlen]
  show ((climbLevels root.height (lvQ s Q root)).run (s1Q s Q root)).bind _ = _
  rw [hrun]
  rfl

/-- The digests of two nodes differ where a word does. -/
theorem digest_ne {D E : LeanVM.Protocol.Digest256} {w : Nat} (hw : w < 4) (h : D[w] ≠ E[w]) :
    D ≠ E := fun he ↦ h (by rw [he])

/-- Two digests with the same four words. -/
theorem digest_eq {D E : LeanVM.Protocol.Digest256} (h0 : D[0] = E[0]) (h1 : D[1] = E[1])
    (h2 : D[2] = E[2]) (h3 : D[3] = E[3]) : D = E := by
  apply Vector.ext
  intro i hi
  interval_cases i <;> assumption

theorem topR_eq (b : BitVec 64) (p : Nat) :
    BitVec.ofNat 64 1840 + (b + BitVec.ofNat 64 p * BitVec.ofNat 64 9040) =
      off (off b (1808 + 9040 * p)) 32 := by
  simp only [off]
  rw [← BitVec.ofNat_mul, BitVec.add_comm, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
    ← BitVec.ofNat_add]
  congr 2
  omega

theorem dig_alias (b : BitVec 64) (i : Nat) :
    off b 32 + BitVec.ofNat 64 (40 * i) = off b (40 * i) + BitVec.ofInt 64 32 := by
  simp only [off]
  rw [show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl, BitVec.add_assoc, BitVec.add_assoc,
    BitVec.add_comm (BitVec.ofNat 64 32)]

theorem eq_u64' (x y : UInt64) :
    CmpOp.apply .eq .W64 x.toBitVec y.toBitVec = decide (x = y) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, UInt64.toBitVec_inj]

variable [Host] {a : NativeRustcVm.Region} {s : TState} {Q : Array UInt64} {m0 : MachineData}
  {k : Nat}

/-- **`b34`, the result**: the `Rows` to the output, the return. -/
theorem exit_ok (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0) {root : RootW}
    (hok : RootOk s m0 root) {top : List NodeW} {sh : TState} (hlen : nB Q root ≤ s.proof.length)
    (hrun : (climbLevels root.height (lvQ s Q root)).run (s1Q s Q root) = some (top, sh))
    (hall : top.all (·.digest == root.digest) = true) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b34Offset)) (hf : QF m0 8 st.data)
    (hrows : RowsAt st.data.dmem (off (fQ m0) 32) a (mwQ m0) (rowsQ s Q root))
    (hts : TStateAt st.data.dmem (tQ m0) a sh) (hrcx : reg st.data .rcx = outQ m0) :
    Eventually (step1 Host.exe) (Goal a s Q m0) st := by
  have L := lay hpre
  have hsp := L.sp
  have hsp8 := L.sp8
  have hwf := wf1 hpre hf (x := outQ m0) (n := 48) (pre_out hpre).1 L.nwO L.sO 0
  have hm : Match (envQ m0 st.data [(outQ m0, 48)] 0) outS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.frame.rsp_eval, known_ptr rfl hrcx, trivial⟩
      trivial trivial trivial
  refine stepM hp hpre b34_in_code (by simp [b34]) exit_b34 ok_b34.1 nofun hpc hf hwf hm
    (Or.inr fun q hq ↦ Or.inl hq) fun st1 hf1 _ _ hm1 hpc1 ↦ ?_
  obtain ⟨-, hW, w0, w8, w16, w24, w32, w40⟩ := ok_b34
  have hs1 : NativeRustcVm.SameOutside st.data.dmem st1.data.dmem
      (NativeRustcVm.InRange (outQ m0) 48) :=
    sameOutside_region hwf hm1 (r := 1) rfl fun w hw ↦ ⟨(hW w hw).1, Nat.zero_le _, (hW w hw).2⟩
  have hoR : ∀ q, NativeRustcVm.InRange (outQ m0) 48 q →
      (outQ m0).toNat ≤ q.toNat ∧ q.toNat < (outQ m0).toNat + 48 := fun q hq ↦ by
    rwa [inR L.nwO] at hq
  have hfo : ∀ o, o + 8 ≤ 216 → (off (fQ m0) o).toNat = (rspOf m0).toNat - 208 + o :=
    fun o ho ↦ fQ_off L (by omega)
  have cp : ∀ o, o + 8 ≤ 48 → ∀ {w : UInt64}, NativeRustcVm.WordAt st.data.dmem (off (fQ m0) (32 + o)) w →
      WordW 1 o (.load 0 (32 + o) 8) (after b34 outS) →
      NativeRustcVm.WordAt st1.data.dmem (off (outQ m0) o) w := fun o ho w hw hW ↦
    wordAt_written hm1 (r := 1) (o := o) rfl (by omega) hW
      (by rw [Sym.eval, load_ofMachine (r := 0) (o := 32 + o) rfl hw])
  obtain ⟨⟨q, hq0, hqw, hlw, hqb, hqa⟩, hpp, hpl, ⟨hpsl, hps⟩, hrow, hzer, hwl, hbl⟩ := hrows
  rw [off_off] at hlw hpp hpl hrow hzer
  have hout : RowsAt st1.data.dmem (outQ m0) a (mwQ m0) (rowsQ s Q root) := by
    refine ⟨⟨q, hq0, ?_, ?_, ?_, hqa⟩, ?_, ?_, ⟨hpsl, ?_⟩, ?_, ?_, hwl, hbl⟩
    · have := cp 0 (by omega) hqw w0; rwa [off_zero] at this
    · exact cp 8 (by omega) hlw w8
    · rcases Nat.eq_zero_or_pos (rowsQ s Q root).bytes.length with h0 | h0
      · intro i hi; omega
      · obtain ⟨h1, h2⟩ := hqa h0
        refine bytes_keep hqb hs1 (by have := L.nwA; omega) fun x hx h' ↦ ?_
        have := hoR x hx; have := L.oA; omega
    · exact cp 16 (by omega) hpp w16
    · exact cp 24 (by omega) hpl w24
    · have hl : 8 * (rowsQ s Q root).positions.toList.length ≤ 1808 := by
        unfold queryCap at hpsl; omega
      refine words_keep hps hs1 (by have := L.nwM; omega) fun x hx h' ↦ ?_
      have := hoR x hx; have := L.oM; omega
    · exact cp 32 (by omega) hrow w32
    · exact cp 40 (by omega) hzer w40
  have hts1 : TStateAt st1.data.dmem (tQ m0) a sh :=
    ts_keep L hts (hm1.kept hwf) hs1 fun x hx ↦ by
      have := hoR x hx; have := L.tO; have := L.oA; omega
  simp only [PcOk] at hpc1
  have hr : run0 s Q m0 = some (rowsQ s Q root, sh) := by
    rw [run0, run_top hok hlen hrun, hall]; rfl
  refine fin9 hp hpre (hpc1.trans (by rw [hp.label label_22_at]; rfl)) hf1 ?_ ?_ <;> rw [hr]
  · exact hout
  · intro x s' h; cases h; exact hts1


/-- **One word compared**: `b` (one of `b29` to `b32`) compares word `o1` of the node at `base`
with the frame's word `o0`; on to `.L21` if they differ, else past `b`. -/
theorem cmp_step (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0) {b : List Directive}
    {j : Nat} (hb : b.IsInfixAt code j) (hne : b ≠ []) {S' : SState} {o1 o0 : Nat}
    (hx : exec b digS = some (S', .cond (.not (.cmp .eq .W64 (.load 1 o1 8) (.load 0 o0 8)))
      label_21))
    (hok : MidOk 208 8 slots S' = true ∧ S'.mem = [] ∧ RegsAre S' [] [.rsp, .rdi] = true)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + j)) (hf : QF m0 8 st.data)
    {base : BitVec 64} (hwf : (envQ m0 st.data [(base, 40)] 0).WF)
    (hal : (addR .rdx .rsi).eval (envQ m0 st.data [(base, 40)] 0) = base + BitVec.ofInt 64 32)
    {x y : UInt64} (hx1 : NativeRustcVm.WordAt st.data.dmem (off base o1) x)
    (hy : FW m0 st.data o0 y) :
    Eventually (step1 Host.exe) (fun st' ↦ QF m0 8 st'.data ∧ st'.data.dmem = st.data.dmem ∧
      (∀ r, r ≠ .rsp → r ≠ .rdi → reg st'.data r = reg st.data r) ∧
      (st'.pc = Host.addrOf (k + b25Offset) ∧ x ≠ y ∨
        st'.pc = Host.addrOf (k + j + b.length) ∧ x = y)) st := by
  obtain ⟨hmid, hmem, hR⟩ := hok
  have hm : Match (envQ m0 st.data [(base, 40)] 0) digS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨hal, trivial⟩
  refine stepM hp hpre hb hne hx hmid nofun hpc hf hwf hm (Or.inl (by rw [hmem]; simp))
    fun st1 hf1 _ _ hm1 hpc1 ↦ .done _ ⟨hf1, hm1.dmem_eq hwf hmem, fun r h1 h2 ↦ ?_, ?_⟩
  · exact regK hm1 hR r (by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2) rfl
  · have hc : (SBool.not (.cmp .eq .W64 (.load 1 o1 8) (.load 0 o0 8))).eval
        (envQ m0 st.data [(base, 40)] 0) = !decide (x = y) := by
      simp only [SBool.eval, Sym.eval]
      rw [load_ofMachine (r := 1) (o := o1) rfl hx1, load_ofMachine (r := 0) (o := o0) rfl hy,
        eq_u64']
    simp only [PcOk, hc] at hpc1
    by_cases hxy : x = y
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hxy]))] at hpc1
      exact .inr ⟨hpc1, hxy⟩
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hxy]))] at hpc1
      exact .inl ⟨hpc1.trans (by rw [hp.label label_21_at]; rfl), hxy⟩

/-- **One top node checked**: from `.L26` with `i < |top|` nodes matching, the exit (a rejection),
`.L26` with `i + 1`, or `b34` after the last. -/
theorem check_step (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0) {root : RootW}
    (hok : RootOk s m0 root) {top : List NodeW} {sh : TState} (hlen : nB Q root ≤ s.proof.length)
    (hrun : (climbLevels root.height (lvQ s Q root)).run (s1Q s Q root) = some (top, sh))
    {i : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + b29Offset))
    (hI : DI a s Q m0 root top sh i st.data) (hi : i < top.length) :
    Eventually (step1 Host.exe)
      (fun st' ↦ Goal a s Q m0 st' ∨ DI a s Q m0 root top sh (i + 1) st'.data ∧
        (st'.pc = Host.addrOf (k + b29Offset) ∧ i + 1 < top.length ∨
          st'.pc = Host.addrOf (k + b34Offset) ∧ i + 1 = top.length)) st := by
  have L := lay hpre
  have hsp := L.sp
  have hsp8 := L.sp8
  have htl := hI.tl
  have hp2 : root.height % 2 < 2 := Nat.mod_lt _ (by omega)
  have hA := arrQ_toNat L hp2
  set base := off (arrQ m0 (root.height % 2)) (40 * i) with hbase
  have hbn : base.toNat = (mwQ m0).toNat + 1808 + 9040 * (root.height % 2) + 40 * i := by
    rw [hbase, toNat_off (by have := L.nwM; omega), hA]
  have hbase' : base = off (mwQ m0) (1808 + 9040 * (root.height % 2) + 40 * i) := off_off _ _ _
  have hnode : NodeAt st.data.dmem base top[i] := hI.nodes i hi
  have hdw : ∀ w (hw : w < 4), NativeRustcVm.WordAt st.data.dmem (off base (8 + 8 * w))
      (top[i].digest[w]) := fun w hw ↦ by
    have := wordAt_digest hnode.2 w hw
    rwa [off_off] at this
  -- The environment of the compared node, in a state with the memory and RDX, RSI kept.
  have env : ∀ {stx : MachineState}, QF m0 8 stx.data → stx.data.dmem = st.data.dmem →
      reg stx.data .rdx = reg st.data .rdx → reg stx.data .rsi = reg st.data .rsi →
      (envQ m0 stx.data [(base, 40)] 0).WF ∧
        (addR .rdx .rsi).eval (envQ m0 stx.data [(base, 40)] 0) = base + BitVec.ofInt 64 32 := by
    intro stx hfx _ hdx hsx
    have hmap : NativeRustcVm.Mapped m0.dmem base 40 := by
      rw [hbase']
      exact mapped_off (N := merkleBytes) (pre_mw hpre).1 (by unfold merkleBytes queryCap nodeBytes; omega)
    refine ⟨wf1 hpre hfx hmap (by have := L.nwM; omega) (by have := L.sM; omega) 0, ?_⟩
    show reg stx.data .rdx + reg stx.data .rsi = _
    rw [hdx, hsx, hI.rdx, hI.rsi]
    exact dig_alias _ _
  -- A rejection: a word differs.
  have fail : ∀ {stx : MachineState} (w : Nat) (hw : w < 4), QF m0 8 stx.data →
      reg stx.data .rcx = outQ m0 → stx.pc = Host.addrOf (k + b25Offset) →
      top[i].digest[w] ≠ root.digest[w] →
      Eventually (step1 Host.exe) (fun st' ↦ Goal a s Q m0 st' ∨
        DI a s Q m0 root top sh (i + 1) st'.data ∧
          (st'.pc = Host.addrOf (k + b29Offset) ∧ i + 1 < top.length ∨
            st'.pc = Host.addrOf (k + b34Offset) ∧ i + 1 = top.length)) stx := by
    intro stx w hw hfx hcx hpx hne
    refine .mono (exit_b25' hp hpre hpx hfx hcx ?_) fun _ h ↦ .inl h
    rw [run0, run_top hok hlen hrun]
    cases hc : top.all (·.digest == root.digest)
    · rfl
    · exfalso
      have := List.all_eq_true.mp hc top[i] (List.getElem_mem hi)
      simp only [beq_iff_eq] at this
      exact digest_ne hw hne this
  -- `b29` to `b32`: the four words.
  have e0 := env hI.fr rfl rfl rfl
  refine Eventually.bind (cmp_step hp hpre b29_in_code (by simp [b29]) exit_b29 ok_b29 hpc hI.fr
    e0.1 e0.2 (hdw 0 (by omega)) hI.loc.d0) fun st1 ⟨hf1, hd1, hr1, h1⟩ ↦ ?_
  rcases h1 with ⟨hpc1, hne⟩ | ⟨hpc1, he0⟩
  · exact fail 0 (by omega) hf1 ((hr1 .rcx (by native_decide) (by native_decide)).trans hI.rcx) hpc1 hne
  have e1 := env hf1 hd1 (hr1 .rdx (by native_decide) (by native_decide)) (hr1 .rsi (by native_decide) (by native_decide))
  refine Eventually.bind (cmp_step hp hpre b30_in_code (by simp [b30]) exit_b30 ok_b30
    (hpc1.trans (by rw [Nat.add_assoc, b29_next])) hf1 e1.1 e1.2 (x := top[i].digest[1]) (y := root.digest[1])
    (by rw [hd1]; exact hdw 1 (by omega)) (by unfold FW; rw [hd1]; exact hI.loc.d1))
    fun st2 ⟨hf2, hd2, hr2, h2⟩ ↦ ?_
  have hr02 : ∀ r, r ≠ .rsp → r ≠ .rdi → reg st2.data r = reg st.data r :=
    fun r h1' h2' ↦ (hr2 r h1' h2').trans (hr1 r h1' h2')
  rcases h2 with ⟨hpc2, hne⟩ | ⟨hpc2, he1⟩
  · exact fail 1 (by omega) hf2 ((hr02 .rcx (by native_decide) (by native_decide)).trans hI.rcx) hpc2 hne
  have hd02 := hd2.trans hd1
  have e2 := env hf2 hd02 (hr02 .rdx (by native_decide) (by native_decide)) (hr02 .rsi (by native_decide) (by native_decide))
  refine Eventually.bind (cmp_step hp hpre b31_in_code (by simp [b31]) exit_b31 ok_b31
    (hpc2.trans (by rw [Nat.add_assoc, b30_next])) hf2 e2.1 e2.2 (x := top[i].digest[2]) (y := root.digest[2])
    (by rw [hd02]; exact hdw 2 (by omega)) (by unfold FW; rw [hd02]; exact hI.loc.d2))
    fun st3 ⟨hf3, hd3, hr3, h3⟩ ↦ ?_
  have hr03 : ∀ r, r ≠ .rsp → r ≠ .rdi → reg st3.data r = reg st.data r :=
    fun r h1' h2' ↦ (hr3 r h1' h2').trans (hr02 r h1' h2')
  rcases h3 with ⟨hpc3, hne⟩ | ⟨hpc3, he2⟩
  · exact fail 2 (by omega) hf3 ((hr03 .rcx (by native_decide) (by native_decide)).trans hI.rcx) hpc3 hne
  have hd03 := hd3.trans hd02
  have e3 := env hf3 hd03 (hr03 .rdx (by native_decide) (by native_decide)) (hr03 .rsi (by native_decide) (by native_decide))
  refine Eventually.bind (cmp_step hp hpre b32_in_code (by simp [b32]) exit_b32 ok_b32
    (hpc3.trans (by rw [Nat.add_assoc, b31_next])) hf3 e3.1 e3.2 (x := top[i].digest[3]) (y := root.digest[3])
    (by rw [hd03]; exact hdw 3 (by omega)) (by unfold FW; rw [hd03]; exact hI.loc.d3))
    fun st4 ⟨hf4, hd4, hr4, h4⟩ ↦ ?_
  have hr04 : ∀ r, r ≠ .rsp → r ≠ .rdi → reg st4.data r = reg st.data r :=
    fun r h1' h2' ↦ (hr4 r h1' h2').trans (hr03 r h1' h2')
  rcases h4 with ⟨hpc4, hne⟩ | ⟨hpc4, he3⟩
  · exact fail 3 (by omega) hf4 ((hr04 .rcx (by native_decide) (by native_decide)).trans hI.rcx) hpc4 hne
  have hd04 := hd4.trans hd03
  have hdig : top[i].digest = root.digest := digest_eq he0 he1 he2 he3
  -- `b33`: the next node.
  refine stepR hp hpre b33_in_code (by simp [b33]) exit_b33 ok_b33.1 (ret := 0) nofun
    (hpc4.trans (by rw [Nat.add_assoc, b32_next])) hf4 fun st5 hf5 _ hd5 hm5 hpc5 ↦ ?_
  obtain ⟨-, hmem33, hR33⟩ := ok_b33
  have hd05 := (hd5 hmem33).trans hd04
  have hrsi5 : reg st5.data .rsi = BitVec.ofNat 64 (40 * (i + 1)) := by
    rw [regV hm5 hR33 .rsi rfl rfl]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 40) (reg st4.data .rsi) = _
    rw [hr04 .rsi (by native_decide) (by native_decide), hI.rsi]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]; congr 1; omega
  have hI' : DI a s Q m0 root top sh (i + 1) st5.data := by
    refine ⟨hf5, hI.loc.of_eq hd05, by rw [hd05]; exact hI.rows, by rw [hd05]; exact hI.ts,
      by rw [hd05]; exact hI.nodes, ?_, ?_, ?_, hrsi5, htl, fun i' hi' hlt ↦ ?_⟩
    · rw [regK hm5 hR33 .rcx rfl rfl, hr04 .rcx (by native_decide) (by native_decide)]; exact hI.rcx
    · rw [regK hm5 hR33 .rdx rfl rfl, hr04 .rdx (by native_decide) (by native_decide)]; exact hI.rdx
    · rw [regK hm5 hR33 .rax rfl rfl, hr04 .rax (by native_decide) (by native_decide)]; exact hI.rax
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | rfl
      · exact hI.ok i' hi' h'
      · exact hdig
  have hc : (SBool.not (.cmp .eq .W64 (.reg .rax) (.bin .add .W64 (.lit 40) (.reg .rsi)))).eval
      (envQ m0 st4.data [] 0) = !decide (top.length = i + 1) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      Env.ofMachine_regs]
    rw [show st4.data.regs.get64 .rax = _ from (hr04 .rax (by native_decide) (by native_decide)).trans hI.rax,
      show st4.data.regs.get64 .rsi = _ from (hr04 .rsi (by native_decide) (by native_decide)).trans hI.rsi,
      ← BitVec.ofNat_add, ofNat_eq_iff (by omega) (by omega)]
    simp only [Bool.not_inj_iff]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    omega
  simp only [PcOk, hc] at hpc5
  by_cases hl : top.length = i + 1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hl]))] at hpc5
    exact .done _ (.inr ⟨hI', .inr ⟨hpc5.trans (by rw [Nat.add_assoc, b33_next]), hl.symm⟩⟩)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hl]))] at hpc5
    exact .done _ (.inr ⟨hI', .inl ⟨hpc5.trans (by rw [hp.label label_26_at]; rfl), by omega⟩⟩)

/-- **The top's check**: from `.L24`, the postcondition. -/
theorem check_spec (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0) {root : RootW}
    (hok : RootOk s m0 root) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b27Offset))
    (h : TI a s Q m0 root st.data) : Eventually (step1 Host.exe) (Goal a s Q m0) st := by
  have L := lay hpre
  obtain ⟨top, sh, hrun, hts, hnodes, htl, hrdx⟩ := h.run
  have hPl : (PQ Q).length ≤ 226 := length_PQ_le (pre_cap hpre)
  have hck := h.ck
  -- `b27`: an empty top level.
  refine stepR hp hpre b27_in_code (by simp [b27]) exit_b27 ok_b27.1 (ret := 0) nofun hpc hck.fr
    fun st1 hf1 _ hd1 hm1 hpc1 ↦ ?_
  obtain ⟨-, hmem27, hR27⟩ := ok_b27
  have hd1 := hd1 hmem27
  have hc27 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)).eval
      (envQ m0 st.data [] 0) = decide (top.length = 0) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      BitVec.and_self, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .rdx = _ from hrdx, ofNat_eq_iff (by omega) (by native_decide)]
  simp only [PcOk, hc27] at hpc1
  by_cases h0 : top.length = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true h0))] at hpc1
    have hnil : top = [] := List.eq_nil_of_length_eq_zero h0
    exact exit_ok hp hpre hok hck.len hrun (by rw [hnil]; rfl)
      (hpc1.trans (by rw [hp.label label_31_at]; rfl)) hf1 (by rw [hd1]; exact hck.rows)
      (by rw [hd1]; exact hts) ((regK hm1 hR27 .rcx rfl rfl).trans hck.rcx)
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using h0))] at hpc1
  -- `b28`: the node array, the level's bytes.
  refine stepR hp hpre b28_in_code (by simp [b28]) exit_b28 ok_b28.1 (ret := 0) nofun
    (hpc1.trans (by rw [Nat.add_assoc, b27_next])) hf1 fun st2 hf2 _ hd2 hm2 hpc2 ↦ ?_
  obtain ⟨-, hmem28, hR28⟩ := ok_b28
  have hd2 := (hd2 hmem28).trans hd1
  have hrdx1 : reg st1.data .rdx = BitVec.ofNat 64 top.length :=
    (regK hm1 hR27 .rdx rfl rfl).trans hrdx
  have hI0 : DI a s Q m0 root top sh 0 st2.data := by
    refine ⟨hf2, hck.loc.of_eq hd2, by rw [hd2]; exact hck.rows, by rw [hd2]; exact hts,
      by rw [hd2]; exact hnodes, ?_, ?_, ?_, ?_, by omega, fun _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    · rw [regK hm2 hR28 .rcx rfl rfl, regK hm1 hR27 .rcx rfl rfl]; exact hck.rcx
    · rw [regV hm2 hR28 .rdx rfl rfl]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 1840) (BinOp.apply .add .W64 (reg st1.data .rbx)
        (BinOp.apply .mul .W64 (BinOp.apply .and .W32 (reg st1.data .r13) (BitVec.ofNat 64 1))
          (BitVec.ofNat 64 9040))) = _
      rw [regK hm1 hR27 .rbx rfl rfl, regK hm1 hR27 .r13 rfl rfl, hck.rbx, h.r13, and1_W32]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact topR_eq _ _
    · rw [regV hm2 hR28 .rax rfl rfl]
      show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (reg st1.data .rdx) (BitVec.ofNat 64 3))
        (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (reg st1.data .rdx) (BitVec.ofNat 64 3))
          (BitVec.ofNat 64 4)) = _
      rw [hrdx1, forty]
    · rw [regV hm2 hR28 .rsi rfl rfl]; rfl
  simp only [PcOk] at hpc2
  have hloop : ∀ {nn : Nat} {st' : MachineState},
      (st'.pc = Host.addrOf (k + b29Offset) ∧ ∃ i, top.length - i = nn ∧ i < top.length ∧
        DI a s Q m0 root top sh i st'.data) →
      Eventually (step1 Host.exe) (fun st'' ↦ Goal a s Q m0 st'' ∨
        st''.pc = Host.addrOf (k + b34Offset) ∧ DI a s Q m0 root top sh top.length st''.data) st' :=
    Sym.loop (fun nn (st' : MachineState) ↦ st'.pc = Host.addrOf (k + b29Offset) ∧
        ∃ i, top.length - i = nn ∧ i < top.length ∧ DI a s Q m0 root top sh i st'.data)
      fun nn st' ⟨hpc', i, hin, hi, hI⟩ ↦ by
        refine Eventually.mono (check_step hp hpre hok hck.len hrun hpc' hI hi) fun st'' h' ↦ ?_
        rcases h' with h' | ⟨hI', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact .inl (.inl h')
        · exact .inr ⟨top.length - (i + 1), by omega, h1, i + 1, rfl, h2, hI'⟩
        · exact .inl (.inr ⟨h1, h2 ▸ hI'⟩)
  refine Eventually.bind (hloop ⟨hpc2.trans (by rw [Nat.add_assoc, b28_next]), 0, rfl,
    Nat.pos_of_ne_zero h0, hI0⟩) fun st3 h3 ↦ ?_
  rcases h3 with h3 | ⟨hpc3, hI3⟩
  · exact .done _ h3
  have hall : top.all (·.digest == root.digest) = true := by
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp [hI3.ok i hi hi]
  exact exit_ok hp hpre hok hck.len hrun hall hpc3 hI3.fr hI3.rows hI3.ts hI3.rcx
end

end NativeRustcVmX64.Sumcheck.QueryOpenings
