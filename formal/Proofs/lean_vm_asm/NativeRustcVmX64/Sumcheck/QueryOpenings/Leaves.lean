module

public import NativeRustcVmX64.Sumcheck.QueryOpenings.Rows
public import Bridge.NativeRustcVmX64.Code.Vm.Keccak256WordsOfQueryOpenings.Names

/-!
# `TState::query_openings`: the first level's nodes (x86-64)

`b13` starts the loop (R8 the position's index `k`, RBP `224 + 5 k`, node `k`'s words past the
positions; R15 the width), `b14` reads position `k` and calls `keccak256_words` on leaf `k` (its
hash into the frame at `112`), `b15` stores node `k` (the position, the hash) in the `MerkleW`'s
node array `0` (`LI`, `leaf_step`). `leaves_spec`: `.L13` (`b16`) with every node (`L16`).

What the later steps change of the memory keeps the `Loc` words, the `Rows`, the count and the
`TState`'s address (`keepLR`): the stack below the frame's words, the hash's words, the
`MerkleW`'s nodes.
-/

namespace NativeRustcVmX64.Sumcheck.QueryOpenings

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeVm.Model NativeRustcVm.Transcript
open NativeVm.Transcript (sortD)

@[expose] public section

/-- The first level's nodes. -/
abbrev lvQ (s : TState) (Q : Array UInt64) (root : RootW) : List NodeW :=
  leaves (rowsQ s Q root) (PQ Q)

/-- **The loop's invariant** at `.L12`, `k` nodes stored. -/
structure LI [Labels] (a : NativeRustcVm.Region) (s : TState) (Q : Array UInt64) (m0 : MachineData)
    (root : RootW) (k : Nat) (d : MachineData) : Prop where
  rm : RM a s Q m0 root d
  nodes : NodesAt d.dmem (off (mwQ m0) 1784) ((lvQ s Q root).take k)
  r13 : reg d .r13 = BitVec.ofNat 64 (8 * root.width)
  r14 : reg d .r14 = mwQ m0
  r15 : reg d .r15 = BitVec.ofNat 64 root.width
  r8 : reg d .r8 = BitVec.ofNat 64 k
  rbp : reg d .rbp = BitVec.ofNat 64 (224 + 5 * k)

/-- **At `.L13`**: the rows, every node of the first level. -/
structure L16 [Labels] (a : NativeRustcVm.Region) (s : TState) (Q : Array UInt64) (m0 : MachineData)
    (root : RootW) (d : MachineData) : Prop where
  rm : RM a s Q m0 root d
  nodes : NodesAt d.dmem (off (mwQ m0) 1784) (lvQ s Q root)
  r14 : reg d .r14 = mwQ m0
  rdx : reg d .rdx = BitVec.ofNat 64 (PQ Q).length

end

public section

/-- A digest's four words. -/
theorem wordsAt_digest {d : Mem 64} {b : BitVec 64} {D : LeanVM.Protocol.Digest256}
    (h0 : NativeRustcVm.WordAt d b D[0]) (h1 : NativeRustcVm.WordAt d (off b 8) D[1])
    (h2 : NativeRustcVm.WordAt d (off b 16) D[2]) (h3 : NativeRustcVm.WordAt d (off b 24) D[3]) :
    NativeRustcVm.WordsAt d b D.toList := by
  rw [wordsAt_iff]
  intro i hi
  have hi4 : i < 4 := by simpa using hi
  interval_cases i
  · simpa [off_zero] using h0
  · simpa using h1
  · simpa using h2
  · simpa using h3

/-- Word `i` of a digest's four. -/
theorem wordAt_digest {d : Mem 64} {b : BitVec 64} {D : LeanVM.Protocol.Digest256}
    (h : NativeRustcVm.WordsAt d b D.toList) (i : Nat) (hi : i < 4) :
    NativeRustcVm.WordAt d (off b (8 * i)) D[i] := by
  have := (wordsAt_iff.mp h) i (by simpa using hi)
  simpa using this

theorem alias8 (b x : BitVec 64) (k : Nat) (hx : x = BitVec.ofNat 64 k) :
    b + x * BitVec.ofNat 64 8 = off b (8 * k) := by
  rw [hx, ← BitVec.ofNat_mul, Nat.mul_comm]

theorem alias_node (b x : BitVec 64) (k : Nat) (hx : x = BitVec.ofNat 64 (224 + 5 * k)) :
    b + x * BitVec.ofNat 64 8 = off b (1784 + 40 * k) + BitVec.ofInt 64 8 := by
  rw [hx, ← BitVec.ofNat_mul, off, BitVec.add_assoc,
    show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  congr 2
  omega

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {Q : Array UInt64} {m0 : MachineData}

/-- **The `Loc` words, the `Rows`, the count and the `TState`'s address kept** where the changes
are below the frame's words, in the hash's words, the `TState` or the `MerkleW`'s nodes. -/
theorem keepLR (L : Lay m0 a) {root : RootW} {d d' : MachineData} (hloc : Loc m0 root d)
    (hrows : RowsAt d.dmem (off (fQ m0) 24) a (mwQ m0) (rowsQ s Q root))
    (hcnt : FW m0 d 8 (PQ Q).length.toUInt64) (ht : FW m0 d 64 (UInt64.ofBitVec (tQ m0)))
    {R : BitVec 64 → Prop} (hs : NativeRustcVm.SameOutside d.dmem d'.dmem R)
    (hR : ∀ q, R q → ((rspOf m0).toNat - 1168 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 184) ∨
      ((rspOf m0).toNat - 80 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 48) ∨
      ((tQ m0).toNat ≤ q.toNat ∧ q.toNat < (tQ m0).toNat + 728) ∨
      ((mwQ m0).toNat + 1784 ≤ q.toNat ∧ q.toNat < (mwQ m0).toNat + 19624)) :
    Loc m0 root d' ∧ RowsAt d'.dmem (off (fQ m0) 24) a (mwQ m0) (rowsQ s Q root) ∧
      FW m0 d' 8 (PQ Q).length.toUInt64 ∧ FW m0 d' 64 (UInt64.ofBitVec (tQ m0)) := by
  have := L.sp; have := L.sp8; have := L.sT; have := L.sM; have := L.tM
  refine ⟨Loc.keep L hloc hs fun q hq ↦ by have := hR q hq; omega,
    rows_keep hrows hs (by rw [fQ_off L (by omega)]; omega) L.nwA (by have := L.nwM; omega)
      fun q hq ↦ ?_,
    fw_keep L (by omega) hcnt hs fun q hq ↦ by have := hR q hq; omega,
    fw_keep L (by omega) ht hs fun q hq ↦ by have := hR q hq; omega⟩
  rw [fQ_off L (by omega)]
  have := hR q hq; have := L.sA; have := L.tA; have := L.mA
  omega

end

variable [Host] {a : NativeRustcVm.Region} {s : TState} {Q : Array UInt64} {m0 : MachineData}
  {k : Nat}

/-- **One node stored**: from `.L12` with `j < |P|` nodes, `.L12` with `j + 1`, or `.L13` after
the last. -/
theorem leaf_step (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    (hleaf : ∀ a q rows, Spec (Labels.label NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings.entryLabel)
      (Keccak256WordsLeafPre a q rows) (Keccak256WordsLeafPost rows))
    {root : RootW} (hok : RootOk s m0 root) {j : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b14Offset)) (hI : LI a s Q m0 root j st.data)
    (hj : j < (PQ Q).length) :
    Eventually (step1 Host.exe)
      (fun st' ↦ LI a s Q m0 root (j + 1) st'.data ∧
        reg st'.data .rdx = BitVec.ofNat 64 (PQ Q).length ∧
        (st'.pc = Host.addrOf (k + b14Offset) ∧ j + 1 < (PQ Q).length ∨
          st'.pc = Host.addrOf (k + b16Offset) ∧ j + 1 = (PQ Q).length)) st := by
  have L := lay hpre
  have hsp := L.sp
  have hsp8 := L.sp8
  have h := hI.rm
  have c := ctx hpre
  have hPl : (PQ Q).length ≤ 223 := length_PQ_le (pre_cap hpre)
  have hPl' : (sortD Q.toList).length ≤ 223 := hPl
  have hwid := hok.width
  have hmw : NativeRustcVm.Mapped m0.dmem (mwQ m0) 19624 := (pre_mw hpre).1
  -- `b14`: position `j`, `keccak256_words`.
  set x := off (mwQ m0) (8 * j) with hx
  have hxn : x.toNat = (mwQ m0).toNat + 8 * j := toNat_off (by have := L.nwM; omega)
  have hposw : NativeRustcVm.WordAt st.data.dmem x (PQ Q)[j] := by
    have := (wordsAt_iff.mp h.rows.positions.2) j (by simpa using hj)
    simpa using this
  have hwf := wf1 hpre h.fr (x := x) (n := 8) (mapped_off hmw (by omega))
    (by have := L.nwM; omega) (by have := L.sM; omega)
    (Host.addrOf (k + b14Offset + b14.length)).toBitVec
  have hal : (addM .r14 .r8 8).eval
      (envQ m0 st.data [(x, 8)] (Host.addrOf (k + b14Offset + b14.length)).toBitVec) =
      (envQ m0 st.data [(x, 8)] (Host.addrOf (k + b14Offset + b14.length)).toBitVec).base 1 +
        BitVec.ofInt 64 0 := by
    show reg st.data .r14 + reg st.data .r8 * BitVec.ofNat 64 8 = x + _
    rw [ofInt_zero64, BitVec.add_zero, hI.r14]
    exact alias8 _ _ _ hI.r8
  have hm : Match (envQ m0 st.data [(x, 8)] (Host.addrOf (k + b14Offset + b14.length)).toBitVec)
      posS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.fr.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨hal, trivial⟩
  refine stepM hp hpre b14_in_code (by simp [b14]) exit_b14 ok_b14.1 (fun _ _ ↦ rfl) hpc h.fr hwf
    hm (Or.inl fun w hw ↦ (ok_b14.2.1 w hw).1) fun st1 hf1 _ _ hm1 hpc1 ↦ ?_
  obtain ⟨-, hW14, hR14⟩ := ok_b14
  have hs1 : NativeRustcVm.SameOutside st.data.dmem st1.data.dmem (NativeRustcVm.InRange (fQ m0) 8) :=
    sameOutside_low hwf hm1 (r := 0) rfl (hi := 8) (by omega) hW14
  have hs1n : ∀ q, NativeRustcVm.InRange (fQ m0) 8 q →
      (rspOf m0).toNat - 192 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 184 := fun q hq ↦ by
    rw [inR (by rw [fQ_nat L]; omega), fQ_nat L] at hq; omega
  have hrdi1 : reg st1.data .rdi = off (fQ m0) 112 :=
    (regV hm1 hR14 .rdi rfl rfl).trans (eval_ptr0 112)
  have hrcx1 : reg st1.data .rcx = off (fQ m0) 24 :=
    (regV hm1 hR14 .rcx rfl rfl).trans (eval_ptr0 24)
  have hrsi1 : reg st1.data .rsi = BitVec.ofNat 64 root.width :=
    (regV hm1 hR14 .rsi rfl rfl).trans hI.r15
  have hrdx1 : reg st1.data .rdx = BitVec.ofNat 64 (8 * root.width) :=
    (regV hm1 hR14 .rdx rfl rfl).trans hI.r13
  have hr81 : reg st1.data .r8 = BitVec.ofNat 64 j := (regK hm1 hR14 .r8 rfl rfl).trans hI.r8
  have hrbx1 : reg st1.data .rbx = BitVec.ofNat 64 (j + 1) := by
    rw [regV hm1 hR14 .rbx rfl rfl]
    show BinOp.apply .add .W64 (reg st.data .r8) (BitVec.ofNat 64 1) = _
    rw [hI.r8]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
  have hr121 : reg st1.data .r12 = (PQ Q)[j].toBitVec :=
    (regV hm1 hR14 .r12 rfl rfl).trans
      (load_ofMachine (r := 1) (o := 0) rfl (by rw [off_zero]; exact hposw))
  have hat := hf1.at_ L
  obtain ⟨hloc1, hrows1, hcnt1, ht1⟩ := keepLR L h.loc h.rows h.count h.t hs1 fun q hq ↦
    Or.inl (by have := hs1n q hq; omega)
  have hout := c.outOk_frame hat le_leaf (o := 112) (n := 32) (by omega) (by omega)
  have hPre : Keccak256WordsLeafPre a (mwQ m0) (rowsQ s Q root) st1.data := by
    refine ⟨c.stackOk hat le_leaf, c.rcAt hat le_leaf, ?_, ?_, ?_, ?_, ?_, ?_,
      c.apart hat le_leaf (pre_tok hpre).2.1, L.nwA, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrcx1]; exact hrows1
    · rw [hrcx1]
      show (off (fQ m0) 24).toNat + 40 ≤ 2 ^ 64
      rw [fQ_off L (by omega)]; omega
    · rw [hrsi1, toNat_ofNat' (by omega)]
    · rw [hrdx1, toNat_ofNat' (by omega)]
    · rw [hr81, toNat_ofNat' (by omega)]; simpa using hj
    · rw [hrcx1]
      exact c.apart_frame_callee hat le_leaf (o := 24) (n := 40) (by omega) (by omega)
    · rw [hrdi1]; exact hout.1
    · rw [hrdi1]; exact hout.2.1
    · rw [hrdi1]; exact hout.2.2.2.2.1
    · rw [hrdi1]; exact hout.2.2.2.2.2
    · refine c.gotAt hat le_leaf (pre_got hpre) hf1.same (fun q hq ↦ ?_) fun l hl y hy ↦ ?_
      · rcases hq with hq | hq | hq | hq
        · exact Or.inr ⟨(outQ m0, rowsBytes), .tail _ (.tail _ (.head _)), (pre_out hpre).2.1, hq⟩
        · exact Or.inr ⟨(tQ m0, tstateBytes), .head _, (pre_ts hpre).footprint.1.2, hq⟩
        · exact Or.inr ⟨(mwQ m0, merkleBytes), .tail _ (.tail _ (.tail _ (.head _))),
            (pre_mw hpre).2.1, hq⟩
        · exact Or.inl hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · rw [hrdi1]
          exact got_apart_frame (pre_got hpre) (pre_stack hpre) hl (F := 192) (ob := 112)
            (len := 32) (by decide) (by decide)
        · exact ((pre_got hpre).1 l hl).2.2.2 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  refine call_then hpc1 (hleaf _ _ _) hPre fun st2 hpc2 hrsp2 hpost ↦ ?_
  simp only [Keccak256WordsLeafPost, hrdi1, hr81, toNat_ofNat' (show j < 2 ^ 64 by omega)]
    at hpost
  obtain ⟨hdig, hso2, hsv2⟩ := hpost
  have hcb := fun (q : BitVec 64) (hq : NativeRustcVm.InRange (stackBelow st1.data keccak256WordsLeafStack)
      keccak256WordsLeafStack q) ↦ callee_below L hf1 (Nc := keccak256WordsLeafStack) (by decide) hq
  have hoR : ∀ q, NativeRustcVm.InRange (off (fQ m0) 112) 32 q →
      (rspOf m0).toNat - 80 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 48 := fun q hq ↦ by
    rw [inR (by rw [fQ_off L (by omega)]; omega), fQ_off L (by omega)] at hq; omega
  have hf2 : QF m0 8 st2.data :=
    QF.call L hf1 (Nc := keccak256WordsLeafStack) (by decide) hsv2 hrsp2
      (R := NativeRustcVm.InRange (off (fQ m0) 112) 32) (fun q hq ↦ by
        have := hoR q hq
        exact ⟨(chg_iff L).mpr (Or.inr (Or.inr (Or.inr (by omega)))), by omega⟩) hso2
  have hR12 : ∀ q, (NativeRustcVm.InRange (off (fQ m0) 112) 32 q ∨
      NativeRustcVm.InRange (stackBelow st1.data keccak256WordsLeafStack) keccak256WordsLeafStack q) →
      ((rspOf m0).toNat - 1168 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 192) ∨
        ((rspOf m0).toNat - 80 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 48) := by
    intro q hq
    rcases hq with hq | hq
    · exact Or.inr (hoR q hq)
    · have := hcb q hq; unfold keccak256WordsLeafStack keccakFStack at this; omega
  obtain ⟨hloc2, hrows2, hcnt2, ht2⟩ := keepLR L hloc1 hrows1 hcnt1 ht1 hso2 fun q hq ↦ by
    rcases hR12 q hq with h' | h'
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl h')
  have hs02 := hs1.trans hso2
  have hR02 : ∀ q, (NativeRustcVm.InRange (fQ m0) 8 q ∨ (NativeRustcVm.InRange (off (fQ m0) 112) 32 q ∨
      NativeRustcVm.InRange (stackBelow st1.data keccak256WordsLeafStack) keccak256WordsLeafStack q)) →
      (rspOf m0).toNat - 1168 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat := by
    intro q hq
    rcases hq with hq | hq
    · have := hs1n q hq; omega
    · rcases hR12 q hq with h' | h' <;> omega
  have hts2 : TStateAt st2.data.dmem (tQ m0) a (s1Q s Q root) :=
    ts_keep L h.ts (kept_trans (hm1.kept hwf) hsv2.2) hs02 fun q hq ↦ by
      have := hR02 q hq; have := L.sT; have := L.sA; omega
  have hnodes2 : NodesAt st2.data.dmem (off (mwQ m0) 1784) ((lvQ s Q root).take j) := by
    have hl : ((lvQ s Q root).take j).length = j := by simp [length_leaves]; omega
    refine nodes_keep hI.nodes hs02 ?_ fun q hq h' ↦ ?_
    · rw [hl, toNat_off (by have := L.nwM; omega)]; have := L.nwM; omega
    · rw [hl, toNat_off (by have := L.nwM; omega)] at h'
      have := hR02 q hq; have := L.sM; omega
  have hrbx2 : reg st2.data .rbx = BitVec.ofNat 64 (j + 1) := (hsv2.1 .rbx rfl).trans hrbx1
  have hr122 : reg st2.data .r12 = (PQ Q)[j].toBitVec := (hsv2.1 .r12 rfl).trans hr121
  have hr132 : reg st2.data .r13 = BitVec.ofNat 64 (8 * root.width) :=
    ((hsv2.1 .r13 rfl).trans (regK hm1 hR14 .r13 rfl rfl)).trans hI.r13
  have hr142 : reg st2.data .r14 = mwQ m0 :=
    ((hsv2.1 .r14 rfl).trans (regK hm1 hR14 .r14 rfl rfl)).trans hI.r14
  have hr152 : reg st2.data .r15 = BitVec.ofNat 64 root.width :=
    ((hsv2.1 .r15 rfl).trans (regK hm1 hR14 .r15 rfl rfl)).trans hI.r15
  have hrbp2 : reg st2.data .rbp = BitVec.ofNat 64 (224 + 5 * j) :=
    ((hsv2.1 .rbp rfl).trans (regK hm1 hR14 .rbp rfl rfl)).trans hI.rbp
  -- `b15`: node `j`.
  set y := off (mwQ m0) (1784 + 40 * j) with hy
  have hyn : y.toNat = (mwQ m0).toNat + (1784 + 40 * j) := toNat_off (by have := L.nwM; omega)
  have hwf7 := wf1 hpre hf2 (x := y) (n := 40) (mapped_off hmw (by omega))
    (by have := L.nwM; omega) (by have := L.sM; omega) 0
  have hal7 : (addM .r14 .rbp 8).eval (envQ m0 st2.data [(y, 40)] 0) =
      (envQ m0 st2.data [(y, 40)] 0).base 1 + BitVec.ofInt 64 8 := by
    show reg st2.data .r14 + reg st2.data .rbp * BitVec.ofNat 64 8 = y + _
    rw [hr142]
    exact alias_node _ _ _ hrbp2
  have hm7 : Match (envQ m0 st2.data [(y, 40)] 0) nodeS st2.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf2.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨hal7, trivial⟩
  refine stepM hp hpre b15_in_code (by simp [b15]) exit_b15 ok_b15.1 nofun
    (hpc2.trans (by rw [Nat.add_assoc, b14_next])) hf2 hwf7 hm7
    (Or.inr fun q hq ↦ (chg_iff L).mpr (Or.inr (Or.inr (Or.inl (by
      have := L.nwM; rw [inR (by omega), hyn] at hq; omega))))) fun st3 hf3 _ _ hm3 hpc3 ↦ ?_
  obtain ⟨-, hW15, w0, w8, w16, w24, w32, hR15⟩ := ok_b15
  have hs3 : NativeRustcVm.SameOutside st2.data.dmem st3.data.dmem (NativeRustcVm.InRange y 40) :=
    sameOutside_region hwf7 hm3 (r := 1) rfl fun w hw ↦ ⟨(hW15 w hw).1, Nat.zero_le _, (hW15 w hw).2⟩
  have hyR : ∀ q, NativeRustcVm.InRange y 40 q →
      (mwQ m0).toNat + 1784 + 40 * j ≤ q.toNat ∧ q.toNat < (mwQ m0).toNat + 1784 + 40 * j + 40 :=
    fun q hq ↦ by have := L.nwM; rw [inR (by omega), hyn] at hq; omega
  have hlvj : j < (lvQ s Q root).length := by rw [length_leaves]; exact hj
  have hD : ∀ i (hi : i < 4), (Sym.load 0 (112 + 8 * i) 8).eval (envQ m0 st2.data [(y, 40)] 0) =
      ((lvQ s Q root)[j].digest[i]'hi).toBitVec := by
    intro i hi
    rw [getElem_leaves]
    show (envQ m0 st2.data [(y, 40)] 0).load 0 (112 + 8 * i) 8 = _
    have := wordAt_digest hdig i hi
    rw [off_off] at this
    rw [load_ofMachine (r := 0) (o := 112 + 8 * i) rfl this]
  have hnode : NodeAt st3.data.dmem y (lvQ s Q root)[j] := by
    refine ⟨?_, wordsAt_digest ?_ ?_ ?_ ?_⟩
    · have := wordAt_written hm3 (r := 1) (o := 0) rfl (by omega) w0 (w := (lvQ s Q root)[j].key)
        (by show reg st2.data .r12 = _; rw [hr122, getElem_leaves])
      rwa [off_zero] at this
    · have := wordAt_written hm3 (r := 1) (o := 8) rfl (by omega) w8
        (w := (lvQ s Q root)[j].digest[0]) (hD 0 (by omega))
      exact this
    · have := wordAt_written hm3 (r := 1) (o := 16) rfl (by omega) w16
        (w := (lvQ s Q root)[j].digest[1]) (hD 1 (by omega))
      rw [off_off]; exact this
    · have := wordAt_written hm3 (r := 1) (o := 24) rfl (by omega) w24
        (w := (lvQ s Q root)[j].digest[2]) (hD 2 (by omega))
      rw [off_off]; exact this
    · have := wordAt_written hm3 (r := 1) (o := 32) rfl (by omega) w32
        (w := (lvQ s Q root)[j].digest[3]) (hD 3 (by omega))
      rw [off_off]; exact this
  have hnodes3 : NodesAt st3.data.dmem (off (mwQ m0) 1784) ((lvQ s Q root).take (j + 1)) := by
    have hl : ((lvQ s Q root).take j).length = j := by simp [length_leaves]; omega
    refine nodesAt_take_succ hlvj ?_ (by rw [off_off]; exact hnode)
    refine nodes_keep hnodes2 hs3 ?_ fun q hq h' ↦ ?_
    · rw [hl, toNat_off (by have := L.nwM; omega)]; have := L.nwM; omega
    · rw [hl, toNat_off (by have := L.nwM; omega)] at h'
      have := hyR q hq; omega
  obtain ⟨hloc3, hrows3, hcnt3, ht3⟩ := keepLR L hloc2 hrows2 hcnt2 ht2 hs3 fun q hq ↦ by
    have := hyR q hq; exact Or.inr (Or.inr (Or.inr (by omega)))
  have hts3 : TStateAt st3.data.dmem (tQ m0) a (s1Q s Q root) :=
    ts_keep L hts2 (hm3.kept hwf7) hs3 fun q hq ↦ by
      have := hyR q hq; have := L.tM; have := L.mA; omega
  have hr83 : reg st3.data .r8 = BitVec.ofNat 64 (j + 1) := (regV hm3 hR15 .r8 rfl rfl).trans hrbx2
  have hrbp3 : reg st3.data .rbp = BitVec.ofNat 64 (224 + 5 * (j + 1)) := by
    rw [regV hm3 hR15 .rbp rfl rfl]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 5) (reg st2.data .rbp) = _
    rw [hrbp2]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]; congr 1; omega
  have hcl : (envQ m0 st2.data [(y, 40)] 0).load 0 8 8 = BitVec.ofNat 64 (PQ Q).length := by
    rw [load_ofMachine (r := 0) (o := 8) rfl hcnt2, u64_ofNat]
  have hrm3 : RM a s Q m0 root st3.data := ⟨hf3, hloc3, hts3, hrows3, h.len, hcnt3, ht3⟩
  have hI' : LI a s Q m0 root (j + 1) st3.data :=
    ⟨hrm3, hnodes3, (regK hm3 hR15 .r13 rfl rfl).trans hr132,
      (regK hm3 hR15 .r14 rfl rfl).trans hr142, (regK hm3 hR15 .r15 rfl rfl).trans hr152,
      hr83, hrbp3⟩
  have hc : (SBool.not (.cmp .eq .W64 (.load 0 8 8) (.reg .rbx))).eval
      (envQ m0 st2.data [(y, 40)] 0) = !decide ((PQ Q).length = j + 1) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs]
    rw [hcl, show st2.data.regs.get64 .rbx = _ from hrbx2, ofNat_eq_iff (by omega) (by omega)]
  have hrdx3 : reg st3.data .rdx = BitVec.ofNat 64 (PQ Q).length :=
    (regV hm3 hR15 .rdx rfl rfl).trans hcl
  simp only [PcOk, hc] at hpc3
  by_cases hl : (PQ Q).length = j + 1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hl]))] at hpc3
    exact .done _ ⟨hI', hrdx3, .inr ⟨hpc3.trans (by rw [Nat.add_assoc, b15_next]), hl.symm⟩⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hl]))] at hpc3
    exact .done _ ⟨hI', hrdx3, .inl ⟨hpc3.trans (by rw [hp.label label_12_at]; rfl), by omega⟩⟩


omit [Host] in
theorem nodesAt_nil (d : Mem 64) (b : BitVec 64) : NodesAt d b [] := fun _ h ↦ absurd h (by simp)

/-- **The first level**: from the rows, `.L13` with every node stored. -/
theorem leaves_spec (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    (hleaf : ∀ a q rows, Spec (Labels.label NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings.entryLabel)
      (Keccak256WordsLeafPre a q rows) (Keccak256WordsLeafPost rows))
    {root : RootW} (hok : RootOk s m0 root) {st : MachineState} (h : RS a s Q m0 root st.data)
    (hpc : st.pc = Host.addrOf (k + b13Offset) ∧ (PQ Q).length ≠ 0 ∨
      st.pc = Host.addrOf (k + b16Offset) ∧ (PQ Q).length = 0) :
    Eventually (step1 Host.exe)
      (fun st' ↦ st'.pc = Host.addrOf (k + b16Offset) ∧ L16 a s Q m0 root st'.data) st := by
  have L := lay hpre
  rcases hpc with ⟨hpc, hn0⟩ | ⟨hpc, hn0⟩
  · refine stepR hp hpre b13_in_code (by simp [b13]) exit_b13 ok_b13.1 (ret := 0) nofun hpc h.rm.fr
      fun st1 hf1 _ hd1 hm1 hpc1 ↦ ?_
    obtain ⟨-, hmem, hR⟩ := ok_b13
    have hd1 := hd1 hmem
    have hrm := h.rm
    have hI0 : LI a s Q m0 root 0 st1.data := by
      refine ⟨⟨hf1, hrm.loc.of_eq hd1, by rw [hd1]; exact hrm.ts, by rw [hd1]; exact hrm.rows,
        hrm.len, by rw [FW, hd1]; exact hrm.count, by rw [FW, hd1]; exact hrm.t⟩,
        by rw [List.take_zero]; exact nodesAt_nil _ _, (regK hm1 hR .r13 rfl rfl).trans h.r13,
        (regK hm1 hR .r14 rfl rfl).trans h.r14, (regV hm1 hR .r15 rfl rfl).trans h.r12,
        regV hm1 hR .r8 rfl rfl, regV hm1 hR .rbp rfl rfl⟩
    simp only [PcOk] at hpc1
    have hloop : ∀ {nn : Nat} {st' : MachineState},
        (st'.pc = Host.addrOf (k + b14Offset) ∧ ∃ j, (PQ Q).length - j = nn ∧ j < (PQ Q).length ∧
          LI a s Q m0 root j st'.data) →
        Eventually (step1 Host.exe) (fun st'' ↦ st''.pc = Host.addrOf (k + b16Offset) ∧
          LI a s Q m0 root (PQ Q).length st''.data ∧
          reg st''.data .rdx = BitVec.ofNat 64 (PQ Q).length) st' := by
      exact Sym.loop (fun nn (st' : MachineState) ↦ st'.pc = Host.addrOf (k + b14Offset) ∧
          ∃ j, (PQ Q).length - j = nn ∧ j < (PQ Q).length ∧ LI a s Q m0 root j st'.data)
        fun nn st' ⟨hpc', j, hjn, hj, hI⟩ ↦ by
          refine Eventually.mono (leaf_step hp hpre hleaf hok hpc' hI hj)
            fun st'' ⟨hI', hrdx, h'⟩ ↦ ?_
          rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact .inr ⟨(PQ Q).length - (j + 1), by omega, h1, j + 1, rfl, h2, hI'⟩
          · exact .inl ⟨h1, h2 ▸ hI', hrdx⟩
    refine Eventually.mono (hloop ⟨hpc1.trans (by rw [Nat.add_assoc, b13_next]), 0, rfl,
      Nat.pos_of_ne_zero hn0, hI0⟩) fun st2 ⟨hpc2, hI2, hrdx⟩ ↦
      ⟨hpc2, hI2.rm, ?_, hI2.r14, hrdx⟩
    have := hI2.nodes
    rwa [List.take_of_length_le (by rw [length_leaves])] at this
  · refine .done _ ⟨hpc, h.rm, ?_, h.r14, h.rdx⟩
    have : lvQ s Q root = [] := List.eq_nil_of_length_eq_zero (by rw [length_leaves]; exact hn0)
    rw [this]
    exact nodesAt_nil _ _
end

end NativeRustcVmX64.Sumcheck.QueryOpenings
