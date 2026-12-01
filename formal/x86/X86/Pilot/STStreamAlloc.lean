module

public import X86.Pilot.STStreamLoop
public meta import X86.Code.F.Stream_8ace1ff9
public meta import X86.Sym

/-!
# `Hints::stream`: `name.to_string()`

`Z`: at directive 64, the name's copy `q` made (the dangling 1 when empty) and kept in the frame's slot at 8. `C`: at
the call of `__rust_alloc(n, 1)`. `copyStep`: its fresh block (`afterRustAlloc`), the call of `memcpy` from the name
into it (`cpyPre`), to directive 64 with the copy made.
-/

namespace X86.Pilot.STStream

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.STStreamWalks
  X86.Pilot.RustAllocKit X86.Code.F.Stream_8ace1ff9

@[expose] public section

def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"

variable [AllocModel]

/-- A fresh block is apart from bytes that were data memory. -/
theorem fresh_apart {d d' : DataMem} {q a : BitVec 64} {n n' : Nat} (hF : Fresh d d' q n) (hn : 0 < n)
    (ha : Mapped d a n') (hn' : 0 < n') : Apart q n a n' :=
  apart_of_out hF.1 hn hn' fun i hi hin => by
    obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange hin
    have := ha i hi
    rw [e, hF.2.1 j hj] at this
    exact absurd this (by decide)

/-- Data memory is not in a fresh block. -/
theorem notFresh {d d' : DataMem} {q a : BitVec 64} {n : Nat} (hF : Fresh d d' q n) (ha : (d.get? a).isSome) :
    ¬InRange q n a := fun hin => by
  obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange hin
  rw [e, hF.2.1 j hj] at ha
  exact absurd ha (by decide)

/-- At directive 64: the name's copy `q` made (the dangling 1 when empty) in the frame's slot at 8, the push's
words in registers, no element a hit. -/
structure Z (m : MachineData) (q : BitVec 64) (d : MachineData) : Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 8
  rbx : reg d .rbx = vOf m
  r15 : reg d .r15 = capW m
  r14 : reg d .r14 = reg m .rdx
  r13 : reg d .r13 = ptrM m
  rbp : reg d .rbp = BitVec.ofNat 64 (lenM m)
  r12 : reg d .r12 = BitVec.ofNat 64 (48 * lenM m)
  slot : word d.dmem (B m + BitVec.ofNat 64 8) = q
  words : WordsAt d.dmem (B m) (ws m)
  df : d.df = m.df
  kept : Kept m.dmem d.dmem
  z0 : nOf m = 0 → q = 1 ∧ ∀ a, live d.dmem a = live m.dmem a
  q1 : nOf m ≠ 0 → Fresh m.dmem d.dmem q (nOf m) ∧ Adds m.dmem d.dmem q (nOf m) ∧
    bytesOf d.dmem q (nOf m) = bytesOf m.dmem (nmOf m) (nOf m)
  fr : SameOutside m.dmem d.dmem
    (fun a => InRange q (nOf m) a ∨ InRange base size a ∨ InRange (W m) (stack + 280) a)
  none : idxOf m = none
  qnz : nOf m ≠ 0 → q ≠ 0

/-- At the call of `__rust_alloc(n, 1)`. -/
structure C (m d : MachineData) : Prop where
  rsp : rspOf d = B m
  rdi : reg d .rdi = reg m .rdx
  rsi : reg d .rsi = BitVec.ofNat 64 1
  rbx : reg d .rbx = vOf m
  r15 : reg d .r15 = nmOf m
  r14 : reg d .r14 = reg m .rdx
  r13 : reg d .r13 = ptrM m
  rbp : reg d .rbp = BitVec.ofNat 64 (lenM m)
  r12 : reg d .r12 = BitVec.ofNat 64 (48 * lenM m)
  cf : CallFrame m (B m) (ws m) d
  fr : SameOutside m.dmem d.dmem (InRange (B m) 64)
  n0 : nOf m ≠ 0
  none : idxOf m = none

/-- `__rust_alloc`'s window and the frame lie in the stack. -/
theorem rstk {m : MachineData} (hpre : Pre m) : RStk 64 m := by
  obtain ⟨hB, hW, h0, w0, wG, -, -, -, -⟩ := geo hpre
  have hWR : (WR 64 m).toNat = (rspOf m).toNat - (stack + 96) := by
    unfold WR
    rw [toNat_below (by omega_only [h0])]
  have wM : Mapped m.dmem (W m) (stack + 280 + 8) := hpre.stk.wMap
  have wN : NoWrap (W m) (stack + 280 + 8) := hpre.stk.wNw
  obtain ⟨hM, hN⟩ := part_ok wM wN (Kept.refl _) (b := WR 64 m) (n := stack + 40 + 64) (by omega_only [hWR, hW, h0])
    (by omega_only [hWR, hW, h0, w0])
  exact ⟨by omega_only [h0], hM, hN, by unfold Apart; omega_only [hWR, hW, h0, w0, wG], hpre.stk.df⟩

/-- `memcpy`'s precondition at the call: the fresh block from the name, RSP at the frame's base. -/
theorem cpyPre {m d : MachineData} (hpre : Pre m) {q : BitVec 64} (hn : nOf m ≠ 0)
    (hF : Fresh m.dmem d.dmem q (nOf m)) (hk : Kept m.dmem d.dmem) (hdi : reg d .rdi = q)
    (hsi : reg d .rsi = nmOf m) (hdx : reg d .rdx = reg m .rdx) (hsp : rspOf d = B m)
    (hdf : d.df = m.df) : Memcpy.Pre d := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -⟩ := geo hpre
  have hlen : Memcpy.len d = nOf m := by unfold Memcpy.len nOf; rw [hdx]
  have hz : (Memcpy.zone d).toNat = (rspOf m).toNat - 104 := by
    unfold Memcpy.zone
    rw [hsp, toNat_below (by omega_only [hB, h0]), hB]
    omega_only [h0]
  have wM : Mapped m.dmem (W m) (stack + 280 + 8) := hpre.stk.wMap
  have wN : NoWrap (W m) (stack + 280 + 8) := hpre.stk.wNw
  obtain ⟨zM, zN⟩ := part_ok wM wN (Kept.refl _) (b := Memcpy.zone d) (n := 48) (by omega_only [hz, hW, h0])
    (by omega_only [hz, hW, h0, w0])
  have hpos : 0 < nOf m := by omega
  have nW := hpre.nW hn
  have nN := hpre.nN
  unfold Apart at nW
  unfold NoWrap at nN
  have al := hpre.al
  refine ⟨?_, ?_, ?_, ?_, ?_, zM.of_kept hk, zN, ?_, ?_, ?_, hdf.trans hpre.stk.df⟩ <;>
    try simp only [Memcpy.dst, Memcpy.src, hlen, hdi, hsi]
  · exact hF.2.2.1
  · exact hF.1
  · exact hpre.nM.of_kept hk
  · exact hpre.nN
  · exact fresh_apart hF hpos hpre.nM hpos
  · exact fresh_apart hF hpos zM (by decide)
  · unfold Apart; omega_only [hz, hW, h0, w0, nW]
  · rw [hsp, hB]; omega_only [h0, al]

variable [XHostV]

/-- **`name.to_string()`**: from the call of `__rust_alloc`, its block and the copy, to directive 64. -/
theorem copyStep {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData} (hpre : Pre m) {env : Env}
    {st : MachineState} (hpc : Stop.Ok env k st (.call raL 51)) (hc : C m st.data) :
    Eventually (stepX) (fun st' => st'.pc = Host.addrOf (k + 64) ∧ ∃ q, Z m q st'.data) st := by
  obtain ⟨hB, hW, h0, w0, wG, b0, -, -, -⟩ := geo hpre
  have hR := rstk hpre
  have hn := hc.n0
  have n63 := hpre.n63
  have hdiN : (reg st.data .rdi).toNat = nOf m := by rw [hc.rdi]; rfl
  have hal : RustAlloc.alignOf st.data = 2 ^ (RustAlloc.alignOf st.data).log2 := by
    unfold RustAlloc.alignOf
    rw [hc.rsi]
    rfl
  refine call_leaf hpc hra (rustAllocPre hR hc.rsp hc.cf.kept hc.cf.df hal) fun st1 hpc1 hsp1 hq1 => ?_
  obtain ⟨hq0, hF, -, hadd, hfm, hfd, hsv⟩ := afterRustAlloc hR hc.rsp hc.cf.kept hc.fr hq1
  rw [hdiN] at hF hadd hfm hfd
  have hWR : (WR 64 m).toNat = (rspOf m).toNat - (stack + 96) := hR.nat.1
  have hpos : 0 < nOf m := by omega
  have cf1 : CallFrame m (B m) (ws m) st1.data := by
    refine hc.cf.call hsv hfd (ws_out hpre (X := fun a => InRange (reg st1.data .rax) (nOf m) a ∨
      InRange base size a ∨ InRange (WR 64 m) (stack + 32) a) fun a h1 h2 => ?_)
    rintro (h | h | h)
    · exact notFresh hF (frame_get hpre (by omega) h2) h
    · rw [inRange_iff b0] at h
      omega_only [h, h1, h2, hB, hW, h0, w0, wG]
    · rw [inRange_iff (by omega_only [hWR, h0])] at h
      omega_only [h, h1, h2, hB, hWR, h0]
  have hBm1 : Mapped st1.data.dmem (B m) 72 := (frame_ok hpre).1.of_kept cf1.kept
  have hBn := (frame_ok hpre).2
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hrsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := by rw [hsp1, hc.rsp]
  let E1 := Env.ofMachine st1.data [(B m, 72)] (fun _ => 0) (Host.addrOf (k + 58)).toBitVec
  have hwf1 : E1.WF := by env_with [⟨hBm1, hBn⟩] [hBn']
  have hm1 : Match E1 SN st1.data := by match_with using [SN] [hrsp1] []
  ok_split wR_ok with r1di r1si r1dx r1sp r1ra r18 r1ww r1k r1rg
  have hcs1 : ∀ r, calleeSaved r = true → reg st1.data r = reg st.data r := hsv.1
  refine walk_then hp wR hwf1 (by walk_ret) hpc1 hm1 ⟨fun st' ⟨_, hc', _⟩ => ?_, fun st2 ⟨hm2, _, hpc2⟩ => ?_,
    trivial⟩
  · exfalso
    have h := hc'.1
    simp only [SBool.eval, Sym.eval, andZ, CmpOp.apply, low_W64, beq_iff_eq] at h
    exact hq0 h
  have hk2 : Kept st1.data.dmem st2.data.dmem := hm2.kept hwf1
  have cf2 : CallFrame m (B m) (ws m) st2.data := cf1.walk hm2 hwf1 r1ww (r := 0) rfl rfl
    fun q hq hne => by simp only [List.mem_singleton] at hq; subst hq; exact absurd rfl hne
  have hF2 : Fresh m.dmem st2.data.dmem (reg st1.data .rax) (nOf m) :=
    ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk2, hF.2.2.2⟩
  have hsp2 : rspOf st2.data = B m := (reg_of hm2 r1sp).trans (ptr0 rfl)
  have hdi2 : reg st2.data .rdi = reg st1.data .rax := reg_of hm2 r1di
  have hsi2 : reg st2.data .rsi = nmOf m := (reg_of hm2 r1si).trans ((hcs1 .r15 rfl).trans hc.r15)
  have hdx2 : reg st2.data .rdx = reg m .rdx := (reg_of hm2 r1dx).trans ((hcs1 .r14 rfl).trans hc.r14)
  have hslot2 : word st2.data.dmem (B m + BitVec.ofNat 64 8) = reg st1.data .rax :=
    (hm2.word hwf1 (r := 0) (sz := 72) (by rw [r1rg]; rfl) rfl (by decide)).trans (by rw [r18]; rfl)
  refine call_leaf hpc2 hmc (cpyPre hpre hn hF2 cf2.kept hdi2 hsi2 hdx2 hsp2 cf2.df) fun st3 hpc3 hsp3 hq3 => ?_
  obtain ⟨hby, -, hf3, hsv3⟩ := hq3
  have hlen2 : Memcpy.len st2.data = nOf m := by unfold Memcpy.len nOf; rw [hdx2]
  simp only [Memcpy.dst, Memcpy.src, hlen2, hdi2, hsi2] at hby hf3
  have hz : (Memcpy.zone st2.data).toNat = (B m).toNat - 40 := by
    unfold Memcpy.zone
    rw [hsp2, toNat_below (by omega_only [hB, h0])]
  have cf3 : CallFrame m (B m) (ws m) st3.data := by
    refine cf2.call hsv3 hf3 (ws_out hpre (X := fun a => InRange (reg st1.data .rax) (nOf m) a ∨
      InRange (Memcpy.zone st2.data) 40 a) fun a h1 h2 => ?_)
    rintro (h | h)
    · exact notFresh hF (frame_get hpre (by omega) h2) h
    · rw [inRange_iff (by omega_only [hz, hB, h0])] at h
      omega_only [h, h1, hz, hB, h0]
  have hslot3 : word st3.data.dmem (B m + BitVec.ofNat 64 8) = reg st1.data .rax := by
    rw [hf3.word fun j hj => ?_, hslot2]
    have e : (B m + BitVec.ofNat 64 8 + BitVec.ofNat 64 j).toNat = (B m).toNat + (8 + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    rintro (h | h)
    · exact notFresh hF (frame_get hpre (by omega) (by omega)) h
    · rw [inRange_iff (by omega_only [hz, hB, h0]), e] at h
      omega_only [h, hz, hB, h0]
  have hBm3 : Mapped st3.data.dmem (B m) 72 := (frame_ok hpre).1.of_kept cf3.kept
  have hrsp3 : rspOf st3.data = B m + BitVec.ofNat 64 8 := by rw [hsp3, hsp2]
  let E3 := Env.ofMachine st3.data [(B m, 72)] (fun _ => 0) 0
  have hwf3 : E3.WF := by env_with [⟨hBm3, hBn⟩] [hBn']
  have hm3 : Match E3 SN st3.data := by match_with using [SN] [hrsp3] []
  ok_split wM_ok with m15 msp mk mmem
  have hcs3 : ∀ r, calleeSaved r = true → reg st3.data r = reg st2.data r := hsv3.1
  have kR : ∀ r, calleeSaved r = true → r ∈ (Reg64.r15 :: pk) → reg st3.data r = reg st.data r := fun r hr hm => by
    rw [hcs3 r hr]
    exact (reg_all hm2 r1k hm).trans (hcs1 r hr)
  have hFm : ∀ i < nOf m, ¬(InRange (reg st1.data .rax) (nOf m) (nmOf m + BitVec.ofNat 64 i) ∨
      InRange base size (nmOf m + BitVec.ofNat 64 i) ∨ InRange (WR 64 m) (stack + 32 + 64)
        (nmOf m + BitVec.ofNat 64 i)) := fun i hi => by
    have nW := hpre.nW hn
    have nG := hpre.nG hn
    have nN := hpre.nN
    unfold Apart at nW nG
    unfold NoWrap at nN
    have e : (nmOf m + BitVec.ofNat 64 i).toNat = (nmOf m).toNat + i := toNat_add_ofNat _ _ (by omega)
    rintro (h | h | h)
    · exact notFresh hF (hpre.nM i hi) h
    · rw [inRange_iff b0, e] at h
      omega_only [h, nG, hi]
    · rw [inRange_iff (by omega_only [hWR, h0]), e] at h
      omega_only [h, nW, hWR, hW, h0, hi]
  have hf12 : SameOutside st1.data.dmem st2.data.dmem (InRange (B m) 16) := by
    have h := hm2.sameOutside_range hwf1 r1ww (r := 0) (sz := 72) (lo := 0) (hi := 16) rfl (hBn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hnm2 : bytesOf st2.data.dmem (nmOf m) (nOf m) = bytesOf m.dmem (nmOf m) (nOf m) := by
    rw [hf12.bytesOf fun i hi h => ?_, hfm.bytesOf hFm]
    have nW := hpre.nW hn
    have nN := hpre.nN
    unfold Apart at nW
    unfold NoWrap at nN
    rw [inRange_iff (by omega_only [hB, h0, w0]), toNat_add_ofNat _ _ (by omega)] at h
    omega_only [h, nW, hB, hW, h0, hi]
  have hbO : ∀ i < size, ¬InRange (B m) 16 (base + BitVec.ofNat 64 i) := fun i hi h => by
    rw [inRange_iff (by omega_only [hB, h0, w0]), toNat_add_ofNat _ _ (by omega_only [b0, hi])] at h
    omega_only [h, wG, hB, hW, h0, hi]
  have hbQ : ∀ i < size, ¬(InRange (reg st1.data .rax) (nOf m) (base + BitVec.ofNat 64 i) ∨
      InRange (Memcpy.zone st2.data) 40 (base + BitVec.ofNat 64 i)) := fun i hi => by
    have qG := hF.2.2.2
    have qN := hF.1
    unfold Apart at qG
    unfold NoWrap at qN
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [b0, hi])
    rintro (h | h)
    · rw [inRange_iff qN, e] at h
      omega_only [h, qG, hi]
    · rw [inRange_iff (by omega_only [hz, hB, h0]), e] at h
      omega_only [h, hz, wG, hB, hW, h0, hi]
  refine walk_then hp wM hwf3 (by walk_ret) hpc3 hm3
    ⟨fun st4 ⟨hm4, _, hpc4⟩ => .done _ ⟨hpc4, reg st1.data .rax, ?_⟩, trivial⟩
  have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq hwf3 mmem
  have hl : ∀ a, live st4.data.dmem a = live st1.data.dmem a := fun a => by
    rw [hd4, MallocKit.live_eq hf3 hbQ a, MallocKit.live_eq hf12 hbO a]
  have k4 : ∀ r ∈ pk, reg st4.data r = reg st3.data r := fun r hr => reg_all hm4 mk hr
  refine ⟨(reg_of hm4 msp).trans (eval_ptr rfl 8), (k4 .rbx (by simp [pk])).trans ((kR .rbx rfl (by simp [pk])).trans
    hc.rbx), ?_, (k4 .r14 (by simp [pk])).trans ((kR .r14 rfl (by simp [pk])).trans hc.r14),
    (k4 .r13 (by simp [pk])).trans ((kR .r13 rfl (by simp [pk])).trans hc.r13),
    (k4 .rbp (by simp [pk])).trans ((kR .rbp rfl (by simp [pk])).trans hc.rbp),
    (k4 .r12 (by simp [pk])).trans ((kR .r12 rfl (by simp [pk])).trans hc.r12), by rw [hd4]; exact hslot3,
    by rw [hd4]; exact cf3.words, hm4.df.trans cf3.df, by rw [hd4]; exact cf3.kept, fun h => absurd h hn,
    fun _ => ⟨⟨hF.1, hF.2.1, by rw [hd4]; exact hF.2.2.1.of_kept (hk2.trans hsv3.2.1), hF.2.2.2⟩,
      ⟨by rw [hl]; exact hadd.1, fun a ha => (hl a).trans (hadd.2 a ha), hadd.3⟩, by rw [hd4, hby, hnm2]⟩, ?_, hc.none,
    fun _ => hq0⟩
  · refine (reg_of hm4 m15).trans ?_
    show reg st3.data .r14 = capW m
    rw [kR .r14 rfl (by simp [pk]), hc.r14]
    simp only [capW, hn, ↓reduceIte]
  · rw [hd4]
    refine ((hfm.trans hf12).trans hf3).mono fun a h => ?_
    rcases h with ((h | h | h) | h) | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr ?_)
      rw [inRange_iff (by omega_only [hWR, h0])] at h
      rw [inRange_iff (by omega_only [w0])]
      omega_only [h, hWR, hW, h0]
    · exact .inr (.inr (B_in hpre (h.mono (by decide))))
    · exact .inl h
    · refine .inr (.inr ?_)
      rw [inRange_iff (by omega_only [hz, hB, h0])] at h
      rw [inRange_iff (by omega_only [w0])]
      omega_only [h, hz, hB, hW, h0]

end

end X86.Pilot.STStream
