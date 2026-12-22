module

public import NativeRustcVmX64.Whir.EachRowOfNextLevel.Start
public import Elf.X64.Got

/-! Loader call, initialization, closure load, and the common epilogue. -/

namespace NativeRustcVmX64.Whir.EachRowOfNextLevel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVmX64.Vm.EachRowOfNextLevel
open NativeRustcVmX64.Bus.Gkr (at_pc)

set_option linter.concreteInstances false

public section

variable [Host] {a : NativeRustcVm.Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData} {k : Nat}

theorem exit_worker (hp : Placed code k) (c : Ctx a q rows m0) {d : MachineData}
    (fr : FR m0 8 d) (hal : OkAl d (remaining rows m0 0 (0, 1)).isSome)
    (hok : ∀ acc, remaining rows m0 0 (0, 1) = some acc → Acc m0 d acc) :
    Eventually (step1 Host.exe) (Done rows m0) ⟨d, Host.addrOf (k + b12Offset)⟩ := by
  have wf := read_frame c fr 0
  refine exec_then (infix_of b12_in_code (by simp [b12]) hp) exit_b12 wf nofun
    (match_body fr 0) fun st hm pc ↦ ?_
  obtain ⟨epi, hmem, ax⟩ := ok_b12
  have hm' : st.data.dmem = d.dmem := hm.dmem_eq wf hmem
  have hret : ∀ j < 8, ¬outs m0 (rspOf m0 + BitVec.ofNat 64 j) := by
    intro j hj
    have he : loc m0 (F + j) = rspOf m0 + BitVec.ofNat 64 j := NativeRustcVmX64.Field.frame_add F j
    rw [← he]
    exact frameNotOut c (by change 2224 + j < 2240; omega)
  obtain ⟨hpc, hrsp, hsv, hsame⟩ := fr.exit c.geo wf hm pc (by simp [hmem]) (by native_decide)
    (by intro r hr; cases r <;> simp_all [calleeSaved, slots]) (by native_decide) hret
  refine .done _ ⟨hpc, hrsp, ?_, ?_, ?_, hsv⟩
  · rw [← remaining_tag (rows := rows) (m0 := m0)]
    unfold OkAl boolRet at hal ⊢
    rw [show reg st.data .rax = reg d .rax from rv hm ax]
    exact hal
  · intro words hw
    have hrun := remaining_start (rows := rows) (m0 := m0)
    rw [hw] at hrun
    rw [hm']
    exact (hok _ hrun).batch
  · intro p hp
    exact hsame p fun hq ↦ hp (hq.elim Or.inr fun hq ↦ .inl (hq.elim
      (fun h ↦ ⟨⟨bat m0, 24⟩, by simp, h⟩) (fun h ↦ ⟨⟨pow m0, 24⟩, by simp, h⟩)))

theorem pass_worker (hp : Placed code k) (c : Ctx a q rows m0) {d : MachineData}
    (fr : FR m0 8 d) {acc : EW × EW} (h : remaining rows m0 0 (0, 1) = some acc)
    (vals : Acc m0 d acc) :
    Eventually (step1 Host.exe) (Done rows m0) ⟨d, Host.addrOf (k + b10Offset)⟩ := by
  have wf := read_frame c fr 0
  refine exec_then (infix_of b10_in_code (by simp [b10]) hp) exit_b10 wf nofun
    (match_body fr 0) fun st hm pc ↦ ?_
  obtain ⟨_, mem, ax⟩ := ok_b10
  have hd : st.data.dmem = d.dmem := hm.dmem_eq wf mem
  have fr' := fr.ofBlock wf hm mem (by decide : (after b10 bodyS).reg .rsp = some (.ptr 0 8))
  refine at_pc (pc.trans (hp.label label_6_at)) (exit_worker hp c fr' ?_ fun x hx ↦ ?_)
  · rw [h]
    unfold OkAl boolRet
    rw [show reg st.data .rax = BinOp.apply .merge .W8 (reg d .rax) 1#64 from rv hm ax]
    exact merge_one_mod _
  · rw [h] at hx
    cases hx
    exact ⟨by rw [hd]; exact vals.batch, by rw [hd]; exact vals.power⟩

theorem fail_worker (hp : Placed code k) (c : Ctx a q rows m0) {d : MachineData}
    (fr : FR m0 8 d) (h : remaining rows m0 0 (0, 1) = none) :
    Eventually (step1 Host.exe) (Done rows m0) ⟨d, Host.addrOf (k + b11Offset)⟩ := by
  have wf := read_frame c fr 0
  refine exec_then (infix_of b11_in_code (by simp [b11]) hp) exit_b11 wf nofun
    (match_body fr 0) fun st hm pc ↦ ?_
  obtain ⟨_, mem, ax⟩ := ok_b11
  have fr' := fr.ofBlock wf hm mem (by decide : (after b11 bodyS).reg .rsp = some (.ptr 0 8))
  refine at_pc (pc.trans (by rw [Nat.add_assoc, b11_next])) (exit_worker hp c fr' ?_ ?_)
  · rw [h]
    unfold OkAl boolRet
    rw [show reg st.data .rax = 0#64 from rv hm ax]
    rfl
  · intro x hx
    rw [h] at hx
    cases hx

private theorem gotEntry (c : Ctx a q rows m0) (ret : BitVec 64) :
    (envAt m0 m0 [(gotAddr "memset", 8)] ret).WF ∧
      Match (envAt m0 m0 [(gotAddr "memset", 8)] ret) entryS m0 := by
  have hg := c.pre.2.2.2.2.2.2.2.2
  have hl : ("memset" : Label) ∈ (["memcpy", "memset"] : List Label) := by simp
  have ha := (hg.1 _ hl).2.2.1
  have ha8 := (hg.1 _ hl).2.2.2 (rspOf m0 + 8#64, 8) (by simp [eachRowInputs])
  have hap : Apart (fb m0) frameBytes (gotAddr "memset") 8 := by
    have htop := c.geo.top
    have hle := c.geo.le
    have hsp := c.geo.sp
    unfold Apart at ha ha8 ⊢
    change (gotAddr "memset").toNat + 8 ≤ (rspOf m0 + 8#64).toNat ∨
      (rspOf m0 + 8#64).toNat + 8 ≤ (gotAddr "memset").toNat at ha8
    change (gotAddr "memset").toNat + 8 ≤ (stackBelow m0 N).toNat ∨
      (stackBelow m0 N).toNat + (N + 8) ≤ (gotAddr "memset").toNat at ha
    rw [c.geo.baseN] at ha
    rw [toNat_add_ofNat _ _ (by omega)] at ha8
    rw [c.geo.base]
    change _ + (F + 16) ≤ _ ∨ _ ≤ _
    omega
  refine ⟨EachRow.envE_wf c.geo le_rfl (fun _ h ↦ h)
    (fun p hp ↦ by simp only [List.mem_singleton] at hp; subst p; exact ⟨hg.mapped hl, (hg.1 _ hl).2.1⟩)
    (List.pairwise_pair.mpr hap), ?_⟩
  have hm : Match (envAt m0 m0 [(gotAddr "memset", 8)] ret)
      (init [frameBytes, 8] [(.rsp, .ptr 0 F)] [] [] [(.gotSlot "memset", 1, 0)]) m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨by change rspOf m0 = fb m0 + BitVec.ofInt 64 (F : Int)
          rw [show (F : Int) = ((F + 0 : Nat) : Int) from rfl, NativeRustcVmX64.Field.frame_rsp]
          simp, trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
  apply hm.withKnownBytes
  intro i hi
  simpa [Env.base, Sym.eval] using hg.byte hl hi

private theorem prologue (c : Ctx a q rows m0) {d : MachineData} {ret : BitVec 64}
    (wf : (envAt m0 m0 [(gotAddr "memset", 8)] ret).WF)
    (hm : Match (envAt m0 m0 [(gotAddr "memset", 8)] ret) (after b0 entryS) d) :
    FR m0 0 d ∧ SameOutside m0.dmem d.dmem (InRange (stackBelow m0 N) N) := by
  obtain ⟨_, hw, -⟩ := ok_b0
  have hs : SameOutside m0.dmem d.dmem (InRange (stackBelow m0 N) N) := fun p hp ↦
    hm.get?_mem0 wf fun ⟨w, hw', b, sz, hb, h1, h2⟩ ↦ hp (by
      obtain ⟨iv, hi, hr, _, hhi⟩ := hw w hw'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      have wb : w.off + w.n ≤ F := by
        rcases hi with rfl | rfl | rfl
        · exact Nat.le_trans (show w.off + w.n ≤ 8 from hhi) (by native_decide)
        · exact Nat.le_trans (show w.off + w.n ≤ 96 from hhi) (by native_decide)
        · exact hhi
      have hr0 : w.r = 0 := by rcases hi with rfl | rfl | rfl <;> exact hr
      rw [hr0] at hb
      change some (fb m0, frameBytes) = some (b, sz) at hb
      cases hb
      rw [c.geo.stack_iff]
      rw [c.geo.base] at h1 h2
      have := c.geo.sp
      have := c.geo.le
      omega)
  have wr : ∀ p ∈ slots, ∀ i < 8,
      findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i) := by native_decide
  exact ⟨⟨(rv hm (by decide : (after b0 entryS).reg .rsp = some (.ptr 0 0))).trans (EachRow.eval_ptr0 0),
    fun p hp ↦ hm.bytesAt_write (r := 0) rfl (by have := (slot_bounds p hp).2; omega) (wr p hp),
    (fun p hp ↦ hs p (fun h ↦ hp (.inl h))), hm.kept wf⟩, hs⟩

private theorem inlineInit (hp : Placed code k) (c : Ctx a q rows m0) {d : MachineData}
    (fr : FR m0 8 d) (ls : Locals m0 d) (r15 : reg d .r15 = reg m0 .rdx) (vals : Acc m0 d (0, 1))
    (cont : ∀ d', FR m0 8 d' → Locals m0 d' → reg d' .r15 = reg m0 .rdx → 0 < count m0 → Acc m0 d' (0, 1) →
      Eventually (step1 Host.exe) (Done rows m0) ⟨d', Host.addrOf (k + b2Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows m0) ⟨d, Host.addrOf (k + b1Offset)⟩ := by
  have wf := read_frame c fr 0
  refine exec_then (infix_of b1_in_code (by simp [b1]) hp) exit_b1 wf nofun
    (match_body fr 0) fun st hm pc ↦ ?_
  obtain ⟨mid, ws, keep, ax⟩ := ok_b1
  obtain ⟨fr', hs⟩ := stepLocal c fr wf hm mid (lo := 96) (hi := 1632) (by native_decide) (by native_decide)
    (fun w hmem ↦ by obtain ⟨i, hi, hh⟩ := ws w hmem; exact ⟨i, by simp_all, hh⟩)
  have test : emptyC.eval (envAt m0 d []) = decide (count m0 = 0) := by
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg d .r15) (reg d .r15)) 0#64 = _
    rw [r15]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    have eq : (reg m0 .rdx = 0#64) ↔ count m0 = 0 := by rw [← BitVec.toNat_inj]; rfl
    by_cases h : count m0 = 0
    · simp [eq.mpr h, h]
    · simp [show reg m0 .rdx ≠ 0#64 from fun he ↦ h (eq.mp he), h]
  simp only [PcOk, test] at pc
  by_cases hn : count m0 = 0
  · simp only [hn, decide_true, ↓reduceIte] at pc
    have hrun := remaining_end (rows := rows) (m0 := m0) 0 (by rw [qs_size, hn]) (0, 1)
    refine at_pc (pc.trans (hp.label label_6_at)) (exit_worker hp c fr' ?_ fun x hx ↦ ?_)
    · rw [hrun]
      unfold OkAl boolRet
      rw [show reg st.data .rax = BinOp.apply .merge .W8 (reg d .rax) 1#64 from rv hm ax]
      exact merge_one_mod _
    · rw [hrun] at hx
      cases hx
      exact keep_acc c (by native_decide) (by native_decide) hs vals
  · simp only [decide_eq_false hn, Bool.false_eq_true, ↓reduceIte] at pc
    exact at_pc (pc.trans (by rw [Nat.add_assoc, b1_next]))
      (cont _ fr' (keepLocals (keep_before c (by native_decide) (by native_decide) (by native_decide) hs) ls)
        ((keep_reg hm keep (by simp)).trans r15) (by omega) (keep_acc c (by native_decide) (by native_decide) hs vals))

/-- The prologue's `memset`, next the inline lane initialization and the zero-query branch. -/
theorem enter (hp : Placed code k) (c : Ctx a q rows m0)
    (hset : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (cont : ∀ d, FR m0 8 d → Locals m0 d → reg d .r15 = reg m0 .rdx → 0 < count m0 → Acc m0 d (0, 1) →
      Eventually (step1 Host.exe) (Done rows m0) ⟨d, Host.addrOf (k + b2Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows m0) ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  let ret := (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  obtain ⟨wf, hm0⟩ := gotEntry c ret
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 wf (fun _ _ ↦ rfl) hm0
    fun st hm pc ↦ ?_
  obtain ⟨fr, hs0⟩ := prologue c wf hm
  obtain ⟨_, _, r15, di, _, dx, w56, w64, w72, w80, w88⟩ := ok_b0
  have wr {o : Nat} {r : Reg64} (h : o + 8 ≤ frameBytes)
      (hw : WordW 0 o (.reg r) (after b0 entryS)) :
      NativeRustcVm.WordAt st.data.dmem (loc m0 o) (UInt64.ofBitVec (reg m0 r)) :=
    wordAt_write hm (r := 0) (o := o) (b := fb m0) (sz := frameBytes) (v := .reg r) rfl h hw
  have locs : Locals m0 st.data :=
    ⟨wr (o := 56) (by native_decide) w56, wr (o := 64) (by native_decide) w64, wr (o := 72) (by native_decide) w72,
      wr (o := 80) (by native_decide) w80, wr (o := 88) (by native_decide) w88⟩
  have di' := (rv hm di).trans (EachRow.eval_ptr0 1664)
  have dx' : reg st.data .rdx = 512#64 := rv hm dx
  have pre : MemsetPre st.data := by
    unfold MemsetPre
    rw [di', dx']
    have hin := fr.whirIn_frame c.geo (o := 1664) (c := 512) (N' := 0) (by native_decide) (by native_decide) (by native_decide)
    exact ⟨fr.stackOk c.geo (by native_decide), hin.1.1, hin.1.2, by simpa [OffStack, stackBelow] using hin.2⟩
  refine call_then pc hset pre fun st' pc' sp' post ↦ ?_
  have hch := post.2.2.1
  rw [di', dx'] at hch
  obtain ⟨fr', hs⟩ := stepCall c (lo := 1664) (hi := 2176) (s := 0) (by native_decide) (by native_decide)
    fr (by native_decide) sp' post.2.2.2 (fun p hp ↦ hch p fun h ↦ hp (.inl h))
  have l' := keepLocals (fun ho hh hb ↦
    keep_before c (s := 56) (by native_decide) (by native_decide) (by native_decide) hs ho (by omega) hb) locs
  have r15' : reg st'.data .r15 = reg m0 .rdx := (post.2.2.2.1 _ rfl).trans (rv hm r15)
  have init : Acc m0 m0 (0, 1) := ⟨c.pre.2.2.2.2.1, c.pre.2.2.2.2.2.1⟩
  have init' := keep_acc c (lo := 8) (hi := F) (by native_decide) (by native_decide)
    (fun p hp ↦ hs0 p (fun h ↦ hp (by
      rw [c.geo.stack_iff] at h
      rw [c.geo.hit_iff (by decide : 8 ≤ F) le_rfl]
      have := c.geo.sp
      have := c.geo.le
      omega))) init
  have vals := keep_acc c (by native_decide) (by native_decide) hs init'
  exact at_pc (pc'.trans (by rw [Nat.add_assoc, b0_next])) (inlineInit hp c fr' l' r15' vals cont)

end
end NativeRustcVmX64.Whir.EachRowOfNextLevel
