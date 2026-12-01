/-
  Rv64mc.Proof.MainB.S28B

  `main`'s part `S28B` from label 47 (`I47B`) with no abort: `MainT.s28b`'s run, `Input::digest` (5) of the public
  input by its no-abort contract (four words are left: the decoder at `.pub` would abort on fewer, `s28_pub4`), the
  stream's count, then its buffer by `try_allocate_in`'s no-abort contract, whose `Fits` the budget gives
  (`Tracks.owe_le`), then `I64B` with `M0` the memory at label 47 and the decoder in the stream's loop. The `halt` on no
  word left for the count is the decoder's abort, the `Err` branch to `handle_error` contradicts the tag `0`. Both
  calls go through sealed wrappers (`S28.DigP`, `S28.DigQ`, `S28.TaP`, `S28.TaQ`).

  ## Main results

  * `s28_pub4`, `s28_dig`, `s28_count`, `s28bB`, `s28B`
-/

import Rv64mc.Proof.MainB.S28A
import Rv64mc.Proof.MainT.S28B

namespace Rv64mc.Proof.MainB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode
open Rv64mc.Proof.Runtime.InputDigestT (ReaderB)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem sp Grow I47 X254 MBuf dig_ret ta_ret mbuf_of_taQ)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

namespace S28

/-- `Input::digest`'s no-abort precondition, sealed. -/
@[irreducible] def DigP (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Runtime.InputDigestB.DigestPreB env regs m

/-- `Input::digest`'s no-abort postcondition, sealed. -/
@[irreducible] def DigQ (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  Runtime.InputDigestB.PostW env regs m r' m'

theorem digW {p : Lprog (Op Reg) Reg} {j need : Nat} (h : DigW env p j need) :
    HoldsT env p j need (DigP env) (DigQ env) DigestOut := by
  unfold DigP DigQ; exact h

/-- What `main` reads of `Input::digest`'s post: the reader `ReaderB`, advanced by 32 bytes and four words, `NEXT`
    not raised. -/
theorem DigQ.parts {regs r' : Reg → Word} {m m' : MachineState} (h : DigQ env regs m r' m') :
    ReaderB env (regs .x11) m' ∧ m'.getMem (inputPtrAt (regs .x11)) = m.getMem (inputPtrAt (regs .x11)) + 32#64 ∧
      m'.getMem (inputLenAt (regs .x11)) = m.getMem (inputLenAt (regs .x11)) - 4#64 ∧
      (env.next m').toNat ≤ (env.next m).toNat := by
  unfold DigQ Runtime.InputDigestB.PostW InputDigestPostS at h
  exact ⟨h.1.1, h.1.2.2.2.1, h.1.2.2.2.2.1, by have := h.2; omega⟩

/-- The guest crate's `try_allocate_in`'s no-abort precondition, sealed. -/
@[irreducible] def TaP (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Runtime.TryAllocateInB.TryAllocRv64PreB env regs m

/-- The guest crate's `try_allocate_in`'s no-abort postcondition, sealed. -/
@[irreducible] def TaQ (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  ((TryAllocRv64Post env regs m r' m' ∧ Runtime.TryAllocateInT.OkBuf env (regs .x13).toNat regs m') ∧
      m'.getMem (taTagAt (regs .x10)) = 0#64) ∧
    (env.next m').toNat ≤ (env.next m).toNat + Runtime.TryAllocateInB.taBudgetRv64 regs m

theorem taW {p : Lprog (Op Reg) Reg} {j need : Nat} (h : TaW env p j need) :
    HoldsT env p j need (TaP env) (TaQ env) TryAllocOut := by
  unfold TaP TaQ; exact h

/-- What `main` reads of `try_allocate_in`'s post: `MainT`'s, the tag `0`, its heap use. -/
theorem TaQ.parts {regs r' : Reg → Word} {m m' : MachineState} (h : TaQ env regs m r' m') :
    MainT.TaQ env regs m r' m' ∧ m'.getMem (taTagAt (regs .x10)) = 0#64 ∧
      (env.next m').toNat ≤ (env.next m).toNat + (regs .x11).toNat * (regs .x13).toNat + 7 := by
  unfold TaQ at h
  unfold MainT.TaQ
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- `Input::digest`'s no-abort precondition at `main`'s call at label 50, four words left. -/
theorem digP_at {top : Word} {R : Reg → Word} {M : MachineState} (h2 : R .x2 = top + 18446744073709551200#64)
    (h10 : R .x10 = top + 18446744073709551352#64) (h11 : R .x11 = top + 18446744073709551272#64)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hend : env.heapEnd = 0x78000000#64) (hRB : ReaderB env (top + 18446744073709551272#64) M)
    (h4 : 4 ≤ (M.getMem (top + 18446744073709551280#64)).toNat) : DigP env R M := by
  have h := MainT.digP_at h2 h10 h11 hlim htop hal hend hRB
  unfold MainT.DigP at h
  have e2 : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
    simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl
  unfold DigP Runtime.InputDigestB.DigestPreB
  refine ⟨h, ?_⟩
  rw [h11, e2]
  exact h4

/-- The stream's `try_allocate_in` precondition at `main`'s call at label 60: `c` elements of 16 bytes, aligned to
    8, below `2^16`, fitting the heap. -/
theorem taP_at {top : Word} {R : Reg → Word} {M : MachineState} (h2 : R .x2 = top + 18446744073709551200#64)
    (h10 : R .x10 = top + 18446744073709551432#64) (h12 : R .x12 = 8#64) (h13 : R .x13 = 16#64)
    (h11 : (R .x11).toNat < 2 ^ 16) (hfit : (env.next M).toNat + (R .x11).toNat * 16 + 7 ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    TaP env R M := by
  have h := MainT.taP_at (M := M) h2 h10 h12 (by rw [h13]; decide) (by rw [h13]; decide) hlim htop hal
  unfold MainT.TaP at h
  unfold TaP Runtime.TryAllocateInB.TryAllocRv64PreB Fits Runtime.TryAllocateInB.taBudgetRv64
  refine ⟨h, ?_, ?_⟩ <;> simp only [h12, h13, BitVec.toNat_ofNat] <;> omega

end S28

/-- **Four words for the public input**: on an input that decodes, the decoder at `.pub` has at least four left. -/
theorem s28_pub4 {words : List Word} {bc : List LeanVM.Parameters.K} {pos : Nat} {ptr len : Word}
    (hD : DecodeAt words (.pub bc) pos ptr len) (hd : decodeInput words ≠ none) : 4 ≤ len.toNat := by
  rw [hD.len_toNat]
  by_contra h
  apply hd
  apply hD.abort
  have hl : (words.drop pos).length < 4 := by rw [List.length_drop]; omega
  generalize words.drop pos = r at hl ⊢
  match r, hl with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl
  | _ :: _ :: _ :: _ :: _, h => simp only [List.length_cons] at h; omega

/-- **The public input read**: four words, 32 bytes on. -/
theorem s28_dig {words : List Word} {bc : List LeanVM.Parameters.K} {pos : Nat} {ptr len : Word}
    (hD : DecodeAt words (.pub bc) pos ptr len) (h4 : 4 ≤ len.toNat) :
    ∃ pi, DecodeAt words (.streamCount bc pi) (pos + 4) (ptr + 32#64) (len - 4#64) := by
  have hl := hD.len_toNat
  have hle : pos + 4 ≤ words.length := by omega
  have hlen : (words.drop pos).length = words.length - pos := List.length_drop
  rcases hr : words.drop pos with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, r⟩⟩⟩⟩ <;> rw [hr] at hlen <;>
    simp only [List.length_nil, List.length_cons] at hlen
  all_goals try omega
  have er : words.drop (pos + 4) = r := by rw [← List.drop_drop, hr]; rfl
  exact ⟨_, hD.advance (k := 4) hle (by rw [hr, er]; rfl)⟩

/-- **The stream's count read**: the word at the reader, below `2^16`, its reservation paid by the words left. -/
theorem s28_count {words : List Word} {bc : List LeanVM.Parameters.K} {pi : LeanVM.Protocol.Digest} {p : Nat}
    {ptr len : Word} {M : MachineState} (hD : DecodeAt words (.streamCount bc pi) p ptr len)
    (hm : ∀ i (h : i < words.length), M.getMem (inputBase + BitVec.ofNat 64 (8 * i)) = words[i])
    (hd : decodeInput words ≠ none) (hw : words.length < maxInputWords) (hl : len ≠ 0#64) :
    DecodeAt words (.stream bc pi (M.getMem ptr).toNat []) (p + 1) (ptr + 8#64) (len - 1#64) ∧
      (M.getMem ptr).toNat < 2 ^ 16 ∧ 16 * (M.getMem ptr).toNat ≤ 24 * (words.length - (p + 1)) := by
  have hp : p < words.length := by
    have := hD.len_toNat
    have : len.toNat ≠ 0 := fun h => hl (BitVec.eq_of_toNat_eq (by simpa using h))
    omega
  have hc : M.getMem ptr = words[p] := by
    have := hD.getMem (k := 0) hm (by omega)
    simpa using this
  rw [hc]
  have D := hD.read_streamCount hp
  have ht := D.2.2.2.2
  have h1 := Tracks.stream_le ht hd
  have h2 := Tracks.owe_le ht hd
  simp only [owe, List.length_drop] at h1 h2
  exact ⟨D, count_lt (pos := p + 1) hw (by rw [List.length_drop]; omega), h2⟩

/-- The heap after the stream's reservation, paid by its count. -/
theorem s28_bud {a1 a2 L p c : Nat} (h1 : a1 + 64 * (L - (p + 4)) ≤ Tb + 0) (h2 : a2 ≤ a1 + c * 16 + 7)
    (hp : p + 5 ≤ L) : a2 + 64 * (L - (p + 4 + 1)) ≤ Tb + 16 * c := by
  omega

/-- The stream's reservation fits below the heap's end. -/
theorem s28_fit {a1 L p c : Nat} (h1 : a1 + 64 * (L - (p + 4)) ≤ Tb + 0) (hc : c < 2 ^ 16) :
    a1 + c * 16 + 7 ≤ 0x78000000 := by
  rw [Tb_val] at h1
  omega

/-- **`S28B` from label 47**: `Input::digest`, the stream's count, its buffer, then `I64B`; no abort. -/
theorem s28bB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD needA : Nat} (hnD : 416 + needD ≤ need) (hnA : 416 + needA ≤ need)
    (hdig : DigW env p L.digest.idx needD) (hta : TaW env p L.tryAllocateInInVerifierRv64.idx needA)
    (words : List Word) : MPartB env words p i need 94 (I47B words) [(128, I64B words)] := by
  intro Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have g64 : Goes env p i Q ret top rest regs m 128 (I64B words) := houts (128, I64B words) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hdig' := S28.digW hdig
  have hta' := S28.taW hta
  obtain ⟨hpre, hwl, hd, hend⟩ := hC
  obtain ⟨⟨hR, hM, hRB, hBc, hnx⟩, hbw, bc, pos, hD, hbud⟩ := hI
  have hR' : R .x2 = top + 18446744073709551200#64 := hR
  clear hR houts hdig hta
  have hlay := env.layout
  have htop := hW.top_le
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hW' : Windows env (top + 18446744073709551200#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  have h4 := s28_pub4 hD hd
  rv_introT hR'
  rv_symT hp stop [102] with [hL, hlim] using [hdig']
  · exact S28.digP_at rfl rfl rfl hlim htop hal hend hRB h4
  obtain ⟨hM1, hG1, rd1, hnx1⟩ := dig_ret hM hlim htop hal hret1_14 hret1_15 hret1_17 rfl rfl (Grow.refl M)
  obtain ⟨hRB1, hq1, hl1, hn1⟩ := S28.DigQ.parts hret1_16
  have e1 : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by simp [inputPtrAt]
  have e2 : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
    simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl
  change ReaderB env (top + 18446744073709551272#64) m1 at hRB1
  change m1.getMem (inputPtrAt (top + 18446744073709551272#64)) =
    M.getMem (inputPtrAt (top + 18446744073709551272#64)) + 32#64 at hq1
  change m1.getMem (inputLenAt (top + 18446744073709551272#64)) =
    M.getMem (inputLenAt (top + 18446744073709551272#64)) - 4#64 at hl1
  rw [e1] at hq1
  rw [e2] at hl1
  obtain ⟨pi, hD1⟩ := s28_dig hD h4
  rw [← hq1, ← hl1] at hD1
  have hbud1 : (env.next m1).toNat + 64 * (words.length - (pos + 4)) ≤ Tb + 0 := by
    have := hD.2.2.1; have := hD1.2.2.1; have : owe (.pub bc) = 0 := rfl; omega
  have hkept1 := input_kept hpre hM1
  have hq := hRB1.2
  rw [e1] at hq
  obtain ⟨hq0, hq8, hql⟩ := hq
  have hst1 : env.Static m1 := hret1_15
  have hW1 : Windows env (top + 18446744073709551200#64) m1 := (hW.after hM1.2.1 hM1.1.1).callee (by omega)
  clear hret1_14 hret1_16 hW' hst hdig' hq1 hl1 hD hbud
  rv_symT hp stop [128, 554, 558] with [hL, hlim] using [hta']
  · exact absurd (hD1.abort (by rw [hD1.len_eq_zero.1 hc]; rfl)) hd
  · obtain ⟨-, hc16, -⟩ := s28_count hD1 hkept1 hd hwl hc
    have hE : env.heapEnd.toNat = 0x78000000 := by rw [hend]; rfl
    exact S28.taP_at rfl rfl rfl rfl hc16 (by rw [hE]; exact s28_fit hbud1 hc16) hlim htop hal
  · exact absurd (S28.TaQ.parts hret1_16).2.1 hc
  obtain ⟨hD2, -, -⟩ := s28_count hD1 hkept1 hd hwl hc_1
  obtain ⟨hTQ, -, hnb⟩ := S28.TaQ.parts hret1_16
  obtain ⟨hM2, hG2, rd2, -⟩ := ta_ret hM1 hlim htop hret1_14 hret1_15 hret1_17 rfl hG1
  have e272 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e288 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have k272 := rd2 (top + 18446744073709551272#64) (by omega) (.inl (by omega))
  have k280 := rd2 (top + 18446744073709551280#64) (by omega) (.inl (by omega))
  have e448 : top + 18446744073709551432#64 + 16#64 = top + 18446744073709551448#64 := by
    rw [BitVec.add_assoc]; rfl
  have hB := mbuf_of_taQ (M0 := M) (a := top + 18446744073709551432#64) (s := 16) hTQ rfl rfl hc hG1.1
  rw [e448] at hB
  have hp5 := hD2.2.2.1
  refine g64 _ _ ⟨M, ⟨⟨rfl, hM2, hRB1.of_eq (by rw [e1]; exact k272) (by rw [e2]; exact k280), hBc, hG2,
    fun b h1 h2 => ?_, hnx⟩, k272.symm, k280.symm, hc_1, hB⟩, hbw, bc, pi, pos + 4 + 1, hD2,
    s28_bud hbud1 hnb hp5⟩
  rw [rd2 b (by omega) (.inl (by omega)), rd1 b (by omega) (.inr (.inl ⟨by omega, by omega⟩))]

/-- **`S28B`**: from `I28B`, `Bytecode::new`'s error returns `1`; otherwise the bytecode moved, `Input::digest`, the
    stream's buffer, then `I64B`; no abort. -/
theorem s28B (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD needA : Nat} (hnD : 416 + needD ≤ need) (hnA : 416 + needA ≤ need)
    (hdig : DigW env p L.digest.idx needD) (hta : TaW env p L.tryAllocateInInVerifierRv64.idx needA)
    (words : List Word) : S28B env words p i need := by
  intro Q ret top rest regs m hstk hal hW h2 hC houts
  refine s28aB p i L hp (by omega) words hstk hal hW h2 hC fun o ho => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · exact s28bB p i L hp hL hnD hnA hdig hta words hstk hal hW h2 hC fun o' ho' => by
      simp only [List.mem_singleton] at ho'
      subst ho'
      exact houts _ (by simp)
  · exact houts _ (by simp)

end Rv64mc.Proof.MainB

/-- info: 'Rv64mc.Proof.MainB.s28B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.s28B
