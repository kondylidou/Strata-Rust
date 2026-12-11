/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataRustFrontEnd.Names
import all StrataRustFrontEnd.Names
import Strata.Languages.Core.NameManglingProps

/-! # The names are collision-free

- `decL_escL`, `unescPathL_escPathL`: escaping a string, and a path, has a
  left inverse.
- `splitBy_joinBy`: tokens without `!` are read back from their join.
- `Word.ofWord?_word`, `Prelude.ofWord?_word`, `Gen.ofWord?_word`: the fixed
  words are pairwise distinct.
- `Ident.ofName_name`, `Local.ofName_name`, `Label.ofName_name`: every name
  reads back as what it names; so `Ident.name_inj`, `Local.name_inj` and
  `Label.name_inj`.
- `mangleTyArgs_eq_empty_iff`, `mangleTyArgs_inj'`: no nonempty list of
  types mangles to `""`, so `Core.NameMangling.mangleTyArgs` is injective on
  all lists; then `Ident.stubAt_inj`: a stub's name determines its callee,
  type-argument count, value sorts and result sort.
- `Ident.name_chars`, `Local.name_chars`, `Label.name_chars`: every
  character of a name is in `[A-Za-z0-9_$?.!]`, so a name has no `#`
  (which `MonomorphizeFunctions` rejects), no `@` (the SMT encoder's and the
  passive form's separator), and no space or `|`.
-/

namespace Strata.Verus.Names

public section

theorem hexVal_hexDigit : ∀ d, d < 16 → hexVal (hexDigit d) = d := by decide

theorem hexDigit_alnum : ∀ d, d < 16 → (hexDigit d).isAlphanum = true := by decide

theorem unhex6_hex6 (n : Nat) (h : n < 16777216) :
    unhex6 (hexDigit (n / 1048576 % 16)) (hexDigit (n / 65536 % 16)) (hexDigit (n / 4096 % 16))
      (hexDigit (n / 256 % 16)) (hexDigit (n / 16 % 16)) (hexDigit (n % 16)) = n := by
  simp only [unhex6]
  rw [hexVal_hexDigit _ (Nat.mod_lt _ (by decide)), hexVal_hexDigit _ (Nat.mod_lt _ (by decide)),
    hexVal_hexDigit _ (Nat.mod_lt _ (by decide)), hexVal_hexDigit _ (Nat.mod_lt _ (by decide)),
    hexVal_hexDigit _ (Nat.mod_lt _ (by decide)), hexVal_hexDigit _ (Nat.mod_lt _ (by decide))]
  omega

/-- A character standing for itself is neither `?` nor `$`. -/
private theorem plain_ne {c : Char} (h : (c.isAlphanum || c == '_') = true) : c ≠ '?' ∧ c ≠ '$' := by
  constructor <;> (intro he; subst he; simp at h <;> contradiction)

theorem unescL_plain {c : Char} (h1 : c ≠ '?') (h2 : c ≠ '$') (r : List Char) :
    unescL (c :: r) = c :: unescL r := by
  conv => lhs; rw [unescL.eq_def]
  split <;> simp_all

theorem toNat_lt (c : Char) : c.toNat < 16777216 := by
  have := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at this
  simp only [Char.toNat]; omega

theorem unescL_escChar (c : Char) (r : List Char) :
    unescL (escChar c ++ r) = c :: unescL r := by
  unfold escChar
  by_cases hp : (c.isAlphanum || c == '_') = true
  · simp only [hp, ↓reduceIte, List.singleton_append]
    exact unescL_plain (plain_ne hp).1 (plain_ne hp).2 r
  simp only [hp, Bool.false_eq_true, ↓reduceIte]
  by_cases h : c = '%'; · subst h; simp [unescL]
  simp only [beq_iff_eq, h, ↓reduceIte]
  by_cases h : c = '?'; · subst h; simp [unescL]
  simp only [h, ↓reduceIte]
  by_cases h : c = '$'; · subst h; simp [unescL]
  simp only [h, ↓reduceIte]
  by_cases h : c = '&'; · subst h; simp [unescL]
  simp only [h, ↓reduceIte]
  by_cases h : c = '~'; · subst h; simp [unescL]
  simp only [h, ↓reduceIte]
  by_cases h : c = '!'; · subst h; simp [unescL]
  simp only [h, ↓reduceIte]
  by_cases h : c = '@'; · subst h; simp [unescL]
  simp only [h, ↓reduceIte]
  by_cases h : c = '.'; · subst h; simp [unescL]
  simp only [h, ↓reduceIte]
  by_cases h : c = ':'; · subst h; simp [unescL]
  simp only [h, ↓reduceIte]
  by_cases h : c = '#'; · subst h; simp [unescL]
  simp only [h, ↓reduceIte]
  have hlt : c.toNat < 16777216 := toNat_lt c
  simp only [hex6, List.cons_append, List.nil_append, unescL, unhex6_hex6 _ hlt, Char.ofNat_toNat]

theorem unescL_escBody : ∀ s : List Char, unescL (escBody s) = s
  | [] => rfl
  | c :: r => by
    simp only [escBody, List.flatMap_cons]
    rw [unescL_escChar]
    exact congrArg _ (unescL_escBody r)

/-- No escaped character starts with `?p`. -/
theorem escChar_ne_qp (c : Char) (r t : List Char) : escChar c ++ r ≠ '?' :: 'p' :: t := by
  unfold escChar
  by_cases hp : (c.isAlphanum || c == '_') = true
  · simp only [hp, ↓reduceIte, List.singleton_append]
    intro h; injection h with h; exact (plain_ne hp).1 h
  simp only [hp, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals simp [hex6]

/-- Only `_` escapes to something starting with `_`. -/
theorem escChar_ne_us (c : Char) (hc : c ≠ '_') (r t : List Char) :
    escChar c ++ r ≠ '_' :: t := by
  unfold escChar
  by_cases hp : (c.isAlphanum || c == '_') = true
  · simp only [hp, ↓reduceIte, List.singleton_append]
    intro h; injection h with h; exact hc h
  simp only [hp, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals simp [hex6]

theorem escBody_ne_qp (l t : List Char) : escBody l ≠ '?' :: 'p' :: t := by
  cases l with
  | nil => simp [escBody]
  | cons c r => simp only [escBody, List.flatMap_cons]; exact escChar_ne_qp c _ t

/-- An escaped body never starts with the mark of a leading `%`. -/
theorem escBody_ne_mark (l t : List Char) : escBody l ≠ '_' :: '?' :: 'p' :: t := by
  cases l with
  | nil => simp [escBody]
  | cons c r =>
    simp only [escBody, List.flatMap_cons]
    by_cases hc : c = '_'
    · subst hc
      simp only [escChar, show ('_'.isAlphanum || '_' == '_') = true by decide, ↓reduceIte,
        List.singleton_append]
      intro h; injection h with _ h; exact escBody_ne_qp r t h
    · exact escChar_ne_us c hc _ _

theorem decL_of_ne {l : List Char} (h : ∀ t, l ≠ '_' :: '?' :: 'p' :: t) :
    decL l = unescL l := by
  conv => lhs; rw [decL.eq_def]
  split
  · rename_i r; exact absurd rfl (h r)
  · rfl

/-- **`decL` undoes `escL`.** -/
theorem decL_escL (s : List Char) : decL (escL s) = s := by
  match s with
  | [] => rfl
  | '%' :: r => simp [escL, decL, unescL_escBody]
  | c :: r =>
    by_cases h : c = '%'
    · subst h; simp [escL, decL, unescL_escBody]
    · simp only [escL]
      rw [decL_of_ne (escBody_ne_mark _), unescL_escBody]

/-- The characters an escape is made of. -/
def escOk (c : Char) : Bool := c.isAlphanum || c == '_' || c == '$' || c == '?'

theorem escChar_ok (c : Char) : (escChar c).all escOk = true := by
  unfold escChar
  split
  · rename_i hp; simp only [List.all_cons, List.all_nil, Bool.and_true, escOk]
    simp only [Bool.or_eq_true] at hp ⊢; exact Or.inl (Or.inl hp)
  repeat' split
  all_goals first
    | decide
    | (simp only [hex6, List.all_cons, List.all_nil, Bool.and_true, escOk,
        hexDigit_alnum _ (Nat.mod_lt _ (by decide : 0 < 16)), Bool.true_or]; decide)

theorem escBody_ok (s : List Char) : (escBody s).all escOk = true := by
  simp only [escBody, List.all_flatMap, List.all_eq_true]
  intro c _; simpa [List.all_eq_true] using escChar_ok c

theorem escL_ok (s : List Char) : (escL s).all escOk = true := by
  match s with
  | [] => decide
  | '%' :: r => simpa [escL, escOk] using escBody_ok r
  | c :: r =>
    by_cases h : c = '%'
    · subst h; simpa [escL, escOk] using escBody_ok r
    · simp only [escL]; exact escBody_ok _

theorem splitBy_of_not_mem (sep : Char) : ∀ (t : List Char), sep ∉ t → splitBy sep t = [t]
  | [], _ => rfl
  | c :: r, h => by
    simp only [List.mem_cons, not_or] at h
    simp [splitBy, Ne.symm h.1, splitBy_of_not_mem sep r h.2]

theorem splitBy_append (sep : Char) : ∀ (t x : List Char), sep ∉ t →
    splitBy sep (t ++ sep :: x) = t :: splitBy sep x
  | [], x, _ => by simp [splitBy]
  | c :: r, x, h => by
    simp only [List.mem_cons, not_or] at h
    simp [splitBy, Ne.symm h.1, splitBy_append sep r x h.2]

theorem splitBy_joinBy (sep : Char) : ∀ (ts : List (List Char)), ts ≠ [] →
    (∀ t ∈ ts, sep ∉ t) → splitBy sep (joinBy sep ts) = ts
  | [], h, _ => absurd rfl h
  | [t], _, h => by simp [joinBy, splitBy_of_not_mem sep t (h t (by simp))]
  | t :: u :: rest, _, h => by
    simp only [joinBy]
    rw [splitBy_append sep t _ (h t (by simp)),
      splitBy_joinBy sep (u :: rest) (by simp) (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem not_mem_joinBy (sep x : Char) (hx : x ≠ sep) : ∀ (ts : List (List Char)),
    (∀ t ∈ ts, x ∉ t) → x ∉ joinBy sep ts
  | [], _ => by simp [joinBy]
  | [t], h => by simpa [joinBy] using h t (by simp)
  | t :: u :: rest, h => by
    simp only [joinBy, List.mem_append, List.mem_cons, not_or]
    exact ⟨h t (by simp), hx, not_mem_joinBy sep x hx (u :: rest)
      (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

theorem consHead_ne_nil (c : Char) (l : List (List Char)) : consHead c l ≠ [] := by
  cases l <;> simp [consHead]

theorem splitPath_ne_nil (l : List Char) : splitPath l ≠ [] := by
  fun_induction splitPath l <;> simp [consHead_ne_nil]

theorem joinPath_consHead (c : Char) (l : List (List Char)) (h : l ≠ []) :
    joinPath (consHead c l) = c :: joinPath l := by
  match l, h with
  | [s], _ => rfl
  | s :: t :: r, _ => rfl

theorem joinPath_nil_cons (l : List (List Char)) (h : l ≠ []) :
    joinPath ([] :: l) = ':' :: ':' :: joinPath l := by
  match l, h with
  | [s], _ => rfl
  | s :: t :: r, _ => rfl

theorem joinPath_splitPath (l : List Char) : joinPath (splitPath l) = l := by
  fun_induction splitPath l with
  | case1 r ih => rw [joinPath_nil_cons _ (splitPath_ne_nil r), ih]
  | case2 c r _ ih => rw [joinPath_consHead _ _ (splitPath_ne_nil r), ih]
  | case3 => rfl

/-- A path: its `::`-segments, each escaped, joined by `.`. -/
theorem dot_not_mem_escL (s : List Char) : '.' ∉ escL s := by
  intro h
  have := List.all_eq_true.mp (escL_ok s) _ h
  revert this; decide

theorem unescPathL_escPathL (l : List Char) : unescPathL (escPathL l) = l := by
  unfold unescPathL escPathL
  rw [splitBy_joinBy]
  · rw [List.map_map]
    have : (decL ∘ escL) = id := funext decL_escL
    rw [this, List.map_id, joinPath_splitPath]
  · simpa using splitPath_ne_nil l
  · intro t ht; obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht; exact dot_not_mem_escL s


/-! ## Tokens -/

/-- The characters of a token: an escape's, and `.`. -/
@[expose] def tokOk (t : Tok) : Bool := t.all fun c => escOk c || c == '.'

theorem bang_not_mem_of_tokOk {t : Tok} (h : tokOk t = true) : '!' ∉ t := by
  intro hm
  have := List.all_eq_true.mp h _ hm
  revert this; decide

theorem mem_joinBy {sep c : Char} : ∀ {ts : List (List Char)}, c ∈ joinBy sep ts →
    c = sep ∨ ∃ t ∈ ts, c ∈ t
  | [], h => by simp [joinBy] at h
  | [t], h => Or.inr ⟨t, by simp, by simpa [joinBy] using h⟩
  | t :: u :: rest, h => by
    simp only [joinBy, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact Or.inr ⟨t, by simp, h⟩
    · exact Or.inl h
    · rcases mem_joinBy h with h | ⟨x, hx, hc⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hc⟩

theorem nameTok_ok (s : String) : tokOk (nameTok s) = true := by
  simp only [tokOk, nameTok, List.all_eq_true]
  intro c hc
  simp [List.all_eq_true.mp (escL_ok _) c hc]

theorem pathTok_ok (p : String) : tokOk (pathTok p) = true := by
  simp only [tokOk, pathTok, escPathL, List.all_eq_true]
  intro c hc
  rcases mem_joinBy hc with h | ⟨t, ht, hct⟩
  · subst h; decide
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
    simp [List.all_eq_true.mp (escL_ok _) c hct]

theorem natTok_ok (n : Nat) : tokOk (natTok n) = true := by
  simp only [tokOk, natTok, List.all_eq_true, Nat.toString_eq_repr, Nat.toList_repr]
  intro c hc
  have hd := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have : c.isAlphanum = true := by
    simp only [Char.isAlphanum, Bool.or_eq_true]; exact Or.inr hd
  simp [escOk, this]

theorem Word.ok (w : Word) : tokOk (wordTok w.word) = true := by cases w <;> decide
theorem Prelude.ok (q : Prelude) : tokOk (wordTok q.word) = true := by cases q <;> decide
theorem Gen.ok (b : Gen) : tokOk (wordTok b.word) = true := by cases b <;> decide

theorem Word.ofWord?_word (w : Word) : Word.ofWord? w.word = some w := by cases w <;> decide
theorem Prelude.ofWord?_word (q : Prelude) : Prelude.ofWord? q.word = some q := by
  cases q <;> decide
theorem Gen.ofWord?_word (b : Gen) : Gen.ofWord? b.word = some b := by cases b <;> decide

theorem wordOf?_wordTok (w : Word) : wordOf? (wordTok w.word) = some w := by
  simp [wordOf?, wordTok, Word.ofWord?_word]

theorem pathOf_pathTok (p : String) : pathOf (pathTok p) = p := by
  simp [pathOf, pathTok, unescPathL_escPathL]

theorem nameOf_nameTok (s : String) : nameOf (nameTok s) = s := by
  simp [nameOf, nameTok, decL_escL]

theorem natOf_natTok (n : Nat) : natOf (natTok n) = n := by
  simp [natOf, natTok, Nat.toString_eq_repr, Nat.toList_repr]

theorem ofList_wordTok (s : String) : String.ofList (wordTok s) = s := by simp [wordTok]

attribute [local simp] wordOf?_wordTok pathOf_pathTok nameOf_nameTok natOf_natTok
  Prelude.ofWord?_word Gen.ofWord?_word

/-! ## Reading tokens back -/

theorem TraitRef.ofToks_toks (t : TraitRef) : TraitRef.ofToks t.toks = some t := by
  cases t <;> simp [TraitRef.toks, TraitRef.ofToks, wordTok, Word.ofWord?_word]

theorem IntKind.ofToks_toks (k : IntKind) : IntKind.ofToks k.toks = some k := by
  cases k <;> simp [IntKind.toks, IntKind.ofToks]

theorem TyCtor.ofToks_toks (c : TyCtor) : TyCtor.ofToks c.toks = some c := by
  cases c <;> simp [TyCtor.toks, TyCtor.ofToks]

theorem Head.ofToks_toks (h : Head) : Head.ofToks h.toks = some h := by
  cases h with
  | constInt n => cases n <;> simp [Head.toks, Head.ofToks]
  | _ => simp [Head.toks, Head.ofToks]

theorem PredHead.ofToks_toks (h : PredHead) : PredHead.ofToks h.toks = some h := by
  cases h with
  | int k => cases k <;> simp [PredHead.toks, PredHead.ofToks, IntKind.toks, IntKind.ofToks]
  | _ => simp [PredHead.toks, PredHead.ofToks]

theorem Case.ofToks_toks (c : Case) : Case.ofToks c.toks = some c := by
  cases c <;> simp [Case.toks, Case.ofToks]

theorem Ident.toks_cons (i : Ident) : ∃ t ts, i.toks = t :: ts := by
  cases i
  all_goals first
    | exact ⟨_, _, rfl⟩
    | (rename_i a _; cases a <;> exact ⟨_, _, rfl⟩)
    | (rename_i _ a; cases a <;> exact ⟨_, _, rfl⟩)

theorem Ident.ofToks_toks : ∀ i : Ident, Ident.ofToks i.toks = some i
  | .defOf i => by
    obtain ⟨t, ts, h⟩ := Ident.toks_cons i
    have ih := Ident.ofToks_toks i
    rw [h] at ih
    simp [Ident.toks, Ident.ofToks, tagged, h, ih]
  | .resultTyping i => by
    obtain ⟨t, ts, h⟩ := Ident.toks_cons i
    have ih := Ident.ofToks_toks i
    rw [h] at ih
    simp [Ident.toks, Ident.ofToks, tagged, h, ih]
  | .tyCtor c => by
    have := TyCtor.ofToks_toks c
    cases c <;> simp_all [Ident.toks, Ident.ofToks, tagged, TyCtor.toks]
  | .box h => by
    have := Head.ofToks_toks h
    cases h with
    | constInt n => cases n <;> simp_all [Ident.toks, Ident.ofToks, tagged, Head.toks]
    | _ => simp_all [Ident.toks, Ident.ofToks, tagged, Head.toks]
  | .unbox h => by
    have := Head.ofToks_toks h
    cases h with
    | constInt n => cases n <;> simp_all [Ident.toks, Ident.ofToks, tagged, Head.toks]
    | _ => simp_all [Ident.toks, Ident.ofToks, tagged, Head.toks]
  | .boxRoundTrip h => by
    have := Head.ofToks_toks h
    cases h with
    | constInt n => cases n <;> simp_all [Ident.toks, Ident.ofToks, tagged, Head.toks]
    | _ => simp_all [Ident.toks, Ident.ofToks, tagged, Head.toks]
  | .unboxRoundTrip h => by
    have := Head.ofToks_toks h
    cases h with
    | constInt n => cases n <;> simp_all [Ident.toks, Ident.ofToks, tagged, Head.toks]
    | _ => simp_all [Ident.toks, Ident.ofToks, tagged, Head.toks]
  | .hasType h => by
    have := PredHead.ofToks_toks h
    cases h with
    | int k => cases k <;> simp_all [Ident.toks, Ident.ofToks, tagged, PredHead.toks, IntKind.toks]
    | _ => simp_all [Ident.toks, Ident.ofToks, tagged, PredHead.toks]
  | .hasResolved h => by
    have := PredHead.ofToks_toks h
    cases h with
    | int k => cases k <;> simp_all [Ident.toks, Ident.ofToks, tagged, PredHead.toks, IntKind.toks]
    | _ => simp_all [Ident.toks, Ident.ofToks, tagged, PredHead.toks]
  | .caseAx p c => by
    have := Case.ofToks_toks c
    cases p <;> cases c <;> simp_all [Ident.toks, Ident.ofToks, tagged, Case.toks]
  | .bridgeAx p c => by
    have := Case.ofToks_toks c
    cases p <;> cases c <;> simp_all [Ident.toks, Ident.ofToks, tagged, Case.toks]
  | .superProj tr sup => by
    have := TraitRef.ofToks_toks sup
    cases sup <;> simp_all [Ident.toks, Ident.ofToks, tagged, TraitRef.toks]
  | .assocBoundProj tr i sup => by
    have := TraitRef.ofToks_toks sup
    cases sup <;> simp_all [Ident.toks, Ident.ofToks, tagged, TraitRef.toks]
  | .boundAx t i => by
    have := TraitRef.ofToks_toks t
    cases t <;> simp_all [Ident.toks, Ident.ofToks, tagged, TraitRef.toks]
  | .implCallReqEnsDef impl ens => by cases ens <;> simp [Ident.toks, Ident.ofToks, tagged]
  | .extEqAx deep i => by cases deep <;> simp [Ident.toks, Ident.ofToks, tagged]
  | .item p => by simp [Ident.toks, Ident.ofToks]
  | .prelude q => by simp [Ident.toks, Ident.ofToks, tagged, ofList_wordTok]
  | .ctor .. | .fnDefSort .. | .fnDefVal .. | .specFnSort .. | .specFnApply ..
  | .traitSpec .. | .traitBound .. | .assocType .. | .member .. | .memberEnsures ..
  | .implWitness .. | .closure .. | .stub .. | .defaultBody .. | .fnAxiom ..
  | .closureHasType .. | .boxHasType .. | .unboxInt .. | .intBridge .. | .pow2At ..
  | .specFnApplyHasType .. | .specFnExt .. | .traitImplied .. | .coherence ..
  | .inheritedDefault .. | .implMemberDef .. | .assocTypeDef ..
  | .implBound .. => by simp [Ident.toks, Ident.ofToks, tagged]

/-- No local tag is a generated binder's word. -/
private theorem gen_mut : Gen.ofWord? Word.w_mut.word = none := by decide
private theorem gen_tp : Gen.ofWord? Word.w_tp.word = none := by decide
private theorem gen_wit : Gen.ofWord? Word.w_wit.word = none := by decide
private theorem gen_own_tp : Gen.ofWord? Word.w_own_tp.word = none := by decide
private theorem gen_own_wit : Gen.ofWord? Word.w_own_wit.word = none := by decide

theorem Local.ofToks_toks (l : Local) : Local.ofToks l.toks = some l := by
  cases l with
  | sst v => simp [Local.toks, Local.ofToks]
  | gen b i => simp [Local.toks, Local.ofToks, ofList_wordTok]
  | callDest pos =>
    cases pos with
    | nil => simp [Local.toks, Local.ofToks, tagged, ofList_wordTok]; decide
    | cons p ps =>
      simp only [Local.toks, Local.ofToks, tagged, wordOf?_wordTok, List.map_cons, List.map_map]
      rw [show natOf ∘ natTok = id from funext natOf_natTok, List.map_id, natOf_natTok]
  | _ => simp [Local.toks, Local.ofToks, tagged, ofList_wordTok, gen_mut, gen_tp, gen_wit,
      gen_own_tp, gen_own_wit]

theorem Label.ofToks_toks (l : Label) : Label.ofToks l.toks = some l := by
  cases l with
  | stubUnknownRequires stub =>
    obtain ⟨t, ts, h⟩ := Ident.toks_cons stub
    have ih := Ident.ofToks_toks stub
    rw [h] at ih
    simp [Label.toks, Label.ofToks, tagged, h, ih]
  | _ => simp [Label.toks, Label.ofToks, tagged]

/-! ## Every token is `!`-free -/

theorem TraitRef.toks_ok (t : TraitRef) : ∀ x ∈ t.toks, tokOk x = true := by
  cases t <;> simp [TraitRef.toks, Word.ok, pathTok_ok]

theorem IntKind.toks_ok (k : IntKind) : ∀ x ∈ k.toks, tokOk x = true := by
  cases k <;> simp [IntKind.toks, Word.ok, natTok_ok]

theorem TyCtor.toks_ok (c : TyCtor) : ∀ x ∈ c.toks, tokOk x = true := by
  cases c <;> simp [TyCtor.toks, Word.ok, pathTok_ok, natTok_ok]

theorem Head.toks_ok (h : Head) : ∀ x ∈ h.toks, tokOk x = true := by
  cases h with
  | constInt n => cases n <;> simp [Head.toks, Word.ok, natTok_ok]
  | _ => simp [Head.toks, Word.ok, pathTok_ok, nameTok_ok, natTok_ok]

theorem PredHead.toks_ok (h : PredHead) : ∀ x ∈ h.toks, tokOk x = true := by
  cases h with
  | int k => exact IntKind.toks_ok k
  | _ => simp [PredHead.toks, Word.ok, pathTok_ok, natTok_ok]

theorem Case.toks_ok (c : Case) : ∀ x ∈ c.toks, tokOk x = true := by
  cases c <;> simp [Case.toks, Word.ok, pathTok_ok, natTok_ok]

theorem Ident.toks_ok : ∀ i : Ident, ∀ x ∈ i.toks, tokOk x = true
  | .defOf i | .resultTyping i => by
    simpa [Ident.toks, tagged, Word.ok] using Ident.toks_ok i
  | .tyCtor c => by simpa [Ident.toks, tagged, Word.ok] using TyCtor.toks_ok c
  | .box h | .unbox h | .boxRoundTrip h | .unboxRoundTrip h => by
    simpa [Ident.toks, tagged, Word.ok] using Head.toks_ok h
  | .hasType h | .hasResolved h => by
    simpa [Ident.toks, tagged, Word.ok] using PredHead.toks_ok h
  | .caseAx p c | .bridgeAx p c => by
    cases p <;> simpa [Ident.toks, tagged, Word.ok] using Case.toks_ok c
  | .superProj tr sup | .assocBoundProj tr _ sup | .boundAx sup _ => by
    simpa [Ident.toks, tagged, Word.ok, pathTok_ok, natTok_ok] using TraitRef.toks_ok sup
  | .implCallReqEnsDef _ ens => by cases ens <;> simp [Ident.toks, tagged, Word.ok, pathTok_ok]
  | .extEqAx deep _ => by cases deep <;> simp [Ident.toks, tagged, Word.ok, natTok_ok]
  | .prelude q => by simp [Ident.toks, tagged, Word.ok, Prelude.ok]
  | .item .. | .ctor .. | .fnDefSort .. | .fnDefVal .. | .specFnSort .. | .specFnApply ..
  | .traitSpec .. | .traitBound .. | .assocType .. | .member .. | .memberEnsures ..
  | .implWitness .. | .closure .. | .stub .. | .defaultBody .. | .fnAxiom ..
  | .closureHasType .. | .boxHasType .. | .unboxInt .. | .intBridge .. | .pow2At ..
  | .specFnApplyHasType .. | .specFnExt .. | .traitImplied .. | .coherence ..
  | .inheritedDefault .. | .implMemberDef .. | .assocTypeDef ..
  | .implBound .. => by
    simp [Ident.toks, tagged, Word.ok, pathTok_ok, nameTok_ok, natTok_ok]

theorem Local.toks_ok (l : Local) : ∀ x ∈ l.toks, tokOk x = true := by
  cases l <;> simp [Local.toks, tagged, Word.ok, Gen.ok, nameTok_ok, natTok_ok]

theorem Label.toks_ok (l : Label) : ∀ x ∈ l.toks, tokOk x = true := by
  cases l with
  | stubUnknownRequires stub => simpa [Label.toks, tagged, Word.ok] using Ident.toks_ok stub
  | _ => simp [Label.toks, tagged, Word.ok, pathTok_ok, nameTok_ok, natTok_ok]

theorem Local.toks_ne_nil (l : Local) : l.toks ≠ [] := by cases l <;> simp [Local.toks, tagged]
theorem Label.toks_ne_nil (l : Label) : l.toks ≠ [] := by cases l <;> simp [Label.toks, tagged]
theorem Ident.toks_ne_nil (i : Ident) : i.toks ≠ [] := by
  obtain ⟨t, ts, h⟩ := Ident.toks_cons i; simp [h]

/-! ## Names -/

theorem unframe_frame {ts : List Tok} (hne : ts ≠ []) (hok : ∀ x ∈ ts, tokOk x = true) :
    unframe (frame ts) = ts := by
  simp only [unframe, frame, String.toList_ofList]
  exact splitBy_joinBy '!' ts hne fun x hx => bang_not_mem_of_tokOk (hok x hx)

/-- **A top-level name reads back as what it names.** -/
theorem Ident.ofName_name (i : Ident) : Ident.ofName i.name = some i := by
  simp only [Ident.ofName, Ident.name, unframe_frame i.toks_ne_nil i.toks_ok, Ident.ofToks_toks]

/-- **A scoped name reads back as what it names.** -/
theorem Local.ofName_name (l : Local) : Local.ofName l.name = some l := by
  simp only [Local.ofName, Local.name, unframe_frame l.toks_ne_nil l.toks_ok, Local.ofToks_toks]

/-- **A label reads back as what it labels.** -/
theorem Label.ofName_name (l : Label) : Label.ofName l.name = some l := by
  simp only [Label.ofName, Label.name, unframe_frame l.toks_ne_nil l.toks_ok, Label.ofToks_toks]

/-- **Distinct top-level identifiers have distinct names.** -/
theorem Ident.name_inj {a b : Ident} (h : a.name = b.name) : a = b := by
  have := Ident.ofName_name a; rw [h, Ident.ofName_name] at this; exact (Option.some.inj this).symm

/-- **Distinct scoped identifiers have distinct names.** -/
theorem Local.name_inj {a b : Local} (h : a.name = b.name) : a = b := by
  have := Local.ofName_name a; rw [h, Local.ofName_name] at this; exact (Option.some.inj this).symm

/-- **Distinct labels have distinct text.** -/
theorem Label.name_inj {a b : Label} (h : a.name = b.name) : a = b := by
  have := Label.ofName_name a; rw [h, Label.ofName_name] at this; exact (Option.some.inj this).symm

/-! ## Stubs -/

theorem escNameL_ne_nil (s : String) : Core.NameMangling.escNameL s ≠ [] := by
  unfold Core.NameMangling.escNameL
  split
  · simp
  · rename_i h
    cases hs : s.toList with
    | nil => simp [Core.NameMangling.needsMark, hs] at h
    | cons c r =>
      simp only [Core.NameMangling.escBody, List.flatMap_cons]
      intro he
      have : Core.NameMangling.escChar c = [] := (List.append_eq_nil_iff.mp he).1
      unfold Core.NameMangling.escChar at this; split at this <;> simp at this

/-- No type mangles to `""`: `escNameL` marks an empty name with `?n`, a
    type variable starts with `?v` and a bitvector with `$bv`. -/
theorem mangleTy_ne_empty (t : Lambda.LMonoTy) : Core.NameMangling.mangleTy t ≠ "" := by
  intro h
  have h' := congrArg String.toList h
  cases t with
  | ftvar a => simp [Core.NameMangling.mangleTy] at h'
  | bitvec n => simp [Core.NameMangling.mangleTy] at h'
  | tcons c args =>
    have hc : (Core.NameMangling.escName c).toList ≠ [] := by
      simpa [Core.NameMangling.escName] using escNameL_ne_nil c
    unfold Core.NameMangling.mangleTy at h'
    split at h' <;> simp_all

/-- A list of types mangles to `""` only if it is empty. -/
theorem mangleTyArgs_eq_empty_iff {ts : List Lambda.LMonoTy} :
    Core.NameMangling.mangleTyArgs ts = "" ↔ ts = [] := by
  constructor
  · intro h
    cases ts with
    | nil => rfl
    | cons t r =>
      exfalso
      have h' := congrArg String.toList h
      have ht : (Core.NameMangling.mangleTy t).toList ≠ [] := fun e =>
        mangleTy_ne_empty t (String.toList_inj.mp (by simpa using e))
      unfold Core.NameMangling.mangleTyArgs at h'
      split at h' <;> simp_all
  · rintro rfl; simp [Core.NameMangling.mangleTyArgs]

/-- `mangleTyArgs` is injective on all lists: `""` is the empty list's
    alone (`mangleTyArgs_eq_empty_iff`), and on nonempty lists
    `Core.NameMangling.mangleTyArgs_inj` applies. -/
theorem mangleTyArgs_inj' {ts us : List Lambda.LMonoTy}
    (h : Core.NameMangling.mangleTyArgs ts = Core.NameMangling.mangleTyArgs us) : ts = us := by
  by_cases hts : ts = []
  · subst hts
    exact (mangleTyArgs_eq_empty_iff.mp (h.symm.trans (by simp [Core.NameMangling.mangleTyArgs]))).symm
  by_cases hus : us = []
  · subst hus
    exact mangleTyArgs_eq_empty_iff.mp (h.trans (by simp [Core.NameMangling.mangleTyArgs]))
  exact Core.NameMangling.mangleTyArgs_inj hts hus h

/-- **A stub's name determines its callee, type-argument count and
    signature**: its value sorts and its result sort (`none` for a
    procedure without one). Both are written by `mangleTyArgs`, the result
    sort `t` as `mangleTyArgs [t]` and no result as `""`, which no list but
    `[]` mangles to (`mangleTyArgs_eq_empty_iff`). -/
theorem Ident.stubAt_inj {f f' : String} {n n' : Nat} {a a' : List Lambda.LMonoTy}
    {r r' : Option Lambda.LMonoTy}
    (h : (Ident.stubAt f n a r).name = (Ident.stubAt f' n' a' r').name) :
    f = f' ∧ n = n' ∧ a = a' ∧ r = r' := by
  have h := Ident.name_inj h
  simp only [Ident.stubAt, Ident.stub.injEq] at h
  obtain ⟨hf, hn, ha, hr⟩ := h
  refine ⟨hf, hn, mangleTyArgs_inj' ha, ?_⟩
  cases r with
  | none =>
    cases r' with
    | none => rfl
    | some t' =>
      simp only [Option.map_none, Option.getD_none, Option.map_some, Option.getD_some] at hr
      exact absurd (mangleTyArgs_eq_empty_iff.mp hr.symm) (by simp)
  | some t =>
    cases r' with
    | none =>
      simp only [Option.map_none, Option.getD_none, Option.map_some, Option.getD_some] at hr
      exact absurd (mangleTyArgs_eq_empty_iff.mp hr) (by simp)
    | some t' =>
      simp only [Option.map_some, Option.getD_some] at hr
      have := mangleTyArgs_inj' hr
      simp only [List.cons.injEq, and_true] at this
      rw [this]

/-! ## The alphabet -/

/-- A character a name may contain: `[A-Za-z0-9_$?.!]`. -/
@[expose] def nameChar (c : Char) : Bool := escOk c || c == '.' || c == '!'

theorem frame_chars {ts : List Tok} (hok : ∀ x ∈ ts, tokOk x = true) :
    ∀ c ∈ (frame ts).toList, nameChar c = true := by
  intro c hc
  simp only [frame, String.toList_ofList] at hc
  rcases mem_joinBy hc with h | ⟨t, ht, hct⟩
  · subst h; decide
  · have := List.all_eq_true.mp (hok t ht) c hct
    simp only [nameChar, Bool.or_eq_true] at this ⊢
    exact Or.inl this

theorem Ident.name_chars (i : Ident) : ∀ c ∈ i.name.toList, nameChar c = true :=
  frame_chars i.toks_ok
theorem Local.name_chars (l : Local) : ∀ c ∈ l.name.toList, nameChar c = true :=
  frame_chars l.toks_ok
theorem Label.name_chars (l : Label) : ∀ c ∈ l.name.toList, nameChar c = true :=
  frame_chars l.toks_ok

/-- No name contains `#`, which `MonomorphizeFunctions` rejects, or `@`. -/
theorem Ident.hash_at_not_mem (i : Ident) : '#' ∉ i.name.toList ∧ '@' ∉ i.name.toList :=
  ⟨fun h => absurd (i.name_chars _ h) (by decide), fun h => absurd (i.name_chars _ h) (by decide)⟩
theorem Local.hash_at_not_mem (l : Local) : '#' ∉ l.name.toList ∧ '@' ∉ l.name.toList :=
  ⟨fun h => absurd (l.name_chars _ h) (by decide), fun h => absurd (l.name_chars _ h) (by decide)⟩

end

end Strata.Verus.Names
