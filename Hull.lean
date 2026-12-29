import Std

open Std
namespace Hull

-- The left endpoint is the preceding right endpoint, initially the start of the turn.
structure Piece (R C : Type) where
  stop : R
  contact : C

variable {R C : Type} [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]

-- Weak mode also admits repeated stops in one envelope, including zero-width cells.
def Step (strict : Prop) (lo hi : R) : Prop := lo ≤ hi ∧ (strict → lo < hi)

variable {strict : Prop}

-- Closed cells: either contact must be correct at a shared endpoint.
inductive Covers (strict : Prop) (Q : R → C → Prop) (hi : R) : R → List (Piece R C) → Prop
  | nil : Covers strict Q hi hi []
  | cons {lo x xs} : Step strict lo x.stop → (∀ t, lo ≤ t → t ≤ x.stop → Q t x.contact) →
      Covers strict Q hi x.stop xs → Covers strict Q hi lo (x :: xs)

namespace Covers
variable {P Q : R → C → Prop} {lo mid hi : R} {xs ys : List (Piece R C)}

omit [IsLinearOrder R] [LawfulOrderLT R] in
theorem append (h : Covers strict Q mid lo xs) (k : Covers strict Q hi mid ys) : Covers strict Q hi lo (xs ++ ys) := by
  induction h with
  | nil => exact k
  | cons pos rule _ ih => exact .cons pos rule ih

omit [IsLinearOrder R] [LawfulOrderLT R] in
theorem map (h : Covers strict P hi lo xs) (f : ∀ t c, P t c → Q t c) : Covers strict Q hi lo xs := by
  induction h with
  | nil => exact .nil
  | cons pos rule _ ih => exact .cons pos (fun t l r => f t _ (rule t l r)) ih

omit [LawfulOrderLT R] in
omit [LawfulOrderLT R] in
theorem bounds (h : Covers strict Q hi lo xs) : lo ≤ hi := by
  induction h with
  | nil => exact le_refl _
  | cons pos _ _ ih => exact le_trans pos.1 ih

theorem trim {x : Piece R C} (h : Covers strict Q hi lo (x :: xs))
    (l : lo ≤ mid) (r : mid < x.stop) : Covers strict Q hi mid (x :: xs) := by
  cases h with
  | cons _ rule tail => exact .cons ⟨le_of_lt r, fun _ => r⟩ (fun t ht => rule t (le_trans l ht)) tail

end Covers

abbrev Source (R C : Type) := R → C → Prop

def union (A B : Source R C) : Source R C := fun t c => A t c ∨ B t c

def Best (v : R → C → R) (A : Source R C) (t : R) (c : C) : Prop :=
  A t c ∧ ∀ d, A t d → v t d ≤ v t c

variable [DecidableLT R] [DecidableLE R]

def lesser (x y : R) := if x ≤ y then x else y
def greater (x y : R) := if x ≤ y then y else x

-- The outer contact is a, the inner one b. No midpoint is evaluated.
def clip (lo hi start stop : R) (a b : C) : List (Piece R C) :=
  (if lo < start then [⟨lesser start hi, a⟩] else []) ++
  (if greater lo start < lesser hi stop then [⟨lesser hi stop, b⟩] else []) ++
  (if stop < hi then [⟨hi, a⟩] else [])

theorem clip_ok {lo hi start stop : R} {a b : C} {Q : R → C → Prop}
    (pos : Step strict lo hi) (ordered : start ≤ stop)
    (outer : ∀ t, lo ≤ t → t ≤ hi → t ≤ start ∨ stop ≤ t → Q t a)
    (inner : ∀ t, lo ≤ t → t ≤ hi → start ≤ t → t ≤ stop → Q t b) :
    Covers strict Q hi lo (clip lo hi start stop a b) := by
  let l := greater lo (lesser start hi)
  let r := greater lo (lesser hi stop)
  unfold clip
  apply Covers.append (mid := r)
  · apply Covers.append (mid := l)
    · split
      · have eq : l = lesser start hi := by grind [Step, lesser, greater]
        rw [eq]
        refine .cons (by grind [Step, lesser]) (fun t lt tr => outer t lt ?_ (.inl ?_)) .nil <;> grind [Step, lesser]
      · have eq : l = lo := by grind [Step, lesser, greater]
        rw [eq]; exact .nil
    · split
      · have eq : r = lesser hi stop := by grind [Step, greater, lesser]
        rw [eq]
        refine .cons (by grind [Step, lesser, greater]) (fun t lt tr => inner t ?_ ?_ ?_ ?_) .nil <;>
          grind [Step, lesser, greater]
      · have eq : l = r := by grind [Step, lesser, greater]
        rw [eq]; exact .nil
  · split
    · refine .cons (by grind [Step, lesser, greater]) (fun t lt tr => outer t ?_ tr (.inr ?_)) .nil <;>
        grind [Step, lesser, greater]
    · have eq : r = hi := by grind [Step, lesser, greater]
      rw [eq]; exact .nil

inductive Comparison (R : Type)
  | first | second | roots (start stop : R)

abbrev Classify (R C : Type) := C → C → Comparison R

def Sound (v : R → C → R) (cmp : Classify R C) (lo hi : R) : Prop :=
  ∀ a b t, lo ≤ t → t ≤ hi → match cmp a b with
    | .first => v t b ≤ v t a
    | .second => v t a ≤ v t b
    | .roots start stop =>
      if stop < start then
        (t ≤ stop ∨ start ≤ t → v t a ≤ v t b) ∧ (stop ≤ t → t ≤ start → v t b ≤ v t a)
      else
        (t ≤ start ∨ stop ≤ t → v t b ≤ v t a) ∧ (start ≤ t → t ≤ stop → v t a ≤ v t b)

def emit (cmp : Classify R C) (lo hi : R) (a b : C) : List (Piece R C) :=
  match cmp a b with
  | .first => [⟨hi, a⟩]
  | .second => [⟨hi, b⟩]
  | .roots start stop =>
    if stop < start then clip lo hi stop start b a else clip lo hi start stop a b

variable {v : R → C → R} {cmp : Classify R C} {lo hi : R}

omit [DecidableLE R] [LawfulOrderLT R] in
theorem Sound.restrict {x y : R} (h : Sound v cmp lo hi) (l : lo ≤ x) (r : y ≤ hi) : Sound v cmp x y :=
  fun a b t lt tr => h a b t (le_trans l lt) (le_trans tr r)

omit [DecidableLT R] [DecidableLE R] [LawfulOrderLT R] [LT R] in
theorem left_best {A B : Source R C} {t : R} {a b : C}
    (ha : Best v A t a) (hb : Best v B t b) (h : v t b ≤ v t a) : Best v (union A B) t a :=
  ⟨.inl ha.1, fun d hd => hd.elim (ha.2 d) (fun x => le_trans (hb.2 d x) h)⟩

omit [DecidableLT R] [DecidableLE R] [LawfulOrderLT R] [LT R] in
theorem right_best {A B : Source R C} {t : R} {a b : C}
    (ha : Best v A t a) (hb : Best v B t b) (h : v t a ≤ v t b) : Best v (union A B) t b :=
  ⟨.inr hb.1, fun d hd => hd.elim (fun x => le_trans (ha.2 d x) h) (hb.2 d)⟩

theorem emit_ok (sound : Sound v cmp lo hi) {a b : C} {A B : Source R C} (pos : Step strict lo hi)
    (ha : ∀ t, lo ≤ t → t ≤ hi → Best v A t a) (hb : ∀ t, lo ≤ t → t ≤ hi → Best v B t b) :
    Covers strict (Best v (union A B)) hi lo (emit cmp lo hi a b) := by
  have h := sound a b
  have L := fun t l r => left_best (ha t l r) (hb t l r)
  have R' := fun t l r => right_best (ha t l r) (hb t l r)
  unfold emit
  cases hc : cmp a b with
  | first =>
    simp only [hc] at h
    exact .cons pos (fun t l r => L t l r (h t l r)) .nil
  | second =>
    simp only [hc] at h
    exact .cons pos (fun t l r => R' t l r (h t l r)) .nil
  | roots start stop =>
    simp only
    split
    next wrap =>
      simp only [hc, ite_eq_left wrap] at h
      exact clip_ok pos (le_of_lt wrap) (fun t l r o => R' t l r ((h t l r).1 o))
        (fun t l r u w => L t l r ((h t l r).2 u w))
    next plain =>
      simp only [hc, ite_eq_right plain] at h
      exact clip_ok pos (not_lt.mp plain) (fun t l r o => L t l r ((h t l r).1 o))
        (fun t l r u w => R' t l r ((h t l r).2 u w))

structure Cell (R C : Type) where
  l : R
  r : R
  a : C
  b : C

def overlaps (lo : R) (xs ys : List (Piece R C)) : List (Cell R C) :=
  match xs, ys with
  | x :: xt, y :: yt =>
    if x.stop < y.stop then
      ⟨lo, x.stop, x.contact, y.contact⟩ :: overlaps x.stop xt (y :: yt)
    else if y.stop < x.stop then
      ⟨lo, y.stop, x.contact, y.contact⟩ :: overlaps y.stop (x :: xt) yt
    else
      ⟨lo, x.stop, x.contact, y.contact⟩ :: overlaps x.stop xt yt
  | _, _ => []
termination_by xs.length + ys.length
decreasing_by all_goals simp <;> omega

abbrev Emit (R C : Type) := Cell R C → List (Piece R C)

omit [DecidableLE R] in
theorem sweep_ok {P Q W : R → C → Prop} {write : Emit R C} {xs ys : List (Piece R C)}
    (ha : Covers strict P hi lo xs) (hb : Covers strict Q hi lo ys)
    (localOk : ∀ z ∈ overlaps lo xs ys, Step strict z.l z.r →
      (∀ t, z.l ≤ t → t ≤ z.r → P t z.a) → (∀ t, z.l ≤ t → t ≤ z.r → Q t z.b) →
      Covers strict W z.r z.l (write z)) :
    Covers strict W hi lo ((overlaps lo xs ys).flatMap write) := by
  induction lo, xs, ys using overlaps.induct with
  | case1 lo x xt y yt xy ih =>
    rw [overlaps, ite_eq_left xy] at localOk ⊢
    cases ha with
    | cons lx ax tx =>
      have rest := ih tx (hb.trim lx.1 xy) (fun z hz => localOk z (.tail _ hz))
      cases hb with
      | cons _ by' _ =>
        rw [List.flatMap_cons]
        apply Covers.append _ rest
        exact localOk _ (.head _) lx ax (fun t l r => by' t l (le_trans r (le_of_lt xy)))
  | case2 lo x xt y yt nxy yx ih =>
    rw [overlaps, ite_eq_right nxy, ite_eq_left yx] at localOk ⊢
    cases hb with
    | cons ly by' ty =>
      have rest := ih (ha.trim ly.1 yx) ty (fun z hz => localOk z (.tail _ hz))
      cases ha with
      | cons _ ax _ =>
        rw [List.flatMap_cons]
        apply Covers.append _ rest
        exact localOk _ (.head _) ly (fun t l r => ax t l (le_trans r (le_of_lt yx))) by'
  | case3 lo x xt y yt nxy nyx ih =>
    rw [overlaps, ite_eq_right nxy, ite_eq_right nyx] at localOk ⊢
    have eq := eq_of_not_lt_of_not_gt nxy nyx
    cases ha with
    | cons lx ax tx =>
      cases hb with
      | cons _ by' ty =>
        rw [← eq] at by' ty
        rw [List.flatMap_cons]
        exact (localOk _ (.head _) lx ax by').append (ih tx ty (fun z hz => localOk z (.tail _ hz)))
  | case4 lo xs ys empty =>
    cases ha with
    | nil => rw [overlaps]; exact .nil; exact empty
    | @cons _ x xt _ _ _ =>
      cases hb with
      | nil => rw [overlaps]; exact .nil; exact empty
      | @cons _ y yt _ _ _ => exact (empty x xt y yt rfl rfl).elim

omit [DecidableLE R] [IsLinearOrder R] [LawfulOrderLT R] [LE R] in
theorem overlaps_in {xs ys : List (Piece R C)} {z : Cell R C} {P : R → Prop}
    (h : z ∈ overlaps lo xs ys) (l : P lo) (left : ∀ x ∈ xs, P x.stop) (right : ∀ y ∈ ys, P y.stop) :
    P z.l ∧ P z.r := by
  induction lo, xs, ys using overlaps.induct with
  | case1 lo x xt y yt xy ih =>
    rw [overlaps, ite_eq_left xy, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨l, left x (.head _)⟩
    · exact ih h (left x (.head _)) (fun a ha => left a (.tail _ ha)) right
  | case2 lo x xt y yt nxy yx ih =>
    rw [overlaps, ite_eq_right nxy, ite_eq_left yx, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨l, right y (.head _)⟩
    · exact ih h (right y (.head _)) left (fun a ha => right a (.tail _ ha))
  | case3 lo x xt y yt nxy nyx ih =>
    rw [overlaps, ite_eq_right nxy, ite_eq_right nyx, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨l, left x (.head _)⟩
    · exact ih h (left x (.head _)) (fun a ha => left a (.tail _ ha)) (fun a ha => right a (.tail _ ha))
  | case4 lo xs ys empty => rw [overlaps] at h; contradiction; exact empty

omit [DecidableLE R] [DecidableLT R] [LawfulOrderLT R] in
theorem Covers.stops {xs : List (Piece R C)} {Q : R → C → Prop} (h : Covers strict Q hi lo xs) :
    ∀ x ∈ xs, lo ≤ x.stop ∧ x.stop ≤ hi := by
  induction h with
  | nil => simp
  | cons step _ tail ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact ⟨step.1, tail.bounds⟩
    · exact ⟨le_trans step.1 (ih x h).1, (ih x h).2⟩

def merge (cmp : Classify R C) (lo : R) (xs ys : List (Piece R C)) : List (Piece R C) :=
  (overlaps lo xs ys).flatMap fun z => emit cmp z.l z.r z.a z.b

theorem merge_ok (sound : Sound v cmp lo hi)
    {A B : Source R C} {xs ys : List (Piece R C)}
    (ha : Covers strict (Best v A) hi lo xs) (hb : Covers strict (Best v B) hi lo ys) :
    Covers strict (Best v (union A B)) hi lo (merge cmp lo xs ys) := by
  apply sweep_ok ha hb
  intro z hz
  have bounds := overlaps_in (P := fun t => lo ≤ t ∧ t ≤ hi) hz ⟨le_refl _, ha.bounds⟩ ha.stops hb.stops
  exact emit_ok (sound.restrict bounds.1.1 bounds.2.2)

variable [DecidableEq C]

-- Reverse accumulator: add either replaces the last stop or appends a new one.
def add (acc : List (Piece R C)) (p : Piece R C) : List (Piece R C) :=
  match acc with
  | [] => [p]
  | x :: xs => if x.contact = p.contact then p :: xs else p :: x :: xs

def coalesce (xs : List (Piece R C)) := (xs.foldl add []).reverse

omit [DecidableLE R] [DecidableLT R] [DecidableEq C] in
theorem extend_last {Q : R → C → Prop} {acc : List (Piece R C)} {mid : R} {x y : Piece R C}
    (h : Covers strict Q mid lo (acc ++ [x])) (step : Step strict mid y.stop)
    (rule : ∀ t, mid ≤ t → t ≤ y.stop → Q t y.contact) (eq : x.contact = y.contact) :
    Covers strict Q y.stop lo (acc ++ [y]) := by
  induction acc generalizing lo with
  | nil =>
    cases h with
    | cons first h1 tail =>
      cases tail
      rw [eq] at h1
      refine .cons ⟨le_trans first.1 step.1, fun s => lt_of_lt_of_le (first.2 s) step.1⟩ ?_ .nil
      intro t l r
      exact le_total.elim (fun m => h1 t l m) (fun m => rule t m r)
  | cons a rest ih =>
    cases h with
    | cons pos ok tail => exact .cons pos ok (ih tail)

omit [DecidableLE R] [DecidableLT R] in
theorem coalesce_aux {Q : R → C → Prop} {xs acc : List (Piece R C)} {mid : R}
    (h : Covers strict Q hi mid xs) (k : Covers strict Q mid lo acc.reverse) :
    Covers strict Q hi lo (xs.foldl add acc).reverse := by
  induction h generalizing acc with
  | nil => exact k
  | @cons start y ys pos rule _ ih =>
    rw [List.foldl_cons]
    apply ih
    cases acc with
    | nil => exact k.append (.cons pos rule .nil)
    | cons x rest =>
      rw [add]
      split
      next same =>
        rw [List.reverse_cons] at k ⊢
        exact extend_last k pos rule same
      next =>
        rw [List.reverse_cons]
        exact k.append (.cons pos rule .nil)

omit [DecidableLE R] [DecidableLT R] in
theorem coalesce_ok {Q : R → C → Prop} {xs : List (Piece R C)}
    (h : Covers strict Q hi lo xs) : Covers strict Q hi lo (coalesce xs) :=
  coalesce_aux (acc := []) h .nil

-- A node carries its source predicate for proof only, never to break ties.
structure Node (R C : Type) where
  src : Source R C
  pieces : List (Piece R C)

def join (cmp : Classify R C) (lo : R) (a b : Node R C) : Node R C :=
  ⟨union a.src b.src, coalesce (merge cmp lo a.pieces b.pieces)⟩

def pair {α : Type} (op : α → α → α) : List α → List α
  | a :: b :: rest => op a b :: pair op rest
  | last => last

theorem pair_length {α : Type} (op : α → α → α) (xs : List α) :
    (pair op xs).length ≤ xs.length := by
  induction xs using pair.induct with
  | case1 a b rest ih => simp only [pair, List.length_cons]; omega
  | case2 xs h => cases xs with
    | nil => simp [pair]
    | cons x xs => cases xs with
      | nil => simp [pair]
      | cons y ys => exact (h x y ys rfl).elim

def reduce {α : Type} (op : α → α → α) (xs : List α) : Option α :=
  match xs with
  | [] => none
  | [a] => some a
  | a :: b :: rest => reduce op (op a b :: pair op rest)
termination_by xs.length
decreasing_by have := pair_length op rest; simp only [List.length_cons]; omega

def Valid (strict : Prop) (v : R → C → R) (lo hi : R) (xs : List (Node R C)) : Prop :=
  ∀ a ∈ xs, Covers strict (Best v a.src) hi lo a.pieces

def allSrc (xs : List (Node R C)) : Source R C := fun t c => ∃ a ∈ xs, a.src t c

omit [IsLinearOrder R] [LawfulOrderLT R] [DecidableLT R] [DecidableLE R] [DecidableEq C] in
theorem valid_cons {a : Node R C} {xs : List (Node R C)} :
    Valid strict v lo hi (a :: xs) ↔ Covers strict (Best v a.src) hi lo a.pieces ∧ Valid strict v lo hi xs := by
  simp [Valid]

theorem pair_valid (sound : Sound v cmp lo hi) {xs : List (Node R C)}
    (h : Valid strict v lo hi xs) : Valid strict v lo hi (pair (join cmp lo) xs) := by
  induction xs using pair.induct with
  | case1 a b rest ih =>
    rw [pair, valid_cons]
    rw [valid_cons, valid_cons] at h
    exact ⟨coalesce_ok (merge_ok sound h.1 h.2.1), ih h.2.2⟩
  | case2 xs small => rw [pair]; exact h; exact small

omit [IsLinearOrder R] [LawfulOrderLT R] in
theorem pair_sources (xs : List (Node R C)) (t : R) (c : C) :
    allSrc (pair (join cmp lo) xs) t c ↔ allSrc xs t c := by
  induction xs using pair.induct with
  | case1 a b rest ih =>
    rw [pair]
    simp [allSrc, join, union, or_assoc] at ih ⊢
    rw [ih]
  | case2 xs small => rw [pair]; exact small

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [DecidableLT R] [DecidableLE R] [DecidableEq C] in
theorem Best.transfer {A B : Source R C} {t : R} {c : C}
    (h : Best v A t c) (same : ∀ d, A t d ↔ B t d) : Best v B t c :=
  ⟨(same c).mp h.1, fun d hd => h.2 d ((same d).mpr hd)⟩

theorem reduce_ok (sound : Sound v cmp lo hi) {xs : List (Node R C)}
    (h : Valid strict v lo hi xs) (ne : xs ≠ []) : ∃ result,
    reduce (join cmp lo) xs = some result ∧ Covers strict (Best v (allSrc xs)) hi lo result.pieces := by
  induction xs using reduce.induct (join cmp lo) with
  | case1 => exact absurd rfl ne
  | case2 a =>
    refine ⟨a, by rw [reduce], (h a (.head _)).map ?_⟩
    intro t c best
    exact best.transfer (by simp [allSrc])
  | case3 a b rest ih =>
    have hv := pair_valid sound h
    rw [pair] at hv
    obtain ⟨result, out, cov⟩ := ih hv (by simp)
    refine ⟨result, by rw [reduce]; exact out, cov.map ?_⟩
    intro t c best
    exact best.transfer (fun d => by
      have := pair_sources (cmp := cmp) (lo := lo) (a :: b :: rest) t d
      rw [pair] at this
      exact this)

def lookup (t : R) : List (Piece R C) → Option C
  | [] => none
  | x :: xs => if t ≤ x.stop then some x.contact else lookup t xs

omit [DecidableLT R] [DecidableEq C] in
theorem lookup_ok {xs : List (Piece R C)} {Q : R → C → Prop} (cov : Covers strict Q hi lo xs)
    (pos : lo < hi) (t : R) (l : lo ≤ t) (r : t ≤ hi) : ∃ c, lookup t xs = some c ∧ Q t c := by
  induction cov with
  | nil => exact absurd pos lt_irrefl
  | @cons a x tail _ rule _ ih =>
    rw [lookup]
    split
    next ht => exact ⟨x.contact, rfl, rule t l ht⟩
    next ht =>
      have xt := not_le.mp ht
      exact ih (lt_of_lt_of_le xt r) (le_of_lt xt)

def contact (cmp : Classify R C) (lo : R) (xs : List (Node R C)) (t : R) : Option C :=
  (reduce (join cmp lo) xs).bind fun result => lookup t result.pieces

theorem global_support (sound : Sound v cmp lo hi) {xs : List (Node R C)}
    (h : Valid strict v lo hi xs) (ne : xs ≠ []) (pos : lo < hi) (t : R) (l : lo ≤ t) (r : t ≤ hi) :
    ∃ c, contact cmp lo xs t = some c ∧ Best v (allSrc xs) t c := by
  obtain ⟨result, out, cov⟩ := reduce_ok sound h ne
  unfold contact
  rw [out]
  exact lookup_ok cov pos t l r

theorem order_independent (sound : Sound v cmp lo hi) {xs ys : List (Node R C)}
    (h : Valid strict v lo hi xs) (p : xs.Perm ys) (pos : lo < hi) (t : R) (l : lo ≤ t) (r : t ≤ hi) :
    (contact cmp lo xs t).map (v t) = (contact cmp lo ys t).map (v t) := by
  by_cases ne : xs ≠ []
  · have hn : ys ≠ [] := by intro e; exact ne (List.Perm.eq_nil (by rw [← e]; exact p))
    have hy : Valid strict v lo hi ys := fun a ha => h a (p.mem_iff.mpr ha)
    obtain ⟨c, hx, bc⟩ := global_support sound h ne pos t l r
    obtain ⟨d, hy, bd⟩ := global_support sound hy hn pos t l r
    have same : ∀ a, allSrc xs t a ↔ allSrc ys t a := by
      intro a
      simp only [allSrc, p.mem_iff]
    rw [hx, hy]
    exact congrArg some (le_antisymm (bd.2 c ((same c).mp bc.1)) (bc.2 d ((same d).mpr bd.1)))
  · have empty := Classical.not_not.mp ne
    subst xs
    rw [p.symm.eq_nil]

#print axioms clip_ok
#print axioms emit_ok
#print axioms merge_ok
#print axioms coalesce_ok
#print axioms reduce_ok
#print axioms global_support
#print axioms order_independent

section Geometry
open Lean.Grind
variable {F : Type} [Field F] [LE F] [LT F] [IsLinearOrder F] [LawfulOrderLT F] [OrderedRing F]

theorem square_nonneg (x : F) : 0 ≤ x*x := by
  rcases le_total (a := 0) (b := x) with h|h
  · exact OrderedRing.mul_nonneg h h
  · exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos h h

theorem square_bound {x r : F} (h : x*x ≤ r*r) (hr : 0 ≤ r) : x ≤ r := by
  apply Classical.byContradiction
  intro h'
  have a : 0 < x-r := by grind
  have b : 0 < x+r := by grind
  have c := OrderedRing.mul_pos a b
  have e : (x-r)*(x+r) = x*x-r*r := by grind
  grind

theorem projection_bound {x y a b r : F} (norm : x*x+y*y=1) (h : a*a+b*b ≤ r*r) :
    (0 ≤ r → a*x+b*y ≤ r) ∧ (r ≤ 0 → r ≤ a*x+b*y) := by
  have sq : (a*x+b*y)*(a*x+b*y)+(a*y-b*x)*(a*y-b*x) = a*a+b*b := by grind
  have nn := square_nonneg (a*y-b*x)
  have bd : (a*x+b*y)*(a*x+b*y) ≤ r*r := by grind
  constructor
  · exact square_bound bd
  · intro neg
    have h' : (-(a*x+b*y))*(-(a*x+b*y)) ≤ (-r)*(-r) := by grind
    have e := square_bound h' (by grind)
    grind

structure Vec (F : Type) where
  x : F
  y : F

def side (s e t : Vec F) : F := (e.x-s.x)*(t.y-s.y) - (e.y-s.y)*(t.x-s.x)

structure Tangents (a b r d k : F) (s e : Vec F) : Prop where
  dist : d = a*a + b*b
  dpos : 0 < d
  kpos : 0 < k
  sx : d*s.x = r*a+k*b
  sy : d*s.y = r*b-k*a
  ex : d*e.x = r*a-k*b
  ey : d*e.y = r*b+k*a

theorem chord_identity {a b r d k : F} {s e : Vec F} (h : Tangents a b r d k s e) (t : Vec F) :
    d * side s e t = (k+k)*(r-a*t.x-b*t.y) := by
  obtain ⟨dist, dpos, kpos, sx, sy, ex, ey⟩ := h
  have atStart : a*s.x+b*s.y=r := by
    have : d*(a*s.x+b*s.y) = d*r := by grind
    grind
  have dx : d*(e.x-s.x) = -(k+k)*b := by grind
  have dy : d*(e.y-s.y) = (k+k)*a := by grind
  unfold side
  grind

theorem chord_sign {a b r d k : F} {s e : Vec F} (h : Tangents a b r d k s e) (t : Vec F) :
    (0 ≤ side s e t → a*t.x+b*t.y ≤ r) ∧ (side s e t ≤ 0 → r ≤ a*t.x+b*t.y) := by
  have id := chord_identity h t
  have dpos := h.dpos
  have kpos := h.kpos
  have kk : 0 < k+k := by grind
  constructor
  · intro pos
    have hp := OrderedRing.mul_nonneg (le_of_lt dpos) pos
    have hp' : (k+k)*0 ≤ (k+k)*(r-a*t.x-b*t.y) := by grind
    have := (Field.IsOrdered.mul_le_mul_iff_of_pos_left kk).mp hp'
    grind
  · intro neg
    have hn := OrderedRing.mul_le_mul_of_nonneg_left neg (le_of_lt dpos)
    have hn' : (k+k)*(r-a*t.x-b*t.y) ≤ (k+k)*0 := by grind
    have := (Field.IsOrdered.mul_le_mul_iff_of_pos_left kk).mp hn'
    grind

structure Disc (F : Type) where
  c : Vec F
  r : F

def support (n : F → Vec F) (t : F) (a : Disc F) : F := a.c.x*(n t).x + a.c.y*(n t).y + a.r

-- A single counterclockwise turn of unit vectors. The angle endpoints can coincide geometrically.
structure Turn (n : F → Vec F) (lo hi : F) : Prop where
  unit : ∀ t, lo ≤ t → t ≤ hi → (n t).x*(n t).x + (n t).y*(n t).y = 1
  ccw : ∀ x y z, lo ≤ x → x ≤ y → y ≤ z → z ≤ hi → 0 ≤ side (n x) (n y) (n z)

variable {n : F → Vec F} {u w : F}

theorem orientation (turn : Turn n u w) {s e t : F}
    (ls : u ≤ s) (se : s ≤ e) (er : e ≤ w) (lt : u ≤ t) (tr : t ≤ w) :
    (t ≤ s ∨ e ≤ t → 0 ≤ side (n s) (n e) (n t)) ∧
    (s ≤ t → t ≤ e → side (n s) (n e) (n t) ≤ 0) := by
  constructor
  · rintro (ts | et)
    · have eq : side (n s) (n e) (n t) = side (n t) (n s) (n e) := by unfold side; grind
      rw [eq]
      exact turn.ccw t s e lt ts se er
    · exact turn.ccw s e t ls se et tr
  · intro st te
    have ord := turn.ccw s t e ls st te er
    have eq : side (n s) (n e) (n t) = -side (n s) (n t) (n e) := by unfold side; grind
    grind

-- Contract of sqrt/atan2: the normalized directions of the two computed numerators.
def Exact (n : F → Vec F) (cmp : Classify F (Disc F)) (lo hi : F) : Prop :=
  ∀ p q, let a := q.c.x - p.c.x; let b := q.c.y - p.c.y; let r := p.r - q.r
         match cmp p q with
         | .first => a*a + b*b ≤ r*r ∧ 0 ≤ r
         | .second => a*a + b*b ≤ r*r ∧ r ≤ 0
         | .roots s e => lo ≤ s ∧ s ≤ hi ∧ lo ≤ e ∧ e ≤ hi ∧
            ∃ d k, Tangents a b r d k (n s) (n e)

variable [DecidableLT F]

theorem exact_sound {classify : Classify F (Disc F)} (turn : Turn n u w) (exactCmp : Exact n classify u w) :
    Sound (support n) classify u w := by
  intro p q t lt tr
  let a := q.c.x - p.c.x
  let b := q.c.y - p.c.y
  let r := p.r - q.r
  have h := exactCmp p q
  have diff : support n t q - support n t p = a*(n t).x + b*(n t).y - r := by unfold support; grind
  have left : a*(n t).x + b*(n t).y ≤ r → support n t q ≤ support n t p := by grind
  have right : r ≤ a*(n t).x + b*(n t).y → support n t p ≤ support n t q := by grind
  cases dec : classify p q with
  | first =>
    simp only [dec] at h
    exact left ((projection_bound (turn.unit t lt tr) h.1).1 h.2)
  | second =>
    simp only [dec] at h
    exact right ((projection_bound (turn.unit t lt tr) h.1).2 h.2)
  | roots s e =>
    simp only [dec] at h
    obtain ⟨ls, sr, le, er, d, k, tangents⟩ := h
    have signs := chord_sign tangents (n t)
    simp only
    split
    next wrap =>
      have order := orientation turn le (le_of_lt wrap) sr lt tr
      have eq : side (n s) (n e) (n t) = -side (n e) (n s) (n t) := by unfold side; grind
      constructor
      · intro outside
        have := order.1 outside
        exact right (signs.2 (by grind))
      · intro et ts
        have := order.2 et ts
        exact left (signs.1 (by grind))
    next plain =>
      have order := orientation turn ls (not_lt.mp plain) er lt tr
      exact ⟨fun o => left (signs.1 (order.1 o)), fun st te => right (signs.2 (order.2 st te))⟩

-- The atan2 inputs have length d, the squared distance between centers, for both signs of k.
omit [DecidableLT F] in
theorem numerator_norm {a b r d k : F} (dist : d = a*a+b*b) (root : k*k = d-r*r) :
    (r*a+k*b)*(r*a+k*b) + (r*b-k*a)*(r*b-k*a) = d*d ∧
    (r*a-k*b)*(r*a-k*b) + (r*b+k*a)*(r*b+k*a) = d*d := by grind

variable [DecidableLE F] [DecidableEq (Disc F)]

theorem exact_hull {classify : Classify F (Disc F)} (turn : Turn n u w) (exactCmp : Exact n classify u w)
    {xs ys : List (Node F (Disc F))} (h : Valid strict (support n) u w xs) (ne : xs ≠ []) (order : xs.Perm ys)
    (pos : u < w) (t : F) (l : u ≤ t) (r : t ≤ w) :
    ∃ c, contact classify u xs t = some c ∧ Best (support n) (allSrc xs) t c ∧
      (contact classify u ys t).map (support n t) = some (support n t c) := by
  have ok := exact_sound turn exactCmp
  obtain ⟨c, got, best⟩ := global_support ok h ne pos t l r
  refine ⟨c, got, best, ?_⟩
  rw [← order_independent ok h order pos t l r, got]
  rfl

#print axioms numerator_norm
#print axioms exact_hull
#print axioms projection_bound
#print axioms chord_sign
#print axioms exact_sound
end Geometry
end Hull
namespace Hull
open Std Lean.Grind
variable {F C : Type} [Field F] [LE F] [LT F] [IsLinearOrder F] [LawfulOrderLT F] [OrderedRing F]
variable [DecidableLE F] [DecidableLT F]

-- Test the upper endpoint first, even if the two snapping bands overlap.
def cut (t lo hi tol : F) :=
  if hi ≤ t then hi else if t - lo ≤ tol then lo else if hi - t ≤ tol then hi else t

omit [DecidableLT F] in
theorem cut_bounds {lo hi tol : F} (h : lo ≤ hi) (p : 0 ≤ tol) (t : F) :
    lo ≤ cut t lo hi tol ∧ cut t lo hi tol ≤ hi := by grind [cut]

omit [DecidableLT F] in
theorem cut_mono {lo hi tol s e : F} (h : lo ≤ hi) (p : 0 ≤ tol) (ord : s ≤ e) :
    cut s lo hi tol ≤ cut e lo hi tol := by grind [cut]

omit [DecidableLT F] in
theorem cut_displacement {lo hi tol : F} (h : lo ≤ hi) (p : 0 ≤ tol) (t : F) :
    let x := greater lo (lesser t hi)
    x - tol ≤ cut t lo hi tol ∧ cut t lo hi tol ≤ x + tol := by grind [cut, lesser, greater]

-- A clamped root outside the overlap can only introduce an empty cell on that side.
omit [DecidableLT F] in
theorem cut_left {lo hi tol s t : F} (p : 0 ≤ tol) (active : lo < cut s lo hi tol)
    (ht : t ≤ cut s lo hi tol) : t - s ≤ tol := by grind [cut]

omit [DecidableLT F] in
theorem cut_right {lo hi tol s t : F} (p : 0 ≤ tol) (active : cut s lo hi tol < hi)
    (ht : cut s lo hi tol ≤ t) : s - t ≤ tol := by grind [cut]

def snapped (lo hi s e tol : F) (a b : C) :=
  let x := cut s lo hi tol
  let y := cut e lo hi tol
  (if lo < x then [Piece.mk x a] else []) ++
  (if x < y then [Piece.mk y b] else []) ++
  (if y < hi then [Piece.mk hi a] else [])

variable {lo hi s e tol : F} {a b : C}

theorem snapped_ok {Q : F → C → Prop} (h : lo ≤ hi) (p : 0 ≤ tol) (ord : s ≤ e)
    (outer : ∀ t, lo ≤ t → t ≤ hi → t - s ≤ tol ∨ e - t ≤ tol → Q t a)
    (inner : ∀ t, lo ≤ t → t ≤ hi → s - t ≤ tol → t - e ≤ tol → Q t b) :
    Covers True Q hi lo (snapped lo hi s e tol a b) := by
  have x := cut_bounds h p s
  have y := cut_bounds h p e
  have xy := cut_mono h p ord
  unfold snapped
  dsimp only
  apply Covers.append (mid := cut e lo hi tol)
  · apply Covers.append (mid := cut s lo hi tol)
    · split
      next hx =>
        exact .cons ⟨x.1, fun _ => hx⟩ (fun t l r => outer t l (le_trans r x.2) (.inl (cut_left p hx r))) .nil
      next hx => rw [← le_antisymm x.1 (not_lt.mp hx)]; exact .nil
    · split
      next hxy =>
        refine .cons ⟨xy, fun _ => hxy⟩ (fun t l r => inner t (le_trans x.1 l) (le_trans r y.2) ?_ ?_) .nil
        · exact cut_right p (lt_of_lt_of_le hxy y.2) l
        · exact cut_left p (lt_of_le_of_lt x.1 hxy) r
      next hxy => rw [le_antisymm xy (not_lt.mp hxy)]; exact .nil
  · split
    next hy =>
      exact .cons ⟨y.2, fun _ => hy⟩ (fun t l r => outer t (le_trans y.1 l) r (.inr (cut_right p hy l))) .nil
    next hy => rw [le_antisymm y.2 (not_lt.mp hy)]; exact .nil

-- Reduction keeps a real input contact whose support is within a one-sided error budget.
def Near (v : F → C → F) (A : Source F C) (err t : F) (c : C) : Prop :=
  A t c ∧ ∀ d, A t d → v t d ≤ v t c + err

variable {v : F → C → F} {A B : Source F C} {err cost d : F}

omit [DecidableLE F] [DecidableLT F] in
theorem near_left {t : F} (ha : Near v A err t a) (hb : Near v B err t b)
    (nn : 0 ≤ cost) (ord : v t b ≤ v t a + cost) : Near v (union A B) (err + cost) t a := by
  refine ⟨.inl ha.1, ?_⟩
  rintro c (hc | hc)
  · have := ha.2 c hc; grind
  · have := hb.2 c hc; grind

omit [DecidableLE F] [DecidableLT F] in
theorem near_right {t : F} (ha : Near v A err t a) (hb : Near v B err t b)
    (nn : 0 ≤ cost) (ord : v t a ≤ v t b + cost) : Near v (union A B) (err + cost) t b := by
  refine ⟨.inr hb.1, ?_⟩
  rintro c (hc | hc)
  · have := ha.2 c hc; grind
  · have := hb.2 c hc; grind

-- Lipschitz estimate for the support difference, based at an exact crossing.
def AtRoot (v : F → C → F) (a b : C) (d x : F) := ∀ t δ, 0 ≤ δ → t - x ≤ δ → x - t ≤ δ →
    v t a ≤ v t b + d*δ ∧ v t b ≤ v t a + d*δ

omit [DecidableLE F] [DecidableLT F] in
theorem at_root {n : F → Vec F} {p q : Disc F} {x : F} (pos : 0 ≤ d)
    (dist : d*d = (q.c.x-p.c.x)*(q.c.x-p.c.x) + (q.c.y-p.c.y)*(q.c.y-p.c.y))
    (chord : ∀ t δ, 0 ≤ δ → t - x ≤ δ → x - t ≤ δ →
      ((n t).x-(n x).x)*((n t).x-(n x).x) + ((n t).y-(n x).y)*((n t).y-(n x).y) ≤ δ*δ)
    (hit : support n x p = support n x q) : AtRoot (support n) p q d x := by
  intro t δ nn lt rt
  let a := q.c.x-p.c.x
  let b := q.c.y-p.c.y
  let u := (n t).x-(n x).x
  let w := (n t).y-(n x).y
  have chord' := chord t δ nn lt rt
  have bd := OrderedRing.mul_le_mul_of_nonneg_left chord' (square_nonneg d)
  have perp := square_nonneg (a*w-b*u)
  have proj : (a*u+b*w)*(a*u+b*w) + (a*w-b*u)*(a*w-b*u) = d*d*(u*u+w*w) := by grind
  have eq : d*d*(δ*δ) = (d*δ)*(d*δ) := by grind
  have proj' : (a*u+b*w)*(a*u+b*w) ≤ (d*δ)*(d*δ) := by grind
  have pos' := OrderedRing.mul_nonneg pos nn
  have upper := square_bound proj' pos'
  have lower := square_bound (x := -(a*u+b*w)) (by grind) pos'
  have diff : support n t q - support n t p = a*u+b*w := by unfold support at *; grind
  grind

omit [DecidableLE F] [DecidableLT F] in
theorem approx_containment {x y a b r : F} (unit : x*x+y*y=1) (pos : 0 ≤ d) (dist : d*d=a*a+b*b) :
    (d-r ≤ cost → a*x+b*y ≤ r+cost) ∧ (d+r ≤ cost → r ≤ a*x+b*y+cost) := by
  have h := (projection_bound (a := a) (b := b) unit (le_of_eq dist.symm)).1 pos
  have h' := (projection_bound (a := -a) (b := -b) (r := d) unit (by grind)).1 pos
  have eq : -a*x + -b*y = -(a*x+b*y) := by grind
  grind

-- s and e are ordered after the seam swap; a and b are the outer and inner contacts.
structure Window (v : F → C → F) (a b : C) (lo hi s e d : F) : Prop where
  ord : s ≤ e
  pos : 0 < d
  outer : ∀ t, lo ≤ t → t ≤ hi → t ≤ s ∨ e ≤ t → v t b ≤ v t a
  inner : ∀ t, lo ≤ t → t ≤ hi → s ≤ t → t ≤ e → v t a ≤ v t b
  atStart : AtRoot v a b d s
  atStop : AtRoot v a b d e

omit [DecidableLE F] [DecidableLT F] in
theorem Window.loss {s e : F} (h : Window v a b lo hi s e d) (n : 0 ≤ tol) (bd : d*tol ≤ cost)
    (t : F) (l : lo ≤ t) (r : t ≤ hi) :
    (t - s ≤ tol ∨ e - t ≤ tol → v t b ≤ v t a + cost) ∧
    (s - t ≤ tol → t - e ≤ tol → v t a ≤ v t b + cost) := by
  have nn := OrderedRing.mul_nonneg (le_of_lt h.pos) n
  have hs := h.atStart t _ n
  have he := h.atStop t _ n
  have i := h.inner t l r
  have o := h.outer t l r
  grind

theorem snapped_loss {Q : F → C → Prop} (h : Window v a b lo hi s e d) (n : 0 ≤ tol)
    (bd : d*tol ≤ cost) (le : lo ≤ hi)
    (left : ∀ t, lo ≤ t → t ≤ hi → v t b ≤ v t a + cost → Q t a)
    (right : ∀ t, lo ≤ t → t ≤ hi → v t a ≤ v t b + cost → Q t b) :
    Covers True Q hi lo (snapped lo hi s e tol a b) :=
  snapped_ok le n h.ord (fun t l r o => left t l r ((h.loss n bd t l r).1 o))
    (fun t l r u w => right t l r ((h.loss n bd t l r).2 u w))

omit [DecidableLT F] in
theorem tolerance {r₁ r₂ : F} (dp : 0 < d) (nn : 0 ≤ cost) :
    let tol := cost / greater (greater d r₁) r₂
    0 ≤ tol ∧ d*tol ≤ cost ∧ r₁*tol ≤ cost ∧ r₂*tol ≤ cost := by
  let m := greater (greater d r₁) r₂
  have hm : 0 < m := by grind [greater]
  have eq : m*(cost/m) = cost := by grind
  have pos : 0 ≤ cost/m := by apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hm).mp; grind
  have bound (r : F) (h : r ≤ m) : r*(cost/m) ≤ cost := by
    have := OrderedRing.mul_le_mul_of_nonneg_right h pos
    grind
  exact ⟨pos, bound d (by grind [greater]), bound r₁ (by grind [greater]), bound r₂ (by grind [greater])⟩

-- No snapping on a full turn. Otherwise intersect the two error budgets.
omit [DecidableLT F] in
theorem tangent_tolerance {r₁ r₂ length : F} (full : Bool) (dp : 0 < d)
    (rp : 0 ≤ r₁) (sp : 0 ≤ r₂) (lp : 0 < length) (nn : 0 ≤ cost) (en : 0 ≤ err) :
    let tol := if full then 0 else lesser (err / length) (cost / greater (greater d r₁) r₂)
    0 ≤ tol ∧ length*tol ≤ err ∧ d*tol ≤ cost ∧ r₁*tol ≤ cost ∧ r₂*tol ≤ cost := by
  let cap := cost / greater (greater d r₁) r₂
  let tol := if full then 0 else lesser (err / length) cap
  have small : 0 ≤ err / length := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left lp).mp
    grind
  have lim : 0 ≤ cap ∧ d*cap ≤ cost ∧ r₁*cap ≤ cost ∧ r₂*cap ≤ cost := tolerance dp nn
  have low : 0 ≤ tol := by unfold tol; cases full <;> grind [lesser]
  have hi : tol ≤ cap := by unfold tol; cases full <;> grind [lesser]
  have lin : tol ≤ err / length := by unfold tol; cases full <;> grind [lesser]
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left lin (le_of_lt lp)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hi (le_of_lt dp)
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hi rp
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left hi sp
  change 0 ≤ tol ∧ length*tol ≤ err ∧ d*tol ≤ cost ∧ r₁*tol ≤ cost ∧ r₂*tol ≤ cost
  grind

#print axioms tangent_tolerance

-- Distance from the unsnapped, clipped contact, not from an out-of-cell root.
omit [DecidableLT F] in
theorem contact_displacement {n : F → Vec F} {r : F} (h : lo ≤ hi) (nn : 0 ≤ tol)
    (rp : 0 ≤ r) (bound : r*tol ≤ cost)
    (chord : ∀ x t δ, 0 ≤ δ → t - x ≤ δ → x - t ≤ δ →
      ((n t).x-(n x).x)*((n t).x-(n x).x) + ((n t).y-(n x).y)*((n t).y-(n x).y) ≤ δ*δ) (t : F) :
    let x := greater lo (lesser t hi)
    let y := cut t lo hi tol
    let dx := r*((n y).x-(n x).x)
    let dy := r*((n y).y-(n x).y)
    dx*dx + dy*dy ≤ cost*cost := by
  have disp := cut_displacement h nn t
  let x := greater lo (lesser t hi)
  let y := cut t lo hi tol
  have near := chord x y tol nn (by grind) (by grind)
  have sq := OrderedRing.mul_le_mul_of_nonneg_left near (square_nonneg r)
  have nonneg := OrderedRing.mul_nonneg rp nn
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left bound nonneg
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right bound (le_trans nonneg bound)
  have eq : r*r*(tol*tol) = r*tol*(r*tol) := by grind
  let u := (n y).x-(n x).x
  let w := (n y).y-(n x).y
  have eq2 : r*u*(r*u) + r*w*(r*w) = r*r*(u*u+w*w) := by grind
  dsimp only
  grind

#print axioms tolerance
#print axioms contact_displacement

-- Each comparison has its own error and center distance, independent of the input order.
structure Policy (F C : Type) where
  cmp : Classify F C
  cost : C → C → F
  dist : C → C → F
  tol : C → C → F

def Policy.Valid (pol : Policy F C) (v : F → C → F) (z : Cell F C) :=
  let c := pol.cost z.a z.b
  let d := pol.dist z.a z.b
  0 ≤ c ∧ match pol.cmp z.a z.b with
  | .first => ∀ t, z.l ≤ t → t ≤ z.r → v t z.b ≤ v t z.a + c
  | .second => ∀ t, z.l ≤ t → t ≤ z.r → v t z.a ≤ v t z.b + c
  | .roots x y => 0 ≤ pol.tol z.a z.b ∧ d*pol.tol z.a z.b ≤ c ∧
      if y < x then Window v z.b z.a z.l z.r y x d else Window v z.a z.b z.l z.r x y d

def write (pol : Policy F C) (z : Cell F C) : List (Piece F C) :=
  match pol.cmp z.a z.b with
  | .first => [⟨z.r, z.a⟩]
  | .second => [⟨z.r, z.b⟩]
  | .roots x y =>
    let tol := pol.tol z.a z.b
    if y < x then snapped z.l z.r y x tol z.b z.a else snapped z.l z.r x y tol z.a z.b

variable {pol : Policy F C} {strict : Prop}

omit [DecidableLE F] [DecidableLT F] in
theorem relax {t : F} (h : Near v A err t a) (le : err ≤ cost) : Near v A cost t a := by
  refine ⟨h.1, fun c hc => ?_⟩
  have := h.2 c hc; grind

omit [DecidableLE F] [DecidableLT F] [OrderedRing F] [LawfulOrderLT F] [IsLinearOrder F] [Field F] in
theorem Covers.weaken {Q : F → C → Prop} {xs : List (Piece F C)} (h : Covers True Q hi lo xs) :
    Covers strict Q hi lo xs := by
  induction h with
  | nil => exact .nil
  | cons step ok _ ih => exact .cons ⟨step.1, fun _ => step.2 trivial⟩ ok ih

theorem write_loss {z : Cell F C} (hv : pol.Valid v z) (le : pol.cost z.a z.b ≤ cost)
    (pos : Step strict z.l z.r)
    (ha : ∀ t, z.l ≤ t → t ≤ z.r → Near v A err t z.a) (hb : ∀ t, z.l ≤ t → t ≤ z.r → Near v B err t z.b) :
    Covers strict (Near v (union A B) (err + cost)) z.r z.l (write pol z) := by
  have nn := hv.1
  have h := hv.2
  have L := fun t l r ord => relax (near_left (ha t l r) (hb t l r) nn ord) (cost := err + cost) (by grind)
  have R' := fun t l r ord => relax (near_right (ha t l r) (hb t l r) nn ord) (cost := err + cost) (by grind)
  unfold write
  cases hc : pol.cmp z.a z.b with
  | first =>
    simp only [hc] at h
    exact .cons pos (fun t l r => L t l r (h t l r)) .nil
  | second =>
    simp only [hc] at h
    exact .cons pos (fun t l r => R' t l r (h t l r)) .nil
  | roots x y =>
    simp only
    suffices cov : Covers True (Near v (union A B) (err + cost)) z.r z.l (write pol z) by
      unfold write at cov
      simp only [hc] at cov
      exact cov.weaken
    unfold write
    simp only [hc]
    split
    next wrap =>
      simp only [hc, ite_eq_left wrap] at h
      exact snapped_loss h.2.2 h.1 h.2.1 pos.1 R' L
    next plain =>
      simp only [hc, ite_eq_right plain] at h
      exact snapped_loss h.2.2 h.1 h.2.1 pos.1 L R'

-- Zero is the budget of an unpaired tail. Every overlap at this level is charged at most once.
def peak (pol : Policy F C) (zs : List (Cell F C)) :=
  zs.foldr (fun z m => greater (pol.cost z.a z.b) m) 0

def level (pol : Policy F C) (lo : F) : List (Node F C) → F
  | x :: y :: rest => greater (peak pol (overlaps lo x.pieces y.pieces)) (level pol lo rest)
  | _ => 0

omit [DecidableLT F] in
theorem peak_le {zs : List (Cell F C)} (h : peak pol zs ≤ cost) :
    ∀ z ∈ zs, pol.cost z.a z.b ≤ cost := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [peak, List.foldr_cons] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · grind [greater]
    · apply ih _ _ hmem
      unfold peak; grind [greater]

theorem level_nn (pol : Policy F C) (lo : F) (xs : List (Node F C)) : 0 ≤ level pol lo xs := by
  induction xs using pair.induct with
  | case1 a b rest ih => rw [level]; grind [greater]
  | case2 xs h => rw [level]; exact le_refl _; exact h

variable [DecidableEq C]

def combine (pol : Policy F C) (lo : F) (x y : Node F C) : Node F C :=
  ⟨union x.src y.src, coalesce ((overlaps lo x.pieces y.pieces).flatMap (write pol))⟩

def Accurate (strict : Prop) (v : F → C → F) (lo hi err : F) (xs : List (Node F C)) : Prop :=
  ∀ x ∈ xs, Covers strict (Near v x.src err) hi lo x.pieces

omit [DecidableEq C] [DecidableLE F] [DecidableLT F] [OrderedRing F] [LawfulOrderLT F] [IsLinearOrder F] in
theorem acc_cons {x : Node F C} {xs : List (Node F C)} :
    Accurate strict v lo hi err (x :: xs) ↔
    Covers strict (Near v x.src err) hi lo x.pieces ∧ Accurate strict v lo hi err xs := by simp [Accurate]

def levelOK (pol : Policy F C) (v : F → C → F) (lo : F) : List (Node F C) → Prop
  | x :: y :: rest => (∀ z ∈ overlaps lo x.pieces y.pieces, pol.Valid v z) ∧ levelOK pol v lo rest
  | _ => True

theorem level_loss {xs : List (Node F C)} (h : Accurate strict v lo hi err xs)
    (ok : levelOK pol v lo xs) (le : level pol lo xs ≤ cost) :
    Accurate strict v lo hi (err + cost) (pair (combine pol lo) xs) := by
  induction xs using pair.induct with
  | case1 a b rest ih =>
    rw [acc_cons, acc_cons] at h
    rw [levelOK] at ok
    rw [level] at le
    rw [pair, acc_cons]
    have peakBound : peak pol (overlaps lo a.pieces b.pieces) ≤ cost := by grind [greater]
    refine ⟨coalesce_ok (sweep_ok h.1 h.2.1 ?_), ih h.2.2 ok.2 (by grind [greater])⟩
    exact fun z hz => write_loss (ok.1 z hz) (peak_le peakBound z hz)
  | case2 xs small =>
    have nn := le_trans (level_nn pol lo xs) le
    rw [pair]
    · exact fun x hx => (h x hx).map (fun _ _ near => relax near (by grind))
    · exact small

-- Geometric premises for one actual comparison. No assumption about the winning contact.
def Chord (n : F → Vec F) : Prop := ∀ x t δ, 0 ≤ δ → t - x ≤ δ → x - t ≤ δ →
  ((n t).x-(n x).x)*((n t).x-(n x).x) + ((n t).y-(n x).y)*((n t).y-(n x).y) ≤ δ*δ

def Geometry (n : F → Vec F) (u w : F) (pol : Policy F (Disc F)) (z : Cell F (Disc F)) :=
  let a := z.b.c.x - z.a.c.x
  let b := z.b.c.y - z.a.c.y
  let r := z.a.r - z.b.r
  let d := pol.dist z.a z.b
  let c := pol.cost z.a z.b
  u ≤ z.l ∧ z.r ≤ w ∧ 0 ≤ c ∧ 0 ≤ d ∧ d*d = a*a+b*b ∧
    match pol.cmp z.a z.b with
    | .first => d-r ≤ c
    | .second => d+r ≤ c
    | .roots s e => 0 ≤ pol.tol z.a z.b ∧ d*pol.tol z.a z.b ≤ c ∧ u ≤ s ∧ s ≤ w ∧ u ≤ e ∧ e ≤ w ∧ ∃ k, Tangents a b r (d*d) k (n s) (n e)

omit [DecidableLE F] [DecidableLT F] in
theorem endpoints {a b r k : F} {x y : Vec F} (h : Tangents a b r d k x y) :
    a*x.x+b*x.y=r ∧ a*y.x+b*y.y=r := by
  obtain ⟨dist, dpos, kpos, sx, sy, ex, ey⟩ := h
  have : d*(a*x.x+b*x.y) = d*r := by grind
  have : d*(a*y.x+b*y.y) = d*r := by grind
  grind

omit [DecidableLE F] in
theorem geometry_valid {n : F → Vec F} {u w : F} {gp : Policy F (Disc F)} {z : Cell F (Disc F)}
    (turn : Turn n u w) (chord : Chord n) (geo : Geometry n u w gp z) : gp.Valid (support n) z := by
  obtain ⟨low, high, nn, nnD, dist, dec⟩ := geo
  let p := z.a
  let q := z.b
  let a := q.c.x - p.c.x
  let b := q.c.y - p.c.y
  let r := p.r - q.r
  let d := gp.dist p q
  let c := gp.cost p q
  have diff (t : F) : support n t q - support n t p = a*(n t).x + b*(n t).y - r := by unfold support; grind
  refine ⟨nn, ?_⟩
  cases hd : gp.cmp z.a z.b with
  | first =>
    simp only [hd] at dec
    intro t l h
    have unit := turn.unit t (le_trans low l) (le_trans h high)
    have cmp := (approx_containment (r := r) (cost := c) unit nnD dist).1 dec
    have := diff t
    grind
  | second =>
    simp only [hd] at dec
    intro t l h
    have unit := turn.unit t (le_trans low l) (le_trans h high)
    have cmp := (approx_containment (r := r) (cost := c) unit nnD dist).2 dec
    have := diff t
    grind
  | roots s e =>
    simp only [hd] at dec
    obtain ⟨tn, tb, ls, sr, le, er, k, tg⟩ := dec
    have pos : 0 < d := by have := tg.dpos; grind
    have hits := endpoints tg
    have hs : support n s p = support n s q := by have := diff s; grind
    have he : support n e p = support n e q := by have := diff e; grind
    have hs' := at_root nnD dist (chord s) hs
    have he' := at_root nnD dist (chord e) he
    have left (t : F) (ge : 0 ≤ side (n s) (n e) (n t)) : support n t q ≤ support n t p := by
      have := (chord_sign tg (n t)).1 ge
      have := diff t
      grind
    have right (t : F) (lt : side (n s) (n e) (n t) ≤ 0) : support n t p ≤ support n t q := by
      have := (chord_sign tg (n t)).2 lt
      have := diff t
      grind
    simp only
    refine ⟨tn, tb, ?_⟩
    split
    next wrap =>
      refine ⟨le_of_lt wrap, pos, ?_, ?_, fun t δ h x y => (he' t δ h x y).symm,
        fun t δ h x y => (hs' t δ h x y).symm⟩
      · intro t l h out
        have ord := orientation turn le (le_of_lt wrap) sr (le_trans low l) (le_trans h high)
        have := ord.1 out
        apply right t
        have eq : side (n s) (n e) (n t) = -side (n e) (n s) (n t) := by unfold side; grind
        grind
      · intro t l h w1 w2
        have ord := orientation turn le (le_of_lt wrap) sr (le_trans low l) (le_trans h high)
        have := ord.2 w1 w2
        apply left t
        have eq : side (n s) (n e) (n t) = -side (n e) (n s) (n t) := by unfold side; grind
        grind
    next plain =>
      have ord := not_lt.mp plain
      refine ⟨ord, pos, ?_, ?_, hs', he'⟩
      · intro t l h out
        exact left t ((orientation turn ls ord er (le_trans low l) (le_trans h high)).1 out)
      · intro t l h w1 w2
        exact right t ((orientation turn ls ord er (le_trans low l) (le_trans h high)).2 w1 w2)

#print axioms geometry_valid

-- The list records just one maximum per pairing round, not per pair or crossing.
def charges (pol : Policy F C) (lo : F) (xs : List (Node F C)) : List F :=
  match xs with
  | x :: y :: rest => level pol lo xs :: charges pol lo (combine pol lo x y :: pair (combine pol lo) rest)
  | _ => []
termination_by xs.length
decreasing_by have := pair_length (combine pol lo) rest; simp only [List.length_cons]; omega

def calibrated (pol : Policy F C) (v : F → C → F) (lo : F) (xs : List (Node F C)) : Prop :=
  match xs with
  | x :: y :: rest => levelOK pol v lo xs ∧ calibrated pol v lo (combine pol lo x y :: pair (combine pol lo) rest)
  | _ => True
termination_by xs.length
decreasing_by have := pair_length (combine pol lo) rest; simp only [List.length_cons]; omega

omit [IsLinearOrder F] [LawfulOrderLT F] [OrderedRing F] in
theorem combine_sources (xs : List (Node F C)) (t : F) (c : C) :
    allSrc (pair (combine pol lo) xs) t c ↔ allSrc xs t c := by
  induction xs using pair.induct with
  | case1 a b rest ih =>
    rw [pair]
    simp [allSrc, combine, union, _root_.or_assoc] at ih ⊢
    rw [ih]
  | case2 xs small => rw [pair]; exact small

theorem reduction_loss {xs : List (Node F C)} (h : Accurate strict v lo hi err xs)
    (ok : calibrated pol v lo xs) (ne : xs ≠ []) : ∃ result,
    reduce (combine pol lo) xs = some result ∧
    Covers strict (Near v (allSrc xs) (err + (charges pol lo xs).sum)) hi lo result.pieces := by
  induction xs using reduce.induct (combine pol lo) generalizing err with
  | case1 => exact absurd rfl ne
  | case2 a =>
    refine ⟨a, by rw [reduce], (h a (.head _)).map ?_⟩
    intro t c near
    rw [charges]
    · have eq : err + ([] : List F).sum = err := by simp only [List.sum_nil]; grind
      rw [eq]
      simpa [Near, allSrc] using near
    · simp
  | case3 a b rest ih =>
    rw [calibrated] at ok
    have hv := level_loss h ok.1 (le_refl _)
    rw [pair] at hv
    obtain ⟨result, out, cov⟩ := ih hv ok.2 (by simp)
    refine ⟨result, by rw [reduce]; exact out, cov.map ?_⟩
    intro t c near
    have same := combine_sources (pol := pol) (lo := lo) (a :: b :: rest) t
    rw [pair] at same
    rw [charges, List.sum_cons]
    refine ⟨(same c).mp near.1, ?_⟩
    intro d hd
    have := near.2 d ((same d).mpr hd)
    grind

theorem total_loss {xs : List (Node F C)} (h : Valid strict v lo hi xs)
    (ok : calibrated pol v lo xs) (ne : xs ≠ []) (pos : lo < hi) (t : F) (l : lo ≤ t) (r : t ≤ hi) :
    ∃ result c, reduce (combine pol lo) xs = some result ∧ lookup t result.pieces = some c ∧
      allSrc xs t c ∧ ∀ d, allSrc xs t d → v t d ≤ v t c + (charges pol lo xs).sum := by
  have initial : Accurate strict v lo hi 0 xs := by
    intro a ha
    apply (h a ha).map
    intro u b best
    refine ⟨best.1, fun c hc => ?_⟩
    have := best.2 c hc
    grind
  obtain ⟨result, out, cover⟩ := reduction_loss initial ok ne
  obtain ⟨c, got, near⟩ := lookup_ok cover pos t l r
  refine ⟨result, c, out, got, near.1, fun d hd => ?_⟩
  have := near.2 d hd
  grind

#print axioms cut_bounds
#print axioms cut_mono
#print axioms cut_displacement
#print axioms snapped_ok
#print axioms at_root
#print axioms approx_containment
#print axioms snapped_loss
#print axioms write_loss
#print axioms level_loss
#print axioms reduction_loss
#print axioms total_loss

-- A sharper size bound: k rounds suffice exactly when there are at most 2^k inputs.
theorem pair_count {α : Type} (op : α → α → α) (xs : List α) :
    (pair op xs).length = (xs.length + 1) / 2 := by
  induction xs using pair.induct with
  | case1 a b rest ih => simp only [pair, List.length_cons]; omega
  | case2 xs small =>
    cases xs with
    | nil => simp [pair]
    | cons x xs => cases xs with
      | nil => simp [pair]
      | cons y ys => exact (small x y ys rfl).elim

omit [IsLinearOrder F] [LawfulOrderLT F] [OrderedRing F] in
theorem charge_count (pol : Policy F C) (lo : F) (xs : List (Node F C)) (k : Nat) :
    (charges pol lo xs).length ≤ k ↔ xs.length ≤ 2^k := by
  induction xs using reduce.induct (combine pol lo) generalizing k with
  | case1 =>
    rw [charges]
    · simp
    · simp
  | case2 a =>
    rw [charges]
    · have := Nat.pow_le_pow_right (n := 2) (i := 0) (j := k) (by decide) (Nat.zero_le _)
      simp at this
      simp [this]
    · simp
  | case3 a b rest ih =>
    rw [charges, List.length_cons]
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.succ_le_succ_iff, ih k, Nat.pow_succ, List.length_cons, pair_count, List.length_cons, List.length_cons]
      omega

#print axioms charge_count

-- Consecutive convex boundary edges with CCW sweeps a and b, corner turn g.
-- A line has sweep zero. The two chords turn through g + (a+b)/2.
-- OCCT uses tangents at 1/11 of each edge, so their turn is g + (10*a+b)/11.
-- Work in scaled angles, with p a half turn. A strictly smaller first sweep
-- also resolves two opposite chords, as on a lens with unequal arcs.
omit [DecidableLE F] [DecidableLT F] in
theorem tangent_turn {a b g p : F} (an : 0 ≤ a) (ord : a ≤ b) (gn : 0 ≤ g)
    (convex : 2*g+a+b ≤ 2*p) (pos : 0 < 2*g+a+b) :
    0 < 11*g+10*a+b ∧ 2*(11*g+10*a+b) ≤ 11*(2*g+a+b) ∧
    11*g+10*a+b ≤ 11*p ∧ (11*g+10*a+b = 11*p ↔ a = b ∧ 2*g+a+b = 2*p) := by
  grind

#print axioms tangent_turn

-- For two sampled directions, testing both orders is independent of how the
-- endpoints were joined. The parallel case is left to the plane of the arc.
omit [DecidableLE F] [DecidableLT F] in
theorem sampled_lens (a b : Vec F) (eps : F) (nn : 0 ≤ eps) :
    let ab := a.x*b.y - a.y*b.x
    let ba := b.x*a.y - b.y*a.x
    (eps < ab ∧ ba < -eps) ∨ (eps < ba ∧ ab < -eps) ∨
    (-eps ≤ ab ∧ ab ≤ eps ∧ -eps ≤ ba ∧ ba ≤ eps) := by
  grind

-- Model the circular shift by moving the i-element prefix to the back.
def startAt {α : Type} (xs : List α) (i : Nat) := xs.drop i ++ xs.take i

theorem start_at_pair {α : Type} (pre post : List α) (a b : α) :
    startAt (pre ++ a :: b :: post) pre.length = a :: b :: (post ++ pre) := by
  simp [startAt]

theorem start_at_seam {α : Type} (mid : List α) (a b : α) :
    startAt ((b :: mid) ++ [a]) (b :: mid).length = a :: b :: mid := by
  unfold startAt
  rw [List.drop_left, List.take_left]
  rfl

#print axioms sampled_lens
#print axioms start_at_pair
#print axioms start_at_seam
end Hull
