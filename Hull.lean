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

def merge (cmp : Classify R C) (lo : R) (xs ys : List (Piece R C)) : List (Piece R C) :=
  match xs, ys with
  | x :: xt, y :: yt =>
    if x.stop < y.stop then
      emit cmp lo x.stop x.contact y.contact ++ merge cmp x.stop xt (y :: yt)
    else if y.stop < x.stop then
      emit cmp lo y.stop x.contact y.contact ++ merge cmp y.stop (x :: xt) yt
    else
      emit cmp lo x.stop x.contact y.contact ++ merge cmp x.stop xt yt
  | _, _ => []
termination_by xs.length + ys.length
decreasing_by all_goals simp <;> omega

theorem merge_ok (sound : Sound v cmp lo hi)
    {A B : Source R C} {xs ys : List (Piece R C)}
    (ha : Covers strict (Best v A) hi lo xs) (hb : Covers strict (Best v B) hi lo ys) :
    Covers strict (Best v (union A B)) hi lo (merge cmp lo xs ys) := by
  induction lo, xs, ys using merge.induct with
  | case1 lo x xt y yt xy ih =>
    rw [merge, ite_eq_left xy]
    cases ha with
    | cons lx ax tx =>
      have rest := ih (sound.restrict lx.1 (le_refl _)) tx (hb.trim lx.1 xy)
      cases hb with
      | cons _ by' _ =>
        apply Covers.append _ rest
        exact emit_ok (sound.restrict (le_refl _) tx.bounds) lx ax (fun t l r => by' t l (le_trans r (le_of_lt xy)))
  | case2 lo x xt y yt nxy yx ih =>
    rw [merge, ite_eq_right nxy, ite_eq_left yx]
    cases hb with
    | cons ly by' ty =>
      have rest := ih (sound.restrict ly.1 (le_refl _)) (ha.trim ly.1 yx) ty
      cases ha with
      | cons _ ax _ =>
        apply Covers.append _ rest
        exact emit_ok (sound.restrict (le_refl _) ty.bounds) ly (fun t l r => ax t l (le_trans r (le_of_lt yx))) by'
  | case3 lo x xt y yt nxy nyx ih =>
    rw [merge, ite_eq_right nxy, ite_eq_right nyx]
    have eq := eq_of_not_lt_of_not_gt nxy nyx
    cases ha with
    | cons lx ax tx =>
      cases hb with
      | cons _ by' ty =>
        rw [← eq] at by' ty
        exact (emit_ok (sound.restrict (le_refl _) tx.bounds) lx ax by').append (ih (sound.restrict lx.1 (le_refl _)) tx ty)
  | case4 lo xs ys empty =>
    cases ha with
    | nil => rw [merge]; exact .nil; exact empty
    | @cons _ x xt _ _ _ =>
      cases hb with
      | nil => rw [merge]; exact .nil; exact empty
      | @cons _ y yt _ _ _ => exact (empty x xt y yt rfl rfl).elim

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
