import ChainCertificate
import PlacementLabels

open Set MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace MoserWorm.GlobalStrict.Four

/-- Closed endpoint bounds suffice for a weak projection order. -/
theorem abscissa_le_of_bounds (d p q : Plane) {hi lo : ℝ}
    (hp : abscissa d p ≤ hi) (hb : hi ≤ lo) (hq : lo ≤ abscissa d q) :
    abscissa d p ≤ abscissa d q :=
  hp.trans (hb.trans hq)

/-- The data carried by one row of an integer certificate. Each path lists its
successor labels, including the final label. -/
structure LabelRow where
  directionX : ℤ
  directionY : ℤ
  start : Fin 13
  finish : Fin 13
  lower : List (Fin 13)
  upper : List (Fin 13)

def LabelRow.direction (row : LabelRow) : Plane :=
  ⟨row.directionX, row.directionY⟩

def OrderedLabels (p : Placement) (d : Plane) (z : Fin 13) :
    Fin 13 → List (Fin 13) → Prop
  | a, [] => a = z
  | a, b :: bs =>
    abscissa d (labeledVertex p a) ≤ abscissa d (labeledVertex p b) ∧
      OrderedLabels p d z b bs

theorem ascending_of_orderedLabels {p : Placement} {d : Plane}
    {a z : Fin 13} {rest : List (Fin 13)} (h : OrderedLabels p d z a rest) :
    Ascending (placementHull p) d (labeledVertex p a) (labeledVertex p z)
      (rest.map (labeledVertex p)) := by
  induction rest generalizing a with
  | nil =>
    have eq : a = z := h
    subst z
    exact Ascending.stop _ (labeledVertex_mem_hull p a)
  | cons b bs ih =>
    exact Ascending.next (labeledVertex_mem_hull p a) h.1 (ih h.2)

def LabelRow.Ordered (p : Placement) (row : LabelRow) : Prop :=
  row.direction ≠ 0 ∧ OrderedLabels p row.direction row.finish row.start row.lower ∧
    OrderedLabels p row.direction row.finish row.start row.upper

def LabelRow.realize {p : Placement} (row : LabelRow) (h : row.Ordered p) :
    ChainRow (placementHull p) where
  direction := row.direction
  direction_ne_zero := h.1
  start := labeledVertex p row.start
  finish := labeledVertex p row.finish
  lower := row.lower.map (labeledVertex p)
  upper := row.upper.map (labeledVertex p)
  lower_ordered := ascending_of_orderedLabels h.2.1
  upper_ordered := ascending_of_orderedLabels h.2.2

def LabelRow.area (p : Placement) (row : LabelRow) : ℝ :=
  (turnSum (labeledVertex p row.start) (row.lower.map (labeledVertex p)) -
    turnSum (labeledVertex p row.start) (row.upper.map (labeledVertex p))) / 2

theorem LabelRow.area_le (quad : QuadAreaSound) {p : Placement} {row : LabelRow}
    (h : row.Ordered p) : ENNReal.ofReal (row.area p) ≤ placementVolume p :=
  (row.realize h).le_volume quad (convex_convexHull ℝ _)

theorem weightedLabelRows_lt_placementVolume (quad : QuadAreaSound) {ι : Type*}
    (p : Placement) (indices : Finset ι) (rows : ι → LabelRow) (weight : ι → ℝ)
    (hw : ∀ i ∈ indices, 0 ≤ weight i) (hs : 0 < ∑ i ∈ indices, weight i)
    (hord : ∀ i ∈ indices, (rows i).Ordered p) {target : ℝ} (ht : 0 ≤ target)
    (certificate : target * (∑ i ∈ indices, weight i) <
      ∑ i ∈ indices, weight i * (rows i).area p) :
    ENNReal.ofReal target < placementVolume p :=
  ofReal_lt_of_weightedArea indices weight (fun i => (rows i).area p)
    ht hw hs (fun i hi => LabelRow.area_le quad (hord i hi)) certificate

end MoserWorm.GlobalStrict.Four

#print axioms MoserWorm.GlobalStrict.Four.weightedLabelRows_lt_placementVolume

