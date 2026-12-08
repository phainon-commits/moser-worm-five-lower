import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0770Block0010
import Cloud.Route.Crop.Target0770
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0770Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((770,4823,6,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-710296204013828),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((770,4823,7,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-961884573021313),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((770,4843,4,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-52879465384733),(-5439393586742557,0),(0,2152720621883097)]),((770,4843,6,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-484499409640339),(-5439393586742557,0),(0,2152720621883097)]),((770,4843,7,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-614159123776246),(-5439393586742557,0),(0,2152720621883097)]),((770,4843,8,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-1629645899850493),(-5439393586742557,0),(0,2152720621883097)]),((770,4854,0,0),[(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-1425573028927558),(-2719696793371279,0),(0,2152720621883097)]),((770,4854,1,0),[(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-1425525470915493),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((770,4854,2,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-308347415255220),(-5439393586742557,0),(0,2152720621883097)]),((770,4854,3,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-1313204255056992),(-5439393586742557,0),(0,2152720621883097)]),((770,4854,4,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-1731856714689532),(-5439393586742557,0),(0,2152720621883097)]),((770,4872,0,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,1768559438007110),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-580855544963796),(-2719696793371279,0),(2152720621883097,2690900777353871)]),((770,4872,1,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,1768559438007110),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-958132534099758),(-5439393586742557,-2719696793371279),(2152720621883097,2690900777353871)]),((770,4872,2,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-769567177989726),(-5439393586742557,0),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0770.rows batchQueries = true := by native_decide
theorem linksP770L4823S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4823S6O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4823S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP770L4823S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4823S7O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4823S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP770L4843S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4843S4O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4843S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP770L4843S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4843S6O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4843S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP770L4843S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4843S7O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4843S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP770L4843S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4843S8O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4843S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP770L4843S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4843S9O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4843S9O0.localLedger at h
  simp at h
theorem linksP770L4843S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4843S10O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4843S10O0.localLedger at h
  simp at h
theorem linksP770L4854S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4854S0O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4854S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP770L4854S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4854S1O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4854S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP770L4854S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4854S2O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4854S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP770L4854S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4854S3O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4854S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP770L4854S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4854S4O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4854S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP770L4872S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4872S0O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4872S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP770L4872S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4872S1O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4872S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP770L4872S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4872S2O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4872S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0770Block0010
