import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0770Block0009
import Cloud.Route.Crop.Target0770
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0770Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((770,4752,3,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-430294084525307),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((770,4752,4,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-389640631120989),(-2719696793371279,0),(0,2152720621883097)]),((770,4752,5,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-413803704129727),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((770,4752,6,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-351808232523256),(-2719696793371279,0),(0,2152720621883097)]),((770,4752,7,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1213356929302397),(-2719696793371279,0),(0,2152720621883097)]),((770,4752,8,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-1618830054985400),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((770,4752,9,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-1537732115199474),(-2719696793371279,0),(0,2152720621883097)]),((770,4752,10,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-8008311666029322,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((770,4752,11,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-8118626798469807,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]),((770,4752,12,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-8587376579781276,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((770,4752,14,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-726929979021543),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((770,4752,15,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-636999219358448),(-2719696793371279,0),(0,2152720621883097)]),((770,4752,16,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-1941973776600369),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((770,4752,17,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-1862247092828984),(-2719696793371279,0),(0,2152720621883097)]),((770,4823,4,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-115212887107242),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((770,4823,5,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-244391256514976),(-2719696793371279,-1359848396685640),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0770.rows batchQueries = true := by native_decide
theorem linksP770L4752S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4752S3O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4752S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP770L4752S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4752S4O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4752S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP770L4752S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4752S5O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4752S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP770L4752S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4752S6O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4752S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP770L4752S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4752S7O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4752S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP770L4752S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4752S8O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4752S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP770L4752S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4752S9O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4752S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP770L4752S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4752S10O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4752S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP770L4752S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4752S11O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4752S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP770L4752S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4752S12O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4752S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP770L4752S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4752S14O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4752S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP770L4752S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4752S15O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4752S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP770L4752S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4752S16O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4752S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP770L4752S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4752S17O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4752S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP770L4823S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4823S4O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4823S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP770L4823S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4823S5O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4823S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0770Block0009
