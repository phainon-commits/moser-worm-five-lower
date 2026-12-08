import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0786Block0001
import Cloud.Route.Crop.Target0786
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0786Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((786,831,3,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-1032155138727100),(1359848396685639,2719696793371278),(0,2152720621883097)]),((786,831,6,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-409707950484612),(1359848396685639,2719696793371278),(0,2152720621883097)]),((786,845,6,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-21013435573340),(1359848396685639,2719696793371278),(0,2152720621883097)]),((786,858,7,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-653142282150765),(1359848396685639,2719696793371278),(0,2152720621883097)]),((786,868,6,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-1359848396685640,0),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-375872586628162),(1359848396685639,2719696793371278),(0,2152720621883097)]),((786,868,7,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-1359848396685640,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-749494094018580),(1359848396685639,2719696793371278),(0,2152720621883097)]),((786,1532,7,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-176286021510029),(0,1359848396685639),(0,2152720621883097)]),((786,1532,8,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-412273200832362),(0,1359848396685639),(0,2152720621883097)]),((786,1532,9,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-983707935951640),(0,1359848396685639),(0,2152720621883097)]),((786,1576,3,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,-240414397900023),(0,2719696793371278),(0,2152720621883097)]),((786,1576,4,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,-40205255169402),(0,2719696793371278),(0,2152720621883097)]),((786,2014,0,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8596357117726223,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,3399620991714097),(0,1076360310941548)]),((786,2113,0,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(-8088805763177211,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(4079545190056917,4759469388399736),(0,1076360310941548)]),((786,2113,4,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8577584673327462,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,2152720621883097)]),((786,2113,5,0),[(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7649509523428745,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4920345443064792),(4079545190056917,5439393586742556),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0786.rows batchQueries = true := by native_decide
theorem linksP786L831S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L831S3O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L831S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP786L831S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L831S6O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L831S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP786L845S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L845S6O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L845S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP786L858S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L858S7O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L858S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP786L868S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L868S6O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L868S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP786L868S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L868S7O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L868S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP786L1532S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L1532S7O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L1532S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP786L1532S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L1532S8O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L1532S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP786L1532S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L1532S9O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L1532S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP786L1576S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L1576S3O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L1576S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP786L1576S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L1576S4O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L1576S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP786L2014S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L2014S0O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L2014S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP786L2113S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L2113S0O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L2113S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP786L2113S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L2113S4O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L2113S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP786L2113S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L2113S5O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L2113S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0786Block0001
