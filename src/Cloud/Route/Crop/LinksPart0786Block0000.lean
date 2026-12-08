import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0786Block0000
import Cloud.Route.Crop.Target0786
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0786Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((786,86,0,0),[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-10763603109415486,-8610882487532389),(-32636361520455340,-21757574346970227),(-8610882487532389,-3230398866219599),(0,10878787173485113),(0,1076360310941548)]),((786,403,0,0),[(68384298269608258,70742377520284405),(360786125353450453,367860363105478894),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-8382936215128748,-4305441243766195),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(0,679924198342819),(0,1076360310941548)]),((786,403,6,0),[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-8323918883883864,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,2152720621883097)]),((786,831,2,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-469040173415442),(1359848396685639,2719696793371278),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0786.rows batchQueries = true := by native_decide
theorem linksP786L86S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L86S0O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L86S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP786L86S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L86S1O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L86S1O0.localLedger at h
  simp at h
theorem linksP786L86S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L86S2O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L86S2O0.localLedger at h
  simp at h
theorem linksP786L86S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L86S3O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L86S3O0.localLedger at h
  simp at h
theorem linksP786L86S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L86S4O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L86S4O0.localLedger at h
  simp at h
theorem linksP786L86S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L86S5O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L86S5O0.localLedger at h
  simp at h
theorem linksP786L86S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L86S6O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L86S6O0.localLedger at h
  simp at h
theorem linksP786L86S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L86S7O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L86S7O0.localLedger at h
  simp at h
theorem linksP786L86S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L86S8O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L86S8O0.localLedger at h
  simp at h
theorem linksP786L86S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L86S9O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L86S9O0.localLedger at h
  simp at h
theorem linksP786L86S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L86S10O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L86S10O0.localLedger at h
  simp at h
theorem linksP786L86S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L86S11O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L86S11O0.localLedger at h
  simp at h
theorem linksP786L86S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L86S12O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L86S12O0.localLedger at h
  simp at h
theorem linksP786L403S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L403S0O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L403S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP786L403S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L403S6O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L403S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP786L831S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P786L831S2O0.localLedger k = some b → Target0786.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P786L831S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0786Block0000
