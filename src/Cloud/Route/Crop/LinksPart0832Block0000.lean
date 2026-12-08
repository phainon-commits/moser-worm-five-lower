import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0832Block0000
import Cloud.Route.Crop.Target0832
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0832Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((832,231,2,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4606986422144234),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]),((832,231,3,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4403133326883114),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]),((832,231,4,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4503766800988663),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]),((832,312,0,0),[(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(0,1558808240879628),(-13454503886769358,-12916323731298583),(-7006663550890059,-5439393586742557),(-11451690442370885,-9842249491888625),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((832,312,1,0),[(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(0,1645481276716269),(-13992684042240132,-13454503886769358),(-6855391602574356,-5439393586742557),(-11793507889480782,-10071500006744352),(-2719696793371279,0),(-4305441243766195,-2342722806418245)]),((832,869,1,0),[(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(0,2719696793371278),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-10763603109415486,-8645180461142561),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0832.rows batchQueries = true := by native_decide
theorem linksP832L159S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L159S0O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L159S0O0.localLedger at h
  simp at h
theorem linksP832L159S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L159S3O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L159S3O0.localLedger at h
  simp at h
theorem linksP832L159S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L159S4O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L159S4O0.localLedger at h
  simp at h
theorem linksP832L159S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L159S7O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L159S7O0.localLedger at h
  simp at h
theorem linksP832L159S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L159S8O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L159S8O0.localLedger at h
  simp at h
theorem linksP832L159S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L159S9O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L159S9O0.localLedger at h
  simp at h
theorem linksP832L231S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L231S2O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L231S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP832L231S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L231S3O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L231S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP832L231S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L231S4O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L231S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP832L312S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L312S0O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L312S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP832L312S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L312S1O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L312S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP832L828S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L828S0O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L828S0O0.localLedger at h
  simp at h
theorem linksP832L828S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L828S1O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L828S1O0.localLedger at h
  simp at h
theorem linksP832L828S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L828S3O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L828S3O0.localLedger at h
  simp at h
theorem linksP832L828S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L828S4O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L828S4O0.localLedger at h
  simp at h
theorem linksP832L869S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L869S1O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L869S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0832Block0000
