import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0036
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0036
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,20859,0,0),[(74279496396298625,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(-11901388195818726,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(8159090380113834,8839014578456653),(-4305441243766195,-2152720621883098)]),((880,20859,1,0),[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(-11945966626370290,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098)]),((880,20859,2,0),[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(-11945966626370290,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098)]),((880,20895,0,0),[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(-11214533047721376,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(9518938776799473,10198862975142293),(-4305441243766195,-2152720621883098)]),((880,20895,1,0),[(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(-11214533047721376,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(9518938776799473,10198862975142293),(-4305441243766195,-2152720621883098)]),((880,20895,2,0),[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(-12101158507801656,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(9518938776799473,10878787173485113),(-4305441243766195,0)]),((880,20895,3,0),[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(-12101158507801656,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(9518938776799473,10878787173485113),(-4305441243766195,0)]),((880,20897,0,0),[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(-11214533047721376,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(9518938776799473,10198862975142293),(-4305441243766195,-2152720621883098)]),((880,20897,2,0),[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5652774857663311,10878787173485113),(-10477064645571785,-8610882487532389),(10878787173485113,16318180760227669),(-16264540366649896,-12916323731298583),(9518938776799473,10878787173485113),(-4305441243766195,-1110436347162084)]),((880,20970,0,0),[(71921417145622478,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(19037877553598947,21757574346970226),(-11604505864350880,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-9628897764581426),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744)]),((880,20970,1,0),[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,7074237752028440),(19037877553598947,21757574346970226),(-11642253234987649,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744)]),((880,20970,2,0),[(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(19037877553598947,21757574346970226),(-11642253234987649,-8610882487532389),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744)]),((880,20970,3,0),[(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(19037877553598947,21757574346970226),(-11155936532825673,-8610882487532389),(19037877553598947,21757574346970226),(-12916323731298583,-8951201857262237),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744)]),((880,20970,4,0),[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,7074237752028440),(19037877553598947,21757574346970226),(-11642253234987649,-8610882487532389),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744)]),((880,20970,5,0),[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,7074237752028440),(19037877553598947,21757574346970226),(-10804211887111501,-8610882487532389),(19037877553598947,21757574346970226),(-12916323731298583,-8832579204805119),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L20859S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20859S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20859S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L20859S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20859S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20859S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L20859S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20859S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20859S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L20895S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20895S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20895S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L20895S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20895S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20895S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L20895S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20895S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20895S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L20895S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20895S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20895S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L20897S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20897S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20897S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L20897S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20897S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20897S1O0.localLedger at h
  simp at h
theorem linksP880L20897S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20897S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20897S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L20970S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20970S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20970S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L20970S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20970S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20970S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L20970S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20970S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20970S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L20970S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20970S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20970S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L20970S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20970S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20970S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L20970S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20970S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20970S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0036
