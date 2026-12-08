import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0627Block0001
import Cloud.Route.Crop.Target0627
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0627Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((627,1083,1,0),[(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-10761591261389947,-8610882487532389),(5439393586742556,10878787173485113),(0,2152720621883097)]),((627,1083,2,0),[(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-11550485006676586,-8610882487532389),(5439393586742556,10878787173485113),(0,2152720621883097)]),((627,1083,4,0),[(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4023464025625094,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,-5940669445426806),(5439393586742556,10878787173485113),(0,2152720621883097)]),((627,1083,5,0),[(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,-4964853257174199),(5439393586742556,10878787173485113),(0,2152720621883097)]),((627,1083,7,0),[(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-8610882487532389,-4768931541288835),(5439393586742556,10878787173485113),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0627.rows batchQueries = true := by native_decide
theorem linksP627L865S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L865S0O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L865S0O0.localLedger at h
  simp at h
theorem linksP627L1083S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L1083S0O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L1083S0O0.localLedger at h
  simp at h
theorem linksP627L1083S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L1083S1O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L1083S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP627L1083S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L1083S2O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L1083S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP627L1083S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L1083S3O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L1083S3O0.localLedger at h
  simp at h
theorem linksP627L1083S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L1083S4O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L1083S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP627L1083S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L1083S5O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L1083S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP627L1083S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P627L1083S7O0.localLedger k = some b → Target0627.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P627L1083S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0627Block0001
