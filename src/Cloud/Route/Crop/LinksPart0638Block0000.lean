import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0638Block0000
import Cloud.Route.Crop.Target0638
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0638Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((638,25,0,0),[(0,9432317002704587),(252903999635016739,254672559073023850),(0,7074237752028440),(10878787173485113,13598483966856391),(6565532724797386,8610882487532388),(4079545190056917,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]),((638,1041,3,0),[(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(0,5439393586742556),(2495491390962116,8610882487532388),(0,5439393586742556),(8610882487532388,14547638485026995),(0,2719696793371278),(0,4305441243766194)]),((638,1041,5,0),[(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(836646312855573,8610882487532388),(0,5439393586742556),(8610882487532388,14680968813003194),(0,2719696793371278),(0,4305441243766194)]),((638,1041,6,0),[(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(762535797963505,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,14976009352367431),(0,2719696793371278),(0,4305441243766194)]),((638,1041,7,0),[(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(0,5439393586742556),(952067446409586,8610882487532388),(0,5439393586742556),(8610882487532388,15499508493628917),(0,2719696793371278),(0,4305441243766194)]),((638,1041,8,0),[(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,15573195309868043),(0,2719696793371278),(0,4305441243766194)]),((638,1041,9,0),[(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,16613405046456703),(0,2719696793371278),(0,4305441243766194)]),((638,1041,10,0),[(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(0,5439393586742556),(8610882487532388,16605318743253767),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]),((638,1041,15,0),[(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,16011628299639935),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]),((638,1186,0,0),[(14148475504056880,16506554754733027),(240524083568966969,254672559073023850),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,14853412723599121),(0,5439393586742556),(8610882487532388,17221764975064777),(0,1359848396685639),(2152720621883097,3229080932824645)]),((638,1186,3,0),[(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,16909969603934842),(0,2719696793371278),(2152720621883097,4305441243766194)]),((638,1186,4,0),[(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,13851314248497121),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0638.rows batchQueries = true := by native_decide
theorem linksP638L25S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L25S0O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L25S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP638L1041S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1041S3O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1041S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP638L1041S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1041S4O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1041S4O0.localLedger at h
  simp at h
theorem linksP638L1041S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1041S5O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1041S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP638L1041S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1041S6O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1041S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP638L1041S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1041S7O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1041S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP638L1041S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1041S8O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1041S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP638L1041S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1041S9O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1041S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP638L1041S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1041S10O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1041S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP638L1041S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1041S11O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1041S11O0.localLedger at h
  simp at h
theorem linksP638L1041S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1041S13O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1041S13O0.localLedger at h
  simp at h
theorem linksP638L1041S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1041S15O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1041S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP638L1186S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1186S0O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1186S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP638L1186S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1186S2O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1186S2O0.localLedger at h
  simp at h
theorem linksP638L1186S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1186S3O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1186S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP638L1186S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1186S4O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1186S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0638Block0000
