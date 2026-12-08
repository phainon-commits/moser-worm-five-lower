import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0638Block0001
import Cloud.Route.Crop.Target0638
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0638Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((638,1691,1,0),[(0,4716158501352293),(226375608064910089,240524083568966969),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(4305441243766194,8083222740791152),(10878787173485113,16318180760227669),(4664706716696435,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388)]),((638,1691,2,0),[(0,4716158501352293),(240524083568966969,254672559073023850),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(1274340712288576,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388)]),((638,1691,3,0),[(0,4716158501352293),(240524083568966969,254672559073023850),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(3221067407791687,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388)]),((638,1691,4,0),[(0,4716158501352293),(226375608064910089,240524083568966969),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(2181448543474138,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(6458161865649291,8610882487532388)]),((638,1691,5,0),[(0,4716158501352293),(226375608064910089,240524083568966969),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(880779427475983,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(6458161865649291,8610882487532388)]),((638,1691,6,0),[(0,4716158501352293),(240524083568966969,254672559073023850),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(682532413031014,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(6458161865649291,8610882487532388)]),((638,1691,8,0),[(0,4716158501352293),(240524083568966969,254672559073023850),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(4026969627575039,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,5439393586742556),(6458161865649291,8610882487532388)]),((638,1895,0,0),[(12969435878718806,14148475504056880),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(13768465016442095,13938446066027800),(5247256515840048,5381801554707742),(4759469388399736,5439393586742556),(6578969304357638,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]),((638,1895,1,0),[(12969435878718806,14148475504056880),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,13768465016442095),(5247256515840048,5381801554707742),(4759469388399736,5439393586742556),(6633944925152935,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]),((638,1895,2,0),[(12969435878718806,14148475504056880),(258209677949038070,259978237387045180),(3537118876014220,7074237752028440),(13598483966856391,13768465016442095),(5247256515840048,5381801554707742),(4759469388399736,5439393586742556),(6519116105021914,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]),((638,1946,0,0),[(15327515129394953,16506554754733027),(259978237387045180,261746796825052290),(7074237752028440,10611356628042660),(15292623214810681,16318180760227669),(6458161865649291,6592706904516984),(6459279884256785,6629260933842490),(7399977137723145,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]),((638,2567,0,0),[(0,4716158501352293),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(8610882487532388,10534777734364582),(10198862975142293,10878787173485113),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(1883630544147709,2152720621883097)]),((638,2873,4,0),[(0,9432317002704587),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(19889337106348,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0638.rows batchQueries = true := by native_decide
theorem linksP638L1186S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1186S5O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1186S5O0.localLedger at h
  simp at h
theorem linksP638L1502S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1502S0O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1502S0O0.localLedger at h
  simp at h
theorem linksP638L1691S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1691S1O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1691S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP638L1691S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1691S2O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1691S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP638L1691S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1691S3O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1691S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP638L1691S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1691S4O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1691S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP638L1691S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1691S5O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1691S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP638L1691S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1691S6O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1691S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP638L1691S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1691S8O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1691S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP638L1895S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1895S0O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1895S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP638L1895S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1895S1O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1895S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP638L1895S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1895S2O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1895S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP638L1946S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L1946S0O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L1946S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP638L2567S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L2567S0O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L2567S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP638L2873S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L2873S3O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L2873S3O0.localLedger at h
  simp at h
theorem linksP638L2873S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L2873S4O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L2873S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0638Block0001
