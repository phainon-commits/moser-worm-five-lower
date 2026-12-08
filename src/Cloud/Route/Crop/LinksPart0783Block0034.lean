import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0034
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0034
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,3883,5,0),[(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12916323731298582,16075629854664422),(-16318180760227671,-13598483966856393),(8618951496912755,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3883,6,0),[(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12916323731298582,16075629854664422),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3883,7,0),[(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12916323731298582,16739146268628828),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3883,8,0),[(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12916323731298582,15910000430736662),(-13598483966856393,-10878787173485114),(12916323731298582,16146513630495472),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3883,9,0),[(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12916323731298582,16033063272138397),(-16318180760227671,-13598483966856393),(12916323731298582,16331155450610140),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3883,10,0),[(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12916323731298582,15281433391032532),(-13598483966856393,-10878787173485114),(12916323731298582,15191949388452472),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3961,0,0),[(11790396253380733,12969435878718806),(435065621749749076,438602740625763297),(9727076909039105,10611356628042660),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,13967166286463480),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3961,4,0),[(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,14056351250028283),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3961,6,0),[(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(11162799298081844,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,16231860086025875),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3961,8,0),[(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(10763603109415485,12784290440015067),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3962,0,0),[(9432317002704587,14148475504056880),(424454265121706416,431528502873734856),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(12916323731298582,13454503886769356),(-16318180760227671,-13598483966856393),(15069044353181679,15883883155777615),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3962,1,0),[(9432317002704587,14148475504056880),(424454265121706416,431528502873734856),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(12916323731298582,13383592729052573),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3962,2,0),[(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(12916323731298582,14305742582993552),(-16318180760227671,-13598483966856393),(12916323731298582,16695072961811470),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3962,3,0),[(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(12916323731298582,14305742582993552),(-13598483966856393,-10878787173485114),(12916323731298582,16514662363618710),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3962,4,0),[(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(12916323731298582,13771895971228218),(-16318180760227671,-13598483966856393),(9850593761278217,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L3883S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3883S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3883S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L3883S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3883S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3883S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L3883S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3883S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3883S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L3883S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3883S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3883S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L3883S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3883S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3883S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L3883S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3883S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3883S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L3961S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3961S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3961S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L3961S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3961S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3961S1O0.localLedger at h
  simp at h
theorem linksP783L3961S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3961S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3961S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L3961S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3961S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3961S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L3961S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3961S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3961S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L3962S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3962S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3962S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L3962S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3962S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3962S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L3962S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3962S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3962S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L3962S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3962S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3962S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L3962S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3962S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3962S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0034
