import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0045
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0045
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,5626,5,0),[(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(12916323731298582,15025486258161693),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((783,5634,2,0),[(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,14098141772266520),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]),((783,5634,3,0),[(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(9193953803512851,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,14293383985040107),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]),((783,5634,6,0),[(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,14628338666893832),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]),((783,5634,7,0),[(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(8691339835307317,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,14856980295079939),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]),((783,5657,0,0),[(11790396253380733,12969435878718806),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(11154599864456268,12916323731298582),(-5439393586742557,-5099431487571148),(2152720621883097,3229080932824645)]),((783,5657,2,0),[(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10942941490608961,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]),((783,5657,3,0),[(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(10953897847782428,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]),((783,5664,1,0),[(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(11839963420357033,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16356497385857339),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]),((783,5794,0,0),[(9432317002704587,10611356628042660),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10763603109415485,11209997022176688),(-18665023099297065,-16318180760227671),(11917875693910543,12916323731298582),(-4079545190056918,-3399620991714099),(2152720621883097,3421789600591859)]),((783,5794,2,0),[(9432317002704587,14148475504056880),(424454265121706416,431528502873734856),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(12916323731298582,16103962900640136),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((783,5794,3,0),[(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(12916323731298582,16490354454845955),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((783,5794,4,0),[(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,11599299703181640),(-16318180760227671,-13598483966856393),(8881764997919468,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L5626S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5626S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5626S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L5634S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5634S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5634S0O0.localLedger at h
  simp at h
theorem linksP783L5634S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5634S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5634S1O0.localLedger at h
  simp at h
theorem linksP783L5634S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5634S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5634S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L5634S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5634S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5634S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L5634S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5634S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5634S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L5634S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5634S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5634S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L5657S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5657S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5657S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L5657S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5657S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5657S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L5657S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5657S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5657S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L5664S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5664S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5664S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L5794S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5794S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5794S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L5794S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5794S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5794S1O0.localLedger at h
  simp at h
theorem linksP783L5794S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5794S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5794S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L5794S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5794S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5794S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L5794S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L5794S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L5794S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0045
