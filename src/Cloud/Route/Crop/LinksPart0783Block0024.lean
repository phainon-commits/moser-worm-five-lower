import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0024
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0024
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,2053,7,0),[(7074237752028440,9432317002704587),(438602740625763297,440371300063770407),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12651330488072222),(-19037877553598949,-18357953355256130),(14530864197710904,15069044353181679),(-2719696793371279,-86927399143594),(0,3152101084537987)]),((783,2053,9,0),[(7074237752028440,9432317002704587),(438602740625763297,440371300063770407),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-19037877553598949,-18357953355256130),(14530864197710904,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8189081831616332)]),((783,2053,11,0),[(7074237752028440,9432317002704587),(438602740625763297,440371300063770407),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,12651369399173003),(-19037877553598949,-18357953355256130),(14530864197710904,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,7472897801593664)]),((783,2053,13,0),[(7074237752028440,9432317002704587),(438602740625763297,440371300063770407),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-19037877553598949,-18357953355256130),(14530864197710904,15069044353181679),(-2719696793371279,0),(4305441243766194,6757963250251614)]),((783,2053,15,0),[(7074237752028440,9432317002704587),(438602740625763297,440371300063770407),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,12587538620646385),(-19037877553598949,-18357953355256130),(14530864197710904,15069044353181679),(-2719696793371279,0),(4305441243766194,5995529053495702)]),((783,2055,0,0),[(7074237752028440,9432317002704587),(438602740625763297,442139859501777517),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10225422953944710,10763603109415485),(-18357953355256130,-17678029156913310),(13992684042240130,14530864197710904),(-4079545190056918,-2719696793371279),(2152720621883097,3669443624964874)]),((783,2059,0,0),[(7074237752028440,9432317002704587),(438602740625763297,442139859501777517),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(12916323731298582,13454503886769356),(-18357953355256130,-17678029156913310),(14530864197710904,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4260783549861189)]),((783,2059,1,0),[(7074237752028440,9432317002704587),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,14623923698107128),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((783,2083,0,0),[(4716158501352293,9432317002704587),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13992684042240130),(-17678029156913310,-16318180760227671),(12916323731298582,16924324917819078),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,2083,1,0),[(0,9432317002704587),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15725779426971176),(-17678029156913310,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L2053S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2053S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2053S6O0.localLedger at h
  simp at h
theorem linksP783L2053S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2053S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2053S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L2053S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2053S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2053S8O0.localLedger at h
  simp at h
theorem linksP783L2053S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2053S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2053S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L2053S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2053S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2053S10O0.localLedger at h
  simp at h
theorem linksP783L2053S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2053S11O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2053S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L2053S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2053S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2053S12O0.localLedger at h
  simp at h
theorem linksP783L2053S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2053S13O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2053S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L2053S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2053S14O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2053S14O0.localLedger at h
  simp at h
theorem linksP783L2053S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2053S15O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2053S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L2055S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2055S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2055S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L2055S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2055S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2055S2O0.localLedger at h
  simp at h
theorem linksP783L2059S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2059S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2059S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L2059S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2059S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2059S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L2083S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2083S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2083S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L2083S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L2083S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L2083S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0024
