import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0032
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0032
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,3744,0,0),[(11790396253380733,12969435878718806),(435065621749749076,438602740625763297),(9727076909039105,10611356628042660),(-21757574346970227,-20397725950284588),(8966488875837383,10763603109415485),(-21757574346970227,-19037877553598949),(12916323731298582,13722254774119550),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3744,1,0),[(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8714741259547075,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,14060988156204624),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3744,2,0),[(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21574602101309418,-20397725950284588),(10279427958948317,10763603109415485),(-16318180760227671,-15276314419552077),(13150002185307940,13718002655495371),(-6799241983428197,-5439393586742557),(2152720621883097,3537578948451406)]),((783,3744,6,0),[(11790396253380733,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10505464705109953),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3744,8,0),[(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(12916323731298582,14714083600919264),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3744,9,0),[(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,14750152750190890),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3744,10,0),[(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9898854334885119,10763603109415485),(-16318180760227671,-14156967430311262),(12916323731298582,14002339039265274),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3752,0,0),[(9432317002704587,10021836815373623),(438602740625763297,442139859501777517),(7958517471031995,8842797190035550),(-21757574346970227,-20397725950284588),(10763603109415485,11650875646690227),(-17678029156913310,-16318180760227671),(11407572459845222,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]),((783,3757,0,0),[(9432317002704587,10021836815373623),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12378143575827807),(-21757574346970227,-19037877553598949),(13175735393290765,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3757,1,0),[(9432317002704587,10021836815373623),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12378143575827807),(-21757574346970227,-19037877553598949),(13608671109213503,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3757,2,0),[(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12916323731298582),(-21757574346970227,-19037877553598949),(15069044353181679,16239576013195456),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3757,8,0),[(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12916323731298582),(-21757574346970227,-19037877553598949),(15069044353181679,17053042839200909),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,3757,15,0),[(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21455846142303331,-20397725950284588),(11968133704024177,12916323731298582),(-16318180760227671,-14581904753295790),(15069044353181679,16005511330482055),(-6799241983428197,-5439393586742557),(2473942567465074,4305441243766194)]),((783,3795,0,0),[(9432317002704587,10611356628042660),(437718460906759741,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11209736173686271),(-17678029156913310,-16318180760227671),(11867254513522958,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]),((783,3795,1,0),[(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11300562609243258),(-16318180760227671,-13598483966856393),(11577949038068201,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L3744S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3744S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3744S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L3744S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3744S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3744S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L3744S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3744S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3744S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L3744S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3744S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3744S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L3744S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3744S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3744S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L3744S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3744S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3744S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L3744S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3744S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3744S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L3752S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3752S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3752S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L3757S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3757S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3757S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L3757S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3757S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3757S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L3757S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3757S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3757S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L3757S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3757S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3757S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L3757S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3757S15O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3757S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L3757S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3757S17O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3757S17O0.localLedger at h
  simp at h
theorem linksP783L3795S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3795S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3795S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L3795S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L3795S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L3795S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0032
