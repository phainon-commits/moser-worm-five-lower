import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0638Block0005
import Cloud.Route.Crop.Target0638
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0638Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((638,3492,0,0),[(11790396253380733,14148475504056880),(261746796825052290,263515356263059400),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(5919981710178516,6458161865649291),(8159090380113834,9518938776799473),(8610882487532388,9262394106330076),(1359848396685639,2719696793371278),(0,2152720621883097)]),((638,3492,1,0),[(11790396253380733,14148475504056880),(261746796825052290,265283915701066510),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(9518938776799473,10878787173485113),(8610882487532388,9354984511789111),(0,2719696793371278),(0,2152720621883097)]),((638,3492,2,0),[(11790396253380733,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(8159090380113834,9518938776799473),(8610882487532388,9362082184801847),(0,2719696793371278),(0,2152720621883097)]),((638,3492,3,0),[(11790396253380733,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(9518938776799473,10878787173485113),(8610882487532388,9354984511789111),(0,2719696793371278),(0,2152720621883097)]),((638,3512,0,0),[(9432317002704587,14148475504056880),(261746796825052290,262631076544055845),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12661546813754920),(0,2719696793371278),(2152720621883097,4305441243766194)]),((638,3535,0,0),[(9432317002704587,10611356628042660),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(10763603109415485,12726642203056903),(0,2719696793371278),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0638.rows batchQueries = true := by native_decide
theorem linksP638L3492S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3492S0O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3492S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP638L3492S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3492S1O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3492S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP638L3492S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3492S2O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3492S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP638L3492S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3492S3O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3492S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP638L3512S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3512S0O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3512S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP638L3535S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L3535S0O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L3535S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0638Block0005
