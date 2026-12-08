import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0878Block0001
import Cloud.Route.Crop.Target0878
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0878Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((878,418,1,0),[(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(8610882487532388,13426825123747508),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((878,418,2,0),[(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(0,5439393586742556),(239051068220825,8610882487532388),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((878,418,3,0),[(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(427932036592744,8610882487532388),(0,5439393586742556),(8610882487532388,17070185340822532),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((878,418,4,0),[(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(2105669174704151,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17210129114779533),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((878,418,5,0),[(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(769399283795617,8610882487532388),(0,5439393586742556),(8610882487532388,15030260073766706),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((878,418,6,0),[(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(769399283795617,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,15170204568299646),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((878,418,7,0),[(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(8610882487532388,12988928963051199),(5439393586742556,10878787173485113),(10475052076970304,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((878,772,2,0),[(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,11475536461965856),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((878,772,5,0),[(0,9432317002704587),(374934600857507334,382008838609535774),(0,7074237752028440),(16318180760227669,21757574346970226),(8610882487532388,11864746909250439),(10878787173485113,16318180760227669),(12916323731298582,15534342575738733),(-5439393586742557,0),(4305441243766194,8354608933760558)]),((878,1079,0,0),[(9432317002704587,11790396253380733),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(8610882487532388,12916323731298582),(0,5439393586742556),(4350228641340468,8610882487532388),(-3399620991714099,-2719696793371279),(2152720621883097,4305441243766194)]),((878,1222,4,0),[(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,16345129579821915),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]),((878,1222,5,0),[(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]),((878,1222,7,0),[(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(0,5439393586742556),(8610882487532388,16528067237837585),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]),((878,1222,14,0),[(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(0,5439393586742556),(8610882487532388,17202956501868997),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]),((878,1267,0,0),[(11790396253380733,12379916066049769),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(6620176880660108,8610882487532388),(-1359848396685640,-679924198342820),(0,2152720621883097)]),((878,1267,2,0),[(11790396253380733,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(7064453020732536,8610882487532388),(-1359848396685640,0),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0878.rows batchQueries = true := by native_decide
theorem linksP878L418S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L418S1O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L418S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP878L418S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L418S2O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L418S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP878L418S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L418S3O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L418S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP878L418S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L418S4O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L418S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP878L418S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L418S5O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L418S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP878L418S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L418S6O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L418S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP878L418S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L418S7O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L418S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP878L772S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L772S2O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L772S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP878L772S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L772S5O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L772S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP878L1079S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1079S0O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1079S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP878L1222S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1222S4O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1222S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP878L1222S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1222S5O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1222S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP878L1222S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1222S7O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1222S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP878L1222S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1222S14O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1222S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP878L1267S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1267S0O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1267S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP878L1267S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1267S2O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1267S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0878Block0001
