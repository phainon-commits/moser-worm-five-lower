import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0334Block0006
import Cloud.Route.Crop.Target0334
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0334Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((334,1814,14,0),[(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,10611356628042660),(7479166181771014,8159090380113834),(100184555294692,2152720621883097),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]),((334,1815,1,0),[(16506554754733027,17096074567402063),(159170349420639905,160938908858647015),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(2152720621883097,3229080932824645),(-1359848396685640,-679924198342820),(6458161865649291,8570556896180943),(-1359848396685640,0),(0,2152720621883097)]),((334,1817,3,0),[(14148475504056880,18864634005409174),(160938908858647015,162707468296654125),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8229741770204113),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((334,1817,5,0),[(14148475504056880,18864634005409174),(160938908858647015,162707468296654125),(10611356628042660,14148475504056880),(6799241983428195,8159090380113834),(2365904454996187,4305441243766194),(-1359848396685640,-679924198342820),(6609439578572517,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0334.rows batchQueries = true := by native_decide
theorem linksP334L1814S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1814S14O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1814S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP334L1815S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1815S1O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1815S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP334L1817S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1817S2O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1817S2O0.localLedger at h
  simp at h
theorem linksP334L1817S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1817S3O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1817S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP334L1817S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1817S5O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1817S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP334L1817S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1817S6O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1817S6O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0334Block0006
