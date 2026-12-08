import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0135Block0000
import Cloud.Route.Crop.Target0135
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0135Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((135,55,0,0),[(16506554754733027,17685594380071100),(0,14148475504056880),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(398995868554933,4305441243766194)]),((135,55,1,0),[(16506554754733027,17685594380071100),(0,14148475504056880),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(-3229080932824647,-2690900777353873),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(298543979586360,4305441243766194)]),((135,55,2,0),[(16506554754733027,17685594380071100),(0,14148475504056880),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(-3767261088295421,-3229080932824647),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(198120913655402,4305441243766194)]),((135,55,3,0),[(16506554754733027,17685594380071100),(0,14148475504056880),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(-4305441243766195,-3767261088295421),(-21757574346970227,-16318180760227671),(0,4085122267691468),(-5439393586742557,0),(97273428495560,4305441243766194)]),((135,55,5,0),[(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4002572367385678),(-5439393586742557,0),(0,4305441243766194)]),((135,55,6,0),[(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4002572367385678),(-5439393586742557,0),(4305441243766194,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0135.rows batchQueries = true := by native_decide
theorem linksP135L55S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P135L55S0O0.localLedger k = some b → Target0135.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P135L55S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP135L55S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P135L55S1O0.localLedger k = some b → Target0135.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P135L55S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP135L55S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P135L55S2O0.localLedger k = some b → Target0135.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P135L55S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP135L55S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P135L55S3O0.localLedger k = some b → Target0135.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P135L55S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP135L55S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P135L55S5O0.localLedger k = some b → Target0135.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P135L55S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP135L55S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P135L55S6O0.localLedger k = some b → Target0135.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P135L55S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP135L270S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P135L270S1O0.localLedger k = some b → Target0135.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P135L270S1O0.localLedger at h
  simp at h
theorem linksP135L270S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P135L270S2O0.localLedger k = some b → Target0135.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P135L270S2O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0135Block0000
