import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0131Block0000
import Cloud.Route.Crop.Target0131
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0131Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((131,248,0,0),[(16506554754733027,17685594380071100),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(-2749801375296415,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((131,248,1,0),[(16506554754733027,17685594380071100),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-3229080932824647,-2690900777353873),(-21757574346970227,-16318180760227671),(-3047389871185832,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((131,248,2,0),[(16506554754733027,17685594380071100),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-3767261088295421,-3229080932824647),(-21757574346970227,-16318180760227671),(-3337103192622844,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((131,248,3,0),[(16506554754733027,17685594380071100),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-3767261088295421),(-21757574346970227,-16318180760227671),(-3609226534779258,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((131,248,4,0),[(16506554754733027,17685594380071100),(0,14148475504056880),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(-2335545870052069,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((131,248,5,0),[(16506554754733027,17685594380071100),(0,14148475504056880),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-3229080932824647,-2690900777353873),(-21757574346970227,-16318180760227671),(-2626628285775802,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((131,248,6,0),[(16506554754733027,17685594380071100),(0,14148475504056880),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-3767261088295421,-3229080932824647),(-21757574346970227,-16318180760227671),(-2910280842978284,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((131,248,7,0),[(16506554754733027,17685594380071100),(0,14148475504056880),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-4305441243766195,-3767261088295421),(-21757574346970227,-16318180760227671),(-3177035894378872,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((131,248,11,0),[(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-3419599770309047,0),(-5439393586742557,0),(0,4305441243766194)]),((131,248,12,0),[(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-3402002585269044,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((131,248,15,0),[(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4097893035082810,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((131,780,0,0),[(58362461454234633,58951981266903670),(24759832132099540,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6996342021120067,-6458161865649292),(-19037877553598949,-16323534639464687),(-9954546928741094,-8610882487532389),(-8137337273337696,-5439393586742557),(0,1549406886585500)]),((131,780,2,0),[(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6996342021120067,-6458161865649292),(-19037877553598949,-17562330781766235),(-9420738507500601,-8661785413112661),(-6878475252824406,-5439393586742557),(0,930319023377059)]),((131,780,3,0),[(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-7534522176590841,-6996342021120067),(-19037877553598949,-16318180760227671),(-10600365997609785,-8610882487532389),(-8159090380113836,-5439393586742557),(0,1707430631462557)]),((131,780,4,0),[(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-6996342021120067,-6458161865649292),(-21757574346970227,-19037877553598949),(-10739790956889712,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0131.rows batchQueries = true := by native_decide
theorem linksP131L248S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L248S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L248S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP131L248S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L248S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L248S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP131L248S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L248S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L248S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP131L248S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L248S3O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L248S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP131L248S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L248S4O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L248S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP131L248S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L248S5O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L248S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP131L248S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L248S6O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L248S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP131L248S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L248S7O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L248S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP131L248S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L248S11O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L248S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP131L248S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L248S12O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L248S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP131L248S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L248S15O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L248S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP131L780S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L780S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L780S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP131L780S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L780S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L780S1O0.localLedger at h
  simp at h
theorem linksP131L780S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L780S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L780S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP131L780S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L780S3O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L780S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP131L780S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L780S4O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L780S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0131Block0000
