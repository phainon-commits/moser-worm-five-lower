import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0131Block0001
import Cloud.Route.Crop.Target0131
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0131Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((131,780,5,0),[(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-7534522176590841,-6996342021120067),(-21757574346970227,-19037877553598949),(-10948998651963790,-8610882487532389),(-8159090380113836,-5439393586742557),(0,1707430631462557)]),((131,783,0,0),[(58951981266903670,61310060517579817),(24759832132099540,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-7500278966752136,-6458161865649292),(-21757574346970227,-19037877553598949),(-10403155891943022,-8610882487532389),(-6119317785085377,-5439393586742557),(0,1893729055664156)]),((131,783,1,0),[(58951981266903670,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-7718614197262998,-6458161865649292),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2078918513493511)]),((131,784,0,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-6996342021120067,-6458161865649292),(-21757574346970227,-19037877553598949),(-8610882487532389,-6151891870830184),(-8159090380113836,-5439393586742557),(0,1706849126678671)]),((131,784,1,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-7534522176590841,-6996342021120067),(-21757574346970227,-19037877553598949),(-8610882487532389,-6729301621647087),(-8159090380113836,-5439393586742557),(0,1124343462811405)]),((131,784,2,0),[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-7839505222780430,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-5851738124593016),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((131,823,1,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-5328535860618966),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((131,835,0,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-4843621399236970,-4305441243766195),(-19037877553598949,-16318180760227671),(-7303826906974653,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4249495007179207)]),((131,835,1,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-5381801554707744,-4843621399236970),(-19037877553598949,-16318180760227671),(-7252688353061875,-4657585264677667),(-8159090380113836,-5439393586742557),(2152720621883097,3737824840554986)]),((131,835,2,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-4843621399236970,-4305441243766195),(-21757574346970227,-19037877553598949),(-7788713265894975,-4345168757087124),(-8159090380113836,-5439393586742557),(2152720621883097,3795277080857367)]),((131,835,3,0),[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-5912953933031998,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4523234601169890),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((131,835,4,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-5912953933031998,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5379222613417125),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((131,996,0,0),[(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-5381801554707744),(-20397725950284588,-19037877553598949),(-8610882487532389,-7173004183270972),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((131,1004,0,0),[(56593902016227524,61310060517579817),(28296951008113761,30065510446120871),(224607048626902978,226375608064910089),(-22437498545313047,-21757574346970227),(-6458161865649292,-5381801554707744),(-21757574346970227,-20397725950284588),(-10338971310629679,-8610882487532389),(-5439393586742557,-4079545190056918),(0,1911293094210901)]),((131,1004,1,0),[(56593902016227524,61310060517579817),(28296951008113761,31834069884127981),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4507035333454224),(-20397725950284588,-19037877553598949),(-10598493941316680,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2071588094452033)]),((131,1004,2,0),[(56593902016227524,61310060517579817),(28296951008113761,31834069884127981),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4795043772216299),(-19037877553598949,-17678029156913310),(-10528598795675830,-8610882487532389),(-5439393586742557,-4079545190056918),(0,1783472289874842)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0131.rows batchQueries = true := by native_decide
theorem linksP131L780S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L780S5O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L780S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP131L783S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L783S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L783S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP131L783S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L783S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L783S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP131L784S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L784S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L784S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP131L784S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L784S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L784S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP131L784S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L784S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L784S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP131L823S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L823S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L823S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP131L835S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L835S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L835S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP131L835S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L835S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L835S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP131L835S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L835S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L835S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP131L835S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L835S3O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L835S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP131L835S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L835S4O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L835S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP131L996S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L996S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L996S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP131L1004S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1004S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1004S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP131L1004S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1004S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1004S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP131L1004S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L1004S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L1004S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0131Block0001
