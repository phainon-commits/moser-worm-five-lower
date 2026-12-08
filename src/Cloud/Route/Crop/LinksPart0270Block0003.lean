import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0003
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,1441,2,0),[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-27196967933712784,-24477271140341506),(6458161865649291,8551634571986583),(-21757574346970227,-16318180760227671),(5164485218576576,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]),((270,1441,3,0),[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(5057149667649560,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]),((270,1480,1,0),[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8190174224741947),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((270,1738,0,0),[(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12146095064595589),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645)]),((270,1738,1,0),[(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12660670593411419),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645)]),((270,1809,2,0),[(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,11228757937360403),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,1984,1,0),[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(1326098240934139,4305441243766194),(-5439393586742557,0),(4305441243766194,6458161865649291)]),((270,1984,3,0),[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,3922540159415572),(-16318180760227671,-10878787173485114),(1900983814231893,4305441243766194),(-5439393586742557,0),(4305441243766194,6458161865649291)]),((270,2014,0,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(5381801554707742,6458161865649291),(-19037877553598949,-16318180760227671),(5367970820108102,8610882487532388),(-8159090380113836,-6799241983428197),(4305441243766194,4843621399236968)]),((270,2014,1,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(5381801554707742,6458161865649291),(-21757574346970227,-19037877553598949),(5655644191057901,8610882487532388),(-8159090380113836,-6799241983428197),(4305441243766194,4843621399236968)]),((270,2014,2,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(0,3537118876014220),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4725621324392338,8610882487532388),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]),((270,2192,1,0),[(4716158501352293,5895198126690366),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,7308183509110186),(-21757574346970227,-16318180760227671),(5215607199242725,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]),((270,2192,7,0),[(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4370504207150860,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]),((270,2192,10,0),[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(6228814073041612,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,11659033286911261),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]),((270,2192,11,0),[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(5071710345676804,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]),((270,3355,2,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12404866134576774),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L1441S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L1441S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L1441S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L1441S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L1441S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L1441S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L1480S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L1480S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L1480S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L1738S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L1738S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L1738S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L1738S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L1738S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L1738S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L1809S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L1809S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L1809S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L1984S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L1984S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L1984S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L1984S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L1984S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L1984S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L2014S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L2014S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L2014S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L2014S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L2014S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L2014S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L2014S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L2014S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L2014S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L2192S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L2192S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L2192S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L2192S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L2192S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L2192S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L2192S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L2192S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L2192S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L2192S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L2192S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L2192S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L3355S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L3355S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L3355S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0003
