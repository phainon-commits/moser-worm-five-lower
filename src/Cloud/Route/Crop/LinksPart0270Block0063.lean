import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0063
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0063
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,18896,0,0),[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(-13598483966856393,-12238635570170754),(10763603109415485,11404442277960215),(-13598483966856393,-10878787173485114),(8610882487532388,12710999940543150),(-8159090380113836,-6799241983428197),(1076360310941548,2152720621883097)]),((270,18896,1,0),[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(10763603109415485,12115820066460553),(-15768334480282156,-10878787173485114),(8682431354956408,12851801199869201),(-8159090380113836,-6799241983428197),(142349777021926,2152720621883097)]),((270,18896,3,0),[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(10763603109415485,12119265140031507),(-10878787173485114,-5439393586742557),(8610882487532388,12119496444908368),(-8159090380113836,-6799241983428197),(92542126871030,2152720621883097)]),((270,18927,0,0),[(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,11495636347046215),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(9023919498861552,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((270,18927,2,0),[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8972457406351545,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((270,18927,3,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(10763603109415485,12453218941904045),(-16318180760227671,-10878787173485114),(10739236113415619,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((270,19258,0,0),[(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(9727076909039105,10611356628042660),(-13598483966856393,-12238635570170754),(10763603109415485,11940205621726958),(-16318180760227671,-13598483966856393),(9580125582056855,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4286654387848626)]),((270,19339,0,0),[(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(9727076909039105,10611356628042660),(-12238635570170754,-10878787173485114),(10763603109415485,12511799604129059),(-13598483966856393,-10878787173485114),(8703049914914421,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((270,19339,1,0),[(11790396253380733,12969435878718806),(120262041784483484,123799160660497704),(9727076909039105,10611356628042660),(-12238635570170754,-10878787173485114),(10763603109415485,12762353226086160),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((270,19349,0,0),[(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(9727076909039105,10611356628042660),(-12238635570170754,-10878787173485114),(10763603109415485,12513799922939552),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((270,19349,1,0),[(11790396253380733,12969435878718806),(120262041784483484,123799160660497704),(9727076909039105,10611356628042660),(-12238635570170754,-10878787173485114),(10763603109415485,12772188367096397),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((270,19791,0,0),[(11790396253380733,12379916066049769),(123799160660497704,127336279536511924),(10169216768540882,10611356628042660),(-9518938776799475,-8159090380113836),(10763603109415485,11470534944363684),(-10878787173485114,-9518938776799475),(9453268908329023,10763603109415485),(-6119317785085377,-5439393586742557),(1377119340968634,2152720621883097)]),((270,19791,1,0),[(11790396253380733,12969435878718806),(120262041784483484,123799160660497704),(9727076909039105,10611356628042660),(-9518938776799475,-8159090380113836),(10763603109415485,11839963420357033),(-10878787173485114,-8159090380113836),(8979738826229078,10763603109415485),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L18827S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18827S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18827S1O0.localLedger at h
  simp at h
theorem linksP270L18896S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18896S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18896S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L18896S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18896S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18896S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L18896S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18896S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18896S2O0.localLedger at h
  simp at h
theorem linksP270L18896S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18896S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18896S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L18927S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18927S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18927S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L18927S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18927S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18927S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L18927S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18927S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18927S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L19258S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L19258S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L19258S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L19339S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L19339S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L19339S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L19339S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L19339S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L19339S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L19339S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L19339S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L19339S3O0.localLedger at h
  simp at h
theorem linksP270L19349S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L19349S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L19349S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L19349S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L19349S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L19349S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L19791S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L19791S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L19791S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L19791S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L19791S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L19791S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0063
