import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0055
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0055
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,15888,29,0),[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16461986100649163),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,15888,37,0),[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,-5439393586742557),(896494468159715,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,15888,38,0),[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,-5439393586742557),(1531747011438683,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,15888,39,0),[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-5439393586742557,0),(607479384808930,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,15888,40,0),[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-5439393586742557,0),(977598893129104,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,15888,41,0),[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(-5439393586742557,0),(768530989787460,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,16040,0,0),[(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-12238635570170754,-10878787173485114),(1074221641550502,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-7479166181771017,-6799241983428197),(0,2152720621883097)]),((270,16040,1,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(1289651509869755,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(0,2152720621883097)]),((270,16040,3,0),[(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(4460202220785213,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]),((270,16156,0,0),[(11790396253380733,12379916066049769),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(4423493920654471,6458161865649291),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,1614540466412322)]),((270,17289,1,0),[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(343361641350130,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(0,2152720621883097)]),((270,17289,2,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(392062486856604,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(0,2152720621883097)]),((270,17289,3,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(840517967383231,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(0,2152720621883097)]),((270,17294,2,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(4305441243766194,8268630533130443),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(0,2152720621883097)]),((270,17301,0,0),[(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(2690900777353871,3229080932824645),(-13598483966856393,-10878787173485114),(2244202781545829,4305441243766194),(-6119317785085377,-5439393586742557),(1076360310941548,1614540466412322)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L15888S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15888S28O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15888S28O0.localLedger at h
  simp at h
theorem linksP270L15888S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15888S29O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15888S29O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L15888S37O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15888S37O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15888S37O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L15888S38O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15888S38O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15888S38O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L15888S39O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15888S39O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15888S39O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L15888S40O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15888S40O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15888S40O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L15888S41O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L15888S41O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L15888S41O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L16040S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L16040S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L16040S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L16040S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L16040S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L16040S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L16040S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L16040S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L16040S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L16156S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L16156S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L16156S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L17289S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17289S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17289S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L17289S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17289S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17289S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L17289S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17289S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17289S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L17294S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17294S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17294S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L17301S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17301S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17301S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0055
