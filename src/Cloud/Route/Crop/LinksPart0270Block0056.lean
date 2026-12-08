import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0056
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0056
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,17301,1,0),[(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-13598483966856393,-10878787173485114),(2339400230757156,4305441243766194),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]),((270,17480,0,0),[(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(2690900777353871,3229080932824645),(-10878787173485114,-8159090380113836),(2979185196701111,4305441243766194),(-6119317785085377,-5439393586742557),(1076360310941548,1614540466412322)]),((270,17505,0,0),[(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(8842797190035550,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(2413177839564770,4305441243766194),(-5779355685913967,-5439393586742557),(0,1076360310941548)]),((270,17514,0,0),[(11790396253380733,12379916066049769),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,3829847432173003),(-10878787173485114,-9518938776799475),(3417704655585848,4305441243766194),(-5779355685913967,-5439393586742557),(0,1076360310941548)]),((270,17524,0,0),[(11790396253380733,12379916066049769),(134410517288540364,137947636164554584),(10611356628042660,14148475504056880),(-9518938776799475,-8839014578456656),(2152720621883097,3229080932824645),(-9518938776799475,-8159090380113836),(2600763932971827,4305441243766194),(-5609374636328262,-5439393586742557),(0,2152720621883097)]),((270,17524,1,0),[(11790396253380733,12379916066049769),(134410517288540364,137947636164554584),(10611356628042660,14148475504056880),(-9518938776799475,-8839014578456656),(2152720621883097,3229080932824645),(-10878787173485114,-9518938776799475),(2551872134841152,4305441243766194),(-5609374636328262,-5439393586742557),(0,2152720621883097)]),((270,17828,1,0),[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4528557495641472,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((270,17828,2,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(5896064353565447,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((270,17828,3,0),[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4567078044262268,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((270,17846,0,0),[(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(271787553768196,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17846,9,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-21757574346970227,-16318180760227671),(2161059126665166,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16023927810366269),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17846,10,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-21757574346970227,-16318180760227671),(2664214247401924,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15633114802190282),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17846,11,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(1611540708772523,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16023928530942209),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17846,12,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(1619921006959134,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16646581803903646),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17846,13,0),[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(3979049886387936,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,14022271610928045),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17846,14,0),[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4675385652132856,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,13262716835629889),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L17301S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17301S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17301S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L17480S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17480S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17480S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L17505S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17505S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17505S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L17514S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17514S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17514S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L17524S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17524S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17524S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L17524S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17524S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17524S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L17828S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17828S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17828S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L17828S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17828S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17828S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L17828S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17828S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17828S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L17846S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17846S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17846S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L17846S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17846S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17846S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L17846S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17846S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17846S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L17846S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17846S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17846S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L17846S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17846S12O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17846S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L17846S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17846S13O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17846S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L17846S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17846S14O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17846S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0056
