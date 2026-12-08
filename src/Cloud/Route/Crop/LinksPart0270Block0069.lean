import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0069
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0069
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,24531,0,0),[(12379916066049769,12969435878718806),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(13992684042240130,14261774119975517),(-10878787173485114,-9518938776799475),(10763603109415485,12213287329884076),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((270,24531,1,0),[(11790396253380733,12379916066049769),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(13992684042240130,14261774119975517),(-10878787173485114,-9518938776799475),(10763603109415485,12269134847567231),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((270,24541,3,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(160412454119414,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((270,24541,11,0),[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(205943486064159,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((270,24541,16,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-21757574346970227,-16318180760227671),(2161121816771979,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((270,24541,17,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-21757574346970227,-16318180760227671),(2664357642014060,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((270,24541,18,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(1620058636963747,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((270,24541,20,0),[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(583868272970522,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((270,24541,23,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(2376666977241692,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((270,24542,0,0),[(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12716237807053767),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((270,24542,1,0),[(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12551151697385053),(-21757574346970227,-16318180760227671),(4512112511530136,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((270,25206,0,0),[(11790396253380733,14148475504056880),(123799160660497704,127336279536511924),(7958517471031995,8842797190035550),(-9518938776799475,-8159090380113836),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(9124387240500814,10763603109415485),(-4759469388399738,-4079545190056918),(1614540466412322,2152720621883097)]),((270,25227,0,0),[(9432317002704587,11790396253380733),(120262041784483484,123799160660497704),(7958517471031995,8842797190035550),(-5439393586742557,-4079545190056918),(10763603109415485,11813533415439863),(-6799241983428197,-5439393586742557),(8635552846003153,10763603109415485),(-4759469388399738,-4079545190056918),(1614540466412322,2152720621883097)]),((270,25354,0,0),[(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(435677507375881,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((270,25354,5,0),[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(3014824882712270,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16599977834383676),(-5439393586742557,-2719696793371279),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L24531S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L24531S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L24531S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L24531S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L24531S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L24531S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L24541S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L24541S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L24541S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L24541S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L24541S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L24541S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L24541S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L24541S16O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L24541S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L24541S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L24541S17O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L24541S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L24541S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L24541S18O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L24541S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L24541S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L24541S20O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L24541S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L24541S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L24541S23O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L24541S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L24542S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L24542S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L24542S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L24542S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L24542S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L24542S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L25206S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L25206S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L25206S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L25227S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L25227S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L25227S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L25354S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L25354S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L25354S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L25354S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L25354S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L25354S4O0.localLedger at h
  simp at h
theorem linksP270L25354S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L25354S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L25354S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0069
