import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0262Block0000
import Cloud.Route.Crop.Target0262
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0262Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((262,96,1,0),[(14148475504056880,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(-19037877553598949,-17678029156913310),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(201934201531889,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((262,101,0,0),[(12969435878718806,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,3934093874043614)]),((262,101,5,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,14148475504056880),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4034542880708426),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((262,101,8,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,14148475504056880),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4034219342111195),(-5439393586742557,0),(0,4305441243766194)]),((262,121,1,0),[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-16318180760227671,-14958332363542032),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,3392279854105507),(-5439393586742557,0),(0,3448789581077871)]),((262,122,0,0),[(15327515129394953,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-14958332363542032,-14278408165199213),(-1614540466412324,-1076360310941549),(-16318180760227671,-13598483966856393),(0,2908601180461260),(-9698210684862450,-5439393586742557),(0,2999805197811006)]),((262,122,1,0),[(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4202585513460516),(-5439393586742557,0),(0,4305441243766194)]),((262,122,2,0),[(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4202581190004874),(-5439393586742557,0),(0,3416837802729573)]),((262,122,3,0),[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,3617290500128043),(-5439393586742557,0),(0,4305441243766194)]),((262,122,4,0),[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,3617286897248341),(-5439393586742557,0),(0,3416837802729573)]),((262,127,0,0),[(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(-269090077735388,0),(-13598483966856393,-10878787173485114),(455853633706501,4230842898962489),(-5439393586742557,-2719696793371279),(0,2805308781135711)]),((262,127,3,0),[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,0),(0,3967350615419939)]),((262,127,4,0),[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4186745092563158)]),((262,129,0,0),[(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-538180155470775,0),(-21757574346970227,-16318180760227671),(532945171263918,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((262,129,1,0),[(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(209851889964776,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((262,132,0,0),[(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-538180155470775,0),(-10878787173485114,-8159090380113836),(0,2839377611596844),(-5439393586742557,-2719696793371279),(0,3455162354694585)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0262.rows batchQueries = true := by native_decide
theorem linksP262L96S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L96S1O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L96S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP262L101S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L101S0O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L101S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP262L101S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L101S5O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L101S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP262L101S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L101S8O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L101S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP262L121S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L121S1O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L121S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP262L122S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L122S0O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L122S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP262L122S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L122S1O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L122S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP262L122S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L122S2O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L122S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP262L122S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L122S3O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L122S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP262L122S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L122S4O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L122S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP262L127S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L127S0O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L127S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP262L127S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L127S3O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L127S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP262L127S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L127S4O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L127S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP262L129S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L129S0O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L129S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP262L129S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L129S1O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L129S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP262L132S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L132S0O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L132S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0262Block0000
