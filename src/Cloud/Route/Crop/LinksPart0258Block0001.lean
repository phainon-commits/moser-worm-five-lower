import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0258Block0001
import Cloud.Route.Crop.Target0258
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0258Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((258,247,3,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-2152720621883098,-643797132779986),(-16318180760227671,-10878787173485114),(-2274549116698963,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((258,330,0,0),[(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-5435482300538178,0),(-5439393586742557,0),(0,4305441243766194)]),((258,330,3,0),[(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8217822723574300,0),(-5439393586742557,0),(0,4305441243766194)]),((258,404,0,0),[(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-538180155470775,0),(-21757574346970227,-16318180760227671),(-2955927167073490,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((258,404,1,0),[(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(-3451686296358196,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((258,404,2,0),[(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(-3973197368600176,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((258,404,4,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-3674984853946390,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((258,404,8,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-3586581715276899,0),(-5439393586742557,0),(0,4129898136050697)]),((258,404,10,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-3870611133696199,0),(-5439393586742557,0),(0,4305441243766194)]),((258,418,0,0),[(14148475504056880,18864634005409174),(143253314478575915,145021873916583025),(7074237752028440,14148475504056880),(-14958332363542032,-14278408165199213),(-4305441243766195,-578189413984393),(-21757574346970227,-16318180760227671),(-538180155470775,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((258,418,1,0),[(14148475504056880,18864634005409174),(141484755040568805,143253314478575915),(7074237752028440,14148475504056880),(-14278408165199213,-13598483966856393),(-4305441243766195,-163182348034231),(-21757574346970227,-16318180760227671),(-538180155470775,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((258,418,2,0),[(14148475504056880,18864634005409174),(141484755040568805,143253314478575915),(7074237752028440,14148475504056880),(-14958332363542032,-14278408165199213),(-4305441243766195,-237470124607633),(-21757574346970227,-16318180760227671),(-538180155470775,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((258,421,0,0),[(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-4305441243766195,-68285378990042),(-21757574346970227,-16318180760227671),(-538180155470775,0),(-5439393586742557,0),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0258.rows batchQueries = true := by native_decide
theorem linksP258L247S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L247S3O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L247S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP258L330S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L330S0O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L330S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP258L330S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L330S1O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L330S1O0.localLedger at h
  simp at h
theorem linksP258L330S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L330S2O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L330S2O0.localLedger at h
  simp at h
theorem linksP258L330S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L330S3O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L330S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP258L330S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L330S4O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L330S4O0.localLedger at h
  simp at h
theorem linksP258L404S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L404S0O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L404S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP258L404S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L404S1O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L404S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP258L404S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L404S2O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L404S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP258L404S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L404S4O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L404S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP258L404S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L404S8O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L404S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP258L404S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L404S10O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L404S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP258L418S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L418S0O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L418S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP258L418S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L418S1O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L418S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP258L418S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L418S2O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L418S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP258L421S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P258L421S0O0.localLedger k = some b → Target0258.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P258L421S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0258Block0001
