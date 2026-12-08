import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0525Block0001
import Cloud.Route.Crop.Target0525
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0525Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((525,522,0,0),[(0,9432317002704587),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,4230288776064338),(-16318180760227671,-10878787173485114),(752397294482368,8610882487532388),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195)]),((525,522,1,0),[(0,9432317002704587),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(0,2385868732000336),(-21757574346970227,-16318180760227671),(2936690671769124,8610882487532388),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195)]),((525,534,0,0),[(0,18864634005409174),(325414936593308252,339563412097365133),(15917034942063990,17685594380071100),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(2080281122596768,8610882487532388),(-16318180760227671,-10878787173485114),(-4843621399236970,-4305441243766195)]),((525,693,0,0),[(9432317002704587,14148475504056880),(318340698841279812,325414936593308252),(13264195785053325,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(4754432112216523,8610882487532388),(-8159090380113836,-5439393586742557),(-2690900777353873,-2152720621883098)]),((525,693,4,0),[(9432317002704587,14148475504056880),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4714842949476145,8610882487532388),(-10878787173485114,-8159090380113836),(-3229080932824647,-2152720621883098)]),((525,1163,2,0),[(0,9432317002704587),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8135517819088238),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1163,3,0),[(0,9432317002704587),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(4305441243766194,6918146561221987),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(-1983504891500070,0)]),((525,1229,1,0),[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(1329438830993737,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1229,2,0),[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(1614514525678469,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1229,3,0),[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(494012453205226,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1229,4,0),[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(403766081280244,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]),((525,1229,5,0),[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(1013057714579228,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]),((525,1229,12,0),[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(2067266800537577,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1229,13,0),[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(1265307572299982,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,1229,14,0),[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(638763189260496,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0525.rows batchQueries = true := by native_decide
theorem linksP525L457S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L457S1O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L457S1O0.localLedger at h
  simp at h
theorem linksP525L522S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L522S0O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L522S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP525L522S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L522S1O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L522S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP525L534S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L534S0O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L534S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP525L693S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L693S0O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L693S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP525L693S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L693S4O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L693S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP525L1163S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1163S2O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1163S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP525L1163S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1163S3O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1163S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP525L1229S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1229S1O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1229S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP525L1229S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1229S2O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1229S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP525L1229S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1229S3O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1229S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP525L1229S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1229S4O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1229S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP525L1229S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1229S5O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1229S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP525L1229S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1229S12O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1229S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP525L1229S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1229S13O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1229S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP525L1229S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L1229S14O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L1229S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0525Block0001
