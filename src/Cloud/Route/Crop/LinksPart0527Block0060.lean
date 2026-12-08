import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0060
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0060
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,5043,15,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,12761336493434285),(-15060818258246310,-10878787173485114),(11283072790018371,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5043,16,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(10274713951146355,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5043,17,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-15493552933481683,-10878787173485114),(11038933735082527,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5043,21,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,16781415253291477),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5043,22,0),[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(9833717872754534,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5043,23,0),[(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(9250701320545540,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5043,24,0),[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(9482713082404801,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5043,25,0),[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(10467650320910728,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5052,0,0),[(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-10878787173485114,-8159090380113836),(12916323731298582,16450540472412179),(-4079545190056918,-2719696793371279),(1883630544147709,2152720621883097)]),((527,5053,1,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,12675096523737812),(-10878787173485114,-5439393586742557),(10993224000304567,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5053,2,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17115820135702693),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5053,4,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10963740915128009,12916323731298582),(-10878787173485114,-6279002187289029),(12916323731298582,15406358921240148),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5053,5,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,16502789433849080),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5142,0,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(5919981710178516,6458161865649291),(-10878787173485114,-8159090380113836),(9114161547330892,11719253979976578),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5142,1,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(5381801554707742,5919981710178516),(-10878787173485114,-8159090380113836),(8802439674946875,11144306437147951),(-5439393586742557,-2719696793371279),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L5043S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5043S15O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5043S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L5043S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5043S16O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5043S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L5043S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5043S17O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5043S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L5043S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5043S21O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5043S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L5043S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5043S22O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5043S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L5043S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5043S23O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5043S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L5043S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5043S24O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5043S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L5043S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5043S25O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5043S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L5052S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5052S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5052S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L5053S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5053S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5053S0O0.localLedger at h
  simp at h
theorem linksP527L5053S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5053S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5053S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L5053S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5053S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5053S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L5053S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5053S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5053S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L5053S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5053S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5053S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L5142S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5142S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5142S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L5142S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5142S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5142S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0060
