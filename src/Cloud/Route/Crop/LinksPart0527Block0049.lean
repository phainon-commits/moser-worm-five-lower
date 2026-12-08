import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0049
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0049
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,4280,3,0),[(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(7534522176590839,8482847672142037),(-13598483966856393,-10878787173485114),(8610882487532388,11607865189384928),(-8159090380113836,-6799241983428197),(0,2152720621883097)]),((527,4298,3,0),[(14148475504056880,16506554754733027),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12093155070831863),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((527,4298,4,0),[(14148475504056880,16506554754733027),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12131829102127960),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((527,4301,0,0),[(14148475504056880,15327515129394953),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(10763603109415485,12534079091629646),(-6799241983428197,-6459279884256787),(0,2152720621883097)]),((527,4301,1,0),[(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8910833031354369,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((527,4301,2,0),[(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12842226186773441),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((527,4306,0,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-19556838147299957,-16318180760227671),(10390715868908314,12916323731298582),(-7835877122920620,-5439393586742557),(1216776062139497,4305441243766194)]),((527,4306,1,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8072702332061613),(-19576399622353433,-16318180760227671),(10010960819113387,12916323731298582),(-7822346147912178,-5439393586742557),(1106936509819662,4305441243766194)]),((527,4306,2,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(6996342021120065,7534522176590839),(-19596974947755023,-16318180760227671),(9629971422732591,12835799369961199),(-7809027742806148,-5439393586742557),(996445556849724,4305441243766194)]),((527,4306,3,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(6458161865649291,6996342021120065),(-19620516884303154,-16318180760227671),(9247204365506880,12310140662606395),(-7797693803839922,-5439393586742557),(884797358919538,4305441243766194)]),((527,4306,4,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8072702332061613,8610882487532388),(-21757574346970227,-16318180760227671),(9628316259797540,12916323731298582),(-8159090380113836,-5439393586742557),(494745999512532,4305441243766194)]),((527,4306,5,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8072702332061613),(-21757574346970227,-16318180760227671),(9235822147952648,12916323731298582),(-8159090380113836,-5439393586742557),(373597007808444,4305441243766194)]),((527,4306,6,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(6996342021120065,7534522176590839),(-21757574346970227,-16318180760227671),(8842646371268158,12729958293534528),(-8159090380113836,-5439393586742557),(250644414525588,4305441243766194)]),((527,4306,7,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(8610882487532388,12257696425089651),(-8159090380113836,-5439393586742557),(129496143397441,4305441243766194)]),((527,4306,20,0),[(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12868381652257328),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L4280S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4280S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4280S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L4298S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4298S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4298S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L4298S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4298S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4298S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L4301S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4301S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4301S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L4301S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4301S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4301S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L4301S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4301S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4301S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L4306S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4306S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4306S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L4306S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4306S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4306S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L4306S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4306S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4306S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L4306S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4306S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4306S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L4306S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4306S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4306S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L4306S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4306S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4306S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L4306S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4306S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4306S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L4306S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4306S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4306S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L4306S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4306S15O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4306S15O0.localLedger at h
  simp at h
theorem linksP527L4306S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4306S20O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4306S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0049
