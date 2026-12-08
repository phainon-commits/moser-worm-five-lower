import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0525Block0000
import Cloud.Route.Crop.Target0525
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0525Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((525,118,1,0),[(16506554754733027,17096074567402063),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,3229080932824645),(-19037877553598949,-16318180760227671),(6458161865649291,8229543611820509),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]),((525,118,2,0),[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-19037877553598949),(4305441243766194,8159080652338640),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]),((525,118,3,0),[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-19037877553598949),(4643186716237008,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]),((525,118,4,0),[(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-19037877553598949,-16318180760227671),(4305441243766194,7483703558395592),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]),((525,410,0,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-21757574346970227,-16318180760227671),(10220895575311308,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,410,1,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8998460109736072,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,410,2,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(9247563932901129,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,410,3,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10748464529484058),(-21757574346970227,-16318180760227671),(9610521636949874,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]),((525,410,4,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(9001736568536976,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]),((525,410,5,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,14058394803395199),(-5439393586742557,0),(-2152720621883098,0)]),((525,410,6,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,14914480813970325),(-5439393586742557,0),(-2152720621883098,0)]),((525,410,7,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(9251909726397556,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]),((525,410,9,0),[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12904638151273452),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((525,410,12,0),[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12606557502016756),(-5439393586742557,0),(-2152720621883098,0)]),((525,410,13,0),[(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8630889999092959,10763603109415485),(-16318180760227671,-12077447235907534),(9120612863725107,11174092884795410),(-5439393586742557,0),(-1823888673794775,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0525.rows batchQueries = true := by native_decide
theorem linksP525L118S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L118S1O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L118S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP525L118S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L118S2O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L118S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP525L118S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L118S3O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L118S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP525L118S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L118S4O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L118S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP525L410S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L410S0O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L410S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP525L410S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L410S1O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L410S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP525L410S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L410S2O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L410S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP525L410S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L410S3O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L410S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP525L410S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L410S4O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L410S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP525L410S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L410S5O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L410S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP525L410S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L410S6O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L410S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP525L410S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L410S7O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L410S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP525L410S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L410S9O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L410S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP525L410S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L410S12O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L410S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP525L410S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L410S13O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L410S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP525L457S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P525L457S0O0.localLedger k = some b → Target0525.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P525L457S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0525Block0000
