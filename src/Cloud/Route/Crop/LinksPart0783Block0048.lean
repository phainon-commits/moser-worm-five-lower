import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0048
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0048
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,6457,3,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(5381801554707742,5919981710178516),(-21757574346970227,-16318180760227671),(8610882487532388,10952585678994998),(-5439393586742557,-2719696793371279),(0,3607064806958120)]),((783,6457,4,0),[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12499630517647934),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6457,5,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12125880747740129),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6467,1,0),[(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-19037877553598949,-17071672609563474),(6996342021120065,7534522176590839),(-18301271320562022,-16318180760227671),(7842218191195957,8610882487532388),(-5439393586742557,-2719696793371279),(0,2580500616952422)]),((783,6467,2,0),[(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(6458161865649291,6996342021120065),(-20128757830027110,-16318180760227671),(7144400200741676,8610882487532388),(-5439393586742557,-2719696793371279),(0,3271176258685663)]),((783,6467,3,0),[(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(6547070128052988,8610882487532388),(-5439393586742557,-2719696793371279),(0,3780180294330481)]),((783,6467,4,0),[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(5026900610248378,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6480,0,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(6996342021120065,7534522176590839),(-21757574346970227,-16318180760227671),(8610882487532388,12591011796679013),(-5439393586742557,-2719696793371279),(0,4196700569755438)]),((783,6480,1,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(8610882487532388,12060438040834883),(-5439393586742557,-2719696793371279),(0,4100852440469948)]),((783,6488,0,0),[(14148475504056880,15327515129394953),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(9422741708614855,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,2690900777353871)]),((783,6488,1,0),[(14148475504056880,16506554754733027),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8796981312198502,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,6488,2,0),[(14148475504056880,16506554754733027),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,14071837147562974),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,6488,3,0),[(14148475504056880,16506554754733027),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,14093816875472363),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,6488,5,0),[(14148475504056880,16506554754733027),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21445972090192313,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15611599125186497),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,6488,6,0),[(14148475504056880,16506554754733027),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(9468946479063855,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L6457S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6457S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6457S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L6457S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6457S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6457S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L6457S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6457S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6457S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L6467S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6467S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6467S0O0.localLedger at h
  simp at h
theorem linksP783L6467S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6467S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6467S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L6467S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6467S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6467S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L6467S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6467S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6467S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L6467S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6467S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6467S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L6480S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6480S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6480S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L6480S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6480S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6480S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L6488S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6488S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6488S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L6488S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6488S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6488S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L6488S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6488S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6488S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L6488S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6488S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6488S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L6488S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6488S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6488S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L6488S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6488S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6488S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0048
