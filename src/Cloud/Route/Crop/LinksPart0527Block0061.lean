import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0061
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0061
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,5142,5,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,0),(8610882487532388,11267297220955648),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,5631,1,0),[(9432317002704587,14148475504056880),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(12916323731298582,13992684042240130),(-13598483966856393,-12238635570170754),(13356306679918230,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((527,5631,2,0),[(9432317002704587,14148475504056880),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(12916323731298582,13992684042240130),(-13598483966856393,-12238635570170754),(15069044353181679,17022709474414703),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((527,5631,3,0),[(9432317002704587,14148475504056880),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(12916323731298582,13992684042240130),(-13598483966856393,-12238635570170754),(15069044353181679,17022683533680850),(-4079545190056918,-2719696793371279),(2152720621883097,4265535748187990)]),((527,5631,4,0),[(9432317002704587,14148475504056880),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(12916323731298582,13992684042240130),(-13598483966856393,-12238635570170754),(15069044353181679,16680248552990047),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((527,5631,5,0),[(9432317002704587,14148475504056880),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(12916323731298582,13992684042240130),(-13598483966856393,-12238635570170754),(15069044353181679,16680223332832134),(-4079545190056918,-2719696793371279),(2152720621883097,3633432842344419)]),((527,5659,3,0),[(9432317002704587,18864634005409174),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(10763603109415485,12795854963282214),(-10878787173485114,-8159090380113836),(12916323731298582,13454503886769356),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,5659,4,0),[(9432317002704587,18864634005409174),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(9053593536662311,10763603109415485),(-10878787173485114,-8159090380113836),(14530864197710904,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,5659,12,0),[(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(15069044353181679,16442165218257150),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,5659,13,0),[(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(15069044353181679,16442165218257150),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,5659,14,0),[(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(15069044353181679,16442165218257150),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,5812,0,0),[(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(0,7074237752028440),(-5439393586742557,0),(8610882487532388,14483326361772204),(-18229746232144034,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L5142S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5142S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5142S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L5631S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5631S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5631S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L5631S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5631S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5631S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L5631S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5631S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5631S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L5631S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5631S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5631S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L5631S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5631S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5631S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L5631S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5631S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5631S6O0.localLedger at h
  simp at h
theorem linksP527L5631S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5631S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5631S7O0.localLedger at h
  simp at h
theorem linksP527L5659S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5659S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5659S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L5659S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5659S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5659S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L5659S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5659S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5659S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L5659S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5659S13O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5659S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L5659S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5659S14O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5659S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L5812S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5812S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5812S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L5812S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5812S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5812S1O0.localLedger at h
  simp at h
theorem linksP527L5812S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L5812S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L5812S2O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0061
