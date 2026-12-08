import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0033
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0033
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2563,1,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(10763603109415485,12355350317681731),(-16318180760227671,-13598483966856393),(16145404664123228,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2577,0,0),[(4716158501352293,5895198126690366),(313035020527258482,313919300246262037),(0,3537118876014220),(-17678029156913310,-16998104958570491),(8610882487532388,9980448751493968),(-13598483966856393,-12238635570170754),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2559613282168647,4305441243766194)]),((527,2577,1,0),[(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10689789471810854),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2577,3,0),[(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10614520270806655),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2577,5,0),[(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10689779383747688),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2605,0,0),[(4716158501352293,9432317002704587),(313035020527258482,313477160386760259),(3537118876014220,7074237752028440),(-16998104958570491,-16658142859399081),(10763603109415485,12916323731298582),(-11558711371827934,-10878787173485114),(15069044353181679,16431776674924702),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2605,1,0),[(4716158501352293,9432317002704587),(313035020527258482,313477160386760259),(3537118876014220,7074237752028440),(-16998104958570491,-16658142859399081),(10763603109415485,12916323731298582),(-11558711371827934,-10878787173485114),(15069044353181679,16431808380266079),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((527,2605,5,0),[(4716158501352293,9432317002704587),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(9619303295935276,10763603109415485),(-13598483966856393,-12238635570170754),(15069044353181679,16122830461063027),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2605,6,0),[(4716158501352293,9432317002704587),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(10763603109415485,12916323731298582),(-12238635570170754,-10878787173485114),(15069044353181679,16885809413229865),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2613,6,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(15069044353181679,16419575162526260),(-5439393586742557,-2719696793371279),(2723681218033605,4305441243766194)]),((527,2613,7,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(15069044353181679,16011231982872726),(-5439393586742557,-2719696793371279),(3039035513733074,4305441243766194)]),((527,2613,12,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(10763603109415485,12764087652374653),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(489867700396164,2152720621883097)]),((527,2613,22,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(15069044353181679,17207448572281322),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((527,2613,24,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(15069044353181679,16600902333315183),(-5439393586742557,-2719696793371279),(6458161865649291,8609542936859224)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2554S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2554S25O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2554S25O0.localLedger at h
  simp at h
theorem linksP527L2563S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2563S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2563S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2577S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2577S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2577S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2577S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2577S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2577S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2577S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2577S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2577S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2577S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2577S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2577S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2605S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2605S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2605S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2605S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2605S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2605S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2605S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2605S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2605S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2605S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2605S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2605S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2613S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2613S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2613S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L2613S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2613S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2613S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L2613S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2613S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2613S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L2613S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2613S22O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2613S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L2613S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2613S24O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2613S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L2613S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2613S25O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2613S25O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0033
