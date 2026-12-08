import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0055
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0055
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,4736,18,0),[(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,0),(12916323731298582,16955414887342682),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,4736,20,0),[(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,11300782384905073),(-8159090380113836,-5439393586742557),(9532361485272874,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,4736,21,0),[(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,11300748517835876),(-8159090380113836,-5439393586742557),(9532468851087990,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((527,4736,23,0),[(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,11038042382644279),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,4736,24,0),[(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,10920716766879844),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,4736,25,0),[(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,10792132872622923),(-5439393586742557,-2719696793371279),(9117793250070403,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,4736,26,0),[(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,10663067633637829),(-2719696793371279,0),(9373360639420663,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,4736,29,0),[(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(12916323731298582,16955414887342682),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,4736,33,0),[(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(12916323731298582,16955414887342682),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,4913,0,0),[(9432317002704587,11790396253380733),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(-21077650148627408,-20397725950284588),(9687242798473936,10669848973812738),(-16318180760227671,-14958332363542032),(11654609671213271,12916323731298582),(-5439393586742557,-4759469388399738),(0,2152720621883097)]),((527,4913,2,0),[(9432317002704587,14148475504056880),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8799732471138870,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(154884195504824,2152720621883097)]),((527,4954,0,0),[(11790396253380733,12969435878718806),(314803579965265592,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,14854593747565403),(-5439393586742557,-4759469388399738),(1076360310941548,2152720621883097)]),((527,4954,2,0),[(11790396253380733,14148475504056880),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(11374434613499060,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]),((527,4954,4,0),[(11790396253380733,14148475504056880),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,14710720673005514),(-5439393586742557,-4079545190056918),(664007846755744,2152720621883097)]),((527,4954,5,0),[(11790396253380733,14148475504056880),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(118854677909919,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L4736S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4736S18O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4736S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L4736S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4736S20O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4736S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L4736S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4736S21O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4736S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L4736S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4736S23O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4736S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L4736S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4736S24O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4736S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L4736S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4736S25O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4736S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L4736S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4736S26O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4736S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L4736S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4736S29O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4736S29O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L4736S33O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4736S33O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4736S33O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L4913S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4913S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4913S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L4913S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4913S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4913S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L4913S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4913S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4913S3O0.localLedger at h
  simp at h
theorem linksP527L4954S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4954S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4954S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L4954S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4954S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4954S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L4954S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4954S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4954S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L4954S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4954S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4954S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0055
