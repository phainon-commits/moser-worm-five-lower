import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0019
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0019
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2232,0,0),[(4716158501352293,5895198126690366),(313919300246262037,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-16851213121180374),(8341792409797000,8610882487532388),(-15779715256684506,-13598483966856393),(12916323731298582,13966898232213659),(-5439393586742557,-2719696793371279),(1229272290097554,2152720621883097)]),((527,2237,0,0),[(7074237752028440,9432317002704587),(311266461089251372,314803579965265592),(10611356628042660,14148475504056880),(-20737688049455998,-20397725950284588),(8610882487532388,10104893657549350),(-16318180760227671,-14958332363542032),(11148047667430400,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2237,1,0),[(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10574006609134771),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2237,2,0),[(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,3537118876014220),(-21757574346970227,-20397725950284588),(8610882487532388,10574006609134771),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((527,2237,3,0),[(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,3537118876014220),(-21757574346970227,-20397725950284588),(8610882487532388,9773636971421651),(-16318180760227671,-13598483966856393),(11044086573632179,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((527,2238,0,0),[(7074237752028440,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-20737688049455998,-20397725950284588),(8627928431978000,10471979541160528),(-14958332363542032,-13598483966856393),(12916323731298582,13612396486825265),(-5439393586742557,-2719696793371279),(592231277334564,2152720621883097)]),((527,2238,1,0),[(7074237752028440,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-20737688049455998,-20397725950284588),(8610882487532388,10316410077936403),(-16318180760227671,-14958332363542032),(12916323731298582,13436068671910694),(-5439393586742557,-2719696793371279),(246467956375149,2152720621883097)]),((527,2238,4,0),[(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,14124878021958353),(-2719696793371279,0),(0,2152720621883097)]),((527,2238,7,0),[(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,14707821795997369),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2238,9,0),[(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,16321256898917150),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2238,12,0),[(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,16321256898917150),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((527,2241,0,0),[(8253277377366513,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-20737688049455998,-20397725950284588),(10763603109415485,12768519914983926),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2241,1,0),[(8253277377366513,9432317002704587),(311266461089251372,313035020527258482),(0,3537118876014220),(-20737688049455998,-20397725950284588),(10763603109415485,12352749759112903),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2241,2,0),[(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16803382010833939),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2232S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2232S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2232S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2232S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2232S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2232S3O0.localLedger at h
  simp at h
theorem linksP527L2232S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2232S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2232S5O0.localLedger at h
  simp at h
theorem linksP527L2237S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2237S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2237S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2237S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2237S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2237S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2237S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2237S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2237S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2237S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2237S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2237S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2238S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2238S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2238S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2238S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2238S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2238S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2238S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2238S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2238S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2238S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2238S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2238S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2238S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2238S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2238S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L2238S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2238S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2238S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L2241S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2241S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2241S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L2241S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2241S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2241S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L2241S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2241S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2241S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0019
