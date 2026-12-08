import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0020
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0020
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2241,3,0),[(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,11896804612261973),(-16318180760227671,-13598483966856393),(12916323731298582,14817242693695843),(-2719696793371279,0),(0,2152720621883097)]),((527,2241,4,0),[(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12480672164656555),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2241,5,0),[(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12796648317392571),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2241,6,0),[(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16803382010833939),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2241,7,0),[(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12152881448802081),(-16318180760227671,-13598483966856393),(13162672792643569,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((527,2241,8,0),[(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16374653017251135),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((527,2241,9,0),[(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12796648317392571),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((527,2241,10,0),[(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16803382010833939),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((527,2241,11,0),[(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12760531610108881),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((527,2241,12,0),[(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16803357511251966),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((527,2242,0,0),[(7074237752028440,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-20737688049455998,-20397725950284588),(10763603109415485,12897374745794429),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2242,7,0),[(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(10763603109415485,12400275345260618),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((527,2242,8,0),[(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16532902302397530),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((527,2242,11,0),[(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16654336642174008),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]),((527,2242,13,0),[(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17124477135050409),(-2719696793371279,0),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2241S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2241S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2241S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2241S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2241S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2241S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2241S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2241S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2241S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2241S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2241S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2241S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2241S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2241S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2241S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2241S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2241S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2241S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2241S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2241S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2241S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2241S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2241S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2241S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2241S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2241S11O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2241S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2241S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2241S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2241S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L2242S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2242S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2242S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L2242S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2242S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2242S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L2242S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2242S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2242S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L2242S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2242S11O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2242S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L2242S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2242S13O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2242S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP527L2242S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2242S14O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2242S14O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0020
