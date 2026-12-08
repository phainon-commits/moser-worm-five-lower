import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0014Block0000
import Cloud.Route.Crop.Target0014
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0014Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((14,466,13,0),[(9432317002704587,14148475504056880),(0,14148475504056880),(0,7074237752028440),(-21757574346970227,-16535590771231084),(12916323731298582,14983086128677896),(-21646583314297666,-16318180760227671),(10275193134146707,12916323731298582),(-8159090380113836,-5439393586742557),(1076582968907125,4305441243766194)]),((14,466,19,0),[(9432317002704587,14148475504056880),(0,14148475504056880),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,16458819889967137),(-16318180760227671,-10878787173485114),(8670477720681456,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((14,532,0,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(7074237752028440,14148475504056880),(-19037877553598949,-16949653882699349),(8072702332061613,8610882487532388),(-18446374418252138,-16318180760227671),(8610882487532388,10120354334926128),(-8159090380113836,-5439393586742557),(0,3857892247772565)]),((14,532,1,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8072702332061613,8610882487532388),(-21052041870498246,-16318180760227671),(8610882487532388,11377050304162637),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((14,532,2,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8072702332061613),(-20940509685294460,-16318180760227671),(8610882487532388,10941916111045802),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((14,532,3,0),[(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,11835541245810927),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((14,532,4,0),[(16506554754733027,18864634005409174),(0,7074237752028440),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12351342474301342),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((14,532,5,0),[(16506554754733027,18864634005409174),(0,7074237752028440),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12351339591997580),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((14,545,0,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,9149062643003162),(-20279739386238840,-16318180760227671),(7137608051927661,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((14,545,1,0),[(16506554754733027,18864634005409174),(0,7074237752028440),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(5380131980253883,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((14,553,0,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(0,7074237752028440),(-19037877553598949,-17148026997933884),(10225422953944710,10763603109415485),(-18306331204815365,-16318180760227671),(9378493301843984,11406897280189088),(-7239308699000913,-5439393586742557),(2228227612947620,4305441243766194)]),((14,553,1,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(0,7074237752028440),(-19037877553598949,-16997521742418744),(9687242798473936,10225422953944710),(-18449787065905774,-16318180760227671),(8983864844063689,11128690115368052),(-7306121220768820,-5439393586742557),(2055530059620680,4305441243766194)]),((14,553,2,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(0,7074237752028440),(-19037877553598949,-16870597334552517),(9149062643003162,9687242798473936),(-18573081212184370,-16318180760227671),(8610882487532388,10833884483760379),(-7346673072965545,-5439393586742557),(1896808797233336,4305441243766194)]),((14,553,3,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-21449510118059576,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(981141965027949,4305441243766194)]),((14,553,4,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(0,7074237752028440),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-21361367827880501,-16318180760227671),(8610882487532388,12681911010405979),(-8159090380113836,-5439393586742557),(873593844198521,4305441243766194)]),((14,553,5,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(0,7074237752028440),(-21757574346970227,-19037877553598949),(9149062643003162,9687242798473936),(-21262158932409082,-16318180760227671),(8610882487532388,12247826696434276),(-8159090380113836,-5439393586742557),(827620378626382,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0014.rows batchQueries = true := by native_decide
theorem linksP14L466S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L466S13O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L466S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP14L466S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L466S19O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L466S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP14L532S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L532S0O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L532S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP14L532S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L532S1O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L532S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP14L532S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L532S2O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L532S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP14L532S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L532S3O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L532S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP14L532S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L532S4O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L532S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP14L532S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L532S5O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L532S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP14L545S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L545S0O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L545S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP14L545S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L545S1O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L545S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP14L553S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L553S0O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L553S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP14L553S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L553S1O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L553S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP14L553S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L553S2O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L553S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP14L553S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L553S3O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L553S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP14L553S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L553S4O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L553S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP14L553S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P14L553S5O0.localLedger k = some b → Target0014.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P14L553S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0014Block0000
