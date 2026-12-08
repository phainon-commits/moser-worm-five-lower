import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0737Block0003
import Cloud.Route.Crop.Target0737
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0737Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((737,1027,7,0),[(56593902016227524,75458536021636699),(297117985585194491,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-486401730122940),(10878787173485113,21757574346970226),(-17221764975064777,-8890826960945678),(-10878787173485114,-5439393586742557),(-10763603109415486,-8610882487532389)]),((737,1031,2,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(196310097618789216,198078657056796327),(1930366739352739,5439393586742556),(-6793710302077890,-4835476729382861),(5439393586742556,9247972499459325),(-13927715474303655,-11476296669582955),(-13598483966856393,-10878787173485114),(-10763603109415486,-9687242798473938)]),((737,1031,3,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,-1074512754230416),(0,5439393586742556),(-14713074794602733,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]),((737,1031,4,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,-1526519232991232),(5439393586742556,10878787173485113),(-14895843117272415,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]),((737,1031,5,0),[(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(0,5439393586742556),(-8610882487532389,-1476006138994704),(5439393586742556,10878787173485113),(-16725737791530250,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]),((737,1031,6,0),[(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,-1900014639592083),(5439393586742556,10878787173485113),(-16725737791530250,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]),((737,1031,7,0),[(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(0,5439393586742556),(-7269412200062138,-690928563888314),(5439393586742556,10878787173485113),(-8610882487532389,-4906751057373597),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]),((737,1031,8,0),[(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(5439393586742556,10878787173485113),(-8372197471889276,-1135202542232920),(0,5439393586742556),(-8610882487532389,-4450215758827497),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]),((737,1031,9,0),[(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(5439393586742556,10878787173485113),(-7941541658241897,-1141513346318762),(5439393586742556,10878787173485113),(-8610882487532389,-4906751057373597),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]),((737,1031,10,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(8887943936608221,10878787173485113),(-6888894780922291,-5846038368904616),(10878787173485113,12700244624057049),(-14404042832204153,-12362438623207241),(-12515604245094262,-10878787173485114),(-10763603109415486,-10128307331580093)]),((737,1031,11,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,-1498521254827795),(0,5439393586742556),(-14713074794602733,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]),((737,1031,12,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,-1950527733588611),(5439393586742556,10878787173485113),(-14895843117272415,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]),((737,1031,13,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,-2374536234185991),(5439393586742556,10878787173485113),(-14895843117272415,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0737.rows batchQueries = true := by native_decide
theorem linksP737L1027S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1027S7O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1027S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP737L1027S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1027S8O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1027S8O0.localLedger at h
  simp at h
theorem linksP737L1031S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S0O0.localLedger at h
  simp at h
theorem linksP737L1031S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S1O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S1O0.localLedger at h
  simp at h
theorem linksP737L1031S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S2O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP737L1031S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S3O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP737L1031S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S4O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP737L1031S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S5O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP737L1031S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S6O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP737L1031S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S7O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP737L1031S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S8O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP737L1031S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S9O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP737L1031S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S10O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP737L1031S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S11O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP737L1031S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S12O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP737L1031S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S13O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0737Block0003
