import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0737Block0004
import Cloud.Route.Crop.Target0737
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0737Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((737,1031,14,0),[(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,-2324023140189463),(5439393586742556,10878787173485113),(-16725737791530250,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]),((737,1031,15,0),[(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,-2748031640786842),(5439393586742556,10878787173485113),(-16725737791530250,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]),((737,1031,17,0),[(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8554965794558957,-1583352498560826),(0,5439393586742556),(-8610882487532389,-4450215758827497),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]),((737,1031,18,0),[(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8124309980911579,-1592098128749210),(5439393586742556,10878787173485113),(-8610882487532389,-4906751057373597),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]),((737,1031,19,0),[(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,-2299281444700600),(0,5439393586742556),(-8610882487532389,-4717995469215304),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]),((737,1031,20,0),[(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8232411504063218,-2318481190632006),(5439393586742556,10878787173485113),(-8610882487532389,-5182549336825945),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]),((737,1031,21,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,-6006705906906924),(10878787173485113,12700244624057049),(-14404042832204153,-12362438623207241),(-12515604245094262,-10878787173485114),(-10763603109415486,-10128307331580093)]),((737,1031,22,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,-6445682931513802),(10878787173485113,12700244624057049),(-14404042832204153,-12362438623207241),(-12515604245094262,-10878787173485114),(-10763603109415486,-10128307331580093)]),((737,1031,23,0),[(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,-4255845442941769),(10878787173485113,16318180760227669),(-14935262944666803,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]),((737,1031,24,0),[(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,-4791056104962240),(10878787173485113,16318180760227669),(-14745070528083395,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]),((737,1032,0,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-7640021700021771,-1094459016836054),(5439393586742556,10878787173485113),(-15398836108422588,-8610882487532389),(-10878787173485114,-5439393586742557),(-9687242798473938,-8610882487532389)]),((737,1032,1,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8591876576528945,-1835264406165542),(5439393586742556,10878787173485113),(-15680398995397970,-8610882487532389),(-10878787173485114,-5439393586742557),(-10763603109415486,-9687242798473938)]),((737,1032,2,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,-2686421677308473),(5439393586742556,10878787173485113),(-17221764975064777,-8950222594559262),(-10878787173485114,-5439393586742557),(-11839963420357035,-10763603109415486)]),((737,1032,3,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,-3538615857229611),(5439393586742556,10878787173485113),(-17221764975064777,-9685531430615536),(-10878787173485114,-5439393586742557),(-12916323731298583,-11839963420357035)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0737.rows batchQueries = true := by native_decide
theorem linksP737L1031S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S14O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP737L1031S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S15O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP737L1031S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S16O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S16O0.localLedger at h
  simp at h
theorem linksP737L1031S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S17O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP737L1031S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S18O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP737L1031S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S19O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP737L1031S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S20O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP737L1031S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S21O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP737L1031S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S22O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP737L1031S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S23O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP737L1031S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S24O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP737L1031S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1031S25O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1031S25O0.localLedger at h
  simp at h
theorem linksP737L1032S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP737L1032S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S1O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP737L1032S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S2O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP737L1032S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S3O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0737Block0004
