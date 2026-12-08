import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0737Block0005
import Cloud.Route.Crop.Target0737
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0737Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((737,1032,4,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-7640022420597711,-1733885856537640),(0,5439393586742556),(-13414836901827418,-8610882487532389),(-10878787173485114,-5439393586742557),(-9687242798473938,-8610882487532389)]),((737,1032,5,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8591876576528945,-1841013881593828),(0,5439393586742556),(-14372828203042863,-8610882487532389),(-10878787173485114,-5439393586742557),(-10763603109415486,-9687242798473938)]),((737,1032,6,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,-2686421677308473),(0,5439393586742556),(-14765408784000600,-8610882487532389),(-10878787173485114,-5439393586742557),(-11839963420357035,-10763603109415486)]),((737,1032,7,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,-3538615857229611),(0,5439393586742556),(-15157502976198581,-9396024193897472),(-10878787173485114,-5439393586742557),(-12916323731298583,-11839963420357035)]),((737,1032,13,0),[(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(0,5439393586742556),(-6048649911820463,0),(10878787173485113,21757574346970226),(-8610882487532389,-4118966278459201),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]),((737,1032,16,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,-283141668860753),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]),((737,1032,19,0),[(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,-207877511888137),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]),((737,1032,20,0),[(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,-497347278657301),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0737.rows batchQueries = true := by native_decide
theorem linksP737L1032S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S4O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP737L1032S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S5O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP737L1032S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S6O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP737L1032S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S7O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP737L1032S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S8O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S8O0.localLedger at h
  simp at h
theorem linksP737L1032S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S9O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S9O0.localLedger at h
  simp at h
theorem linksP737L1032S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S11O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S11O0.localLedger at h
  simp at h
theorem linksP737L1032S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S12O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S12O0.localLedger at h
  simp at h
theorem linksP737L1032S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S13O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP737L1032S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S14O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S14O0.localLedger at h
  simp at h
theorem linksP737L1032S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S16O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP737L1032S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S17O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S17O0.localLedger at h
  simp at h
theorem linksP737L1032S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S18O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S18O0.localLedger at h
  simp at h
theorem linksP737L1032S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S19O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP737L1032S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S20O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP737L1032S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1032S21O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1032S21O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0737Block0005
