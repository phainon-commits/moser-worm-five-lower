import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0737Block0001
import Cloud.Route.Crop.Target0737
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0737Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((737,669,0,0),[(56593902016227524,75458536021636699),(307729342213237151,311266461089251372),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-15905983219869048,-8610882487532389)]),((737,679,0,0),[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-10333416390705295,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]),((737,679,1,0),[(56593902016227524,75458536021636699),(307729342213237151,311266461089251372),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-10065671988538566,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]),((737,684,0,0),[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17160177349440560,-8732527956059397)]),((737,759,0,0),[(66026219018932111,75458536021636699),(318340698841279812,321877817717294032),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-15604866063599593,-8610882487532389)]),((737,759,1,0),[(56593902016227524,75458536021636699),(318340698841279812,325414936593308252),(198078657056796327,212227132560853208),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,-138279243534724)]),((737,759,7,0),[(56593902016227524,75458536021636699),(318340698841279812,325414936593308252),(212227132560853208,226375608064910089),(11204401029423702,21757574346970226),(-9997060188647532,-8610882487532389),(10878787173485113,20440732624566200),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-13395589597883947,-8610882487532389)]),((737,759,8,0),[(56593902016227524,75458536021636699),(318340698841279812,325414936593308252),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-16366970236574811,-8610882487532389)]),((737,759,9,0),[(56593902016227524,75458536021636699),(318340698841279812,325414936593308252),(198078657056796327,212227132560853208),(11239170259698882,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,21424197005849992),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,-2492266093052978)]),((737,759,10,0),[(56593902016227524,75458536021636699),(318340698841279812,325414936593308252),(198078657056796327,212227132560853208),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,-1927841841257650)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0737.rows batchQueries = true := by native_decide
theorem linksP737L669S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L669S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L669S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP737L679S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L679S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L679S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP737L679S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L679S1O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L679S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP737L684S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L684S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L684S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP737L759S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L759S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L759S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP737L759S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L759S1O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L759S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP737L759S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L759S7O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L759S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP737L759S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L759S8O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L759S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP737L759S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L759S9O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L759S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP737L759S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L759S10O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L759S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP737L1016S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1016S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1016S0O0.localLedger at h
  simp at h
theorem linksP737L1026S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1026S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1026S0O0.localLedger at h
  simp at h
theorem linksP737L1026S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1026S1O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1026S1O0.localLedger at h
  simp at h
theorem linksP737L1026S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1026S2O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1026S2O0.localLedger at h
  simp at h
theorem linksP737L1026S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1026S3O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1026S3O0.localLedger at h
  simp at h
theorem linksP737L1026S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L1026S4O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L1026S4O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0737Block0001
