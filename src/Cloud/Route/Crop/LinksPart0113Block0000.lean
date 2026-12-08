import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0000
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,23,3,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(6478750161417808,10878787173485113),(-11177626589207030,-8610882487532389),(10878787173485113,15301047468129656),(-16749726485161417,-15069044353181680),(5439393586742556,9840169189148751),(-8610882487532389,-4305441243766195)]),((113,31,8,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14395748282554447,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]),((113,48,0,0),[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(15683840466089221,16318180760227669),(-13318551382946118,-12916323731298583),(10878787173485113,11511553009193834),(-16461065204597358,-16145404664123229),(965600583145849,5439393586742556),(-6765788704964133,-4305441243766195)]),((113,48,2,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(13950979268538799,16318180760227669),(-14385491604619088,-12916323731298583),(10878787173485113,13086309036785936),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-4305441243766195,0)]),((113,48,4,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(14010294197647060,16318180760227669),(-14348678820976992,-12916323731298583),(10878787173485113,13070039873204052),(-16631629132564836,-15069044353181680),(5439393586742556,7746657571710679),(-8174185365200871,-4305441243766195)]),((113,48,5,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-16943619059198673,-15069044353181680),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]),((113,48,6,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(13950828668167260,16318180760227669),(-14385585279491337,-12916323731298583),(10878787173485113,13086454593125892),(-17221764975064777,-15069044353181680),(5439393586742556,9488817801771695),(-4305441243766195,0)]),((113,48,12,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-14805710596346013,-12916323731298583),(10878787173485113,16318180760227669),(-16943619059198673,-15069044353181680),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]),((113,48,13,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-16943619059198673,-15069044353181680),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]),((113,56,1,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-17198957305399892,-12916323731298583),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]),((113,56,3,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-17199045936240559,-12916323731298583),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((113,56,7,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-13470227574364374,-12916323731298583),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L23S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L23S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L23S0O0.localLedger at h
  simp at h
theorem linksP113L23S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L23S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L23S1O0.localLedger at h
  simp at h
theorem linksP113L23S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L23S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L23S2O0.localLedger at h
  simp at h
theorem linksP113L23S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L23S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L23S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L31S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L31S8O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L31S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L48S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L48S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L48S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L48S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L48S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L48S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L48S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L48S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L48S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L48S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L48S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L48S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L48S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L48S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L48S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L48S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L48S12O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L48S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L48S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L48S13O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L48S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L56S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L56S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L56S0O0.localLedger at h
  simp at h
theorem linksP113L56S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L56S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L56S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L56S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L56S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L56S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L56S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L56S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L56S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0000
