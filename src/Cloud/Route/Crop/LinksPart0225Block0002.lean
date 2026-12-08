import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0225Block0002
import Cloud.Route.Crop.Target0225
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0225Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((225,266,3,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4602966328972858),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]),((225,266,5,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4792581564228023),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]),((225,281,1,0),[(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-16067672534554814,-8610882487532389)]),((225,281,2,0),[(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,16318180760227669),(-16280318097440441,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]),((225,281,4,0),[(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-14776875308939855,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]),((225,281,9,0),[(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,16318180760227669),(-11831452697925215,-8610882487532389),(10878787173485113,16811375359740566),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-15994433916550604,-12045288652264348)]),((225,281,10,0),[(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-14735562528550090,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-16141765755624313,-8786405419121555)]),((225,281,11,0),[(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(11033276493374609,16318180760227669),(-11340140963344530,-8610882487532389),(10878787173485113,16603557655655480),(-12916323731298583,-10763603109415486),(-5439393586742557,-151230875487101),(-16401861244183916,-12109901255686277)]),((225,281,12,0),[(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-14735562528550090,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]),((225,281,13,0),[(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-16067672534554814,-8610882487532389)]),((225,281,14,0),[(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-16067720813142819,-8610882487532389)]),((225,284,0,0),[(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-15970073405734202,-8610882487532389)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0225.rows batchQueries = true := by native_decide
theorem linksP225L266S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L266S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L266S0O0.localLedger at h
  simp at h
theorem linksP225L266S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L266S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L266S1O0.localLedger at h
  simp at h
theorem linksP225L266S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L266S3O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L266S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP225L266S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L266S5O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L266S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP225L266S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L266S7O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L266S7O0.localLedger at h
  simp at h
theorem linksP225L281S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L281S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L281S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP225L281S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L281S2O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L281S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP225L281S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L281S4O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L281S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP225L281S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L281S9O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L281S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP225L281S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L281S10O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L281S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP225L281S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L281S11O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L281S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP225L281S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L281S12O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L281S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP225L281S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L281S13O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L281S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP225L281S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L281S14O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L281S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP225L284S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L284S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L284S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP225L284S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L284S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L284S1O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0225Block0002
