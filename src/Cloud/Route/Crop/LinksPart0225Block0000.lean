import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0225Block0000
import Cloud.Route.Crop.Target0225
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0225Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((225,35,0,0),[(56593902016227524,75458536021636699),(0,14148475504056880),(196310097618789216,198078657056796327),(0,10878787173485113),(-6413530833054080,0),(10878787173485113,21757574346970226),(-8610882487532389,-3026189806443932),(-10878787173485114,0),(-8610882487532389,-6458161865649292)]),((225,175,0,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(16318180760227669,21479183435284394),(-16574027733042797,-12916323731298583),(5715720768935143,10878787173485113),(-15607224508652455,-15069044353181680),(-5439393586742557,0),(-12432141375072011,-8610882487532389)]),((225,175,1,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(16318180760227669,21738008548461108),(-17221764975064777,-12916323731298583),(5457113269692423,10878787173485113),(-16145404664123229,-15607224508652455),(-5439393586742557,0),(-12733580628786815,-8610882487532389)]),((225,175,2,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(16318180760227669,21061290462693014),(-15418695901915381,-12916323731298583),(6134368905112040,10878787173485113),(-16683584819594003,-16145404664123229),(-5439393586742557,0),(-12357109964128138,-8610882487532389)]),((225,186,0,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(-12865270925922711,-8610882487532389),(10878787173485113,16318180760227669),(-15607224508652455,-15069044353181680),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]),((225,209,2,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4692848089472008),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,-180952471299925)]),((225,209,4,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4417763900776575),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0225.rows batchQueries = true := by native_decide
theorem linksP225L35S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L35S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L35S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP225L35S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L35S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L35S1O0.localLedger at h
  simp at h
theorem linksP225L175S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L175S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L175S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP225L175S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L175S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L175S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP225L175S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L175S2O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L175S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP225L178S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L178S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L178S0O0.localLedger at h
  simp at h
theorem linksP225L178S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L178S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L178S1O0.localLedger at h
  simp at h
theorem linksP225L178S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L178S2O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L178S2O0.localLedger at h
  simp at h
theorem linksP225L178S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L178S3O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L178S3O0.localLedger at h
  simp at h
theorem linksP225L186S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L186S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L186S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP225L209S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L209S2O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L209S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP225L209S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L209S4O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L209S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP225L223S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L223S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L223S0O0.localLedger at h
  simp at h
theorem linksP225L223S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L223S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L223S1O0.localLedger at h
  simp at h
theorem linksP225L226S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L226S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L226S0O0.localLedger at h
  simp at h
theorem linksP225L226S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L226S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L226S1O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0225Block0000
