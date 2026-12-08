import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0241Block0004
import Cloud.Route.Crop.Target0241
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0241Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((241,264,5,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12895447925729855,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((241,264,9,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12523479419546667,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((241,264,15,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12523479419546667,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((241,271,0,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(14445335436467586,16318180760227669),(-9643837465553311,-8610882487532389),(10878787173485113,13717823952662157),(-12916323731298583,-12378143575827809),(0,1866476153023071),(-8610882487532389,-7074221868756258)]),((241,271,1,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(13247172571444026,16318180760227669),(-10269528686679387,-8610882487532389),(10878787173485113,13862009757180170),(-12916323731298583,-11408654764907672),(0,5439393586742556),(-4305441243766195,-2274407163238707)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0241.rows batchQueries = true := by native_decide
theorem linksP241L261S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L261S3O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L261S3O0.localLedger at h
  simp at h
theorem linksP241L264S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L264S0O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L264S0O0.localLedger at h
  simp at h
theorem linksP241L264S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L264S1O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L264S1O0.localLedger at h
  simp at h
theorem linksP241L264S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L264S4O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L264S4O0.localLedger at h
  simp at h
theorem linksP241L264S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L264S5O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L264S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP241L264S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L264S8O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L264S8O0.localLedger at h
  simp at h
theorem linksP241L264S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L264S9O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L264S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP241L264S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L264S14O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L264S14O0.localLedger at h
  simp at h
theorem linksP241L264S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L264S15O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L264S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP241L271S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L271S0O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L271S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP241L271S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L271S1O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L271S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP241L274S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L274S0O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L274S0O0.localLedger at h
  simp at h
theorem linksP241L274S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L274S1O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L274S1O0.localLedger at h
  simp at h
theorem linksP241L274S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L274S2O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L274S2O0.localLedger at h
  simp at h
theorem linksP241L274S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L274S4O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L274S4O0.localLedger at h
  simp at h
theorem linksP241L274S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L274S6O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L274S6O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0241Block0004
