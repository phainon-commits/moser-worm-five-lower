import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0241Block0005
import Cloud.Route.Crop.Target0241
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0241Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((241,282,5,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12117357054941382,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((241,282,9,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12117357054941382,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((241,307,0,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8021411016049477,-4305441243766195),(0,5439393586742556),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((241,307,1,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8592297392878126,-4305441243766195),(0,5439393586742556),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((241,307,2,0),[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8081858690536014,-4305441243766195),(0,5439393586742556),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((241,326,2,0),[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8453322793560936,-4305441243766195),(0,5439393586742556),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((241,340,0,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-7613565033794805,-4305441243766195),(10878787173485113,16318180760227669),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((241,340,1,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8090321854955769,-4305441243766195),(10878787173485113,16318180760227669),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((241,340,2,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8569804614899187,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((241,340,6,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-751933243576764),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0241.rows batchQueries = true := by native_decide
theorem linksP241L282S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L282S0O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L282S0O0.localLedger at h
  simp at h
theorem linksP241L282S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L282S1O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L282S1O0.localLedger at h
  simp at h
theorem linksP241L282S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L282S2O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L282S2O0.localLedger at h
  simp at h
theorem linksP241L282S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L282S5O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L282S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP241L282S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L282S8O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L282S8O0.localLedger at h
  simp at h
theorem linksP241L282S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L282S9O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L282S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP241L307S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L307S0O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L307S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP241L307S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L307S1O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L307S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP241L307S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L307S2O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L307S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP241L326S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L326S2O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L326S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP241L326S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L326S3O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L326S3O0.localLedger at h
  simp at h
theorem linksP241L326S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L326S5O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L326S5O0.localLedger at h
  simp at h
theorem linksP241L340S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L340S0O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L340S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP241L340S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L340S1O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L340S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP241L340S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L340S2O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L340S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP241L340S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L340S6O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L340S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0241Block0005
