import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0241Block0003
import Cloud.Route.Crop.Target0241
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0241Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((241,229,1,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-10304955802788134,-8610882487532389),(0,5439393586742556),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((241,229,2,0),[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(6640151966303362,10878787173485113),(-10365368169053593,-8610882487532389),(0,5439393586742556),(-12378143575827809,-11839963420357035),(0,4240761626781810),(-8584599480107055,-4305441243766195)]),((241,229,3,0),[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(5743695688668487,10878787173485113),(-10936279045464215,-8610882487532389),(0,5439393586742556),(-12916323731298583,-12378143575827809),(0,5136332316585959),(-8610882487532389,-4305441243766195)]),((241,229,4,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-11900979629260531,-8610882487532389),(5439393586742556,10722164228236154),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((241,234,4,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12895447925729855,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]),((241,244,0,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-9937728686292642,-8610882487532389),(666305042853673,5439393586742556),(-11301783264886261,-10763603109415486),(0,4772346350670293),(-8610882487532389,-4305441243766195)]),((241,244,1,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-10525530583321695,-8610882487532389),(194480564004605,5439393586742556),(-11839963420357035,-11301783264886261),(0,5243517987717377),(-8610882487532389,-4305441243766195)]),((241,244,2,0),[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-10165981203470944,-8610882487532389),(0,5439393586742556),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((241,244,3,0),[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-10736866859723653,-8610882487532389),(0,5439393586742556),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((241,244,4,0),[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-11307753236552303,-8610882487532389),(0,5439393586742556),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((241,244,5,0),[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-11860718169167779,-8610882487532389),(0,5439393586742556),(-12916323731298583,-12378143575827809),(0,5439393586742556),(-8610882487532389,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0241.rows batchQueries = true := by native_decide
theorem linksP241L229S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L229S1O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L229S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP241L229S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L229S2O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L229S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP241L229S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L229S3O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L229S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP241L229S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L229S4O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L229S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP241L234S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L234S3O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L234S3O0.localLedger at h
  simp at h
theorem linksP241L234S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L234S4O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L234S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP241L244S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L244S0O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L244S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP241L244S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L244S1O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L244S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP241L244S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L244S2O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L244S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP241L244S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L244S3O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L244S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP241L244S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L244S4O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L244S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP241L244S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L244S5O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L244S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP241L244S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L244S13O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L244S13O0.localLedger at h
  simp at h
theorem linksP241L261S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L261S0O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L261S0O0.localLedger at h
  simp at h
theorem linksP241L261S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L261S1O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L261S1O0.localLedger at h
  simp at h
theorem linksP241L261S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P241L261S2O0.localLedger k = some b → Target0241.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P241L261S2O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0241Block0003
