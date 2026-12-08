import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0225Block0004
import Cloud.Route.Crop.Target0225
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0225Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((225,319,6,0),[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-8610882487532389,-4722741902934582),(10878787173485113,16318180760227669),(-11839963420357035,-11301783264886261),(-10878787173485114,-5439393586742557),(-15980112469735566,-12916323731298583)]),((225,319,7,0),[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-8610882487532389,-5219514161991461),(10878787173485113,16318180760227669),(-12378143575827809,-11839963420357035),(-10878787173485114,-5439393586742557),(-16171962931557788,-12916323731298583)]),((225,319,8,0),[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-8610882487532389,-5716288582776161),(10878787173485113,16318180760227669),(-12446828153888821,-12378143575827809),(-10878787173485114,-5439393586742557),(-15947638273830493,-12916323731298583)]),((225,373,1,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-4305441243766195,-751932523000824),(16318180760227669,21757574346970226),(-10757644666964490,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]),((225,381,0,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(-7613559269187282,-4305441243766195),(10878787173485113,16318180760227669),(-9687242798473938,-9149062643003164),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]),((225,381,1,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(-8090321134379828,-4305441243766195),(10878787173485113,16318180760227669),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]),((225,381,2,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(-8569798850291664,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-10225422953944712),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]),((225,381,6,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-751932523000824),(16318180760227669,21757574346970226),(-10757644666964490,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]),((225,402,0,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(2614276893581759,5439393586742556),(-5964479436224759,-4305441243766195),(0,2819369379460332),(-8072702332061615,-7534522176590841),(-5439393586742557,0),(-4305441243766195,-2198628515044660)]),((225,402,1,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(1830741350987781,5439393586742556),(-6423563411871981,-4305441243766195),(0,3600779943606132),(-8610882487532389,-8072702332061615),(-5439393586742557,0),(-4305441243766195,-1619047668919395)]),((225,402,5,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-7786370673512802,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,-133134331320416)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0225.rows batchQueries = true := by native_decide
theorem linksP225L319S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L319S6O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L319S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP225L319S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L319S7O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L319S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP225L319S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L319S8O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L319S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP225L319S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L319S16O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L319S16O0.localLedger at h
  simp at h
theorem linksP225L323S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L323S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L323S0O0.localLedger at h
  simp at h
theorem linksP225L366S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L366S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L366S1O0.localLedger at h
  simp at h
theorem linksP225L366S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L366S3O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L366S3O0.localLedger at h
  simp at h
theorem linksP225L366S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L366S5O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L366S5O0.localLedger at h
  simp at h
theorem linksP225L373S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L373S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L373S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP225L381S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L381S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L381S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP225L381S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L381S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L381S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP225L381S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L381S2O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L381S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP225L381S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L381S6O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L381S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP225L402S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L402S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L402S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP225L402S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L402S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L402S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP225L402S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L402S5O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L402S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0225Block0004
