import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0225Block0003
import Cloud.Route.Crop.Target0225
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0225Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((225,308,0,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-11831730840238201,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-12378143575827809),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]),((225,314,0,0),[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(212227132560853208,219301370312881648),(16318180760227669,19037877553598947),(-10111128801161452,-8610882487532389),(10878787173485113,13598483966856391),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-6277022044604867)]),((225,314,1,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-12274005940924195,-8610882487532389),(10878787173485113,16318180760227669),(-11839963420357035,-11301783264886261),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]),((225,314,2,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-12754421126134465,-8610882487532389),(10878787173485113,16318180760227669),(-12378143575827809,-11839963420357035),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]),((225,319,0,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-11301783264886261,-10763603109415486),(-10878787173485114,-5439393586742557),(-15477033730048488,-12916323731298583)]),((225,319,1,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-11839963420357035,-11301783264886261),(-10878787173485114,-5439393586742557),(-15980564270850184,-12916323731298583)]),((225,319,3,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12378143575827809,-11839963420357035),(-10878787173485114,-5439393586742557),(-16477009388430131,-12916323731298583)]),((225,319,4,0),[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-12378143575827809),(-10878787173485114,-5439393586742557),(-16958531378284823,-12916323731298583)]),((225,319,5,0),[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-8610882487532389,-4470011421061596),(10878787173485113,16318180760227669),(-11301783264886261,-10763603109415486),(-10878787173485114,-5439393586742557),(-15477056788478580,-12916323731298583)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0225.rows batchQueries = true := by native_decide
theorem linksP225L284S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L284S2O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L284S2O0.localLedger at h
  simp at h
theorem linksP225L284S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L284S4O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L284S4O0.localLedger at h
  simp at h
theorem linksP225L284S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L284S5O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L284S5O0.localLedger at h
  simp at h
theorem linksP225L284S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L284S6O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L284S6O0.localLedger at h
  simp at h
theorem linksP225L284S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L284S7O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L284S7O0.localLedger at h
  simp at h
theorem linksP225L294S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L294S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L294S0O0.localLedger at h
  simp at h
theorem linksP225L308S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L308S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L308S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP225L314S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L314S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L314S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP225L314S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L314S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L314S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP225L314S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L314S2O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L314S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP225L319S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L319S0O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L319S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP225L319S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L319S1O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L319S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP225L319S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L319S2O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L319S2O0.localLedger at h
  simp at h
theorem linksP225L319S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L319S3O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L319S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP225L319S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L319S4O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L319S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP225L319S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P225L319S5O0.localLedger k = some b → Target0225.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P225L319S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0225Block0003
