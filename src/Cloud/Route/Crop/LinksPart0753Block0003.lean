import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0753Block0003
import Cloud.Route.Crop.Target0753
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0753Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((753,403,9,0),[(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]),((753,403,10,0),[(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]),((753,403,11,0),[(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]),((753,403,12,0),[(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]),((753,403,13,0),[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]),((753,403,14,0),[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13619768699271285,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]),((753,403,15,0),[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]),((753,403,16,0),[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]),((753,422,1,0),[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5559965397118400,10878787173485113),(-11488489535070114,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5317967893877364),(-8610882487532389,-4305441243766195)]),((753,422,2,0),[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-11428045463463279,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((753,426,3,0),[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4625614030778978),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0753.rows batchQueries = true := by native_decide
theorem linksP753L403S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L403S4O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L403S4O0.localLedger at h
  simp at h
theorem linksP753L403S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L403S9O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L403S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP753L403S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L403S10O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L403S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP753L403S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L403S11O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L403S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP753L403S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L403S12O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L403S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP753L403S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L403S13O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L403S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP753L403S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L403S14O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L403S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP753L403S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L403S15O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L403S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP753L403S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L403S16O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L403S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP753L403S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L403S20O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L403S20O0.localLedger at h
  simp at h
theorem linksP753L422S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L422S0O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L422S0O0.localLedger at h
  simp at h
theorem linksP753L422S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L422S1O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L422S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP753L422S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L422S2O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L422S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP753L426S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L426S0O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L426S0O0.localLedger at h
  simp at h
theorem linksP753L426S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L426S1O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L426S1O0.localLedger at h
  simp at h
theorem linksP753L426S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L426S3O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L426S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0753Block0003
