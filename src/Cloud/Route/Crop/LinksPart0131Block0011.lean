import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0131Block0011
import Cloud.Route.Crop.Target0131
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0131Block0011
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((131,2811,8,0),[(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-3585534718435527),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((131,2811,9,0),[(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-3300622594489262),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((131,2811,11,0),[(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-4922260733914320),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((131,3331,1,0),[(56593902016227524,61310060517579817),(0,14148475504056880),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1732072166895707,0),(-16318180760227671,-10878787173485114),(-5095415132387462,-56393714245963),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]),((131,3331,2,0),[(56593902016227524,61310060517579817),(0,14148475504056880),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-5832894343176159,-56393714245963),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]),((131,3340,0,0),[(61310060517579817,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-5683732961789827,0),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]),((131,3340,1,0),[(61310060517579817,66026219018932111),(0,14148475504056880),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-19711560933794136,-10878787173485114),(-6055844862585150,0),(-8159090380113836,-5439393586742557),(4305441243766194,6307636434007822)]),((131,3340,2,0),[(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2144658097686194,0),(-21757574346970227,-10878787173485114),(-6715269125784142,-738562957003026),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]),((131,3340,3,0),[(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-17849816082395596,-10878787173485114),(-6838391774988928,-2126007430621356),(-8159090380113836,-5439393586742557),(4305441243766194,5854638442753044)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0131.rows batchQueries = true := by native_decide
theorem linksP131L2811S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2811S8O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2811S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP131L2811S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2811S9O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2811S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP131L2811S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2811S10O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2811S10O0.localLedger at h
  simp at h
theorem linksP131L2811S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2811S11O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2811S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP131L3267S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L3267S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L3267S0O0.localLedger at h
  simp at h
theorem linksP131L3267S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L3267S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L3267S1O0.localLedger at h
  simp at h
theorem linksP131L3267S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L3267S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L3267S2O0.localLedger at h
  simp at h
theorem linksP131L3331S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L3331S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L3331S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP131L3331S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L3331S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L3331S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP131L3331S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L3331S3O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L3331S3O0.localLedger at h
  simp at h
theorem linksP131L3340S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L3340S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L3340S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP131L3340S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L3340S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L3340S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP131L3340S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L3340S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L3340S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP131L3340S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L3340S3O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L3340S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0131Block0011
