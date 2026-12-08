import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0898Block0017
import Cloud.Route.Crop.Target0898
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0898Block0017
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((898,3387,0,0),[(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-1036542725628070),(-5439393586742557,0),(0,4305441243766194)]),((898,3387,2,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,-909528245769295),(-5439393586742557,0),(0,4305441243766194)]),((898,3390,0,0),[(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-4305441243766195,-2541918819376693),(-10287833477292842,-5439393586742557),(0,4305441243766194)]),((898,3390,1,0),[(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-2092453811957595),(-10287833477292842,-5439393586742557),(0,4305441243766194)]),((898,3390,3,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,-1313204255056992),(-5439393586742557,0),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0898.rows batchQueries = true := by native_decide
theorem linksP898L3344S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3344S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3344S1O0.localLedger at h
  simp at h
theorem linksP898L3344S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3344S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3344S2O0.localLedger at h
  simp at h
theorem linksP898L3344S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3344S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3344S3O0.localLedger at h
  simp at h
theorem linksP898L3344S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3344S4O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3344S4O0.localLedger at h
  simp at h
theorem linksP898L3344S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3344S5O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3344S5O0.localLedger at h
  simp at h
theorem linksP898L3344S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3344S6O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3344S6O0.localLedger at h
  simp at h
theorem linksP898L3358S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3358S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3358S0O0.localLedger at h
  simp at h
theorem linksP898L3358S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3358S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3358S1O0.localLedger at h
  simp at h
theorem linksP898L3358S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3358S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3358S2O0.localLedger at h
  simp at h
theorem linksP898L3358S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3358S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3358S3O0.localLedger at h
  simp at h
theorem linksP898L3387S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3387S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3387S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP898L3387S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3387S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3387S1O0.localLedger at h
  simp at h
theorem linksP898L3387S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3387S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3387S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP898L3390S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3390S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3390S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP898L3390S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3390S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3390S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP898L3390S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3390S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3390S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0898Block0017
