import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0898Block0009
import Cloud.Route.Crop.Target0898
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0898Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((898,2249,1,0),[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-3531321466985151),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((898,2249,2,0),[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-1593070185692781),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((898,2249,3,0),[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-862117231196100),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((898,2249,4,0),[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-1593069465116841),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((898,2249,5,0),[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-1593070185692781),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((898,2249,6,0),[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-2324022419613522),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((898,2249,7,0),[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4262272980329952),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((898,2249,8,0),[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4998218805517521),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((898,2260,1,0),[(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-14610921625838925,-8610882487532389),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((898,2260,2,0),[(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-14106251133899548,-8610882487532389),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((898,2260,3,0),[(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-13497101454060819,-8610882487532389),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((898,2260,5,0),[(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(222838489188895868,226375608064910089),(-10878787173485114,-5531289356995066),(-6458161865649292,-4305441243766195),(-16225788513152239,-10878787173485114),(-12871237294709052,-8957596968733103),(-1359848396685640,0),(2152720621883097,4189973272776057)]),((898,2260,6,0),[(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-14065858528985647,-8610882487532389),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((898,2260,7,0),[(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-14401806885061156,-8610882487532389),(-1359848396685640,0),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0898.rows batchQueries = true := by native_decide
theorem linksP898L2249S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2249S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2249S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP898L2249S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2249S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2249S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP898L2249S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2249S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2249S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP898L2249S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2249S4O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2249S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP898L2249S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2249S5O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2249S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP898L2249S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2249S6O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2249S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP898L2249S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2249S7O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2249S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP898L2249S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2249S8O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2249S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP898L2260S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2260S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2260S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP898L2260S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2260S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2260S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP898L2260S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2260S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2260S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP898L2260S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2260S4O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2260S4O0.localLedger at h
  simp at h
theorem linksP898L2260S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2260S5O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2260S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP898L2260S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2260S6O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2260S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP898L2260S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2260S7O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2260S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP898L2260S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2260S8O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2260S8O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0898Block0009
