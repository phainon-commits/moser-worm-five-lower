import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0643Block0003
import Cloud.Route.Crop.Target0643
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0643Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((643,2500,3,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,-2639107940487229),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((643,2739,0,0),[(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-5381801554707744,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,-2919453054123371),(-2719696793371279,0),(223207765019706,2152720621883097)]),((643,2739,1,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-6095939149059734,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,-2828376578715072),(-2719696793371279,0),(140788288959124,2152720621883097)]),((643,2739,6,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,-2313831314088738),(-2719696793371279,0),(0,2152720621883097)]),((643,2739,7,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6109702870096918,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]),((643,2801,0,0),[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(219301370312881648,226375608064910089),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4453121121019106),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((643,2801,2,0),[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(0,3439380300448398)]),((643,2813,2,0),[(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-6458161865649292,-4446720965516657),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((643,2813,6,0),[(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-4305441243766195,-2478369065466824),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((643,2813,7,0),[(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-4305441243766195,-2235887335193852),(-1359848396685640,0),(0,2152720621883097)]),((643,2830,0,0),[(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-10878787173485114,-8159090380113836),(-6258898118552448,-4305441243766195),(-2719696793371279,-1359848396685640),(2152720621883097,3883484222871075)]),((643,2830,3,0),[(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-4305441243766195,-2723207079064835),(-2719696793371279,0),(0,2152720621883097)]),((643,2830,4,0),[(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(219301370312881648,222838489188895868),(-8159090380113836,-6799241983428197),(-5634769826641055,-4305441243766195),(-10878787173485114,-8159090380113836),(-4305441243766195,-3289777206010613),(-2719696793371279,0),(2152720621883097,3434756364638985)]),((643,2831,3,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-6025085637418180,-4305441243766195),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(2152720621883097,4032106613454003)]),((643,2831,7,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(2152720621883097,4209057005981062)]),((643,2831,8,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(2152720621883097,4252097006899917)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0643.rows batchQueries = true := by native_decide
theorem linksP643L2500S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2500S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2500S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP643L2739S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2739S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2739S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP643L2739S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2739S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2739S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP643L2739S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2739S6O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2739S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP643L2739S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2739S7O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2739S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP643L2801S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2801S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2801S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP643L2801S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2801S2O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2801S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP643L2813S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2813S2O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2813S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP643L2813S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2813S6O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2813S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP643L2813S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2813S7O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2813S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP643L2830S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2830S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2830S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP643L2830S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2830S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2830S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP643L2830S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2830S4O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2830S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP643L2831S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2831S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2831S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP643L2831S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2831S7O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2831S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP643L2831S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L2831S8O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L2831S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0643Block0003
