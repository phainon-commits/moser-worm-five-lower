import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0641Block0001
import Cloud.Route.Crop.Target0641
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0641Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((641,1039,3,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-482919186603087),(-5439393586742557,0),(-2152720621883098,0)]),((641,1042,0,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-3767261088295421,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2141823351936741),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((641,1042,1,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-3767261088295421),(-10878787173485114,-8159090380113836),(-4305441243766195,-2519241573957017),(-5439393586742557,-2719696793371279),(-2116713442142345,0)]),((641,1042,2,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-1426390882619889),(-5439393586742557,0),(-2152720621883098,0)]),((641,1102,1,0),[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(224607048626902978,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2840682574624869),(-4079545190056918,-2719696793371279),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0641.rows batchQueries = true := by native_decide
theorem linksP641L1039S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L1039S3O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L1039S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP641L1042S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L1042S0O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L1042S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP641L1042S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L1042S1O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L1042S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP641L1042S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L1042S2O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L1042S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP641L1102S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L1102S1O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L1102S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0641Block0001
