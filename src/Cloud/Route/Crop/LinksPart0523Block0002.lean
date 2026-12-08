import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0523Block0002
import Cloud.Route.Crop.Target0523
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0523Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((523,365,2,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-2719696793371279,0),(0,4253505732863358)]),((523,367,3,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,1076360310941548),(-10878787173485114,-8159090380113836),(-3927403326437192,0),(-2719696793371279,0),(0,4305441243766194)]),((523,367,4,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,1076360310941548),(-8159090380113836,-5439393586742557),(-2906185089333168,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((523,367,5,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,1076360310941548),(-8159090380113836,-5439393586742557),(-2906155545719612,0),(-2719696793371279,0),(0,4123951943390687)]),((523,367,8,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,1076360310941548),(-8159090380113836,-5439393586742557),(-3343491098334307,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((523,367,9,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,1076360310941548),(-8159090380113836,-5439393586742557),(-3343460113568870,0),(-2719696793371279,0),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0523.rows batchQueries = true := by native_decide
theorem linksP523L365S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L365S2O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L365S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP523L367S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L367S3O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L367S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP523L367S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L367S4O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L367S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP523L367S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L367S5O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L367S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP523L367S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L367S8O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L367S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP523L367S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L367S9O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L367S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0523Block0002
