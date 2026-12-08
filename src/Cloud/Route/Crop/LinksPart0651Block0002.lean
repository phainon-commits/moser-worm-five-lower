import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0651Block0002
import Cloud.Route.Crop.Target0651
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0651Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((651,319,7,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8570527352567388)]),((651,324,1,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(0,538180155470774),(-10878787173485114,-8159090380113836),(-3220991026742008,0),(-5439393586742557,0),(0,4305441243766194)]),((651,324,2,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(0,538180155470774),(-10878787173485114,-8159090380113836),(-2685551221572496,0),(-5439393586742557,0),(0,4305441243766194)]),((651,324,4,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-3717065768288600,0),(-5439393586742557,0),(4305441243766194,7743329952018008)]),((651,324,5,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4264430384695448,0),(-5439393586742557,0),(4305441243766194,8570527352567388)]),((651,324,6,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4127121036376475,0),(-5439393586742557,0),(4305441243766194,7743329952018008)]),((651,324,7,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8570527352567388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0651.rows batchQueries = true := by native_decide
theorem linksP651L319S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L319S7O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L319S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP651L324S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L324S0O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L324S0O0.localLedger at h
  simp at h
theorem linksP651L324S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L324S1O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L324S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP651L324S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L324S2O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L324S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP651L324S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L324S4O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L324S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP651L324S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L324S5O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L324S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP651L324S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L324S6O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L324S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP651L324S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L324S7O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L324S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0651Block0002
