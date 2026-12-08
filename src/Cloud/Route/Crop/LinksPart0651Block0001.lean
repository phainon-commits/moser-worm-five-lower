import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0651Block0001
import Cloud.Route.Crop.Target0651
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0651Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((651,316,5,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,538180155470774),(-16318180760227671,-13598483966856393),(-3822610688003774,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((651,316,7,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4289727644234344,0),(-5439393586742557,0),(4305441243766194,7565612866690385)]),((651,316,8,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,7955946691866020)]),((651,316,9,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,7565612866690385)]),((651,316,10,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,7955946691866020)]),((651,317,0,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(219301370312881648,226375608064910089),(-10198862975142295,-9518938776799475),(0,538180155470774),(-13598483966856393,-10878787173485114),(-3855616668952847,0),(-5439393586742557,0),(0,4305441243766194)]),((651,317,2,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,7289840527971891)]),((651,317,3,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8223692535184629)]),((651,317,4,0),[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,7289840527971891)]),((651,317,5,0),[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8223692535184629)]),((651,319,0,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(0,538180155470774),(-13598483966856393,-10878787173485114),(-4198194323679845,0),(-5439393586742557,0),(0,4305441243766194)]),((651,319,1,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(0,538180155470774),(-13598483966856393,-10878787173485114),(-3729696743947508,0),(-5439393586742557,0),(0,4305441243766194)]),((651,319,2,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(0,538180155470774),(-16318180760227671,-13598483966856393),(-3994402477373658,0),(-5439393586742557,0),(0,4305441243766194)]),((651,319,4,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,7743329952018008)]),((651,319,5,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8570527352567388)]),((651,319,6,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,7743329952018008)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0651.rows batchQueries = true := by native_decide
theorem linksP651L316S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L316S5O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L316S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP651L316S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L316S7O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L316S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP651L316S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L316S8O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L316S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP651L316S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L316S9O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L316S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP651L316S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L316S10O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L316S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP651L317S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L317S0O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L317S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP651L317S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L317S2O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L317S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP651L317S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L317S3O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L317S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP651L317S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L317S4O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L317S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP651L317S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L317S5O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L317S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP651L319S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L319S0O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L319S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP651L319S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L319S1O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L319S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP651L319S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L319S2O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L319S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP651L319S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L319S4O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L319S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP651L319S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L319S5O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L319S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP651L319S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L319S6O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L319S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0651Block0001
