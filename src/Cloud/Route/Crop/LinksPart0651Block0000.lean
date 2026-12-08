import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0651Block0000
import Cloud.Route.Crop.Target0651
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0651Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((651,308,0,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(212227132560853208,219301370312881648),(-12238635570170754,-10878787173485114),(0,538180155470774),(-13598483966856393,-10878787173485114),(-3790155227073151,0),(-5439393586742557,0),(684985253532065,4305441243766194)]),((651,308,3,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,7743329952018008)]),((651,308,5,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,7743329952018008)]),((651,309,0,0),[(61310060517579817,62489100142917890),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,538180155470774),(-20747256982692261,-16318180760227671),(-4251700690132708,0),(-2719696793371279,0),(4305441243766194,6618118195198446)]),((651,309,1,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8478012607582092)]),((651,309,5,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,7785208384520970)]),((651,309,7,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,7785208384520970)]),((651,310,0,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-13598483966856393,-12238635570170754),(1076360310941548,1614540466412322),(-13598483966856393,-10878787173485114),(-2811028712950442,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((651,310,1,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-13598483966856393,-12238635570170754),(1076360310941548,1614540466412322),(-16318180760227671,-13598483966856393),(-3728230371908836,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((651,310,4,0),[(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8457786761511586)]),((651,310,6,0),[(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8225011909731464)]),((651,316,0,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(-3141556896802417,0),(-2719696793371279,0),(195630603205451,4305441243766194)]),((651,316,1,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(-3141570587745285,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((651,316,2,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,538180155470774),(-13598483966856393,-10878787173485114),(-3578620792287588,0),(-2719696793371279,0),(70498988278887,4305441243766194)]),((651,316,3,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,538180155470774),(-13598483966856393,-10878787173485114),(-3578643130141740,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((651,316,4,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,538180155470774),(-16318180760227671,-13598483966856393),(-3822573938630815,0),(-2719696793371279,0),(145093730202890,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0651.rows batchQueries = true := by native_decide
theorem linksP651L308S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L308S0O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L308S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP651L308S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L308S3O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L308S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP651L308S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L308S5O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L308S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP651L309S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L309S0O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L309S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP651L309S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L309S1O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L309S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP651L309S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L309S5O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L309S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP651L309S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L309S7O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L309S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP651L310S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L310S0O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L310S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP651L310S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L310S1O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L310S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP651L310S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L310S4O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L310S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP651L310S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L310S6O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L310S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP651L316S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L316S0O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L316S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP651L316S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L316S1O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L316S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP651L316S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L316S2O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L316S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP651L316S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L316S3O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L316S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP651L316S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P651L316S4O0.localLedger k = some b → Target0651.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P651L316S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0651Block0000
