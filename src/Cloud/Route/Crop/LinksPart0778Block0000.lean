import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0778Block0000
import Cloud.Route.Crop.Target0778
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0778Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((778,291,0,0),[(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-27196967933712784,-21757574346970227),(5381801554707742,5919981710178516),(-24477271140341506,-21757574346970227),(-2119967563089098,0),(-10095572287184604,-5439393586742557),(0,4305441243766194)]),((778,291,1,0),[(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-27196967933712784,-21757574346970227),(4843621399236968,5381801554707742),(-24477271140341506,-21757574346970227),(-2847443018097509,0),(-10874468761874421,-5439393586742557),(0,4305441243766194)]),((778,291,2,0),[(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-27196967933712784,-21757574346970227),(4305441243766194,4843621399236968),(-24477271140341506,-21757574346970227),(-3308883997645711,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((778,291,3,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-24477271140341506,-21757574346970227),(-3293834769130890,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((778,291,4,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-24477271140341506,-21757574346970227),(-2731114679434559,0),(-10878787173485114,-5439393586742557),(4305441243766194,7374821651500521)]),((778,291,5,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,14148475504056880),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-24477271140341506,-21757574346970227),(-4180767194561772,0),(-5439393586742557,0),(0,4305441243766194)]),((778,291,6,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,14148475504056880),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-24477271140341506,-21757574346970227),(-3937743591181635,0),(-5439393586742557,0),(0,4305441243766194)]),((778,291,7,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-24477271140341506,-21757574346970227),(-3778998549788258,0),(-5439393586742557,0),(0,4305441243766194)]),((778,291,8,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-24477271140341506,-21757574346970227),(-3293830445675247,0),(-5439393586742557,0),(0,4305441243766194)]),((778,330,1,0),[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,7782696456792808)]),((778,330,2,0),[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,7207728017261910)]),((778,408,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(1614540466412322,2152720621883097),(-21757574346970227,-16318180760227671),(-3650203526780806,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((778,408,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(-4061753989944968,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((778,408,4,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(1614540466412322,2152720621883097),(-21757574346970227,-16318180760227671),(-3628445736261054,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((778,408,5,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(-4040888272439406,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((778,408,10,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8369656721123498,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0778.rows batchQueries = true := by native_decide
theorem linksP778L291S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L291S0O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L291S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP778L291S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L291S1O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L291S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP778L291S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L291S2O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L291S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP778L291S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L291S3O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L291S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP778L291S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L291S4O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L291S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP778L291S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L291S5O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L291S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP778L291S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L291S6O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L291S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP778L291S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L291S7O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L291S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP778L291S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L291S8O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L291S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP778L330S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L330S1O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L330S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP778L330S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L330S2O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L330S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP778L408S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L408S0O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L408S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP778L408S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L408S1O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L408S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP778L408S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L408S4O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L408S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP778L408S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L408S5O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L408S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP778L408S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P778L408S10O0.localLedger k = some b → Target0778.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P778L408S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0778Block0000
