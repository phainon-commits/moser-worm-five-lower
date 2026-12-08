import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0770Block0006
import Cloud.Route.Crop.Target0770
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0770Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((770,3085,9,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,-1498563048232337),(-5439393586742557,0),(0,2152720621883097)]),((770,3085,10,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,-1031739366409502),(-5439393586742557,0),(0,2152720621883097)]),((770,3085,14,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,-961702987884337),(-5439393586742557,0),(0,2152720621883097)]),((770,3097,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1614540466412324,-1076360310941549),(-13598483966856393,-10878787173485114),(-4305441243766195,-478588525201407),(-2719696793371279,0),(0,2152720621883097)]),((770,3097,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1614540466412324,-1076360310941549),(-13598483966856393,-10878787173485114),(-4305441243766195,-478552496404388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((770,3097,2,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-773276702930798),(-2719696793371279,0),(0,2152720621883097)]),((770,3097,3,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,-1614540466412324),(-13598483966856393,-10878787173485114),(-4305441243766195,-773237791830018),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((770,3102,2,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(-4305441243766195,-183901068047957),(-2719696793371279,0),(0,2152720621883097)]),((770,3102,3,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(-4305441243766195,-183867200978759),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((770,3102,4,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,-49199484057216),(-5439393586742557,0),(0,2152720621883097)]),((770,3112,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-6683812383106884,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]),((770,3112,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-3767261088295421,-3229080932824647),(-10878787173485114,-8159090380113836),(-7075102412555402,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]),((770,3112,2,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-3767261088295421),(-10878787173485114,-8159090380113836),(-7458236242934767,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]),((770,3112,6,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-270107170675232),(-5439393586742557,0),(0,2152720621883097)]),((770,3112,13,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8491313718865553,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]),((770,3136,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-1030664987682396),(-2719696793371279,0),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0770.rows batchQueries = true := by native_decide
theorem linksP770L3085S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3085S9O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3085S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP770L3085S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3085S10O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3085S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP770L3085S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3085S14O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3085S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP770L3097S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3097S0O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3097S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP770L3097S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3097S1O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3097S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP770L3097S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3097S2O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3097S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP770L3097S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3097S3O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3097S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP770L3102S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3102S2O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3102S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP770L3102S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3102S3O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3102S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP770L3102S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3102S4O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3102S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP770L3112S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3112S0O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3112S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP770L3112S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3112S1O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3112S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP770L3112S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3112S2O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3112S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP770L3112S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3112S6O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3112S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP770L3112S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3112S13O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3112S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP770L3136S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3136S0O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3136S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0770Block0006
