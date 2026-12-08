import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0609Block0004
import Cloud.Route.Crop.Target0609
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0609Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((609,1899,2,0),[(68384298269608258,69563337894946331),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8499052479285243,8839014578456653),(-4305441243766195,-3767261088295421),(16911196744761,2719696793371278),(-8160197545046228,-6445525845958800),(-2719696793371279,0),(-1578815752440199,0)]),((609,1899,3,0),[(68384298269608258,69563337894946331),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,8499052479285243),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8308871817096864,-6381442145277109),(-2719696793371279,0),(-1641134762643901,0)]),((609,1899,4,0),[(68384298269608258,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-5390514758978808),(-2719696793371279,0),(-3293480245768223,0)]),((609,1900,2,0),[(68384298269608258,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-5526040681845343),(-2719696793371279,0),(-3148645922903869,0)]),((609,1906,0,0),[(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,9584308525390757),(-12694375533022659,-8610882487532389),(-5439393586742557,0),(-6103988702889711,0)]),((609,1906,1,0),[(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-3886445069410093),(-10878787173485114,0),(-8610882487532389,0)]),((609,1906,3,0),[(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1715851281901828),(-10878787173485114,0),(-8610882487532389,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0609.rows batchQueries = true := by native_decide
theorem linksP609L1899S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1899S2O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1899S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP609L1899S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1899S3O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1899S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP609L1899S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1899S4O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1899S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP609L1900S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1900S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1900S0O0.localLedger at h
  simp at h
theorem linksP609L1900S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1900S1O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1900S1O0.localLedger at h
  simp at h
theorem linksP609L1900S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1900S2O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1900S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP609L1906S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1906S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1906S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP609L1906S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1906S1O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1906S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP609L1906S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1906S2O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1906S2O0.localLedger at h
  simp at h
theorem linksP609L1906S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1906S3O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1906S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP609L1906S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1906S4O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1906S4O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0609Block0004
